"""Finite part of the cubic-field Mertens certificate. Requires python-flint 0.9.0."""
from functools import lru_cache
from itertools import product
from math import isqrt
from flint import arb, ctx


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@lru_cache(None)
def primes_to(n):
    a = bytearray([1])*(n+1)
    for i in range(2, isqrt(n)+1):
        if a[i]:
            a[i*i::i] = b'\0'*((n-i*i)//i+1)
    return tuple(i for i in range(2, n+1) if a[i])


def products(t, b, h, d, u, v):
    # a^3=t*a^2-b*a+h, w=(a^2+v*a+u)/d. Return a^2, a*w, w^2.
    C, D = h-u*(t+v), u-b-v*(t+v)
    if C % d or D % d:
        return None
    C //= d
    D //= d
    E, J, K = (t+2*v)*C-D*u, (t+v)*D+C, D*d+(t+v)*(t+2*v)+u
    if E % d or J % d or K % d:
        return None
    return ((-u, -v, d), (C, D, t+v), (E//d, J//d, K//d))


def maximal(F):
    disc,t,b,h,d,u,v = F
    aa,aw,ww = products(t,b,h,d,u,v)
    for p in primes_to(isqrt(disc)):
        if disc % (p*p):
            continue
        if d % p:
            # Dedekind criterion for a monic cubic, repeated factors are linear.
            if any((x**3-t*x*x+b*x-h) % (p*p) == 0 and
                   (3*x*x-2*t*x+b) % p == 0 for x in range(p)):
                return False
            continue
        for r,s,q in product(range(p), repeat=3):
            if (r,s,q) == (0,0,0):
                continue
            a1,a2,a3 = [s*x+q*y for x,y in zip(aa,aw)]
            b1,b2,b3 = [s*y+q*z for y,z in zip(aw,ww)]
            a2 += r
            b3 += r
            if (r+a2+b3) % p:
                continue
            if (r*a2-s*a1+r*b3-q*b1+a2*b3-a3*b2) % (p*p):
                continue
            if (r*(a2*b3-a3*b2)-a1*(s*b3-q*b2)+b1*(s*a3-q*a2)) % (p**3) == 0:
                return False
    return True


def fields(real=False):
    # The squared projected length is at most 2 sqrt(D)/3 for a shortest vector.
    bound = 4096
    for t,b,h in product(range(2), range(-22,23), range(-55,56)):
        if not h or (not t and h < 0):
            continue
        delta = t*t*b*b-4*b**3-4*t**3*h-27*h*h+18*t*b*h
        if not (0 < (delta if real else -delta) <= bound*16):
            continue
        if any(x**3-t*x*x+b*x == h for x in range(-abs(h),abs(h)+1)):
            continue
        scale = 4096
        if real:
            length = max(0, 2*t*t-6*b)*scale**2
        else:
            # Enclose the unique real root by integers divided by scale.
            lo,hi = -64*scale,64*scale
            while hi-lo > 1:
                x = (lo+hi)//2
                if x**3-t*x*x*scale+b*x*scale**2 < h*scale**3:
                    lo = x
                else:
                    hi = x
            a = max(0, 3*lo-t*scale, t*scale-3*hi)
            length = max(0, a*a+(6*b-2*t*t)*scale**2)
        for d in range(1,5):
            if delta % (d*d):
                continue
            disc = abs(delta)//(d*d)
            if disc > bound or 729*d**4 > 64*disc or length**2 > 4*disc*scale**4:
                continue
            for v in range(d):
                u = (b+v*(t+v)) % d
                F = (disc,t,b,h,d,u,v)
                if products(t,b,h,d,u,v) and maximal(F):
                    yield F



def unramified_count(t,b,h,p):
    # Count the roots in F_p using Frobenius on a separable cubic.
    delta = t*t*b*b-4*b**3-4*t**3*h-27*h*h+18*t*b*h
    if pow(delta, (p-1)//2, p) == p-1:
        return 1
    def multiply(x,y):
        i,j,k = x
        l,m,n = y
        u = k*n
        w = j*n+k*m+t*u
        return ((i*l+h*w) % p, (i*m+j*l+h*u-b*w) % p,
                (i*n+j*m+k*l-b*u+t*w) % p)
    a = (0,1,0)
    y = (1,0,0)
    e = p
    while e:
        if e % 2:
            y = multiply(y,a)
        a = multiply(a,a)
        e //= 2
    return 3 if y == (0,1,0) else 0


def split(F,p):
    disc,t,b,h,d,u,v = F
    if p>5 and disc%p:
        nr = unramified_count(t,b,h,p)
    elif d % p:
        nr = sum((x**3-t*x*x+b*x-h) % p == 0 for x in range(p))
    else:
        bas = products(t,b,h,d,u,v)
        nr = sum(all((c+l*x+m*y-z) % p == 0
                     for (c,l,m),z in zip(bas,(x*x,x*y,y*y)))
                 for x,y in product(range(p),repeat=2))
    if disc % p:
        return {0:(3,), 1:(1,2), 3:(1,1,1)}[nr]
    require(nr in (1,2), F)
    return (1,)*nr


def coefficients(F,N):
    # Coefficients of Z/zeta and 1/Z, from prime ideal residue degrees.
    a = [0]*(N+1)
    a[1] = 1
    mu = a[:]
    for p in primes_to(N):
        for degree in split(F,p):
            j = p**degree
            for k in range(j,N+1,j):
                a[k] += a[k//j]
            for k in range(N//j*j,0,-j):
                mu[k] -= mu[k//j]
        for k in range(N//p*p,0,-p):
            a[k] -= a[k//p]
    return a,mu


def V_terms(D,a):
    pi = arb.pi()
    V,W = arb(0),arb(0)
    lam = 2*pi/arb(D).sqrt()
    for j,co in enumerate(a[1:],1):
        y = j*lam
        if y > 24:
            break
        if not co:
            continue
        j0 = y.expint(1)
        ysum = (arb.const_euler()+y.log())**2/2+pi**2/12
        term = arb(1)
        for k in range(1,129):
            term *= -y/k
            ysum += term/(k*k)
        ysum += arb(0,'1e-30')
        V += co*((-y).exp()/y+j0)
        W += co*(j0/y-ysum)
    require(len(a)*lam>24, "insufficient coefficients")
    V += arb(0,'1e-6')
    W += arb(0,'1e-6')
    require(V>0,D)
    return 2/V,arb(D).log()/2-2*(2*pi).log()-arb.const_euler()+W/V


def zeta_data(F):
    inv2,inv3,der = arb(1),arb(1),arb(0)
    for p in primes_to(251):
        for f in split(F,p):
            x = arb(p**f)
            inv2 *= 1-1/x**2
            inv3 *= 1-1/x**3
            der -= x.log()/(x**3-1)
    inv2 *= arb(1,arb(3)/250)
    inv3 *= arb(1,arb(3)/250**2)
    der += arb(0,'0.0004')
    return inv2,inv3,der


def cubic_tail(D,x,zeta):
    pi = arb.pi()
    c = (2*pi)**3
    x = arb(x)
    inv2,inv3,der = zeta
    r1 = 2*pi**2*c*inv2/(D*arb(D).sqrt()*x)
    r2 = -pi*c*c*inv3/(4*arb(D).sqrt()**5*x*x)*(
            (D*x/c).log()+arb(1)/2+der+3*arb(3).digamma())
    return r1+r2+arb(0,arb(250000)/(D**3*x**2*x.sqrt()))


TIMES = {76:7958,83:2803,87:19153,104:14486,108:1415,172:1185,
         200:1967,211:6125,212:1915,268:959}
HARD = {23,31,44,59}


def test(F):
    D = F[0]
    if D in HARD:
        return 'critical'
    a,mu = coefficients(F,max(256,TIMES.get(D,0)))
    A,B = V_terms(D,a)
    data = zeta_data(F)
    M = 0
    for x in range(1,len(mu)):
        M += mu[x]
        if x>256 and x!=TIMES.get(D):
            continue
        correction = A*(arb(x).log()+B)+cubic_tail(D,x,data)
        for val in ((M,) if x==1 else (M,M-mu[x])):
            ratio = abs(val+correction)/arb(x).sqrt()
            if ratio>1:
                return 'one' if x==1 else 'small' if x<=256 else 'large'
    return None



def real_constants(D,a):
    from flint import acb
    pi = arb.pi()
    V,W,Y = arb(0),arb(0),arb(0)
    lam = 2*pi/arb(D).sqrt()
    for j in range(57):
        t = arb(j)/8
        x = t.exp()
        factor = x*lam
        last = int((65/factor).ceil().unique_fmpz())
        require(last<len(a) and last*factor>=65, "K0 sum")
        K = sum(a[i]*(factor*i).bessel_k(0) for i in range(1,last+1) if a[i])
        K = arb(K)/2  # 4 times step 1/8
        if j==0:
            K /= 2
        V += K*(x+1)
        W += K*t*(x-1)
        Y += K*t*t*(x+1)
    V += arb(0,'1e-11')
    W += arb(0,'1e-11')
    Y += arb(0,'1e-11')
    require(V>0,D)
    kappa = arb.const_euler()**2+2*acb.stieltjes(1).real
    require(kappa>arb('0.18'),kappa)
    u = W/V
    return 8/V, arb(D).log()/2-(2*pi*pi).log()-arb.const_euler()+u, kappa-Y/V+u*u


def real_tail(D,x,data):
    # Bound the triple pole at -2, then the contour at -5/2.
    pi = arb.pi()
    c = (2*pi)**3
    x = arb(x)
    _,inv3,der = data
    w = (D*x/c).log()+arb(1)/2+der+3*arb(3).digamma()
    # Second log derivative of the regular part at -2.
    # (log Z)''(3) is between 0 and 3*(log zeta)''(3) < 1.
    b2 = arb(1)/4+pi**2/4-3*(pi**2/6-arb(5)/4)-arb('0.5','0.5')
    r2 = -c*c*inv3*(w*w+b2)/(4*arb(D).sqrt()**5*x*x)
    return r2+arb(0,arb(250000)/(D**3*x**2*x.sqrt()))


POS_TIMES = {169:24439,257:258616,316:159919,321:2713,404:103783,469:264019,
             568:613,733:1006,756:4241,788:19127,940:5540,1257:7435,2228:8361,2296:28666}
POS_HARD = {49,81,148,229,621}


def test_real(F):
    D = F[0]
    if D in POS_HARD:
        return 'critical'
    a,mu = coefficients(F,max(700,POS_TIMES.get(D,0)))
    A,B,C = real_constants(D,a)
    data = zeta_data(F)
    M = 0
    for x in range(1,len(mu)):
        M += mu[x]
        if x>700 and x!=POS_TIMES.get(D):
            continue
        correction = A*((arb(x).log()+B)**2+C)/2+real_tail(D,x,data)
        for val in ((M,) if x==1 else (M,M-mu[x])):
            ratio = abs(val+correction)/arb(x).sqrt()
            if ratio>1:
                return 'one' if x==1 else 'small' if x<=700 else 'large'
    return None


def constants():
    from flint import arb_series, acb
    ctx.cap = 3
    pi = arb.pi()
    g = arb.const_euler()
    D = arb(4096)
    c = (2*pi)**3
    require(8*pi*pi/arb(2).zeta()**2>29,'A')
    require(-arb_series([2,1]).zeta().log()[1]<arb('0.6'),'log derivative')
    require(6*arb_series([3,1]).zeta().log()[2]<1,'second derivative')
    require(g*g+2*acb.stieltjes(1).real>arb('0.18'),'kappa')
    require(D.log()/2-(2*pi*pi).log()-g>arb('0.59'),'real baseline')
    require(D.log()/2-2*(2*pi).log()-g+
            (D.log()/2-(2*pi).log()+1-g-arb('1.2'))/3>arb('0.41'),'complex baseline')
    require((D/c).log()+arb(1)/2+3*arb(3).digamma()<7,'w')
    require(c*c*arb('2.5').zeta()**3*4/pi/arb('1.5')**4<38000,'line -3/2')
    require(c**3*arb('3.5').zeta()**3*4/pi/arb('2.5')**4/arb('1.5')**3<250000,
            'line -5/2')
    require(c*c*53/(4*D*D.sqrt())+250000/D**2<4,'real remainder')


def main():
    from collections import Counter
    ctx.prec = 160
    constants()
    for real in (False,True):
        counts = Counter()
        observed = set()
        for F in sorted(fields(real)):
            ans = test_real(F) if real else test(F)
            require(ans is not None,F)
            if ans=='critical':
                observed.add(F[0])
            counts[ans] += 1
        print('positive' if real else 'negative',dict(counts),flush=True)
        expected = ((89,57,14,6) if real else (617,57,13,7))
        require(tuple(counts[k] for k in ('one','small','large','critical'))==expected,counts)
        require(observed==(POS_HARD if real else HARD),observed)
    print('Finite-value checks passed. Run cubic_zeros.py for the nine remaining discriminants.')


if __name__ == '__main__':
    main()
