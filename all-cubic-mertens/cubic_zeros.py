"""Interval certificate for the nine remaining cubic discriminants.
Requires python-flint 0.9.0 and the companion cubic_fields.py.
"""
from functools import lru_cache
from flint import arb, acb, acb_series, arb_poly, ctx
from cubic_fields import fields, coefficients, require, HARD, POS_HARD

# T, number of positive L-zeros, y as exact decimal, sign, lower bound in thousandths
TESTS = {49:(174,236,'2575.393962',-1,1410),81:(130,175,'1983.531243',1,1240),
         148:(168,256,'1057.019416',-1,1080),229:(124,185,'1107.153661',-1,1150),
         621:(94,147,'2417.989219',-1,1280),
         23:(499,785,'2838.108195',-1,1040),31:(499,809,'1026.840056',-1,1020),
         44:(160,210,'1967.442998',-1,1150),59:(194,276,'519.422967',-1,1050)}


def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise ArithmeticError(f'uncertain sign {x}')


def isolate(func, T, step, expected, bits=36):
    prev = sign(func(arb(0)))
    roots = []
    for i in range(1,T*step+1):
        right = arb(i)/step
        curr = sign(func(right))
        if prev != curr:
            left = arb(i-1)/step
            for j in range(bits):
                midpoint = (left+right)/2
                if sign(func(midpoint)) == prev:
                    left = midpoint
                else:
                    right = midpoint
            roots.append(arb((left+right)/2,(right-left)/2))
        prev = curr
    require(len(roots)==expected, ('root count',len(roots),expected))
    return roots


@lru_cache(None)
def zeta_roots(T):
    for i in range(512):
        sigma = arb(arb(1)/2+arb(3*(2*i+1))/2048,arb(3)/2048)
        require(acb(sigma,T).zeta().real>0,'zeta horizontal')
    def theta(t):
        return (acb(arb(1)/2,t)/2).lgamma().imag - t*arb.pi().log()/2
    count = 1+(theta(arb(T))+acb(arb(1)/2,T).zeta().arg())/arb.pi()
    nn = count.unique_fmpz()
    require(nn is not None, ('zeta count',count))
    def hardy(t):
        return (acb(0,theta(t)).exp()*acb(arb(1)/2,t).zeta()).real
    return isolate(hardy,T,8,int(nn))


def grid(D, coeff):
    real = D in POS_HARD
    alpha = arb.pi()/2-(arb(7)/64 if real else arb(1)/32)
    step = 2*arb.pi()/(1024 if real else 4096)
    lam = 2*arb.pi()/arb(D).sqrt()
    xs,hs = [],[]
    for j in range(1426 if real else 5701):
        x = j*step
        z = acb(x,alpha)
        a = lam*z.exp()
        cutoff = int((140/a.real).ceil().unique_fmpz())
        require(cutoff < len(coeff) and cutoff*a.real >= 140,'truncation')
        if real:
            k = min(cutoff,int((70/abs(a)).floor().unique_fmpz()))
            val = sum(coeff[n]*(a*n).bessel_k(0) for n in range(1,k+1) if coeff[n])
            with ctx.workprec(110):
                val = 4*(val+sum(coeff[n]*(a*n).bessel_k(0)
                                 for n in range(k+1,cutoff+1) if coeff[n]))
        else:
            val = sum(coeff[n]*(-a*n).exp() for n in range(1,cutoff+1) if coeff[n])
        weight = step*(z/2).exp()*val
        xs.append(x)
        hs.append(weight if j else weight/2)
    return xs,hs


def transforms(xs,hs,T):
    # Taylor coefficients of the truncated transform, centers j/4.
    m = 4096 if len(xs)==1426 else 16384
    cols = [[] for i in range(4*T+1)]
    horiz = []
    powers = list(hs)
    factors = [acb(0,x*T).exp() for x in xs]
    ix = [acb(0,x) for x in xs]
    for r in range(112):
        if r<33:
            data = powers+[acb(0)]*(m-len(powers))
            dft = acb.dft(data)
            for j in range(4*T+1):
                cols[j].append(2*dft[-j].real)
        horiz.append(2*sum((u*v).real for u,v in zip(powers,factors)))
        powers = [y*x/(r+1) for y,x in zip(powers,ix)]
    return [arb_poly(row) for row in cols],arb_poly(horiz)


def check_L(D,T,expected,co):
    real = D in POS_HARD
    with ctx.workprec(300 if real else 150):
        xs,hs = grid(D,co)
    polys,top = transforms(xs,hs,T)
    err = arb(0,'1e-23')
    alpha = arb.pi()/2-(arb(7)/64 if real else arb(1)/32)
    lam = 2*arb.pi()/arb(D).sqrt()
    def phase(s):
        if real:
            return (acb(0,alpha)*(s-arb(1)/2)+s*(lam/2).log()-2*(s/2).lgamma()).exp()
        return (acb(0,alpha)*(s-arb(1)/2)+s*lam.log()-s.lgamma()).exp()
    def val(u):
        return (top(acb(0,-u))+acb(err,err))*phase(acb(u+arb(1)/2,T))
    def check_segment(left,right,depth):
        u = arb((left+right)/2,(right-left)/2)
        if val(u).real>0:
            return
        require(depth>0,('L horizontal',D,u,val(u)))
        mid = (left+right)/2
        check_segment(left,mid,depth-1)
        check_segment(mid,right,depth-1)
    check_segment(arb(0),arb(3)/2,18)
    theta = acb(arb(1)/2,T).lgamma().imag-T*lam.log()
    if real:
        theta = 2*acb(arb(1)/4,arb(T)/2).lgamma().imag-T*(lam/2).log()
    count = (theta+val(arb(0)).arg())/arb.pi()
    require(abs(count-expected)<arb(1)/4,(D,count,expected))
    def H(t,deriv=False):
        j = int((t.mid()*4+arb(1)/2).floor().unique_fmpz())
        u = t-arb(j)/4
        require(abs(u)<arb('0.126'),'Taylor range')
        P = polys[j]
        return (P.derivative() if deriv else P)(u)+err
    if D in (49,81):
        roots = isolate(H,T,1024,expected,22)
    elif real:
        roots = isolate(H,T,64,expected,28)
    else:
        roots = isolate(H,T,64,expected)
    def value(t,deriv):
        v = phase(acb(arb(1)/2,t))
        return v*acb(0,-H(t,True)) if deriv else v*H(t)
    return roots,value


def check(D,co):
    T,expected,yy,direction,target = TESTS[D]
    y = arb(yy)
    roots,value = check_L(D,T,expected,co)
    zz = zeta_roots(T)
    all_roots = [(t,True) for t in roots]+[(t,False) for t in zz]
    all_roots.sort(key=lambda t:t[0].mid())
    total = arb(0)
    last = arb(0)
    for t,is_L in all_roots:
        require(last<t<T,'collision')
        last = t
        s = acb(arb(1)/2,t)
        z = s.zeta() if is_L else acb_series([s,1]).zeta()[1]
        derivative = z*value(t,is_L)
        require(not derivative.contains(0),'derivative')
        x = t/T
        w = (1-x)*(arb.pi()*x).cos()+(arb.pi()*x).sin()/arb.pi()
        total += 2*w*(acb(0,t*y).exp()/(s*derivative)).real
    print(D,T,len(zz),expected,yy,total.str(18),flush=True)
    require(direction*total > arb(target)/1000,'witness')


def main():
    ctx.prec = 150
    ctx.cap = 2
    data = {}
    require(set(TESTS)==HARD|POS_HARD, 'wrong field list')
    for real in (True,False):
        for F in sorted(fields(real)):
            if F[0] in (POS_HARD if real else HARD):
                co = coefficients(F,5601)[0]
                require(data.setdefault(F[0],co)==co, F)
    for D in TESTS:
        check(D,data[D])


if __name__ == '__main__':
    main()
