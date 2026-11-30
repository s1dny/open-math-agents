"""Arb certificates at all prior even orders. Arguments are first and last k (even)."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Run without optimization.")

import sys
from flint import arb as R, acb as C, ctx
from scipy.optimize import brentq
import numpy as np
from math import pi, tan, cos
ctx.prec=128
def seed(k):
    def poly(L):
        t=tan(L/2)**2
        v=1.
        for j in range(k-1,0,-1):
            v=1-v*((2*j-1)/(2*j))*t
        return cos(L/2)+v
    return brentq(poly,pi/2,2.2,xtol=1e-15)
def bal(k,L):
    c=(L/2).cos();d=1-c*c;j=1-c
    for m in range(2,k+1):
        j=(d**(m-1)-2*(m-1)*c*c*j)/(2*m-1)
    B=(R('.5').lgamma()+R(k).lgamma()-R(k+R('.5')).lgamma()).exp()
    return c**(2*k-1)*B-j
def integral(f,l,h):
    return C.integral(lambda u,_:f(u),l,h,abs_tol=R('1e-20'),rel_tol=R('1e-20')).real
def check(k):
    L=R(str(seed(k)+1e-12));assert bal(k,L)<0
    for p in range(1,k//2):
        a=2*p-1;b=2*(k-p)-1
        def D(u,l): return u.sin()**a*(l-u).sin()**b*2**(k-1)
        S=integral(lambda u:D(u,L)*u.sin(),0,L)
        C0=integral(lambda u:D(u,L)*u.cos(),0,L)
        assert C0>0
        s=(S/C0).atan()
        i=integral(lambda u:D(u,L)*(s-u).sin(),0,s)
        l=R.pi()-L
        o=integral(lambda u:D(u,l)*(u+s).sin(),0,l)
        assert o>i,(k,p)
    print(k,k//2-1,flush=True)
if __name__=='__main__':
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1,2): check(k)
