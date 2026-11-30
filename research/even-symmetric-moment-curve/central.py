if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Run without optimization.")

from flint import arb as R, ctx
from math import factorial
ctx.prec=100
def box(l,h): return R(str(l)).union(R(str(h)))
def ub(z):
    assert R(z).is_finite()
    return abs(R(z)).upper()
class Jet:
    # Value, first derivative, second derivative.
    def __init__(self,v,d=0,s=0): self.v,self.d,self.s=v,d,s
    def __add__(u,v):
        if not isinstance(v,Jet): v=Jet(v)
        return Jet(u.v+v.v,u.d+v.d,u.s+v.s)
    __radd__=__add__
    def __mul__(u,v):
        if not isinstance(v,Jet): v=Jet(v)
        return Jet(u.v*v.v,u.d*v.v+u.v*v.d,u.s*v.v+2*u.d*v.d+u.v*v.s)
    __rmul__=__mul__
    def root(u):
        v=u.v.sqrt()
        return Jet(v,u.d/(2*v),u.s/(2*v)-(u.d*u.d)/(4*v**3))
    def recip(u):
        return Jet(1/u.v,-u.d/u.v**2,2*(u.d*u.d)/u.v**3-u.s/u.v**2)
def coef(x):
    X=Jet(x*(1-x),1-2*x,-2)
    inv=X.root().recip()
    eps=inv*box(-.00531,.00531)*.5
    z=(eps*eps+1).root()+eps
    c2=z*z
    diff=Jet(1-2*x,-2)*inv*z
    C=[Jet(1),Jet(0),c2]
    for j in range(3,23):
        C.append(diff*C[-1]+c2*C[-2])
    return C
def scores(C,y):
    # For |ty|<=.27, tan(ty)/(ty)<=1.026.
    u=y*R('.03368')*R('1.026')
    ss=[]
    for deriv in ('d','s'):
        val=R(0)
        for j in range(22,1,-1):
            val=val*u+ub(getattr(C[j],deriv))/j
        # |C_j'|, |C_j''| <= 100 j² * 1.3^j for j>=23.
        tail=100*R('1.3')**23*u**21*(23/(1-R('1.3')*u)+R('1.3')*u/(1-R('1.3')*u)**2)
        ss.append(y*y*R('1.026')**2*(val+tail))
    return ss
def supcoefs():
    co=[Jet(0) for j in range(23)]
    for i in range(400,500):
        c=coef((R(i)/1000).union(R(i+1)/1000))
        for a,b in zip(co,c):
            a.d=max(a.d,ub(b.d));a.s=max(a.s,ub(b.s))
    return co
def moments():
    C=supcoefs()
    # Raw integral majorants for W times |y|^j times (1, |J1|, |J2|+J1²)
    M=[[R('1e-8') for j in range(4)] for i in range(3)]
    for j in range(800):
        l,h=R(j)/100,R(j+1)/100
        j1,j2=scores(C,h)
        for i,score in enumerate((1,j1,j2+j1*j1)):
            v=2*(h-l)*(-R('.98')*l*l).exp()*score
            for m in range(4): M[i][m]+=v*h**m
    return M
if __name__=='__main__':
    print([[float(z) for z in row] for row in moments()])

def verify():
    M=moments()
    for i,limits in enumerate((('1.81','1.04'),('.061','.082'),('.13','.179'))):
        for j,lim in enumerate(limits):
            assert M[i][j]<R(lim)
    # Lower integrals over [-2,2], by the variance bound on the log density.
    C=R('.997')*(R.pi()/R('1.66')).sqrt()*(2*R('1.66').sqrt()).erf()
    assert C>R('1.30')
    H=R('.998')*(1-(-R('6.64')).exp())/R('1.66')
    assert H>R('.58')
    # sin on this central interval exceeds cos(asin(.2)+d0+t(2+.81)).
    O=(R('.2').asin()+R('.0053')+R('.03368')*R('2.81')).cos()*C
    assert O>R('1.23')
    b=R('.81')
    b1=(R('.082')+b*R('.061'))/R('1.3')
    b2=(R('.179')+b*R('.13')+2*b1*R('.061'))/R('1.3')
    Hcurv=(R('.179')+b*R('.13')+2*b1*R('.061')+b2*R('1.81')+2*b1*b1)/R('.58')
    A1=2*R('1.021')+R('.03368')*b1
    A2=2*R('.427')+R('.03368')*b2
    cosm=(R('.2')+R('.0053')+R('.03368')*b)*R('1.81')+R('.03368')*R('1.04')
    o=R('1.23')
    Ocurv=A1*A1+(R('.13')+2*A1*R('.061')+A2*cosm)/o+((R('.061')+A1*cosm)/o)**2
    assert Hcurv+Ocurv<7
    print('normalized inner and outer curvature cost at most',Hcurv+Ocurv)
if __name__=='__main__': verify()
