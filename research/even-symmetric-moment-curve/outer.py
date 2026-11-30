"""Uniform verification of the scalar bounds used in outer.md; python-flint 0.9.0."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Run without optimization.")

from flint import arb as R, ctx
ctx.prec=128
pi=R.pi()
k=442
N=2*k-2
d=R('0.0053')
def U(r):
    t=d.tan()/r
    K=1+((1+t*t).sqrt()+t)**2
    c=(1+r)/(1+d.sin())
    e=d+1/((c*N).sqrt()*(1-1/(2*c*N)))
    w=r*(1-e*e/2)-(1-r*r).sqrt()*e
    assert w>3/R(N).sqrt()
    loss=R('0.00003')+1/(2*N*w*w)+R(33)/(4*N)
    assert 1-loss>0
    return ((r+d.tan()**2/(2*r))*(8*pi*(k+R('.5'))).log()/2
            -(c*R(N).sqrt()*w*(2*pi/K).sqrt()*(1-loss)).log())
boxes=[R(i)/10000 for i in range(5000,9841)]
bounds=[U(l.union(h)) for l,h in zip(boxes,boxes[1:])]
assert all(v<R('-.02') for v in bounds)
print('moderate outer uniform log ratio < -0.02')
def h(y):
    return (-y.log()+y*(8*pi*(k+R('.5'))).log()-R(k).log()/2
            -3*R(2).log()/2-(1+2*y).log()/2)
print('h(.256)',h(R('.256')))
assert h(R('.256'))<R('-.54')
