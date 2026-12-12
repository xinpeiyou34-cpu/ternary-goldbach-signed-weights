#!/usr/bin/env python3
"""复核《三个素数的大小限制》中的有限计算。

用 Python 3.10 或以上版本直接运行，无需第三方库。
这里只核对稿件中的数值不等式，不验证引用的数论定理，也不穷举 N。
有限算术和用整数向下取整并补上误差。超越函数用 Decimal 的正确
舍入值向两侧各放宽一个相邻数，再用有向舍入传递区间。
"""
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING

getcontext().prec = 52
lo = getcontext().copy()
hi = getcontext().copy()
lo.rounding, hi.rounding = ROUND_FLOOR, ROUND_CEILING


class I:
    def __init__(self, a, b=None):
        if isinstance(a, I):
            self.l, self.u = a.l, a.u
        else:
            if isinstance(a, float) or isinstance(b, float):
                raise TypeError("Use decimal strings or integers")
            self.l, self.u = D(a), D(a if b is None else b)
        if self.l > self.u:
            raise ValueError("Empty interval")

    def __add__(self, z):
        z = I(z)
        return I(lo.add(self.l, z.l), hi.add(self.u, z.u))

    __radd__ = __add__

    def __neg__(self):
        return I(self.u.copy_negate(), self.l.copy_negate())

    def __sub__(self, z):
        return self + (-I(z))

    def __rsub__(self, z):
        return I(z) + (-self)

    def __mul__(self, z):
        z = I(z)
        pairs = [(a, b) for a in (self.l, self.u) for b in (z.l, z.u)]
        return I(min(lo.multiply(*p) for p in pairs),
                 max(hi.multiply(*p) for p in pairs))

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = I(z)
        if z.l <= 0 <= z.u:
            raise ZeroDivisionError
        return self * I(lo.divide(1, z.u), hi.divide(1, z.l))

    def __rtruediv__(self, z):
        return I(z) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError
        r = I(1)
        for _ in range(n):
            r *= self
        return r

    def mono(self, f):
        return I(f(self.l).next_minus(), f(self.u).next_plus())


def ln(t):
    return I(t).mono(D.ln)


def exp(t):
    return I(t).mono(D.exp)


def sqrt(t):
    return I(t).mono(D.sqrt)


def check(name, val, lower=None, upper=None):
    val = I(val)
    if (lower is not None and val.l <= D(lower)) or (upper is not None and val.u >= D(upper)):
        raise ArithmeticError((name, val.l, val.u, lower, upper))
    print(f"{name:26s} {val.l:.11g} .. {val.u:.11g}   OK")


# 经典的圆周率界。e^gamma < 1.782 由 H_n - log n 递减得到。
pi = I('3.14159265358', '3.14159265360')
check("exp(gamma) upper", exp(sum(I(1)/n for n in range(1, 4001)) - ln(4000)), upper='1.782')
R, L0, x0 = 150000, I(65), I('4e28')
y0 = x0 * 5/8
b0 = ln(R)
check("log x_min", ln(x0), lower=65)
check("small range 1", exp(60)/39097000+4, upper='4e18')
check("small range 2", I('1e29')/76918400000+4, upper='4e18')
check("log R", b0, '11.91', '11.92')
check("sqrt x_min", sqrt(x0), lower=exp(30).u)


def moment(k, scale):
    """Integral on t>0 of t^k exp(-scale*t^2)."""
    a = I(scale)
    if k == 0:
        return sqrt(pi/a)/2
    if k == 1:
        return I(1)/(2*a)
    return (k-1)*moment(k-2, a)/(2*a)


z = I('3.1')
f2 = df2 = entire = I(0)
for a, ca in ((1, 1), (9, -2)):
    for b, cb in ((1, 1), (9, -2)):
        c, m = ca*cb, I(a+b)/2
        f2 += c*moment(4, m)
        df2 += c*(4*moment(2,m)-2*(a+b)*moment(4,m)+a*b*moment(6,m))
        u, v, w = b*z/(a+b), a*z/(a+b), I(1)/(a+b)
        entire += c*sqrt(2*pi*w)*exp(-a*b*z**2*w/2)*(
            (u*v)**2 + w*(u**2+v**2-4*u*v) + 3*w**2)
tail = 2*exp(-z*z/2)*(2/z+12/z**3+24/z**5)
check("norm f squared", f2, '.628', '.6281')
check("norm f' squared", df2, 0, 1)
check("whole real convolution", entire, '.609', '.610')
check("tail upper", tail, upper='.019')
check("K(3.1) lower", entire-tail, lower='.590')
check("slope bound", sqrt(2*(I('.629')-I('.590'))), upper='.28')
check("K minimum lower", I('.590')-I('.28')*I('.7')-I('.7')**2/2, lower='.14')
check("sign threshold", sqrt(ln(2)/4), '.4', '.42')
check("variance", (I(49)/144-I(81)/256)*64/25, '.06111', '.06112')
check("variation j=0", 2*sqrt(moment(6,1)), upper=6)
check("variation j=1", 1+2*sqrt(moment(8,1)), upper=6)
check("S / (yL)", I('.629')+(I('.625')*I('1.001')-I('.629'))/65, upper='.630')
check("prime powers", 2+12/(exp(1)*ln(2)), upper=9)
check("weighted powers", 9*sum((2, 2, 2*sqrt(pi/2), 3*sqrt(pi/2))), upper=100)
sq = sqrt(2*R)
err = (1+I(2)/9)*sq*I('2.485e-19') + ((281200+56*sq)*(1+2/(9*sqrt(3)))
       + (100+2*sqrt(I(8)/5))*(1+I(2)/9)*sq)/sqrt(y0)
check("one arc error", err, upper='3e-9')
check("L2 error", sqrt(10)*R*I('3e-9'), upper='.0015')
check("truncated Fourier tail", 1/(5*pi)**2, upper='.0041')


def four_sums():
    """左端取整，右端给每项补一个单位。负的莫比乌斯项也向负无穷取整。"""
    phi, mu = list(range(R+1)), [1]*(R+1)
    for p in range(2, R+1):
        if phi[p] != p:
            continue
        for n in range(p, R+1, p):
            phi[n] -= phi[n]//p
            mu[n] *= -1
        for n in range(p*p, R+1, p*p):
            mu[n] = 0
    d = 10**20
    sums = [0, 0, 0, 0]
    for q in range(1, R+1, 2):
        if mu[q] == 0:
            continue
        f = phi[q]
        sums[0] += d//f
        sums[1] += d//(f*f)
        sums[2] += (d*mu[q])//(f*f)
        sums[3] += (d*q*q)//(R*R*f*f)
    return [I(a, a+R)/d for a in sums]


M, W, C, D2 = four_sums()
check("M", M, '6.79', '6.80')
check("W", W, upper='1.414')
check("C", C, lower='.6601')
check("D", D2, upper='.000005')
check("model mass upper", 2*I('6.80')*I('.629'), upper='8.56')
check("model mass lower", 2*I('6.79')*(I('.628')-I('.0041')), lower='8.47')
check("change of squares", I('.0015')*(2*sqrt('8.56')+I('.0015')), upper='.009')
check("positive divisors", (2-I('1.414'))*I('.14')-I('1.414')*I('.0041'), lower=0)
check("major lower", I('1.32')*(I('.590')-I(11)/360-I('6e-6'))-I('.010')*I('1.001'), lower='.72')


def uv(b, ell):
    """U,V 向上放宽，供稿件第 06 节的网格验证使用。"""
    z = I('1.782')*ln(b)+I('2.507')/ln(b)
    a = I('.27125')*ln(1+(b+ln(8))/(2*(ell/3+ln(9/I('4.008'))-b)))+I('.41415')
    u = ((a*(b+ln(2))+I('.8764'))*sqrt(z)+I('2.526'))/sqrt(2)
    v = z*(I('3.25')*(b+ln(2))+I('7.82'))+I('13.66')*(b+ln(2))+I('37.55')
    return u, v


check("sieve condition 1", I('.2')*L0+I('1.2')-ln(80000), lower=0)
check("sieve condition 2", I('1.2')-I('1.6')*ln(2), lower=0)
check("pointwise condition", L0/30+I('1.2')-ln(6), lower=0)
check("grid right edge", b0+I(26)/4, lower='18.3')
cells = []
for i in range(26):
    l = b0 + I(i)/4
    u, v = uv(l+I(1)/4, L0)
    cells.append(u*exp(-l/6-b0/3)+v*exp(-2*l/3-b0/3)+I('3.8')*exp(-L0/6+(i+1)*I(1)/12))
check("max grid upper", max(a.u for a in cells), upper='.04220')
b = I('18.3')
check("tail R coefficient", I('.27125')*ln('5.5')+I('.41415'), upper='.88')
check("tail Fr coefficient", (I('1.782')*ln(b)+I('2.507')/ln(b))/b, upper='.34')
u = ((I('.88')*(b+I('.694'))+I('.877'))*sqrt(I('.34')*b)+I('2.526'))/sqrt(2)
v = I('.34')*b*(I('3.25')*(b+I('.694'))+I('7.82'))+I('13.66')*(b+I('.694'))+I('37.55')
check("tail g", (u*exp(-b/2)+v*exp(-b)+I('3.8')*exp(-L0/6))*exp((b-b0)/3), upper='.031')
h = I('.276')*L0*sqrt(L0)*exp(-L0/6)+1234*L0*exp(-L0/3)
check("tail h", h*exp((b-b0)/3), upper='.025')
minor = I('.043')*(I('1.26')*(b0+I('2.7'))-I('8.4')+3*I('1.26')
                 + exp(-(b-b0)/3)*(I('.252')*L0-I('1.89')))
check("minor upper", minor, upper='.669')
check("prime-power correction", 25*I('.63')*L0*exp(-L0/2), upper='1e-9')
check("variation of uK", 8*ln(2)*I('.629')+I(8)/5, upper=6)
check("max single weight", 16*ln(2)/exp(2), upper='1.51')
check("count coefficient", I('.04')/(10*I('1.51')), lower='.0026')
print("All finite checks passed.")
