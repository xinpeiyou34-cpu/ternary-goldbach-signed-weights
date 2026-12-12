#set page(paper:"a4",margin:(x:19.5mm,top:22mm,bottom:20.1mm))
#set text(lang:"zh",font:("Libertinus Serif","SimSun"),size:12pt,fill:rgb("#172831"))
#set par(justify:true, leading:.95em, spacing:1.04em)
#let accent=rgb("#115966")
#let dark=rgb("#132e36")
#let head(body,size:14pt)=text(font:("Microsoft YaHei","Libertinus Serif"),fill:dark,size:size,weight:"bold",body)
#let title(k,t) = block(above:0pt,below:12pt)[#text(font:"Libertinus Serif",size:17pt,fill:accent,weight:700)[#k]#h(11pt)#head(t,size:17pt)]
#let sub(t)=block(above:12pt,below:9pt)[#head(t,size:12pt)]
#let note(t) = block(inset:(x:10pt,y:8pt),stroke:(left:1.6pt+accent),fill:rgb("#f3f7f7"),above:10pt,below:10pt,width:100%)[#t]
#let refx(url, body)=link(url,text(fill:accent, body))
#show math.equation.where(block:true):set block(above:1.12em,below:1.12em,breakable:false)
#show math.equation: set text(size:1em)
#show math.equation.where(block:false):it=>box(it)
#let m = math.cal("M")
#let Tor = math.bb("T")
#let RR= math.bb("R")
#let NN= math.bb("N")
#let ee=math.upright("e")
#let dd=math.upright("d")
#let pr=math.op("Re")
#let ind=math.bb("1")
#let supp=math.op("supp")
#let major=math.cal("M")
#let pw=math.cal("P")
#let ht=math.op("ht")
#let F=math.cal("F")
#let nr=math.norm
#let em=math.op("e")

#block(above:0pt,below:9pt)[#head([三个素数的大小限制],size:22pt)]
#text(size:12pt,fill:accent)[从带符号的配对计数出发，推导弱哥德巴赫定理]
#note[
*命题*　每个大于 5 的奇数 $N$ 都是三个素数之和，允许重复。下文还推出，当 $N >= 10^29$ 时，可以让三个素数都严格大于 $frac(N,10)$。
]
固定第三个素数 $r$ 后，问题变成了给偶数 $N-r$ 找一对素数。下面对每一对赋予正、负或零三种符号，借此同时控制三个素数的大小。

这份推导没有引用弱哥德巴赫定理本身。它仍用到圆法、Helfgott 的单变量估计及大筛，尚未经过独立同行评审。

#sub[小于 $10^29$ 的部分]
记 $M_0=4 dot 10^18$。Oliveira e Silva、Herzog 与 Pardi 的计算验证覆盖 $[4,M_0]$ 中的全部偶数 #refx("https://doi.org/10.1090/S0025-5718-2013-02787-1")[〔1〕]。当 $7<=N<=M_0+3$ 时，把它用于 $N-3$ 即可。特别地，$7=3+2+2$。

余下取 $X=N-4>=M_0+1$。由 Cully-Hugill 与 Lee 的短区间定理及修订版表 2 #refx("https://arxiv.org/pdf/2103.05986v3#page=12")[〔2〕]，区间 $(X-X/Delta,X]$ 中有素数 $r$，可分别取
$ Delta = cases(3.90970 dot 10^7 & quad (M_0<=X< ee^60), 7.69184 dot 10^10 & quad (ee^60<=X< 10^29).) $
两段中 $4+X/Delta$ 分别小于 $2.93 dot 10^18$ 和 $1.31 dot 10^18$。故 $r$ 为奇素数，且 $4<=N-r< M_0$，再用〔1〕即得。以下只讨论 $N>=10^29$。

#sub[用权函数排除过小的素数]
置 $x=(2N)/5$，$y=N/4=(5x)/8$，$L=ln x>65$。对 $t>0$ 定义
$ h(t)=t^2 ee^(-t^2/2), quad
 f(t)=h(t)-2/9 h(3t)=h(t)(1-2ee^(-4t^2)), $
$ u(t)=4 max {0,ln 2-abs(ln(2t))}. $
在 $t<=0$ 时三个函数都取零。若 $u(r/x)>0$，则 $x/4< r< x$。配对的两个素数需满足 $p+q=N-r>(3x)/2$。函数 $f$ 在 $a=sqrt((ln 2)/4) in (0.40,0.42)$ 处变号。由于 $2a y< (3x)/2$，$p,q$ 不可能同时小于 $a y$。

#block(above:10pt,below:10pt)[
#set text(size:10.7pt)
#table(columns:(1.28fr,1fr,1.78fr),stroke:(x,y)=> (bottom: .4pt+rgb("#c3d2d4")),align:(left,center,left), inset:6pt,fill:(x,y)=>if y==0 {rgb("#eaf1f2")},
  [两个素数的位置],[$f(p/y)f(q/y)$],[能否产生正贡献],
  [都大于 $a y$],[正],[可以，且两者都大于 $N/10$],
  [恰有一个大于 $a y$],[非正],[不可以],
  [都不超过 $a y$],[非负],[与 $p+q>(3x)/2$ 矛盾],
)]
于是 $u(r/x)f(p/y)f(q/y)>0$ 就迫使 $r>N/10$，且 $p,q>a y>N/10$。现在只需证明这样的带权总和为正。下面先求配对所需的连续下界。


#pagebreak()
#title("01",[用一个卷积控制所有配对])
设 $K(z)=(f ast f)(z)=integral_RR f(t) f(z-t) dd t$。当 $x/4<=r<=x$ 时，配对的和对应于 $z=(N-r)/y=4-(8r)/(5x) in [2.4,3.6]$。下面给出两个估计。
#note[
$ K(z)>0.14 quad (2.4<=z<=3.6), quad
integral_(1/4)^1 u(t) K(4-(8t)/5) dd t > 0.5594. $
]

#sub[范数与中心值]
记 $c_1=1,c_9=-2$，本节 $a,b$ 取遍 $lr({1,9})$。以 $J_(k)(s)=integral_0^oo t^k ee^(-s t^2) dd t$ 表示半轴高斯矩。由 $J_0(s)=sqrt(pi/s)/2$，$J_1(s)=1/(2s)$ 及 $J_(k)(s)=(k-1)/(2s) J_(k-2)(s)$，令 $s=(a+b)/2$ 后逐项计算得
$ 0.628< norm(f)_2^2=sum_(a,b)c_a c_b J_4(s)< 0.6281, $
$ norm(f')_2^2=sum_(a,b)c_a c_b (4J_2(s)-2(a+b)J_4(s)+a b J_6(s))< 1. $
取 $z_0=3.1$。先把 $f$ 偶延拓到实轴，称为 $g$。为计算 $(g ast g)(z_0)$，把二次式 $a t^2+b(z_0-t)^2$ 配方。令 $w=1/(a+b)$，$U=b z_0 w$，$V=a z_0 w$。平移 $t$ 后，奇次项积分为零，偶次项由方差为 $w$ 的正态分布的二阶和四阶矩给出。于是
$ (g ast g)(z_0)=sum_(a,b)c_a c_b sqrt(2pi w) ee^(-a b z_0^2 w/2)
  ((U V)^2+w(U^2+V^2-4U V)+3w^2)>0.609. $
因 $abs(f(t))<= h(t)$，去掉偶延拓带来的两侧积分，损失至多为下式。这里用到了 $ee^(-t^2)<=1$。
$ 2ee^(-z_0^2/2) integral_0^oo t^2(t+z_0)^2ee^(-z_0 t)dd t
=2ee^(-z_0^2/2)(2/z_0+12/z_0^3+24/z_0^5)< 0.019. $

#sub[用二阶导数控制偏离中心的损失]
故 $K(z_0)>0.590$。由 $K''=f' ast f'$ 和柯西不等式，$abs(K'')<=norm(f')_2^2< 1$。又因 $integral_RR f' f=0$，从 $K'(z_0)$ 的积分中减去此项，得到
$ abs(K'(z_0))<= norm(f')_2 sqrt(2(norm(f)_2^2 - K(z_0))) < 0.28. $
于是 $K(z)>=0.590+K'(z_0)(z-z_0)-(z-z_0)^2/2$。代入 $abs(z-z_0)<=0.7$ 得第一个结论。对第二个结论，分段积分可得 $integral_0^oo t^j u(t)dd t=(2(1-2^(-j-1))/(j+1))^2$，其中 $j=0,1,2$。所以在密度 $u$ 下，$4-(8t)/5$ 的均值是 $z_0$，方差为 $11/180$。一次项平均为零，积分下界为 $0.590-11/360>0.5594$。


#pagebreak()
#set par(leading:.84em)
#title("02",[由配对计数转到加权均方])
以下 $p,q,r$ 在表示式中指素数，在有理数 $a/q$ 中 $q$ 指正整数分母。写 $em(t)=ee^(2pi i t)$，$Tor=RR op("∕") ZZ$，取总质量为 1 的勒贝格测度。定义
$ A(alpha)=sum_(p>sqrt(x)) (ln p) f(p/y) em(p alpha), quad
B(alpha)=sum_r (ln r) u(r/x) em(r alpha). $
前者绝对收敛，后者为有限和。由指数函数的正交性，
$ cal(W) &=1/(x y) integral_Tor A(alpha)^2 B(alpha) em(-N alpha) dd alpha \
&= 1/(x y) sum_(p+q+r=N, p comma q>sqrt(x))
  (ln p)(ln q)(ln r) f(p/y) f(q/y) u(r/x). $
依照第一页的符号条件，$cal(W)>0$ 即可。这里对 $p,q$ 加下限，是为了在第 05 节直接应用大筛。

#sub[两个总量估计]
写 $theta(v)=sum_(p<=v) ln p$。由 Broadbent 等人〔3〕的定理 1 和表 14，$v>=ee^30$ 时 $abs(theta(v)-v)<=10^(-6)v$。另用初等界 $theta(v)<=2v$。若 $w$ 在 $[1/4,1]$ 上绝对连续且两端为零，分部求和给出
$ abs(1/x sum_r (ln r) w(r/x) - integral_(1/4)^1 w(t) dd t)
  <=10^(-6) integral_(1/4)^1 t abs(w'(t))dd t. $
取 $w=u$ 得 $B(0)/x< 1.001$。再记 $W_j=1/y sum_(p>sqrt(x)) (ln p)(p/y)^j f(p/y)^2$，$j=0,1$。由于 $sqrt(x)>ee^30$，同样分部求和，得
$ W_j<=integral_0^oo t^j f(t)^2 dd t+
10^(-6) integral_0^oo t abs((t^j f(t)^2)')dd t+10^(-12). $
末项覆盖下端 $t=sqrt(x)/y< 10^(-13)$ 的边界项。由第 01 节和 $abs(f)<=h$，第一积分在 $j=0$ 时小于 $0.6281$，在 $j=1$ 时不超过 $J_5(1)=1$。第二积分由柯西不等式至多为 $j J_(j+4)(1)+2sqrt(J_(2j+6)(1))< 6$。故 $W_0< 0.629$，$W_1< 1.001$。以 $ln p <= L-1+5/8(p/y)$ 代入，帕塞瓦尔等式给出
#note[$ S:=1/y integral_Tor abs(A(alpha))^2dd alpha<= (L-1) W_0+5/8 W_1< 0.630 L. $]

#sub[主弧的定义]
对 $R=150000$ 及 $r>=R$，记 $major_r$ 为所有既约 $a/q$ 周围下述开区间在 $Tor$ 上的并。令 $d_q=gcd(q,2)$，区间条件为
$ 1<=q<=d_q r, quad abs(alpha-a/q)< (4d_q r)/(q x). $
距离按模 1 计算。记 $major=major_R$，$frak(m)=Tor without major$。在 $r=R$ 时各区间互不相交，因为不同分数的距离至少为 $1/(q q')$，而 $32R^2 < x$。


#pagebreak()
#set par(leading:.98em)
#title("03",[只近似两个配对素数的指数和])
记 $hat(f)(v)=integral_RR f(t) em(-v t) dd t$。在 $major$ 上，令 $alpha=a/q+beta$，$mu$ 为莫比乌斯函数，$phi$ 为欧拉函数，置
$ P(alpha)=y mu(q)/phi(q) hat(f)(-y beta). $
本节证明 $abs(A-P)<=3 dot 10^(-9)y$。第三个素数的指数和 $B$ 在主弧上无需用特征标近似。

#sub[外部估计及其范围]
$Lambda(n)$ 在 $n=p^k$，$k>=1$ 时等于 $ln p$，其余为零。Helfgott〔4〕定理 7.1.2 对模 $d<=300000$ 的本原狄利克雷特征 $chi^*$、$Y>=10^8$、$abs(beta)Y<=1200000/d$ 给出
$ abs(1/Y sum_(n>=1) Lambda(n)chi^*(n)h(n/Y)em(beta n) - bold(1)_(d=1)hat(h)(-Y beta))
  <= 2.485 dot 10^(-19) + (281200/sqrt(d)+56)/sqrt(Y). $
此处以及下文的特征标估计所用的有限高度零点验证见〔6〕。令 $d$ 是模 $q$ 特征 $chi$ 的导子。对 $Y=y,y/3$ 均有 $Y>=10^8$、$abs(beta)Y<=750000/q<=1200000/d$。当 $p>sqrt(x)>q$ 时，$chi(p)=chi^*(p)$。

#sub[只留下素数项]
记 $D(v)=sum_(p^k<=v, k>=2) ln p$。由 $theta(v)<=2v$ 得 $D(v)<=2sqrt(v)+2v^(1/3) (ln v)/(ln 2)<=9sqrt(v)$（$v>=1$），最后一步用 $max_(v>=1)(v^(-1/6)ln v)=6/ee$。分部求和得
$ sum_(p^k comma k>=2) (ln p)h(p^k/Y)<=9sqrt(Y) integral_0^oo sqrt(t) abs(h'(t))dd t< 100sqrt(Y). $
这里可用 $sqrt(t)<=1+t$，$abs(h')<=(2t+t^3)ee^(-t^2/2)$。再去掉 $p<=sqrt(x)$，损失至多 $2sqrt(x)$。令 $A_chi=sum_(p>sqrt(x))(ln p)chi(p) f(p/y)em(beta p)$。应用前式两次，并记 $s=sqrt(300000)$，得到
$ sqrt(d) abs(A_chi/y-bold(1)_(d=1)hat(f)(-y beta))
<= 11/9 s dot 2.485 dot 10^(-19) + E/sqrt(y), $
$ E=(281200+56s)(1+2/(9sqrt(3)))+11/9(100+2sqrt(8/5))s. $
右边总误差小于 $3 dot 10^(-9)$。在模 $q$ 的单位群上展开 $em((a p)/q)$，每个系数为高斯和除以 $phi(q)$，绝对值至多 $sqrt(d)/phi(q)$，主特征的系数为 $mu(q)/phi(q)$。这是因为导子为 $d$ 的高斯和等于本原高斯和乘 $mu(q/d)$ 及一个模至多 1 的特征值。合计 $phi(q)$ 项即得所述近似。

对每个分母，共有 $phi(q)$ 个区间。每个区间长度乘 $y$ 等于 $(5d_q R)/q$，且 $d_q phi(q)<=q$。奇分母共有 $R/2$ 个，偶分母共有 $R$ 个，所以 $y dot "meas"(major)<=10R^2$。这给出
$ (1/y integral_major abs(A-P)^2 dd alpha)^(1/2) <=3 dot 10^(-9) sqrt(10)R < 0.0015. $


#pagebreak()
#title("04",[主弧下界对每个偶数分别成立])
本页的 $sum^*$ 表示对所有不超过 $R$ 的正奇数求和。下列四个有限和可用整数运算复核，具体算法见末页。
$ 6.79 < M=sum_q^* mu(q)^2/phi(q)< 6.80, quad W=sum_q^* mu(q)^2/phi(q)^2 < 1.414, $
$ C=sum_q^* mu(q)/phi(q)^2 >0.6601, quad D_2=sum_q^* mu(q)^2/phi(q)^2 (q/R)^2 < 5 dot 10^(-6). $
设 $K_(T)(z)=integral_(-T)^T hat(f)(-v)^2 em(-z v) dd v$。它是实数。由傅里叶反演和帕塞瓦尔等式，
$ abs(K(z)-K_(T)(z))<=integral_(abs(v)>T) abs(hat(f)(v))^2 dd v<=norm(f')_2^2/(2pi T)^2. $
对奇分母 $q<=R$ 及相伴的 $2q$，变量 $v=y beta$ 的截断点相同，均为 $T_q=(5R)/(2q)$，故尾部小于 $0.0041 (q/R)^2$。由 $mu(q)^2$ 限制，4 的倍数不贡献。按分母相加时，正好有 $phi(q)$ 个既约分子，且 $phi(2q)=phi(q)$（$q$ 为奇数）。用 $integral_RR abs(hat(f))^2=norm(f)_2^2$ 得
$ 8.47< 2M(0.628-0.0041)<=1/y integral_major abs(P)^2 dd alpha<=2M dot 0.629< 8.56. $
将 $P$ 换成 $A$，归一化的平方量误差至多 $0.0015(2sqrt(8.56)+0.0015)< 0.009$。用 $abs(A^2-P^2)<=abs(A-P)(abs(A)+abs(P))$ 可知，同一上界也适用于下列积分中把 $P^2$ 换成 $A^2$。特别地 $1/y integral_major abs(A)^2 dd alpha>8.4$。

#sub[把正因子和可能的负项分开]
令 $m$ 为偶数，$z=m/y in [2.4,3.6]$。拉马努金和 $c_(q)(m)=sum_(a " mod " q, gcd(a,q)=1) em(-(a m)/q)$ 对 $q$ 可乘。在素数 $ell$ 处，若 $ell divides m$ 则 $c_(ell)(m)=ell-1$，否则为 $-1$。特别地对奇 $q$ 有 $c_(2q)(m)=c_(q)(m)$。因此
$ 1/y integral_major P(alpha)^2 em(-m alpha) dd alpha
=2 sum_q^* (mu(q)^2 c_(q)(m))/phi(q)^2 K_(T_q)(z). $
对无平方因子的 $q$ 写 $q=d k$，$d=gcd(q,m)$。去掉外面的 2，系数就是 $mu(k)/(phi(d)phi(k)^2)$。对每个实际出现的 $d>1$，$k=1$ 也在该组内。提取 $1/phi(d)$ 后，$k=1$ 项至少为 $K(z)-0.0041$，其余项的绝对值之和至多为 $(W-1)(K(z)+0.0041)$，故该组在提取公因子后的下界为
$ (2-W)K(z)-0.0041W>0.586 dot 0.14-0.0041 dot 1.414>0. $

当 $d=1$ 时，$k$ 仍须与 $m$ 互素。先将截断卷积换成 $K(z)$，总误差至多 $0.0041D_2$。系数和至少为 $C$，因为从完整的和中删去所有与 $m$ 不互素的项，只会使它增大。理由见下页。


#pagebreak()
#title("05",[主弧总量与小弧所需的估计])
#sub[补足互素条件]
从 $C$ 出发，依次排除 $m$ 的不超过 $R$ 的奇素因子。若此前排除的素因子之积为 $b$，现在排除 $ell$，则被删去的项之和为
$ -1/(ell-1)^2 sum_(j<=R/ell, gcd(j,2b ell)=1) mu(j)/phi(j)^2. $
内和含 $j=1$，其他项绝对值之和不超过 $W-1$，故内和至少为 $2-W>0$。这就证明了上页的断言。乘回 2，再计入把 $P$ 换回 $A$ 的误差，下界是 $2 C K(z)-2 dot 0.0041D_2-0.009$。代入第 04 节的数值即有
#note[$ 1/y integral_major A(alpha)^2 em(-m alpha) dd alpha >= 1.32 K(m/y)-0.010. $]
这一结论只针对主弧上的积分。它本身不能保证某个偶数是两个素数的和。

#sub[用第三个素数加权]
记 $cal(W)_major$ 为 $cal(W)$ 限制到主弧的积分。对 $u(r/x)>0$ 的素数 $r$，$m=N-r$ 都是偶数，且 $m/y=4-(8r)/(5x)$。因此
$ cal(W)_major >= 1.32/x sum_r (ln r) u(r/x) K(4-(8r)/(5x))-0.010 B(0)/x. $
令 $w(t)=u(t) K(4-(8t)/5)$。由 $abs(K)<=0.629$，$abs(K')<=norm(f)_2 norm(f')_2< 1$，$integral abs(u')=8ln 2$，得 $integral abs(w')< 6$。用第 02 节的分部求和及第 01 节的均值下界，
$ cal(W)_major >= 1.32(0.590-11/360-6 dot 10^(-6))-0.010 dot 1.001>0.72. $

#sub[素数上的大筛给出第一个小弧估计]
令 $b_0=ln R$，$b_1=0.3L-1.2$，以下 $b_0<= b<=b_1$。对 $r=ee^b$，第 02 节中 $A$ 的系数绝对可和，且只支撑在 $p>sqrt(x)$。应用〔4〕推论 12.2.5 的修订常数版〔5〕，取弧宽参数 8，可得
$ H(b):=1/y integral_(major_(ee^b)) abs(A)^2 dd alpha
<= (ln(2ee^b)+2)/(ln(sqrt(x)/2)+1.33258) S
<=1.26(b+2.7). $
定理的范围条件是 $r>=10^5$、$(20000r)^2<=x/16$、$2r<=(sqrt(x)/2)^(0.6)$。代入最大的 $b=b_1$，后两条分别归结为 $0.2L+1.2>=ln 80000$ 和 $1.2>=1.6ln 2$。两条均成立。第二个外部估计在下一节给出。


#pagebreak()
#title("06",[把单变量指数和界写成指数衰减式])
设 $G(alpha)=sum_(n>=1) Lambda(n)u(n/x) em(n alpha)$。因 $u<=4 ln 2$，第 03 节对 $D$ 的界给出 $abs(B-G)<=25sqrt(x)$。本节证明，对 $b_0<= b<=b_1$，
#note[$ alpha in Tor without major_(ee^b) quad ==> quad abs(G(alpha))/x <= F(b):=0.043ee^(-(b-b_0)/3). $]

#sub[第二个外部估计及变量换算]
依狄利克雷逼近，取 $2alpha=a/q+delta/x$（模 1），$gcd(a,q)=1$，$1<=q<=Q=3/4 x^(2/3)$，$abs(delta)/x<=1/(q Q)$。设 $rho=q max(1,abs(delta)/8)$。若 $rho < ee^b$，对 $a/(2q)$ 或 $(a+q)/(2q)$ 约分，便落入第 02 节的弧内。故弧外必有 $rho>=ee^b$。

采用〔4〕定理 3.1.1 及式 (11.11) 至 (11.15) 的修订版〔5〕。当 $q<= x^(1/3)/6$ 时，因 $q abs(delta)<=x/Q$，有 $rho<=x^(1/3)/6$。另外 $b_1<=L/3-ln 6$。因此可用 $abs(G)/x<=g_(L)(ln rho)<=g_(L)(b)$，末步用该界在 $670<=rho<= x^(1/3)/6$ 上的单调性。令 $gamma$ 为欧拉常数，有
$ Z &= ee^gamma ln b + 2.50637/(ln b), quad
P_0= 0.41415+0.27125 ln(1+ (b+ln 8)/(2(L/3+ln(9/4.008)-b))), \
U &= ((P_0 dot (b+ln 2)+0.8764)sqrt(Z)+2.526)/sqrt(2), \
V &= Z(3.25(b+ln 2)+7.82)+13.66(b+ln 2)+37.55, \
g_(L)(b)&=U ee^(-b/2)+V ee^(-b)+3.8ee^(-L/6). $
当 $q > x^(1/3)/6$ 时，改用同一定理的第二种情形
$ abs(G)/x<=h_L=0.276L^(3/2) ee^(-L/6)+1234L ee^(-L/3). $
因 $b_1=0.3L-1.2$，$h_L ee^((b_1-b_0)/3)$ 在 $L>=65$ 时递减，起点小于 $0.025$。

#sub[验证 $g_(L)(b)<=F(b)$]
先取 $b<=18.3$。把 $L$ 换为 65，把 $Z$ 中两常数向上放到 $1.782,2.507$。在 $l=b_0+j/4$，$v=l+1/4$（$j=0,...,25$）的区间 $[l,v]$ 上，$U,V$ 对 $b$ 递增。因此 $ee^((b-b_0)/3)g_(L)(b)$ 不超过
$ U(v)ee^(-l/6-b_0/3)+V(v)ee^(-(2l)/3-b_0/3)+3.8ee^(-65/6+(v-b_0)/3). $
这 26 个上界最大值小于 $0.04220$，可由所附脚本复核。区间右端已超过 $18.3$。

若 $b>=18.3$，由 $L>=(b+1.2)/0.3$ 得 $P_0<=0.41415+0.27125 ln(5.5)< 0.88$，且 $Z<=0.34b$，因为 $Z/b$ 递减。用这两界替换 $U,V$，并用 $L$ 的下界替换末项。乘以 $ee^((b-b_0)/3)$ 后，各项均递减，因前两组至多是 $b^(3/2)ee^(-b/6)$、$b^2 ee^(-(2b)/3)$ 及更低次幂的正组合。起点总和小于 $0.031$。证毕。


#pagebreak()
#set par(leading:.90em)
#title("07",[合并估计并给出计数下界])
令 $I=1/(x y) integral_(frak(m)) abs(A(alpha))^2 abs(G(alpha)) dd alpha$。我们要控制它，同时避免直接用 $F(b_0)S$ 带来的 $ln x$ 因子。

#sub[把每个频率按进入主弧的时间分层]
对 $alpha in frak(m)$，弧族 $major_(ee^b)$ 随 $b$ 增大而扩大。若某点第一次进入的临界值为 $b_*$，由连续性取极限可用 $F(b_*)$ 控制该点上的 $abs(G)/x$。若直到 $b_1$ 也未进入，便用 $F(b_1)$。这两个情形可以写成同一个不等式
$ abs(G(alpha))/x <= F(b_1)+integral_(b_0)^(b_1)(-F'(b)) bold(1)_(alpha in major_(ee^b)) dd b. $
乘 $abs(A)^2/y$，在 $frak(m)$ 上积分，利用非负性交换积分次序，可得
$ I<=F(b_1)(S-H(b_0))+ integral_(b_0)^(b_1)(-F'(b))(H(b)-H(b_0))dd b. $
由第 04 节，$H(b_0)>8.4$。设 $J(b)=1.26(b+2.7)$，第 05 节给出 $H(b)<=J(b)$。用这些界，再对线性函数 $J$ 分部积分，得到
$ I &<=F(b_0)(J(b_0)-8.4)+1.26 integral_(b_0)^(b_1) F(b) dd b
     +F(b_1)(0.630L-J(b_1)) \
&<=0.043(J(b_0)-8.4+3 dot 1.26+ee^(-(b_1-b_0)/3)(0.252L-1.89)). $
括号内最后一项在 $L>=65$ 时递减。代入 $L=65$，整个右侧小于 $0.669$。将 $G$ 换回素数和 $B$，额外误差至多为 $25 S/sqrt(x)<=25 dot 0.630 L ee^(-L/2)< 10^(-9)$。所以
$ abs(cal(W)_(frak(m)))<= I +10^(-9)< 0.68. $

#sub[回到奇数的分拆]
主弧及小弧都关于零对称，被积函数在相反点互为共轭，因此两部分的积分都是实数。第 05 节和上式一起给出
#note[$ cal(W)=cal(W)_major+cal(W)_(frak(m))>0.72-0.68=0.04. $]
于是至少有一个正权三元组。由第一页的符号条件，这三个素数都大于 $N/10$。进一步，由 $abs(f)<=2/ee$，$0<=u<=4 ln 2$，一个正权三元组在未归一化的计数中贡献小于 $1.51(ln N)^3$。记 $R_(3)(N)$ 为三个素数都大于 $N/10$ 的有序表示数，允许相同素数。因为 $x y=N^2/10$，所以
$ R_(3)(N) > (0.04 x y)/(1.51 (ln N)^3) > (0.0026 N^2)/((ln N)^3) quad (N>=10^29," "N " 为奇数"). $
这个大小限制和计数下界只用于大数段。与第一页的有限范围合并，即得每个大于 5 的奇数均可写成三个素数之和。


#pagebreak()
#set par(leading:1.03em, spacing:1.1em)
#title("08",[引用结果与计算复核])
下列蓝色文字可直接打开原文。第 03、05、06 节需要已有的解析数论工具。本文不主张给出了脱离圆法的证明，也不主张这些配对技巧具有文献上的首创性。

#sub[素数分布与有限范围]
〔1〕T. Oliveira e Silva, S. Herzog, S. Pardi（2014），#refx("https://doi.org/10.1090/S0025-5718-2013-02787-1")[Empirical verification of the even Goldbach conjecture and computation of prime gaps up to $4 dot 10^18$]。只采用二元命题在所列有限范围内的计算验证。

〔2〕M. Cully-Hugill, E. S. Lee，#refx("https://arxiv.org/pdf/2103.05986v3")[Explicit interval estimates for prime numbers]，修订版 v3，定理 1 和表 2。使用 $ln X_0=ln(4 dot 10^18)$ 和 $ln X_0=60$ 两行。

〔3〕S. Broadbent, H. Kadiri, A. Lumley, N. Ng, K. Wilk，#refx("https://arxiv.org/pdf/2002.11068v2#page=31")[Sharper bounds for the Chebyshev function $theta(x)$]，定理 1 和表 14。$ln X_0=30$ 这一行的两个误差常数均小于 $10^(-6)$。

#sub[单个指数和与大筛]
〔4〕H. A. Helfgott，#refx("https://arxiv.org/pdf/1501.05438v2#page=148")[The ternary Goldbach problem]，2015 年 v2。本文用第 7 章定理 7.1.2 中 $t^2 ee^(-t^2/2)$ 的单变量估计。第 3、11、12 章的部分常数采用〔5〕的版本。本文没有把第 14 章关于三个素数的最终正性估计当作前提。

#let base="https://github.com/calr3/ternary-goldbach/blob/2301f04178cba29cd64c60633b0798bb71319612/TernaryGoldbach/MinorArcs/"
〔5〕#refx("https://github.com/calr3/ternary-goldbach")[Ternary Goldbach in Lean 4]，核对版本为 #text(font:"Consolas",size:10.4pt)[2301f04]。可逐项查阅
#refx(base+"PointwiseBound.lean#L66")[单点上界]、
#refx(base+"GBound.lean#L53")[关于 $rho$ 的界]、
#refx(base+"GMono.lean#L266")[单调性]、
#refx(base+"LargeSieveProof.lean#L378")[大筛推论]。
本稿采用该版本中的 $0.8764, 2.526, 3.8$ 和大筛分子的常数 2。这里引用的是若干引理。本稿的组合推导与加强结论未在 Lean 中验证。

〔6〕D. J. Platt，#refx("https://arxiv.org/abs/1305.3087")[Numerical computations concerning the GRH]。用到的是有限导子和有限高度的零点计算，不必假设完整的广义黎曼猜想成立。

#sub[复核脚本]
在脚本所在目录运行 #text(font:"Consolas",size:10.6pt)[python check_bounds.py]。只需 Python 3.10 或以上版本。脚本筛出 $1$ 至 $150000$ 的 $mu,phi$，把四个和的各项乘 $10^20$ 后向下取整，再用项数控制舍入误差。其余计算以十进制区间运算向外舍入。

例如，$M,W,C,D_2$ 的数值分别为
$ 6.79877917..., quad 1.41320567..., quad 0.66016181..., quad 0.00000431945... . $
脚本核对有限常数和第 06 节的 26 个区间。它不重新执行〔1〕、〔6〕的计算，也不验证所引定理或代替整篇证明的审阅。

