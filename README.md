# 三个素数的大小限制

**研究推导稿 · 尚未经过独立同行评审**  
*Size constraints in the ternary Goldbach problem via signed weights*

[阅读中文稿件（PDF，9 页）](manuscript-zh.pdf) · [查看正文源文件](essay.typ) · [复核数值界](check_bounds.py)

弱哥德巴赫定理保证每个大于 5 的奇数都可以写成三个素数之和。本稿进一步考察三个素数能否同时远离零。对奇数 $N\ge 10^{29}$，稿件尝试证明存在素数 $p,q,r$ 满足

$$
p+q+r=N,\qquad \min(p,q,r)>\frac{N}{10}.
$$

这里允许重复素数。稿件对较小的奇数只讨论三素数表示的存在性。

## 为什么给配对加上符号

先把第三个素数限制在 $N/10<r<2N/5$，于是 $p+q>3N/5$。令 $y=N/4$，给另外两个素数乘上权重 $f(p/y)f(q/y)$，其中

$$
f(t)=t^2 e^{-t^2/2}\left(1-2e^{-4t^2}\right).
$$

函数在 $a=\sqrt{\ln 2}/2$ 处变号。若 $p,q$ 都不超过 $ay$，它们的和就达不到 $3N/5$。若只有一个超过 $ay$，乘积非正。因而每一项正贡献都来自满足大小限制的分拆。稿件的主要工作是估计整个加权和。

## 如何复核

使用 Python 3.10 或更高版本，无需安装第三方包。

```sh
python check_bounds.py
```

当所有有限检查通过时，程序会打印 `All finite checks passed.`。脚本检查高斯矩、有限算术和、分段估计及误差常数。它没有枚举所有奇数，也未重新验证引用的定理或外部大规模计算。

正文使用 Typst 编写。源文件包含数学正文和参考链接，发布的 PDF 另加了页眉、页脚和书签。

## 方法与审阅范围

本稿使用圆法、显式素数指数和估计及大筛，不主张完全脱离已有证明方法。稿件中的加强结论尚未在 Lean 中形式化。欢迎通过 Issues 指出具体页码、公式或参数范围，尤其是第 04 节的互素条件和第 06 节的单点估计。

- [H. A. Helfgott, The ternary Goldbach problem](https://arxiv.org/abs/1501.05438v2)
- [Ternary Goldbach in Lean 4，所引用引理的固定版本](https://github.com/calr3/ternary-goldbach/tree/2301f04178cba29cd64c60633b0798bb71319612)
- [Cully-Hugill 与 Lee 的短区间素数估计](https://arxiv.org/abs/2103.05986v3)
- [Oliveira e Silva、Herzog 与 Pardi 的有限范围计算验证](https://doi.org/10.1090/S0025-5718-2013-02787-1)

完整的定理编号和计算说明见稿件第 9 页。
