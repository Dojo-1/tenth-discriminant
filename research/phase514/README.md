# Phase 514. Full-degree rotation and recurring correlations

## The determinant estimate

For section parameter $1\le k\le36$, degree $s$ and $n=(2k+2)s$, choose two independent uniform $s$-subsets $U,V$ of an $n$-set. Put $J=|V\setminus U|$, $v=\rho^2$ and

$$P(x)=\mathbb E[x^{s-J}(x-v)^J].$$

This polynomial is monic, including when $s=0$. Each entry between these two subsets in the tensor power of the two-dimensional rotation with entries $\sqrt x,\pm\sqrt{v-x}$ equals $x^{ks}x^{s-J}(x-v)^J$. Each column has squared norm $v^n$ and distinct columns are orthogonal. Compressing to the constant unit vector on the layer gives

$$x^{ks}|P(x)|\le v^{(k+1)s}/\binom ns,\qquad 0\le x\le v.$$

Writing $C(k)=k^k/(k+1)^{k+1}$, the binomial mode estimate bounds the reciprocal by $(n+1) C(2k+1)^s$. The finite comparison $C(2k+1)\le C(k)/2$ saves a logarithmic rate of at least 0.693 over the unshifted factor. We charge $75S$ per row before squaring and reserve 13 millionths of the comparison scale for this cost. The section, terminal, baseline gain and factorial terms contribute respectively 33880, 1310, 63843 and 24340 millionths, leaving 123360 millionths.

The coefficient at offset $j$ is $(-v)^j\mathbb E[\binom Jj]$. Its absolute value is at most $v^j\binom sj$ since $J\le s$. This preserves the Phase 512 weighted chain estimate after the falling factorials cancel. At offset $j>0$ the conjugated magnitude is at most $1/(2^j j!)$. Each fixed offset has at most one entry per row and column. The chain label $r-s$ is preserved. Thus separated blocks of the transformation have summable tails under the same growth condition as before. The following calculation concerns a different matrix.

## An obstruction for the normalized Gram matrices

This section gives an analytic application of the finite projection inequality. The shell size and projected mass estimates below are paper arguments with integer checks in shell.py. The Lean implication in Phase514Energy takes projected mass and dimension bounds as hypotheses.

For every integer $t\ge173$ use $D=t^4$, $S=\lfloor D/112\rfloor$, $m=S-1$, $\rho=\lceil0.403t^3\rceil$. Use all lattice points $z=x+it^2 y$ with $|z|\le\rho$. These are test matrices defined by the ellipse construction. No field with discriminant $-t^4$ is assumed. Use rows with $s=0$ and $r=m+2S+jt$, $0\le jt<2S$. The jet change fixes them, and each has a different chain label. Their number $N=\lceil2S/t\rceil$ is at least $t^3/57$ because $S\ge D/113$.

Normalize the real and imaginary features of $(r)_h z^{r-h}$ for $0\le h\le m$ to unit row norm, where $(r)_h$ is the falling factorial. Let $G$ be their Gram and set $E_t=N^{-1}\sum_{i\ne j}|G_{ij}|^2$, counting ordered pairs.

Write $L=\lfloor\log_2 D\rfloor+1$, $\delta=\lceil\rho^2L/S\rceil$ and $B=\rho/t^2$. The shell contains the $H$ lattice points with $\rho^2-\delta<|z|^2\le\rho^2$. We have $30\le L\le t/5$ since $1+4\log_2 t<t/5$ at 173 and the gap increases thereafter. Also $\rho\le0.404t^3$, hence $\delta\le19t^2L$.

At height $y$ put $a=\rho^2-t^4 y^2$. The two outer rows $|y|=\lfloor B\rfloor$ each contain at most $2\sqrt\delta+2$ shell points. Every remaining row contains at most $2\delta/\sqrt a+2$, by subtracting intervals and rounding. The function $(B^2-u^2)^{-1/2}$ increases on $[0,B)$. Integrating over the next unit interval for each nonnegative interior integer and doubling gives $\sum_{|y|<\lfloor B\rfloor}1/\sqrt a\le\pi/t^2$, including when $B$ is integral. Thus

$$H\le 2\pi\delta/t^2+4B+4\sqrt\delta+4\le22t\sqrt L.$$

Indeed after division the four terms are at most $38\pi/\sqrt{865}$, $1.616/\sqrt{30}$, $4\sqrt{19}$ and $4/(173\sqrt{30})$. Consequently $4H/N\le 5016/(t\sqrt{5t})<1$.

Project onto the top derivative at the shell points, using $2H$ real coordinates. Moving down one derivative multiplies the magnitude by at most $q=\rho/(2S+1)\le0.404\cdot113/(2t)$. The geometric series gives a top fraction at least $1-q^2$. Each excluded point contributes at most $\exp(-2L)\le D^{-2}$ times the top energy at $(\rho,0)$ since $r-m\ge2S$. There are at most $(2\rho+1)(2B+1)<D$ points, so projected mass is at least $(1-q^2)(1-1/D)>0.98$.

The finite projection inequality now yields

$$E_t\ge 0.98^2 N/(2H)-1\ge 0.98^2 t^2/(2508\sqrt L)-1.$$

In particular the means grow without bound and their series diverges. At $t=173$ the exact values $N=92460$, $H=1608$ give $E_t\ge26$. This rules out uniform control of this mean over the growing family at spacing $t$. It does not estimate cross-scale inner products, a fixed pair of labels, or all possible choices of gaps.

