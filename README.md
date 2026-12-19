# WorldianAI · Open Mathematics Lab

## A sign correction in Barry's Conjecture 13

I formalized the generating-function part of [Paul Barry, arXiv:2211.12637v1, page 9](https://arxiv.org/pdf/2211.12637v1#page=9) in Lean 4 with AI assistance. The displayed Catalan expression agrees with the continued fraction **exactly when r = −1** over the rationals. Changing one sign makes it valid for every rational r.

This is a correction to an identity. The separate Somos‑8 recurrence for Hankel determinants on page 10 remains outside this proof. I make no priority claim.

### A one-coefficient check

At $r=2$, the continued fraction begins $1+x+3x^2+\cdots$. The printed expression begins $1-5x+\cdots$. The Catalan factor cannot change the coefficient of $x$ because its argument starts at degree three.

### The coefficient of $x$ from each display

From the continued fraction display, with $base=1-\frac{1-(r-1)x}{1-rx}x-x^2-x^3g$ and $\frac{1-(r-1)x}{1-rx}x=x+x^2+O(x^3)$, the equation $base\cdot g=1$ gives $g_0=1$, $g_1=1$ and $g_2=3$, independent of $r$.

From the printed display, the Catalan argument $x^3\frac{(1-rx)^2}{(1+(r+1)x+(r-2)x^2+rx^3)^2}$ starts at degree three, so the coefficients of $x$ and $x^2$ come from $s=\frac{1-rx}{1+(r+1)x+(r-2)x^2+rx^3}$: $s_1=-(2r+1)$ and $s_2=2r^2+2r+3$. These agree with the continued fraction only when $r=-1$ (then $s_1=1$ and $s_2=3$). With the sign correction, the same coefficients $1$ and $3$ are obtained for every $r$.

### Why the correction works

In $\mathbb{Q}[[x]]$, put $A=1-rx$. The paper starts with

$$g=\left(1-\frac{1-(r-1)x}{A}x-x^2-x^3g\right)^{-1}.$$

Clearing the denominator gives $Dg=A+x^3Ag^2$, where

$$D=A(1-x^2)-x(1-(r-1)x)=1-(r+1)x+(r-2)x^2+rx^3.$$

The paper prints a plus in front of $(r+1)x$ in both appearances of this denominator. With $C$ the ordinary Catalan generating series, the unique solution is

$$g=\frac{A}{D}C\left(x^3\left(\frac{A}{D}\right)^2\right).$$

Substitution of $C(t)=1+tC(t)^2$ gives the quadratic equation. Two solutions $g,f$ satisfy $(D-x^3A(g+f))(g-f)=0$. The first factor has constant term one and is invertible. This proves uniqueness. If the printed formula also solved the continued fraction, subtracting the two equations would give $2(r+1)xg=0$. Since $g$ has constant term one, this forces $r=-1$, which also suffices.

### Reproduce

With Lean managed by elan and Python 3, run

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true Proof.lean
python verify.py
```

[Proof.lean](Proof.lean) contains `Barry.solution` (existence and uniqueness via an equivalence) and `Barry.printed_iff` (exact exceptional parameter). Both declarations print their axioms. The Catalan identity comes from [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/PowerSeries/Catalan.lean), `PowerSeries.catalanSeries_sq_mul_X_add_one`.

[verify.py](verify.py) independently compares the continued-fraction recurrence with direct expansion using binomial Catalan numbers. It checks all integers from −10 to 10 through degree 24. The all-degree result comes from Lean.
