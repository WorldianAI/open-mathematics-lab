"""Exact independent finite checks of Barry, arXiv:2211.12637v1, Conjecture 13."""
from math import comb


def coefficients(r, n):
    # (1-(r-1)x)/(1-rx) = 1 + x/(1-rx)
    g = [1]
    for k in range(1, n+1):
        g.append(g[-1] + sum(r**i*g[k-2-i] for i in range(k-1))
                 + (g[k-2] if k >= 2 else 0)
                 + sum(g[i]*g[k-3-i] for i in range(k-2)))
    return g


def expansion(r, n, sign):
    # Sum C_k x^(3k) (A/D)^(2k+1), truncated after degree n.
    ratio = [1]
    for j in range(1, n+1):
        ratio.append((-r if j == 1 else 0) - sign*(r+1)*ratio[-1]
                     - ((r-2)*ratio[-2] if j >= 2 else 0)
                     - (r*ratio[-3] if j >= 3 else 0))

    def mul(p):
        return [sum(p[i]*ratio[j-i] for i in range(j+1)) for j in range(n+1)]

    ans = [0]*(n+1)
    power = ratio
    for k in range(n//3+1):
        for j in range(n-3*k+1):
            ans[j+3*k] += comb(2*k, k)//(k+1)*power[j]
        power = mul(mul(power))
    return ans


for r in range(-10, 11):
    g = coefficients(r, 24)
    assert expansion(r, 24, -1) == g
    assert (expansion(r, 24, 1) == g) == (r == -1)
    assert g[1] == 1 and expansion(r, 1, 1)[1] == -2*r-1
print("21 integer parameters passed through degree 24.")
