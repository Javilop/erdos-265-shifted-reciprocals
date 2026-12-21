#!/usr/bin/env python3
"""Exact finite controls for the two-shift construction. Python 3.10+."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm
import argparse


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


@lru_cache(None)
def level(n):
    """floor(100 rho^n) using rho^2 = 3 - rho, 2 rho = sqrt(13) - 1."""
    p, q = 100, 0
    for _ in range(n):
        p, q = 3*q, p-q
    root = isqrt(13*q*q)
    if q < 0:
        root = -root - 1
    k = (2*p-q+root)//2
    # Compare independently by squaring signed integers, including q = 0.
    def leq(m):
        d = 2*m - (2*p-q)
        if q >= 0:
            return d <= 0 or d*d <= 13*q*q
        return d < 0 and d*d >= 13*q*q
    check(leq(k) and not leq(k+1), 'level')
    return k


def scale(n):
    return Q(1, 1 << (24+level(n)))


def valid(n, u, T):
    A, B, C = scale(n), scale(n+1), scale(n+2)
    check(0 < A <= Q(1,4096) and 1024*B <= A and 1024*C <= B, 'scales')
    check((1 << 20)*A**3 <= B*C, 'rounding budget')
    check(A <= u <= 2*A and 0 < T < u*u, 'range')
    check(11*u*B <= 4*(u*u-T) <= 13*u*B, 'state')


def branch(n, u, T):
    """Take the floor at the smaller positive root in the denominator."""
    valid(n, u, T)
    B, C = scale(n+1), scale(n+2)
    def f(y):
        return y*y+(u-y)**2-T-3*y*C
    check(f(5*B/4) > 0 > f(7*B/4), 'bracket')
    a, b = u*u-T-3*u*C, 2*u-3*C
    d = lcm(a.denominator, b.denominator)
    p, q = int(a*d), int(b*d)
    delta = q*q-8*p*d
    check(p > 0 and delta > 0, 'discriminant')
    ceil_root = 1+isqrt(delta-1)
    m = (q-ceil_root)//(2*p)
    check(m >= 3, 'denominator size')
    # This sign check on consecutive rationals is independent of root extraction.
    check(f(u-Q(1,m)) >= 0 > f(u-Q(1,m+1)), 'bracket of the reciprocal')
    return m, m-1


def step(n, u, T, a):
    check(type(a) is int and a >= 2, 'positive integer')
    x = Q(1,a)
    check(scale(n)/2 <= x <= 2*scale(n), 'size')
    y = u-x
    S = T-Q(1,a*(a-1))
    check(S == T-x*x/(1-x), 'difference identity')
    valid(n+1, y, S)
    return y, S


U = scale(0)
V = U*U - 3*U*scale(1)


def independent_check(seq):
    """Reconstruct both residuals from partial sums. No quadratic formula."""
    s = t = Q(0)
    for n, a in enumerate(seq):
        check(type(a) is int and a >= 2 and (not n or a > seq[n-1]), 'order')
        s += Q(1,a)
        t += Q(1,a-1)
        u, v = U-s, U+V-t
        valid(n+1, u, v-u)
        check(u > 0 and v > u, 'tails')


def negative_tests(seq):
    for changed in ([1] + seq[1:], [seq[0]]*2 + seq[2:],
                    seq[:-1]+[2*seq[-1]], [seq[0]+1000000]+seq[1:]):
        try:
            independent_check(changed)
        except ValueError:
            continue
        raise RuntimeError('altered prefix accepted')


def run(depth):
    check(2 <= depth <= 16, 'depth outside 2..16')
    check(U == Q(1,2**124) and V == U**2-3*U*Q(1,2**154), 'targets')
    for n in range(1000):
        check(level(n+1) >= level(n)+10, 'growth')
        check(level(n+2)+level(n+1) <= 3*level(n)+3, 'budget')
    layer = [([],U,V)]
    for n in range(depth):
        children = []
        for seq, u, T in layer:
            choices = branch(n, u, T)
            check(len(set(choices)) == 2, 'distinct children')
            for a in choices:
                children.append((seq + [a], *step(n, u, T, a)))
        layer = children
    check(len({tuple(seq) for seq, _, _ in layer}) == 2**depth, 'prefix count')
    for seq, _, _ in layer:
        independent_check(seq)
    negative_tests(layer[0][0])
    print(f'{2**depth} distinct prefixes of length {depth}, {2**(depth+1)-2} edges')
    print('1000 index checks, two rational residuals, four altered prefixes rejected')
    print('first two choices:', *branch(0,U,V))
    print('one prefix (denominators in hexadecimal):')
    for a in layer[0][0]:
        print(hex(a))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=8)
    run(parser.parse_args().depth)
