# The Bass–Quillen conjecture in dimension five in mixed characteristic for primes at least five

For every Noetherian regular local ring $(R,\mathfrak m)$ of mixed characteristic $(0,p)$ with $\dim R\le 5$ and $p\ge 5$, every finitely generated projective module over $R[T_1,\ldots,T_s]$ is free for every finite $s$ (Theorem I). This includes $d=p=5$ in every rank, with arbitrary ramification and no assumption of excellence or Henselianity.

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py)

Qian Peng and Peiwei Wu · December 29, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

This dimension-five intermediate result is being folded into our all-dimension mixed-characteristic Bass–Quillen program. The note will remain available on GitHub only, with no separate Zenodo deposit.

## The one-variable results

Write $d=\dim R$ and $P_j(a,v)=(a^j,v)$. All rows in the table are unimodular over $R[T]$.

| Result | Hypotheses | Conclusion |
| --- | --- | --- |
| Theorem II | $d\ge 4$, any prime | For each row $u$ of length $d$, some $h\ge 1$ gives $P_{p^h}u\in eE_d(R[T])$. The exponent can depend on the row. |
| Theorem II | $d=4$, any prime | Each positive $k$ prime to $p$ induces a bijection $P_k$ on elementary orbits of four-rows. |
| Theorem III | $d=6$, $p\ge 5$ | A four-row either completes during reduction or reduces to $(1+pbZ(T),g(T),c,a+bT)$ with a nonzero nonunit constant $c$. The reduction preserves symplectic completability in both directions. |
| Theorem III | $d=6$, $p\ge 7$ | The resulting row completes symplectically if $(\widehat R/c\widehat R)[1/p]$ is regular or zero. |

The general ramified cases at $p=2,3$ in dimensions four and five and the unrestricted conjecture in dimensions at least six remain open in this paper. Section 12.3 explains how a fixed substitution can produce a singular hypersurface even for an elementary row.

## Reading the proof

- Theorem I uses §§2–8 and Appendix A. Section 6.1 constructs an integral symplectic matrix on a quadric. In §8.2, the congruence $24m\equiv1\bmod p^h$ allows a change of frame before the finite projection. Appendix A supplies elementary transitivity in length six over the five-dimensional regular base.
- Theorem II uses the lifting test in §9, the special fibres and doubles in §10, and the argument in §11. Section 11.1 gives uniform exponents for completion.
- Theorem III uses §10.4 to lift the comparison in §12. Section 12.2 removes a plane over the regular ring before restricting to the hypersurface.
- Section 13 gives separate tests for matching two given frames. None of the three theorems assumes that these tests can always be satisfied.

For background, the authors’ [dimension-four paper](https://github.com/zxcipo753/bass-quillen-conjecture-arbitrary-mixed-characteristic-regular-local-fourfolds) treats $d\le 4$ at $p\ge5$. Their [normal-crossing paper](https://github.com/zxcipo753/bass-quillen-arbitrary-dimension-ramified-mixed-characteristic-snc) imposes conditions on the ramification divisor. The proofs here include the arguments needed from this earlier work.

## Reproducing the computations

Run the following commands from this directory with Python 3.9 or later and Tectonic.

    OMP_NUM_THREADS=1 python3 -B verify.py
    tectonic main.tex

The Python program uses only the standard library. All 17 groups passed under Python 3.12.14. They test finite instances of polynomial identities, interpolation, matrix products, orders of multiplication, exponent arithmetic, and examples showing the limits of particular reductions. The geometric existence arguments, the integral frame, cancellation and the freeness theorem require mathematical review.

To check the distributed files before rebuilding, run the following command.

    shasum -a 256 -c SHA256SUMS.txt
