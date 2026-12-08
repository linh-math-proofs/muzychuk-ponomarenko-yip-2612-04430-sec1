# Every direction graph is a $\mathrm{CI}$-graph with respect to $T \rtimes Z$

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Muzychuk, Ponomarenko, and Yip (arXiv:2612.04430) established that when $q \to \infty$ through prime powers, almost all direction graphs $X(\mathbb{F}_q, D)$ on the vector space $\mathbb{F}_q^2$ are $\mathrm{CI}$-graphs over the group $G = T \rtimes Z$ of translations and nonzero scalar multiplications, and asked in Section 1 whether every direction graph is a $\mathrm{CI}$-graph. We prove that this holds for every finite field $\mathbb{F}_q$ and every subset $D \subseteq \PG(1, \mathbb{F}_q)$. Our proof yields a deterministic polynomial-time isomorphism test for Problem A whose exponent does not depend on the field degree.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
