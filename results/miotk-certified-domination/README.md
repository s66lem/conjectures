# Disproof of Miotk Conjecture 4.1

M. Miotk, *On a class of graphs with equal domination and certified domination numbers*, *Discrete Mathematics Letters* 16 (2025), 29–34, DOI [10.47443/dml.2025.085](https://doi.org/10.47443/dml.2025.085), conjectured an iff characterization for trees with equal domination and certified domination numbers.

Deleting the edge $1$–$9$ from the labelled tree $T_{12}$ leaves the star $K_{1,2}$ on $\{0,1,2\}$ and $S(\mathrm{cor}(K_2))$ on the remaining nine vertices. Both components are allowed by Conjecture 4.1, yet
$$
\gamma(T_{12})=4<5=\gamma_{\mathrm{cer}}(T_{12}).
$$
This disproves the sufficient direction. The decomposition is unique, so the same tree also refutes sufficiency if every DD2 decomposition is required to have allowed components.

## Verification and proof scope

- **Lean 4.** The [formal proof](../../lean/Conjectures/MiotkCertifiedDomination.lean) proves that $T_{12}$ is a tree, computes both minimum sizes, and proves graph isomorphisms from the connected components of the spanning forest to the two allowed models. `conjecture_4_1_disproved` gives the finite witness and `conjecture_4_1_not_iff` negates the universal equivalence.
- **Python.** The [standalone verifier](verify.py) checks uniqueness of the DD2 decomposition of $T_{12}$. It enumerates all trees up to isomorphism for $3\le n\le12$ and finds exactly one counterexample to sufficiency, at order 12. It checks both domination numbers and the allowed decomposition for the 64 parameter triples $2\le m,a\le5$, $1\le b\le4$.
- **Paper.** The [proof](PROOF.md) and [preprint](paper.pdf) prove uniqueness directly and establish the necessary direction for nontrivial trees. They construct trees $T(m,a,b)$ of order $m+2a+2b+4$ for every $m\ge2$, $a\ge2$, $b\ge1$. Deleting the joining edge gives $K_{1,m}$ and $S(\mathrm{cor}(K_2))$, while
  $$
  \gamma(T(m,a,b))=a+b+1<a+b+2=\gamma_{\mathrm{cer}}(T(m,a,b)).
  $$
- **Audit.** [`AUDIT.md`](AUDIT.md) (independent read-only Sonnet re-audit: `PASS`). Zenodo DOI pending.
