# Bary-Soroker and Fehm, Question IV in characteristic three

Catalog problem `ARXM-30047` asks whether ample, virtually ample, and weakly ample fields define distinct classes. Section 5 of Bary-Soroker and Fehm's survey poses the question. [arXiv:1106.1310v1](https://arxiv.org/abs/1106.1310v1)

There is a countable field $K$ of characteristic three such that every geometrically integral $K$-curve has infinitely many points over a quadratic extension of $K$. Each finite extension of $K$ has a smooth projective geometrically integral curve with finitely many and at least one rational point, so $K$ has no ample finite extension. A second tower gives a countable non-ample field with an ample quadratic extension, a separation first proved by Srinivasan. [arXiv:1810.05184v1](https://arxiv.org/abs/1810.05184v1)

## Scope

- [Lean 4](../../lean/Conjectures/BarySorokerFehmWeaklyAmple.lean) proves the polynomial, square-class, and quadratic fixed-field calculations, point acquisition by projection, and regularity of the tower union. Its strictness theorem derives the inclusions and separations from explicit tower data for point acquisition and stabilization, the existence of smooth points over finite extensions, and permanence of ampleness.
- The [paper](paper.pdf) proves the geometric construction, including factorization of rational maps from a product, genus bounds and ramification for $y^2=x^{6m+1}+1$, multiquadratic degree growth, and both field separations. It uses the standard permanence of ampleness under algebraic extension. [TeX source](paper.tex)
- The [Python verifier](verify.py) uses exact arithmetic over $\mathbb F_3$ to check initial segments of the schedule, prime valuation witnesses, and obstruction curves. Run it with `python -O -W error verify.py`.
