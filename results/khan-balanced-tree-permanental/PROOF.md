# Proofs

Throughout, φ(G; x) = per(xI − Q(G)), Q(G) = D(G) + A(G), and d ≥ 3, c = d − 1.

## 1. Weighted principal permanents

For a graph G, a vertex set S, and weights a, b on vertices, let Z(S; a, b) be the permanent of the S × S matrix with diagonal entries a(v) and off-diagonal entries b(v) in column v for every edge, 0 otherwise. Then φ(G) = Z(V; x − deg, −1). A permutation σ contributes ∏_v (a(v) if σ(v) = v, else b(v)·[σ(v) ~ v]).

**Lemma 1.1 (removal).** If b(v) = 0, or v has no neighbour in S, then Z(S) = a(v)·Z(S − v).

*Proof.* Only permutations fixing v contribute, and they contribute a(v) times a term of Z(S − v). ∎

**Lemma 1.2 (leaf expansion).** If ℓ ∈ S has exactly one neighbour u in S, then
Z(S) = a(ℓ)Z(S − ℓ) + b(ℓ)b(u)Z(S − ℓ − u).

*Proof.* A contributing permutation either fixes ℓ, or maps ℓ to u. In the second case its preimage of ℓ is a neighbour of ℓ, so it is u, and σ swaps ℓ and u. Composing with the transposition (ℓ u) identifies these permutations with the permutations of S − ℓ − u. ∎

**Lemma 1.3 (leaf elimination).** Under the hypothesis of 1.2,
Z(S; a, b) = Z(S − ℓ; a', b'), where a'(u) = a(u)a(ℓ) + b(u)b(ℓ), b'(u) = b(u)a(ℓ), and a', b' agree with a, b elsewhere.

*Proof.* Z is linear in the column of u. That column of the new matrix is a(ℓ) times the old column plus b(u)b(ℓ) times the unit vector e_u. The unit vector term gives Z(S − ℓ − u), so the right side equals the right side of 1.2. ∎

Iterating 1.3 over a set T of leaves, each with its unique neighbour outside T and all with data (A, B), a vertex u that receives t leaves gets
(a(u)A^t + t·b(u)·B·A^{t−1}, b(u)A^t).

**Lemma 1.4 (scaling).** Multiplying both a(v) and b(v) by λ(v) multiplies Z(S) by ∏_{v∈S} λ(v).

**Lemma 1.5 (nonvanishing on forests).** Let S induce a forest, b ≡ −1, and let all Re a(v) (v ∈ S) be nonzero with a common sign. Then Z(S) ≠ 0.

*Proof.* Induction on |S|. Pick v with at most one neighbour in S (every finite forest has one). If v is isolated, use 1.1. Otherwise eliminate v into its neighbour u by 1.3. The new pair at u is (a(u)a(v) + 1, −a(v)) = a(v)·(a(u) + 1/a(v), −1). Since Re(1/z) = Re z/|z|², the real part of a(u) + 1/a(v) keeps the sign. Apply 1.4 and the induction hypothesis. ∎

## 2. Degrees from φ

Let ψ(G; x) = per(I − xQ) = x^n φ(G; 1/x) = Z(V; 1 − deg·x, −x). Since ψ(0) = 1, φ is monic of degree n = |V|, and equal φ give equal ψ.

Every non-identity permutation moves at least two vertices, so x² divides ψ − ∏_v(1 − d_v x). Hence the coefficient of x in ψ is −S₁, where S_k = Σ_v d_v^k.

**Lemma 2.1.** For a forest, 2ψ ≡ 2∏_v(1 − d_v x) + x²·D (mod x⁴), where D = Σ_{(u,w) ordered edge} ∏_{v ≠ u, w}(1 − d_v x).

*Proof.* Induction on vertex sets by Lemma 1.2: removing a leaf ℓ with neighbour u gives D(S) = (1 − d_ℓ x)D(S − ℓ) + 2∏_{S−ℓ−u}, and x²Z(S − ℓ − u) ≡ x²∏_{S−ℓ−u} (mod x⁴). The isolated case is similar. ∎

Reading off coefficients 2 and 3 (with D(0) = S₁ and D′(0) = −S₁² + 2S₂):
2[x²]ψ = S₁² − S₂ + S₁ and 6[x³]ψ = −(S₁³ − 3S₁S₂ + 2S₃) − 3(S₁² − 2S₂).

**Lemma 2.2.** If G is connected and φ(G) = φ(T(h, d)), then G is a tree whose degrees all lie in {1, d}, and G and T(h, d) have the same number of leaves.

*Proof.* Equal [x]ψ gives equal edge counts, so G has n − 1 edges and is a tree. Lemma 2.1 then gives equal S₁, S₂, S₃. The sum Σ_v (d_v − 1)(d_v − d)² is a fixed linear combination of S₃, S₂, S₁ and n. It vanishes for T(h, d), and every term is nonnegative for G since d_v ≥ 1. So every d_v ∈ {1, d}. The leaf count k satisfies k + d(n − k) = S₁, so it is determined by φ. ∎

## 3. Problem 5.1 for connected graphs

Let s_{−1} = 1, s_0 = x − 1, s_j = (x − d)s_{j−1} + c·s_{j−2}. Let (A_0, B_0) = (x − 1, −1) and (A_{j+1}, B_{j+1}) = ((x − d)A_j^c − c·B_jA_j^{c−1}, −A_j^c). These are the data of a vertex carrying a complete c-ary tree of height j once that tree is eliminated by 1.3. Induction gives A_j s_{j−1} = −B_j s_j, A_j ≠ 0, B_j ≠ 0.

**Facts about s_j.** s_j is monic of degree j + 1, so it has a complex root. Consecutive s_j have no common root: a common root of s_j and s_{j−1} would be a root of s_{j−2}, and so on down to s_{−1} = 1. On the line Re x = d, the ratio s_j/s_{j−1} = (x − d) + c/(s_{j−1}/s_{j−2}) has positive real part by induction, so no root of s_j lies on that line.

**Layers.** For a tree G with degrees in {1, d}, let S_0 = V and let S_{j+1} be the vertices of S_j with at least two neighbours in S_j. Let L_j = S_j − S_{j+1}. Each G[S_j] is connected, because a path between two vertices of S_{j+1} uses no vertex of degree ≤ 1. Call S_j *regular* if every vertex of S_j has 1 or d neighbours in S_j.

If S_0, …, S_j are regular and S_{j+1} ≠ ∅, eliminate L_0, …, L_{j−1} by 1.3. Then φ(G) = Z(S_j; data_j), where leaves of G[S_j] carry (A_j, B_j) and all other vertices carry (x − d, −1).

**Lemma 3.1 (stage).** Assume S_0, …, S_j are regular and |S_{j+1}| ≥ 2. Let ρ be a root of s_j, and let q_j be the number of vertices of S_{j+1} adjacent to L_j. Then

mult_ρ φ(G) = |L_j|·mult_ρ B_j + (|L_j| − q_j)·mult_ρ s_j.

*Proof.* Each ℓ ∈ L_j has exactly one neighbour in S_j, and it lies in S_{j+1}. Eliminate L_j. A vertex u ∈ S_{j+1} receiving t ≥ 1 leaves gets ((x − d)A^t − tBA^{t−1}, −A^t). Multiply this pair by s_{j−1}^t and use A s_{j−1} = −B s_j. The pair becomes (−1)^tB^t s_j^{t−1}·((x − d)s_j + t·s_{j−1}, −s_j).

By 1.4, s_{j−1}^{|L_j|}·φ = ±B_j^{|L_j|}·s_j^{|L_j|−q_j}·Z′. Evaluating Z′ at ρ, every vertex adjacent to L_j has b = 0 and a = t·s_{j−1}(ρ) ≠ 0, so it can be removed by 1.1. What remains is Z(K; ρ − d, −1) on a forest K, nonzero by 1.5 since Re(ρ − d) ≠ 0. Finally s_{j−1}(ρ) ≠ 0. ∎

**Lemma 3.2 (counting).** Under the hypotheses of 3.1, q_j ≤ |L_j| ≤ c·q_j. Equality |L_j| = c·q_j holds if and only if S_{j+1} is regular, and then |L_{j+1}| = q_j.

*Proof.* Each vertex u ∈ S_{j+1} has d neighbours in S_j and at least one neighbour in S_{j+1} (connectivity, |S_{j+1}| ≥ 2). So u has at most c neighbours in L_j, and Σ_u t_u = |L_j|. Equality forces t_u ∈ {0, c}, i.e. u has d or 1 neighbours in S_{j+1}. ∎

**Theorem A.** If h ≥ 2, d ≥ 3, G is connected and φ(G) = φ(T(h, d)), then G ≅ T(h, d).

*Proof.* By 2.2, G is a tree with degrees in {1, d}, with |S_0| and |L_0| equal to those of T = T(h, d). In T, S_j is T(h − j, d), so S_j is regular for j ≤ h − 1, and |S_{j+1}| ≥ d + 1 for j ≤ h − 2.

Induct on j ≤ h − 2. Assume S_0, …, S_j of G are regular and |S_i|, |L_i| agree with T for i ≤ j. Lemma 3.1 at a root of s_j, for G and for T, gives q_j(G) = q_j(T), because mult_ρ s_j ≥ 1. Lemma 3.2 for T gives c·q_j = |L_j|, hence S_{j+1} of G is regular and |L_{j+1}| agrees.

Finally |S_h(G)| = |S_h(T)| = 1. Both trees are rebuilt from a single vertex by attaching, at layer j, exactly d − deg_{S_{j+1}}(v) leaves to each v ∈ S_{j+1}. An isomorphism S_{j+1}(G) → S_{j+1}(T) therefore extends to S_j, layer by layer, and gives G ≅ T. ∎

*Scope.* The disconnected case of Problem 5.1 is open except for T(3, 3).

## 4. Theorem 4.9 is false

Let G₄₉ = K_{1,3} ∪ H on 22 vertices, with edges

0-1, 0-2, 0-3, 4-5, 5-6, 6-7, 7-4, 5-9, 6-10, 7-8, 8-11, 8-12, 4-13, 9-14, 9-15, 10-16, 10-17, 11-18, 11-19, 12-20, 12-21.

It has degree sequence 3¹⁰1¹², like T(3, 3), and it is disconnected: {0, 1, 2, 3} is a component.

Apply Lemma 3.1 at ρ = 1, with (A, B) = (x − 1, −1), s = x − 1, s′ = 1, and the 12 leaves as L. The vertices adjacent to leaves are 0, 4, 9, 10, 11, 12, so q = 6. The rest, K = {5, 6, 7, 8}, induces the path 5-6-7-8, and Re(1 − 3) < 0. Hence SD(G₄₉) = 12 − 6 = 6.

The same computation for T(3, 3) gives 12 leaves and 6 quasi-pendant vertices, and K is the root with its 3 children, a star. So SD(T(3, 3)) = 6. This contradicts the paper's claim SD(G) < SD(T(h, d)).

## 5. Problem 5.2: no, for every d ≥ 3

For a graph F with maximum degree at most d, let L_d(F) attach d − deg v new leaves to every vertex v. Eliminating these leaves by 1.3 turns φ(L_d(F)) into Z(F; α(deg_F v), β(deg_F v)), where

α(k) = (x − d)(x − 1)^{d−k} + (d − k)(x − 1)^{d−k−1}, β(k) = −(x − 1)^{d−k}.

Let A₁₃ and B₁₃ be the trees with edges

- A₁₃: 0-1 0-8 1-2 1-6 2-3 2-5 3-4 6-7 8-9 8-12 9-10 10-11,
- B₁₃: 0-1 0-6 0-12 1-2 2-3 2-5 3-4 6-7 6-10 7-8 8-9 10-11.

Both have degree sequence 3³2⁵1⁵. Twelve leaf eliminations reduce each Z to an explicit polynomial in six independent variables α(1), α(2), α(3), β(1), β(2), β(3). The two polynomials coincide (checked by `ring` in Lean and by matching profiles in `verify.py`). Hence φ(L_d(A₁₃)) = φ(L_d(B₁₃)) for every d ≥ 3.

Both are trees on 13 + (13d − 24) = 13d − 11 vertices, with every non-leaf vertex of degree d. They are not isomorphic. An isomorphism preserves degrees, so it maps the core (degree d) onto the core. It then restricts to an isomorphism A₁₃ → B₁₃. But A₁₃ has a degree-3 vertex (8) carrying both a pendant leaf (12) and a pendant path 9-10-11, and B₁₃ has no such vertex.
