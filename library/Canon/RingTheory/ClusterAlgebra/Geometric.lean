import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

open MvPolynomial
open scoped MonoidAlgebra

/-- `B ∈ ℤ^{I×I}` is skew-symmetrizable: `d_i b_ij = -d_j b_ji` for some integers `d_i > 0`.
`I` is any type (in the source it is finite); the entrywise form needs no `Fintype`.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4.
Catalogue: qt-def-skew-symmetrizable-matrix. -/
def Matrix.IsSkewSymmetrizable {I : Type*} (B : Matrix I I ℤ) : Prop :=
  ∃ d : I → ℤ, (∀ i, 0 < d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)

namespace ClusterAlgebra

variable {I : Type*} [DecidableEq I]

/-- `𝕋_J` as the component of `t₀` in `𝕋_I` minus its `I ∖ J`-edges: `t ↦ t₀` moved along `t`.
See more: Fomin–Zelevinsky, Cluster algebras I, §2, unnumbered.
Catalogue: qt-def-restriction-of-an-exchange-pattern. -/
def RegularTree.inclusion (J : Set I) (t₀ : RegularTree I) (t : RegularTree J) : RegularTree I :=
  (t.1.map Subtype.val).foldr RegularTree.step t₀

/-- The map `π : 𝕋_I → 𝕋_K`, `t₀ ↦ t₀`, sending an `i`-edge to an `f i`-edge (collapsed if `none`).
The source's `π_ν` are `collapse Sum.getLeft?` and `collapse Sum.getRight?` on `𝕋_{I₁ ⊔ I₂}`;
here `f` is any partial map, injective or not, a wider family than the source's two projections.
See more: Fomin–Zelevinsky, Cluster algebras I, §2, unnumbered.
Catalogue: qt-def-direct-product-of-exchange-patterns. -/
def RegularTree.collapse {K : Type*} [DecidableEq K] (f : I → Option K) (t : RegularTree I) :
    RegularTree K :=
  t.1.foldr (fun a s => (f a).elim s (RegularTree.step · s)) RegularTree.root

/-- The relators of (5.1), written additively. For every path `t₁ —i— t₂ —j— t₃ —i— t₄` with
`i ≠ j`: `p_i(t₁) p_i(t₃) p_j(t₃)^{[b_ji(t₃)]₊} = p_i(t₂) p_i(t₄) p_j(t₂)^{[b_ji(t₂)]₊}`.
See more: Fomin–Zelevinsky, Cluster algebras I, p. 17-18, unnumbered.
Catalogue: qt-def-universal-coefficient-group. -/
def universalRelators (B : RegularTree I → Matrix I I ℤ) :
    Set (FreeAbelianGroup (RegularTree I × I)) :=
  {r | ∃ (t : RegularTree I) (i j : I), i ≠ j ∧
    let p : RegularTree I → I → FreeAbelianGroup (RegularTree I × I) := fun s k => .of (s, k)
    let t₂ := t.step i; let t₃ := t₂.step j; let t₄ := t₃.step i
    r = p t i + p t₃ i + max (B t₃ j i) 0 • p t₃ j - p t₂ i - p t₄ i - max (B t₂ j i) 0 • p t₂ j}

/-- The universal coefficient group of `(B(t))_t`: abelian, on the `p_i(t)`, relations (5.1).
`B` is any family of matrices; the source fixes one satisfying (1)–(2) of its Proposition 4.3.
Not claimed: that the group is free abelian (Proposition 5.2), or torsion-free.
See more: Fomin–Zelevinsky, Cluster algebras I, p. 17-18, unnumbered.
Catalogue: qt-def-universal-coefficient-group. -/
abbrev UniversalCoefficientGroup (B : RegularTree I → Matrix I I ℤ) : Type _ :=
  Multiplicative (FreeAbelianGroup (RegularTree I × I) ⧸ AddSubgroup.closure (universalRelators B))

/-- The generator `p_j(t)` of the universal coefficient group.
See more: Fomin–Zelevinsky, Cluster algebras I, p. 17-18, unnumbered.
Catalogue: qt-def-universal-coefficient-group. -/
def UniversalCoefficientGroup.gen (B : RegularTree I → Matrix I I ℤ) (t : RegularTree I)
    (j : I) : UniversalCoefficientGroup B :=
  Multiplicative.ofAdd (QuotientAddGroup.mk (FreeAbelianGroup.of (t, j)))

namespace ExchangePattern

variable {P : Type*} [CommGroup P] [IsDomain (ℤ[P])]

/-- The exchange matrix `B(t)`: `b_ij(t)` is the `x_i`-exponent of `M_j(t)` minus that of `M_j(t')`
on the edge `t —j— t'`; the coefficients `p_j(t)` are not read.
`I` is any type, with no finiteness assumption; in the source `I` is finite and `B(t)` is
the `n × n` integer matrix.
See more: Fomin–Zelevinsky, Cluster algebras I, §4, p. 13-14, equations (4.1)-(4.2).
Catalogue: qt-con-exchange-matrix-of-a-cluster-algebra. -/
def exchangeMatrix (M : ExchangePattern P I) (t : RegularTree I) : Matrix I I ℤ :=
  Matrix.of fun i j => ((M.mono t j).exp i : ℤ) - (M.mono (t.step j) j).exp i

/-- The restriction of `M` from `I` to `J` at the component of `t₀`: `M'_j(t) = M_j(ι t)`, `j ∈ J`,
over `P' = P × ⟨x_i : i ∉ J⟩`, the factor `∏_{i ∉ J} x_i^{b_i}` moving into the coefficient.
Not claimed: that it satisfies (2.4)–(2.7), that is, that
it is the `mono` of an `ExchangePattern` over `P'` (asserted in the source;
See more: Fomin–Zelevinsky, Cluster algebras I, §2, unnumbered.
Catalogue: qt-def-restriction-of-an-exchange-pattern. -/
noncomputable def restrictMono (M : ExchangePattern P I) (J : Set I) (t₀ : RegularTree I)
    (t : RegularTree J) (j : J) : ExchangeMonomial (P × Multiplicative (↥Jᶜ →₀ ℤ)) J :=
  let m := M.mono (RegularTree.inclusion J t₀ t) j
  ⟨(m.coeff, .ofAdd ((m.exp.subtypeDomain (· ∈ Jᶜ)).mapRange (fun n : ℕ => (n : ℤ)) rfl)),
    m.exp.subtypeDomain (· ∈ J)⟩

/-- The direct product `M₁ × M₂` on `𝕋_{I₁ ⊔ I₂}` over `P₁ × P₂`: `M_i(t) = M_i(π_ν t)` for
`i ∈ I_ν`, where `π_ν` collapses the edges labelled outside `I_ν`.
Not claimed: that it satisfies (2.4)–(2.7), that is, that
it is the `mono` of an `ExchangePattern` over `P₁ × P₂` (⸢checked directly⸣ in the source;
See more: Fomin–Zelevinsky, Cluster algebras I, §2, unnumbered.
Catalogue: qt-def-direct-product-of-exchange-patterns. -/
noncomputable def prodMono {P₂ I₂ : Type*} [CommGroup P₂] [IsDomain (ℤ[P₂])]
    [DecidableEq I₂] (M₁ : ExchangePattern P I) (M₂ : ExchangePattern P₂ I₂)
    (t : RegularTree (I ⊕ I₂)) : I ⊕ I₂ → ExchangeMonomial (P × P₂) (I ⊕ I₂)
  | .inl i => let m := M₁.mono (t.collapse Sum.getLeft?) i; ⟨(m.coeff, 1), m.exp.mapDomain .inl⟩
  | .inr i => let m := M₂.mono (t.collapse Sum.getRight?) i; ⟨(1, m.coeff), m.exp.mapDomain .inr⟩

variable {I' : Type*} [IsDomain (MonoidAlgebra ℤ (TropicalSemifield I'))]

/-- The coefficient matrix `C(t)` over `Trop(p_i : i ∈ I')`: `c_ij(t)` is the `p_i`-exponent of
`p_j(t)` minus that of `p_j(t')` on the edge `t —j— t'`.
It is defined for every pattern over `TropicalSemifield I'`, normalized or not, and for every
`I'`; the source has `I'` finite and the pattern of geometric type (proof of Proposition 5.8).
Not claimed: (5.7), `p_j(t) = ∏ p_i^{[c_ij(t)]₊}`, which needs normalization, and (5.8).
See more: Fomin–Zelevinsky, Cluster algebras I, p. 20, unnumbered.
Catalogue: qt-def-extended-exchange-matrix. -/
def coefficientMatrix (M : ExchangePattern (TropicalSemifield I') I) (t : RegularTree I) :
    Matrix I' I ℤ :=
  Matrix.of fun i j =>
    Tropical.untrop ((M.mono t j).coeff i) - Tropical.untrop ((M.mono (t.step j) j).coeff i)

/-- The extended exchange matrix `B̃(t)`, rows `I ⊔ I'`: `B(t)` (`toRows₁`) over `C(t)`.
It is formed from a pattern over `TropicalSemifield I'`, not from an abstract pair of families
`(B(t), C(t))`; for such a pair use `Matrix.fromRows`. Not claimed: that the `B̃(t)` are related
by the mutation rule (4.3), which the source has for patterns of geometric type only.
See more: Fomin–Zelevinsky, Cluster algebras I, p. 20, unnumbered.
Catalogue: qt-def-extended-exchange-matrix. -/
def extendedExchangeMatrix (M : ExchangePattern (TropicalSemifield I') I) (t : RegularTree I) :
    Matrix (I ⊕ I') I ℤ :=
  Matrix.fromRows (M.exchangeMatrix t) (M.coefficientMatrix t)

/-- A pattern over `Trop(p_i : i ∈ I')`, `I'` finite, is of geometric type if it is normalized and
every `p_j(t)` is a monomial in the `p_i` with nonnegative exponents. Finiteness of `I'` makes
`TropicalSemifield I'` the group `Trop(p_i)` generated by the `p_i`, so that every coefficient is a
monomial in them.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 5.7.
Catalogue: qt-def-exchange-pattern-cluster-algebra-of-geometric-type. -/
@[nolint unusedArguments]
def IsGeometricType [Finite I'] (M : ExchangePattern (TropicalSemifield I') I) : Prop :=
  M.IsNormalized ∧ ∀ t j i, 0 ≤ Tropical.untrop ((M.mono t j).coeff i)

/-- The cluster algebra `𝒜(B̃)` of geometric type (ground ring `ℤ[p_i : i ∈ I']`, `I'` finite): the
subring of `F` generated by the cluster variables `x_j(t)` and the generators `p_i`, `i ∈ I'`.
It is a function of the pattern `M`, not of `B̃`; `_hM` is not read by the body and keeps the
definition to the source's patterns of geometric type. Not claimed: the passage `B̃ ↦ M(B̃)`
(Corollary 5.9), or that the principal part of `B̃(t)` is skew-symmetrizable.
See more: Fomin–Zelevinsky, Cluster algebras I, p. 20, unnumbered.
Catalogue: qt-def-cluster-algebra-of-geometric-type. -/
noncomputable def geometricClusterAlgebra [DecidableEq I'] [Finite I']
    (M : ExchangePattern (TropicalSemifield I') I) (_hM : M.IsGeometricType) :
    Subring (AmbientField (TropicalSemifield I') I) :=
  Subring.closure ((Set.range fun i : I' =>
    algebraMap _ _ (MonoidAlgebra.of ℤ _ (TropicalSemifield.gen i))) ∪ ⋃ t, Set.range (M.cluster t))

end ExchangePattern

/-- The caterpillar `𝕋_{n,m} ⊂ 𝕋_n` (`m ≥ 1`) of the reduced path `t_tail —k₀— s₁ — ⋯ — s_m —k_m—
t_head`: the spine `s₁, …, s_m` and all its neighbours, the spine oriented towards `t_head`.
`I` is any type (in the source it has `n` elements); `label_ne` and `one_le` force `n ≥ 2`.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, Figure 2.
Catalogue: qt-con-the-caterpillar-tree-tn-m-its-spine-and-the-endpoints-thead. -/
structure CaterpillarTree (I : Type*) (m : ℕ) where
  /-- The endpoint `t_tail`. -/ tail : RegularTree I
  /-- The label `k_l` of the `l`-th edge of the path. -/ label : Fin (m + 1) → I
  /-- The path is reduced. -/ label_ne : ∀ l : Fin m, label l.castSucc ≠ label l.succ
  /-- `m ≥ 1`. -/ one_le : 1 ≤ m

namespace CaterpillarTree

variable {m : ℕ} (c : CaterpillarTree I m)

/-- The `l`-th vertex of the path: `t_tail` at `0`, `s_l` for `1 ≤ l ≤ m`, `t_head` at `m + 1`.
For `l > m + 1` it is `t_head` again: the list of labels is exhausted.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, Figure 2.
Catalogue: qt-con-the-caterpillar-tree-tn-m-its-spine-and-the-endpoints-thead. -/
def vertex (l : ℕ) : RegularTree I :=
  ((List.ofFn c.label).take l).foldl (fun t i => t.step i) c.tail

/-- The spine `{s₁, …, s_m}`: the `m` vertices of degree `n`.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, Figure 2.
Catalogue: qt-con-the-caterpillar-tree-tn-m-its-spine-and-the-endpoints-thead. -/
def spine : Set (RegularTree I) := Set.range fun k : Fin m => c.vertex (k.1 + 1)

/-- The endpoint `t_head`, joined to the last spine vertex `s_m`.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, Figure 2.
Catalogue: qt-con-the-caterpillar-tree-tn-m-its-spine-and-the-endpoints-thead. -/
def head : RegularTree I := c.vertex (m + 1)

/-- The vertices of `𝕋_{n,m}`: the spine together with every neighbour of a spine vertex.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, Figure 2.
Catalogue: qt-con-the-caterpillar-tree-tn-m-its-spine-and-the-endpoints-thead. -/
def vertices : Set (RegularTree I) := c.spine ∪ {t | ∃ s ∈ c.spine, ∃ i, t = s.step i}

/-- Generalised exchange polynomials on `𝕋_{n,m}` over `ℤ_{≥0}P`: `poly k i` on the `i`-edge at
`s_{k+1}`, with (3.1), and (3.2) with `C = laurent.1 / x^laurent.2` on each `s_{k+1} —j→ s_{k+2}`.
A `C` is stored only for the instances of (3.2): `k + 1 < m` and `i ≠ j = k_{k+1}`.
`laurent` is a chosen fraction: `(f, a)` and `(f · x^b, a + b)` give the same `C` and are
different terms. Torsion-freeness of `P` is `[IsDomain ℤ[P]]`, as for `ExchangePattern`.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, conditions (3.1)-(3.2).
Catalogue: qt-def-generalised-exchange-polynomials-on-the-caterpillar-tree. -/
structure ExchangeData (P : Type*) [CommGroup P] [IsDomain (ℤ[P])] where
  /-- The polynomial on the `i`-edge at `s_{k+1}`. -/ poly : Fin m → I → MvPolynomial I (ℤ[P])
  /-- An edge joining two spine vertices carries one polynomial. -/
  poly_eq : ∀ k k' i, c.vertex (k'.1 + 1) = (c.vertex (k.1 + 1)).step i → poly k' i = poly k i
  /-- Coefficients in `ℤ_{≥0}P`. -/ nonneg : ∀ k i α g, 0 ≤ ((poly k i).coeff α).coeff g
  /-- Exchange polynomials are nonzero. -/ ne_zero : ∀ k i, poly k i ≠ 0
  /-- (3.1): no `x_j` on a `j`-edge. -/ degreeOf_self : ∀ k j, degreeOf j (poly k j) = 0
  /-- (3.1): not divisible by any `x_i`. -/ not_X_dvd : ∀ k i j, ¬ X i ∣ poly k j
  /-- `C` of (3.2) on `s_{k+1} —j→ s_{k+2}` and `i ≠ j`: numerator, exponent of the denominator. -/
  laurent : ∀ (k : Fin m) (_ : k.1 + 1 < m) (i : I), i ≠ c.label ⟨k.1 + 1, by omega⟩ →
    MvPolynomial I (ℤ[P]) × (I →₀ ℕ)
  /-- `C` has coefficients in `ℤ_{≥0}P`. -/
  laurent_nonneg : ∀ k h i hi α g, 0 ≤ (((laurent k h i hi).1).coeff α).coeff g
  /-- (3.2): `R = C · P|_{x_j ← Q₀/x_j}` with `Q₀ = Q|_{x_i = 0}`, read in the ambient field. -/
  spine_rel : ∀ (k : Fin m) (h : k.1 + 1 < m) (i : I) (hi : i ≠ c.label ⟨k.1 + 1, by omega⟩),
    let j := c.label ⟨k.1 + 1, by omega⟩; let x := AmbientField.var (P := P) (I := I)
    let σ := aeval (Function.update x j (aeval (Function.update x i 0) (poly k j) / x j))
    aeval x (poly ⟨k.1 + 1, h⟩ i) * aeval x (monomial (laurent k h i hi).2 1) =
      aeval x (laurent k h i hi).1 * σ (poly k i)

/-- The ground ring `A ⊂ ℤP` generated by the coefficients of `P(t_base)`, `t_base = s₁`, and of
the `C` arising in (3.2).
See more: Fomin–Zelevinsky, Cluster algebras I, §3, conditions (3.1)-(3.2).
Catalogue: qt-def-generalised-exchange-polynomials-on-the-caterpillar-tree. -/
noncomputable def ExchangeData.groundRing {P : Type*} [CommGroup P] [IsDomain (ℤ[P])]
    (E : c.ExchangeData P) : Subring (ℤ[P]) :=
  Subring.closure ((⋃ i, ((E.poly ⟨0, c.one_le⟩ i).coeffs : Set _)) ∪
    ⋃ k, ⋃ h, ⋃ i, ⋃ hi, (((E.laurent k h i hi).1).coeffs : Set _))

variable {c} in
/-- The exchange polynomial on the `l`-th edge `vertex l —k_l— vertex (l + 1)` of the path: read at
`s_{l+1}` for `l < m`, and at `s_m` for the edge to `t_head`.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, conditions (3.1)-(3.2).
Catalogue: qt-def-generalised-exchange-polynomials-on-the-caterpillar-tree. -/
noncomputable def ExchangeData.pathPoly {P : Type*} [CommGroup P] [IsDomain (ℤ[P])]
    (E : c.ExchangeData P) (l : Fin (m + 1)) : MvPolynomial I (ℤ[P]) :=
  if h : l.1 < m then E.poly ⟨l.1, h⟩ (c.label l)
  else E.poly ⟨m - 1, by have := c.one_le; omega⟩ (c.label l)

variable {c} in
/-- The cluster `x(vertex l)` along the path `t_tail — s₁ — ⋯ — s_m — t_head`, from
`x(t_tail) = (x_i)` by `x_k(t) x_k(t') = P(x(t))` on each edge `t —k,P— t'`.
The field `F` is `AmbientField P I`, that is `F(t_tail)`. Not defined: the clusters at the
leaves of `𝕋_{n,m}` off the path, each one exchange from a spine vertex; Theorem 3.2 of the
source does not use them.
See more: Fomin–Zelevinsky, Cluster algebras I, §3, unnumbered, before Theorem 3.2.
Catalogue: qt-def-generalised-exchange-polynomials-on-the-caterpillar-tree. -/
noncomputable def ExchangeData.cluster {P : Type*} [CommGroup P] [IsDomain (ℤ[P])]
    (E : c.ExchangeData P) : Fin (m + 2) → I → AmbientField P I :=
  Fin.induction AmbientField.var fun l x =>
    Function.update x (c.label l) (aeval x (E.pathPoly l) / x (c.label l))

end CaterpillarTree

end ClusterAlgebra
