import Canon.AlgebraicTopology.IntersectionHomology.Basic
import Canon.Geometry.Manifold.GenericMap.Chambering
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Locally conical stratified spaces

A stratified space of dimension `n` with smooth strata is locally conical if it is, near each of
its points, the product of some `ℝᵏ` with finitely many open cones on locally conical stratified
spaces of smaller dimension, by a homeomorphism that respects the filtrations and is a
diffeomorphism on each stratum.

## Main definitions

* `StratifiedSpace.IsLocallyConical`: locally conical stratified spaces, by recursion on the
  dimension.
* `StratifiedSpace.ConicalModel n`: the bases of the cones of a local model of dimension `n`.
* `StratifiedSpace.IsLocallyConicalWith`: being locally conical with respect to a system of
  local models.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace PointedOpenCone

/-- Coordinates on the `d`-dimensional stratum of the cone on `P`: the cone point for `d = 0`,
and for `d = e + 1` the height `v 0` followed by the coordinates of the chart at `c` of the
`e`-dimensional stratum of `P`. -/
def stratumParam {P : Type u} [TopologicalSpace P] {l : ℕ} (T : StratifiedSpace P l) :
    (d : ℕ) → (∀ e, d = e + 1 → Set.filtrationStratum T.skeleton e) → (Fin d → ℝ) →
      PointedOpenCone P
  | 0, _, _ => apex
  | e + 1, c, v =>
    letI := T.chartedSpace e
    if h : v 0 ∈ Ioo 0 1 then
      Quotient.mk _ (Sum.inr
        (((chartAt (EuclideanSpace ℝ (Fin e)) (c e rfl)).symm (WithLp.toLp 2 (Fin.tail v)) : P),
          ⟨v 0, h.1.le, h.2⟩))
    else apex

/-- Where `stratumParam` is a parametrisation. -/
def stratumParamDomain {P : Type u} [TopologicalSpace P] {l : ℕ} (T : StratifiedSpace P l) :
    (d : ℕ) → (∀ e, d = e + 1 → Set.filtrationStratum T.skeleton e) → Set (Fin d → ℝ)
  | 0, _ => univ
  | e + 1, c =>
    letI := T.chartedSpace e
    {v | v 0 ∈ Ioo 0 1 ∧
      WithLp.toLp 2 (Fin.tail v) ∈ (chartAt (EuclideanSpace ℝ (Fin e)) (c e rfl)).target}

end PointedOpenCone

namespace StratifiedSpace

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The homeomorphism `e` is an isomorphism of stratified spaces between the part `V` of `S`
and the product of `ℝᵏ` and the open cones on the stratified spaces `T i`: it matches the two
filtrations and, in the coordinates of the strata of the product, its inverse is on each stratum
smooth with injective differential, and hence, the dimensions being equal, a diffeomorphism. -/
def IsProductConeIso (S : StratifiedSpace X n) (k : ℕ) {m : ℕ} {dim : Fin m → ℕ}
    {P : Fin m → Type u} [∀ i, TopologicalSpace (P i)]
    (T : ∀ i, StratifiedSpace (P i) (dim i)) {V : Set X}
    (e : V ≃ₜ (Fin k → ℝ) × (∀ i, PointedOpenCone (P i))) : Prop :=
  (∀ (j : ℕ) (v : V), (v : X) ∈ S.skeleton j ↔ ∃ d : Fin m → ℕ, k + ∑ i, d i ≤ j ∧
    ∀ i, (e v).2 i ∈ PointedOpenCone.skeleton (T i).skeleton (d i)) ∧
  ∀ (d : Fin m → ℕ)
    (c : ∀ i e', d i = e' + 1 → Set.filtrationStratum (T i).skeleton e')
    (z : (Fin k → ℝ) × (∀ i, Fin (d i) → ℝ)),
    (∀ i, z.2 i ∈ PointedOpenCone.stratumParamDomain (T i) (d i) (c i)) →
    letI := S.chartedSpace (k + ∑ i, d i)
    ∃ g : (Fin k → ℝ) × (∀ i, Fin (d i) → ℝ) →
        Set.filtrationStratum S.skeleton (k + ∑ i, d i),
      (∀ᶠ w in 𝓝 z, (g w : X) = e.symm
        (w.1, fun i => PointedOpenCone.stratumParam (T i) (d i) (c i) (w.2 i))) ∧
      ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (∀ i, Fin (d i) → ℝ)) (𝓡 (k + ∑ i, d i)) ∞ g z ∧
      Function.Injective
        (mfderiv 𝓘(ℝ, (Fin k → ℝ) × (∀ i, Fin (d i) → ℝ)) (𝓡 (k + ∑ i, d i)) g z)

/-- An open neighbourhood of `x` in `S` is isomorphic, as a stratified space, to the product of
`ℝᵏ` and the open cones on the stratified spaces `T i`. -/
def HasProductConeNhdAt (S : StratifiedSpace X n) (x : X) (k : ℕ) {m : ℕ} {dim : Fin m → ℕ}
    {P : Fin m → Type u} [∀ i, TopologicalSpace (P i)]
    (T : ∀ i, StratifiedSpace (P i) (dim i)) : Prop :=
  ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∃ e : V ≃ₜ (Fin k → ℝ) × (∀ i, PointedOpenCone (P i)), S.IsProductConeIso k T e

/-- A stratified space `S` of dimension `n` is locally conical: each point has an open
neighbourhood isomorphic as a stratified space to a product `ℝᵏ × CP₁ × ⋯ × CPₘ`, where each
`Pᵢ` is a locally conical stratified space of a dimension `nᵢ < n` and `k + ∑ᵢ (nᵢ + 1) = n`.
For `m = 0` the product is `ℝⁿ`.

See more: schommer-pries-thesis-2d-extended-tqft p.95
Convention: the bases `Pᵢ` are nonempty; an empty base, of dimension `−1`, would add the factor `C(∅)`, a point, and the term `0` to the equation, and is omitted. -/
def IsLocallyConical {X : Type u} [TopologicalSpace X] {n : ℕ} (S : StratifiedSpace X n) : Prop :=
  ∀ x : X, ∃ (k m : ℕ) (dim : Fin m → ℕ) (P : Fin m → Type u)
    (_ : ∀ i, TopologicalSpace (P i)) (T : ∀ i, StratifiedSpace (P i) (dim i)),
    k + ∑ i, (dim i + 1) = n ∧ (∀ i, Nonempty (P i)) ∧
      (∀ i, ∃ _ : dim i < n, (T i).IsLocallyConical) ∧ S.HasProductConeNhdAt x k T
termination_by n
decreasing_by assumption

/-- A member of a system of local models in dimension `n`: finitely many locally conical
stratified spaces `Pᵢ` of dimensions `nᵢ`, and the number `k` with `k + ∑ᵢ (nᵢ + 1) = n`, which
determine the model `ℝᵏ × CP₁ × ⋯ × CPₘ`.

See more: schommer-pries-thesis-2d-extended-tqft p.95
Convention: the spaces `Pᵢ` are nonempty, as in `StratifiedSpace.IsLocallyConical`. -/
structure ConicalModel (n : ℕ) where
  /-- The dimension of the Euclidean factor. -/
  k : ℕ
  /-- The number of cone factors. -/
  m : ℕ
  /-- The dimensions of the bases. -/
  dim : Fin m → ℕ
  /-- The bases of the cones. -/
  base : Fin m → Type u
  [top : ∀ i, TopologicalSpace (base i)]
  /-- Their stratifications. -/
  stratified : ∀ i, @StratifiedSpace (base i) (top i) (dim i)
  nonempty_base : ∀ i, Nonempty (base i)
  isLocallyConical : ∀ i, (stratified i).IsLocallyConical
  dim_eq : k + ∑ i, (dim i + 1) = n

instance (M : ConicalModel.{u} n) (i : Fin M.m) : TopologicalSpace (M.base i) := M.top i

/-- The model `ℝⁿ`, which has no cone factor. -/
def ConicalModel.euclidean (n : ℕ) : ConicalModel.{u} n where
  k := n
  m := 0
  dim := Fin.elim0
  base := fun i => i.elim0
  top := fun i => i.elim0
  stratified := fun i => i.elim0
  nonempty_base := fun i => i.elim0
  isLocallyConical := fun i => i.elim0
  dim_eq := by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- A stratified space `S` is locally conical relative to the system `U` of local models:
each point has an open neighbourhood isomorphic as a stratified space to the model of a member
of `U`, the model `ℝⁿ` being always permitted. Such a space is in particular locally conical,
since the members of `U` are built on locally conical spaces.

See more: schommer-pries-thesis-2d-extended-tqft p.95 -/
def IsLocallyConicalWith (U : Set (ConicalModel.{u} n)) (S : StratifiedSpace X n) : Prop :=
  ∀ x : X, ∃ M ∈ insert (ConicalModel.euclidean n) U, S.HasProductConeNhdAt x M.k M.stratified

end StratifiedSpace

end
