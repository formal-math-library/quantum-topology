/-
The twisted Alexander polynomials of a manifold in and above its dimension are trivial.
-/
import Canon.TwistedAlexander.Basic
import Canon.Lemmas.TwistedAlexander.TopDegree
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# Degrees in and above the dimension of a manifold

Let `N` be a connected Hausdorff manifold of dimension `n ≥ 1`: a space with charts in the
closed half space of `ℝⁿ`, so that `N` may have a boundary, and need not be compact nor
orientable.  Let `φ` be a non-trivial homomorphism from the fundamental group `π` of `N` to the
integers.  In every degree `i ≥ n` the twisted Alexander polynomial of `N` is `1`: the twisted
Alexander module is zero, and the orders of the zero module are the units of `R[t^{±1}]`.  For
`n = 3` this is the third part of Lemma 2.8 of Friedl and Vidussi, for normal subgroups and
without conditions on the boundary.

* `TwistedAlexanderB.isModuleOrder_trivial_iff_isUnit_of_le`: the untwisted
  polynomials.
* `TwistedAlexanderB.isModuleOrder_ofMulAction_iff_isUnit_of_le`,
  `TwistedAlexanderB.isModuleOrder_ofMulAction_iff_isUnit_of_finiteIndex`: the
  polynomials for `R[π/π̃]`, for a normal subgroup `π̃` on which `φ` is not trivial, in
  particular for a normal subgroup of finite index.
* `TwistedAlexanderB.isModuleOrder_ofMulAction_iff_isUnit_of_isCoveringMap`: the
  polynomials for `R[π/π̃]`, for the subgroup `π̃` of a connected covering space, normal or
  not.
* `TwistedAlexanderB.isModuleOrder_leftRegular_iff_ofMulAction_ker`: for a
  surjective homomorphism `α : π → G`, the polynomials for `R[G]` are the polynomials for
  `R[π/ker α]`.
* `TwistedAlexanderB.isModuleOrder_leftRegular_iff_isUnit_of_le`,
  `TwistedAlexanderB.isModuleOrder_leftRegular_iff_isUnit_of_finite`: the
  polynomials for `R[G]`, for a surjective homomorphism `α : π → G` on whose kernel `φ` is not
  trivial, in particular for a finite group `G`.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial Manifold

variable {N : Type} [TopologicalSpace N] {n : ℕ} [NeZero n] {R : Type} [CommRing R]

section Trivial

variable [T2Space N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace n) N] {x₀ : N}
  (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)

/-- **The untwisted Alexander polynomials in and above the dimension.**  Let `N` be a connected
Hausdorff manifold of dimension `n ≥ 1`, with or without boundary and compact or not, and `φ` a
non-trivial homomorphism from its fundamental group to the integers.  For every `i ≥ n` the
`i`-th Alexander polynomial of `(N, φ)` is `1`: the twisted Alexander polynomials of degree `i`
for the trivial representation on `R` are exactly the units of `R[t^{±1}]`. -/
theorem isModuleOrder_trivial_iff_isUnit_of_le (hφ : φ ≠ 1) {i : ℕ} (hi : n ≤ i)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.trivial R (FundamentalGroup N x₀) R) i Δ ↔
      IsUnit Δ :=
  haveI := subsingleton_module_trivial_of_le (R := R) φ hφ hi
  Module.isOrder_iff_isUnit_of_subsingleton

/-- **Friedl–Vidussi, Lemma 2.8 (3), for a normal subgroup.**  Let `N` be a connected Hausdorff
manifold of dimension `n ≥ 1`, with or without boundary, with fundamental group `π`, let `π̃` be
a normal subgroup of `π` and `φ` a homomorphism from `π` to the integers which is not trivial
on `π̃`.  For every `i ≥ n` the twisted Alexander polynomials of degree `i` for the
representation on `R[π/π̃]` are exactly the units of `R[t^{±1}]`. -/
theorem isModuleOrder_ofMulAction_iff_isUnit_of_le
    (S : Subgroup (FundamentalGroup N x₀)) [S.Normal] (hφ : ∃ g ∈ S, φ g ≠ 1) {i : ℕ}
    (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.ofMulAction R (FundamentalGroup N x₀)
      (FundamentalGroup N x₀ ⧸ S)) i Δ ↔ IsUnit Δ := by
  have h := subsingleton_module_ofMulAction_ker_of_le (R := R) φ (QuotientGroup.mk' S)
    (by simpa [QuotientGroup.ker_mk'] using hφ) hi
  rw [QuotientGroup.ker_mk'] at h
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- **Friedl–Vidussi, Lemma 2.8 (3), for a normal subgroup of finite index.**  Let `N` be a
connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, with fundamental
group `π`, let `φ` be a non-trivial homomorphism from `π` to the integers and `π̃` a normal
subgroup of finite index of `π`.  For every `i ≥ n` the twisted Alexander polynomials of
degree `i` for the representation on `R[π/π̃]` are exactly the units of `R[t^{±1}]`. -/
theorem isModuleOrder_ofMulAction_iff_isUnit_of_finiteIndex (hφ : φ ≠ 1)
    (S : Subgroup (FundamentalGroup N x₀)) [S.Normal] [S.FiniteIndex] {i : ℕ} (hi : n ≤ i)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.ofMulAction R (FundamentalGroup N x₀)
      (FundamentalGroup N x₀ ⧸ S)) i Δ ↔ IsUnit Δ := by
  refine isModuleOrder_ofMulAction_iff_isUnit_of_le φ S ?_ hi Δ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 1 := by
    by_contra h
    exact hφ (MonoidHom.ext fun g => by_contra fun hg => h ⟨g, hg⟩)
  obtain ⟨k, hk, -, hmem⟩ :=
    S.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  exact ⟨g ^ k, hmem, by rwa [map_pow, Ne, pow_eq_one_iff_left hk.ne']⟩

end Trivial

section Covering

/-- **Friedl–Vidussi, Lemma 2.8 (3), for the subgroup of a covering.**  Let `q : Y → N` be a
covering map from a connected space onto a Hausdorff manifold of dimension `n ≥ 1`, with or
without boundary, let `π̃` be the image of the fundamental group of `Y` in the fundamental
group `π` of `N`, and `φ` a homomorphism from `π` to the integers which is not trivial on `π̃`.
For every `i ≥ n` the twisted Alexander polynomials of degree `i` for the representation on
`R[π/π̃]` are exactly the units of `R[t^{±1}]`.  The subgroup `π̃` need not be normal. -/
theorem isModuleOrder_ofMulAction_iff_isUnit_of_isCoveringMap {Y : Type}
    [TopologicalSpace Y] [ConnectedSpace Y] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N]
    {q : Y → N} (cov : IsCoveringMap q) (y : Y)
    (φ : FundamentalGroup N (q y) →* Multiplicative ℤ) (S : Subgroup (FundamentalGroup N (q y)))
    (hS : (FundamentalGroup.map ⟨q, cov.continuous⟩ y).range = S) (hφ : ∃ g ∈ S, φ g ≠ 1)
    {i : ℕ} (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.ofMulAction R (FundamentalGroup N (q y))
      (FundamentalGroup N (q y) ⧸ S)) i Δ ↔ IsUnit Δ :=
  haveI := subsingleton_module_ofMulAction_of_isCoveringMap (R := R) cov y φ S hS hφ hi
  Module.isOrder_iff_isUnit_of_subsingleton

end Covering

section Regular

variable {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) {G : Type} [Group G]
  (α : FundamentalGroup N x₀ →* G)

/-- **The regular representation through a surjection is the representation on the cosets of
its kernel.**  For a surjective homomorphism `α` from the fundamental group `π` of a space to a
group `G`, the twisted Alexander polynomials for the representation on `R[G]` through `α` are,
in every degree, the twisted Alexander polynomials for the representation on `R[π/ker α]`. -/
theorem isModuleOrder_leftRegular_iff_ofMulAction_ker
    (hα : Function.Surjective α) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular R G).comp α) i Δ ↔
      IsModuleOrder φ (Representation.ofMulAction R (FundamentalGroup N x₀)
        (FundamentalGroup N x₀ ⧸ α.ker)) i Δ := by
  refine (isModuleOrder_iff_of_linearEquiv φ
    (MonoidAlgebra.mapDomainLinearEquiv R R
      (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv) (fun g v => ?_) i Δ).symm
  induction v using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | single x r =>
    induction x using QuotientGroup.induction_on with
    | H z =>
      rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearEquiv_single,
        MonoidAlgebra.mapDomainLinearEquiv_single, MonoidHom.comp_apply,
        Representation.ofMulAction_single, MulAction.Quotient.smul_mk]
      change MonoidAlgebra.single (α (g * z)) r = MonoidAlgebra.single (α g • α z) r
      rw [map_mul, smul_eq_mul]

variable [T2Space N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace n) N]

/-- **Friedl–Vidussi, Lemma 2.8 (3), for a homomorphism to a group.**  Let `N` be a connected
Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, with fundamental group `π`,
let `α : π → G` be a surjective homomorphism to a group and `φ` a homomorphism from `π` to the
integers which is not trivial on the kernel of `α`.  For every `i ≥ n` the twisted Alexander
polynomials of degree `i` for the representation on `R[G]` through `α` are exactly the units of
`R[t^{±1}]`. -/
theorem isModuleOrder_leftRegular_iff_isUnit_of_le (hα : Function.Surjective α)
    (hφ : ∃ g ∈ α.ker, φ g ≠ 1) {i : ℕ} (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular R G).comp α) i Δ ↔ IsUnit Δ := by
  rw [isModuleOrder_leftRegular_iff_ofMulAction_ker φ α hα i Δ]
  have := subsingleton_module_ofMulAction_ker_of_le (R := R) φ α hφ hi
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- **Friedl–Vidussi, Lemma 2.8 (3), for a homomorphism onto a finite group.**  Let `N` be a
connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, with fundamental
group `π`, let `φ` be a non-trivial homomorphism from `π` to the integers and `α : π → G` a
surjective homomorphism to a finite group.  For every `i ≥ n` the twisted Alexander polynomials
of degree `i` for the representation on `R[G]` through `α` are exactly the units of
`R[t^{±1}]`. -/
theorem isModuleOrder_leftRegular_iff_isUnit_of_finite [Finite G] (hφ : φ ≠ 1)
    (hα : Function.Surjective α) {i : ℕ} (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular R G).comp α) i Δ ↔ IsUnit Δ := by
  refine isModuleOrder_leftRegular_iff_isUnit_of_le φ α hα ?_ hi Δ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 1 := by
    by_contra h
    exact hφ (MonoidHom.ext fun g => by_contra fun hg => h ⟨g, hg⟩)
  obtain ⟨k, hk, -, hmem⟩ :=
    α.ker.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  exact ⟨g ^ k, hmem, by rwa [map_pow, Ne, pow_eq_one_iff_left hk.ne']⟩

end Regular

end TwistedAlexanderB
