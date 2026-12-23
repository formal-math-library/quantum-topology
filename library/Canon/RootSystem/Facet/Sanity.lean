/-
Tests for the facets of the dot action of the affine Weyl group.
-/
import Canon.RootSystem.Facet
import Canon.Lemmas.RootSystem.GL3Real
import Canon.Lemmas.RootSystem.SlTwoReal
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Tests for facets

* General facts, for `p > 0`: the empty set is no facet; two facets with a common point are
  equal and are described by the same equations and strips; every point lies in a facet.  So the
  facets are the classes of a partition of `X_ℝ`.  The alcoves are the facets that meet no
  hyperplane; the three closures do not depend on the chosen description of a facet; a facet is
  the intersection of its upper and its lower closure.
* The root datum of `SL₂`, with weight lattice `ℤ`, positive root `α = 2`, `ρ = 1` and
  `⟨r ⊗ 1 + ρ, α^∨⟩ = r + 1`: the facets are the points `r = n p - 1` and the open intervals
  `(n - 1) p - 1 < r < n p - 1` between them.  For `p = 3` the interval `-1 < r < 2` is a
  facet (the alcove of the weights `0` and `1`), the point `r = -1` is a facet, and the closed
  interval `-1 ≤ r ≤ 2`, the interval `0 < r < 3` of the action without the shift by `ρ`, and
  the proper part `1 < r < 2` of an alcove are no facets.  The closures of that alcove are
  `-1 ≤ r ≤ 2`, `-1 < r ≤ 2` and `-1 ≤ r < 2`; the point `r = -1` is no alcove, it is a wall,
  and the point `r = 1 / 2` is no wall.
* The root datum of `GL₃`, of type `A₂`, with the positive roots `α`, `β` and `α + β` and
  `⟨ρ, α^∨⟩ = ⟨ρ, β^∨⟩ = 1`, `⟨ρ, (α + β)^∨⟩ = 2`.  For `p = 3` the open triangle
  `0 < ⟨λ + ρ, α^∨⟩`, `0 < ⟨λ + ρ, β^∨⟩`, `⟨λ + ρ, (α + β)^∨⟩ < 3` is a facet (an alcove), its
  side on the hyperplane `⟨λ + ρ, α^∨⟩ = 0` is a facet, and the open parallelogram
  `0 < ⟨λ + ρ, α^∨⟩ < 3`, `0 < ⟨λ + ρ, β^∨⟩ < 3` cut out by the simple roots alone is no facet:
  the hyperplane `⟨λ + ρ, (α + β)^∨⟩ = 3` of the positive root `α + β` divides it.  The upper
  closure of the triangle adds the side on `⟨λ + ρ, (α + β)^∨⟩ = 3` alone, and the whole
  hyperplane `⟨λ + ρ, α^∨⟩ = 0` is a wall, though the side on it is but a segment.
-/

namespace RootPairing

open scoped TensorProduct

namespace FacetSanity

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- On a pure tensor `r ⊗ x` the real pairing with the coroot of `β` is `r ⟨x, β^∨⟩`. -/
theorem realCorootPairing_tmul (P : RootPairing ι ℤ M N) (β : ι) (r : ℝ) (x : M) :
    P.realCorootPairing β (r ⊗ₜ[ℤ] x) = r * (P.coroot' β x : ℤ) := by
  simp [realCorootPairing, mul_comm]

variable [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The empty set is not a facet. -/
theorem not_isFacet_empty (p : ℕ) : ¬ b.IsFacet p ∅ :=
  fun h => Set.not_nonempty_empty h.1

/-- A point of a facet determines, for each positive root, whether the facet lies on a hyperplane
of the root, and the integer of this hyperplane or of the strip. -/
theorem mem_facetSet_unique {p : ℕ} (hp : 0 < p) {S S' : Set ι} {n n' : ι → ℤ} {x : ℝ ⊗[ℤ] M}
    (hx : x ∈ b.facetSet p S n) (hx' : x ∈ b.facetSet p S' n') {β : ι} (hβ : b.IsPos β) :
    (β ∈ S ↔ β ∈ S') ∧ n β = n' β := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hlt : ∀ a c : ℤ, (a : ℝ) * p < c * p → a < c := fun a c h =>
    Int.cast_lt.1 (lt_of_mul_lt_mul_right h hp'.le)
  obtain ⟨h1, h2⟩ := hx β hβ
  obtain ⟨h1', h2'⟩ := hx' β hβ
  by_cases hS : β ∈ S
  · by_cases hS' : β ∈ S'
    · refine ⟨iff_of_true hS hS', ?_⟩
      have h := (h1 hS).symm.trans (h1' hS')
      exact Int.cast_injective (mul_right_cancel₀ hp'.ne' h)
    · exfalso
      have ha := (h2' hS').1
      have hb := (h2' hS').2
      rw [h1 hS] at ha hb
      have h3 : n' β - 1 < n β := hlt _ _ (by push_cast; exact ha)
      have h4 : n β < n' β := hlt _ _ hb
      omega
  · by_cases hS' : β ∈ S'
    · exfalso
      have ha := (h2 hS).1
      have hb := (h2 hS).2
      rw [h1' hS'] at ha hb
      have h3 : n β - 1 < n' β := hlt _ _ (by push_cast; exact ha)
      have h4 : n' β < n β := hlt _ _ hb
      omega
    · refine ⟨iff_of_false hS hS', ?_⟩
      have h3 : n β - 1 < n' β := hlt _ _ (by push_cast; exact (h2 hS).1.trans (h2' hS').2)
      have h4 : n' β - 1 < n β := hlt _ _ (by push_cast; exact (h2' hS').1.trans (h2 hS).2)
      omega

/-- Two facets with a common point are equal. -/
theorem isFacet_eq_of_mem {p : ℕ} (hp : 0 < p) {F F' : Set (ℝ ⊗[ℤ] M)} (hF : b.IsFacet p F)
    (hF' : b.IsFacet p F') {x : ℝ ⊗[ℤ] M} (hx : x ∈ F) (hx' : x ∈ F') : F = F' := by
  obtain ⟨-, S, n, rfl⟩ := hF
  obtain ⟨-, S', n', rfl⟩ := hF'
  ext y
  refine forall_congr' fun β => forall_congr' fun hβ => ?_
  obtain ⟨hS, hn⟩ := mem_facetSet_unique b hp hx hx' hβ
  rw [hS, hn]

/-- Every point lies in a facet. -/
theorem exists_isFacet_mem {p : ℕ} (hp : 0 < p) (x : ℝ ⊗[ℤ] M) :
    ∃ F, b.IsFacet p F ∧ x ∈ F := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  let v : ι → ℝ := fun β => P.realCorootPairing β (x + b.halfSumPosRoots)
  let S : Set ι := {β | ∃ m : ℤ, v β = m * p}
  let n : ι → ℤ := fun β => ⌈v β / p⌉
  have hx : ∀ β, b.IsPos β →
      (β ∈ S → v β = n β * p) ∧ (β ∉ S → (n β - 1) * p < v β ∧ v β < n β * p) := by
    intro β _
    constructor
    · rintro ⟨m, hm⟩
      have h1 : n β = m := by
        show ⌈v β / p⌉ = m
        rw [hm, mul_div_assoc, div_self hp'.ne', mul_one, Int.ceil_intCast]
      rw [h1, hm]
    · intro hS
      have h1 : v β / p ≤ n β := Int.le_ceil _
      have h2 : (n β : ℝ) < v β / p + 1 := Int.ceil_lt_add_one _
      have h3 : v β / p ≠ n β := fun h => hS ⟨n β, by rw [← h, div_mul_cancel₀ _ hp'.ne']⟩
      constructor
      · rw [← lt_div_iff₀ hp']
        linarith
      · rw [← div_lt_iff₀ hp']
        exact lt_of_le_of_ne h1 h3
  exact ⟨b.facetSet p S n, ⟨⟨x, hx⟩, S, n, rfl⟩, hx⟩

/-- The alcoves are the facets no point of which lies on a hyperplane. -/
theorem isAlcove_iff {p : ℕ} (hp : 0 < p) (C : Set (ℝ ⊗[ℤ] M)) :
    b.IsAlcove p C ↔ b.IsFacet p C ∧ ∀ x ∈ C, ∀ β, b.IsPos β → ∀ m : ℤ,
      P.realCorootPairing β (x + b.halfSumPosRoots) ≠ m * p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  constructor
  · rintro ⟨hne, n, rfl⟩
    refine ⟨⟨hne, ∅, n, rfl⟩, fun x hx β hβ m h => ?_⟩
    obtain ⟨h1, h2⟩ := (hx β hβ).2 (Set.notMem_empty β)
    rw [h] at h1 h2
    have h3 : n β - 1 < m :=
      Int.cast_lt.1 (lt_of_mul_lt_mul_right (by push_cast; exact h1) hp'.le)
    have h4 : m < n β := Int.cast_lt.1 (lt_of_mul_lt_mul_right h2 hp'.le)
    omega
  · rintro ⟨⟨⟨y, hy⟩, S, n, rfl⟩, h⟩
    refine ⟨⟨y, hy⟩, n, ?_⟩
    have hS : ∀ β, b.IsPos β → β ∉ S := fun β hβ hβS => h y hy β hβ _ ((hy β hβ).1 hβS)
    ext x
    refine forall_congr' fun β => forall_congr' fun hβ => ?_
    simp [hS β hβ]

/-- A facet is the intersection of its upper and its lower closure. -/
theorem upperClosure_inter_lowerClosure {p : ℕ} (hp : 0 < p) {F : Set (ℝ ⊗[ℤ] M)}
    (hF : b.IsFacet p F) : b.upperClosure p F ∩ b.lowerClosure p F = F := by
  obtain ⟨⟨y, hy⟩, S, n, rfl⟩ := hF
  ext x
  constructor
  · rintro ⟨⟨S₁, n₁, -, he₁, hx₁⟩, ⟨S₂, n₂, -, he₂, hx₂⟩⟩ β hβ
    obtain ⟨hS₁, hn₁⟩ := mem_facetSet_unique b hp hy (he₁ ▸ hy) hβ
    obtain ⟨hS₂, hn₂⟩ := mem_facetSet_unique b hp hy (he₂ ▸ hy) hβ
    refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
    · rw [hn₁]; exact (hx₁ β hβ).1 (hS₁.1 h)
    · rw [hn₁]; exact ((hx₁ β hβ).2 fun h' => h (hS₁.2 h')).1
    · rw [hn₂]; exact ((hx₂ β hβ).2 fun h' => h (hS₂.2 h')).2
  · exact fun hx => ⟨⟨S, n, ⟨y, hy⟩, rfl, fun β hβ => ⟨(hx β hβ).1, fun h =>
      ⟨((hx β hβ).2 h).1, ((hx β hβ).2 h).2.le⟩⟩⟩, ⟨S, n, ⟨y, hy⟩, rfl, fun β hβ =>
      ⟨(hx β hβ).1, fun h => ⟨((hx β hβ).2 h).1.le, ((hx β hβ).2 h).2⟩⟩⟩⟩

/-- The closure of a facet is the one of any description of it by equations and strips. -/
theorem facetClosure_facetSet {p : ℕ} (hp : 0 < p) {S : Set ι} {n : ι → ℤ}
    (hne : (b.facetSet p S n).Nonempty) (x : ℝ ⊗[ℤ] M) :
    x ∈ b.facetClosure p (b.facetSet p S n) ↔ ∀ β, b.IsPos β →
      (β ∈ S → P.realCorootPairing β (x + b.halfSumPosRoots) = n β * p) ∧
      (β ∉ S → (n β - 1) * p ≤ P.realCorootPairing β (x + b.halfSumPosRoots) ∧
        P.realCorootPairing β (x + b.halfSumPosRoots) ≤ n β * p) := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨fun ⟨S₁, n₁, _, he, hx⟩ β hβ => ?_, fun hx => ⟨S, n, ⟨y, hy⟩, rfl, hx⟩⟩
  obtain ⟨hS, hn⟩ := mem_facetSet_unique b hp hy (he ▸ hy) hβ
  rw [hS, hn]
  exact hx β hβ

/-- The upper closure of a facet is the one of any description of it by equations and strips. -/
theorem upperClosure_facetSet {p : ℕ} (hp : 0 < p) {S : Set ι} {n : ι → ℤ}
    (hne : (b.facetSet p S n).Nonempty) (x : ℝ ⊗[ℤ] M) :
    x ∈ b.upperClosure p (b.facetSet p S n) ↔ ∀ β, b.IsPos β →
      (β ∈ S → P.realCorootPairing β (x + b.halfSumPosRoots) = n β * p) ∧
      (β ∉ S → (n β - 1) * p < P.realCorootPairing β (x + b.halfSumPosRoots) ∧
        P.realCorootPairing β (x + b.halfSumPosRoots) ≤ n β * p) := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨fun ⟨S₁, n₁, _, he, hx⟩ β hβ => ?_, fun hx => ⟨S, n, ⟨y, hy⟩, rfl, hx⟩⟩
  obtain ⟨hS, hn⟩ := mem_facetSet_unique b hp hy (he ▸ hy) hβ
  rw [hS, hn]
  exact hx β hβ

/-- The lower closure of a facet is the one of any description of it by equations and strips. -/
theorem lowerClosure_facetSet {p : ℕ} (hp : 0 < p) {S : Set ι} {n : ι → ℤ}
    (hne : (b.facetSet p S n).Nonempty) (x : ℝ ⊗[ℤ] M) :
    x ∈ b.lowerClosure p (b.facetSet p S n) ↔ ∀ β, b.IsPos β →
      (β ∈ S → P.realCorootPairing β (x + b.halfSumPosRoots) = n β * p) ∧
      (β ∉ S → (n β - 1) * p ≤ P.realCorootPairing β (x + b.halfSumPosRoots) ∧
        P.realCorootPairing β (x + b.halfSumPosRoots) < n β * p) := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨fun ⟨S₁, n₁, _, he, hx⟩ β hβ => ?_, fun hx => ⟨S, n, ⟨y, hy⟩, rfl, hx⟩⟩
  obtain ⟨hS, hn⟩ := mem_facetSet_unique b hp hy (he ▸ hy) hβ
  rw [hS, hn]
  exact hx β hβ

end General

section SlTwo

open RootDatumSl2

/-- For the root datum of `SL₂` the pairing `⟨r ⊗ 1 + ρ, α^∨⟩` is `r + 1`: the half sum of the
positive roots is `ρ = 1`, with `⟨ρ, α^∨⟩ = 1`. -/
theorem realCorootPairing_sl2 (r : ℝ) :
    sl2.realCorootPairing 1 (r ⊗ₜ[ℤ] (1 : ℤ) + sl2Base.halfSumPosRoots) = r + 1 := by
  classical
  rw [Base.halfSumPosRoots, filter_isPos_sl2Base, Finset.sum_singleton, map_add,
    realCorootPairing_tmul, realCorootPairing_tmul, sl2_root_one, sl2_coroot', sl2_coroot']
  norm_num

/-- The facets of the root datum of `SL₂` are the points with `⟨λ + ρ, α^∨⟩ = n p` and the open
intervals `(n - 1) p < ⟨λ + ρ, α^∨⟩ < n p`, as far as these are not empty. -/
theorem isFacet_sl2Base_iff (p : ℕ) (F : Set (ℝ ⊗[ℤ] ℤ)) :
    sl2Base.IsFacet p F ↔ F.Nonempty ∧ ∃ n : ℤ,
      F = (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {r | r + 1 = n * p} ∨
      F = (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {r | (n - 1) * p < r + 1 ∧ r + 1 < n * p} := by
  have hmem : ∀ (S : Set ℤˣ) (n : ℤˣ → ℤ) (r : ℝ),
      (r ⊗ₜ[ℤ] (1 : ℤ) ∈ sl2Base.facetSet p S n) ↔
      ((1 : ℤˣ) ∈ S → r + 1 = n 1 * p) ∧
        ((1 : ℤˣ) ∉ S → (n 1 - 1) * p < r + 1 ∧ r + 1 < n 1 * p) := by
    intro S n r
    simp only [Base.facetSet, Set.mem_ofPred_eq, sl2Base_isPos_iff, forall_eq,
      realCorootPairing_sl2]
  constructor
  · rintro ⟨hne, S, n, rfl⟩
    refine ⟨hne, n 1, ?_⟩
    by_cases h1 : (1 : ℤˣ) ∈ S
    · left
      ext x
      obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
      rw [hmem, tmul_one_injective.mem_set_image]
      simp [h1]
    · right
      ext x
      obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
      rw [hmem, tmul_one_injective.mem_set_image]
      simp [h1]
  · rintro ⟨hne, n, rfl | rfl⟩
    · refine ⟨hne, Set.univ, fun _ => n, ?_⟩
      ext x
      obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
      rw [hmem, tmul_one_injective.mem_set_image]
      simp
    · refine ⟨hne, ∅, fun _ => n, ?_⟩
      ext x
      obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
      rw [hmem, tmul_one_injective.mem_set_image]
      simp

/-- A set of points `r ⊗ 1` of the real weights of `SL₂` is a facet exactly when the set of the
`r` is not empty and is a point `r + 1 = n p` or an open interval
`(n - 1) p < r + 1 < n p`. -/
theorem isFacet_sl2Base_image_iff (p : ℕ) (A : Set ℝ) :
    sl2Base.IsFacet p ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' A) ↔ A.Nonempty ∧ ∃ n : ℤ,
      A = {r : ℝ | r + 1 = n * p} ∨ A = {r : ℝ | (n - 1) * p < r + 1 ∧ r + 1 < n * p} := by
  rw [isFacet_sl2Base_iff, Set.image_nonempty]
  simp only [tmul_one_injective.image_injective.eq_iff]

/-- Example: for `p = 3` the open interval `-1 < r < 2`, on which `0 < ⟨λ + ρ, α^∨⟩ < 3`, is a
facet: the alcove that contains the weights `0` and `1`. -/
theorem isFacet_sl2Base_alcove :
    sl2Base.IsFacet 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo (-1) 2) := by
  rw [isFacet_sl2Base_image_iff]
  refine ⟨⟨0, by norm_num⟩, 1, Or.inr ?_⟩
  ext r
  simp only [Set.mem_Ioo, Set.mem_ofPred_eq]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Example: for `p = 3` the point `r = -1`, where `⟨λ + ρ, α^∨⟩ = 0`, is a facet. -/
theorem isFacet_sl2Base_point :
    sl2Base.IsFacet 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1}) := by
  rw [isFacet_sl2Base_image_iff]
  refine ⟨⟨-1, rfl⟩, 0, Or.inl ?_⟩
  ext r
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  norm_num
  constructor <;> intro h <;> linarith

/-- Non-example: for `p = 3` the closed interval `-1 ≤ r ≤ 2`, the closure of an alcove, is not
a facet. -/
theorem not_isFacet_sl2Base_closure :
    ¬ sl2Base.IsFacet 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Icc (-1) 2) := by
  rw [isFacet_sl2Base_image_iff]
  rintro ⟨-, n, h | h⟩
  · have h1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 2 := by norm_num
    have h2 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 2 := by norm_num
    rw [h] at h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  · have h1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 2 := by norm_num
    rw [h] at h1
    simp only [Set.mem_ofPred_eq] at h1
    obtain ⟨h3, h4⟩ := h1
    have h5 : (n : ℝ) < 1 := by push_cast at h3; linarith
    have h6 : (0 : ℝ) < n := by push_cast at h4; linarith
    have h7 : n < 1 := by exact_mod_cast h5
    have h8 : 0 < n := by exact_mod_cast h6
    omega

/-- Non-example: for `p = 3` the interval `0 < r < 3`, an alcove of the action without the
shift by `ρ`, is not a facet: it contains the point `r = 2`, where `⟨λ + ρ, α^∨⟩ = 3`. -/
theorem not_isFacet_sl2Base_unshifted :
    ¬ sl2Base.IsFacet 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo 0 3) := by
  rw [isFacet_sl2Base_image_iff]
  rintro ⟨-, n, h | h⟩
  · have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := by norm_num
    have h2 : (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := by norm_num
    rw [h] at h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  · have h1 : (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := by norm_num
    have h2 : (5 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := by norm_num
    rw [h] at h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    obtain ⟨h3, h4⟩ := h1
    obtain ⟨h5, h6⟩ := h2
    have h7 : (n : ℝ) < 2 := by push_cast at h3; linarith
    have h8 : (1 : ℝ) < n := by push_cast at h6; linarith
    have h9 : n < 2 := by exact_mod_cast h7
    have h10 : 1 < n := by exact_mod_cast h8
    omega

/-- Non-example: for `p = 3` the interval `1 < r < 2`, a proper part of an alcove on which
`2 < ⟨λ + ρ, α^∨⟩ < 3`, is not a facet. -/
theorem not_isFacet_sl2Base_part :
    ¬ sl2Base.IsFacet 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo 1 2) := by
  rw [isFacet_sl2Base_image_iff]
  rintro ⟨-, n, h | h⟩
  · have h1 : (5 / 4 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := by norm_num
    have h2 : (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := by norm_num
    rw [h] at h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  · have h1 : (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := by norm_num
    have h2 : (0 : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by norm_num
    rw [h] at h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    obtain ⟨h3, h4⟩ := h1
    have h7 : (n : ℝ) < 2 := by push_cast at h3; linarith
    have h8 : (0 : ℝ) < n := by push_cast at h4; linarith
    have h9 : n < 2 := by exact_mod_cast h7
    have h10 : 0 < n := by exact_mod_cast h8
    have h11 : n = 1 := by omega
    rw [h11] at h2
    norm_num at h2

/-- For `p = 3` the interval `-1 < r < 2` is the set described by the strip of `n = 1`. -/
theorem facetSet_sl2Base_alcove :
    sl2Base.facetSet 3 ∅ (fun _ => 1) = (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo (-1) 2 := by
  ext x
  obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
  rw [tmul_one_injective.mem_set_image]
  simp only [Base.facetSet, Set.mem_ofPred_eq, sl2Base_isPos_iff, forall_eq, realCorootPairing_sl2,
    Set.mem_empty_iff_false, false_imp_iff, not_false_eq_true, true_imp_iff, true_and, Set.mem_Ioo]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Example: for `p = 3` the interval `-1 < r < 2` is an alcove. -/
theorem isAlcove_sl2Base_interval :
    sl2Base.IsAlcove 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo (-1) 2) :=
  ⟨⟨_, ⟨0, by norm_num, rfl⟩⟩, fun _ => 1, facetSet_sl2Base_alcove.symm⟩

/-- Non-example: for `p = 3` the facet `r = -1` is no alcove. -/
theorem not_isAlcove_sl2Base_point :
    ¬ sl2Base.IsAlcove 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1}) := by
  intro h
  refine ((isAlcove_iff sl2Base (by norm_num) _).1 h).2 _ ⟨-1, rfl, rfl⟩ 1
    ((sl2Base_isPos_iff 1).2 rfl) 0 ?_
  rw [realCorootPairing_sl2]
  norm_num

/-- For `p = 3` the closure of the alcove `-1 < r < 2` is `-1 ≤ r ≤ 2`. -/
theorem facetClosure_sl2Base_alcove :
    sl2Base.facetClosure 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo (-1) 2) =
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Icc (-1) 2 := by
  ext x
  obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
  rw [tmul_one_injective.mem_set_image, ← facetSet_sl2Base_alcove,
    facetClosure_facetSet sl2Base (by norm_num)
      (facetSet_sl2Base_alcove ▸ ⟨_, ⟨0, by norm_num, rfl⟩⟩)]
  simp only [sl2Base_isPos_iff, forall_eq, realCorootPairing_sl2, Set.mem_empty_iff_false,
    false_imp_iff, not_false_eq_true, true_imp_iff, true_and, Set.mem_Icc]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `p = 3` the upper closure of the alcove `-1 < r < 2` is `-1 < r ≤ 2`. -/
theorem upperClosure_sl2Base_alcove :
    sl2Base.upperClosure 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo (-1) 2) =
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioc (-1) 2 := by
  ext x
  obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
  rw [tmul_one_injective.mem_set_image, ← facetSet_sl2Base_alcove,
    upperClosure_facetSet sl2Base (by norm_num)
      (facetSet_sl2Base_alcove ▸ ⟨_, ⟨0, by norm_num, rfl⟩⟩)]
  simp only [sl2Base_isPos_iff, forall_eq, realCorootPairing_sl2, Set.mem_empty_iff_false,
    false_imp_iff, not_false_eq_true, true_imp_iff, true_and, Set.mem_Ioc]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `p = 3` the lower closure of the alcove `-1 < r < 2` is `-1 ≤ r < 2`. -/
theorem lowerClosure_sl2Base_alcove :
    sl2Base.lowerClosure 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ioo (-1) 2) =
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' Set.Ico (-1) 2 := by
  ext x
  obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
  rw [tmul_one_injective.mem_set_image, ← facetSet_sl2Base_alcove,
    lowerClosure_facetSet sl2Base (by norm_num)
      (facetSet_sl2Base_alcove ▸ ⟨_, ⟨0, by norm_num, rfl⟩⟩)]
  simp only [sl2Base_isPos_iff, forall_eq, realCorootPairing_sl2, Set.mem_empty_iff_false,
    false_imp_iff, not_false_eq_true, true_imp_iff, true_and, Set.mem_Ico]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `p = 3` the facet `r = -1` is its own closure. -/
theorem facetClosure_sl2Base_point :
    sl2Base.facetClosure 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1}) =
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1} := by
  have hset : sl2Base.facetSet 3 {1} (fun _ => 0) =
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1} := by
    ext x
    obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
    rw [tmul_one_injective.mem_set_image]
    simp only [Base.facetSet, Set.mem_ofPred_eq, sl2Base_isPos_iff, forall_eq,
      realCorootPairing_sl2, Set.mem_singleton_iff]
    norm_num
    constructor <;> intro h <;> linarith
  ext x
  obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
  rw [tmul_one_injective.mem_set_image, ← hset,
    facetClosure_facetSet sl2Base (by norm_num) (hset ▸ ⟨_, ⟨-1, rfl, rfl⟩⟩)]
  simp only [sl2Base_isPos_iff, forall_eq, realCorootPairing_sl2, Set.mem_singleton_iff]
  norm_num
  constructor <;> intro h <;> linarith

/-- Example: for `p = 3` the hyperplane `r = -1` is a wall, that of the alcove `-1 < r < 2`. -/
theorem isWall_sl2Base_point :
    sl2Base.IsWall 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1}) := by
  have hset : sl2Base.facetSet 3 {1} (fun _ => 0) =
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {-1} := by
    ext x
    obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
    rw [tmul_one_injective.mem_set_image]
    simp only [Base.facetSet, Set.mem_ofPred_eq, sl2Base_isPos_iff, forall_eq,
      realCorootPairing_sl2, Set.mem_singleton_iff]
    norm_num
    constructor <;> intro h <;> linarith
  refine ⟨_, isAlcove_sl2Base_interval, {1}, fun _ => 0, ?_, ?_, ?_, ⟨1, 0, ?_⟩, ?_⟩
  · exact hset ▸ ⟨_, ⟨-1, rfl, rfl⟩⟩
  · exact ⟨1, ⟨(sl2Base_isPos_iff 1).2 rfl, rfl⟩, fun β hβ => hβ.2⟩
  · rw [hset, facetClosure_sl2Base_alcove]
    rintro _ ⟨r, rfl, rfl⟩
    exact ⟨-1, by norm_num, rfl⟩
  · ext x
    obtain ⟨r, rfl⟩ := exists_eq_tmul_one x
    rw [tmul_one_injective.mem_set_image]
    simp only [Set.mem_ofPred_eq, realCorootPairing_sl2, Set.mem_singleton_iff]
    norm_num
    constructor <;> intro h <;> linarith
  · rw [hset, Set.image_singleton, AffineSubspace.coe_affineSpan_singleton]

/-- Non-example: for `p = 3` the point `r = 1 / 2` is no wall. -/
theorem not_isWall_sl2Base_half :
    ¬ sl2Base.IsWall 3 ((fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' {1 / 2}) := by
  rintro ⟨C, -, S, n, -, -, -, ⟨β, m, h⟩, -⟩
  have h1 : (1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ) ∈
      (fun r : ℝ => r ⊗ₜ[ℤ] (1 : ℤ)) '' ({1 / 2} : Set ℝ) := ⟨_, rfl, rfl⟩
  rw [h, Set.mem_ofPred_eq] at h1
  rcases units_int_cases β with rfl | rfl
  · rw [realCorootPairing_sl2] at h1
    have h2 : (2 * m : ℝ) = ((1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
    have h3 : 2 * m = 1 := by exact_mod_cast h2
    omega
  · classical
    rw [Base.halfSumPosRoots, filter_isPos_sl2Base, Finset.sum_singleton, map_add,
      realCorootPairing_tmul, realCorootPairing_tmul, sl2_root_one, sl2_coroot', sl2_coroot'] at h1
    have h2 : (2 * m : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
    have h3 : 2 * m = -1 := by exact_mod_cast h2
    omega

end SlTwo

section GLThree

open RootPairingExamples

/-- For the root datum of `GL₃` the pairings of `ρ` with the coroots of the positive roots `α`,
`β` and `α + β` are `1`, `1` and `2`. -/
theorem realCorootPairing_gl3_halfSumPosRoots :
    gl3.realCorootPairing 0 gl3Base.halfSumPosRoots = 1 ∧
      gl3.realCorootPairing 1 gl3Base.halfSumPosRoots = 1 ∧
      gl3.realCorootPairing 2 gl3Base.halfSumPosRoots = 2 := by
  classical
  rw [Base.halfSumPosRoots, filter_isPos_gl3Base, gl3_sum_pos_roots]
  simp only [realCorootPairing_tmul, gl3_coroot'_zero, gl3_coroot'_one, gl3_coroot'_two]
  norm_num

/-- For the root datum of `GL₃` the real pairing with the coroot of `α + β` is the sum of the
pairings with the coroots of `α` and of `β`. -/
theorem realCorootPairing_gl3_two (x : ℝ ⊗[ℤ] (ℤ × ℤ × ℤ)) :
    gl3.realCorootPairing 2 x = gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    simp only [realCorootPairing_tmul, gl3_coroot'_zero, gl3_coroot'_one, gl3_coroot'_two]
    push_cast
    ring
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ring

/-- The conditions that cut out a facet of the root datum of `GL₃`, in terms of the pairings
`a = ⟨λ, α^∨⟩` and `b = ⟨λ, β^∨⟩`: they concern `a + 1`, `b + 1` and `a + b + 2`. -/
theorem mem_gl3_iff (S : Set (Fin 6)) (n : Fin 6 → ℤ) (p : ℕ) (x : ℝ ⊗[ℤ] (ℤ × ℤ × ℤ)) :
    (∀ β, gl3Base.IsPos β →
      (β ∈ S → gl3.realCorootPairing β (x + gl3Base.halfSumPosRoots) = n β * p) ∧
      (β ∉ S → (n β - 1) * p < gl3.realCorootPairing β (x + gl3Base.halfSumPosRoots) ∧
        gl3.realCorootPairing β (x + gl3Base.halfSumPosRoots) < n β * p)) ↔
    (((0 : Fin 6) ∈ S → gl3.realCorootPairing 0 x + 1 = n 0 * p) ∧
      ((0 : Fin 6) ∉ S → (n 0 - 1) * p < gl3.realCorootPairing 0 x + 1 ∧
        gl3.realCorootPairing 0 x + 1 < n 0 * p)) ∧
    (((1 : Fin 6) ∈ S → gl3.realCorootPairing 1 x + 1 = n 1 * p) ∧
      ((1 : Fin 6) ∉ S → (n 1 - 1) * p < gl3.realCorootPairing 1 x + 1 ∧
        gl3.realCorootPairing 1 x + 1 < n 1 * p)) ∧
    (((2 : Fin 6) ∈ S →
        gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x + 2 = n 2 * p) ∧
      ((2 : Fin 6) ∉ S →
        (n 2 - 1) * p < gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x + 2 ∧
          gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x + 2 < n 2 * p)) := by
  obtain ⟨h0, h1, h2⟩ := realCorootPairing_gl3_halfSumPosRoots
  simp only [gl3_isPos_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    map_add, h0, h1, h2, realCorootPairing_gl3_two]

/-- The pairings of the point `r ⊗ v` of the real weights of `GL₃` with the coroots of `α` and
of `β`. -/
theorem realCorootPairing_gl3_tmul (r : ℝ) (v : ℤ × ℤ × ℤ) :
    gl3.realCorootPairing 0 (r ⊗ₜ[ℤ] v) = r * (v.1 - v.2.1 : ℤ) ∧
      gl3.realCorootPairing 1 (r ⊗ₜ[ℤ] v) = r * (v.2.1 - v.2.2 : ℤ) := by
  exact ⟨by rw [realCorootPairing_tmul, gl3_coroot'_zero],
    by rw [realCorootPairing_tmul, gl3_coroot'_one]⟩

/-- Example of rank two: for `p = 3` the open triangle `0 < ⟨λ + ρ, α^∨⟩`, `0 < ⟨λ + ρ, β^∨⟩`,
`⟨λ + ρ, (α + β)^∨⟩ < 3` of the real weights of `GL₃` is a facet, an alcove.  In terms of
`a = ⟨λ, α^∨⟩` and `b = ⟨λ, β^∨⟩` it is given by `-1 < a`, `-1 < b` and `a + b < 1`. -/
theorem isFacet_gl3Base_alcove :
    gl3Base.IsFacet 3 {x | -1 < gl3.realCorootPairing 0 x ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x < 1} := by
  refine ⟨⟨0, by simp⟩, ∅, fun _ => 1, ?_⟩
  ext x
  simp only [Base.facetSet, Set.mem_ofPred_eq]
  rw [mem_gl3_iff]
  simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff, not_false_eq_true, forall_const,
    true_and]
  norm_num
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩, -, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Example of rank two: for `p = 3` the open side of that triangle on the hyperplane
`⟨λ + ρ, α^∨⟩ = 0` is a facet: in terms of `a` and `b` it is given by `a = -1` and
`-1 < b < 2`. -/
theorem isFacet_gl3Base_wall :
    gl3Base.IsFacet 3 {x | gl3.realCorootPairing 0 x = -1 ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 1 x < 2} := by
  refine ⟨⟨(-1 : ℝ) ⊗ₜ[ℤ] ((1, 0, 0) : ℤ × ℤ × ℤ), ?_⟩, {0}, fun β => if β = 0 then 0 else 1, ?_⟩
  · simp only [Set.mem_ofPred_eq, realCorootPairing_gl3_tmul]
    norm_num
  · ext x
    simp only [Base.facetSet, Set.mem_ofPred_eq]
    rw [mem_gl3_iff]
    simp only [Set.mem_singleton_iff, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      and_true, Fin.reduceEq, not_false_eq_true, true_and, if_true, if_false]
    norm_num
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨h1, ⟨h2, h3⟩, -, -⟩
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Non-example of rank two: for `p = 3` the open parallelogram `0 < ⟨λ + ρ, α^∨⟩ < 3`,
`0 < ⟨λ + ρ, β^∨⟩ < 3` of the real weights of `GL₃`, cut out by the simple roots alone, is not a
facet: it contains the points `0` and `ρ`, where `⟨λ + ρ, (α + β)^∨⟩` is `2` and `4`, on the
two sides of the hyperplane `⟨λ + ρ, (α + β)^∨⟩ = 3` of the positive root `α + β`. -/
theorem not_isFacet_gl3Base_box :
    ¬ gl3Base.IsFacet 3 {x | -1 < gl3.realCorootPairing 0 x ∧ gl3.realCorootPairing 0 x < 2 ∧
      -1 < gl3.realCorootPairing 1 x ∧ gl3.realCorootPairing 1 x < 2} := by
  rintro ⟨-, S, n, h⟩
  have h0 : (0 : ℝ ⊗[ℤ] (ℤ × ℤ × ℤ)) ∈ {x | -1 < gl3.realCorootPairing 0 x ∧
      gl3.realCorootPairing 0 x < 2 ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 1 x < 2} := by
    simp
  have h1 : (1 : ℝ) ⊗ₜ[ℤ] ((1, 0, -1) : ℤ × ℤ × ℤ) ∈ {x | -1 < gl3.realCorootPairing 0 x ∧
      gl3.realCorootPairing 0 x < 2 ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 1 x < 2} := by
    simp only [Set.mem_ofPred_eq, realCorootPairing_gl3_tmul]
    norm_num
  rw [h] at h0 h1
  simp only [Base.facetSet, Set.mem_ofPred_eq] at h0 h1
  rw [mem_gl3_iff] at h0 h1
  obtain ⟨-, -, h0a, h0b⟩ := h0
  obtain ⟨-, -, h1a, h1b⟩ := h1
  simp only [realCorootPairing_gl3_tmul, map_zero] at h0a h0b h1a h1b
  by_cases h2 : (2 : Fin 6) ∈ S
  · have h3 := h0a h2
    have h4 := h1a h2
    norm_num at h3 h4
    linarith
  · obtain ⟨h3, h4⟩ := h0b h2
    obtain ⟨h5, h6⟩ := h1b h2
    norm_num at h3 h4 h5 h6
    have h7 : (n 2 : ℝ) < 2 := by linarith
    have h8 : (1 : ℝ) < n 2 := by linarith
    have h9 : n 2 < 2 := by exact_mod_cast h7
    have h10 : 1 < n 2 := by exact_mod_cast h8
    omega

/-- For `p = 3` the open triangle is the set described by the strips of `n = 1`. -/
theorem facetSet_gl3Base_alcove :
    gl3Base.facetSet 3 ∅ (fun _ => 1) = {x | -1 < gl3.realCorootPairing 0 x ∧
      -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x < 1} := by
  ext x
  simp only [Base.facetSet, Set.mem_ofPred_eq]
  rw [mem_gl3_iff]
  simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff, not_false_eq_true, forall_const,
    true_and]
  norm_num
  constructor
  · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩, -, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Example of rank two: for `p = 3` the open triangle is an alcove. -/
theorem isAlcove_gl3Base_triangle :
    gl3Base.IsAlcove 3 {x | -1 < gl3.realCorootPairing 0 x ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x < 1} :=
  ⟨⟨0, by simp⟩, fun _ => 1, facetSet_gl3Base_alcove.symm⟩

/-- The upper closure of the triangle adds its side on `⟨λ + ρ, (α + β)^∨⟩ = 3` alone. -/
theorem upperClosure_gl3Base_triangle :
    gl3Base.upperClosure 3 {x | -1 < gl3.realCorootPairing 0 x ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x < 1} =
    {x | -1 < gl3.realCorootPairing 0 x ∧ -1 < gl3.realCorootPairing 1 x ∧
      gl3.realCorootPairing 0 x + gl3.realCorootPairing 1 x ≤ 1} := by
  obtain ⟨h0, h1, h2⟩ := realCorootPairing_gl3_halfSumPosRoots
  ext x
  rw [← facetSet_gl3Base_alcove,
    upperClosure_facetSet gl3Base (by norm_num) (facetSet_gl3Base_alcove ▸ ⟨0, by simp⟩)]
  simp only [Set.mem_ofPred_eq, gl3_isPos_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, map_add, h0, h1, h2, realCorootPairing_gl3_two,
    Set.mem_empty_iff_false, false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
  norm_num
  constructor
  · rintro ⟨⟨h3, -⟩, ⟨h4, -⟩, -, h5⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h3, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Example of rank two: for `p = 3` the hyperplane `⟨λ + ρ, α^∨⟩ = 0`, that is `a = -1`, is a
wall of the triangle: it is the affine span of the side of the triangle on it. -/
theorem isWall_gl3Base_line : gl3Base.IsWall 3 {x | gl3.realCorootPairing 0 x = -1} := by
  obtain ⟨h0, h1, h2⟩ := realCorootPairing_gl3_halfSumPosRoots
  let n : Fin 6 → ℤ := fun β => if β = 0 then 0 else 1
  have hset : gl3Base.facetSet 3 {0} n = {x | gl3.realCorootPairing 0 x = -1 ∧
      -1 < gl3.realCorootPairing 1 x ∧ gl3.realCorootPairing 1 x < 2} := by
    ext x
    simp only [Base.facetSet, Set.mem_ofPred_eq]
    rw [mem_gl3_iff]
    simp only [n, Set.mem_singleton_iff, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      and_true, Fin.reduceEq, not_false_eq_true, true_and, if_true, if_false]
    norm_num
    constructor
    · rintro ⟨h3, ⟨h4, h5⟩, -, -⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the middle of the side
  let x₀ : ℝ ⊗[ℤ] (ℤ × ℤ × ℤ) := (1 / 2 : ℝ) ⊗ₜ[ℤ] ((-1, 1, 0) : ℤ × ℤ × ℤ)
  have ha : gl3.realCorootPairing 0 x₀ = -1 := by
    rw [(realCorootPairing_gl3_tmul _ _).1]; norm_num
  have hb : gl3.realCorootPairing 1 x₀ = 1 / 2 := by
    rw [(realCorootPairing_gl3_tmul _ _).2]; norm_num
  have hx₀ : x₀ ∈ gl3Base.facetSet 3 {0} n := by
    rw [hset]
    exact ⟨ha, by rw [hb]; norm_num, by rw [hb]; norm_num⟩
  refine ⟨_, isAlcove_gl3Base_triangle, {0}, n, ⟨x₀, hx₀⟩, ?_, ?_, ⟨0, 0, ?_⟩, ?_⟩
  · exact ⟨0, ⟨(gl3_isPos_iff 0).2 (by simp), rfl⟩, fun β hβ => hβ.2⟩
  · intro x hx
    rw [hset] at hx
    obtain ⟨h3, h4, h5⟩ := hx
    rw [← facetSet_gl3Base_alcove,
      facetClosure_facetSet gl3Base (by norm_num) (facetSet_gl3Base_alcove ▸ ⟨0, by simp⟩)]
    simp only [gl3_isPos_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, map_add, h0, h1, h2, realCorootPairing_gl3_two, Set.mem_empty_iff_false,
      false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
    norm_num
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · ext x
    simp only [Set.mem_ofPred_eq, map_add, h0]
    norm_num
    constructor <;> intro h <;> linarith
  · apply Set.Subset.antisymm
    · intro x hx
      replace hx : gl3.realCorootPairing 0 x = -1 := hx
      set d := gl3.realCorootPairing 1 x - 1 / 2 with hd
      set t : ℝ := 1 / (1 + |d|) with ht
      have ht0 : 0 < t := by positivity
      have htd : |t * d| < 1 := by
        rw [ht, abs_mul, abs_of_pos ht0, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
      obtain ⟨ht1, ht2⟩ := abs_lt.1 htd
      have hmem : x₀ + t • (x - x₀) ∈ gl3Base.facetSet 3 {0} n := by
        rw [hset, Set.mem_ofPred_eq]
        simp only [map_add, map_smul, map_sub, ha, hb, hx, smul_eq_mul, ← hd]
        refine ⟨by ring, ?_, ?_⟩ <;> linarith
      have h3 := AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ _ hx₀)
        (subset_affineSpan ℝ _ hmem)
      rwa [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ ht0.ne', one_smul, sub_add_cancel] at h3
    · intro x hx
      have hle : affineSpan ℝ (gl3Base.facetSet 3 {0} n) ≤
          AffineSubspace.mk' x₀ (LinearMap.ker (gl3.realCorootPairing 0)) := by
        rw [affineSpan_le]
        intro y hy
        rw [hset] at hy
        simp [AffineSubspace.mem_mk', hy.1, ha]
      have h3 := hle hx
      simpa [AffineSubspace.mem_mk', ha, add_eq_zero_iff_eq_neg] using h3

end GLThree

end FacetSanity

end RootPairing
