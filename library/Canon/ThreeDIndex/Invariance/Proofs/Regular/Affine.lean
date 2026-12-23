/-
Affine dependencies of finite point sets.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine dependencies of finite sets of points

A weight on the points of a finite set `s` with sum zero and weighted sum zero is an affine
dependence of `s`; such weights pair to zero with every affine function.  Affine functions
with prescribed values on independent points, and separating an independent set from a point
outside its span, are constructed here.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The weight `w` is an affine dependence of the finite set `s`: it vanishes off `s`, its sum is
zero and so is the weighted sum of the points. -/
def IsDependence (s : Finset E) (w : E → ℝ) : Prop :=
  (∀ p ∉ s, w p = 0) ∧ ∑ p ∈ s, w p = 0 ∧ ∑ p ∈ s, w p • p = 0

namespace IsDependence

variable {s t : Finset E} {v w : E → ℝ}

/-- A dependence of a set is one of every finite set containing it. -/
theorem mono (h : IsDependence s w) (hst : s ⊆ t) : IsDependence t w := by
  refine ⟨fun p hp => h.1 p fun hs => hp (hst hs), ?_, ?_⟩
  · rw [← sum_subset hst fun p _ hp => h.1 p hp, h.2.1]
  · rw [← sum_subset hst fun p _ hp => by rw [h.1 p hp, zero_smul], h.2.2]

/-- A dependence that vanishes outside a subset is a dependence of that subset. -/
theorem restrict (h : IsDependence t w) (hst : s ⊆ t) (hw : ∀ p ∈ t, p ∉ s → w p = 0) :
    IsDependence s w := by
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · by_cases hpt : p ∈ t
    · exact hw p hpt hp
    · exact h.1 p hpt
  · rw [sum_subset hst hw, h.2.1]
  · rw [sum_subset hst fun p hp hps => by rw [hw p hp hps, zero_smul], h.2.2]

/-- The difference of multiples of two dependences is a dependence. -/
theorem smul_sub_smul (hv : IsDependence s v) (hw : IsDependence s w) (a b : ℝ) :
    IsDependence s (a • v - b • w) := by
  refine ⟨fun p hp => by simp [hv.1 p hp, hw.1 p hp], ?_, ?_⟩
  · simp [sum_sub_distrib, ← mul_sum, hv.2.1, hw.2.1]
  · simp [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hv.2.2, hw.2.2]

/-- A dependence pairs to zero with every affine function. -/
theorem sum_mul_affine (h : IsDependence s w) (f : E →ᵃ[ℝ] ℝ) :
    ∑ p ∈ s, w p * f p = 0 := by
  have hf : ∀ p, f p = f.linear p + f 0 := fun p => congrFun f.decomp p
  calc ∑ p ∈ s, w p * f p = ∑ p ∈ s, (w p * f.linear p + w p * f 0) :=
        sum_congr rfl fun p _ => by rw [hf, mul_add]
    _ = f.linear (∑ p ∈ s, w p • p) + (∑ p ∈ s, w p) * f 0 := by
        simp [sum_add_distrib, map_sum, ← sum_mul]
    _ = 0 := by simp [h.2.1, h.2.2]

end IsDependence

/-- A finite set is affinely independent exactly when it has no dependence but zero. -/
theorem affineIndependent_iff_dependence {s : Finset E} :
    AffineIndependent ℝ ((↑) : s → E) ↔ ∀ w, IsDependence s w → w = 0 := by
  constructor
  · intro h w ⟨h0, h1, h2⟩
    funext p
    by_cases hp : p ∈ s
    · exact affineIndependent_iff.1 h univ (fun q : s => w q)
        ((sum_coe_sort s w).trans h1) ((sum_coe_sort s fun q => w q • q).trans h2) ⟨p, hp⟩
        (mem_univ _)
    · exact h0 p hp
  · intro h
    rw [affineIndependent_iff]
    intro u c h1 h2 q hq
    let w : E → ℝ := fun p => if hp : p ∈ s then (if ⟨p, hp⟩ ∈ u then c ⟨p, hp⟩ else 0) else 0
    have e : ∀ q : s, w q = if q ∈ u then c q else 0 := fun q => dif_pos q.2
    have hw : IsDependence s w := by
      refine ⟨fun p hp => dif_neg hp, ?_, ?_⟩
      · rw [← sum_coe_sort s]
        simp only [e, sum_ite_mem, univ_inter]
        exact h1
      · rw [← sum_coe_sort s]
        simp only [e, ite_smul, zero_smul, sum_ite_mem, univ_inter]
        exact h2
    have := congrFun (h w hw) q
    rw [e q, if_pos hq] at this
    simpa using this

/-- A point of the affine span of a finite set is a weighted sum of it, with weights of sum
one. -/
theorem exists_weights_of_mem_affineSpan {s : Finset E} {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ q ∉ s, w q = 0) ∧ ∑ q ∈ s, w q = 1 ∧ ∑ q ∈ s, w q • q = p := by
  rw [show (s : Set E) = Set.range ((↑) : s → E) from Subtype.range_coe.symm] at hp
  obtain ⟨c, h1, h2⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
  rw [univ.affineCombination_eq_linear_combination _ _ h1] at h2
  refine ⟨fun q => if hq : q ∈ s then c ⟨q, hq⟩ else 0, fun q hq => dif_neg hq, ?_, ?_⟩
  · rw [← sum_coe_sort s]
    simpa using h1
  · rw [← sum_coe_sort s, h2]
    simp

/-- A point of the span of a finite set, not in it, carries a dependence of weight one there. -/
theorem exists_dependence_of_mem_affineSpan [DecidableEq E] {s : Finset E} {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E)) (hps : p ∉ s) :
    ∃ w, IsDependence (insert p s) w ∧ w p = 1 := by
  obtain ⟨c, h0, h1, h2⟩ := exists_weights_of_mem_affineSpan hp
  refine ⟨Function.update (-c) p 1, ⟨fun q hq => ?_, ?_, ?_⟩, by simp⟩
  · rw [mem_insert, not_or] at hq
    simp [hq.1, h0 q hq.2]
  · have e : ∑ q ∈ s, Function.update (-c) p 1 q = ∑ q ∈ s, -c q :=
      sum_congr rfl fun q hq => Function.update_of_ne (ne_of_mem_of_not_mem hq hps) _ _
    simp [sum_insert hps, e, h1]
  · have e : ∑ q ∈ s, Function.update (-c) p 1 q • q = ∑ q ∈ s, -(c q • q) :=
      sum_congr rfl fun q hq => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hps), Pi.neg_apply, neg_smul]
    simp [sum_insert hps, e, h2]

/-- A point at which a dependence does not vanish lies in the span of the others. -/
theorem IsDependence.mem_affineSpan_erase [DecidableEq E] {s : Finset E} {w : E → ℝ}
    (h : IsDependence s w) {z : E} (hz : w z ≠ 0) :
    z ∈ affineSpan ℝ (s.erase z : Set E) := by
  have hzs : z ∈ s := by by_contra hzs; exact hz (h.1 z hzs)
  have h1 := h.2.1
  have h2 := h.2.2
  rw [← add_sum_erase _ _ hzs] at h1 h2
  have hc : ∑ q ∈ s.erase z, (-(w z)⁻¹ * w q) = 1 := by
    rw [← mul_sum, eq_neg_of_add_eq_zero_right h1]
    field_simp
  have hv : ∑ q ∈ s.erase z, (-(w z)⁻¹ * w q) • q = z := by
    simp only [mul_smul]
    rw [← smul_sum, eq_neg_of_add_eq_zero_right h2, smul_neg, smul_smul]
    simp [hz]
  have hm := affineCombination_mem_affineSpan (p := ((↑) : ↥(s.erase z) → E))
    (w := fun q : ↥(s.erase z) => -(w z)⁻¹ * w q) (s := univ)
    ((sum_coe_sort (s.erase z) fun q => -(w z)⁻¹ * w q).trans hc)
  rw [univ.affineCombination_eq_linear_combination _ _
    ((sum_coe_sort (s.erase z) fun q => -(w z)⁻¹ * w q).trans hc),
    (sum_coe_sort (s.erase z) fun q => (-(w z)⁻¹ * w q) • q).trans hv,
    show Set.range ((↑) : ↥(s.erase z) → E) = (s.erase z : Set E) from Subtype.range_coe] at hm
  exact hm

/-- A point outside the span of a set is separated from it by an affine function. -/
theorem exists_affine_eq_one {s : Set E} {p : E} (hp : p ∉ affineSpan ℝ s) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ q ∈ s, g q = 0) ∧ g p = 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨AffineMap.const ℝ E 1, by simp, rfl⟩
  have hv : p - o ∉ vectorSpan ℝ s := fun hv => hp <| by
    have := AffineSubspace.vadd_mem_of_mem_direction (s := affineSpan ℝ s)
      (by rw [direction_affineSpan]; exact hv) (subset_affineSpan ℝ s ho)
    simpa using this
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have h0 : ∀ x ∈ vectorSpan ℝ s, φ x = 0 := fun x hx => by
    have := Submodule.mem_map_of_mem (f := φ) hx
    rwa [hker, Submodule.mem_bot] at this
  refine ⟨(φ (p - o))⁻¹ • (φ.toAffineMap - AffineMap.const ℝ E (φ o)), fun q hq => ?_, ?_⟩
  · have := h0 _ (vsub_mem_vectorSpan ℝ hq ho)
    rw [vsub_eq_sub, map_sub] at this
    simp [this]
  · simpa [map_sub] using inv_mul_cancel₀ hφ

/-- An affine function takes any prescribed values on affinely independent points. -/
theorem exists_affine_eqOn {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h : E → ℝ) : ∃ f : E →ᵃ[ℝ] ℝ, ∀ p ∈ s, f p = h p := by
  induction s using Finset.induction with
  | empty => exact ⟨AffineMap.const ℝ E 0, by simp⟩
  | @insert p s hps ih =>
    obtain ⟨f, hf⟩ := ih (hs.mono (by simp))
    have hp : p ∉ affineSpan ℝ (s : Set E) := fun hmem => by
      obtain ⟨w, hw, hwp⟩ := exists_dependence_of_mem_affineSpan hmem hps
      simp [affineIndependent_iff_dependence.1 hs w hw] at hwp
    obtain ⟨g, hg0, hg1⟩ := exists_affine_eq_one hp
    refine ⟨f + (h p - f p) • g, fun q hq => ?_⟩
    rcases mem_insert.1 hq with rfl | hq
    · simp [hg1]
    · simp [hf q hq, hg0 q hq]

/-- Two affine functions that agree on a set agree on its affine span. -/
theorem eqOn_affineSpan {s : Set E} {f g : E →ᵃ[ℝ] ℝ} (h : ∀ q ∈ s, f q = g q) {p : E}
    (hp : p ∈ affineSpan ℝ s) : f p = g p :=
  AffineMap.eqOn_affineSpan (f := f) (g := g) h hp

/-- An affine function of a combination with weights of sum one is the combination of its
values. -/
theorem sum_mul_affine_eq {s : Finset E} {c : E → ℝ} {x : E} (h1 : ∑ q ∈ s, c q = 1)
    (h2 : ∑ q ∈ s, c q • q = x) (g : E →ᵃ[ℝ] ℝ) : ∑ q ∈ s, c q * g q = g x := by
  have e : ∀ q, g q = g.linear q + g 0 := fun q => congrFun g.decomp q
  calc ∑ q ∈ s, c q * g q = ∑ q ∈ s, (c q * g.linear q + c q * g 0) :=
        sum_congr rfl fun q _ => by rw [e, mul_add]
    _ = g.linear (∑ q ∈ s, c q • q) + (∑ q ∈ s, c q) * g 0 := by
        simp [sum_add_distrib, map_sum, ← sum_mul]
    _ = g x := by rw [h1, h2, one_mul, e x]

/-- The affine function that is one at `z` and zero at the other points of the independent set
`G`. -/
def coord (G : Finset E) (z : E) : E →ᵃ[ℝ] ℝ :=
  Classical.epsilon fun g : E →ᵃ[ℝ] ℝ => ∀ p ∈ G, g p = if p = z then 1 else 0

/-- An affine coordinate on the points of the simplex. -/
theorem coord_apply {G : Finset E} (hG : AffineIndependent ℝ ((↑) : G → E)) {z p : E}
    (hp : p ∈ G) : coord G z p = if p = z then 1 else 0 :=
  Classical.epsilon_spec (exists_affine_eqOn hG fun p => if p = z then (1 : ℝ) else 0) p hp

/-- The coordinates of a combination of independent points are its weights. -/
theorem coord_eq_weight {G : Finset E} (hG : AffineIndependent ℝ ((↑) : G → E)) {u : E → ℝ}
    {x : E} (h1 : ∑ p ∈ G, u p = 1) (h2 : ∑ p ∈ G, u p • p = x) {z : E} (hz : z ∈ G) :
    coord G z x = u z := by
  rw [← sum_mul_affine_eq h1 h2 (coord G z), sum_congr rfl fun p hp => by rw [coord_apply hG hp]]
  simp [hz]

end SpineCalculus.Regular

end
