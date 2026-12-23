/-
Tests for the difference of restrictions.
-/
import Canon.Published2.RestrictionDifference
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Int

/-!
# Tests for the difference of restrictions

The difference vanishes exactly on the pairs of functions that are restrictions of one continuous
function on the whole space.  For two closed half circles in the circle and integer values it is not
surjective, as the circle has cohomology in degree one.
-/

namespace Published2.RestrictionDifference.Sanity

open Set

variable {X G : Type*} [TopologicalSpace X] [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] {A B : Set X}

/-- The value of the difference at a point. -/
theorem restrictionDifference_apply (f : C(A, G)) (g : C(B, G)) (x : ↥(A ∩ B)) :
    restrictionDifference A B G (f, g) x = f ⟨x, x.2.1⟩ - g ⟨x, x.2.2⟩ :=
  rfl

/-- For two open sets that cover the space, the difference vanishes exactly on the pairs that are
restrictions of one continuous function. -/
theorem restrictionDifference_eq_zero_iff (hA : IsOpen A) (hB : IsOpen B) (h : A ∪ B = univ)
    (f : C(A, G)) (g : C(B, G)) :
    restrictionDifference A B G (f, g) = 0 ↔
      ∃ k : C(X, G), k.restrict A = f ∧ k.restrict B = g := by
  classical
  constructor
  · intro h0
    have h1 (x : X) (ha : x ∈ A) (hb : x ∈ B) : f ⟨x, ha⟩ = g ⟨x, hb⟩ :=
      sub_eq_zero.1 (DFunLike.congr_fun h0 ⟨x, ha, hb⟩)
    have h2 (x : X) (ha : x ∉ A) : x ∈ B := (h.symm ▸ mem_univ x : x ∈ A ∪ B).resolve_left ha
    let k : X → G := fun x => if ha : x ∈ A then f ⟨x, ha⟩ else g ⟨x, h2 x ha⟩
    have hf : k ∘ Subtype.val = f := funext fun x => dif_pos x.2
    have hg : k ∘ Subtype.val = g := funext fun x => by
      by_cases ha : x.1 ∈ A
      · exact (dif_pos ha).trans (h1 x ha x.2)
      · exact dif_neg ha
    have hk : Continuous k := continuous_iff_continuousAt.2 fun x => by
      by_cases ha : x ∈ A
      · exact (hA.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, ha⟩)).1
          (hf ▸ f.continuous.continuousAt)
      · exact (hB.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, h2 x ha⟩)).1
          (hg ▸ g.continuous.continuousAt)
    exact ⟨⟨k, hk⟩, DFunLike.coe_injective hf, DFunLike.coe_injective hg⟩
  · rintro ⟨k, rfl, rfl⟩
    ext x
    exact sub_self (k x)

/-- On two connected sets with disconnected intersection, not every integer-valued function on the
intersection is a difference. -/
theorem not_surjective_of_not_isPreconnected (hA : IsPreconnected A) (hB : IsPreconnected B)
    (h : ¬ IsPreconnected (A ∩ B)) : ¬ Function.Surjective (restrictionDifference A B ℤ) := by
  refine fun hs => h (isPreconnected_of_forall_constant fun u hu x hx y hy => ?_)
  have hu' : Continuous fun z : ↥(A ∩ B) => if u z then (1 : ℤ) else 0 :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℤ) else 0)).comp
      (continuousOn_iff_continuous_domRestrict.1 hu)
  obtain ⟨⟨f, g⟩, hfg⟩ := hs ⟨_, hu'⟩
  have hf : f ⟨x, hx.1⟩ = f ⟨y, hy.1⟩ :=
    PreconnectedSpace.constant (isPreconnected_iff_preconnectedSpace.1 hA) f.continuous
  have hg : g ⟨x, hx.2⟩ = g ⟨y, hy.2⟩ :=
    PreconnectedSpace.constant (isPreconnected_iff_preconnectedSpace.1 hB) g.continuous
  have hx' : f ⟨x, hx.1⟩ - g ⟨x, hx.2⟩ = if u x then 1 else 0 := DFunLike.congr_fun hfg ⟨x, hx⟩
  have hy' : f ⟨y, hy.1⟩ - g ⟨y, hy.2⟩ = if u y then 1 else 0 := DFunLike.congr_fun hfg ⟨y, hy⟩
  rw [hf, hg, hy'] at hx'
  revert hx'
  cases u x <;> cases u y <;> simp

/-- A function on the two end points of two closed half circles is not always a difference of
continuous integer-valued functions on the half circles. -/
theorem not_surjective_circle :
    ¬ Function.Surjective (restrictionDifference (Circle.exp '' Icc 0 Real.pi)
      (Circle.exp '' Icc (-Real.pi) 0) ℤ) := by
  have hc {s : Set ℝ} : ContinuousOn Circle.exp s := Circle.exp.continuous.continuousOn
  refine not_surjective_of_not_isPreconnected (isPreconnected_Icc.image _ hc)
    (isPreconnected_Icc.image _ hc) fun h => ?_
  have h1 : (1 : Circle) ∈ Circle.exp '' Icc 0 Real.pi ∩ Circle.exp '' Icc (-Real.pi) 0 :=
    ⟨⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Circle.exp_zero⟩, ⟨0, ⟨by simp [Real.pi_pos.le], le_rfl⟩,
      Circle.exp_zero⟩⟩
  have h2 : Circle.exp Real.pi ∈ Circle.exp '' Icc 0 Real.pi ∩ Circle.exp '' Icc (-Real.pi) 0 :=
    ⟨⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, rfl⟩, ⟨-Real.pi, ⟨le_rfl, by simp [Real.pi_pos.le]⟩, by
      rw [Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩⟩⟩
  obtain ⟨z, ⟨⟨s, hs, hz⟩, ⟨t, ht, hz'⟩⟩, h0⟩ := h.intermediate_value h2 h1
    (f := fun z : Circle => (z : ℂ).re)
    (Complex.continuous_re.comp continuous_subtype_val).continuousOn
    (show (0 : ℝ) ∈ _ from ⟨by simp [Circle.coe_exp], by simp⟩)
  have hs' : 0 ≤ (z : ℂ).im := by
    rw [← hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_mem_Icc hs
  have ht' : (z : ℂ).im ≤ 0 := by
    rw [← hz', Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1
  exact z.coe_ne_zero (Complex.ext h0 (le_antisymm ht' hs'))

end Published2.RestrictionDifference.Sanity
