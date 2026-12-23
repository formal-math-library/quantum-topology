/-
A solid torus in a hyperbolic manifold lifted to hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Mathlib.Analysis.Complex.Basic

/-!
# Lifts of solid tori

A continuous injective map of a solid torus into the manifold of a complete structure lifts to
the universal cover of the solid torus, equivariantly for the deck shift and an element `A` of the
group.  The lift of one period is a compact set over the solid torus that meets only its
translates by powers of `A`.

## Main results

* `VolumeConjecture.Expansion.exists_shift_lift`
* `VolumeConjecture.Expansion.exists_tubeLift`
-/

noncomputable section

open Set Metric
open scoped Real

namespace VolumeConjecture.Expansion

open Hyperbolic (UpperHalfSpace CompleteStructure)

variable {X : Type*} [TopologicalSpace X]

/-- **A map of `ℂ × ℝ` of period one in the second variable lifts equivariantly** for the shift
by one and an element of the group. -/
theorem exists_shift_lift (S : CompleteStructure X) {Q : C(ℂ × ℝ, X)}
    (hQ : ∀ z s, Q (z, s + 1) = Q (z, s)) :
    ∃ (Ψ : C(ℂ × ℝ, UpperHalfSpace)) (A : S.Γ), (∀ v, S.proj (Ψ v) = Q v) ∧
      ∀ (n : ℤ) z s, Ψ (z, s + n) = A ^ n • Ψ (z, s) := by
  obtain ⟨q₀, hq₀⟩ := S.proj_surj (Q 0)
  obtain ⟨Ψ, ⟨-, hΨQ⟩, -⟩ :=
    S.proj_isCoveringMap.existsUnique_continuousMap_lifts Q 0 q₀ hq₀
  have hproj : ∀ v, S.proj (Ψ v) = Q v := congrFun hΨQ
  obtain ⟨γ, hγ, hγΨ⟩ := S.proj_eq_iff_exists_mem.1
    (show S.proj (Ψ 0) = S.proj (Ψ (0, 0 + 1)) by rw [hproj, hproj, hQ]; rfl)
  let A : S.Γ := ⟨γ, hγ⟩
  have hone : ∀ z s, Ψ (z, s + 1) = A • Ψ (z, s) := by
    have h : (fun v : ℂ × ℝ => Ψ (v.1, v.2 + 1)) = fun v => γ (Ψ v) :=
      S.proj_isCoveringMap.eq_of_comp_eq
        (Ψ.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
        (γ.continuous.comp Ψ.continuous) (funext fun v => by
          show S.proj (Ψ (v.1, v.2 + 1)) = S.proj (γ (Ψ v))
          rw [← S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, rfl⟩, hproj, hproj, hQ])
        0 hγΨ.symm
    exact fun z s => congrFun h (z, s)
  refine ⟨Ψ, A, hproj, fun n z => ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    intro s
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hone, ih, ← mul_smul, ← mul_self_zpow]
  | pred i ih =>
    intro s
    have h := hone z (s + ((-(i : ℤ) - 1 : ℤ) : ℝ))
    rw [show s + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ih s] at h
    rw [sub_eq_neg_add, _root_.zpow_add, _root_.zpow_neg_one, mul_smul, h, inv_smul_smul,
      ← sub_eq_neg_add]

/-- **The lift of a solid torus**: a compact set over it that meets only its translates by the
powers of one element. -/
theorem exists_tubeLift (S : CompleteStructure X) {φ : closedBall (0 : ℂ) 1 × Circle → X}
    (hφ : Continuous φ) (hinj : Function.Injective φ) :
    ∃ (C : Set UpperHalfSpace) (A : S.Γ), IsCompact C ∧
      (∀ δ : S.Γ, ∀ q ∈ C, δ • q ∈ C → δ ∈ Subgroup.zpowers A) ∧
      (∀ q, S.proj q ∈ range φ → ∃ γ : S.Γ, γ • q ∈ C) ∧ S.proj '' C = range φ := by
  have hpos : ∀ z : ℂ, (0 : ℝ) < max 1 ‖z‖ := fun z =>
    zero_lt_one.trans_le (le_max_left _ _)
  have hmem : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos z).le,
      inv_mul_le_one₀ (hpos z)]
    exact le_max_right _ _
  let r : C(ℂ, closedBall (0 : ℂ) 1) := ⟨fun z => ⟨(max 1 ‖z‖)⁻¹ • z, hmem z⟩,
    Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
      fun z => (hpos z).ne').smul continuous_id) hmem⟩
  have hr : ∀ z : closedBall (0 : ℂ) 1, r z = z := fun z => Subtype.ext (by
    show (max 1 ‖(z : ℂ)‖)⁻¹ • (z : ℂ) = z
    rw [max_eq_left (mem_closedBall_zero_iff.1 z.2), inv_one, one_smul])
  let Q : C(ℂ × ℝ, X) := ⟨fun v => φ (r v.1, Circle.exp (2 * π * v.2)), hφ.comp (by fun_prop)⟩
  obtain ⟨Ψ, A, hproj, hshift⟩ := exists_shift_lift S (Q := Q) fun z s => by
    show φ _ = φ _
    simp only [mul_add, mul_one]
    rw [Circle.periodic_exp]
  set C : Set UpperHalfSpace := Ψ '' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) with hC
  have himg : S.proj '' C = range φ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
      exact hproj v ▸ mem_range_self _
    · rintro _ ⟨⟨z, e⟩, rfl⟩
      set a := Complex.arg (e : ℂ) / (2 * π)
      refine ⟨Ψ (z, Int.fract a), ⟨_, ⟨z.2, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, rfl⟩, ?_⟩
      rw [hproj]
      show φ (r z, Circle.exp (2 * π * Int.fract a)) = φ (z, e)
      rw [hr, Int.fract, mul_sub, show 2 * π * a = Complex.arg (e : ℂ) by simp [a]; field_simp,
        Circle.exp_sub, Circle.exp_two_pi_mul_int, div_one, Circle.exp_arg]
  refine ⟨C, A, (isCompact_closedBall _ _ |>.prod isCompact_Icc).image Ψ.continuous, ?_, ?_, himg⟩
  · rintro δ _ ⟨⟨z, s⟩, ⟨hz, -⟩, rfl⟩ ⟨⟨z', s'⟩, ⟨hz', -⟩, he⟩
    have h : Q (z, s) = Q (z', s') := by
      rw [← hproj, ← hproj, he]
      exact S.proj_eq_iff_exists_mem.2 ⟨δ, δ.2, rfl⟩
    obtain ⟨hzz, hexp⟩ := Prod.ext_iff.1 (hinj h)
    obtain rfl : z = z' := by
      simpa [hr ⟨z, hz⟩, hr ⟨z', hz'⟩] using congrArg Subtype.val hzz
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp.symm
    have hs : s' = s + n := by
      field_simp at hn
      linarith
    rw [hs, hshift] at he
    refine ⟨n, Subtype.ext (mul_inv_eq_one.1 ?_)⟩
    have hfix : ((A ^ n * δ⁻¹ : S.Γ)) • (δ • Ψ (z, s)) = δ • Ψ (z, s) := by
      rw [mul_smul, inv_smul_smul, he]
    exact S.free _ (A ^ n * δ⁻¹).2 _ hfix
  · intro q hq
    rw [← himg] at hq
    obtain ⟨c, hc, hcq⟩ := hq
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hcq.symm
    exact ⟨⟨γ, hγ⟩, hc⟩

end VolumeConjecture.Expansion

end
