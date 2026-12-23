import Canon.Other.Proofs.Lemmas.Skein.Homotopy.AvoidingBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.KnotLoop
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Shadow
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.ENat

/-!
# Characters in the support bound the dimension from below

Functionals on a skein module with different shadows are linearly independent: beside a link a
knot in each class multiplies each by the value of its shadow. So the dimension of the skein
module is at least the number of characters in the support.
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {A : ℂˣ} {x₀ : M} {N : ℕ}

/-- A linear relation between functionals with shadows stays one when each is multiplied by the
value of its shadow at a fixed class. -/
theorem sum_smul_shadow_eq_zero (hE : Module.finrank ℝ E = 3) {ι : Type*} {s : Finset ι}
    {χ : ι → FundamentalGroup M x₀ → ℂ} {φ : ι → SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hφ : ∀ i, HasShadow N (χ i) (φ i)) {c : ι → ℂ} (hc : ∑ i ∈ s, c i • φ i = 0)
    (g : FundamentalGroup M x₀) : ∑ i ∈ s, (c i * χ i g) • φ i = 0 := by
  obtain ⟨K, hK, hg⟩ := exists_knot_loopRepresents (I := I) hE x₀ g
  refine SkeinModule.hom_ext fun L => ?_
  obtain ⟨L', hiso, -, hd⟩ := exists_isIsotopic_avoiding hE L (fun _ : Unit => K) isOpen_univ
    (Set.subset_univ _)
  have h := LinearMap.congr_fun hc
    (SkeinModule.threadBeside o A (Chebyshev.C ℂ (N : ℤ)) L' K (hd ()))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    hφ _ L' K (hd ()) hK g (hg _)] at h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  ring

/-- Non-zero functionals with different shadows are linearly independent. -/
theorem linearIndependent_of_hasShadow (hE : Module.finrank ℝ E = 3) {ι : Type*}
    {χ : ι → FundamentalGroup M x₀ → ℂ} {φ : ι → SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hφ : ∀ i, HasShadow N (χ i) (φ i)) (hne : ∀ i, φ i ≠ 0) (hχ : Function.Injective χ) :
    LinearIndependent ℂ φ := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro c hc
    have hs : ∀ i ∈ s, c i = 0 := by
      intro i hi
      obtain ⟨g, hg⟩ := Function.ne_iff.1 (hχ.ne (ne_of_mem_of_not_mem hi ha))
      have h := ih (fun j => c j * (χ j g - χ a g)) ?_ i hi
      · exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hg)
      · have h₁ := sum_smul_shadow_eq_zero hE hφ hc g
        have h₂ : χ a g • ∑ j ∈ insert a s, c j • φ j = 0 := by rw [hc, smul_zero]
        rw [Finset.smul_sum] at h₂
        have h₃ := congrArg₂ (· - ·) h₁ h₂
        simp only [sub_zero, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul] at h₃
        rw [Finset.sum_insert ha] at h₃
        simpa [mul_comm (χ a g), mul_sub] using h₃
    rw [Finset.sum_insert ha, Finset.sum_eq_zero fun i hi => by rw [hs i hi, zero_smul],
      add_zero] at hc
    exact Finset.forall_mem_insert _ _ _ |>.2
      ⟨(smul_eq_zero.1 hc).resolve_right (hne a), hs⟩

/-- The skein module has at least the dimension of the number of characters in the support. -/
theorem toENat_mk_le_toENat_rank_skeinModule (hE : Module.finrank ℝ E = 3)
    {X : Set (FundamentalGroup M x₀ → ℂ)} (hX : X ⊆ shadowSupport o A x₀ N) :
    Cardinal.toENat (Cardinal.mk X) ≤
      Cardinal.toENat (Module.rank ℂ (SkeinModule o ℂ A)) := by
  rcases lt_or_ge (Module.rank ℂ (SkeinModule o ℂ A)) Cardinal.aleph0 with hfin | hinf
  · have : Module.Finite ℂ (SkeinModule o ℂ A) := Module.rank_lt_aleph0_iff.1 hfin
    choose φ hne hφ using fun χ : X => (hX χ.2).2
    have h := (linearIndependent_of_hasShadow hE (χ := fun χ : X => χ.1) hφ hne
      Subtype.val_injective).cardinal_lift_le_rank
    rw [← Module.finrank_eq_rank ℂ (Module.Dual ℂ (SkeinModule o ℂ A)), Subspace.dual_finrank_eq,
      Module.finrank_eq_rank] at h
    simpa using OrderHomClass.mono Cardinal.toENat h
  · simp [Cardinal.toENat_eq_top.2 hinf]

end Canon.Skein
