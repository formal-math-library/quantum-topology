/-
Puncture invariants of irreducible representations of the Kauffman bracket skein algebra: proof.
-/
import Canon.Skein.ClassicalShadow.Proofs
import Canon.Skein.ClassicalShadow.Statements
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureCharacter
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Surface.PuncturedType

/-!
# Puncture invariants: proof

Around a puncture, the class of a small loop is central and does not depend on the loop, so it
acts by a scalar, the puncture invariant, which the shadow relation for this loop ties to the
character.

## Main results

* `Skein.existsUnique_isClassicalShadow_and_isPunctureInvariant_proved`
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- The classical shadow theorem with puncture invariants; proved.  For every irreducible
representation `ρ` of the Kauffman bracket skein algebra of a punctured surface on a
finite-dimensional complex vector space: `ρ` has exactly one classical shadow `r`; at each
puncture the small loops around it act by one scalar `q`; and `T_N (q)` is minus the trace of
`r` on such a loop.

Route: the source quotes the theorem, without proof, from the first paper of Bonahon and Wong on the
representations of the skein algebra, and the numbers below are those of that paper. Part (1) is its
Theorem 1, here `Skein.existsUnique_isClassicalShadow_proved`, a punctured surface being of finite
type (`Surface.IsPuncturedSurface.isOfType`) and the hypotheses on `A` making `A ^ 2` a primitive
`N`-th root of unity. Part (2) is Proposition 6 of that paper (the class of a small loop around a
puncture is central), here `Skein.KCF.curveClass_mem_center_of_isPeripheralLoopAround`, with Schur's
lemma `Representation.exists_eq_smul_one_of_mem_center`. Part (3) is its Lemma 17, the shadow
relation applied to a small loop. Departures: the source speaks of one small loop around each
puncture, fixed once and for all; here the puncture invariant is asked of every smooth small loop
and part (3) of every injective loop around the puncture, so three further lemmas enter: a smooth
small loop exists (`Skein.KCF.exists_smooth_isPeripheralLoopAround`), any two smooth small loops
around one puncture have the same class (`Skein.KCF.curveClass_eq_of_isPeripheralLoopAround`), and a
character takes the same value on the elements of the fundamental group representing two loops
around one puncture (`Skein.KCF.character_eq_of_isPeripheralLoopAround`). -/
theorem existsUnique_isClassicalShadow_and_isPunctureInvariant_proved [T2Space S]
    (o : Manifold.Orientation I S)
    {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} (ι : S → Sbar)
    (hS : Surface.IsPuncturedSurface ι g s)
    (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N) (hAN : (A : ℂ) ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → (A : ℂ) ^ n ≠ -1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V)) :
    (∃! r : CharacterVariety.characterSet (FundamentalGroup S x₀), IsClassicalShadow o A ρ r) ∧
      ∀ v ∈ (Set.range ι)ᶜ, ∃ q : ℂ, IsPunctureInvariant o A ρ ι v q ∧
        ∀ r : CharacterVariety.characterSet (FundamentalGroup S x₀), IsClassicalShadow o A ρ r →
          ∀ γ : C(Circle, S), Function.Injective γ →
            Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ) →
            ∀ h : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop h γ →
              (Polynomial.Chebyshev.C ℂ N).eval q = -(r.1 h) := by
  have hT : Surface.IsOfType S g 0 s := hS.isOfType
  have := hT.connectedSpace
  have hpc : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
  have hV : Nontrivial V := Representation.IsIrreducible.nontrivial_space _ hρ
  have hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N := by
    refine IsPrimitiveRoot.mk_of_lt _ hN.pos ?_ fun l hl hlN h1 => ?_
    · rw [← pow_mul, mul_comm, pow_mul, hAN]
      norm_num
    · have h2 : (A : ℂ) ^ l * (A : ℂ) ^ l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        exact h1
      rcases mul_self_eq_one_iff.1 h2 with h | h
      · have h3 : (A : ℂ) ^ (N - l) * (A : ℂ) ^ l = (A : ℂ) ^ N := by
          rw [← pow_add, Nat.sub_add_cancel hlN.le]
        rw [h, mul_one, hAN] at h3
        exact hmin (N - l) (by omega) (by omega) h3
      · exact hmin l hl hlN h
  have hord : orderOf ((A : ℂ) ^ 2) = N := hA.eq_orderOf.symm
  refine ⟨existsUnique_isClassicalShadow_proved o hT x₀ A hN hA hAN ρ hρ, fun v hv => ?_⟩
  have hv' : v ∉ Set.range ι := hv
  obtain ⟨γ₀, hinj₀, hsm₀, himm₀, hint₀, f₀, hf₀, hfC₀, hfV₀, -⟩ :=
    KCF.exists_smooth_isPeripheralLoopAround o ι hS hv' (U := Set.univ) Filter.univ_mem
  have hper₀ : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ₀) :=
    Surface.isPeripheralLoopAround_iff.2
      ⟨fun h => hv' (Set.image_subset_range _ _ h), f₀, hf₀, hfC₀, hfV₀⟩
  obtain ⟨q, hq⟩ := Representation.exists_eq_smul_one_of_mem_center ρ hρ
    (KCF.curveClass_mem_center_of_isPeripheralLoopAround o A ι hS hv' γ₀ hinj₀ hsm₀ himm₀ hint₀
      hper₀)
  refine ⟨q, ⟨⟨g, s, hS⟩, hv', fun γ hinj hsm himm hint hper => ?_⟩,
    fun r hr γ hinj hper h hh => ?_⟩
  · rw [KCF.curveClass_eq_of_isPeripheralLoopAround o A ι hS hv' γ γ₀ hinj hsm himm hint hper
      hinj₀ hsm₀ himm₀ hint₀ hper₀, hq]
  · obtain ⟨h₀, hh₀⟩ := FundamentalGroup.exists_representsLoop x₀ γ₀
    have e1 : r.1 h = r.1 h₀ :=
      KCF.character_eq_of_isPeripheralLoopAround ι hS γ γ₀ hinj hinj₀ hper hper₀ hh hh₀ r.2
    have e2 := hr.2.2 γ₀ hinj₀ hsm₀ himm₀ hint₀ h₀ hh₀
    rw [hq, hord, ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply,
      Algebra.algebraMap_eq_smul_one] at e2
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have e3 : (aeval q (Chebyshev.C ℂ N)) • w = (-(r.1 h₀)) • w := by
      have := congrArg (fun T : Module.End ℂ V => T w) e2
      simpa using this
    have e4 := smul_left_injective ℂ hw e3
    rw [e1, ← e4]
    exact (Polynomial.coe_aeval_eq_eval q ▸ rfl)

end Skein
