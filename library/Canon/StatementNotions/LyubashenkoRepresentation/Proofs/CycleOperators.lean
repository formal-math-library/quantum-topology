import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy
import Canon.Lemmas.TensorCat.STransformIso
import Canon.StatementNotions.LyubashenkoRepresentation
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.HandleCopairing

/-!
# The operators of the cycles from the operators of the coend

Lyubashenko's operators for the cycles of the handles are made of the twist `T` of the coend, of its
conjugate by `S` and of the twist of the inner legs of two factors, whatever multiple of the
integral is used for `S`.

## Main results

* `StatementNotions.exists_isCycleOperators`: they are made of `T`, `S⁻¹ T S` and `(T ⊗ T) Ω`.
-/

open CategoryTheory hiding tensorPow
open MonoidalCategory TensorCat BraidRep

noncomputable section

universe v u

namespace StatementNotions

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F}
  {T S : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}

/-- **The operators of the cycles** are made of the twist of the coend, its conjugate by `S` and the
twist of the inner legs, for any normalisation of the integral. -/
theorem exists_isCycleOperators (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hF : IsDualCoend (𝟭 C) F i) {c : k}
    (hop : Lyubashenko.IsHandleOperators θ i w Δ (c • Λ) T S J) (n : ℕ) :
    ∃ R : ∀ X : C, F ⊗ X ≅ F ⊗ X, (∀ X, IsRightMonodromy (𝟭 C) F i X (R X).hom) ∧
      IsCycleOperators θ hF Λ
        (Fin.cases (atFactor T (n + 1) (Fin.last n)) fun j => atPair J n j.rev)
        (fun j => atFactor (S ≪≫ T ≪≫ S.symm) (n + 1) j.rev) (fun j => atFactor T (n + 1) j.rev)
        fun j =>
          atTail (fun m => (T ⊗ᵢ θ.app (tensorPow F m)) ≪≫ R (tensorPow F m)) (n + 1) j.rev := by
  obtain ⟨m, ε, hm, hε, hΛ, hn⟩ := hop.exists_isTwoSidedIntegral
  obtain ⟨-, -, -, -, -, -, -, -, hr, -⟩ := DGGPR.exists_loop hC h1 hop
  have hc : c ≠ 0 := by
    rintro rfl
    refine id_nonzero (𝟙_ C) ?_
    rw [← hn, zero_smul, Limits.zero_comp, Limits.zero_comp]
  have hω := hop.isLeftCoendPairing.2
  have hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
    simpa using hop.isCoendComul.2 X
  obtain ⟨Ω, hΩ⟩ := exists_coendMonodromyIso hF
  choose R hR using exists_rightMonodromyIso hF
  have hJ : J = Ω ≪≫ (T ⊗ᵢ T) :=
    Iso.ext ((DGGPR.joinOperator_eq hop.isRibbon hF hω hΔ hop.comp_T hop.comp_J).2.trans
      (congrArg (· ≫ (T.hom ⊗ₘ T.hom)) (DGGPR.innerPairing_eq hF hω hΔ hΩ)))
  let S' : F ≅ F :=
    { hom := c⁻¹ • S.hom
      inv := c • S.inv
      hom_inv_id := by simp [smul_smul, hc]
      inv_hom_id := by simp [smul_smul, hc] }
  have hS : S'.hom = sTransformMinus (𝟭 C) hε hΩ Λ := by
    rw [hΩ.sTransformMinus_eq hε hω hΔ]
    change c⁻¹ • S.hom = _
    rw [hr]
    simp [smul_smul, hc]
  have hST : S' ≪≫ T ≪≫ S'.symm = S ≪≫ T ≪≫ S.symm := Iso.ext (by simp [S', smul_smul, hc])
  have hΛ' : IsTwoSidedIntegral m ε Λ := by
    have key := fun x y : F ⟶ F => (smul_right_injective (F ⟶ F) hc).eq_iff (a := x) (b := y)
    simpa [IsTwoSidedIntegral, key] using hΛ
  refine ⟨R, hR, hop.isRibbon, m, ε, hε, Ω, hΩ, fun _ => R _, T, S', hm, hΛ', fun _ => hR _,
    hop.comp_T, hS, congrArg (atFactor T (n + 1)) (Fin.rev_zero n).symm, fun j => hJ ▸ rfl,
    fun j => ⟨by rw [hST], rfl, rfl⟩⟩

end StatementNotions

end
