/-
Tests for the limit algebra of the tensor powers of an object.
-/
import Canon.Lemmas.Links2.TensorPowerTower.Positive
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Published2.TensorPowerTower.Limit

/-!
# Tests for the limit algebra of the tensor powers of an object

The limit algebra is Mathlib's direct limit of the algebras `End (A^{⊗n})`, with the adjoints of the
powers as involution.  The involution is positive.  For the unit object the limit algebra consists
of the scalars.  For graded Hilbert spaces of dimension two or more it has no finite dimension.
-/

namespace Published2.TensorPowerTower.LimitTest

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C]

/-- **Direct limit.**  The limit algebra is Mathlib's direct limit of the algebras `End (A^{⊗n})`
along the maps `f ↦ 1_A ⊗ f`, and its involution is the adjoint on each of them. -/
theorem exists_directLimitEquiv (A : C) :
    ∃ e : DirectLimit (fun n => End (BraidRep.tensorPow A n))
        (fun _ _ h => AlgTower.chainMap (step A) h) ≃ₐ[ℂ] LimitAlgebra A,
      ∀ (n : ℕ) (f : End (BraidRep.tensorPow A n)),
        star (e ⟦⟨n, f⟩⟧) = e ⟦⟨n, dagger (C := C) f⟩⟧ :=
  ⟨LimitAlgebra.directLimitEquiv A, LimitAlgebra.star_ofLevel⟩

/-- The involution is positive. -/
theorem eq_zero_of_star_mul_self (A : C) (x : LimitAlgebra A) (h : star x * x = 0) : x = 0 :=
  LimitAlgebra.eq_zero_of_star_mul_self h

variable (C) in
omit [IsUnitaryFusion C] in
/-- For the unit object the limit algebra consists of the scalars. -/
theorem bijective_algebraMap_unit : Function.Bijective (algebraMap ℂ (LimitAlgebra (𝟙_ C))) := by
  have hs (n : ℕ) : Function.Bijective (step (𝟙_ C) n) := by
    let X := BraidRep.tensorPow (𝟙_ C) n
    have h (f : X ⟶ X) : 𝟙_ C ◁ f = (λ_ X).hom ≫ f ≫ (λ_ X).inv := id_whiskerLeft f
    refine ⟨fun f g hfg => ?_, fun (g : 𝟙_ C ⊗ X ⟶ 𝟙_ C ⊗ X) => ⟨(λ_ X).inv ≫ g ≫ (λ_ X).hom, ?_⟩⟩
    · simpa using (h f).symm.trans (Eq.trans hfg (h g))
    · exact (h _).trans (by simp [X])
  have h0 : Function.Bijective (LimitAlgebra.ofLevel (A := 𝟙_ C) 0) := by
    refine ⟨LimitAlgebra.ofLevel_injective (fun n => (hs n).1) 0, fun x => ?_⟩
    obtain ⟨m, hm⟩ := LimitAlgebra.exists_ofLevel x
    obtain ⟨f, rfl⟩ := hm m le_rfl
    clear hm
    induction m with
    | zero => exact ⟨f, rfl⟩
    | succ m ih =>
      obtain ⟨g, rfl⟩ := (hs m).2 f
      obtain ⟨g', hg'⟩ := ih g
      exact ⟨g', hg'.trans (LimitAlgebra.ofLevel_step m g).symm⟩
  have h : Function.Bijective (LimitAlgebra.ofLevel (A := 𝟙_ C) 0 ∘ algebraMap ℂ _) :=
    h0.comp (IsFusion.unit_end (k := ℂ) (C := C))
  exact funext (LimitAlgebra.ofLevel (A := 𝟙_ C) 0).commutes ▸ h

end General

/-- For a graded Hilbert space of dimension two or more the limit algebra contains the diagonal
matrices of the size of every power, so that it has no finite dimension. -/
theorem not_finiteDimensional {G : Type} [Group G] [Finite G]
    {ω : groupCohomology.mulCocycles₃ G ℂˣ} [VecG.IsUnitaryCocycle ω] (A : VecG ℂ ω)
    (hA : 1 < Fintype.card A.ι) : ¬ FiniteDimensional ℂ (LimitAlgebra A) := fun _ => by
  have hA' : ¬ Limits.IsZero A := fun h => by
    obtain ⟨i⟩ : Nonempty A.ι := Fintype.card_pos_iff.1 (by omega)
    have := congrArg (fun f => VecG.mat f i i) (h.eq_of_src (𝟙 A) 0)
    simp at this
  let n := Module.finrank ℂ (LimitAlgebra A)
  let X := BraidRep.tensorPow A n
  have hX (n : ℕ) : Fintype.card (BraidRep.tensorPow A n).ι = Fintype.card A.ι ^ n := by
    induction n with
    | zero => exact Fintype.card_punit
    | succ n ih => exact (Fintype.card_prod A.ι _).trans (ih ▸ (pow_succ' _ n).symm)
  let D : (X.ι → ℂ) →ₗ[ℂ] End X :=
    { toFun := VecG.mono (.refl X.ι) (.refl X)
      map_add' := fun s t => VecG.hom_ext fun i j => by
        change (if i = j then s i + t i else 0) =
          (if i = j then s i else 0) + if i = j then t i else 0
        split_ifs <;> simp
      map_smul' := fun r s => VecG.hom_ext fun i j => by
        change (if i = j then r * s i else 0) = r * if i = j then s i else 0
        split_ifs <;> simp }
  have hD : Function.Injective D := fun s t h => funext fun i => by
    simpa [D, VecG.mat_mono_apply] using congrArg (fun f => VecG.mat f i i) h
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (LimitAlgebra.ofLevel n).toLinearMap ∘ₗ D)
    ((LimitAlgebra.ofLevel_injective_of_not_isZero hA' n).comp hD)
  rw [Module.finrank_fintype_fun_eq_card, hX] at h
  exact h.not_gt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hA n))

end Published2.TensorPowerTower.LimitTest
