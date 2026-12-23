import Canon.Lemmas.StringNet.SplitEdge
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.OrthonormalFamily

/-!
# Tests for orthonormal families of morphisms

* For a simple source a family is orthonormal exactly when the scalars of `v i ≫ (v j)†` are the
  Kronecker delta, which is orthonormality for the inner product of the multiplicity space.
* Every multiplicity space of a C*-fusion category has an orthonormal family that spans it, and
  an orthonormal family in `Hom(𝟙, Y)` is linearly independent.
* In vector spaces the two coordinate vectors of the plane are orthonormal; a repeated vector and
  a vector of length two are not.
-/

namespace TensorCat.OrthonormalFamilySanity

universe v u w

open CategoryTheory MonoidalCategory DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [IsLocallyFinite ℂ C]
  [DaggerCategory C] [IsCStarCat C] {S Y : C} [Simple S] {ι : Type w} [DecidableEq ι]

omit [IsCStarCat C] in
/-- For a simple source, orthonormality says that the inner products are the Kronecker delta. -/
theorem isOrthonormalFamily_iff_daggerInner (v : ι → (S ⟶ Y)) :
    IsOrthonormalFamily v ↔ ∀ i j, daggerInner (v i) (v j) = if i = j then 1 else 0 := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [comp_dagger_eq_daggerInner_smul]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    exact ⟨fun e => smul_id_injective ℂ (id_nonzero S) (e.trans (one_smul ℂ _).symm),
      fun e => by rw [e, one_smul]⟩
  · rw [if_neg h, if_neg h]
    exact ⟨fun e => smul_id_injective ℂ (id_nonzero S) (e.trans (zero_smul ℂ _).symm),
      fun e => by rw [e, zero_smul]⟩

/-- It is orthonormality in Mathlib's sense for the inner product of the multiplicity space. -/
theorem isOrthonormalFamily_iff_orthonormal (v : ι → (S ⟶ Y)) :
    IsOrthonormalFamily v ↔
      @Orthonormal ℂ (S ⟶ Y) _
        (@InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ Y) _ _ _
          (homInnerCore S Y)).toSeminormedAddCommGroup
        (InnerProductSpace.ofCore (homInnerCore S Y).toCore) ι v := by
  let _ : NormedAddCommGroup (S ⟶ Y) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ Y) _ _ _ (homInnerCore S Y)
  let _ : InnerProductSpace ℂ (S ⟶ Y) := InnerProductSpace.ofCore (homInnerCore S Y).toCore
  rw [orthonormal_iff_ite, isOrthonormalFamily_iff_daggerInner]
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · show daggerInner (v j) (v i) = _
    rw [h, if_congr eq_comm rfl rfl]
  · rw [if_congr eq_comm rfl rfl]
    exact h j i

/-- Every multiplicity space has an orthonormal family through which every vector expands. -/
theorem exists_isOrthonormalFamily :
    ∃ v : Fin (Module.finrank ℂ (S ⟶ Y)) → (S ⟶ Y),
      IsOrthonormalFamily v ∧ Submodule.span ℂ (Set.range v) = ⊤ := by
  obtain ⟨v, hv, hexp, -⟩ := exists_orthonormal_hom S Y
  refine ⟨v, hv, eq_top_iff.2 fun u _ => ?_⟩
  rw [← hexp u]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end General

/-- An orthonormal family of the multiplicity space over the unit is linearly independent. -/
theorem linearIndependent_of_isOrthonormalFamily {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] {Y : C} {n : ℕ}
    (v : Fin n → (𝟙_ C ⟶ Y)) (hv : IsOrthonormalFamily v) : LinearIndependent ℂ v :=
  StringNet.linearIndependent_of_comp_dagger v hv

/-! ### Vector spaces -/

/-- The line. -/
abbrev line : VecG ℂ (1 : groupCohomology.mulCocycles₃ PUnit.{1} ℂˣ) :=
  VecG.single ℂ _ 1

/-- The plane. -/
abbrev plane : VecG ℂ (1 : groupCohomology.mulCocycles₃ PUnit.{1} ℂˣ) :=
  VecG.Obj.of ℂ _ (Fin 2) fun _ => 1

/-- The coordinate vectors of the plane. -/
noncomputable def coordinate (i : Fin 2) : line ⟶ plane :=
  VecG.ofMat (fun _ p => if p = i then 1 else 0) fun _ _ h => absurd (Subsingleton.elim _ _) h

/-- The coordinate vectors are orthonormal. -/
theorem isOrthonormalFamily_coordinate : IsOrthonormalFamily coordinate := by
  intro i j
  apply VecG.hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [VecG.mat_comp_apply]
  change ∑ p : Fin 2, (if p = i then (1 : ℂ) else 0) *
    Star.star (if p = j then (1 : ℂ) else 0) = _
  fin_cases i <;> fin_cases j <;> simp

/-- A repeated vector is not orthonormal. -/
theorem not_isOrthonormalFamily_const :
    ¬ IsOrthonormalFamily fun _ : Fin 2 => coordinate 0 := by
  intro h
  have h' := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit)
    ((isOrthonormalFamily_coordinate 0 0).symm.trans (h 0 1))
  simp at h'

/-- A vector of length two is not orthonormal. -/
theorem not_isOrthonormalFamily_two_smul :
    ¬ IsOrthonormalFamily fun _ : Fin 1 => (2 : ℂ) • coordinate 0 := by
  intro h
  have h' := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) (h 0 0)
  rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
    isOrthonormalFamily_coordinate 0 0] at h'
  simp [VecG.mat_smul_apply] at h'
  norm_num [map_ofNat] at h'

end TensorCat.OrthonormalFamilySanity
