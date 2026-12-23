import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring.Sanity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal

universe u

open CategoryTheory MonoidalCategory Limits ZeroObject

namespace QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.Multiring

section Zero

variable {C₁ : Type*} {C₂ : Type*} [Category C₁] [Category C₂]

/-- The first component of a zero object of `C₁ × C₂` is a zero object. -/
lemma isZero_fst {X : C₁ × C₂} (h : IsZero X) : IsZero X.1 := by
  refine ⟨fun Y => ⟨⟨⟨(h.to_ (Y, X.2)).1⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (Y, X.2)).1⟩, fun f => ?_⟩⟩⟩
  · exact congrArg Prod.fst (h.eq_to (show X ⟶ (Y, X.2) from (f, 𝟙 _)))
  · exact congrArg Prod.fst (h.eq_from (show (Y, X.2) ⟶ X from (f, 𝟙 _)))

/-- The second component of a zero object of `C₁ × C₂` is a zero object. -/
lemma isZero_snd {X : C₁ × C₂} (h : IsZero X) : IsZero X.2 := by
  refine ⟨fun Y => ⟨⟨⟨(h.to_ (X.1, Y)).2⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (X.1, Y)).2⟩, fun f => ?_⟩⟩⟩
  · exact congrArg Prod.snd (h.eq_to (show X ⟶ (X.1, Y) from (𝟙 _, f)))
  · exact congrArg Prod.snd (h.eq_from (show (X.1, Y) ⟶ X from (𝟙 _, f)))

end Zero

section Vec

variable (k : Type u) [Field k]

/-- A nonzero object of `Vec` has a nonzero vector. -/
lemma nontrivial_of_not_isZero {V : FGModuleCat.{u} k} (hV : ¬IsZero V) : Nontrivial V.obj := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  refine hV ((IsZero.iff_id_eq_zero V).2 ?_)
  ext x
  exact Subsingleton.elim _ _

/-- Between nonzero objects of `Vec` there is a nonzero morphism. -/
lemma not_subsingleton_hom {V W : FGModuleCat.{u} k} (hV : ¬IsZero V) (hW : ¬IsZero W) :
    ¬Subsingleton (V ⟶ W) := by
  have := nontrivial_of_not_isZero k hV
  have := nontrivial_of_not_isZero k hW
  obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
  obtain ⟨w, hw⟩ := exists_ne (0 : W.obj)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V.obj, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  intro hs
  let f : V ⟶ W := ObjectProperty.homMk (ModuleCat.ofHom (φ.smulRight w))
  have h0 : f.hom.hom v = (0 : V ⟶ W).hom.hom v := by rw [Subsingleton.elim f 0]
  exact smul_ne_zero hφ hw h0

/-- `Vec` is nonzero and has no monoidal decomposition into two nonzero factors. -/
theorem isIndecomposable_vec : MonoidalCategory.IsIndecomposable (FGModuleCat.{u} k) := by
  refine ⟨⟨𝟙_ _, MultiringSanity.IsTensorCategory.not_isZero_tensorUnit
    (h := MultiringSanity.isTensorCategory_vec k)⟩, ?_⟩
  rintro C₁ C₂ _ _ _ _ ⟨e⟩
  let E := e.toEquivalence
  by_contra hne
  push Not at hne
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hne
  have hP : IsZero (E.functor.obj 0) :=
    IsZero.of_full_of_faithful_of_isZero E.inverse _ ((isZero_zero _).of_iso (E.unitIso.app 0).symm)
  have hZ₁ := isZero_fst hP
  have hZ₂ := isZero_snd hP
  have hV : ¬IsZero (E.inverse.obj (A, (E.functor.obj 0).2)) := fun h =>
    hA (isZero_fst (IsZero.of_full_of_faithful_of_isZero E.inverse _ h))
  have hW : ¬IsZero (E.inverse.obj ((E.functor.obj 0).1, B)) := fun h =>
    hB (isZero_snd (IsZero.of_full_of_faithful_of_isZero E.inverse _ h))
  apply not_subsingleton_hom k hV hW
  refine ⟨fun f g => E.fullyFaithfulInverse.homEquiv.symm.injective ?_⟩
  exact Prod.hom_ext (hZ₁.eq_of_tgt _ _) (hZ₂.eq_of_src _ _)

/-- `Vec` is an indecomposable multitensor category. -/
theorem isIndecomposableMultitensorCategory_vec :
    IsIndecomposableMultitensorCategory k (FGModuleCat.{u} k) where
  toIsMultitensorCategory := MultiringSanity.isMultitensorCategory_vec k
  isIndecomposable := isIndecomposable_vec k

end Vec

/-- Model (EGNO §4.3): finite-dimensional rational vector spaces form an indecomposable
multitensor category. -/
theorem indecomposableVecRat :
    IsIndecomposableMultitensorCategory ℚ (FGModuleCat.{0} ℚ) :=
  isIndecomposableMultitensorCategory_vec ℚ

/-- Model (EGNO Definition 4.2.5(i)): the forgetful fibre functor from finite-dimensional rational
representations of `ℤ/2` to `Vec`, exact and faithful, with `J` its tensorator `μ` and
`F(𝟙) ≅ 𝟙` its unit isomorphism `ε`. -/
noncomputable def forgetRepZModTwo :
    QuasiTensorFunctor ℚ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat.{0} ℚ) where
  toFunctor := Action.forget (FGModuleCat.{0} ℚ) (Multiplicative (ZMod 2))
  tensorIso := NatIso.ofComponents
    (fun X => Functor.Monoidal.μIso (Action.forget (FGModuleCat.{0} ℚ) _) X.1 X.2)
    (fun f => by
      simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Functor.comp_map,
        Functor.prod_map, tensor_map, Functor.Monoidal.μIso_hom]
      exact Functor.LaxMonoidal.μ_natural _ _ _)
  unitIso := Functor.Monoidal.εIso _

end QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.Multiring
