/-
Tests for the equivalence of Drinfeld centres induced by an invertible bimodule category.
-/
import Canon.Lemmas.Published5.CentreComparison
import Canon.Published5.CentreEquivalence
import Canon.Published5.InvertibleBimodule.Sanity

/-!
# Tests for the equivalence of Drinfeld centres

* `F z` is the central object `w` with `z ⊙ₗ - ≅ - ⊙ᵣ w`, and there is no other one.
* The isomorphisms `z ⊙ₗ m ≅ m ⊙ᵣ F z` are compatible with all the structure, and `F` is the only
  monoidal functor with such isomorphisms.
* `F` takes the braiding to the braiding, so it respects which objects centralize each other.
* The tensor category itself induces the identity, and over a fusion category nothing else does.
* Over the lines of `ℤ/3` two invertible bimodule categories induce different functors.
* Over a fusion category every braided autoequivalence of the Drinfeld centre is induced by an
  invertible bimodule category.
-/

noncomputable section

namespace Published5.CentreEquivalenceSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open FurtherTheory.CentreAutoequivalence (Realises Turning exists_turning_regular realises_regular)

open InvertibleBimoduleSanity (isInvertibleBimodule_regular)

universe w

section General

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}

/-- The value at `z` is the central object `w` with `z ⊙ₗ - ≅ - ⊙ᵣ w`. -/
theorem nonempty_obj_iso_iff (hM : IsInvertibleBimodule M) (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) : Nonempty ((centreEquivalence hM).functor.obj z ≅ w) ↔
      Nonempty (M.actCenterObj z ≅ M.actCenterRightObj w) := by
  obtain ⟨φ, -⟩ := exists_centreEquivalence_comparison hM
  let R := M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  have : R.IsEquivalence := hM.isEquivalence_right
  exact ⟨fun ⟨i⟩ => ⟨(φ.app z).symm ≪≫ R.mapIso i⟩, fun ⟨i⟩ => ⟨R.preimageIso (φ.app z ≪≫ i)⟩⟩

/-- There are isomorphisms `z ⊙ₗ m ≅ m ⊙ᵣ F z` compatible with all the structure. -/
theorem nonempty_comparison (hM : IsInvertibleBimodule M) :
    Nonempty (CentreComparison M.carrier (centerFunctor (centreEquivalence hM).functor)) :=
  nonempty_centreComparison hM

/-- A monoidal functor with such isomorphisms is isomorphic to the induced one. -/
theorem exists_iso_of_comparison (hM : IsInvertibleBimodule M)
    (F : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier) [F.Monoidal]
    (T : CentreComparison M.carrier (centerFunctor F)) :
    ∃ i : (centreEquivalence hM).functor ≅ F, NatTrans.IsMonoidal i.hom :=
  T.exists_centreEquivalence_iso hM

/-- The monoidal structure of the braided functor is the one of these isomorphisms. -/
theorem toMonoidal_braided (hM : IsInvertibleBimodule M) :
    (centreEquivalenceBraided hM).toMonoidal = centreEquivalenceMonoidal hM :=
  rfl

/-- The functor takes the braiding to the braiding. -/
theorem map_braiding (hM : IsInvertibleBimodule M) (x y : DrinfeldCenter C.carrier) :
    (centreEquivalence hM).functor.map (β_ x y).hom =
      Functor.OplaxMonoidal.δ _ x y ≫ (β_ _ _).hom ≫ Functor.LaxMonoidal.μ _ y x :=
  Functor.map_braiding _ x y

/-- Two objects centralize each other exactly when their images do. -/
theorem centralize_iff (hM : IsInvertibleBimodule M) (x y : DrinfeldCenter C.carrier) :
    Centralize ((centreEquivalence hM).functor.obj x) ((centreEquivalence hM).functor.obj y) ↔
      Centralize x y :=
  centralize_map_iff _

end General

section Regular

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C}

/-- If acting by `F⁻¹ w` from the left is acting by `w` from the right, then `F` is the induced
functor. -/
theorem exists_iso_of_turning (hM : IsInvertibleBimodule M)
    (E : DrinfeldCenter C.carrier ≌ DrinfeldCenter C.carrier) [E.functor.Monoidal]
    [E.inverse.Monoidal] [E.IsMonoidal] (φ : Turning M E.inverse) [NatTrans.IsMonoidal φ.hom] :
    ∃ i : (centreEquivalence hM).functor ≅ E.functor, NatTrans.IsMonoidal i.hom := by
  let L := M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let R := M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let φ' : E.inverse ⋙ L ≅ R := φ
  have : NatTrans.IsMonoidal φ'.hom := ‹NatTrans.IsMonoidal φ.hom›
  let ψ : E.functor ⋙ R ≅ L := Functor.isoWhiskerLeft E.functor φ'.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.unitIso.symm L ≪≫ L.leftUnitor
  have : NatTrans.IsMonoidal ψ.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft E.functor φ'.inv ≫ (Functor.associator E.functor E.inverse L).inv ≫
      Functor.whiskerRight E.unitIso.inv L ≫ L.leftUnitor.hom))
  exact exists_iso_of_comparison hM E.functor (centreComparisonOfIso M ψ)

variable (C) in
/-- The tensor category itself induces the identity. -/
theorem exists_iso_id :
    ∃ i : (centreEquivalence (isInvertibleBimodule_regular C)).functor ≅
      𝟭 (DrinfeldCenter C.carrier), NatTrans.IsMonoidal i.hom := by
  obtain ⟨θ, hθ⟩ := exists_turning_regular C
  let E : DrinfeldCenter C.carrier ≌ DrinfeldCenter C.carrier := CategoryTheory.Equivalence.refl
  let _ : E.functor.Monoidal := inferInstanceAs (𝟭 (DrinfeldCenter C.carrier)).Monoidal
  let _ : E.inverse.Monoidal := inferInstanceAs (𝟭 (DrinfeldCenter C.carrier)).Monoidal
  have : E.IsMonoidal := inferInstanceAs
    (CategoryTheory.Equivalence.refl (C := DrinfeldCenter C.carrier)).IsMonoidal
  exact @exists_iso_of_turning _ _ _ _ (isInvertibleBimodule_regular C) E _ _ _ θ hθ

/-- Over a fusion category every braided autoequivalence of the Drinfeld centre is induced by an
invertible bimodule category. -/
theorem exists_isInvertibleBimodule_iso [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    (E : DrinfeldCenter C.carrier ≌ DrinfeldCenter C.carrier) [E.functor.Braided]
    [E.functor.Additive] [E.functor.Linear k] :
    ∃ (M : FinBimodCat k C C) (hM : IsInvertibleBimodule M)
      (i : (centreEquivalence hM).functor ≅ E.functor), NatTrans.IsMonoidal i.hom := by
  let _ : E.inverse.Braided := inverseBraided E
  have hE : E.IsMonoidal := isMonoidal_inverseMonoidal E
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := E.inverseLinear (R := k)
  obtain ⟨M, hM, φ, hφ⟩ := FurtherTheory.CentreAutoequivalence.exists_isInvertible_turning E.inverse
  exact ⟨M, hM, exists_iso_of_turning hM E φ⟩

/-- Over a fusion category only the regular bimodule category induces the identity. -/
theorem isEquivalent_regular [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    (hM : IsInvertibleBimodule M)
    (i : (centreEquivalence hM).functor ≅ 𝟭 (DrinfeldCenter C.carrier))
    [NatTrans.IsMonoidal i.hom] : M.IsEquivalent (regular C) := by
  have hM' : M.IsInvertible := hM
  obtain ⟨φ, hφ⟩ := exists_centreEquivalence_comparison hM
  let L := M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let R := M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let φ' : (centreEquivalence hM).functor ⋙ R ≅ L := φ
  have : NatTrans.IsMonoidal φ'.hom := hφ
  let ψ : 𝟭 (DrinfeldCenter C.carrier) ⋙ L ≅ R :=
    L.leftUnitor ≪≫ φ'.symm ≪≫ Functor.isoWhiskerRight i R ≪≫ R.leftUnitor
  have hψ : NatTrans.IsMonoidal ψ.hom := inferInstanceAs (NatTrans.IsMonoidal
    (L.leftUnitor.hom ≫ φ'.inv ≫ Functor.whiskerRight i.hom R ≫ R.leftUnitor.hom))
  have h : Realises M (𝟭 _) :=
    ⟨hM'.isSemisimple ‹_›, hM'.exists_not_isZero_of_isFusion, hM.isEquivalence_left, ψ, hψ⟩
  exact h.isEquivalent (realises_regular C)

end Regular

/-- Over the lines of `ℤ/3` two invertible bimodule categories induce different functors. -/
theorem exists_not_iso : ∃ (M N : FinBimodCat ℂ InversionExample.lines InversionExample.lines)
    (hM : IsInvertibleBimodule M) (hN : IsInvertibleBimodule N),
    ¬ ∃ i : (centreEquivalence hM).functor ≅ (centreEquivalence hN).functor,
      NatTrans.IsMonoidal i.hom := by
  have : IsFusion ℂ InversionExample.lines.carrier := InversionExample.lines_isFusion
  obtain ⟨M, hM, h⟩ := InvertibleBimoduleSanity.exists_isInvertibleBimodule_not_regular
  refine ⟨M, _, hM, isInvertibleBimodule_regular _, fun ⟨i, _⟩ => h ?_⟩
  obtain ⟨j, _⟩ := exists_iso_id InversionExample.lines
  have : NatTrans.IsMonoidal (i ≪≫ j).hom := inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ j.hom))
  exact isEquivalent_regular hM (i ≪≫ j)

end Published5.CentreEquivalenceSanity

end
