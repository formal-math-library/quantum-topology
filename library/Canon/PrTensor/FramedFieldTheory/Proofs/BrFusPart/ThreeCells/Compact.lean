/-
Adjointable functors between 2-morphisms of BrFus are 3-morphisms of BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.Labels
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.CompactValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.Detect
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.SpanAdjoints
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.Lemmas.PrTensor.InducedFunctorExistence

/-!
# Adjointable functors preserve compact objects

A functor between 2-morphisms of `BrFus` with adjoint cells in a space presented as `BrTens`
preserves compact objects: its whiskering by the regular bimodule category restricted to the
product of the two objects has adjoint cells and the same underlying functor, and out of the
product the value at a compact object is compact.

* `BraidedDualizability.FFT.three_of_hasAdjointCells`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 4.8 and Theorem 5.21.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

open scoped MonoidalLeftAction

namespace BraidedDualizability.FFT

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type u} [Field k]

/-- An equivalence keeps and reflects compact objects. -/
theorem isFinitelyPresentable_obj_iff {M N : Type (u + 1)} [Category.{u} M] [Category.{u} N]
    (F : M ⥤ N) [F.IsEquivalence] (X : M) :
    IsFinitelyPresentable.{u} (F.obj X) ↔ IsFinitelyPresentable.{u} X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact @isCardinalPresentable_of_iso _ _ _ _ (F.asEquivalence.unitIso.app X).symm
      Cardinal.aleph0.{u} _ (isCardinalPresentable_of_isEquivalence (F.obj X) Cardinal.aleph0.{u}
        F.asEquivalence.inverse)
  · exact isCardinalPresentable_of_isEquivalence X Cardinal.aleph0.{u} F

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {S : SubBrTens k} (hS : S.IsBrFus)
  {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}

include hS

/-- **Adjointable functors between 2-morphisms of `BrFus` are 3-morphisms of `BrFus`.** -/
theorem three_of_hasAdjointCells (f : (⊤ : SubBrTens k).Three (twoTop M) (twoTop N))
    (h : HasAdjointCells _ (threeCell P f)) : S.three f.1 := by
  refine (hS.2.2.2.2 f.1).2 fun m hm => ?_
  obtain ⟨W, ⟨π⟩⟩ := exists_brProduct X.1 Y.1.bop
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π C.1
  let R : S.Two ⟨TwoCells.productAlg π, TwoCells.one_productAlg π hS X.2 Y.2⟩ C :=
    ⟨TwoCells.restrictLeft e (CenteredBimod.regular C.1),
      TwoCells.two_restrictLeft e hS X.2 Y.2 (S.two_regular C.2)⟩
  obtain ⟨Q, hQ, ⟨c⟩⟩ := Closure.exists_two_composite S R.1 M.1 R.2 M.2
  obtain ⟨Q', hQ', ⟨c'⟩⟩ := Closure.exists_two_composite S R.1 N.1 R.2 N.2
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_isInducedFunctor c c' (𝟙 R.1) f.1
  have hA : HasAdjointCells _ (threeCell P
      (⟨H, trivial⟩ : (⊤ : SubBrTens k).Three (twoTop ⟨Q, hQ⟩) (twoTop ⟨Q', hQ'⟩))) :=
    hasAdjointCells_threeCell_induced P ⟨(twoTop R, twoTop M, twoTop ⟨Q, hQ⟩), c⟩
      ⟨(twoTop R, twoTop N, twoTop ⟨Q', hQ'⟩), c'⟩ ⟨𝟙 R.1, trivial⟩ f ⟨H, trivial⟩ hH
      (hasAdjointCells_threeCell_of_isIso P _ ⟨𝟙 R.1, trivial⟩ (Bicategory.leftUnitor _)
        (Bicategory.leftUnitor _)) h
  have hp : ∀ {M' : S.Two C D} {Q'' : CenteredBimod _ D.1}
      (c'' : CenteredBimod.Composite R.1 M'.1 Q''),
      (c''.toComposite.functor.functor.obj (𝟙_ C.1.carrier)).IsEquivalence :=
    fun {M' _} c'' =>
      @RigidField.isEquivalence_pure _ _ _ _ _ _ _ _ _ c''.toComposite
        (TwoCells.restrictLeftBimodComposite e M'.1) _
        (Functor.isEquivalence_of_iso (F := 𝟭 _)
          (NatIso.ofComponents (fun x => (λₗ x).symm) fun {x x'} g => by
            change g ≫ (λₗ x').inv = (λₗ x).inv ≫ (𝟙_ C.1.carrier) ⊴ₗ g
            simp))
  let p := c.toComposite.functor.functor.obj (𝟙_ C.1.carrier)
  let p' := c'.toComposite.functor.functor.obj (𝟙_ C.1.carrier)
  have := hp c
  have := hp c'
  have := (isFinitelyPresentable_obj_iff p m).2 hm
  obtain ⟨g, ⟨adj⟩⟩ := (exists_adjunctions_threeLabel P
    (⟨H, trivial⟩ : (⊤ : SubBrTens k).Three (twoTop ⟨Q, hQ⟩) (twoTop ⟨Q', hQ'⟩)) hA).1
  have hQ₀ : IsFiniteSemisimple k Q'.carrier :=
    (hS.2.2.2.1 (C := ⟨TwoCells.productAlg π, TwoCells.one_productAlg π hS X.2 Y.2⟩)
      (D := D) Q').1 hQ'
  have hq : IsFinitelyPresentable.{u} (H.toHom.toBimoduleFunctor.toFunctor.obj (p.obj m)) :=
    @isFinitelyPresentable_obj_of_adjunction k _ A P (objTop X) (objTop Y) W π (oneTop D) _ _
      (threeComparison P _ _) ⟨twoTop ⟨Q, hQ⟩⟩ ⟨twoTop ⟨Q', hQ'⟩⟩ hQ₀ _ g adj (p.obj m) ‹_›
  obtain ⟨i, -⟩ := hH
  exact (isFinitelyPresentable_obj_iff p' _).1
    (@isCardinalPresentable_of_iso _ _ _ _ (i (𝟙_ C.1.carrier) m) Cardinal.aleph0.{u} _ hq)

end BraidedDualizability.FFT

end
