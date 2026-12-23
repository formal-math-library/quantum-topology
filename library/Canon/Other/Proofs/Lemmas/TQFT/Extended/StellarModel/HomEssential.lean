import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalNormal
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.HomomorphismDual
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomOfSquares

/-!
# Every transformation comes from a morphism of stellar Frobenius algebras

Between the evaluations in the models of two stellar separable symmetric Frobenius algebras every
transformation is isomorphic to that of a morphism: its component at the point is a Morita context,
and its squares at the two elbows commute with the death of a circle, the death of a zigzag and the
twists.
-/

universe u

namespace Canon.StellarFrobenius.Hom

open CategoryTheory Bicategory Alg2 Bord2 Bord2.Unoriented SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {X Y : StellarFrobenius k}

/-- Squares at the elbows commuting with the generating 2-morphisms, on tensor powers of an
equivalence, are those of a morphism. -/
theorem exists_components_eq (e : X.algebra ≌ Y.algebra)
    (σ : ∀ {x y : Word Unoriented.presentation.Obj} (g : Unoriented.presentation.Hom x y),
      (evalComponents (I := X.model) (J := Y.model) fun _ => e.hom).SquareAt (ofHom g))
    (h : (evalComponents (I := X.model) (J := Y.model) fun _ => e.hom).IsNaturalAtGenerators σ) :
    ∃ f : Hom X Y, f.transformation =
      (evalComponents (I := X.model) (J := Y.model) fun _ => e.hom).transformation σ h := by
  let τe : BicatSquare (evMor X.stellar.context) (evMor Y.stellar.context)
      (tensorHom e.hom e.hom) (𝟙 (unit : Alg2 k)) := σ Elbow.ev
  let τc : BicatSquare (coevMor X.stellar.context) (coevMor Y.stellar.context)
      (𝟙 (unit : Alg2 k)) (tensorHom e.hom e.hom) := σ Elbow.coev
  have eτe : evOf (I := X.model) (J := Y.model) (fun _ => e.hom) σ = τe := rfl
  have eτc : coevOf (I := X.model) (J := Y.model) (fun _ => e.hom) σ = τc := rfl
  have hcap : 𝟙 (unit : Alg2 k) ◁ capHom Y.stellar.context Y.isSymmetric ≫
        (BicatSquare.id (𝟙 (unit : Alg2 k))).hom =
      (BicatSquare.paste τc τe).hom ≫
        capHom X.stellar.context X.isSymmetric ▷ 𝟙 (unit : Alg2 k) := by
    have h' := cap_commutes (I := X.model) (J := Y.model) (φ := fun _ => e.hom) (σ := σ) h
    erw [show Y.model.hom₂ Cell.cap = capHom Y.stellar.context Y.isSymmetric from rfl,
      show X.model.hom₂ Cell.cap = capHom X.stellar.context X.isSymmetric from rfl, eτc, eτe] at h'
    exact h'
  have hcusp : e.hom ◁ Y.stellar.cuspIso.hom ≫ (BicatSquare.id e.hom).hom =
      (BicatSquare.paste (rightUnitorNat e.hom)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id e.hom) τc)
          (BicatSquare.paste (associatorNat e.hom e.hom e.hom).mate
            (BicatSquare.paste (BicatSquare.tensor τe (BicatSquare.id e.hom))
              (leftUnitorNat e.hom))))).hom ≫ X.stellar.cuspIso.hom ▷ e.hom := by
    have h' := cuspDeath_commutes (I := X.model) (J := Y.model) (φ := fun _ => e.hom) (σ := σ) h
    erw [show Y.model.hom₂ Cell.cuspDeath = Y.stellar.cuspIso.hom from rfl,
      show X.model.hom₂ Cell.cuspDeath = X.stellar.cuspIso.hom from rfl, eτc, eτe] at h'
    exact h'
  have hev : tensorHom e.hom e.hom ◁ Y.stellar.evTwistIso.hom ≫
        (BicatSquare.paste (braidingNat e.hom e.hom) τe).hom =
      τe.hom ≫ X.stellar.evTwistIso.hom ▷ 𝟙 (unit : Alg2 k) := by
    have h' := evTwist_commutes (I := X.model) (J := Y.model) (φ := fun _ => e.hom) (σ := σ) h
    erw [show Y.model.hom₂ Cell.evTwist = Y.stellar.evTwistIso.hom from rfl,
      show X.model.hom₂ Cell.evTwist = X.stellar.evTwistIso.hom from rfl, eτe] at h'
    exact h'
  have hcoev : 𝟙 (unit : Alg2 k) ◁ Y.stellar.coevTwistIso.hom ≫
        (BicatSquare.paste τc (braidingNat e.hom e.hom)).hom =
      τc.hom ≫ X.stellar.coevTwistIso.hom ▷ tensorHom e.hom e.hom := by
    have h' := coevTwist_commutes (I := X.model) (J := Y.model) (φ := fun _ => e.hom) (σ := σ) h
    erw [show Y.model.hom₂ Cell.coevTwist = Y.stellar.coevTwistIso.hom from rfl,
      show X.model.hom₂ Cell.coevTwist = X.stellar.coevTwistIso.hom from rfl, eτc] at h'
    exact h'
  let f := ofSquares e τe τc hcap hcusp hev hcoev
  have hf : ∀ {x y : Word Unoriented.presentation.Obj} (g : Unoriented.presentation.Hom x y),
      f.generatorSquare g = σ g := fun g => by
    cases g with
    | ev =>
      exact StellarHom.evSquare_ofSquares e τe τc (hcusp := hcusp) (hev := hev) (hcoev := hcoev)
    | coev =>
      exact StellarHom.coevSquare_ofSquares e τe τc (hcusp := hcusp) (hev := hev) (hcoev := hcoev)
  refine ⟨f, ?_⟩
  show Components.transformation _ f.generatorSquare _ = _
  congr 1
  funext x y g
  exact hf g

/-- Every transformation between the evaluations in the models is isomorphic to that of a
morphism. -/
theorem exists_transformation_iso
    (θ : SymmetricMonoidalTransformation (evalHomomorphism X.model) (evalHomomorphism Y.model)) :
    ∃ f : Hom X Y, Nonempty (f.transformation ≅ θ) := by
  obtain ⟨σ, h, ⟨i⟩⟩ := exists_evalComponents_iso θ
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ :=
    θ.isInternalEquivalence_app (Bord2.Unoriented.nonempty_dualData ()).some
  obtain ⟨f, hf⟩ := exists_components_eq
    (Bicategory.Equivalence.mkOfAdjointifyCounit η ε) σ h
  exact ⟨f, ⟨eqToIso hf ≪≫ i.symm⟩⟩

end Canon.StellarFrobenius.Hom
