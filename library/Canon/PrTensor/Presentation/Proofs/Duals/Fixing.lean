import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Sides
import Canon.PrTensor.Presentation.Proofs.DualLabels.Restricted
import Canon.PrTensor.Presentation.Proofs.DualLabels.RestrictedTarget
import Canon.PrTensor.Presentation.Proofs.Duals.RestrictedIdentities
import Canon.PrTensor.Presentation.Proofs.Duals.RestrictedLabels
import Canon.PrTensor.Presentation.Proofs.Duals.Surjective

/-!
# Natural endomorphisms fixing points and copoints are invertible

In a presented BrTens let every object have an endomorphism fixing its point and copoint and
natural in the labels of identities restricted along braided functors, on the first side or on
the second. Then each is the label of an identity restricted along a braided autoequivalence,
so is invertible.

* `BraidedDualizability.BrTensModel.Duals.isIso_of_natural_restrictSource`
* `BraidedDualizability.BrTensModel.Duals.isIso_of_natural_restrictTarget`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {X : BrTensCat k}

variable (X) in
/-- The label of the point. -/
noncomputable abbrev pointHom : obj P (BrTensCat.vect k) ⟶ obj P X :=
  hom P (Objects.point X)

variable (X) in
/-- The label of the copoint. -/
noncomputable abbrev copointHom : obj P X ⟶ obj P (BrTensCat.vect k) :=
  hom P (Objects.copoint X)

/-- An endomorphism fixing point and copoint labels the identity restricted on the first side
along a fully faithful functor. -/
theorem exists_restrictSource_of_fixing (f : obj P X ⟶ obj P X)
    (hp : pointHom P X ≫ f = pointHom P X) (hq : f ≫ copointHom P X = copointHom P X) :
    ∃ (φ : (br X).carrier ⥤ (br X).carrier) (_ : φ.Braided)
      (hφ : Canon.IsCocontinuousLinear k φ),
      (∀ a b, Function.Bijective fun g : a ⟶ b => φ.map g) ∧
        f = hom P (Objects.restrictSource (Canon.CentralAlgebra.id (br X)) φ hφ) := by
  obtain ⟨Z, rfl⟩ := hom_surjective P f
  obtain ⟨φ, _, hφ, h⟩ := exists_hom_eq_restrictSource P Z ((hom_eq_iff P _ _).1
    ((hom_restrictSource_comp P (Objects.scalars X) (Objects.isCocontinuousLinear_scalars X)
      Z).symm.trans hp))
  refine ⟨φ, _, hφ, fun a b => ?_, h⟩
  rw [h] at hq
  exact (Function.Bijective.of_comp_iff'
    (f := fun g : φ.obj a ⟶ φ.obj b => (Canon.DrinfeldCenter.ofBraided (br X).carrier).map g)
    ⟨(Canon.DrinfeldCenter.ofBraided (br X).carrier).map_injective,
      (Canon.DrinfeldCenter.ofBraided (br X).carrier).map_surjective⟩ _).1
    (Objects.bijective_left ((hom_eq_iff P _ _).1
      ((hom_comp_restrictTarget P (Objects.scalars X) (Objects.isCocontinuousLinear_scalars X)
        (Objects.restrictSource (Canon.CentralAlgebra.id (br X)) φ hφ)).symm.trans hq)) a b)

/-- An endomorphism fixing point and copoint labels the identity restricted on the second side
along a fully faithful functor. -/
theorem exists_restrictTarget_of_fixing (f : obj P X ⟶ obj P X)
    (hp : pointHom P X ≫ f = pointHom P X) (hq : f ≫ copointHom P X = copointHom P X) :
    ∃ (ψ : (br X).carrier ⥤ (br X).carrier) (_ : ψ.Braided)
      (hψ : Canon.IsCocontinuousLinear k ψ),
      (∀ a b, Function.Bijective fun g : a ⟶ b => ψ.map g) ∧
        f = hom P (Objects.restrictTarget (Canon.CentralAlgebra.id (br X)) ψ hψ) := by
  obtain ⟨Z, rfl⟩ := hom_surjective P f
  obtain ⟨ψ, _, hψ, h⟩ := exists_hom_eq_restrictTarget P Z ((hom_eq_iff P _ _).1
    ((hom_comp_restrictTarget P (Objects.scalars X) (Objects.isCocontinuousLinear_scalars X)
      Z).symm.trans hq))
  refine ⟨ψ, _, hψ, fun a b => ?_, h⟩
  rw [h] at hp
  exact (Function.Bijective.of_comp_iff'
    (f := fun g : ψ.obj a ⟶ ψ.obj b => (Canon.DrinfeldCenter.ofBraidedInv (br X).carrier).map g)
    ⟨fun _ _ e => congrArg (fun t => t.f) e,
      fun g => ⟨g.f, Canon.DrinfeldCenter.hom_ext rfl⟩⟩ _).1
    (Objects.bijective_right ((hom_eq_iff P _ _).1
      ((hom_restrictSource_comp P (Objects.scalars X) (Objects.isCocontinuousLinear_scalars X)
        (Objects.restrictTarget (Canon.CentralAlgebra.id (br X)) ψ hψ)).symm.trans hp)) a b)

variable (f : ∀ X : BrTensCat k, obj P X ⟶ obj P X)
  (hp : ∀ X, pointHom P X ≫ f X = pointHom P X)
  (hq : ∀ X, f X ≫ copointHom P X = copointHom P X)

include hp hq

/-- Endomorphisms fixing points and copoints, natural in identities restricted on the first side,
are invertible. -/
theorem isIso_of_natural_restrictSource
    (hnat : ∀ {X Y : BrTensCat k} (G : (br X).carrier ⥤ (br Y).carrier) [G.Braided]
      (hG : Canon.IsCocontinuousLinear k G),
      hom P (Objects.restrictSource (Canon.CentralAlgebra.id (br Y)) G hG) ≫ f Y =
        f X ≫ hom P (Objects.restrictSource (Canon.CentralAlgebra.id (br Y)) G hG))
    (X : BrTensCat k) : IsIso (f X) := by
  choose φ hb hc hff he using fun X => exists_restrictSource_of_fixing P (f X) (hp X) (hq X)
  have : (φ X).IsEquivalence := @isEquivalence_of_natural k _ φ hb hc hff (fun {X Y} G _ hG => by
    let := hb X
    let := hb Y
    have h := hnat G hG
    rw [he X, he Y, hom_restrictSource_comp, hom_restrictSource_comp,
      hom_restrictSource_restrictSource, hom_restrictSource_restrictSource, hom_eq_iff] at h
    obtain ⟨χ, hχb, hχe, hχ⟩ := exists_equivalence_of_restrictSource _ _ h
    exact ⟨χ, hχb, hχe, hχ⟩) X
  let := hb X
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨D, h₁, h₂⟩ := (DualLabels.Labels.ofPresentation P
    (fun hD => hD)).exists_inverse_restrictSource DualLabels.hasBopCells_top
    (X := ⟨X, trivial⟩) (Y := ⟨X, trivial⟩) (φ X) (hc X)
  rw [he X]
  exact ⟨_, h₁, h₂⟩

/-- Endomorphisms fixing points and copoints, natural in identities restricted on the second
side, are invertible. -/
theorem isIso_of_natural_restrictTarget
    (hnat : ∀ {X Y : BrTensCat k} (G : (br X).carrier ⥤ (br Y).carrier) [G.Braided]
      (hG : Canon.IsCocontinuousLinear k G),
      hom P (Objects.restrictTarget (Canon.CentralAlgebra.id (br Y)) G hG) ≫ f X =
        f Y ≫ hom P (Objects.restrictTarget (Canon.CentralAlgebra.id (br Y)) G hG))
    (X : BrTensCat k) : IsIso (f X) := by
  choose ψ hb hc hff he using fun X => exists_restrictTarget_of_fixing P (f X) (hp X) (hq X)
  have : (ψ X).IsEquivalence := @isEquivalence_of_natural k _ ψ hb hc hff (fun {X Y} G _ hG => by
    let := hb X
    let := hb Y
    have h := (hnat G hG).symm
    rw [he X, he Y, hom_comp_restrictTarget, hom_comp_restrictTarget,
      hom_restrictTarget_restrictTarget, hom_restrictTarget_restrictTarget, hom_eq_iff] at h
    obtain ⟨χ, hχb, hχe, hχ⟩ := exists_equivalence_of_restrictTarget _ _ h
    exact ⟨χ, hχb, hχe, hχ⟩) X
  let := hb X
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨D, h₁, h₂⟩ := (DualLabels.Labels.ofPresentation P
    (fun hD => hD)).exists_inverse_restrictTarget DualLabels.hasBopCells_top
    (X := ⟨X, trivial⟩) (Y := ⟨X, trivial⟩) (ψ X) (hc X)
  rw [he X]
  exact ⟨_, h₁, h₂⟩

end BraidedDualizability.BrTensModel.Duals
