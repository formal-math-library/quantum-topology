/-
The counit of a pairing into the vector spaces, from composites restricted to bimodules.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.BraidedDualizability.RigidBrTens.Proofs.HCompositeForward
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.VerticalRestriction
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.TargetTransport
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitRestrictions
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.ResLabel
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Universal

/-!
# The counit cell of a pairing reads whiskered cells by restriction

For a 1-morphism `f` into the vector spaces paired with `g`, the counit of the pairing gives a cell
from `g ≫ f` to the identity whose composite with the whiskering by `g` of a cell `T` from `f'` to
`f` restricts to `T`.

* `BraidedDualizability.AdjointOne.exists_counit_restrictions`: the cell.
* `BraidedDualizability.AdjointOne.exists_counit_universal_free`, `exists_counit_universal`: so a
  universal counit exists.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] endofunctorMonoidalCategory CentralAlg.leftAction CentralAlg.rightAction

namespace BraidedDualizability.AdjointOne

variable {k : Type u} [Field k]

open Reading LevelOne

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B}
  (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
  (h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (f : M ⟶ N),
    S.three f)
  {i : (oneLabels P).Bicat C₀} {f : i ⟶ vectObj P C₀} {g : vectObj P C₀ ⟶ i}
  (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
    (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence]

include h₂

omit [h.functor.IsEquivalence] in
/-- The counit cell of a pairing is free along the second factor, and the composite of a whiskered
cell with it restricts to that cell. -/
theorem exists_counit_restrictions :
    ∃ V : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        ((oneLabels P).label C₀ (g ≫ f)) ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))),
      FreeOutOfSnd (twoMor P C₀ (f := g ≫ f) V) ∧ ∀ (f' : i ⟶ vectObj P C₀)
        (T : S.Two (X := i.val) (Y := (vectObj P C₀).val) ((oneLabels P).label C₀ f')
          ((oneLabels P).label C₀ f))
        (Q : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
          (labelProduct g f') (labelProduct g f))
        (N : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
          (labelProduct g f') ((oneLabels P).label C₀ (𝟙 (vectObj P C₀)))),
        CenteredBimod.HComposite (regularTwo P C₀ g).1 T.1 (labelComposite g f')
            (labelComposite g f) Q.1 →
          CenteredBimod.Composite Q.1 V.1 N.1 →
            Nonempty (Restriction h (algComposition (labelComposite g f')) (centered T.1)
              (centered N.1).carrier) := by
  obtain ⟨E, _, α, _, hE, hmid⟩ := h.exists_leftExtension (algComposition (labelComposite g f))
  let eY := regularIso (BrTensCat.vect k)
  refine ⟨⟨centeredBack (C := (labelProduct g f).1) (D := CentralAlg.regular (BrTensCat.vect k))
    (eY.target (h.counit E α hE)), h₂ _⟩,
    ⟨_, 𝟙_ (alg ((oneLabels P).label C₀ f).1).carrier, rfl,
      @Functor.isEquivalence_of_iso _ _ _ _ _ _
        ((copairValueSnd h).symm ≪≫
          Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight α _).symm ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (sectRUncurryIso (labelComposite g f).balanced.functor _) _)
        CategoryTheory.Equivalence.refl.isEquivalence_functor⟩, fun f' T Q N c d => ?_⟩
  have hd : (centered Q.1).IsComposite (eY.target (h.counit E α hE)) (centered N.1) :=
    (congrArg (fun U => (centered Q.1).IsComposite U (centered N.1))
      (centered_centeredBack _)).mp (isComposite_centered d)
  have hv := isComposite_target eY.symm hd
  obtain ⟨F, hF, hl, hr⟩ :=
    (congrArg (fun U => (centered Q.1).IsComposite U (eY.symm.target (centered N.1)))
      (target_symm_target eY (h.counit E α hE))).mp hv
  exact nonempty_restriction_counitComposite h E α hE hmid (hcompositeForward c) ⟨F, hF, hl, hr⟩

include h₃ h

/-- A 1-morphism into the vector spaces paired with `g` has a universal counit, free along the
second factor. -/
theorem exists_counit_universal_free :
    ∃ ε : g ≫ f ⟶ 𝟙 (vectObj P C₀), FreeOutOfSnd ε ∧
      (∀ f', Function.Surjective fun t : f' ⟶ f => g ◁ t ≫ ε) ∧
        ∀ t : f ⟶ f, g ◁ t ≫ ε = ε → t = 𝟙 f := by
  obtain ⟨V, hV', hV⟩ := exists_counit_restrictions h₂ h
  exact ⟨_, hV', universal_counit_of_restrictions h₂ h₃ h V (exists_restriction_label h) hV⟩

/-- A 1-morphism into the vector spaces paired with `g` has a universal counit. -/
theorem exists_counit_universal :
    ∃ ε : g ≫ f ⟶ 𝟙 (vectObj P C₀),
      (∀ f', Function.Surjective fun t : f' ⟶ f => g ◁ t ≫ ε) ∧
        ∀ t : f ⟶ f, g ◁ t ≫ ε = ε → t = 𝟙 f := by
  obtain ⟨ε, -, hε⟩ := exists_counit_universal_free h₂ h₃ h
  exact ⟨ε, hε⟩

end BraidedDualizability.AdjointOne

end
