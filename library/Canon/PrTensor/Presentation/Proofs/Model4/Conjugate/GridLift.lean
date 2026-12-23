import Canon.PrTensor.Presentation.Proofs.Model4.Colour.UnitHom
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.LiftInvertible

/-!
# Lifting equivalences of grids on one colour from their vertices

Morphisms starting at vertices of a Morita grid on one colour with canonical units are, up to
icons, the restrictions of an equivalence starting at it onto such a grid with exactly the given
restrictions.

## Main results

* `BraidedDualizability.BrTensModel.GridData.exists_lift_points`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace GridHom

variable {L L' : GridData k 1 P Q}

/-- Between grids on one colour with canonical units every morphism at it comes from one of
grids. -/
theorem exists_hom_fullColour (hL : L.HasCanonicalUnits) (hL' : L'.HasCanonicalUnits)
    (F : PlaneHom (L.plane (fullColour 1)) (L'.plane (fullColour 1))) :
    ∃ G : GridHom L L', G.hom (fullColour 1) = F := by
  have key : ∀ (A B : Plane k P Q) (M M' : GridData k 1 P Q)
      (F : PlaneHom (M.plane (fullColour 1)) (M'.plane (fullColour 1))),
      M = GridData.ofPlane A → M' = GridData.ofPlane B →
        ∃ G : GridHom M M', G.hom (fullColour 1) = F := by
    rintro A B M M' F rfl rfl
    exact ⟨ofPlaneHom F, rfl⟩
  exact key _ _ L L' F hL.eq_ofPlane hL'.eq_ofPlane

/-- Between grids on one colour with canonical units, morphisms isomorphic at it are
isomorphic. -/
theorem nonempty_iso_of_fullColour (hL : L.HasCanonicalUnits) (hL' : L'.HasCanonicalUnits)
    (F G : GridHom L L') (η : F.hom (fullColour 1) ≅ G.hom (fullColour 1)) :
    Nonempty (F ≅ G) := by
  have key : ∀ (A B : Plane k P Q) (M M' : GridData k 1 P Q) (F G : GridHom M M')
      (_ : F.hom (fullColour 1) ≅ G.hom (fullColour 1)),
      M = GridData.ofPlane A → M' = GridData.ofPlane B → Nonempty (F ≅ G) := by
    rintro A B M M' F G η rfl rfl
    exact ⟨(atPoint A B).preimageIso η⟩
  exact key _ _ L L' F G η hL.eq_ofPlane hL'.eq_ofPlane

end GridHom

namespace GridData

/-- Morphisms starting at vertices of the first direction of a Morita grid on one colour with
canonical units are, up to icons, the restrictions of an equivalence starting at it, onto such a
grid with exactly the given restrictions. -/
theorem exists_lift_points {R ι : Type} [Preorder R] [Subsingleton R] (L : GridData k 1 P Q)
    (hL : L.HasCanonicalUnits) (hM : (L.plane (fullColour 1)).IsMorita) (f : ι → (R →o P))
    (hf : ∀ t t' a a', f t a = f t' a' → t = t') (W : ι → GridData k 1 R Q)
    (hW : ∀ t, (W t).HasCanonicalUnits)
    (e : ∀ t, GridHom (L.pullback (ColourMap.id 1) (f t) OrderHom.id) (W t)) :
    ∃ (L' : GridData k 1 P Q) (F : GridHom L L'), L'.HasCanonicalUnits ∧ L'.IsMorita ∧
      (∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence) ∧
      ∀ t, L'.pullback (ColourMap.id 1) (f t) OrderHom.id = W t ∧
        ∃ G : GridHom (L.pullback (ColourMap.id 1) (f t) OrderHom.id) (W t),
          HEq (F.pullback (ColourMap.id 1) (f t) OrderHom.id) G ∧ Nonempty (G ≅ e t) := by
  obtain ⟨Y, F₀, hF₀, hY⟩ := Plane.exists_lift_points (L.plane (fullColour 1)) f hf
    (fun t ↦ (W t).plane (fullColour 1)) fun t ↦ (e t).hom (fullColour 1)
  have hY' : Y.IsMorita := hM.of_equivalence F₀
  obtain ⟨F, hF⟩ :=
    GridHom.exists_hom_fullColour hL (hasCanonicalUnits_ofPlane Y) F₀
  refine ⟨ofPlane Y, F, hasCanonicalUnits_ofPlane Y, isMorita_ofPlane hY',
    GridHom.isEquivalence_box_of_fullColour hL (hasCanonicalUnits_ofPlane Y) F
      (fun p q g i j h ↦ hF ▸ hF₀ p q g i j h), fun t ↦ ?_⟩
  obtain ⟨hW₀, G₀, hG₀, ⟨η⟩⟩ := hY t
  have hc := (hasCanonicalUnits_ofPlane Y).pullback (ColourMap.id 1) (f t) OrderHom.id
  refine ⟨hc.ext_plane (hW t) hW₀, ?_⟩
  have key : ∀ (M : GridData k 1 R Q)
      (K : GridHom (L.pullback (ColourMap.id 1) (f t) OrderHom.id) M),
      M = W t → HEq (K.hom (fullColour 1)) G₀ →
      ∃ G : GridHom (L.pullback (ColourMap.id 1) (f t) OrderHom.id) (W t),
        HEq K G ∧ Nonempty (G ≅ e t) := by
    intro M K h hK
    subst h
    cases eq_of_heq hK
    exact ⟨K, HEq.rfl, GridHom.nonempty_iso_of_fullColour (hL.pullback _ _ _) (hW t) K (e t) η⟩
  refine key _ _ (hc.ext_plane (hW t) hW₀) ?_
  refine (heq_of_eq ?_).trans hG₀
  exact congrArg (fun T ↦ PlaneHom.restrict T (f t) OrderHom.id) hF

end GridData

end BraidedDualizability.BrTensModel

end
