import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueIcons
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.FrameHom

/-!
# Equivalences on glued boxes

A morphism between Morita collages on points with two added top elements is an equivalence on
every category of cells once it is one on those of the old points and of the two last points: the
inverses on the halves glue to an inverse.

## Main results

* `isEquivalence_of_halves`.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.CollageHom

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I] {B B' : Collage k (WithTop (WithTop I))}

/-- Icons to the identity on the two halves, given by equalities and one inverse, glue. -/
theorem nonempty_iso_id_of_halves {K : CollageHom B B} (hB : B.IsMoritaDiagram)
    (u : K.restrict (Tail.oldPoints I) ≅ CollageHom.id (B.restrict (Tail.oldPoints I)))
    (v : K.restrict (Tail.lastPoints I) ≅ CollageHom.id (B.restrict (Tail.lastPoints I)))
    (h : ∀ X, (u.hom.app ⊤ ⊤ le_rfl).app X = (v.hom.app firstLast firstLast le_rfl).app X) :
    Nonempty (K ≅ CollageHom.id B) := by
  obtain ⟨η, h₁, h₂⟩ := exists_glue_icon hB (F := K) (G := CollageHom.id B) u.hom v.hom h
  have hv : ∀ X, (u.inv.app ⊤ ⊤ le_rfl).app X = (v.inv.app firstLast firstLast le_rfl).app X :=
    fun X ↦ by
    have e₁ := NatTrans.congr_app (congrArg (fun t : Icon _ _ ↦ t.app ⊤ ⊤ le_rfl) u.inv_hom_id) X
    have e₂ := NatTrans.congr_app
      (congrArg (fun t : Icon _ _ ↦ t.app firstLast firstLast le_rfl) v.hom_inv_id) X
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) e₂.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((congrArg (_ ≫ ·) (h X).symm).trans e₁)).trans (Category.id_comp _))))
  obtain ⟨θ, g₁, g₂⟩ := exists_glue_icon hB (F := CollageHom.id B) (G := K) u.inv v.inv hv
  let R := restrictFunctor (k := k) (B := B) (B' := B) (Tail.oldPoints I)
  let L := restrictFunctor (k := k) (B := B) (B' := B) (Tail.lastPoints I)
  exact ⟨⟨η, θ, glue_hom_ext hB
      ((R.map_comp η θ).trans ((congrArg₂ (· ≫ ·) h₁ g₁).trans
        (u.hom_inv_id.trans (R.map_id K).symm)))
      ((L.map_comp η θ).trans ((congrArg₂ (· ≫ ·) h₂ g₂).trans
        (v.hom_inv_id.trans (L.map_id K).symm))),
    glue_hom_ext hB
      ((R.map_comp θ η).trans ((congrArg₂ (· ≫ ·) g₁ h₁).trans
        (u.inv_hom_id.trans (R.map_id (CollageHom.id B)).symm)))
      ((L.map_comp θ η).trans ((congrArg₂ (· ≫ ·) g₂ h₂).trans
        (v.inv_hom_id.trans (L.map_id (CollageHom.id B)).symm)))⟩⟩

/-- An icon after an equality of morphisms, on a cell. -/
theorem eqToIso_trans_app {P : Type} [Preorder P] {A A' : Collage k P} {F F' G : CollageHom A A'}
    (e : F = F') (w : F' ≅ G) (i j : P) (h : i ≤ j) (X : A.Cell i j h) :
    ((eqToIso e ≪≫ w).hom.app i j h).app X =
      eqToHom (congrArg (fun K ↦ (CollageHom.app K i j h).obj X) e) ≫ (w.hom.app i j h).app X := by
  subst e
  rw [eqToIso_refl, Iso.refl_trans]
  exact (Category.id_comp _).symm

/-- A morphism of Morita collages which is an equivalence on the categories of cells of the old
and of the two last points is one on all. -/
theorem isEquivalence_of_halves (F : CollageHom B B') (hB : B.IsMoritaDiagram)
    (hB' : B'.IsMoritaDiagram)
    (hold : ∀ i j h, ((F.restrict (Tail.oldPoints I)).app i j h).IsEquivalence)
    (hlast : ∀ i j h, ((F.restrict (Tail.lastPoints I)).app i j h).IsEquivalence)
    (i j : WithTop (WithTop I)) (h : i ≤ j) : (F.app i j h).IsEquivalence := by
  have := hold
  have := hlast
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue_hom_exact (F.restrict (Tail.oldPoints I)).inverse
    (F.restrict (Tail.lastPoints I)).inverse rfl hB'
  obtain ⟨e⟩ := nonempty_iso_id_of_halves (K := F.comp G) hB
    (eqToIso (congrArg ((F.restrict (Tail.oldPoints I)).comp ·) hG₁) ≪≫
      (F.restrict (Tail.oldPoints I)).compInverse)
    (eqToIso (congrArg ((F.restrict (Tail.lastPoints I)).comp ·) hG₂) ≪≫
      (F.restrict (Tail.lastPoints I)).compInverse) fun X ↦ by
    refine (eqToIso_trans_app _ _ _ _ _ X).trans
      (Eq.trans ?_ (eqToIso_trans_app (congrArg ((F.restrict (Tail.lastPoints I)).comp ·) hG₂)
        (F.restrict (Tail.lastPoints I)).compInverse firstLast firstLast le_rfl X).symm)
    rfl
  obtain ⟨e'⟩ := nonempty_iso_id_of_halves (K := G.comp F) hB'
    (eqToIso (congrArg (·.comp (F.restrict (Tail.oldPoints I))) hG₁) ≪≫
      (F.restrict (Tail.oldPoints I)).inverseComp)
    (eqToIso (congrArg (·.comp (F.restrict (Tail.lastPoints I))) hG₂) ≪≫
      (F.restrict (Tail.lastPoints I)).inverseComp) fun X ↦ by
    refine (eqToIso_trans_app _ _ _ _ _ X).trans
      (Eq.trans ?_ (eqToIso_trans_app (congrArg (·.comp (F.restrict (Tail.lastPoints I))) hG₂)
        (F.restrict (Tail.lastPoints I)).inverseComp firstLast firstLast le_rfl X).symm)
    rfl
  exact (CategoryTheory.Equivalence.mk (F.app i j h) (G.app i j h)
    (iconComponentIso e i j h).symm (iconComponentIso e' i j h)).isEquivalence_functor

end BraidedDualizability.BrTensModel

end
