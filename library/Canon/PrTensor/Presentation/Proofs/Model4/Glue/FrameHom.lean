import Canon.PrTensor.Presentation.Proofs.Model.LevelHomTransport
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.Frame

/-!
# Rows of glued morphisms of planes

Two morphisms of collages on the old points and on the two last points which are equal at the
shared point are exactly the restrictions of one morphism, so that data depending on them can be
glued without transport.

## Main results

* `exists_glue_hom_exact`: the exact gluing of two morphisms.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.CollageHom

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I] {B B' : Collage k (WithTop (WithTop I))}

/-- An isomorphism of morphisms of collages in one component. -/
def iconComponentIso {P : Type} [Preorder P] {A A' : Collage k P} {F G : CollageHom A A'}
    (v : F ≅ G) (i j : P) (h : i ≤ j) : F.app i j h ≅ G.app i j h where
  hom := v.hom.app i j h
  inv := v.inv.app i j h
  hom_inv_id := congrArg (fun η : Icon F F ↦ η.app i j h) v.hom_inv_id
  inv_hom_id := congrArg (fun η : Icon G G ↦ η.app i j h) v.inv_hom_id

/-- A component of an icon given by an equality of morphisms is given by the equality of the
functors. -/
theorem eqToIso_app {P : Type} [Preorder P] {A A' : Collage k P} {F G : CollageHom A A'}
    (e : F = G) (i j : P) (h : i ≤ j) :
    (eqToIso e).hom.app i j h = eqToHom (congrArg (fun K ↦ CollageHom.app K i j h) e) := by
  subst e
  rfl

/-- Morphisms on the old and on the two last points equal at the shared point are restrictions of
one morphism. -/
theorem exists_glue_hom_exact
    (s : CollageHom (B.restrict (Tail.oldPoints I)) (B'.restrict (Tail.oldPoints I)))
    (t : CollageHom (B.restrict (Tail.lastPoints I)) (B'.restrict (Tail.lastPoints I)))
    (h : atJunctionOld s = atJunctionLast t) (hB : B.IsMoritaDiagram) :
    ∃ F : CollageHom B B', F.restrict (Tail.oldPoints I) = s ∧
      F.restrict (Tail.lastPoints I) = t := by
  obtain ⟨e, he⟩ := exists_restrict_lastIcon s t (eqToIso h) hB
  let v : (glue s t (eqToIso h) hB).restrict (Tail.lastPoints I) ≅ t :=
    e ≪≫ (t.conjIso (lastApps s t) (lastAppsIso s t (eqToIso h))).symm
  let G₀ := glue s t (eqToIso h) hB
  let G : ∀ i j (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h
    | some x, some y, h => G₀.app (some x) (some y) h
    | some none, none, _ => t.app firstLast ⊤ le_top
    | some (some x), none, h => G₀.app (some (some x)) none h
    | none, none, _ => t.app ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  let ε : ∀ i j (h : i ≤ j), G₀.app i j h ≅ G i j h
    | some _, some _, _ => Iso.refl _
    | some none, none, _ => iconComponentIso v firstLast ⊤ le_top
    | some (some _), none, _ => Iso.refl _
    | none, none, _ => iconComponentIso v ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  let η := G₀.transportIso G ε
  refine ⟨G₀.transport G ε, ?_, ?_⟩
  · exact eq_of_icon (fun _ _ _ ↦ rfl)
      ((restrictFunctor (Tail.oldPoints I)).map η.inv) fun _ _ _ ↦ rfl
  · have w : ∀ i j (hij : i ≤ j), ((G₀.transport G ε).restrict (Tail.lastPoints I)).app i j hij =
        t.app i j hij
      | some ⟨⟩, some ⟨⟩, _ =>
        congrArg (fun K ↦ CollageHom.app K PUnit.unit PUnit.unit le_rfl) h
      | some ⟨⟩, none, _ => rfl
      | none, none, _ => rfl
      | none, some y, hy => absurd hy (WithTop.not_top_le_coe y)
    refine eq_of_icon w ((restrictFunctor (Tail.lastPoints I)).map η.inv ≫ v.hom) fun i j hij ↦ ?_
    exact match i, j, hij with
      | some ⟨⟩, some ⟨⟩, _ => by
        change 𝟙 _ ≫ e.hom.app firstLast firstLast le_rfl ≫
          (eqToIso h).hom.app PUnit.unit PUnit.unit le_rfl = _
        rw [he, eqToIso_app]
        exact (Category.id_comp _).trans (Category.id_comp _)
      | some ⟨⟩, none, _ => (iconComponentIso v firstLast ⊤ le_top).inv_hom_id
      | none, none, _ => (iconComponentIso v ⊤ ⊤ le_rfl).inv_hom_id
      | none, some y, hy => absurd hy (WithTop.not_top_le_coe y)

end BraidedDualizability.BrTensModel

end
