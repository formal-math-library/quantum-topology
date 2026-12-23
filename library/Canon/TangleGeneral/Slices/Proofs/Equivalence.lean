import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Slices.Proofs.StraightenEnd

/-!
# Slicing inverts the products with a new last time

The products of labelled tangles with the interval of the framed point are, level by level, weak
equivalences onto the tangles without critical points of the last time: a slice is an inverse up
to the waiting of labels on one side and to straightening on the other.

## Main results

* `TangleGeneral.Slices.mk_map_waitLabel`: waiting labels act as the identity up to homotopy.
* `TangleGeneral.Slices.isWeakEquivalence_toRegular_app_of_slice`: a slicing natural in the
  parameters gives a weak equivalence, by straightening.
-/

open CategoryTheory Simplicial HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n : ℕ}

variable (r e n) in
/-- A label waiting for half the time at its start. -/
def waitLabel : C(SlicedLabel r e n, SlicedLabel r e n) :=
  (delayLabel (inclTime r (e + n)) (basePoint r e (n + 1))).comp
    ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩

/-- Waiting keeps the plane of a label. -/
theorem labelPlane_waitLabel (z : SlicedLabel r e n) :
    labelPlane r e n (waitLabel r e n z) = labelPlane r e n z :=
  rfl

/-- **Waiting labels act as the identity up to homotopy.** -/
theorem mk_map_waitLabel (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.HomotopyClass.mk
        ((Labels.Labelled.map (a := labelPlane r e n) (a' := labelPlane r e n) (waitLabel r e n)
          labelPlane_waitLabel).app K) =
      HigherCat.HomotopyClass.mk (𝟙 ((Labels.Labelled (labelPlane r e n)).obj K)) := by
  rw [← NatTrans.id_app, ← Labels.Labelled.map_id]
  exact Labels.Labelled.mk_map_app_eq (a := labelPlane r e n) (a' := labelPlane r e n)
    (delayLabel (inclTime r (e + n)) (basePoint r e (n + 1))) (fun _ _ => rfl)
    (f₀ := waitLabel r e n) (f₁ := .id _) (fun _ => rfl) delayLabel_one K

variable (K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ)

/-- The stage of straightening of a regular tangle of a level given by values at the vertices. -/
def straightenAt (L : SimplexCategoryᵒᵖ) (c : Fin (L.unop.len + 1) → ℝ)
    (x : ((regularSub r e n).toDiagram.obj K).obj L) :
    ((regularSub r e n).toDiagram.obj K).obj L :=
  ⟨straightStage (k := fun i => (K.unop i).len) x.1 x.2 c, isRegular_straightStage _ _ c⟩

/-- Straightening commutes with maps of parameters. -/
theorem map_straightenAt {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (c : Fin (L.unop.len + 1) → ℝ) (x : ((regularSub r e n).toDiagram.obj K).obj L) :
    ((regularSub r e n).toDiagram.obj K).map φ (straightenAt K L c x) =
      straightenAt K L' (c ∘ φ.unop.toOrderHom)
        (((regularSub r e n).toDiagram.obj K).map φ x) :=
  Subtype.ext (straightStage_spatial (k := fun i => (K.unop i).len) x.1 x.2 c φ.unop.toOrderHom)

/-- **The comparison is a weak equivalence at a level with a slicing.**  The slicing undoes the
products up to waiting labels, and the slice of a tangle is its level at the middle of the last
intervals, with the intervals of the other times, labelled by the straightened paths. -/
theorem isWeakEquivalence_toRegular_app_of_slice
    (sl : (regularSub r e n).toDiagram.obj K ⟶
      (forgetTime e n ⋙ Labels.Labelled (labelPlane r e n)).obj K)
    (hsl : (toRegular r e n).app K ≫ sl =
      (Labels.Labelled.map (a := labelPlane r e n) (a' := labelPlane r e n) (waitLabel r e n)
        labelPlane_waitLabel).app ((forgetTime e n).obj K))
    (h₁ : ∀ L x, straightenAt K L (fun _ => 1) x =
      ((toRegular r e n).app K).app L (sl.app L x)) :
    HigherCat.IsWeakEquivalence ((toRegular r e n).app K) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ sl (hsl ▸ mk_map_waitLabel _)
    (mk_eq_of_vertexValues (f₀ := 𝟙 _) (f₁ := sl ≫ (toRegular r e n).app K) (straightenAt K)
      (map_straightenAt K)
      (fun L x => Subtype.ext (straightStage_zero (k := fun i => (K.unop i).len) x.1 x.2))
      h₁).symm

end TangleGeneral.Slices
