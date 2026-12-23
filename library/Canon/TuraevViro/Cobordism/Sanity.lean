import Canon.Lemmas.CombinatorialMap.MoveMaps
import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.Lemmas.TuraevViro.LoopCylinder
import Canon.Lemmas.TuraevViro.SmallManifolds
import Canon.TuraevViro.Cobordism
import Canon.TuraevViro.CombinatorialManifold.Sanity

/-!
# Tests for combinatorial cobordisms

* Any cell decomposition of the sphere bounds a ball, a cobordism from the empty surface to it,
  and, with the other orientation, one from its mirror image to the empty surface; the ball is
  not a cobordism between empty surfaces, and with the darts kept it is not one from the figure
  eight itself to the empty surface.
* The cylinder over a loop on the sphere is a cobordism from the loop to itself, glued from two
  3-cells; the two sides of an edge of its boundary lie in different 3-cells.
* The faces of the first surface run backwards on the boundary.
* The faces and the edges of the two surfaces are the 2-cells and the edges on the boundary.
-/

namespace TuraevViro.CobordismSanity

open Function CombinatorialMapB

section Examples

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (hN : N.HasGenus 0)

/-- The ball bounded by `N`, from the empty surface to `N`. -/
@[reducible]
def ball : CombinatorialCobordism emptyMap N where
  manifold := freeBall N hN
  side :=
    { toFun := fun x => x.elim Fin.elim0 fun d => ⟨⟨(), d⟩, fun h => h rfl⟩
      invFun := fun x => .inr x.1.2
      left_inv := fun x => x.rec (fun d => d.elim0) fun _ => rfl
      right_inv := fun _ => rfl }
  step_inl d := d.elim0
  step_inr _ := rfl
  flip_class x := by
    rcases x with d | d
    · exact d.elim0
    · exact .refl _

/-- The ball bounded by `N`, from the mirror image of `N` to the empty surface. -/
@[reducible]
def coball : CombinatorialCobordism N.mirror emptyMap where
  manifold := freeBall N hN
  side :=
    { toFun := fun x => x.elim (fun d => ⟨⟨(), d⟩, fun h => h rfl⟩) Fin.elim0
      invFun := fun x => .inl x.1.2
      left_inv := fun x => x.rec (fun _ => rfl) fun d => d.elim0
      right_inv := fun _ => rfl }
  step_inl _ := rfl
  step_inr d := d.elim0
  flip_class x := by
    rcases x with d | d
    · exact .refl _
    · exact d.elim0

/-- The ball bounded by a loop, from the loop to the empty surface: the loop on the sphere looks
the same from both sides. -/
@[reducible]
def loopCap : CombinatorialCobordism loopSphere emptyMap where
  manifold := loopBall
  side := (coball loopSphere hasGenus_loopSphere).side
  step_inl := by decide
  step_inr d := d.elim0
  flip_class := (coball loopSphere hasGenus_loopSphere).flip_class

/-- The sphere from two balls as a cobordism between empty surfaces. -/
@[reducible]
def closedSphere : CombinatorialCobordism emptyMap emptyMap where
  manifold := twoBalls
  side :=
    { toFun := fun x => x.elim Fin.elim0 Fin.elim0
      invFun := fun x => absurd (CombinatorialManifoldSanity.twoBalls_isInterior x.1) x.2
      left_inv := fun x => x.rec (fun d => d.elim0) fun d => d.elim0
      right_inv := fun x => absurd (CombinatorialManifoldSanity.twoBalls_isInterior x.1) x.2 }
  step_inl d := d.elim0
  step_inr d := d.elim0
  flip_class x := x.rec (fun d => d.elim0) fun d => d.elim0

end Examples

/-- The cylinder over a loop on the sphere is a cobordism from the loop to itself. It has a 3-cell
over either face, so the two sides of an edge of its boundary lie in different 3-cells, and they run
along one edge of the cylinder only after the gluing. -/
theorem exists_cylinder : ∃ K : CombinatorialCobordism loopSphere loopSphere,
    ∀ x, (K.side (Sum.map loopSphere.flip loopSphere.flip x)).1 ≠
      K.manifold.toCellGluing.flip (K.side x).1 :=
  ⟨loopCylinder, loopCylinder_side_flip_ne⟩

/-- The cylinder over a loop joins each dart to itself: the vertical 2-cell that runs backwards along
a dart at one end runs forwards along the same dart at the other. -/
theorem exists_vertical : ∃ K : CombinatorialCobordism loopSphere loopSphere, ∀ d,
    Quot.mk K.manifold.toCellGluing.SameDirection (K.manifold.toCellGluing.step
      (K.manifold.toCellGluing.step (K.manifold.toCellGluing.flip (K.side (.inl d)).1))) =
      Quot.mk _ (K.side (.inr d)).1 :=
  ⟨loopCylinder, loopCylinder_vertical⟩

/-- The ball is not a cobordism between empty surfaces. -/
theorem ball_not_closed :
    ¬ ∃ K : CombinatorialCobordism emptyMap emptyMap, K.manifold = loopBall := by
  rintro ⟨⟨M, side, _, _, _⟩, h⟩
  obtain rfl : M = loopBall := h
  rcases side.symm ⟨⟨(), (0 : Fin 2)⟩, fun h => h rfl⟩ with d | d <;> exact d.elim0

/-- With the darts kept, the ball bounded by the figure eight is not a cobordism from the figure
eight to the empty surface: its orientation is the other one. -/
theorem figureEight_not_source (K : CombinatorialCobordism figureEightSphere emptyMap)
    (hK : K.manifold = freeBall figureEightSphere hasGenus_figureEightSphere) :
    ¬ ∀ d, HEq (K.side (.inl d)).1 (⟨(), d⟩ : Σ _ : Unit, Fin 4) := by
  obtain ⟨M, side, hinl, _, _⟩ := K
  obtain rfl : M = freeBall figureEightSphere hasGenus_figureEightSphere := hK
  intro h
  have h0 := hinl 0
  rw [eq_of_heq (h _), eq_of_heq (h _)] at h0
  revert h0
  decide

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (K : CombinatorialCobordism N₁ N₂)

/-- A step along a face of the first surface is a step back along the boundary. -/
theorem source_step_back (d : D₁) :
    K.manifold.toCellGluing.step (K.side (.inl (N₁.flip ((N₁.rot⁻¹ * N₁.flip) d)))).1 =
      (K.side (.inl (N₁.flip d))).1 := by
  refine (K.step_inl _).symm.trans ?_
  refine congrArg (fun x => (K.side (.inl x)).1) ?_
  change (N₁.rot⁻¹)⁻¹ (N₁.flip (N₁.flip ((N₁.rot⁻¹ * N₁.flip) d))) = N₁.flip d
  rw [inv_inv, N₁.flip_flip]
  exact N₁.rot.apply_symm_apply _

/-- The edges of the two surfaces are the edges on the boundary. -/
theorem boundary_edges :
    Bijective (Sum.elim K.source.edge K.target.edge : E₁ ⊕ E₂ → K.manifold.BoundaryEdge) :=
  K.bijective_edge

/-- The free 2-cells are the faces of the two surfaces. -/
theorem boundary_faces :
    Bijective (Sum.elim K.source.face K.target.face : F₁ ⊕ F₂ → K.manifold.BoundaryFace) :=
  K.bijective_face

end TuraevViro.CobordismSanity
