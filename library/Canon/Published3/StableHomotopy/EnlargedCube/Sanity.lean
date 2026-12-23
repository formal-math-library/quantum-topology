/-
Tests for the diagram of a spatial refinement on the enlarged cube.
-/
import Canon.Burnside.Realization.Sanity
import Canon.Published3.StableHomotopy.EnlargedCube

/-!
# Tests for `Published3.enlargedCubeDiagram`

* The spaces: the wedge of spheres at a vertex, one point at the further object `∗`.
* The maps: the disjoint box maps of the refinement between vertices, which need not be constant,
  constant maps to `∗`, and no others; the diagram is the only one on the enlarged cube with these
  spaces that extends the diagram on the cube.
* The homotopy colimit is the space of the realisation.  For one-point sets it is connected over a
  cube of positive dimension, although the spheres of dimension zero are not; over the cube of
  dimension zero it is the sphere of dimension zero and not connected.
* On the cube of dimension one, elements at the vertex `1` alone give spheres of one dimension more.
-/

namespace Published3

universe w

open CategoryTheory Burnside HomotopyCoherentDiagram

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}} {k : ℕ}
  (R : SpatialRefinement F k)

/-- At a vertex of the cube the diagram has the wedge of the spheres `S^k` over the set of the
functor there, at the further object it has a single point. -/
theorem enlargedCubeSpace_vertex_and_star (v : Cube n) :
    enlargedCubeSpace F k (CubePlus.vertex v) =
        PointedTopCat.of (BoxMap.Wedge (F.obj ⟨v⟩).carrier k) BoxMap.Wedge.base ∧
      Subsingleton (enlargedCubeSpace F k (CubePlus.star : CubePlus n)).right :=
  ⟨rfl, inferInstanceAs (Subsingleton PUnit)⟩

/-- **The maps between vertices**: a sequence of morphisms of the cube has the disjoint box maps of
its little boxes. -/
theorem enlargedCubeDiagram_map_vertex {v w : Cube n} (p : Quiver.Path v w) (t : ℕ → unitInterval)
    (a : BoxMap.Wedge (F.obj ⟨v⟩).carrier k) :
    (enlargedCubeDiagram R).map (RealizationSanity.inclPath p) (fun j => t j, a) =
      BoxMap.induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
        (R.boxes p fun j => t j) a :=
  (RealizationSanity.extend_map_inclPath R.diagram p t a).trans (R.map_eq p _ a)

/-- **The maps to the further object** send every point to the base point. -/
theorem enlargedCubeDiagram_map_star {x : CubePlus n} (p : Quiver.Path x CubePlus.star)
    (t : Fin (p.length - 1) → unitInterval) (a : (enlargedCubeSpace F k x).right) :
    (enlargedCubeDiagram R).map p (t, a) = (enlargedCubeSpace F k CubePlus.star).pt :=
  rfl

/-- For one-point sets and spheres of dimension zero no map between vertices is constant. -/
theorem enlargedCubeDiagram_map_ne_base (R : SpatialRefinement (cubePointFunctor.{0} 1) 0)
    {v w : Cube 1} (f : CubePlus.vertex v ⟶ CubePlus.vertex w)
    (t : Fin (f.toPath.length - 1) → unitInterval)
    {a : (enlargedCubeSpace (cubePointFunctor.{0} 1) 0 (CubePlus.vertex v)).right}
    (ha : a ≠ (enlargedCubeSpace (cubePointFunctor.{0} 1) 0 (CubePlus.vertex v)).pt) :
    (enlargedCubeDiagram R).map f.toPath (t, a) ≠
      (enlargedCubeSpace (cubePointFunctor.{0} 1) 0 (CubePlus.vertex w)).pt := by
  refine fun h => ha (R.eq_base_of_map_eq_base_zero ((CubePlus.toCube 1).map f).toPath ?_ t a h)
  rw [cubePointFunctor_map]
  exact Function.surjective_id

/-- **Uniqueness**: a diagram on the enlarged cube with the same spaces, whose maps between vertices
are those of the refinement, is the diagram of the refinement. -/
theorem eq_enlargedCubeDiagram
    (G : HomotopyCoherentDiagram (fun x => (enlargedCubeSpace F k x).right)
      fun x => (enlargedCubeSpace F k x).pt)
    (h : ∀ {v w : Cube n} (p : Quiver.Path (CubePlus.vertex v) (CubePlus.vertex w))
      (t : Fin (p.length - 1) → unitInterval)
      (a : (enlargedCubeSpace F k (CubePlus.vertex v)).right),
      G.map p (t, a) = (enlargedCubeDiagram R).map p (t, a)) :
    G = enlargedCubeDiagram R := by
  have hmap : ∀ {x y : CubePlus n} (p : Quiver.Path x y),
      G.map p = (enlargedCubeDiagram R).map p := by
    intro x y p
    refine ContinuousMap.ext fun z => ?_
    cases y with
    | star => exact @Subsingleton.elim _ (enlargedCubeSpace_vertex_and_star ⟨fun _ => false⟩).2 _ _
    | vertex w =>
      cases x with
      | star => exact ((RealizationSanity.isEmpty_path_star_vertex w).false p).elim
      | vertex v => exact h p z.1 z.2
  cases G
  congr
  exact funext fun x => funext fun y => funext fun p => hmap p

/-- **The realisation**: the homotopy colimit of the diagram, desuspended `k` times. -/
theorem realization_eq_hocolim_enlargedCubeDiagram :
    R.realization = ⟨Hocolim (enlargedCubeDiagram R), -(k : ℤ)⟩ :=
  rfl

/-- Over a cube of positive dimension, for one-point sets and one-element correspondences, the
further object joins the spheres of dimension zero to the base point: the homotopy colimit is
connected. -/
theorem connectedSpace_hocolim_enlargedCubeDiagram
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube (n + 1))) FiniteSet.{0}}
    (hobj : ∀ v : Cube (n + 1), Nat.card (F.obj ⟨v⟩).carrier = 1)
    (hmap : ∀ {v w : Cube (n + 1)} (f : v ⟶ w), Nat.card (F.map f.toLoc).carrier = 1)
    (R : SpatialRefinement F 0) : ConnectedSpace (Hocolim (enlargedCubeDiagram R)).right :=
  RealizationSanity.connectedSpace_of_card_eq_one hobj hmap R

/-- Over the cube of dimension zero the homotopy colimit for a one-point set is the sphere of
dimension zero, which is not connected: no morphism leads from the vertex to the further object. -/
theorem not_connectedSpace_hocolim_enlargedCubeDiagram
    (R : SpatialRefinement (cubePointFunctor.{0} 0) 0) :
    ¬ ConnectedSpace (Hocolim (enlargedCubeDiagram R)).right :=
  RealizationSanity.not_connectedSpace_point_zero R

/-- **A value**: on the cube of dimension one, with no element at the vertex `0`, the homotopy
colimit is the wedge of the spheres of dimension `k + 1` over the set at the vertex `1`. -/
theorem exists_homeomorph_hocolim_enlargedCubeDiagram
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{w}}
    (R : SpatialRefinement F k) (h₀ : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier) :
    ∃ e : BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier (k + 1) ≃ₜ
        (Hocolim (enlargedCubeDiagram R)).right,
      e BoxMap.Wedge.base = (Hocolim (enlargedCubeDiagram R)).pt :=
  RealizationSanity.exists_homeomorph_realization_one_of_isEmpty_zero R h₀

end Published3
