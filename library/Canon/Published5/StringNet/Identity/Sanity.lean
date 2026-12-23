import Canon.Lemmas.Published5.StringNet.IdentityCut
import Canon.Lemmas.Published5.StringNet.StackCut
import Canon.Published5.StringNet.Identity

/-!
# Tests for the identity graph of a boundary value on the circle

* In the annulus the graph consists of the vertical lines at the points of the boundary value
  (`mem_support_iff`), which run downwards with the objects there (`exists_edge`).
* Stacking the graph above or below string nets does not change them
  (`stackSpace_identityGraph_left`, `stackSpace_identityGraph_right`).
-/

namespace Published5.StringNet.IdentitySanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

section Graph

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  (V : CircleValue C)

/-- An edge of the identity graph at a point of the boundary value. -/
theorem exists_edge {p : ℝ × C} (hp : p ∈ V.points) : ∃ e, (identityGraph V).colour e = p.2 ∧
    ∀ t, (identityGraph V).edge e t = proj ⟨p.1, 2 - 3 * t⟩ := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := vertical 2 (-1)) hp)
  refine ⟨⟨i, hi⟩, congrArg Prod.snd e, fun t => (congrFun (congrArg Prod.fst e) t).trans ?_⟩
  refine congrArg proj (Complex.ext (by rw [lineMap_re]; simp) ?_)
  rw [lineMap_im]
  ring

/-- The points of the identity graph in the annulus are those over the points of the boundary
value. -/
theorem mem_support_iff {x : Cylinder} (hx : x.2 ∈ Icc (0 : ℝ) 1) :
    x ∈ (identityGraph V).support ↔ ∃ p ∈ V.points, (p.1 : AddCircle (1 : ℝ)) = x.1 := by
  constructor
  · intro h
    obtain ⟨q, hq, t, -, rfl⟩ := exists_of_mem_support_strands
      (L := V.points.map (vertical 2 (-1))) h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    refine ⟨p, hp, ?_⟩
    change _ = ((AffineMap.lineMap _ _ t : ℂ).re : AddCircle (1 : ℝ))
    rw [lineMap_re]
    simp
  · rintro ⟨p, hp, e⟩
    obtain ⟨i, -, hi⟩ := exists_edge V hp
    refine .inr (mem_iUnion.2 ⟨i, (2 - x.2) / 3, ⟨?_, ?_⟩, (hi _).trans (Prod.ext e ?_)⟩)
    · linarith [hx.2]
    · linarith [hx.1]
    · change 2 - 3 * ((2 - x.2) / 3) = x.2
      ring

end Graph

section Class

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CircleValue C}

/-- The identity graph above string nets does not change them. -/
theorem stackSpace_identityGraph_left (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (x : AnnulusSpace k V W) : stackSpace k (SpaceWithLegs.mk k (identityGraph V)) x = x := by
  obtain ⟨δ, -, h⟩ := exists_angle (V.points ++ W.points) fun x hx =>
    (List.mem_append.1 hx).elim (V.mem x) (W.mem x)
  have hV := fun x hx => h x (List.mem_append_left _ hx)
  have hW := fun x hx => h x (List.mem_append_right _ hx)
  have hC := isUnitCentral_of_surjective k hk
  refine (cutEquiv k hC hV hW).injective ?_
  rw [cutEquiv_stackSpace hV hV hW, cutEquiv_identityGraph, Tube.id_comp]

/-- The identity graph below string nets does not change them. -/
theorem stackSpace_identityGraph_right (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (x : AnnulusSpace k V W) : stackSpace k x (SpaceWithLegs.mk k (identityGraph W)) = x := by
  obtain ⟨δ, -, h⟩ := exists_angle (V.points ++ W.points) fun x hx =>
    (List.mem_append.1 hx).elim (V.mem x) (W.mem x)
  have hV := fun x hx => h x (List.mem_append_left _ hx)
  have hW := fun x hx => h x (List.mem_append_right _ hx)
  have hC := isUnitCentral_of_surjective k hk
  refine (cutEquiv k hC hV hW).injective ?_
  rw [cutEquiv_stackSpace hV hW hW, cutEquiv_identityGraph, Tube.comp_id]

end Class

end Published5.StringNet.IdentitySanity
