import Canon.Lemmas.Published5.StringNet.VerticalPath
import Canon.Published5.StringNet.Legs

/-!
# String nets on the annulus

The annulus is the part of the cylinder between the heights `0` and `1`. The string-net spaces of
two boundary values on its circles are the spaces of morphisms of the category of boundary values on
the circle.

## Main definitions

* `Published5.StringNet.AnnulusGraph`: a coloured graph on the annulus from one boundary value to
  another.
* `Published5.StringNet.AnnulusSpace`: the string-net space of these graphs.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped Manifold

universe w v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical strand of the cylinder at a coloured point of the circle, from the height `a` to
the height `b`. -/
noncomputable def vertical (a b : ℝ) (x : ℝ × C) : (ℝ → Cylinder) × C :=
  (fun t => proj (AffineMap.lineMap ⟨x.1, a⟩ ⟨x.1, b⟩ t), x.2)

/-- The legs of the graphs from `V` to `W`, which run downwards: at the points of `V` across the
upper circle, from the height `2` to the height `3 / 4`, at the points of `W` across the lower
circle, from the height `1 / 4` to the height `-1`. -/
noncomputable def annulusLegs (V W : CircleValue C) : List ((ℝ → Cylinder) × C) :=
  V.points.map (vertical 2 (3 / 4)) ++ W.points.map (vertical (1 / 4) (-1))

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- They are legs near the boundary of the annulus. -/
theorem isLegFamily_annulusLegs (V W : CircleValue C) :
    IsLegFamily {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (annulusLegs V W) := by
  refine ⟨isOpen_Ioo.preimage continuous_snd, List.pairwise_append.2
    ⟨List.pairwise_map.2 (disjoint_vertical V _ _), List.pairwise_map.2 (disjoint_vertical W _ _),
      List.forall_mem_map.2 fun x _ => List.forall_mem_map.2 fun y _ => disjoint_left.2 ?_⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x _ => ⟨isPLPath_proj _,
      injOn_vertical (by norm_num), .inr ?_⟩, List.forall_mem_map.2 fun x _ => ⟨isPLPath_proj _,
        injOn_vertical (by norm_num), .inl ?_⟩⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have h := (proj_eq_iff.1 h).2
    rw [lineMap_im, lineMap_im] at h
    linarith [hs.2, ht.1]
  · simpa only [vertical, AffineMap.lineMap_apply_one_sub] using
      leavesAcross_vertical Subset.rfl (fun _ h => h) (by norm_num) (by norm_num)
  · exact leavesAcross_vertical Subset.rfl (fun _ h => h) (by norm_num) (by norm_num)

/-- The boundary value of the graphs from `V` to `W`, that is `V*` on the upper circle of the
annulus and `W` on the lower one. -/
noncomputable abbrev annulusValue (V W : CircleValue C) :
    LegFamily C {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} :=
  ⟨annulusLegs V W, isLegFamily_annulusLegs V W⟩

/-- A coloured graph on the annulus from `V` to `W`: its legs cross the upper circle at the points
of `V`, where they run into the annulus with the objects of `V`, and the lower circle at the points
of `W`, where they run out of it with the objects of `W`.

See more: kirillov-string-net-turaev-viro p.4
See more: kirillov-string-net-turaev-viro p.17
Convention: the angle followed by the height orients the annulus. -/
abbrev AnnulusGraph (V W : CircleValue C) : Type max v u :=
  GraphWithLegs orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (annulusValue V W)

/-- The string-net space of the annulus with the boundary value `V*` on the upper and `W` on the
lower circle. These are the spaces of morphisms from `V` to `W` in the category of boundary values
on the circle.

See more: kirillov-string-net-turaev-viro p.17
Convention: the angle followed by the height orients the annulus. -/
abbrev AnnulusSpace (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]
    (V W : CircleValue C) : Type max w v u :=
  SpaceWithLegs k orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (annulusValue V W)

end Published5.StringNet
