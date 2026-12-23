/-
Homomorphisms from the link group and Wirtinger labellings.
-/
import Canon.Published3.Knot.Wirtinger

/-!
# Homomorphisms from the link group

A homomorphism from the group of a link to another group is given by the images of the meridians of
the arcs of a diagram, and these images may be any elements that satisfy the Wirtinger relations.

## Main definitions

* `Published3.Wirtinger.homEquiv o G`: the homomorphisms from the link group to `G` are the
  Wirtinger labellings of the arcs by elements of `G`.
-/

open Diagram

namespace Published3.Wirtinger

variable {D : PD} {G : Type*} [Group G]

/-- A map from the arcs to a group takes the relator of a crossing to `1` exactly if its values
satisfy the relation of a Wirtinger labelling there. -/
theorem lift_relator (o : D.Orientation) (x : Arc D → G) (d : D.Dart) :
    FreeGroup.lift x (relator o d) = 1 ↔
      x (arcOf d) * x (arcOf (D.rot d)) ^ D.sign o d.1 =
        x (arcOf (D.rot d)) ^ D.sign o d.1 * x (arcOf (D.opp d)) := by
  simp only [relator, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, zpow_neg]
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

variable (G) in
/-- The homomorphisms from the link group to a group `G` correspond to the Wirtinger labellings of
the arcs by elements of `G`. A homomorphism labels every arc with the image of its meridian; back, a
labelling gives the homomorphism that takes the meridian of every arc to its label.

See more: piergallini-bobtcheva-four-dimensional-2 p.39 -/
def homEquiv (o : D.Orientation) : (LinkGroup D o →* G) ≃ {x : Arc D → G // IsLabelling o x} where
  toFun f := ⟨fun a => f (meridian o a), fun d hd ho => (lift_relator o _ d).1 (by
    have h : FreeGroup.lift (fun a => f (meridian o a)) = f.comp (PresentedGroup.mk _) :=
      FreeGroup.ext_hom _ _ fun a => FreeGroup.lift_apply_of
    rw [h]
    exact (congrArg f (PresentedGroup.one_of_mem ⟨d, hd, ho, rfl⟩)).trans (map_one f))⟩
  invFun x := PresentedGroup.toGroup (rels := relators D o) (f := x.1) (by
    rintro _ ⟨d, hd, ho, rfl⟩
    exact (lift_relator o _ d).2 (x.2 d hd ho))
  left_inv _ := PresentedGroup.ext fun _ => PresentedGroup.toGroup.of _
  right_inv _ := Subtype.ext (funext fun _ => PresentedGroup.toGroup.of _)

end Published3.Wirtinger
