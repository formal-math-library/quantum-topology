/-
Maps between the curve graphs of different surfaces.
-/
import Canon.Surface.CurveGraph

/-!
# Maps between curve graphs

A homeomorphism from one surface to another carries the essential simple closed curves of the first
to those of the second, and so induces an isomorphism of the curve graphs.  For the homeomorphisms
of one surface to itself this is the action `Surface.curveGraphMap`.

A curve of a surface less a point `z` is also a curve of the surface itself.  If it is still
essential, its class is the image of the given class under the forgetful map, which forgets `z`.

## Main definitions

* `Published2.CurveGraph.classEquiv e`: the action of a homeomorphism `e` of surfaces on the classes
  of essential curves.
* `Published2.CurveGraph.iso e`: the isomorphism of curve graphs induced by `e`.
* `Published2.CurveGraph.forget z`: the forgetful map from the classes of a punctured surface to
  those of the surface with the puncture `z` filled in.
-/

open Surface

namespace Published2.CurveGraph

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The class of the image under a homeomorphism of a curve of a given class. -/
private def classMap (e : S ≃ₜ T) (a : EssentialCurveClass S) : EssentialCurveClass T :=
  ⟨Quot.map (fun C => ⟨e '' C.1, C.2.image_homeomorph e⟩) (fun _ _ h => h.image e) a.1, by
    obtain ⟨C, ⟨h, hc⟩, hC⟩ := a.2
    exact ⟨e '' C, ⟨h.image_homeomorph e, by rw [← hc]; rfl⟩, hC.image e⟩⟩

private theorem classMap_symm_classMap (e : S ≃ₜ T) (a : EssentialCurveClass S) :
    classMap e.symm (classMap e a) = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (e.toEquiv.symm_image_image C)))

/-- The *action of a homeomorphism* `e` from the surface `S` to the surface `T` *on the classes of
essential curves*: the class of the curve `C` of `S` goes to the class of the curve `e(C)` of `T`.

See more: standard textbooks -/
def classEquiv (e : S ≃ₜ T) : EssentialCurveClass S ≃ EssentialCurveClass T where
  toFun := classMap e
  invFun := classMap e.symm
  left_inv := classMap_symm_classMap e
  right_inv := classMap_symm_classMap e.symm

private theorem adj_classEquiv (e : S ≃ₜ T) {a b : EssentialCurveClass S}
    (h : (curveGraph S).Adj a b) : (curveGraph T).Adj (classEquiv e a) (classEquiv e b) := by
  obtain ⟨hne, C, D, ⟨hC, rfl⟩, ⟨hD, rfl⟩, hd⟩ := h
  exact ⟨(classEquiv e).injective.ne hne, e '' C, e '' D, ⟨hC.image e, rfl⟩, ⟨hD.image e, rfl⟩,
    (Set.disjoint_image_iff e.injective).2 hd⟩

/-- The *isomorphism of curve graphs* induced by a homeomorphism `e` from the surface `S` to the
surface `T`: the vertex of the curve `C` of `S` goes to the vertex of the curve `e(C)` of `T`.

See more: standard textbooks -/
def iso (e : S ≃ₜ T) : curveGraph S ≃g curveGraph T where
  toEquiv := classEquiv e
  map_rel_iff' {a b} := ⟨fun h => by
    have h1 := adj_classEquiv e.symm h
    rwa [show classEquiv e.symm (classEquiv e a) = a from classMap_symm_classMap e a,
      show classEquiv e.symm (classEquiv e b) = b from classMap_symm_classMap e b] at h1,
    adj_classEquiv e⟩

/-- The *forgetful map* that fills in the puncture `z`: it sends the class of a curve of the surface
`S` less the point `z` to the class of the same curve in `S`.

It is defined for the classes of the curves that are essential in `S` too; if `S` is closed, these
are all classes.

See more: standard textbooks
Convention: a class of the punctured surface whose curves bound in `S` a disc with one of the remaining punctures has no image; the value does not depend on the curve that is chosen in the class. -/
noncomputable def forget (z : S)
    (a : {a : EssentialCurveClass {x : S // x ≠ z} //
      ∃ C ∈ a, IsEssentialCurve (Subtype.val '' C)}) : EssentialCurveClass S :=
  .mk (Subtype.val '' a.2.choose) a.2.choose_spec.2

end Published2.CurveGraph
