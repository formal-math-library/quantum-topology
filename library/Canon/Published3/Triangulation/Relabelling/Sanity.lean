/-
Tests for relabelled triangulations.
-/
import Canon.Published3.Triangulation.Isomorphism
import Canon.Published3.Triangulation.Relabelling

/-!
# Tests for relabelled triangulations

* `exists_iso`: the new names are a combinatorial isomorphism from the old triangulation to the new
  one.
* `homeo_eq`: the tetrahedra keep their places in the space.
-/

namespace Published3.RelabellingSanity

open Published2.FacePairing TuraevViro

variable {M : Type} [TopologicalSpace M]

theorem facePairing_side (T : GluedTetrahedra M) (f : T.Face) (b : Bool) :
    (facePairing T).partner (T.side (f, b)) = T.side (f, !b) :=
  congrArg (fun q : T.Face × Bool => T.side (q.1, !q.2)) (T.side.symm_apply_apply (f, b))

theorem gluingMap_side (T : GluedTetrahedra M) (f : T.Face) (b : Bool) :
    (facePairing T).vertexMap (T.side (f, b)) = if b then (T.perm f).symm else T.perm f :=
  congrArg (fun q : T.Face × Bool => if q.2 then (T.perm q.1).symm else T.perm q.1)
    (T.side.symm_apply_apply (f, b))

/-- **The names.**  The new names of the tetrahedra and of their vertices are a combinatorial
isomorphism from the old triangulation to the new one. -/
theorem exists_iso (T : GluedTetrahedra M) (e : Equiv.Perm T.Tet)
    (σ : T.Tet → Equiv.Perm (Fin 4)) :
    ∃ φ : TriangulationIso T (relabelledTriangulation T e σ), φ.tet = e ∧ φ.vertex = σ := by
  refine ⟨⟨e, σ, fun t a => ?_, fun s => ?_, fun s => ?_⟩, rfl, rfl⟩
  · change T.ideal (e.symm (e t)) ((σ (e.symm (e t))).symm (σ t a)) ↔ _
    rw [e.symm_apply_apply, (σ t).symm_apply_apply]
  · obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
    rw [facePairing_side]
    exact facePairing_side (relabelledTriangulation T e σ) f b
  · obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
    rw [facePairing_side, gluingMap_side]
    refine (gluingMap_side (relabelledTriangulation T e σ) f b).trans ?_
    cases b <;> rfl

/-- **The places.**  The point with coordinates `x` of the tetrahedron `t` is the point of the
tetrahedron `e t` that has the coordinate `x a` at the vertex `σ t a`. -/
theorem homeo_eq (T : GluedTetrahedra M) (e : Equiv.Perm T.Tet) (σ : T.Tet → Equiv.Perm (Fin 4))
    (t : T.Tet) (x : truncatedTetrahedron (T.ideal t))
    (y : truncatedTetrahedron ((relabelledTriangulation T e σ).ideal (e t)))
    (h : ∀ a, y.1 (σ t a) = x.1 a) :
    (relabelledTriangulation T e σ).homeo (Quot.mk _ ⟨e t, y⟩) = T.homeo (Quot.mk _ ⟨t, x⟩) := by
  refine congrArg (fun p => T.homeo (Quot.mk _ p))
    (Sigma.subtype_ext (e.symm_apply_apply t) (funext fun a => ?_))
  change y.1 (σ (e.symm (e t)) a) = x.1 a
  rw [e.symm_apply_apply, h]

end Published3.RelabellingSanity
