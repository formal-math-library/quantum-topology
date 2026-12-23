/-
Triangulations as gluings of polyhedra.
-/
import Canon.Lemmas.Links3.CombinatorialMap.SameCycle
import Canon.Published3.CombinatorialMap.Tetrahedron
import Canon.Published3.Manifold3.OrientedGluing
import Canon.Published3.PolyhedralGluing.Basic

/-!
# Triangulations as gluings of polyhedra

A triangulation is a gluing of polyhedra that are tetrahedra.

## Main definitions

* `Published3.PolyhedralGluing.ofTriangulation h`: the gluing of polyhedra of a triangulation.
-/

namespace Published3.PolyhedralGluing

open CombinatorialMap

variable {n : ℕ} {G : PartialGluing n}

/-- The side of a tetrahedron to which its side `d` is carried when the face on the left of `d` is
glued to another one by the bijection `σ` of the corners. It is turned round, so that the other face
lies on its left. -/
def glueSide (σ : Equiv.Perm (Fin 4)) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(σ d.snd, σ d.fst), fun h => d.snd_ne_fst (σ.injective h)⟩

/-- The face on the left of a side that is glued by an odd bijection. -/
theorem face_glueSide : ∀ σ : Equiv.Perm (Fin 4), σ.sign = -1 → ∀ d,
    tetrahedron.face (glueSide σ d) = σ (tetrahedron.face d) := by
  decide +kernel

/-- An odd bijection by which a face is glued reverses the order of its sides. -/
theorem rot_glueSide : ∀ σ : Equiv.Perm (Fin 4), σ.sign = -1 → ∀ d,
    tetrahedron.dual.rot (glueSide σ (tetrahedron.dual.rot d)) = glueSide σ d := by
  decide +kernel

variable (G) in
/-- The side to which the side `x` of a face is glued in the triangulation `G`. -/
def gluedSide (x : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart) :
    Fin n × (⊤ : SimpleGraph (Fin 4)).Dart :=
  match G.pairing (x.1, tetrahedron.face x.2) with
  | none => x
  | some (f, σ) => (f.1, glueSide σ x.2)

/-- The sides of a free face are not glued. -/
theorem gluedSide_of_eq_none {x : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart}
    (h : G.pairing (x.1, tetrahedron.face x.2) = none) : gluedSide G x = x := by
  rw [gluedSide, h]

/-- The sides of a glued face. -/
theorem gluedSide_of_eq_some {x : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart} {f : Fin n × Fin 4}
    {σ : Equiv.Perm (Fin 4)} (h : G.pairing (x.1, tetrahedron.face x.2) = some (f, σ)) :
    gluedSide G x = (f.1, glueSide σ x.2) := by
  rw [gluedSide, h]

/-- The next side lies in the same face. -/
theorem face_rot : ∀ d, tetrahedron.face (tetrahedron.dual.rot d) = tetrahedron.face d := by
  decide +kernel

/-- Gluing in an oriented triangulation is an involution. -/
theorem gluedSide_involutive (hG : IsOrientedGluing G) : Function.Involutive (gluedSide G) := by
  intro x
  obtain h | ⟨⟨f, σ⟩, h⟩ := Option.eq_none_or_eq_some (G.pairing (x.1, tetrahedron.face x.2))
  · rw [gluedSide_of_eq_none h, gluedSide_of_eq_none h]
  · have h1 : G.pairing (f.1, tetrahedron.face (glueSide σ x.2)) =
        some ((x.1, tetrahedron.face x.2), σ⁻¹) := by
      rw [face_glueSide σ (hG _ _ _ h), G.pairing_opposite _ _ _ h]
      exact G.pairing_symm _ _ _ h
    rw [gluedSide_of_eq_some h, gluedSide_of_eq_some h1]
    simp [glueSide]

/-- The **gluing of polyhedra of an oriented triangulation** `G`: the polyhedra are the tetrahedra,
and their faces are glued as in `G`. The edges of a tetrahedron are those of the complete graph on
its four corners, and the pair of the tetrahedron `t` and the dart from `a` to `b` is the side that
runs from the corner `a` of `t` to its corner `b`.

See more: schleimer-sphere-recognition-lies p.4
Convention: the face of this side is the one on its left, seen from outside of the tetrahedron, as in `CombinatorialMap.tetrahedron`. -/
def ofTriangulation (hG : IsOrientedGluing G) :
    PolyhedralGluing (Fin n × (⊤ : SimpleGraph (Fin 4)).Dart) where
  next := .prodCongr (.refl _) tetrahedron.dual.rot
  flip := .prodCongr (.refl _) tetrahedron.flip
  glue := (gluedSide_involutive hG).toPerm
  flip_flip x := Prod.ext rfl (tetrahedron.flip_flip x.2)
  flip_ne x h := tetrahedron.flip_ne x.2 (congrArg Prod.snd h)
  glue_glue := gluedSide_involutive hG
  next_glue_next x hx := by
    obtain h | ⟨⟨f, σ⟩, h⟩ := Option.eq_none_or_eq_some (G.pairing (x.1, tetrahedron.face x.2))
    · exact absurd (gluedSide_of_eq_none h) hx
    · have h1 : G.pairing (x.1, tetrahedron.face (tetrahedron.dual.rot x.2)) = some (f, σ) := by
        rw [face_rot, h]
      simp only [Function.Involutive.coe_toPerm, gluedSide_of_eq_some h]
      exact (congrArg _ (gluedSide_of_eq_some (x := (x.1, tetrahedron.dual.rot x.2)) h1)).trans
        (Prod.ext rfl (rot_glueSide σ (hG _ _ _ h) x.2))
  not_sameCycle_glue x hx hc := by
    obtain h | ⟨⟨f, σ⟩, h⟩ := Option.eq_none_or_eq_some (G.pairing (x.1, tetrahedron.face x.2))
    · exact hx (gluedSide_of_eq_none h)
    · have h1 := SameCycle.apply_eq_of_sameCycle (q := fun y => (y.1, tetrahedron.face y.2))
        (fun y => Prod.ext rfl (face_rot y.2)) hc
      simp only [Function.Involutive.coe_toPerm, gluedSide_of_eq_some h,
        face_glueSide σ (hG _ _ _ h), G.pairing_opposite _ _ _ h] at h1
      exact G.pairing_ne _ _ _ h h1.symm

end Published3.PolyhedralGluing
