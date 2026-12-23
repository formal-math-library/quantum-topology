import Canon.Topology.Triangulation.OrderedGluing
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The triangulation of a quotient by an invariant triangulation

A triangulation of hyperbolic space with the parabolic fixed points of a group `Γ`, which `Γ` leaves
invariant and which has finitely many orbits of tetrahedra, induces a triangulation of the quotient:
its tetrahedra are the orbits, glued along their triangles as the tetrahedra upstairs meet.

## Main definitions

* `Published3.InvariantTriangulation Γ`: a triangulation by tetrahedra with ordered vertices that
  the group `Γ` leaves invariant.
* `Published3.InvariantTriangulation.quotientGluing`: the gluing of the orbits of its tetrahedra.
-/

namespace Published3

universe u v

/-- An oriented triangulation by tetrahedra with ordered vertices that the group `Γ` leaves
invariant, recorded by its tetrahedra, which may be infinitely many, and the triangles that they
have in common. The vertices of each tetrahedron `t` are `0, 1, 2, 3` in this order, and `(t, i)`
stands for the triangle of `t` opposite to the vertex `i`.

* Every triangle lies in two tetrahedra: `partner (t, i)` is the triangle `(t, i)` seen from the
  other one. The orders of the vertices agree on common triangles, so that the vertices of `(t, i)`
  in their order are those of `partner (t, i)` in theirs.
* The group permutes the tetrahedra, with the order of their vertices, and respects common
  triangles.
* `sign t` is `1` when the order of the vertices of `t` gives the orientation and `-1` when not: the
  triangle `(t, i)` gets the sign `sign t * (-1) ^ i` from `t`, and the opposite one from the other
  tetrahedron. The group preserves the orientation.

See more: standard notion (triangulations invariant under a group, and their quotients)
See more: neumann-yang-bloch-invariants-hyperbolic p.9 ; neumann-extended-bloch-group p.10
Convention: the triangulation is given by its combinatorial data, as for `OrderedGluing`; in the other sources it is one of hyperbolic space with the parabolic fixed points of `Γ`, lifted from the quotient, while here the group and the triangulated space are arbitrary. -/
structure InvariantTriangulation (Γ : Type u) [Group Γ] where
  /-- The tetrahedra. -/
  Tet : Type v
  /-- The action of the group on the tetrahedra. -/
  [mulAction : MulAction Γ Tet]
  /-- The same triangle as a triangle of the other tetrahedron that contains it. -/
  partner : Tet × Fin 4 → Tet × Fin 4
  /-- Each triangle lies in two tetrahedra. -/
  partner_partner : ∀ a, partner (partner a) = a
  /-- The group respects common triangles. -/
  partner_smul : ∀ (γ : Γ) (a : Tet × Fin 4),
    partner (γ • a.1, a.2) = (γ • (partner a).1, (partner a).2)
  /-- The orientation of a tetrahedron by the order of its vertices, compared with the given one. -/
  sign : Tet → ℤˣ
  /-- The two tetrahedra at a triangle induce opposite orientations on it. -/
  sign_partner : ∀ a : Tet × Fin 4,
    sign (partner a).1 * (-1) ^ ((partner a).2 : ℕ) = -(sign a.1 * (-1) ^ (a.2 : ℕ))
  /-- The group preserves the orientation. -/
  sign_smul : ∀ (γ : Γ) (t : Tet), sign (γ • t) = sign t

namespace InvariantTriangulation

variable {Γ : Type u} [Group Γ] (T : InvariantTriangulation.{u, v} Γ)

/-- The action of the group on the tetrahedra. -/
instance : MulAction Γ T.Tet :=
  T.mulAction

/-- The orbits of the tetrahedra under the group. -/
abbrev Orbits : Type v :=
  MulAction.orbitRel.Quotient Γ T.Tet

/-- The pairing of the triangles of the orbits of tetrahedra that common triangles induce. -/
def quotientPartner (a : T.Orbits × Fin 4) : T.Orbits × Fin 4 :=
  Quotient.lift (fun t => (⟦(T.partner (t, a.2)).1⟧, (T.partner (t, a.2)).2))
    (by
      rintro _ t ⟨γ, rfl⟩
      have h := T.partner_smul γ (t, a.2)
      simp only at h ⊢
      rw [h]
      exact Prod.ext (Quotient.sound ⟨γ, rfl⟩) rfl) a.1

/-- The sign of an orbit of tetrahedra. -/
def quotientSign (t : T.Orbits) : ℤˣ :=
  Quotient.lift T.sign (by rintro _ t ⟨γ, rfl⟩; exact T.sign_smul γ t) t

/-- The pairing of the triangles of the orbits is an involution. -/
theorem quotientPartner_quotientPartner (a : T.Orbits × Fin 4) :
    T.quotientPartner (T.quotientPartner a) = a := by
  obtain ⟨⟨t⟩, i⟩ := a
  have h := T.partner_partner (t, i)
  exact Prod.ext (congrArg (Quotient.mk _) (congrArg Prod.fst h)) (congrArg (fun b => b.2) h)

/-- Paired triangles of the orbits get opposite orientations. -/
theorem quotientSign_quotientPartner (a : T.Orbits × Fin 4) :
    T.quotientSign (T.quotientPartner a).1 * (-1) ^ ((T.quotientPartner a).2 : ℕ) =
      -(T.quotientSign a.1 * (-1) ^ (a.2 : ℕ)) := by
  obtain ⟨⟨t⟩, i⟩ := a
  exact T.sign_partner (t, i)

/-- The triangulation that an invariant triangulation `T` with finitely many orbits of tetrahedra
induces on the quotient by the group `Γ`, as a gluing of tetrahedra with ordered vertices. There is
one tetrahedron for each orbit, in the numbering `e` of the orbits, or of representatives of them;
and if the triangle `(t, i)` of a tetrahedron `t` is the triangle `(t', i')` of the tetrahedron `t'`
on its other side, the triangle `i` of the orbit of `t` is glued to the triangle `i'` of the orbit
of `t'`. The gluing is oriented by the signs of the tetrahedra.

See more: standard notion (triangulations invariant under a group, and their quotients)
See more: neumann-yang-bloch-invariants-hyperbolic p.9 ; neumann-extended-bloch-group p.10
Convention: the orbits are numbered, as `OrderedGluing` asks; another numbering only renumbers the gluing. -/
def quotientGluing {n : ℕ} (e : T.Orbits ≃ Fin n) : OrderedGluing where
  numTet := n
  partner a := Prod.map e id (T.quotientPartner (e.symm a.1, a.2))
  partner_partner a := by simp [T.quotientPartner_quotientPartner]
  partner_ne a h := by
    have h1 : T.quotientPartner (e.symm a.1, a.2) = (e.symm a.1, a.2) :=
      Prod.ext (by simpa using congrArg (fun b => e.symm b.1) h) (congrArg (fun b => b.2) h)
    have h2 := T.quotientSign_quotientPartner (e.symm a.1, a.2)
    rw [h1] at h2
    exact units_ne_neg_self _ h2
  orientable := ⟨fun k => T.quotientSign (e.symm k), fun a => by
    simpa using T.quotientSign_quotientPartner (e.symm a.1, a.2)⟩

end InvariantTriangulation

end Published3
