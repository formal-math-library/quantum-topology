import Canon.Topology.PiecewiseLinear.PartialGluing

/-!
# The double of a triangulation

A compact 3-manifold with boundary is triangulated by tetrahedra some of whose faces are free. Two
copies of the triangulation, glued along their free faces, triangulate the double of the manifold.

## Main definition

* `Published3.doubledGluing G`: the double of the gluing `G`, with twice as many tetrahedra.
-/

namespace Published3

variable {n : ℕ} (G : PartialGluing n)

/-- The face of the double to which a face is glued, and the bijection of the labels: the partner in
the same copy, or for a free face the same face of the other copy, glued by the identity. -/
def doubledPairing (f : (Fin n × Bool) × Fin 4) :
    ((Fin n × Bool) × Fin 4) × Equiv.Perm (Fin 4) :=
  match G.pairing (f.1.1, f.2) with
  | some (g, σ) => (((g.1, f.1.2), g.2), σ)
  | none => (((f.1.1, !f.1.2), f.2), 1)

/-- The pairing of the double at a face that is glued. -/
theorem doubledPairing_of_some {f g : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing f = some (g, σ)) (i : Bool) :
    doubledPairing G ((f.1, i), f.2) = (((g.1, i), g.2), σ) := by
  simp only [doubledPairing, Prod.mk.eta, h]

/-- The pairing of the double at a free face. -/
theorem doubledPairing_of_none {f : Fin n × Fin 4} (h : G.pairing f = none) (i : Bool) :
    doubledPairing G ((f.1, i), f.2) = (((f.1, !i), f.2), 1) := by
  simp only [doubledPairing, Prod.mk.eta, h]

/-- The **double** of a gluing `G` of tetrahedra with free faces: it has two copies `(t, false)` and
`(t, true)` of every tetrahedron `t`. Two faces that are glued in `G` are glued in both copies, in
the same way, and every free face is glued to the same face of the other copy by the identity.

See more: lackenby-certification-knottedness p.100
See more: lackenby-certification-knottedness p.101 -/
def doubledGluing : TetrahedralGluing (Fin n × Bool) where
  partner f := (doubledPairing G f).1
  vertexMap f := (doubledPairing G f).2
  partner_partner := fun ((t, i), a) => by
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · rw [doubledPairing_of_none G h, doubledPairing_of_none G h, Bool.not_not]
    · rw [doubledPairing_of_some G h, doubledPairing_of_some G (G.pairing_symm _ _ _ h)]
  partner_ne := fun ((t, i), a) => by
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · rw [doubledPairing_of_none G h]
      simp
    · rw [doubledPairing_of_some G h]
      exact fun e => G.pairing_ne _ _ _ h
        (Prod.ext (congrArg (fun f => f.1.1) e) (congrArg (fun f => f.2) e))
  vertexMap_self := fun ((t, i), a) => by
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · rw [doubledPairing_of_none G h]
      rfl
    · rw [doubledPairing_of_some G h]
      exact G.pairing_opposite _ _ _ h
  vertexMap_partner := fun ((t, i), a) => by
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · rw [doubledPairing_of_none G h, doubledPairing_of_none G h, inv_one]
    · rw [doubledPairing_of_some G h, doubledPairing_of_some G (G.pairing_symm _ _ _ h)]

end Published3
