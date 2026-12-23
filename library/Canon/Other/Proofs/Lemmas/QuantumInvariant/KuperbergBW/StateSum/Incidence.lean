import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Mathlib.GroupTheory.Perm.List

/-!
# The wires of a triangulation

A crossing is a triangle with one of its three sides. The wire of the side leaves one of the two
tetrahedra at the triangle and enters the other: along the outer sides it runs from the
tetrahedron with the state to the one with the dual state, along the middle side the other way.
So the crossings on an edge correspond, by their tails and by their heads, to the tetrahedra with
that edge among their six.

## Main definitions

* `triangleSide`: the side of a crossing;
* `faceSide`: the number, among the six edges of a tetrahedron, of a side of one of its faces;
* `IsWireStep`: one crossing follows another along a wire.
-/

namespace Canon.Kuperberg

universe t

open OrderedSimplicialComplex

/-- The side of a triangle opposite the vertex with the given number. -/
def triangleSide {V : Type t} [DecidableEq V] {K : OrderedSimplicialComplex V}
    (p : K.Simplex 2 × Fin 3) : K.Simplex 1 :=
  ![p.1.edge 1 2 (by decide), p.1.edge 0 2 (by decide), p.1.edge 0 1 (by decide)] p.2

/-- The six edges of a tetrahedron, in the order `01, 02, 12, 23, 13, 03`. -/
def tetrahedronEdge {V : Type t} [DecidableEq V] {K : OrderedSimplicialComplex V}
    (τ : K.Simplex 3) : Fin 6 → K.Simplex 1 :=
  ![τ.edge 0 1 (by decide), τ.edge 0 2 (by decide), τ.edge 1 2 (by decide),
    τ.edge 2 3 (by decide), τ.edge 1 3 (by decide), τ.edge 0 3 (by decide)]

/-- The number of the edge of a tetrahedron which is the given side of the given face. -/
def faceSide : Fin 4 → Fin 3 → Fin 6 :=
  ![![3, 4, 2], ![3, 5, 1], ![4, 5, 0], ![2, 1, 0]]

/-- The induced sign of the face at which the wire of a side leaves its tetrahedron. -/
def tailSign (m : Fin 3) : ℤˣ :=
  if m = 1 then 1 else -1

variable {V : Type t} [DecidableEq V]

theorem triangleSide_eq_face {K : OrderedSimplicialComplex V} (p : K.Simplex 2 × Fin 3) :
    triangleSide p = p.1.face p.2 := by
  obtain ⟨s, m⟩ := p
  refine Subtype.ext (funext fun a => ?_)
  fin_cases m <;> fin_cases a <;> rfl

theorem triangleSide_face {K : OrderedSimplicialComplex V} (τ : K.Simplex 3) (i : Fin 4)
    (m : Fin 3) : triangleSide (τ.face i, m) = tetrahedronEdge τ (faceSide i m) := by
  refine Subtype.ext (funext fun a => ?_)
  fin_cases i <;> fin_cases m <;> fin_cases a <;> rfl

theorem existsUnique_faceSide (ε : ℤˣ) (l : Fin 6) :
    ∃! x : Fin 4 × Fin 3, ε * (-1) ^ (x.1 : ℕ) = tailSign x.2 ∧ faceSide x.1 x.2 = l := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> revert l <;> unfold ExistsUnique <;> decide

variable [Finite V] (T : OrientedSingularManifold V)

/-- Crossing `q` follows crossing `p` along the wire of their common side: there is a tetrahedron
which the wire enters through the face of `p` and leaves through the face of `q`. -/
def IsWireStep (p q : T.Simplex 2 × Fin 3) : Prop :=
  ∃ (τ : T.Simplex 3) (i j : Fin 4), τ.face i = p.1 ∧ τ.face j = q.1 ∧
    T.inducedSign (τ, i) = -tailSign p.2 ∧ T.inducedSign (τ, j) = tailSign q.2 ∧
      faceSide i p.2 = faceSide j q.2

/-- The tetrahedron and face of a triangle with the given induced sign. -/
noncomputable def coface (s : T.Simplex 2) (ε : ℤˣ) : T.Simplex 3 × Fin 4 :=
  (T.existsUnique_coface s ε).choose

theorem coface_face (s : T.Simplex 2) (ε : ℤˣ) :
    (coface T s ε).1.face (coface T s ε).2 = s :=
  (T.existsUnique_coface s ε).choose_spec.1.1

theorem inducedSign_coface (s : T.Simplex 2) (ε : ℤˣ) : T.inducedSign (coface T s ε) = ε :=
  (T.existsUnique_coface s ε).choose_spec.1.2

theorem eq_coface {q : T.Simplex 3 × Fin 4} {s : T.Simplex 2} {ε : ℤˣ} (hs : q.1.face q.2 = s)
    (hε : T.inducedSign q = ε) : q = coface T s ε :=
  (T.existsUnique_coface s ε).choose_spec.2 q ⟨hs, hε⟩

/-- The tetrahedron and edge that a wire leaves at a crossing. -/
noncomputable def wireTail (p : T.Simplex 2 × Fin 3) : T.Simplex 3 × Fin 6 :=
  ((coface T p.1 (tailSign p.2)).1, faceSide (coface T p.1 (tailSign p.2)).2 p.2)

/-- The tetrahedron and edge that a wire enters at a crossing. -/
noncomputable def wireHead (p : T.Simplex 2 × Fin 3) : T.Simplex 3 × Fin 6 :=
  ((coface T p.1 (-tailSign p.2)).1, faceSide (coface T p.1 (-tailSign p.2)).2 p.2)

theorem tetrahedronEdge_coface (p : T.Simplex 2 × Fin 3) (ε : ℤˣ) :
    tetrahedronEdge (coface T p.1 ε).1 (faceSide (coface T p.1 ε).2 p.2) = triangleSide p := by
  rw [← triangleSide_face, coface_face]

theorem wireHead_eq_wireTail {p q : T.Simplex 2 × Fin 3} (h : IsWireStep T p q) :
    wireHead T p = wireTail T q := by
  obtain ⟨τ, i, j, hi, hj, hεi, hεj, hm⟩ := h
  rw [wireHead, wireTail, ← eq_coface T (q := (τ, i)) hi hεi,
    ← eq_coface T (q := (τ, j)) hj hεj]
  exact Prod.ext rfl hm

theorem wireTail_bijective : Function.Bijective (wireTail T) := by
  constructor
  · intro p q h
    obtain ⟨hτ, hl⟩ := Prod.mk.inj h
    have key : ∀ r : T.Simplex 2 × Fin 3,
        T.sign (coface T r.1 (tailSign r.2)).1 *
            (-1) ^ ((coface T r.1 (tailSign r.2)).2 : ℕ) = tailSign r.2 ∧
          faceSide (coface T r.1 (tailSign r.2)).2 r.2 = (wireTail T r).2 :=
      fun r => ⟨inducedSign_coface T r.1 _, rfl⟩
    have hkey := key q
    rw [← hτ, show (wireTail T q).2 = (wireTail T p).2 from hl.symm] at hkey
    have := (existsUnique_faceSide (T.sign (coface T p.1 (tailSign p.2)).1) _).unique
      (y₁ := ((coface T p.1 (tailSign p.2)).2, p.2)) (y₂ := ((coface T q.1 (tailSign q.2)).2, q.2))
      (key p) hkey
    obtain ⟨hi, hm⟩ := Prod.mk.inj this
    refine Prod.ext ?_ hm
    rw [← coface_face T p.1 (tailSign p.2), ← coface_face T q.1 (tailSign q.2), hτ, hi]
  · rintro ⟨τ, l⟩
    obtain ⟨⟨i, m⟩, ⟨hε, hl⟩, -⟩ := existsUnique_faceSide (T.sign τ) l
    refine ⟨(τ.face i, m), ?_⟩
    rw [wireTail, ← eq_coface T (q := (τ, i)) rfl hε]
    exact Prod.ext rfl hl

/-- Every edge is a side of a triangle. -/
theorem exists_triangleSide_eq (e : T.Simplex 1) :
    ∃ p : T.Simplex 2 × Fin 3, triangleSide p = e := by
  obtain ⟨⟨v, hv, hf⟩⟩ :=
    (T.isSingularManifold.edge_link_connected e.vertices e.2.2 e.card_vertices).nonempty
  obtain ⟨s, hs⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 2) hf
    (by rw [Finset.card_insert_of_notMem hv, e.card_vertices])
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1
    (show v ∈ s.vertices from hs ▸ Finset.mem_insert_self v _)
  refine ⟨(s, m), Simplex.eq_of_vertices_eq ?_⟩
  rw [triangleSide_eq_face, Simplex.vertices_face, hm, hs, Finset.erase_insert hv]

end Canon.Kuperberg
