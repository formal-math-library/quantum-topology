/-
Tests for corner numbers.
-/
import Canon.Published2.NormalSurface.CornerNumber
import Canon.Published2.NormalSurface.Coordinates.Sanity
import Canon.Published2.Triangulation.CornerNumber
import Canon.Export.Knot.NormalPattern
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface

variable {V : Type*}

/-- The formula for a triangle with the vertices `a`, `b`, `c`. -/
theorem cornerNumber_eq [DecidableEq V] (w : Finset V → ℚ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : cornerNumber w {a, b, c} a = (w {a, b} + w {a, c} - w {b, c}) / 2 := by
  have h : ({a, b, c} : Finset V).erase a = {b, c} := by
    rw [erase_insert]
    simp [hab, hac]
  rw [cornerNumber, h, sum_pair hbc]

/-- With two, three and three points on the sides there is one arc at the corner between the first
two sides. -/
theorem cornerNumber_example :
    cornerNumber (fun e : Finset (Fin 3) => if e = {0, 1} then 2 else 3) univ 0 = 1 := by
  decide +kernel

/-- For integral weights it is the corner number of `Published2.Triangulation.cornerNumber`, where
the sides are numbered so that the first two meet at the corner. -/
theorem cornerNumber_eq_triangulation [DecidableEq V] (w : Finset V → ℤ) {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : cornerNumber (fun e => (w e : ℚ)) {a, b, c} a =
      Triangulation.cornerNumber (fun _ : Unit => ![{a, b}, {a, c}, {b, c}]) w () 0 := by
  rw [cornerNumber_eq _ hab hac hbc]
  simp [Triangulation.cornerNumber]

/-- The number of points on a side is the sum of the corner numbers at its ends. -/
theorem cornerNumber_add [DecidableEq V] (w : Finset V → ℚ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : cornerNumber w {a, b, c} a + cornerNumber w {a, b, c} b = w {a, b} := by
  have hb : ({a, b, c} : Finset V) = {b, a, c} := insert_comm a b {c}
  rw [cornerNumber_eq w hab hac hbc, hb, cornerNumber_eq w hab.symm hbc hac, pair_comm b a]
  ring

variable [LinearOrder V]

/-- The discs in a tetrahedron leave as many arcs at a corner of a face as the formula says. -/
theorem cornerNumber_edgePoints (x : Finset V → ℚ) (s : Finset V) {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    cornerNumber (edgePoints x s) {a, b, c} a = cornerArcs x s {a, b, c} a := by
  have h1 : ({a, b, c} : Finset V) = {a, c, b} := by rw [pair_comm b c]
  have h2 : ({a, b, c} : Finset V) = {b, c, a} := by rw [insert_comm a b, pair_comm a c]
  rw [cornerNumber_eq _ hab hac hbc, edgePoints_eq_add x s hab hac hbc,
    edgePoints_eq_add x s hac hab hbc.symm, ← h1, edgePoints_eq_add x s hbc hab.symm hac.symm, ← h2]
  ring

/-- The number of arcs of a pattern in the triangle `F` that lead from the side `e` to the side
`e'`, counted at their ends on `e`. -/
def arcsBetween {K : PreAbstractSimplicialComplex V} (P : Export.ArcPattern K) (F e e' : Finset V) :
    ℕ :=
  {x ∈ P.points | x.1 = e ∧ (P.partner F x).1 = e'}.card

/-- The arcs from `e` to `e'` are those from `e'` to `e`. -/
theorem arcsBetween_comm {K : PreAbstractSimplicialComplex V} (P : Export.ArcPattern K)
    {F e e' : Finset V} (hF : F ∈ K.faces) (h3 : F.card = 3) (he : e ⊆ F) (he' : e' ⊆ F) :
    arcsBetween P F e e' = arcsBetween P F e' e := by
  have key : ∀ e e' : Finset V, e ⊆ F → ∀ x ∈ {x ∈ P.points | x.1 = e ∧ (P.partner F x).1 = e'},
      P.partner F x ∈ {x ∈ P.points | x.1 = e' ∧ (P.partner F x).1 = e} ∧
        P.partner F (P.partner F x) = x := by
    intro e e' he x hx
    simp only [mem_filter] at hx
    have hrim : Export.IsRimPoint K P.points F x := ⟨hF, h3, hx.1, hx.2.1 ▸ he⟩
    have hpp := P.partner_partner F x hrim
    exact ⟨by simp [hpp, hx, (P.partner_mem F x hrim).2.2.1], hpp⟩
  exact card_nbij' (P.partner F) (P.partner F) (fun x hx => (key e e' he x hx).1)
    (fun x hx => (key e' e he' x hx).1) (fun x hx => (key e e' he x hx).2)
    fun x hx => (key e' e he' x hx).2

/-- In a normal pattern each point on a side of a triangle is the end of an arc to one of the two
other sides. -/
theorem count_eq_arcsBetween_add {K : PreAbstractSimplicialComplex V} (P : Export.ArcPattern K)
    (hP : P.IsNormal) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hF : {a, b, c} ∈ K.faces) :
    P.count {a, b} = arcsBetween P {a, b, c} {a, b} {a, c} +
      arcsBetween P {a, b, c} {a, b} {b, c} := by
  have h3 : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hne : ({a, c} : Finset V) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Finset V) := h ▸ mem_insert_self a {c}
    simp [hab, hac] at this
  rw [Export.ArcPattern.count, arcsBetween, arcsBetween, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hxe⟩
      have hrim : Export.IsRimPoint K P.points {a, b, c} x :=
        ⟨hF, h3, hx, by rw [hxe]; simp [insert_subset_iff]⟩
      have hy := P.partner_mem _ x hrim
      have hy2 := (P.edge_mem _ hy.2.2.1).2
      have hyx := hP _ x hrim
      rw [hxe] at hyx
      have hsub := hy.2.2.2
      generalize (P.partner {a, b, c} x).1 = e at *
      have : e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
        obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hy2
        simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hsub
        rcases hsub with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp_all [pair_comm]
      tauto
    · tauto
  · rw [disjoint_filter]
    rintro x - ⟨-, h1⟩ ⟨-, h2⟩
    exact hne (h1.symm.trans h2)

/-- In a normal pattern of arcs the corner number is the number of arcs that join the two sides at
the corner. -/
theorem cornerNumber_count {K : PreAbstractSimplicialComplex V} (P : Export.ArcPattern K)
    (hP : P.IsNormal) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hF : {a, b, c} ∈ K.faces) :
    cornerNumber (fun e => (P.count e : ℚ)) {a, b, c} a =
      arcsBetween P {a, b, c} {a, b} {a, c} := by
  have h3 : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 : ({a, b, c} : Finset V) = {a, c, b} := by rw [pair_comm b c]
  have h2 : ({a, b, c} : Finset V) = {b, c, a} := by rw [insert_comm a b, pair_comm a c]
  have e1 := count_eq_arcsBetween_add P hP hab hac hbc hF
  have e2 := count_eq_arcsBetween_add P hP hac hab hbc.symm (h1 ▸ hF)
  have e3 := count_eq_arcsBetween_add P hP hbc hab.symm hac.symm (h2 ▸ hF)
  rw [← h1, pair_comm c b, arcsBetween_comm P hF h3 (by simp)
    (by simp)] at e2
  rw [← h2, pair_comm b a, pair_comm c a, arcsBetween_comm P hF h3 (by simp)
    (by simp), arcsBetween_comm P hF h3 (e := {b, c}) (e' := {a, c})
    (by simp) (by simp)] at e3
  rw [cornerNumber_eq _ hab hac hbc, e1, e2, e3]
  push_cast
  ring

end Published2.NormalSurfaceTest
