/-
The central elements of the Chekhov–Fock algebra attached to the punctures of a surface.
-/
import Canon.Skein.ChekhovFock
import Canon.Surface.PuncturedTriangulation

/-!
# Central elements attached to the punctures

Let `T` be an ideal triangulation of a punctured surface, given on the closed surface.  An edge
has two ends, each of them at a puncture.  Counting them gives, for every puncture, a weight on
the edges with values in `{0, 1, 2}`; the Weyl ordered monomial with this exponent is the
element of the Chekhov–Fock algebra attached to the puncture, and the monomial with all exponents
`1` is the element attached to the whole surface.  For a surface without boundary both are
central, and the product of the elements of all the punctures is the square of the second one.
These elements enter the classification of the finite-dimensional representations of the
algebra at roots of unity.

## Main definitions

* `Surface.PuncturedIdealTriangulation.endCount T v e`: the number of ends of the edge `e` at
  the point `v`.
* `Surface.PuncturedIdealTriangulation.punctureElement q T v`: the element `P_v`.
* `Surface.PuncturedIdealTriangulation.totalElement q T`: the element `H`.

## Main results

* `Surface.PuncturedIdealTriangulation.endCount_eq`: the number of ends can be read on any of the
  sides on the edge.
-/

namespace Surface.PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-- The point of the closed surface to which the corner `k` of the triangle `f` goes; it is one
of the punctures. -/
def cornerPoint (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) : Sbar :=
  T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k))

/-- The punctures are the points of the corners. -/
theorem cornerPoint_mem (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) :
    T.cornerPoint f k ∈ P := by
  exact T.range_corner.subset ⟨(f, k), rfl⟩

/-- Two different sides on one edge have the same end points, crosswise. -/
theorem cornerPoint_eq_of_side_eq (T : PuncturedIdealTriangulation Sbar P F E) {f g : F}
    {k l : Fin 3} (hne : (f, k) ≠ (g, l)) (h : T.side f k = T.side g l) :
    T.cornerPoint f k = T.cornerPoint g (l + 1) := by
  refine congrArg T.toHomeomorph (Quot.sound ⟨k, l, hne, h, ?_, ?_, ?_, ?_⟩) <;>
    fin_cases k <;> fin_cases l <;> simp [triangleCorner]

open Classical in
/-- The number `k v e ∈ {0, 1, 2}` of ends of the edge `e` of the ideal triangulation `T` that
converge to the point `v` of the closed surface.  An edge is a side `k` of some triangle `f`,
and its two ends are at the images of the corners `k` and `k + 1` of that triangle; the count
does not depend on the side that is used
(`Surface.PuncturedIdealTriangulation.endCount_eq`).  It is `0` when `v` is not a puncture, and
an edge from a puncture to itself has the count `2` there.

See more: bonahon-liu-quantum-teichmuller-representations p.9 ; bonahon-liu-quantum-teichmuller-representations p.12
Convention: the puncture is named by the point `v` of the closed surface and not by its number, and every point of the closed surface is allowed, the count being `0` off the punctures; boundary edges, absent in the source, have two ends as well. -/
noncomputable def endCount (T : PuncturedIdealTriangulation Sbar P F E) (v : Sbar) (e : E) : ℕ :=
  let f := (T.side_surjective e).choose
  let k := (T.side_surjective e).choose_spec.choose
  (if T.cornerPoint f k = v then 1 else 0) + if T.cornerPoint f (k + 1) = v then 1 else 0

open Classical in
/-- The number of ends of an edge at a point can be read on any side that lies on the edge. -/
theorem endCount_eq (T : PuncturedIdealTriangulation Sbar P F E) (v : Sbar) {e : E} {f : F}
    {k : Fin 3} (h : T.side f k = e) :
    T.endCount v e = (if T.cornerPoint f k = v then 1 else 0) +
      if T.cornerPoint f (k + 1) = v then 1 else 0 := by
  have key : ∀ (g : F) (l : Fin 3), T.side g l = e →
      ((if T.cornerPoint g l = v then 1 else 0) + if T.cornerPoint g (l + 1) = v then 1 else 0) =
        ((if T.cornerPoint f k = v then 1 else 0) +
          if T.cornerPoint f (k + 1) = v then 1 else 0 : ℕ) := by
    intro g l hs
    by_cases hp : (g, l) = (f, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rfl
    · rw [T.cornerPoint_eq_of_side_eq hp (hs.trans h.symm),
        ← T.cornerPoint_eq_of_side_eq (Ne.symm hp) (h.trans hs.symm)]
      exact add_comm _ _
  exact key _ _ (T.side_surjective e).choose_spec.choose_spec

variable [Fintype F] {R : Type*} [CommRing R]

/-- The element `P v` of the Chekhov–Fock algebra of the ideal triangulation `T` attached to the
puncture `v`: the Weyl ordered monomial in which the generator of every edge occurs with the
exponent `k v e`, the number of ends of the edge at `v`.  With the edges listed as `1, …, n` it is
`q ^ (-∑ l < l', k v l * k v l' * σ l l') • (X 1 ^ k v 1 * ⋯ * X n ^ k v n)`.  It is central when
every edge is a side twice, as on a surface without boundary.

See more: bonahon-liu-quantum-teichmuller-representations p.12
Convention: the puncture is named by the point `v` of the closed surface, at any other point the element is `1`; the parameter is a unit of a commutative ring, and surfaces with boundary are allowed, where the element need not be central. -/
noncomputable def punctureElement (q : Rˣ) (T : PuncturedIdealTriangulation Sbar P F E)
    (v : Sbar) : Skein.ChekhovFock R q T.side :=
  Skein.ChekhovFock.monomial q T.side fun e => (T.endCount v e : ℤ)

/-- The element `H` of the Chekhov–Fock algebra of the ideal triangulation `T`: the Weyl ordered
product of all the generators, `q ^ (-∑ l < l', σ l l') • (X 1 * ⋯ * X n)` for edges listed as
`1, …, n`.  It is central, and on a surface without boundary its square is the product of the
elements attached to the punctures.

See more: bonahon-liu-quantum-teichmuller-representations p.12
Convention: the parameter is a unit of a commutative ring; surfaces with boundary are allowed. -/
noncomputable def totalElement (q : Rˣ) (T : PuncturedIdealTriangulation Sbar P F E) :
    Skein.ChekhovFock R q T.side :=
  Skein.ChekhovFock.monomial q T.side fun _ => 1

end Surface.PuncturedIdealTriangulation
