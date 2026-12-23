/-
Tests of the matching condition for normal arcs.
-/
import Canon.Published3.ThreeDIndex.ArcMatching
import Canon.Published3.CombinatorialMap.NormalMulticurve
import Canon.Lemmas.Links2.TriangleGluing.Examples
import Canon.Lemmas.Links3.ThreeDIndex.ArcMatching

/-!
# Tests: matching normal arcs

* The condition is the same for the two sides that are glued to an edge, and it is linear.
* On an oriented surface the natural numbers that match at every edge are the corner coordinates of
  normal curves; so the numbers of arcs of a normal multicurve match.
* Circles around the vertices match.
* On the torus made of two triangles the integers match exactly if both triangles have the same. A
  meridian matches there, and a single arc does not.
* On the sphere made of two cones, where two sides of the same triangle are glued, the integers
  match exactly if all six corners but the tips have the same.
-/

namespace Published3.NormalArcsSanity

open Published2 TriangleGluing NormalArcs CombinatorialMap

section General

variable {τ : Type*} (g : TriangleGluing τ)

/-- The condition is the same for the two sides that are glued to the edge. -/
theorem isMatchingAt_partner (w : τ × Fin 3 → ℤ) (s : τ × Fin 3) :
    IsMatchingAt g w (g.partner s) ↔ IsMatchingAt g w s := by
  rw [IsMatchingAt, g.partner_partner, eq_comm]
  rfl

/-- Sums of matching tuples match. -/
theorem IsMatchingAt.add {v w : τ × Fin 3 → ℤ} {s : τ × Fin 3} (hv : IsMatchingAt g v s)
    (hw : IsMatchingAt g w s) : IsMatchingAt g (v + w) s := by
  unfold IsMatchingAt at *
  simp only [Pi.add_apply]
  omega

/-- Circles around the vertices match. -/
theorem isMatchingAt_vertex (x : g.Vertex → ℤ) (s : τ × Fin 3) :
    IsMatchingAt g (fun c => x (g.vertexAt c)) s := by
  refine (isMatchingAt_iff g _ s).2 fun c d hc hd _ => ?_
  have h : ∀ c, c ≠ s.2 → g.vertexAt ((g.partner s).1, g.vertexMap s c) = g.vertexAt (s.1, c) :=
    fun c hc => (Quot.sound ⟨s.2, hc.symm, rfl⟩).symm
  simp only [h c hc, h d hd]

end General

section Oriented

variable {τ V E F : Type*} [Finite τ] (M : CombinatorialMapB (τ × Fin 3) V E F)

/-- The gluing of triangles of an oriented triangulated surface whose darts are the corners: the
dart `(t, a)` runs from the vertex `a` of the triangle `t` to the vertex `a + 1`, and it is glued to
the other dart of its edge in the opposite direction. -/
def ofMap : TriangleGluing τ where
  partner s := ((M.flip (s.1, s.2 + 1)).1, (M.flip (s.1, s.2 + 1)).2 + 2)
  vertexMap s := Equiv.subLeft ((M.flip (s.1, s.2 + 1)).2 + 2 + s.2)
  partner_partner s := by
    have h : ∀ i : Fin 3, i + 2 + 1 = i ∧ i + 1 + 2 = i := by decide
    simp only [(h _).1, (h _).2, M.flip_flip]
  partner_ne s e := by
    have h : ∀ i : Fin 3, i + 2 + 1 = i := by decide
    have h1 := congrArg (fun x : τ × Fin 3 => x.2 + 1) e
    simp only [h] at h1
    exact M.flip_ne (s.1, s.2 + 1) (Prod.ext (Prod.ext_iff.1 e).1 h1)
  vertexMap_self s := by simp
  vertexMap_partner s := by
    have h : ∀ i : Fin 3, i + 2 + 1 = i := by decide
    have h' : ∀ i j : Fin 3, i + 1 + 2 + (j + 2) = j + 2 + i := by decide
    simp only [h, M.flip_flip, h']
    exact Equiv.ext fun x => (Equiv.subLeft_apply _ x).trans (neg_add_eq_sub x _).symm

variable {M} (hM : ∀ t a, M.dual.rot (t, a) = (t, a + 1))
include hM

/-- The natural numbers that match at every edge are the corner coordinates of normal curves. -/
theorem mem_cornerCoordinates_iff (w : τ × Fin 3 → ℕ) :
    w ∈ cornerCoordinates M ↔ ∀ s, IsMatchingAt (ofMap M) (fun c => w c) s := by
  have forall_side : ∀ {p : τ × Fin 3 → Prop}, (∀ s, p s) ↔ ∀ d : τ × Fin 3, p (d.1, d.2 + 2) :=
    fun {p} => ⟨fun h d => h _, fun h s => by
      have e : ∀ i : Fin 3, i + 1 + 2 = i := by decide
      simpa only [e] using h (s.1, s.2 + 1)⟩
  rw [forall_side]
  refine forall_congr' fun d => ?_
  have h : ∀ i : Fin 3, i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by decide
  have h' : ∀ x, M.dual.rot x = (x.1, x.2 + 1) := fun x => hM x.1 x.2
  simp only [sideWeight, IsMatchingAt, ofMap, h', (h _).1, (h _).2, Prod.mk.eta]
  omega

/-- The numbers of arcs of a normal multicurve match at every edge. -/
theorem isMatchingAt_length (γ : NormalMulticurve M) (s : τ × Fin 3) :
    IsMatchingAt (ofMap M) (fun c => (γ.arcs c).length) s :=
  (mem_cornerCoordinates_iff hM _).1 γ.corners.2 s

end Oriented

section Examples

/-- On the torus made of two triangles the integers match if both triangles have the same. -/
theorem isMatchingAt_torus (w : Bool × Fin 3 → ℤ) :
    (∀ s, IsMatchingAt torus w s) ↔ ∀ i, w (true, i) = w (false, i) := by
  simp [IsMatchingAt, Fin.forall_fin_succ, torus]
  omega

/-- A meridian of the torus has one arc in each triangle. -/
theorem isMatchingAt_meridian : ∀ s, IsMatchingAt torus (fun c => if c.2 = 0 then 1 else 0) s :=
  (isMatchingAt_torus _).2 fun _ => rfl

/-- A single arc does not match. -/
theorem not_isMatchingAt_single :
    ¬∀ s, IsMatchingAt torus (fun c => if c = (false, 0) then 1 else 0) s := by
  unfold IsMatchingAt
  decide +kernel

/-- On the sphere made of two cones the integers match if the corners that are not tips have the
same. -/
theorem isMatchingAt_cones (w : Bool × Fin 3 → ℤ) :
    (∀ s, IsMatchingAt cones w s) ↔ ∃ n, ∀ b, w (b, 0) = n ∧ w (b, 1) = n := by
  simp [IsMatchingAt, Fin.forall_fin_succ, cones]
  omega

end Examples

end Published3.NormalArcsSanity
