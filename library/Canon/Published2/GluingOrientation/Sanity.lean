import Canon.Published2.GluingFlag.Subdivision
import Canon.Published2.GluingOrientation
import Canon.Topology.Knot.VolumeConjecture.QuantumHyperbolic
import Canon.Topology.PiecewiseLinear.Pachner.Sanity
import Canon.Topology.Triangulation.NormalPath
import Canon.Topology.Triangulation.OrderedGluing.Sanity

/-!
# Tests for the orientations of a gluing of tetrahedra

The triangulation of the figure-eight knot complement is oriented, the one of the Gieseking manifold
is not orientable.  In terms of flags every involution reverses the orientation.  For a gluing that
keeps the order of the vertices it is the notion of `OrderedGluing`.
-/

namespace Published2.GluingOrientation.Sanity

universe u

open Equiv GluingFlag

variable {τ : Type u} {g : TetrahedralGluing τ} {s : τ → ℤˣ}

/-- The triangulation of the figure-eight knot complement by two tetrahedra is oriented by the orders
of the vertices. -/
theorem isOrientation_figureEight :
    IsOrientation TetrahedralGluing.Sanity.figureEightGluing fun _ => 1 := fun f => by
  rw [TetrahedralGluing.Sanity.figureEightGluing_sign_vertexMap, mul_one, neg_neg]

/-- The Gieseking manifold has no orientation. -/
theorem not_isOrientation_gieseking (s : Unit → ℤˣ) :
    ¬IsOrientation TetrahedralGluing.Sanity.giesekingGluing s := by
  intro h
  have h0 := h ((), 0)
  rw [TetrahedralGluing.Sanity.giesekingGluing_sign_vertexMap, one_mul] at h0
  exact absurd h0 (by
    change s () ≠ -s ()
    rcases Int.units_eq_one_or (s ()) with h | h <;> rw [h] <;> decide)

/-- The opposite of an orientation is an orientation. -/
theorem isOrientation_neg : IsOrientation g (-s) ↔ IsOrientation g s :=
  forall_congr' fun f => by simp [neg_eq_iff_eq_neg]

/-- Two orientations that agree on a tetrahedron agree on its neighbours. -/
theorem eq_partner {s' : τ → ℤˣ} (h : IsOrientation g s) (h' : IsOrientation g s') (f : τ × Fin 4)
    (hf : s f.1 = s' f.1) : s (g.partner f).1 = s' (g.partner f).1 := by
  rw [h f, h' f, hf]

/-- The sign of a flag, which compares its ordering of the vertices with the orientation of its
tetrahedron, changes along all four involutions exactly when the tetrahedra are oriented. -/
theorem isOrientation_iff_flag :
    IsOrientation g s ↔ ∀ (j : Fin 4) (F : Flag τ),
      Perm.sign (adjacent g j F).2 * s (adjacent g j F).1 = -(Perm.sign F.2 * s F.1) := by
  constructor
  · intro h j F
    by_cases hj : j = 3
    · subst hj
      rw [adjacent_three, h, Perm.sign_mul]
      rcases Int.units_eq_one_or (Perm.sign (g.vertexMap (F.1, F.2 3))) with h1 | h1 <;> simp [h1]
    · have : ∀ j : Fin 4, j ≠ j + 1 := by decide
      rw [adjacent_of_ne hj, Perm.sign_mul, Perm.sign_swap (this j), mul_neg_one, neg_mul]
  · rintro h ⟨t, a⟩
    have h3 := h 3 (t, swap a 3)
    rw [adjacent_three, Perm.sign_mul, swap_apply_right] at h3
    rcases Int.units_eq_one_or (Perm.sign (g.vertexMap (t, a))) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Perm.sign (swap a 3)) with h2 | h2 <;>
      simpa [h1, h2, neg_eq_iff_eq_neg] using h3

/-- The signs of the flags orient the barycentric subdivision. -/
theorem isOrientation_subdivision (h : IsOrientation g s) :
    IsOrientation (barycentricSubdivision g) fun F => Perm.sign F.2 * s F.1 := fun f =>
  (isOrientation_iff_flag.1 h f.2 f.1).trans (congrArg Neg.neg (one_mul _).symm)

/-- The signs of the tetrahedra of a D-triangulation are an orientation. -/
theorem isOrientation_sign {W : Type*} [TopologicalSpace W] {L : Set W} (D : DTriangulation W L) :
    IsOrientation D.gluing D.sign := D.sign_partner

/-- For an ordered gluing, whose triangles are glued by the maps that keep the order of vertices,
the orientations are those of `OrderedGluing.IsOrientation`. -/
theorem isOrientation_toTetrahedralGluing (K : OrderedGluing) (s : Fin K.numTet → ℤˣ) :
    IsOrientation (OrderedGluingSanity.toTetrahedralGluing K) s ↔ K.IsOrientation fun t => s t := by
  have hsign : ∀ i j : Fin 4, Perm.sign ((finSuccEquiv' i).trans (finSuccEquiv' j).symm) =
      (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) := by decide
  have h : ∀ a b c d : ℤˣ, a = -(c * d * b) ↔ (a * d : ℤ) = -(b * c) := by decide
  unfold IsOrientation OrderedGluing.IsOrientation
  rw [and_iff_right fun t => (Int.units_eq_one_or (s t)).imp (by simp +contextual)
    (by simp +contextual)]
  refine forall_congr' fun f => ?_
  refine (Eq.congr_right (congrArg (fun x => -(x * s f.1)) (hsign f.2 (K.partner f).2))).trans ?_
  have h1 := h (s (K.partner f).1) (s f.1) ((-1) ^ (f.2 : ℕ)) ((-1) ^ ((K.partner f).2 : ℕ))
  push_cast at h1
  exact h1

end Published2.GluingOrientation.Sanity
