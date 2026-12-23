import Canon.FockGoncharov.RibbonGraph.Sanity
import Canon.Published2.TrivalentRibbonGraph.HoleDegree
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Tests for the degree of a hole of a trivalent ribbon graph

The degree of a hole is the number of left turns after which its face path returns to its start. The
degrees of the holes of a finite graph add up to twice the number of its edges. They are computed
for the torus with one hole, for the two graphs of the sphere with three holes and for the
tetrahedron.
-/

namespace Published2.HoleDegreeSanity

open FockGoncharov FockGoncharov.RibbonGraphSanity Published2.TrivalentRibbonGraph

variable {E : Type*} (Γ : FockGoncharov.TrivalentRibbonGraph E)

/-- The degree of the hole on the left of an oriented edge `d` is the number of left turns after
which a path that starts along `d` comes back to `d`. -/
theorem holeDegree_hole (d : E × Bool) :
    holeDegree Γ (Γ.hole d) = Function.minimalPeriod Γ.left d := by
  have h (d' : E × Bool) :
      Γ.hole d' = Γ.hole d ↔ d' ∈ MulAction.orbit (Subgroup.zpowers Γ.left) d := by
    rw [hole_eq_iff, Equiv.Perm.sameCycle_comm, MulAction.mem_orbit_iff, Subtype.exists]
    simp [Equiv.Perm.SameCycle, Subgroup.mem_zpowers_iff, Subgroup.smul_def]
  rw [holeDegree, Nat.card_congr (Equiv.subtypeEquivRight h),
    Nat.card_congr (MulAction.orbitZPowersEquiv Γ.left d), Nat.card_zmod]
  rfl

/-- The degrees of the holes of a finite graph add up to twice the number of its edges. -/
theorem sum_holeDegree [Fintype E] [DecidableEq E] :
    ∑ p, holeDegree Γ p = 2 * Fintype.card E := by
  rw [← Fintype.card_bool, mul_comm, ← Fintype.card_prod,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.hole), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ => Nat.card_eq_fintype_card

variable {Γ} in
/-- The degree can be read off a face path that returns after `n` steps and not before. -/
theorem holeDegree_eq {d : E × Bool} {n : ℕ}
    (hn : 0 < n) (h : (Γ.left ^ n) d = d) (h' : ∀ i < n, 0 < i → (Γ.left ^ i) d ≠ d) :
    holeDegree Γ (Γ.hole d) = n := by
  have hp : Function.IsPeriodicPt Γ.left n d := by
    rwa [Function.IsPeriodicPt, Equiv.Perm.iterate_eq_pow]
  rw [holeDegree_hole]
  refine (hp.minimalPeriod_le hn).eq_of_not_lt fun hlt => h' _ hlt (hp.minimalPeriod_pos hn) ?_
  rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]

/-- The hole of the torus with one hole has degree six: every edge has it on both sides. -/
theorem holeDegree_torus (p : torus.Hole) : holeDegree torus p = 6 := by
  obtain ⟨d, rfl⟩ := hole_surjective torus p
  exact holeDegree_eq (by decide) (torus_left_pow d).1 (torus_left_pow d).2

/-- Each hole of the theta graph in the plane has degree two. -/
theorem holeDegree_pants (p : pants.Hole) : holeDegree pants p = 2 := by
  obtain ⟨d, rfl⟩ := hole_surjective pants p
  refine holeDegree_eq (by decide) ?_ ?_ <;> revert d <;> decide

/-- The holes inside the two loops of the dumbbell graph have degree one and the outer hole has
degree four. -/
theorem holeDegree_dumbbell : holeDegree dumbbell (dumbbell.hole (0, false)) = 1 ∧
    holeDegree dumbbell (dumbbell.hole (0, true)) = 4 := by
  constructor <;> exact holeDegree_eq (by decide) (by decide) (by decide)

/-- The holes of the tetrahedron have degree three. -/
theorem holeDegree_tetrahedron (p : tetrahedron.Hole) : holeDegree tetrahedron p = 3 := by
  obtain ⟨d, rfl⟩ := hole_surjective tetrahedron p
  refine holeDegree_eq (by decide) ?_ ?_ <;> revert d <;> decide

end Published2.HoleDegreeSanity
