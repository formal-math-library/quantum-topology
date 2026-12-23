/-
Tests for the closed torus braids.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Planar
import Canon.Lemmas.Checks.TorusLinkBraids
import Canon.Lemmas.Links3.Braid.ClosedTorusBraid
import Canon.Published3.Braid.ClosedBraidLink
import Canon.Published3.Braid.ClosedTorusBraid
import Canon.Published3.Knot.TorusLink

/-!
# The closed torus braids, tested

* The points turn about the origin as a rigid figure, counterclockwise.
* The `k`-th point arrives where the point number `k + q` started.
* The link has `gcd p q` components, and it is the torus link on the Clifford torus.
-/

namespace Published3.ClosedBraid.TorusSanity

open Braid.ClosedBraid
open scoped Manifold

/-- The points turn about the origin as a rigid figure, by `q / p` of a full turn. -/
theorem strand_torus (p : ℕ) (q : ℤ) (k : Fin p) (s : ℝ) : (torus p q).strand k s =
    Complex.exp (q * s / p * Complex.I) * (torus p q).strand k 0 := by
  show Complex.exp _ = _ * Complex.exp _
  rw [← Complex.exp_add, Complex.ofReal_zero]
  congr 1
  ring

/-- Two points exchange their places, the `0`-th one passing through the upper half-plane: they turn
counterclockwise about each other. -/
theorem strand_torus_two_one :
    (torus 2 1).strand 0 0 = 1 ∧ (torus 2 1).strand 0 Real.pi = Complex.I ∧
      (torus 2 1).strand 0 (2 * Real.pi) = (torus 2 1).strand 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [torus]
  · have h : ((1 : ℤ) * (Real.pi : ℂ) + 2 * Real.pi * ((0 : Fin 2) : ℕ)) / (2 : ℕ) * Complex.I =
        Real.pi / 2 * Complex.I := by
      push_cast
      simp
    exact (congrArg Complex.exp h).trans Complex.exp_pi_div_two_mul_I
  · exact congrArg Complex.exp (by push_cast; simp)

/-- The point number `k` arrives where the point number `k + q` modulo `p` started. -/
theorem val_perm_torus (p q : ℕ) (k : Fin p) : ((torus p q).perm k : ℕ) = (k + q) % p := by
  show (((finRotate p ^ (q : ℤ)) k : Fin p) : ℕ) = _
  rw [zpow_natCast, val_finRotate_pow]

/-- Two systems of representatives of the classes of a relation have equally many elements. -/
theorem le_of_existsUnique {α : Type*} {r : α → α → Prop} (hr : Equivalence r) {a b : ℕ}
    {f : Fin a → α} {g : Fin b → α} (hf : ∀ x, ∃! c, r (f c) x) (hg : ∀ x, ∃! c, r (g c) x) :
    a ≤ b := by
  choose φ hφ _ using fun c => hg (f c)
  have h : Function.Injective φ := fun c c' h =>
    (hf (f c')).unique (hr.trans (hr.symm (hφ c)) (h ▸ hφ c')) (hr.refl _)
  simpa using Fintype.card_le_of_injective φ h

/-- The link of the closed torus braid has `gcd p q` components. -/
theorem numCycles_torus (p q : ℕ) (hp : 0 < p) : numCycles (torus p q).perm = Nat.gcd p q := by
  have h : (torus p q).perm = finRotate p ^ q := zpow_natCast _ _
  have h1 := existsUnique_sameCycle_cycleMin (torus p q).perm
  have h2 := Checks.TorusLinkBraids.existsUnique_sameCycle (q := q) hp
  rw [← h] at h2
  rw [Nat.gcd_comm, ← Int.gcd_natCast_natCast]
  have hr := Equiv.Perm.SameCycle.equivalence (torus p q).perm
  exact le_antisymm (le_of_existsUnique hr h1 h2) (le_of_existsUnique hr h2 h1)

/-- The link of the closed torus braid is the torus link on the Clifford torus. -/
theorem exists_isBraidOf_isotopicB_torusLink {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Int.gcd q p),
      (torus p q).IsBraidOf K ∧ K.toSphere.IsotopicB (torusLink q p) :=
  exists_isBraidOf_torus hp hq

end Published3.ClosedBraid.TorusSanity
