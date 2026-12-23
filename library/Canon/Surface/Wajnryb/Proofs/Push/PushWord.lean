/-
The pushes of a point of the cut surface as words in the twists.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Twist

/-!
# The push words

The quotient of the twists about `c 3` and `c 0` pushes a point of the surface cut along `c 1`
round the hole `c 3`; the conjugates along the chain push it round the curves that follow.  Read
as loops and arcs of the holes after the first they form a tuple, whose relator is the push round
the other point.

## Main definitions

* `Surface.Wajnryb.pushWord`: the pushes, `pushWord x k` along the chain curve `k + 3`.
* `Surface.Wajnryb.pushTuple`: the tuple they give.
* `Surface.Wajnryb.pushRelator`: the relator of the surface in the pushes.
-/

open Canon.CharacterVariety.HandlebodyDensity

namespace Surface.Wajnryb

variable {G : Type*} [Group G] (x : ℕ → G)

/-- The push along the curve `k + 3` of the chain. -/
def pushWord : ℕ → G
  | 0 => x 3 * (x 0)⁻¹
  | k + 1 => x (k + 3) * x (k + 4) * pushWord k * (x (k + 3) * x (k + 4))⁻¹

/-- The arc across the `j`-th hole after the first, as a product of pushes, in genus `h + 1`. -/
def pushArc (h j : ℕ) : G :=
  ((List.range' j (h - j)).map fun l => pushWord x (2 * l + 1)).reverse.prod

/-- The loops and arcs of the `h` holes after the first in the pushes. -/
def pushTuple (h : ℕ) : Tuple G where
  x j := if j < h then (pushWord x (2 * j))⁻¹ else 1
  s j := pushArc x h j

/-- The relator of the surface of genus `h` in the pushes. -/
def pushRelator (h : ℕ) : G :=
  prefixProd (pushTuple x h).x h * (prefixProd (pushTuple x h).y h)⁻¹

/-- An arc is the next arc followed by the push between them. -/
theorem pushArc_eq {h j : ℕ} (hj : j < h) :
    pushArc x h j = pushArc x h (j + 1) * pushWord x (2 * j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [pushArc, pushArc, show j + m + 1 - j = m + 1 by omega,
    show j + m + 1 - (j + 1) = m by omega, List.range'_succ]
  simp

/-- There is no arc beyond the holes. -/
theorem pushArc_of_le {h j : ℕ} (hj : h ≤ j) : pushArc x h j = 1 := by
  simp [pushArc, show h - j = 0 by omega]

end Surface.Wajnryb
