/-
The words that name the auxiliary twists of Wajnryb's presentation.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Witness words for Wajnryb's presentation

Let `x 0, …, x (2 g)` be twists about the circle `c 0` and the chain `c 1, …, c (2 g)`. The odd
curves of the chain, with `c (2 g + 1)`, bound a sphere with holes in which `c 0` goes round the
first two. The twists about the other curves of the presentation are named by conjugates of
`x 0`.

## Main definitions

* `Surface.Wajnryb.otherWord`: the other boundary circle of the neighbourhood of three curves.
* `Surface.Wajnryb.lanternWord`: the curves of the lantern round the holes `c 3` and `c 5`,
  round `c 1` and `c 5`, and round all three.
* `Surface.Wajnryb.holesWord`: the curve round the first `j` holes, so for `j = g` the last
  curve of the chain.
-/

namespace Surface.Wajnryb

variable {G : Type*} [Group G] (x : ℕ → G)

/-- The element that carries `c 0` to the other boundary circle. -/
def otherMover : G := x 4 * x 3 * x 2 * x 1 * x 1 * x 2 * x 3 * x 4

/-- The twist about the other boundary circle of the neighbourhood of the first three curves. -/
def otherWord : G := otherMover x * x 0 * (otherMover x)⁻¹

/-- The element that carries `c 0` to the curve round the holes `c 1` and `c 5`. -/
def skipMover : G := x 4 * x 5 * x 3 * x 4

/-- The element that carries `c 0` to the curve round the holes `c 3` and `c 5`. -/
def shiftMover : G := x 2 * x 3 * x 1 * x 2 * skipMover x

/-- The element that carries `c 0` to the curve round the holes `c 1`, `c 3` and `c 5`. -/
def widenMover : G :=
  (x 6)⁻¹ * (x 5)⁻¹ * (x 4)⁻¹ * (x 0)⁻¹ * (x 3)⁻¹ * (x 2)⁻¹ * (x 4)⁻¹ * (x 3)⁻¹ * (x 5)⁻¹ *
    (x 6)⁻¹ * (x 4)⁻¹ * (x 5)⁻¹ * x 1 * x 2 * x 3 * x 4

/-- The twists about the curves of the lantern other than `c 0`. -/
def lanternWord : Fin 3 → G :=
  ![shiftMover x * x 0 * (shiftMover x)⁻¹, skipMover x * x 0 * (skipMover x)⁻¹,
    widenMover x * x 0 * (widenMover x)⁻¹]

/-- The twist about the curve round the first `j` holes: the curve round one more is its image
under the element that widens the lantern, read along the chain. -/
def holesWord : ℕ → G
  | 0 => 1
  | 1 => x 1
  | 2 => x 0
  | j + 3 =>
    let y : ℕ → G := fun a =>
      if a = 0 then holesWord (j + 2) else if a = 1 then holesWord (j + 1) else x (2 * j + a)
    widenMover y * holesWord (j + 2) * (widenMover y)⁻¹

/-- The curve round three holes is that of the lantern. -/
theorem holesWord_three : holesWord x 3 = lanternWord x 2 := by
  simp [holesWord, lanternWord, widenMover]

variable {x} {H : Type*} [Group H]

/-- The other twist commutes with homomorphisms. -/
theorem map_otherWord (f : G →* H) : f (otherWord x) = otherWord (f ∘ x) := by
  simp [otherWord, otherMover]

/-- The lantern twists commute with homomorphisms. -/
theorem map_lanternWord (f : G →* H) (k : Fin 3) :
    f (lanternWord x k) = lanternWord (f ∘ x) k := by
  fin_cases k <;> simp [lanternWord, shiftMover, skipMover, widenMover]

/-- The twists round the first holes commute with homomorphisms. -/
theorem map_holesWord (f : G →* H) : ∀ j, f (holesWord x j) = holesWord (f ∘ x) j
  | 0 => by simp [holesWord]
  | 1 => by simp [holesWord]
  | 2 => by simp [holesWord]
  | j + 3 => by
    have h1 := map_holesWord f (j + 2)
    have h2 := map_holesWord f (j + 1)
    simp [holesWord, widenMover, h1, h2]

end Surface.Wajnryb
