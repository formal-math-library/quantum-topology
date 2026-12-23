/-
The twists of the surface cut along the first curve.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Shift

/-!
# The cut family

The chain from the third curve on, with the lantern twist in place of the extra generator, is the
image of the first members of the family under conjugation by the square of the product up the
chain. So it satisfies the braid, chain and lantern relations of genus `g - 1`.

## Main definitions

* `Surface.Wajnryb.cutFamily`: the twists of the cut surface.

## Main statements

* `Surface.Wajnryb.Relations.shiftHom_apply`: they are conjugates.
* `Surface.Wajnryb.Relations.cutFamily_chain`, `Surface.Wajnryb.Relations.cutFamily_lantern`.
-/

namespace Surface.Wajnryb

variable {G : Type*} [Group G]

/-- The twists of the surface cut along the first curve: the lantern twist, then the chain from
the third curve on. -/
def cutFamily (x : ℕ → G) (i : ℕ) : G := if i = 0 then lanternWord x 0 else x (i + 2)

/-- Conjugation by the square of the product up the chain. -/
def shiftHom (g : ℕ) (x : ℕ → G) : G →* G :=
  (MulAut.conj (upWord g x * upWord g x)).toMonoidHom

namespace Relations

variable {g : ℕ} {x : ℕ → G} (R : Relations g x)
include R

/-- The square of the product up the chain carries the family to that of the cut surface. -/
theorem shiftHom_apply {i : ℕ} (hi : i ≤ 2 * (g - 1)) :
    shiftHom g x (x i) = cutFamily x i := by
  have := R.three_le
  rcases eq_or_ne i 0 with rfl | h0
  · have h13 : Commute (x 3) (x 1) := R.commute (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega)
    have h35 : Commute (x 5) (x 3) := R.commute (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hm : shiftMover x = x 2 * x 1 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4) := by
      rw [shiftMover, skipMover, mul_assoc (x 2) (x 3), h13.eq, mul_assoc (x 4) (x 5), h35.eq]
      group
    simp only [shiftHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, R.upWord_sq_conj_zero]
    simp [cutFamily, lanternWord, hm, mul_assoc]
  · show upWord g x * upWord g x * x i * (upWord g x * upWord g x)⁻¹ = _
    calc _ = upWord g x * (upWord g x * x i * (upWord g x)⁻¹) * (upWord g x)⁻¹ := by group
      _ = upWord g x * x (i + 1) * (upWord g x)⁻¹ := by
        rw [R.upWord_conj (i := i) (by omega) (by omega)]
      _ = x (i + 1 + 1) := R.upWord_conj (i := i + 1) (by omega) (by omega)
      _ = cutFamily x i := by simp [cutFamily, h0]

/-- The braid relations of the cut family. -/
theorem cutFamily_braid {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * (g - 1)) :
    cutFamily x i * cutFamily x (i + 1) * cutFamily x i =
      cutFamily x (i + 1) * cutFamily x i * cutFamily x (i + 1) := by
  simp only [← R.shiftHom_apply (show i ≤ 2 * (g - 1) by omega), ← R.shiftHom_apply hi',
    ← map_mul, R.braid i hi (by omega)]

/-- The commutations of the cut family. -/
theorem cutFamily_comm {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j) (hj : j ≤ 2 * (g - 1)) :
    Commute (cutFamily x i) (cutFamily x j) := by
  rw [← R.shiftHom_apply (show i ≤ 2 * (g - 1) by omega), ← R.shiftHom_apply hj]
  exact (R.comm i j hi hij (by omega)).map _

/-- The lantern twist braids with the fourth member of the cut family. -/
theorem cutFamily_braid_zero :
    cutFamily x 0 * cutFamily x 4 * cutFamily x 0 =
      cutFamily x 4 * cutFamily x 0 * cutFamily x 4 := by
  have := R.three_le
  simp only [← R.shiftHom_apply (show (0 : ℕ) ≤ 2 * (g - 1) by omega),
    ← R.shiftHom_apply (show (4 : ℕ) ≤ 2 * (g - 1) by omega), ← map_mul, R.braid_zero]

/-- The lantern twist commutes with the other members of the cut family. -/
theorem cutFamily_comm_zero {i : ℕ} (hi : 1 ≤ i) (hi4 : i ≠ 4) (hig : i ≤ 2 * (g - 1)) :
    Commute (cutFamily x 0) (cutFamily x i) := by
  rw [← R.shiftHom_apply (Nat.zero_le _), ← R.shiftHom_apply hig]
  exact (R.comm_zero i hi hi4 (by omega)).map _

/-- The three-chain relation of the cut family. -/
theorem cutFamily_chain :
    (cutFamily x 1 * cutFamily x 2 * cutFamily x 3) ^ 4 =
      cutFamily x 0 * otherWord (cutFamily x) := by
  have := R.three_le
  have e : ∀ i ≤ 4, shiftHom g x (x i) = cutFamily x i := fun i hi =>
    R.shiftHom_apply (by omega)
  simpa [map_mul, map_pow, map_otherWord, otherWord, otherMover, e] using
    congrArg (shiftHom g x) R.chain

/-- The lantern relation of the cut family. -/
theorem cutFamily_lantern (hg : 4 ≤ g) :
    cutFamily x 0 * lanternWord (cutFamily x) 1 * lanternWord (cutFamily x) 0 =
      cutFamily x 1 * cutFamily x 3 * cutFamily x 5 * lanternWord (cutFamily x) 2 := by
  have e : ∀ i ≤ 6, shiftHom g x (x i) = cutFamily x i := fun i hi =>
    R.shiftHom_apply (by omega)
  simpa [map_mul, map_lanternWord, lanternWord, skipMover, shiftMover, widenMover, e] using
    congrArg (shiftHom g x) R.lantern

end Relations

end Surface.Wajnryb
