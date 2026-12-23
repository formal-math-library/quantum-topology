import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist

/-!
# Words of twists in the single handles of the standard surface

On each handle the twist along the curve across the hole and the twist in the other sense along
the circle about it compose to a map that is hyperbolic on the homology of the handle once enough
turns are taken. The product over the handles fixes the base point and is the identity near it and
away from the handles.

## Main definitions

* `Canon.StandardSurface.handleTwists`: the two twists in one handle;
* `Canon.StandardSurface.handleWord`: the product over the first handles.

## Main results

* `Canon.StandardSurface.handleWord_eventuallyEq_id`: the product is the identity near the base
  point, so preserves orientations.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The inverse twist by `n` turns across the `j`-th hole on the negative side, followed by the
twist by `n` turns about that hole. -/
def handleTwists {j : ℕ} (hj : j < g) (n : ℤ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (arcTwist g false hj (-n)).trans (twist g j.lt_succ_self hj n)

variable (g) in
/-- The twists in the first `l` handles, by `2 * k j` turns in the `j`-th. -/
def handleWord (k : ℕ → ℤ) : ℕ → (Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
  | 0 => Diffeomorph.refl (𝓡 2) (Surface g) ∞
  | l + 1 => if h : l < g then (handleWord k l).trans (handleTwists g h (2 * k l))
      else handleWord k l

/-- The twists in a handle fix the base point. -/
theorem handleTwists_base {j : ℕ} (hj : j < g) (n : ℤ) :
    handleTwists g hj n (base g) = base g := by
  simp [handleTwists, arcTwist_base, twist_base]

/-- The twists in a handle are the identity near the base point. -/
theorem handleTwists_eventuallyEq_id {j : ℕ} (hj : j < g) (n : ℤ) :
    ⇑(handleTwists g hj n) =ᶠ[𝓝 (base g)] id := by
  filter_upwards [arcTwist_eventuallyEq_id (s := false) hj (-n),
    twist_eventuallyEq_id j.lt_succ_self hj n] with p hp hp'
  simp_all [handleTwists]

/-- The twists in the handles fix the base point. -/
theorem handleWord_base (k : ℕ → ℤ) (l : ℕ) : handleWord g k l (base g) = base g := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [handleWord]
    split_ifs with h
    · simp [ih, handleTwists_base]
    · exact ih

/-- The twists in the handles are the identity near the base point. -/
theorem handleWord_eventuallyEq_id (k : ℕ → ℤ) (l : ℕ) :
    ⇑(handleWord g k l) =ᶠ[𝓝 (base g)] id := by
  induction l with
  | zero => exact .rfl
  | succ l ih =>
    rw [handleWord]
    split_ifs with h
    · filter_upwards [ih, handleTwists_eventuallyEq_id h (2 * k l)] with p hp hp'
      simp_all
    · exact ih

/-- The twists in the handles preserve orientations. -/
theorem isOrientationPreserving_handleWord (o : ManifoldOrientation (𝓡 2) (Surface g))
    (k : ℕ → ℤ) (l : ℕ) : IsOrientationPreserving o o (handleWord g k l) :=
  isOrientationPreserving_of_eventuallyEq_id o _ (handleWord_eventuallyEq_id k l)

end Canon.StandardSurface

end
