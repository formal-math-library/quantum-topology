import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist

/-!
# Exchanging the loop round a hole with the loop across it

The loop round a hole and the loop across it meet once, so a product of the twists along them
carries the first to the second: the inverse twist along the loop across, then the twist along the
loop round, sends `x k` to the inverse of `s k`.

## Main results

* `Canon.StandardSurface.exists_diffeomorph_exchange`.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- A diffeomorphism that is the identity near the base point sends the loop round the `k`-th hole
to the inverse of the loop across it. -/
theorem exists_diffeomorph_exchange (hk : k < g) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g),
      ⇑φ =ᶠ[𝓝 (base g)] id ∧ loopAction φ hb ((loops g).x k) = ((loops g).s k)⁻¹ := by
  let A := arcTwist g true hk (-1)
  have hA : A (base g) = base g := arcTwist_base hk (-1)
  obtain ⟨B, hB, hBe, hact⟩ := exists_diffeomorph_twist (g := g) (τ := .handle k) hk
  refine ⟨A.trans B, by simp [hA, hB], ?_, ?_⟩
  · filter_upwards [arcTwist_eventuallyEq_id (s := true) hk (-1), hBe] with p h₁ h₂
    show B (A p) = p
    rw [show A p = p from h₁]
    exact h₂
  · rw [loopAction_trans A B hA hB, (loopAction_arcTwist_front hk (-1) hk).1, map_mul, map_mul,
      if_neg (lt_irrefl k), if_pos le_rfl, map_one, one_mul, map_zpow, (hact k hk).1, (hact k hk).2]
    simp only [Twist.self, Twist.act, Twist.center, if_true]
    group

end Canon.StandardSurface

end
