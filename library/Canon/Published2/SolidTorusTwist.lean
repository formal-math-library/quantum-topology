/-
The twists of the solid torus along its meridian disc.
-/
import Canon.Lemmas.Torus.Automorphism

/-!
# Twists of the solid torus

A solid torus is cut open along a meridian disc, one side of the cut is turned `k` full times and
the two sides are glued together again.  The resulting map of the solid torus turns the disc over
the point `w` of the circle by `k` times the angle of `w`.  On the boundary torus it keeps the
meridian and adds `k` meridians to the longitude, so it changes the framing of the core by `k`.

## Main definitions

* `Published2.SolidTorusTwist.openTwist k`: the twist of the open solid torus `S¹ × ℂ`, as a
  diffeomorphism.
* `Published2.SolidTorusTwist.twist k`: the twist of the solid torus `S¹ × D²`, as a
  homeomorphism.
-/

open scoped Manifold ContDiff

namespace Published2.SolidTorusTwist

/-- The map `(w, z) ↦ (w, wᵏ z)` of the open solid torus is smooth. -/
private theorem contMDiff_twist (k : ℤ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : Circle × ℂ => (p.1, ((p.1 ^ k : Circle) : ℂ) * p.2) := by
  have := finrank_real_complex_fact'
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun w : Circle => (w : ℂ) := contMDiff_coe_sphere (E := ℂ)
  have h' : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2 := contDiff_fst.mul contDiff_snd
  exact contMDiff_fst.prodMk (h'.contMDiff.comp
    ((h.comp ((Torus.contMDiff_circle_zpow k).comp contMDiff_fst)).prodMk_space contMDiff_snd))

/-- Multiplying by `wᵏ` and then by `w⁻ᵏ` changes nothing. -/
private theorem zpow_neg_mul_zpow_mul (k : ℤ) (w : Circle) (z : ℂ) :
    ((w ^ (-k) : Circle) : ℂ) * (((w ^ k : Circle) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
    one_mul]

/-- Multiplying by `wᵏ` keeps the unit disc. -/
private theorem zpow_mul_mem (k : ℤ) (w : Circle) (z : Metric.closedBall (0 : ℂ) 1) :
    ((w ^ k : Circle) : ℂ) * (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
  exact mem_closedBall_zero_iff.1 z.2

/-- The **`k`-fold twist of the open solid torus** `S¹ × ℂ`, the diffeomorphism
`(w, z) ↦ (w, wᵏ z)`: the plane over the point `w` of the circle is turned about its centre by
`k` times the angle of `w`.  The core `S¹ × {0}` is fixed, and the longitude `S¹ × {1}` goes to
the curve `w ↦ (w, wᵏ)`, which runs once along the core and `k` times around it.

See more: kegel-legendrian-knot-complement p.6
See more: purcell-hyperbolic-knot-theory p.141
Convention: the solid torus is `S¹ × ℂ`, circle first, the open solid torus with its planes in place of open discs; the twist with `k > 0` turns the planes counterclockwise as the circle is run counterclockwise. -/
noncomputable def openTwist (k : ℤ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, ((p.1 ^ k : Circle) : ℂ) * p.2)
  invFun p := (p.1, ((p.1 ^ (-k) : Circle) : ℂ) * p.2)
  left_inv p := Prod.ext rfl (zpow_neg_mul_zpow_mul k p.1 p.2)
  right_inv p := Prod.ext rfl (by simpa using zpow_neg_mul_zpow_mul (-k) p.1 p.2)
  contMDiff_toFun := contMDiff_twist k
  contMDiff_invFun := contMDiff_twist (-k)

/-- The **`k`-fold twist of the solid torus** `S¹ × D²`, the homeomorphism `(w, z) ↦ (w, wᵏ z)`:
the solid torus is cut along the disc `{1} × D²`, one side of the cut is turned `k` full times,
and the sides are glued together again.

See more: purcell-hyperbolic-knot-theory p.141
See more: kegel-legendrian-knot-complement p.6
Convention: the solid torus is `S¹ × D²`, `D²` the closed unit disc of `ℂ`; the turning is spread evenly over the circle; the twist with `k > 0` turns the discs counterclockwise as the circle is run counterclockwise. -/
noncomputable def twist (k : ℤ) :
    Circle × Metric.closedBall (0 : ℂ) 1 ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1 where
  toFun p := (p.1, ⟨((p.1 ^ k : Circle) : ℂ) * p.2, zpow_mul_mem k p.1 p.2⟩)
  invFun p := (p.1, ⟨((p.1 ^ (-k) : Circle) : ℂ) * p.2, zpow_mul_mem (-k) p.1 p.2⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (zpow_neg_mul_zpow_mul k p.1 p.2))
  right_inv p := Prod.ext rfl (Subtype.ext (by simpa using zpow_neg_mul_zpow_mul (-k) p.1 p.2))
  continuous_toFun := by fun_prop (disch := simp)
  continuous_invFun := by fun_prop (disch := simp)

end Published2.SolidTorusTwist
