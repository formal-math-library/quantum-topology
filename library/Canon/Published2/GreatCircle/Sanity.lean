/-
Tests for the twists about the unknotted great circle.
-/
import Canon.Published2.GreatCircle

/-!
# Tests for the unknotted great circle

The twists about the great circle form a group, keep the distance from the circle, and carry a
longitude of the complementary solid torus to a curve that winds around its core.
-/

namespace Published2.GreatCircle.Sanity

open Metric

/-- In complex coordinates the twist is `(z, w) ↦ (z (w / |w|) ^ k, w)`. -/
theorem rolfsenTwist_apply (k : ℤ)
    (x : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0}) :
    (⟨(rolfsenTwist k x).1.1 0, (rolfsenTwist k x).1.1 1⟩ : ℂ) =
        ⟨x.1.1 0, x.1.1 1⟩ * (⟨x.1.1 2, x.1.1 3⟩ / ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖) ^ k ∧
      (⟨(rolfsenTwist k x).1.1 2, (rolfsenTwist k x).1.1 3⟩ : ℂ) = ⟨x.1.1 2, x.1.1 3⟩ := by
  have h : (rolfsenTwist k x).1.1 = _ := fullTwist_eq k x.2
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The twists form a group: the `k`-fold twist followed by the `l`-fold twist is the `k + l`-fold
twist. -/
theorem rolfsenTwist_trans (k l : ℤ) :
    (rolfsenTwist k).trans (rolfsenTwist l) = rolfsenTwist (k + l) :=
  Homeomorph.ext fun x => Subtype.ext (Subtype.ext (by
    rw [add_comm]
    exact Kirby.fullTwist_fullTwist l k x.1.1))

/-- The `k`-fold twist carries the longitude `(r, s e^{iθ})` of the complementary solid torus to the
curve `(r e^{ikθ}, s e^{iθ})`, which winds `k` times around the core. -/
theorem rolfsenTwist_longitude (k : ℤ) {r s : ℝ} (hs : 0 < s) (θ : ℝ)
    (h : !₂[r, 0, s * Real.cos θ, s * Real.sin θ] ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h' : (⟨s * Real.cos θ, s * Real.sin θ⟩ : ℂ) ≠ 0) :
    (rolfsenTwist k ⟨⟨!₂[r, 0, s * Real.cos θ, s * Real.sin θ], h⟩, h'⟩).1.1 =
      !₂[r * Real.cos (k * θ), r * Real.sin (k * θ), s * Real.cos θ, s * Real.sin θ] := by
  have h1 := Kirby.fullTwist_torusPoint k r hs 0 θ
  simp only [Knot.torusPoint, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add] at h1
  exact h1

/-- A single full twist is not the identity. -/
theorem rolfsenTwist_one_ne : rolfsenTwist 1 ≠ Homeomorph.refl _ := fun h => by
  have hx : !₂[(3 / 5 : ℝ), 0, 4 / 5 * Real.cos Real.pi, 4 / 5 * Real.sin Real.pi] ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [Matrix.cons_val, Real.cos_pi, Real.sin_pi]
    norm_num
  have h0 : (⟨4 / 5 * Real.cos Real.pi, 4 / 5 * Real.sin Real.pi⟩ : ℂ) ≠ 0 := by
    simp [Complex.ext_iff]
  have h1 := rolfsenTwist_longitude 1 (by norm_num) Real.pi hx h0
  rw [h] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h1
  norm_num at h2

end Published2.GreatCircle.Sanity
