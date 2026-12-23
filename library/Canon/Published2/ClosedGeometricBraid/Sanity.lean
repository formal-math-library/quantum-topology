/-
Tests of the conjugacy class of a closed braid.
-/
import Canon.Braid.ExponentSum
import Canon.Lemmas.Links2.ClosedGeometricBraid.Axis
import Canon.Published2.ClosedGeometricBraid

/-!
# Tests of the conjugacy class of a closed braid

* Straight strands are in the class of the trivial braid.
* The points `w` with `w ^ 2 = z` form a closed braid in the conjugacy class of the generator, and
  not in that of its inverse.
* The closed braid of a word is in the conjugacy class of the word, and the braids of a closed braid
  form one conjugacy class.
* In `ℝ³` a closed braid becomes a closed braid about the vertical axis, which represents the same
  braids.
-/

namespace Published2.ClosedGeometricBraidSanity

open Braid ClosedGeometricBraid Function
open scoped Manifold

variable {n : ℕ}

/-- Straight strands are in the conjugacy class of the trivial braid. -/
theorem represents_const : Represents (fun (a : Fin n) _ => ((a : ℕ) : ℂ) + 1) 1 := by
  obtain ⟨e, he, -⟩ := exists_isHalfTwistIso n
  refine ⟨e, ContinuousMap.const _ (planeBase n), he, ?_, fun θ => ⟨(orderedBase n).2, rfl⟩⟩
  rw [map_one]
  exact (FundamentalGroup.representsLoop_const_iff _).2 ⟨Joined.refl _, rfl⟩

/-- The points `w` with `w ^ 2 = z` form a closed braid in the conjugacy class of the generator. -/
theorem represents_squareRoot :
    Represents (fun (a : Fin 2) θ => (if a = 0 then -1 else 1) * Complex.exp (θ / 2 * Complex.I))
      (BraidGroup.σ 0) := by
  obtain ⟨e, he, -⟩ := exists_isHalfTwistIso 2
  obtain ⟨γ, hr, hγ⟩ := exists_squareRoot_curve
  exact ⟨e, γ, he, by rwa [he 0], hγ⟩

/-- The closed braid of the square roots is not in the conjugacy class of the inverse of the
generator. -/
theorem not_represents_squareRoot_inv :
    ¬ Represents (fun (a : Fin 2) θ => (if a = 0 then -1 else 1) * Complex.exp (θ / 2 * Complex.I))
      (BraidGroup.σ 0)⁻¹ := by
  rw [represents_squareRoot.iff_isConj]
  intro h
  have h1 := isConj_iff_eq.1 ((BraidGroup.exponentSum 2).map_isConj h)
  rw [map_inv, BraidGroup.exponentSum, BraidGroup.lift_σ] at h1
  exact absurd h1 (by decide)

/-- A point that moves away at constant speed does not come back, so it has no braid. -/
theorem not_represents_open (β : BraidGroup 1) : ¬ Represents (fun _ θ => (θ : ℂ)) β := by
  rintro ⟨-, γ, -, -, hγ⟩
  obtain ⟨_, h0⟩ := hγ 0
  obtain ⟨_, h1⟩ := hγ (2 * Real.pi)
  rw [Circle.exp_two_pi, ← Circle.exp_zero] at h1
  obtain ⟨_, h⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1 (h0.symm.trans h1)
  simpa using congrFun h 0

/-- Every closed braid has a braid, and its braids are the conjugates of one of them. -/
theorem exists_represents_iff_isConj (B : Published3.ClosedBraid n) :
    ∃ β, ∀ β' : BraidGroup n, Represents B.strand β' ↔ IsConj β β' := by
  obtain ⟨-, w, -, -, hw⟩ := exists_word B
  exact ⟨_, fun β' => hw.iff_isConj⟩

/-- **The closed braid of a word**: the strands of the geometric braid of the word, drawn once
around, with the height `z` and the distance `r` from the axis.  It is in the conjugacy class of the
word. -/
theorem represents_word (w : List (Fin (n - 1) × Bool)) :
    Represents (fun a θ => ((ClosedBraid.strandPos w a θ).2 : ℂ) +
      Real.log (ClosedBraid.strandPos w a θ).1 * Complex.I) (BraidGroup.mk n (FreeGroup.mk w)) :=
  represents_strandPos w

/-- **Closed braids about an axis.**  The solid torus is the complement of the vertical axis of
`ℝ³`: the point over the angle `θ` with the coordinate `x + i y` is at the height `x` and the
distance `exp y` from the axis. The closed braid becomes a link that is a closed braid about the
axis and represents the same braids. -/
theorem represents_iff_of_axis {m : ℕ} (B : Published3.ClosedBraid n)
    {f : Fin m → Fin n} (hf : ∀ k, ∃! c, B.perm.SameCycle (f c) k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ c t, L c t = ClosedBraid.cyl
      (Real.exp (B.strand (f c) (minimalPeriod B.perm (f c) * t)).im,
        (B.strand (f c) (minimalPeriod B.perm (f c) * t)).re) (minimalPeriod B.perm (f c) * t))
    {β : BraidGroup n} : Represents B.strand β ↔ L.RepresentsBraid β :=
  represents_iff_representsBraid B hf hL

end Published2.ClosedGeometricBraidSanity
