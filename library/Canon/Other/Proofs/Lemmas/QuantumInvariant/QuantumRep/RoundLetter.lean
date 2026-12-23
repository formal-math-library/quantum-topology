import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.LetterTransport
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCircle
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LetterBand

/-!
# The circle round the first hole off the base point

The inner circle round the first hole has the class of the middle one in the skeins of the surface
without its base point; a polynomial in a conjugate is the conjugate of the polynomial.

## Main results

* `Canon.QuantumRep.exists_mk_flatLift_holeCircle`
-/

noncomputable section

open Set
open Polynomial (aeval)
open scoped Manifold ContDiff Polynomial

namespace Canon

/-- A polynomial of a conjugate is the conjugate of the polynomial. -/
theorem aeval_units_conj {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (u : Bˣ) (x : B)
    (P : R[X]) : aeval (↑u * x * ↑u⁻¹) P = ↑u * aeval x P * ↑u⁻¹ := by
  induction P using Polynomial.induction_on' with
  | add f f' hf hf' => simp only [map_add, hf, hf', mul_add, add_mul]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Units.conj_pow]
    simp only [← mul_assoc, Algebra.commutes r (u : B)]

namespace QuantumRep

open StandardSurface HandlebodyProfile RegularFunction

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- A curve off the base point on the inner circle round the first hole has the class of one on
the middle circle. -/
theorem exists_mk_flatLift_holeCircle (hg : 0 < g)
    (c' : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g))))
    (hc' : Subtype.val '' c'.range = range fun t => holeRing g 0 (t, -(1 / 2))) :
    ∃ c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g))),
      Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range ∧
        SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift =
          SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c'.flatLift := by
  have hr := isAnnularBand_holeRing (k := 0) hg
  have hrU : ∀ q, holeRing g 0 q ∈ puncturedOpens ({base g} : Finset (Surface g)) := fun q => by
    suffices holeRing g 0 q ≠ base g by simpa [puncturedOpens] using this
    intro h
    have h2 := congrArg (fun x => incl x 2) h
    simp [incl_holeRing hg] at h2
    exact (Real.sqrt_pos.2 (profile_ringPlane_pos (k := 0) hg q)).ne' h2
  set e : ℝ × ℝ → puncturedOpens ({base g} : Finset (Surface g)) :=
    fun q => ⟨holeRing g 0 q, hrU q⟩
  have he : IsAnnularBand (𝓡 2) e := hr.codRestrict fun _ => rfl
  refine ⟨he.parallel 0, ?_, SkeinAlgebra.mk_eq_of_isIsotopic _ R A
    (.trans _ _ _ (he.isIsotopic_flatLift_parallel 0 (-(1 / 2)))
      (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_))⟩
  · rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    refine congrArg range (funext fun t => isEmbedding_incl.injective ?_)
    show incl (holeRing g 0 (t, 0)) = incl (rangeCurve g zero_lt_one hg t)
    rw [incl_rangeCurve, incl_holeRing hg]
    have : rangePlane 0 1 t = ringPlane 0 (t, 0) := by
      norm_num [rangePlane, ringPlane, middleRadius, ringRadius, innerRadius, outerRadius,
        centreBetween, holeAbscissa]
    rw [rangePoint, this]
  · refine Subtype.val_injective.image_injective ?_
    rw [hc', SimpleClosedCurve.range, ← range_comp]
    rfl

end QuantumRep

end Canon

end
