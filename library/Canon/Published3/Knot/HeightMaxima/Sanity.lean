/-
Tests of the number of maxima of the height on a knot.
-/
import Canon.Published3.Knot.HeightMaxima
import Canon.Published3.Knot.MorseMaxima
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.TrefoilBridge
import Canon.Lemmas.Links3.Knot.HeightMaximaSet

/-!
# Tests of `Published3.numHeightMaxima`

* Values: one maximum on the vertical circle, two on the trefoil turned by a quarter turn,
  infinitely many on the horizontal circle.
* On a Morse knot the number is finite and positive, and it is half the number of critical points
  met on one turn.
* The bridge number is the least number of maxima of the Morse knots of an isotopy class.
* Reversing or reflecting a Morse knot does not change the number.
* It is the number of the maxima of the set of points of the knot.
-/

namespace Published3

namespace HeightMaximaSanity

open scoped Manifold

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Value. The vertical circle `(cos t, 0, sin t)`, the round unknot turned by a quarter turn, has
one maximum. -/
theorem numHeightMaxima_verticalCircle :
    numHeightMaxima (Knot.unknot.mapEquiv (Knot.rotX (Real.pi / 2))) = 1 := by
  rw [numHeightMaxima, Knot.heightMaxima_rotX_unknot, Set.encard_singleton]

/-- Value. The trefoil `((2 + cos 3t) cos 2t, -sin 3t, (2 + cos 3t) sin 2t)` has two maxima. -/
theorem numHeightMaxima_trefoil :
    numHeightMaxima (Knot.leftTrefoil.mapEquiv (Knot.rotX (Real.pi / 2))) = 2 :=
  Knot.TrefoilHeight.encard_heightMaxima_mapEquiv_rotX Knot.leftTrefoil_apply_one

/-- Value. Every point of the horizontal round unknot is a maximum, so there are infinitely many. -/
theorem numHeightMaxima_horizontalCircle : numHeightMaxima Knot.unknot = ⊤ := by
  have h : ∀ t, IsLocalMax (Knot.unknot.height 0) t := fun t =>
    Filter.Eventually.of_forall fun _ => le_rfl
  rw [numHeightMaxima, Set.encard_eq_top_iff]
  refine Set.infinite_of_injOn_mapsTo (s := Set.Ico 0 (2 * Real.pi)) (f := Knot.unknot 0) ?_
    (fun t _ => ⟨t, rfl, h t⟩) (Set.Ico_infinite Real.two_pi_pos)
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := (Knot.unknot.injective' 0 0 s t hst).2
  have h1 : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
  have h2 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  simpa [h2, sub_eq_zero] using hk

/-- Property. A Morse knot has finitely many maxima. -/
theorem numHeightMaxima_lt_top (hK : K.IsMorse) : numHeightMaxima K < ⊤ :=
  (Knot.finite_heightMaxima K hK).encard_lt_top

/-- Property. Every knot has a maximum. -/
theorem one_le_numHeightMaxima : 1 ≤ numHeightMaxima K :=
  Set.one_le_encard_iff_nonempty.2 (Knot.heightMaxima_nonempty K)

/-- Link. A Morse knot with `n` maxima, in the sense of `IsMorseWithMaxima`, is a Morse knot on
which the height has the number `n` of maxima. -/
theorem isMorseWithMaxima_iff (n : ℕ) :
    IsMorseWithMaxima K n ↔ K.IsMorse ∧ numHeightMaxima K = n :=
  Iff.rfl

/-- Property. On one turn of a Morse knot there are twice as many critical points as maxima. -/
theorem encard_critical (hK : K.IsMorse) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (K.height 0) t = 0}.encard = 2 * numHeightMaxima K :=
  Knot.encard_critical_eq_two_mul_encard_heightMaxima hK

/-- Property. No Morse knot isotopic to `K` has fewer maxima than the bridge number of `K`. -/
theorem bridgeNumber_le (h : K.IsotopicB K') (hK' : K'.IsMorse) :
    Knot.bridgeNumber K ≤ numHeightMaxima K' := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (numHeightMaxima_lt_top hK').ne
  rw [← hn]
  exact_mod_cast Knot.bridgeNumber_le_of_isMorse h hK' hn.symm

/-- Property. Some Morse knot isotopic to `K` has exactly as many maxima as the bridge number. -/
theorem exists_eq_bridgeNumber (K) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ numHeightMaxima K' = Knot.bridgeNumber K :=
  Knot.exists_isMorse_encard_eq_bridgeNumber K

/-- Property. A knot and its reverse have the same number of maxima. -/
theorem numHeightMaxima_reverse : numHeightMaxima K.reverse = numHeightMaxima K := by
  rw [numHeightMaxima, Knot.heightMaxima_reverse, numHeightMaxima]

/-- Property. A Morse knot and its mirror image have the same number of maxima. -/
theorem numHeightMaxima_mirror (hK : K.IsMorse) : numHeightMaxima K.mirror = numHeightMaxima K :=
  Knot.encard_heightMaxima_mirror hK

/-- It is the number of the maxima of the set of points of the knot. -/
theorem numHeightMaxima_eq_encard :
    numHeightMaxima K = (Published2.HeightMaxima.maxima K.carrier).encard :=
  numHeightMaxima_eq_encard_maxima K

end HeightMaximaSanity

end Published3
