import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatTwistWord
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.PlaneLoops
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Triangle

/-!
# The curve of a twist word

The image of the loop about `(-1, -1)` and `(1, -1)` under the twist word of a continued fraction
is a curve of the four-punctured plane, whose skein is that of the base curve after the twists
of the word.

## Main results

* `Canon.PlatModel.exists_wordCurve`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon.Skein.FourPuncturedSphere
    (markedPlane twistHom twistMap centre pairLoop wordMap bandTwist
  twistHom_skein_of_range contMDiff_twistMap twistMap_twistMap twistMap_zero)

namespace Canon.PlatModel

lemma centre_ite (h : Bool) : centre (if h then 0 else 1) = bandCentre h := by
  cases h <;> simp [bandCentre, centre]

/-- The circle of radius `8 / 5` about `(0, -1)`. -/
def baseCircle (t : ℝ) : ℝ × ℝ := (8 / 5 * cos (2 * π * t), -1 + 8 / 5 * sin (2 * π * t))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The base loop after the twists of a word is a curve of the marked plane over the image of the
circle under the word. -/
lemma exists_markedWordCurve : ∀ (h : Bool) (l : List ℤ),
    ∃ γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane,
      (range fun t => (γ t : ℝ × ℝ)) = (range fun t => twistWord h l (baseCircle t)) ∧
      wordMap (bandTwist R A) h l
          (if wordBase h l then (pairLoop 0).skein _ R A else (pairLoop 1).skein _ R A) =
        γ.skein _ R A
  | true, [] => ⟨pairLoop 0, congrArg range (funext fun t => by
      show Skein.FourPuncturedSphere.ellipsePoint (centre 0) (8 / 5, 0) (0, 8 / 5) t = baseCircle t
      simp [Skein.FourPuncturedSphere.ellipsePoint, centre, baseCircle, mul_comm]), rfl⟩
  | false, [] => by
    refine ⟨pairLoop 1, ?_, rfl⟩
    have e : ∀ t, twistWord false [] (baseCircle t) =
        Skein.FourPuncturedSphere.ellipsePoint (centre 1) (8 / 5, 0) (0, 8 / 5) (t + 1 / 4) := by
      intro t
      show quarterTurn (baseCircle t) = _
      rw [quarterTurn_apply]
      simp only [Skein.FourPuncturedSphere.ellipsePoint, centre, baseCircle,
        show 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 by ring, cos_add_pi_div_two,
        sin_add_pi_div_two]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    refine (Surjective.range_comp (f := fun t : ℝ => t + 1 / 4)
      (fun t => ⟨t - 1 / 4, sub_add_cancel t (1 / 4)⟩)
      fun t => (pairLoop 1 t : ℝ × ℝ)).symm.trans (congrArg range (funext fun t => ?_))
    exact (e t).symm
  | h, a :: l => by
    obtain ⟨γ, hγ, he⟩ := exists_markedWordCurve (!h) l
    set v : Fin 2 := if h then 0 else 1
    set k := bandPower h a
    obtain ⟨γ', hγ'⟩ := SimpleClosedCurve.exists_image (contMDiff_twistMap v k)
      (contMDiff_twistMap v (-k))
      (fun p => by rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]) γ
    refine ⟨γ', ?_, ?_⟩
    · have e : (fun t => (γ' t : ℝ × ℝ)) = planeTwist (bandCentre h) k ∘ fun t => (γ t : ℝ × ℝ) :=
        funext fun t => by rw [hγ', comp_apply, ← centre_ite]; rfl
      rw [e, range_comp, hγ, ← range_comp]
      rfl
    · show twistHom R A v k (wordMap _ (!h) l _) = _
      rw [show wordBase h (a :: l) = wordBase (!h) l from rfl, he]
      refine twistHom_skein_of_range ?_
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => (hγ' t).symm)

/-- **The curve of a twist word.** Some curve of the four-punctured plane lies over the image of
the circle under a twist word and has the skein of the base loop after the twists of the word. -/
theorem exists_wordCurve (h : Bool) (l : List ℤ) :
    ∃ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane,
      (range fun t => (δ t : ℝ × ℝ)) = (range fun t => twistWord h l
        (8 / 5 * cos (2 * π * t), -1 + 8 / 5 * sin (2 * π * t))) ∧
      inclusionHom R A (wordMap (bandTwist R A) h l
          (if wordBase h l then (pairLoop 0).skein _ R A else (pairLoop 1).skein _ R A)) =
        δ.skein planarOrientation R A := by
  obtain ⟨γ, hγ, he⟩ := exists_markedWordCurve R A h l
  have hγ' := isPlaneLoop_coe γ
  refine ⟨(⟨hγ'.smooth, fun t => markedPlane_le (hγ'.mem t), hγ'.periodic, hγ'.injective,
    hγ'.immersion⟩ : IsPlaneLoop fourPuncturedPlane fun t => (γ t : ℝ × ℝ)).curve, hγ, ?_⟩
  rw [he]
  exact inclusionHom_skein γ _ rfl

end Canon.PlatModel

end
