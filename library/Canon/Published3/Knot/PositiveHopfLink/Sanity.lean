/-
Tests for the positive Hopf link.
-/
import Canon.Published3.Knot.PositiveHopfLink
import Canon.Knot.KeyChain
import Canon.Lemmas.SharedLemmasB.HopfKeyChain
import Canon.Lemmas.Knot.BingBorromean
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrivialLink

/-!
# Tests for `Published3.positiveHopfLink`

* Values: the two circles written out; their linking number is `1`, in `ℝ³` and in the 3-sphere.
* Agreement: it is the mirror image of the Hopf link `Knot.hopfLink`, whose linking number is `-1`;
  it is isotopic to the key chain with one key; in the 3-sphere it is isotopic to the link of the
  two circles `z₂ = 0` and `z₁ = 0` of the source.
* The choice of the circle that is turned round does not matter: every orientation of the Hopf
  link with linking number `1` is isotopic to it.
* Non-examples: it is neither isotopic to the Hopf link `Knot.hopfLink` nor a trivial link.
-/

namespace Published3

namespace PositiveHopfLinkSanity

open scoped Manifold
open Real

/-- Value. The two circles of the positive Hopf link. -/
theorem positiveHopfLink_apply (t : ℝ) :
    positiveHopfLink 0 t = !₂[cos t, sin t, 0] ∧
      positiveHopfLink 1 t = !₂[1 + cos t, 0, -sin t] := by
  constructor
  · change Knot.hopfCurve 0 t = _
    ext j
    fin_cases j <;> simp [Knot.hopfCurve]
  · change Knot.hopfCurve 1 (-t) = _
    ext j
    fin_cases j <;> simp [Knot.hopfCurve]

/-- Value. The linking number of the two circles is `1`, in either order. -/
theorem linkingNumber_positiveHopfLink :
    positiveHopfLink.linkingNumber 0 1 = 1 ∧ positiveHopfLink.linkingNumber 1 0 = 1 := by
  have h : positiveHopfLink.linkingNumber 0 1 = 1 := by
    rw [positiveHopfLink, Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
      Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]
  exact ⟨h, by rw [Knot.Link.linkingNumber_symm, h]⟩

/-- Value. The linking number is `1` in the 3-sphere too. -/
theorem sphereLinkingNumber_positiveHopfLink :
    positiveHopfLink.toSphere.sphereLinkingNumber 0 1 = 1 := by
  rw [Knot.Link.sphereLinkingNumber_toSphere, linkingNumber_positiveHopfLink.1]

/-- The circles are those of the Hopf link. -/
theorem carrier_positiveHopfLink : positiveHopfLink.carrier = Knot.hopfLink.carrier :=
  Knot.Link.carrier_reorient _ _

/-- The positive Hopf link is the mirror image of the Hopf link with linking number `-1`. -/
theorem positiveHopfLink_eq_mirror : positiveHopfLink = Knot.hopfLink.mirror := by
  ext i t j
  fin_cases i
  · change Knot.hopfCurve 0 t j = Knot.mirrorMap (Knot.hopfCurve 0 t) j
    rw [Knot.mirrorMap_apply]
    fin_cases j <;> simp [Knot.hopfCurve]
  · change Knot.hopfCurve 1 (-t) j = Knot.mirrorMap (Knot.hopfCurve 1 t) j
    rw [Knot.mirrorMap_apply]
    fin_cases j <;> simp [Knot.hopfCurve]

/-- The positive Hopf link is the key chain with one key. -/
theorem keyChain_one_isotopicB : (Knot.keyChain 1).IsotopicB positiveHopfLink :=
  SharedLemmasB.isotopicB_keyChain_reorient_hopfRound.trans
    (SharedLemmasB.isotopicB_hopfLink_hopfRound.symm.reorient _)

/-- The source's Hopf link is the union of the circles `z₂ = 0` and `z₁ = 0` of the 3-sphere.  With
the directions `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` these circles are the positive Hopf link. -/
theorem toSphere_positiveHopfLink_isotopicB :
    positiveHopfLink.toSphere.IsotopicB Kirby.complexHopf := by
  have h := Knot.BingBorromean.isotopic_toSphere_hopfLink.reorient ![false, true]
  rwa [Knot.Link.reorient_reorient_self] at h

/-- Whichever circles of the Hopf link are turned round, the result is the positive Hopf link up to
isotopy as soon as its linking number is `1`. -/
theorem reorient_hopfLink_isotopicB (ε : Fin 2 → Bool)
    (h : (Knot.hopfLink.reorient ε).linkingNumber 0 1 = 1) :
    (Knot.hopfLink.reorient ε).IsotopicB positiveHopfLink := by
  rw [Knot.Link.linkingNumber_reorient, Knot.Link.linkingNumber_hopfLink (by decide)] at h
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> simp only [h0, h1, cond_true, cond_false] at h
  · exact absurd h (by decide)
  · refine Knot.Link.IsotopicB.of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i
    exacts [h0, h1]
  · have e : ε = fun i => xor true (![false, true] i) := funext fun i => by
      fin_cases i
      exacts [h0, h1]
    rw [e, ← Knot.Link.reorient_reorient]
    exact Knot.hopfLink_isotopic_reverse.symm.reorient _
  · exact absurd h (by decide)

/-- Non-example. As a link with directed circles the positive Hopf link is not isotopic to the Hopf
link with linking number `-1`, nor to the trivial link with two components. -/
theorem not_positiveHopfLink_isotopicB :
    ¬ positiveHopfLink.IsotopicB Knot.hopfLink ∧
      ¬ positiveHopfLink.IsotopicB (Knot.trivialLink 2) := by
  constructor
  · intro h
    have e := h.linkingNumber_eq 0 1
    rw [linkingNumber_positiveHopfLink.1, Knot.Link.linkingNumber_hopfLink (by decide)] at e
    exact absurd e (by decide)
  · intro h
    have e := (h.trans (Knot.trivialLink_isotopic_unlink 2)).linkingNumber_eq 0 1
    rw [linkingNumber_positiveHopfLink.1, Knot.Link.linkingNumber_unlink] at e
    exact absurd e (by decide)

end PositiveHopfLinkSanity

end Published3
