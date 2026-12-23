/-
The expansion of a q-Pochhammer sum from a passed box certificate at its saddle.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Check
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate

/-!
# The expansion from a box certificate

A certificate that passes its test and whose boxes hold the critical point gives the expansion of
the sum at that point.

## Main definitions

* `BoxCertificate.holdsSaddle`: the test of the boxes.

## Main results

* `BoxCertificate.re_mem_of_holdsSaddle`, `BoxCertificate.im_mem_of_holdsSaddle`
* `BoxCertificate.exists_hasExpansion_saddle`
-/

noncomputable section

open Complex

namespace VolumeConjecture.Expansion.BoxCertificate

variable {n : ℕ} {C : BoxCertificate n} {D : DilogData n} {S : SaddleData n} {u : ℂ}

/-- The boxes of the certificate contain the bounds of the saddle data. -/
def holdsSaddle (C : BoxCertificate n) (S : SaddleData n) : Bool :=
  (List.finRange n).all fun k =>
    decide ((C.saddleRe.range k).1 ≤ S.shift k * 2 ^ (argPrecision + 1) +
        (S.root.fracBall (S.expFrac k)).argInterval.1) &&
      decide (S.shift k * 2 ^ (argPrecision + 1) +
        (S.root.fracBall (S.expFrac k)).argInterval.2 ≤ (C.saddleRe.range k).2) &&
      S.checkIm k (C.saddleIm.range k)

/-- The real parts of the saddle lie in their box. -/
theorem re_mem_of_holdsSaddle (hS : S.check D = true) (hbox : C.holdsSaddle S = true)
    (hu : S.root.IsRoot u) : C.saddleRe.Mem (2 ^ 17) fun k => (S.point u k).re := fun k => by
  simp only [holdsSaddle, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbox
  obtain ⟨h1, h2⟩ := SaddleData.re_point_mem hu hS k
  obtain ⟨⟨b1, b2⟩, -⟩ := hbox k (List.mem_finRange k)
  exact ⟨((Int.cast_le (R := ℝ)).2 b1).trans ((div_le_iff₀ (by positivity)).1 h1),
    ((le_div_iff₀ (by positivity)).1 h2).trans ((Int.cast_le (R := ℝ)).2 b2)⟩

/-- The imaginary parts of the saddle lie in their box. -/
theorem im_mem_of_holdsSaddle (hbox : C.holdsSaddle S = true) (hu : S.root.IsRoot u) :
    C.saddleIm.Mem (2 ^ 20) fun k => (S.point u k).im := fun k => by
  simp only [holdsSaddle, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbox
  obtain ⟨h1, h2⟩ := SaddleData.im_point_mem hu (hbox k (List.mem_finRange k)).2
  exact ⟨(div_le_iff₀ (by positivity)).1 h1, (le_div_iff₀ (by positivity)).1 h2⟩

/-- **The expansion at a certified saddle.** -/
theorem exists_hasExpansion_saddle (h : C.check D = true) (hS : S.check D = true)
    (hbox : C.holdsSaddle S = true) (hu : S.root.IsRoot u) (hσ : D.signSum + n = 3) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ => (∑ k ∈ D.indices N, D.summand N k) /
      (exp (N * D.rate (S.point u)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a := by
  have e : complexPoint (fun k => (S.point u k).re) (fun k => (S.point u k).im) = S.point u := by
    funext k
    simp [re_add_im]
  obtain ⟨a, ha, hexp⟩ := D.exists_hasExpansion (saddleBounds h (re_mem_of_holdsSaddle hS hbox hu)
    (im_mem_of_holdsSaddle hbox hu) (SaddleData.gradient_eq_zero hu hS)) hσ
  exact ⟨a, ha, by rwa [e] at hexp⟩

end VolumeConjecture.Expansion.BoxCertificate

end
