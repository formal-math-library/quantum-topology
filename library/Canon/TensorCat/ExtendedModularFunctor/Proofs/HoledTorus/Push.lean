/-
The push of a hole once round the torus, and its isotopy to a map which carries seam to seam.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.BandTwists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Profiles

/-!
# The push of a hole

The quotient of the two twists of the torus moves the rows near the right hole once round and
keeps those near the left hole.  It is the first of a family of homeomorphisms which respect the
holes and move points along the rows; the last one carries the line `x = 1/2` to the line `x = 0`.

## Main definitions

* `StatementNotions.HoledTorus.push r`: the family.

## Main results

* `StatementNotions.HoledTorus.lowerTwist_trans_push`: the first one is the quotient of the twists.
* `StatementNotions.HoledTorus.isotopic_push`
-/

open Set Metric
open scoped unitInterval
open BordismB.ParametrizedSurface BordismPresentation.ModularFunctor

noncomputable section

namespace StatementNotions.HoledTorus

/-- The amount by which a point moves along its row at time `r`. -/
def pushGap (r : ℝ) (q : Manifold.FlatTorus 2) : ℝ :=
  r * ((1 - level (q 1)) * slide (q 0) - level (q 1) * slide (-q 0)) - level (q 1)

theorem continuous_pushGap : Continuous fun p : ℝ × Manifold.FlatTorus 2 => pushGap p.1 p.2 := by
  have h0 : Continuous fun p : ℝ × Manifold.FlatTorus 2 => p.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have h1 : Continuous fun p : ℝ × Manifold.FlatTorus 2 => level (p.2 1) :=
    continuous_level.comp ((continuous_apply 1).comp continuous_snd)
  exact (continuous_fst.mul (((continuous_const.sub h1).mul (continuous_slide.comp h0)).sub
    (h1.mul (continuous_slide.comp h0.neg)))).sub h1

/-- A convex combination of increasing functions is increasing. -/
theorem strictMono_mix {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono fun x => (1 - t) * f x + t * g x := fun x y h => by
  rcases ht.2.eq_or_lt with rfl | h1
  · simpa using hg h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hf h) (sub_pos.2 h1))
      (mul_le_mul_of_nonneg_left (hg h).le ht.1)

theorem strictMono_add_pushGap {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (b : AddCircle (1 : ℝ)) :
    StrictMono fun x : ℝ => x + pushGap r (coordPoint (x : AddCircle (1 : ℝ)) b) := by
  have h1 : StrictMono fun x : ℝ => x - 1 - slide (-(x : AddCircle (1 : ℝ))) := fun x y h => by
    have := strictMono_add_slide (neg_lt_neg h)
    simp only [AddCircle.coe_neg] at this
    linarith
  have h2 := strictMono_mix (f := fun x => x - level b) (fun x y h => sub_lt_sub_right h _)
    (strictMono_mix strictMono_add_slide h1 (level_mem b)) hr
  intro x y h
  have h3 := h2 h
  simp only [pushGap, coordPoint_zero, coordPoint_one]
  linarith

/-- The homeomorphism at time `r`. -/
def push (r : I) : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  rowHomeo (continuous_pushGap.comp (Continuous.prodMk_right (r : ℝ)))
    (strictMono_add_pushGap r.2)

theorem push_torusPoint (r : I) (ζ : ℂ) :
    push r (torusPoint ζ) = torusPoint (ζ + pushGap r (torusPoint ζ)) :=
  rowMap_torusPoint _ ζ

variable (u : Circle)

/-- The points of the holes move by an integer. -/
theorem pushGap_torusDisc (r : ℝ) (i : Unit ⊕ Unit) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    pushGap r (torusDisc (holes u) i z) = Sum.elim (fun _ => 0) (fun _ => -1) i := by
  obtain ⟨h1, h2⟩ := abs_re_le_and_abs_im_le u hz
  have hre : (centre i + centre i * Complex.I + u * z / 10 : ℂ).re =
      centre i + (u * z / 10 : ℂ).re := by simp
  have him : (centre i + centre i * Complex.I + u * z / 10 : ℂ).im =
      centre i + (u * z / 10 : ℂ).im := by simp
  rw [torusDisc_holes, torusPoint_eq_coordPoint, hre, him, pushGap, coordPoint_zero, coordPoint_one]
  generalize (u * z / 10 : ℂ).re = a at h1
  generalize (u * z / 10 : ℂ).im = b at h2
  rcases i with i | i
  · rw [level_eq_zero (by simpa [centre] using h2), slide_eq_zero (by simpa [centre] using h1)]
    simp
  · rw [level_eq_one (by simpa [centre] using h2), ← AddCircle.coe_neg,
      slide_eq_zero (x := -(centre (.inr i) + a)) (by
        rwa [show centre (.inr i) = 1 / 4 from rfl, neg_add_rev, neg_add_cancel_right, abs_neg])]
    simp

theorem push_torusDisc (r : I) (i : Unit ⊕ Unit) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    push r (torusDisc (holes u) i z) = torusDisc (holes u) i z := by
  have h := pushGap_torusDisc u r i hz
  rw [torusDisc_holes] at h ⊢
  rw [push_torusPoint, h, torusPoint_eq_iff]
  rcases i with i | i
  · exact ⟨⟨0, by simp⟩, 0, by simp⟩
  · exact ⟨⟨1, by simp⟩, 0, by simp⟩

/-- The homeomorphisms respect the holes. -/
theorem isDiscHomeo_push (r : I) :
    IsDiscHomeo (S := torus (holes u)) (T := torus (holes u)) (_root_.Equiv.refl _) (push r) := by
  have : ConnectedSpace (torus (holes u)).surface.carrier := connectedSpace_torus
  exact isDiscHomeo_of_disc (.inl ()) fun i z hz => push_torusDisc u r i hz

/-- The first and the last one are isotopic. -/
theorem isotopic_push : Isotopic (S := torus (holes u)) (T := torus (holes u))
    ⟨push 0, isDiscHomeo_push u 0⟩ ⟨push 1, isDiscHomeo_push u 1⟩ :=
  ⟨⟨fun p => push p.1 p.2, continuous_rowMap (d := fun r : I => pushGap r) (continuous_pushGap.comp
    (f := fun p : I × Manifold.FlatTorus 2 => ((p.1 : ℝ), p.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩,
    fun _ => rfl, fun _ => rfl, fun t => ⟨⟨push t, isDiscHomeo_push u t⟩, fun _ => rfl⟩⟩

/-- **The quotient of the two twists is the first push.** -/
theorem lowerTwist_trans_push : lowerTwist.trans (push 0) = upperTwist := by
  refine Homeomorph.ext fun q => ?_
  have h : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  show coordPoint (q 0 + (q 1 - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + (stepGap (1 / 10) (q 1 -
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) : AddCircle (1 : ℝ))) + (pushGap 0 (coordPoint _ (q 1 -
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))) :
        AddCircle (1 : ℝ))) (q 1 - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) +
          ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
    coordPoint (q 0 + (q 1 + (stepGap (1 / 10) (q 1) : AddCircle (1 : ℝ)))) (q 1)
  rw [sub_add_cancel, pushGap, zero_mul, zero_sub, coordPoint_one, level]
  congr 1
  rw [neg_sub, AddCircle.coe_sub, AddCircle.coe_add]
  refine eq_of_sub_eq_zero (Eq.trans ?_ (neg_eq_zero.2 h))
  abel

end StatementNotions.HoledTorus

end
