/-
Tests for layered links.
-/
import Canon.Published2.LayeredLink
import Canon.Lemmas.Links2.Surface.PlaneCollar
import Canon.Lemmas.Knot.SeifertMatrixAnnulus

/-!
# Tests for layered links

The plane `ℂ`, thickened to `ℝ³`, has the annulus with the radii `1/2` and `3/2` as a band, with the
unit circle as its core.  The band preserves the orientation, so the sign `1` is that of the
right-handed Dehn twist.

* The core of this band with the framing that makes `k` turns relative to the plane has the
  self-linking number `k`; with no turn the framing lies in the plane.
* The layered link of one letter with the sign `ε` has the self-linking number `-ε`: it is `-1` for
  the right-handed twist, as for the monodromy of an open book.
* The components of the layered link of a longer word lie above each other, in the order of the
  letters, and are unlinked in this example.
* Two components are linked as the core of the earlier letter and the core of the later letter,
  pushed off the surface upwards.
* The letters of a twist and of its inverse give the same curve with the opposite turns.
-/

namespace Published2.LayeredLinkSanity

open scoped Manifold ContDiff
open PlaneCollar LayeredLink Knot

variable {n : ℕ}

/-- The letter of the round band of the plane with the sign `ε`. -/
noncomputable def letter (ε : ℤˣ) : DehnTwist.SignedBand 𝓘(ℝ, ℂ) ℂ := ⟨band, ε⟩

/-- The framing of the unit circle that makes `k` turns relative to the plane. -/
theorem framing_band (s : ℝ) (k : ℤ) (t : ℝ) : framing collar band s k t =
    Real.cos (k * t) • !₂[-Real.cos t, -Real.sin t, 0] + Real.sin (k * t) • !₂[0, 0, 1] := by
  rw [framing, deriv_across, deriv_up]

/-- The framing without turns lies in the surface. -/
theorem framing_zero_band (s t : ℝ) :
    framing collar band s 0 t = !₂[-Real.cos t, -Real.sin t, 0] := by
  rw [framing_band]
  simp

/-- The components of a layered link of the plane with the round band are unit circles, one above
the other. -/
theorem layeredLink_letter_apply (ε : Fin n → ℤˣ) (i : Fin n) (t : ℝ) :
    (layeredLink collar isSmoothEmbedding_collar fun i => letter (ε i)).toFun i t =
      !₂[Real.cos t, Real.sin t, i] :=
  collar_core t i

/-- **The sign.**  The layered link of one letter has self-linking number `-ε`. -/
theorem isSelfLinkingNumber_layeredLink (ε : ℤˣ) :
    (layeredLink collar isSmoothEmbedding_collar fun _ : Fin 1 => letter ε).IsSelfLinkingNumber
      (-ε) :=
  isSelfLinkingNumber_of_framing _
    (fun t => by simpa using layeredLink_letter_apply (fun _ : Fin 1 => ε) 0 t)
    fun t => framing_band _ _ t

/-- Two circles one above the other are not linked. -/
theorem linkingNumber_layeredLink (ε : Fin n → ℤˣ) {i j : Fin n} (h : i ≠ j) :
    (layeredLink collar isSmoothEmbedding_collar fun i => letter (ε i)).toLink.linkingNumber i j =
      0 := by
  have h1 : ((j : ℕ) : ℝ) - (i : ℕ) ≠ 0 := sub_ne_zero.2 fun h2 =>
    h (Fin.ext (Nat.cast_injective h2)).symm
  have key : ∀ k : Fin n,
      (layeredLink collar isSmoothEmbedding_collar fun i => letter (ε i)).toFun k =
      fun t => unknotCurve t + (k : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun k => by
    funext t
    rw [layeredLink_letter_apply, unknotCurve]
    ext l
    fin_cases l <;> simp
  have h2 := linkingIntegral_add_vertical (contDiff_unknotCurve.of_le (by simp))
    (fun t => by simp [unknotCurve]) h1
  have h3 := linkingIntegral_add_const unknotCurve
    (fun t => unknotCurve t + ((j : ℝ) - (i : ℝ)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    ((i : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  rw [Link.linkingNumber, if_neg h]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0) ?_
  rw [Int.cast_zero, mul_zero, ← h2, ← h3]
  refine congrArg₂ _ (key i) ((key j).trans (funext fun t => ?_))
  rw [add_assoc, ← add_smul, sub_add_cancel]

/-- **Linking numbers.**  Two components of a layered link are linked as their cores are when the
core of the earlier letter lies at the level `0` and that of the later letter at the level `1`. -/
theorem linkingNumber_layeredLink_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {c : S × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (w : Fin n → DehnTwist.SignedBand I S) {i j : Fin n} (h : i < j) :
    (layeredLink c hc w).toLink.linkingNumber i j =
      curveLinkingNumber (fun t => c ((w i).core (Circle.exp t), 0))
        fun t => c ((w j).core (Circle.exp t), 1) := by
  have h0 : 0 < ((j : ℕ) : ℝ) - (i : ℕ) := sub_pos.2 (Nat.cast_lt.2 h)
  have hsm : ∀ (b : DehnTwist.AnnularBand I S) {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ 2 fun p : ℝ × ℝ => c (b.core (Circle.exp p.2), f p.1) := fun b f hf => by
    have h1 := (BandCoordinates.contDiffOn_comp_coords b hc.contMDiff).comp_contDiff
      (f := fun p : ℝ × ℝ => (p.2, (0 : ℝ), f p.1))
      (contDiff_snd.prodMk (contDiff_const.prodMk (hf.comp contDiff_fst)))
      fun p => ⟨by norm_num, by norm_num⟩
    have h2 : (c ∘ BandCoordinates.coords b) ∘ (fun p : ℝ × ℝ => (p.2, (0 : ℝ), f p.1)) =
        fun p => c (b.core (Circle.exp p.2), f p.1) :=
      funext fun p => congrArg c (BandCoordinates.coords_core b p.2 (f p.1))
    exact (h2 ▸ h1).of_le (by norm_cast)
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => c ((w i).core (Circle.exp t), u * i))
    (g₂ := fun u t => c ((w j).core (Circle.exp t), u * i + Real.exp (u * Real.log (j - i))))
    (hsm _ (f := fun u => u * i) (by fun_prop))
    (hsm _ (f := fun u => u * i + Real.exp (u * Real.log (j - i))) (by fun_prop))
    (fun u t => by simp only [Circle.periodic_exp t])
    (fun u t => by simp only [Circle.periodic_exp t]) (fun u s t h1 => by
      have h2 := congrArg Prod.snd (hc.isEmbedding.injective h1)
      have h3 := Real.exp_pos (u * Real.log (j - i))
      simp only at h2
      linarith) 1 0
  simp only [one_mul, Real.exp_log h0, add_sub_cancel, zero_mul, Real.exp_zero, zero_add] at key
  rw [Link.linkingNumber, if_neg h.ne, curveLinkingNumber, curveLinkingNumber, ← key]
  rfl

/-- A letter and the letter of the inverse twist have the same core and turn in opposite
directions. -/
theorem layeredLink_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {c : S × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (w : Fin n → DehnTwist.SignedBand I S) (i : Fin n) (t : ℝ) :
    (layeredLink c hc fun i => (w i).inverse).toFun i t = (layeredLink c hc w).toFun i t ∧
      (layeredLink c hc fun i => (w i).inverse).framing i t =
        framing c (w i).toAnnularBand i (w i).sign t := by
  refine ⟨rfl, ?_⟩
  change framing c _ i (-((-(w i).sign : ℤˣ) : ℤ)) t = _
  rw [Units.val_neg, neg_neg]
  rfl

end Published2.LayeredLinkSanity
