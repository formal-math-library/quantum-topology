import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.CornerShapes
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Rescaled

/-!
# Smoothed crossings made flat

A link that replaces the square at a crossing of the model by corners in the shape of a smoothing
is, after moving its points vertically, horizontal over the square around the model.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- A link that has the flat model of sign `σ` at scale `ρ` over the square, and the points of
`Z` elsewhere. -/
def IsFlatSmoothing (ε ρ σ : ℝ) (Z : Set E3) (N : Link) : Prop :=
  ∀ x : E3, (∃ i t, N.curve i t = x) ↔
    if |x 0| < 3 * ε ∧ |x 1| < 3 * ε then ρ⁻¹ • x ∈ smoothingModel σ else x ∈ Z

lemma hasTail_smoothingModel {σ : ℝ} (hσ : σ ^ 2 = 1) : HasTail (smoothingModel σ) axes := by
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · exact smoothingModel_one ▸ hasTail_smoothingA
  · exact smoothingModel_neg_one ▸ hasTail_smoothingB

variable {L L' : Link} {p : Bool → Fin L.numComponents × ℝ} {K : Link.CornerData L p}
  {γ : Bool → ℝ → E3} {κ : Type*} {χ : E3 → κ} {k₀ : κ}

/-- Corners in the shape of a smoothing model can be made flat by a coloured step, when the points
over the square have the colour of the unoriented components: only such points are moved. -/
theorem exists_flattened (hL' : L'.IsGeneric) {ε : ℝ} (hε : 0 < ε)
    (hL : IsCrossingOverSquare L ε) (hK : K.radius ≤ ε / 2)
    (hsq : K.square = {z | |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius})
    (hR : K.IsSquareReplacement L' γ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hγ : ∀ z : ℝ × ℝ, (∃ b x, |x| ≤ K.radius ∧ (γ b x 0, γ b x 1) = z) ↔
      |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius ∧
        modelPoint (z.1 / K.radius) (z.2 / K.radius) 0 ∈ smoothingModel σ)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀) :
    ∃ (N : Link) (hN : ∀ i t, deriv (N.shadow i) t ≠ 0)
      (e : Fin L'.numComponents ≃ Fin N.numComponents),
      (verticalLink L' hL'.immersed hε.ne').IsColouredStep k₀ (fun i => χ (L'.curve i 0))
        (verticalLink N hN hε.ne') (fun i => χ (N.curve i 0)) ∧
      (∀ i t, χ (N.curve (e i) t) = χ (L'.curve i t) ∧
        (χ (L'.curve i t) ≠ k₀ → N.curve (e i) t = L'.curve i t)) ∧
      IsFlatSmoothing ε K.radius σ {x | ∃ i t, L.curve i t = x} N := by
  set ρ := K.radius
  have hρ : 0 < ρ := K.radius_pos
  let cut : ℝ × ℝ → ℝ := fun z =>
    Knot.plateau ε (2 * ε) z.1 * Knot.plateau ε (2 * ε) z.2
  have h2ε : ε < 2 * ε := by linarith
  have hone : ∀ z : ℝ × ℝ, |z.1| ≤ ε → |z.2| ≤ ε → cut z = 1 := fun z h₁ h₂ => by
    simp only [cut, Knot.plateau_eq_one hε.le h2ε h₁, Knot.plateau_eq_one hε.le h2ε h₂, one_mul]
  have hzero : ∀ z : ℝ × ℝ, ¬(|z.1| < 3 * ε ∧ |z.2| < 3 * ε) → cut z = 0 := fun z h => by
    rcases not_and_or.1 h with h | h
    · simp only [cut, Knot.plateau_eq_zero hε.le h2ε (show 2 * ε ≤ |z.1| by linarith),
        zero_mul]
    · simp only [cut, Knot.plateau_eq_zero hε.le h2ε (show 2 * ε ≤ |z.2| by linarith),
        mul_zero]
  -- over the square the points of the link lie over the axes
  have haxes : ∀ y : E3, |y 0| < 3 * ε → |y 1| < 3 * ε → (∃ i t, L.curve i t = y) →
      (y 0, y 1) ∉ K.square → y 0 * y 1 = 0 ∧ (¬(|y 0| ≤ ε ∧ |y 1| ≤ ε) → y 2 = 0) ∧
        ∀ y' : E3, y' 0 = y 0 → y' 1 = y 1 → (∃ i t, L.curve i t = y') → y' = y := by
    intro y h0 h1 hy hout
    have hy' := (hL y h0 h1).1 hy
    have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hout (by rw [hsq]; simp [h, hρ.le])
    have key : ∀ q : E3, q ∈ crossingModel → q 0 ≠ 0 ∨ q 1 ≠ 0 → q 0 * q 1 = 0 ∧
        (q 1 = 0 → q 2 = bend (q 0 ^ 2)) ∧ (q 1 ≠ 0 → q 2 = 0) := by
      rintro q (⟨e1, e2⟩ | ⟨e0, e2⟩) hq
      · exact ⟨by rw [e1, mul_zero], fun _ => e2, fun h => absurd e1 h⟩
      · exact ⟨by rw [e0, zero_mul],
          fun h => absurd h (hq.resolve_left (not_not.2 e0)), fun _ => e2⟩
    have hne' : ε⁻¹ * y 0 ≠ 0 ∨ ε⁻¹ * y 1 ≠ 0 :=
      hne.imp (mul_ne_zero (inv_ne_zero hε.ne')) (mul_ne_zero (inv_ne_zero hε.ne'))
    obtain ⟨hax, hz⟩ := key _ hy' (by simpa using hne')
    simp only [PiLp.smul_apply, smul_eq_mul] at hax hz
    refine ⟨by simpa [mul_mul_mul_comm ε⁻¹ (y 0) ε⁻¹ (y 1), hε.ne'] using hax, fun hbig => ?_,
      fun y' e0 e1 hy'' => ?_⟩
    · rcases eq_or_ne (ε⁻¹ * y 1) 0 with e | e
      · have hz := hz.1 e
        rw [bend_eq_zero, mul_eq_zero] at hz
        · exact hz.resolve_left (inv_ne_zero hε.ne')
        · have e' : y 1 = 0 := by simpa [hε.ne'] using e
          have : ε < |y 0| := by
            by_contra h
            exact hbig ⟨not_lt.1 h, by simp [e', hε.le]⟩
          have h1' : 1 ≤ (ε⁻¹ * y 0) ^ 2 := by
            rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hε), one_le_sq_iff_one_le_abs,
              abs_mul, abs_abs, abs_of_pos (inv_pos.2 hε), le_inv_mul_iff₀ hε]
            linarith
          linarith
      · exact (mul_eq_zero.1 (hz.2 e)).resolve_left (inv_ne_zero hε.ne')
    · obtain ⟨-, hz'⟩ := key _ ((hL y' (e0 ▸ h0) (e1 ▸ h1)).1 hy'')
        (by simpa [e0, e1] using hne')
      simp only [PiLp.smul_apply, smul_eq_mul, e0, e1] at hz'
      ext j
      fin_cases j
      · exact e0
      · exact e1
      · refine mul_left_cancel₀ (inv_ne_zero hε.ne') ?_
        rcases eq_or_ne (ε⁻¹ * y 1) 0 with e | e
        · exact (hz'.1 e).trans (hz.1 e).symm
        · exact (hz'.2 e).trans (hz.2 e).symm
  -- the corners lie over the small square
  have hcorner : ∀ b x, |x| ≤ ρ → |γ b x 0| ≤ ρ ∧ |γ b x 1| ≤ ρ := fun b x hx =>
    ((hγ (γ b x 0, γ b x 1)).1 ⟨b, x, hx, rfl⟩).imp id And.left
  have hout : ∀ i t, ¬(|L'.curve i t 0| < 3 * ε ∧ |L'.curve i t 1| < 3 * ε) →
      ∃ j s, L.curve j s = L'.curve i t := fun i t h => by
    rcases (hR.mem_iff _).1 ⟨i, t, rfl⟩ with ⟨hy, -⟩ | ⟨b, x, hx, hy⟩
    · exact hy
    · rw [← hy] at h
      obtain ⟨h₁, h₂⟩ := hcorner b x hx
      exact absurd ⟨by linarith, by linarith⟩ h
  -- the new heights
  let f : Fin L'.numComponents → ℝ → ℝ := fun i t =>
    L'.curve i t 2 * (1 - cut (L'.curve i t 0, L'.curve i t 1))
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    have h := contDiff_euclidean.1 (L'.smooth i)
    exact (h 2).mul (contDiff_const.sub
      (((Knot.contDiff_plateau _ _).comp (h 0)).mul ((Knot.contDiff_plateau _ _).comp (h 1))))
  have hfp : ∀ i, Periodic (f i) 1 := fun i t => by simp only [f, L'.periodic i t]
  have hord : ∀ a b : Fin L'.numComponents × ℝ, a.2 ∈ Ico (0 : ℝ) 1 → b.2 ∈ Ico (0 : ℝ) 1 →
      L'.shadow a.1 a.2 = L'.shadow b.1 b.2 → L'.curve a.1 a.2 2 < L'.curve b.1 b.2 2 →
        f a.1 a.2 < f b.1 b.2 := by
    intro a b _ _ hs hlt
    have hns : ¬SameParam a b := fun h => hlt.ne (by rw [L'.curve_eq_of_sameParam h])
    have hK' := hR.notMem_of_meet a b hs hns
    have hfar : ¬(|L'.curve a.1 a.2 0| < 3 * ε ∧ |L'.curve a.1 a.2 1| < 3 * ε) := by
      rintro ⟨h0, h1⟩
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hs
      simp only [Link.shadow] at e0 e1
      rcases (hR.mem_iff _).1 ⟨a.1, a.2, rfl⟩ with ⟨ha, hna⟩ | ⟨c, x, hx, ha⟩
      · rcases (hR.mem_iff _).1 ⟨b.1, b.2, rfl⟩ with ⟨hb, -⟩ | ⟨c, x, hx, hb⟩
        · obtain ⟨-, -, huniq⟩ := haxes _ h0 h1 ha hna
          exact hlt.ne (by rw [huniq _ e0.symm e1.symm hb])
        · refine hna ?_
          rw [e0, e1, hsq, ← hb]
          exact hcorner c x hx
      · refine hK' ?_
        rw [show L'.shadow a.1 a.2 = (L'.curve a.1 a.2 0, L'.curve a.1 a.2 1) from rfl, ← ha, hsq]
        exact hcorner c x hx
    have hcut := hzero (L'.curve a.1 a.2 0, L'.curve a.1 a.2 1) hfar
    have hcut' : cut (L'.curve b.1 b.2 0, L'.curve b.1 b.2 1) = 0 := by
      rw [show (L'.curve b.1 b.2 0, L'.curve b.1 b.2 1) = L'.shadow b.1 b.2 from rfl, ← hs]
      exact hcut
    simpa [f, hcut, hcut'] using hlt
  obtain ⟨N, hN, e, hstep, hN'⟩ := exists_verticalLink_height (c := ε) (h := hL'.immersed)
    (hc := hε.ne') hL' hfs hfp hord k₀ fun i => χ (L'.curve i 0)
  have hkeep : ∀ i t, χ (N.curve (e i) t) = χ (L'.curve i t) ∧
      (χ (L'.curve i t) ≠ k₀ → N.curve (e i) t = L'.curve i t) := fun i t => by
    by_cases hcol : |L'.curve i t 0| < 3 * ε ∧ |L'.curve i t 1| < 3 * ε
    · rw [hN' i t, hχ (L'.curve i t) hcol.1 hcol.2]
      exact ⟨hχ _ (by simpa using hcol.1) (by simpa using hcol.2), fun h => absurd rfl h⟩
    · have : N.curve (e i) t = L'.curve i t := by
        rw [hN' i t]
        exact (eq_modelPoint_iff.2 ⟨rfl, rfl, by
          simp [f, hzero (L'.curve i t 0, L'.curve i t 1) hcol]⟩).symm
      exact ⟨congrArg χ this, fun _ => this⟩
  have hcolour : (fun i => χ (L'.curve i 0)) ∘ e.symm = fun i => χ (N.curve i 0) :=
    funext fun i => by simpa using ((hkeep (e.symm i) 0).1).symm
  have hmem : ∀ x, (∃ i t, N.curve i t = x) ↔
      ∃ i t, x = modelPoint (L'.curve i t 0) (L'.curve i t 1) (f i t) := fun x => by
    rw [e.surjective.exists]
    simp only [hN', eq_comm]
  refine ⟨N, hN, e, hcolour ▸ hstep, hkeep, fun x => ?_⟩
  rw [hmem]
  have hT := hasTail_smoothingModel hσ
  -- outside the small square the scaled model is the axes
  have htail : ∀ y : E3, y 2 = 0 → (y 0, y 1) ∉ K.square →
      (ρ⁻¹ • y ∈ smoothingModel σ ↔ y 0 * y 1 = 0) := fun y hy2 hy => by
    have hbig : 2 / 5 ≤ ‖ρ⁻¹ • y‖ ^ 2 := by
      rw [hsq, mem_ofPred_eq, not_and_or, not_le, not_le] at hy
      obtain ⟨i, hi⟩ : ∃ i, ρ < |y i| := hy.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
      have h1 : 1 ≤ ‖ρ⁻¹ • y‖ := by
        refine le_trans ?_ (PiLp.norm_apply_le (ρ⁻¹ • y) i)
        rw [PiLp.smul_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hρ),
          le_inv_mul_iff₀ hρ, mul_one]
        exact hi.le
      nlinarith
    rw [hT.iff _ hbig]
    simp [axes, hy2, hρ.ne']
  split_ifs with hx
  · constructor
    · rintro ⟨i, t, rfl⟩
      simp only [modelPoint_zero, modelPoint_one] at hx
      rcases (hR.mem_iff _).1 ⟨i, t, rfl⟩ with ⟨hy, hny⟩ | ⟨b, s, hs, hy⟩
      · obtain ⟨hax, hz, -⟩ := haxes _ hx.1 hx.2 hy hny
        have hf : f i t = 0 := by
          by_cases hsmall : |L'.curve i t 0| ≤ ε ∧ |L'.curve i t 1| ≤ ε
          · simp [f, hone (L'.curve i t 0, L'.curve i t 1) hsmall.1 hsmall.2]
          · simp [f, hz hsmall]
        refine (htail _ (by simpa using hf) (by simpa using hny)).2 ?_
        simpa using hax
      · obtain ⟨h₁, h₂, hmod⟩ := (hγ _).1 ⟨b, s, hs, rfl⟩
        rw [hy] at h₁ h₂ hmod
        have hf : f i t = 0 := by
          simp [f, hone (L'.curve i t 0, L'.curve i t 1) (by linarith) (by linarith)]
        rw [hf]
        convert hmod using 2
        ext j
        fin_cases j <;> simp [div_eq_inv_mul]
    · intro hxS
      have hx2 : x 2 = 0 := by
        have := hxS.2
        simpa [hρ.ne'] using this
      by_cases hsmall : (x 0, x 1) ∈ K.square
      · rw [hsq] at hsmall
        obtain ⟨b, s, hs, he⟩ := (hγ (x 0, x 1)).2 ⟨hsmall.1, hsmall.2, by
          convert hxS using 2
          ext j
          fin_cases j <;> simp [div_eq_inv_mul, hx2]⟩
        obtain ⟨i, t, hit⟩ := (hR.mem_iff (γ b s)).2 (.inr ⟨b, s, hs, rfl⟩)
        refine ⟨i, t, ?_⟩
        obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
        simp only at e0 e1
        rw [hit, eq_modelPoint_iff]
        refine ⟨e0.symm, e1.symm, ?_⟩
        obtain ⟨h₁, h₂⟩ := hsmall
        simp only at h₁ h₂
        simp [f, hit, e0, e1, hone (x 0, x 1) (by linarith) (by linarith), hx2]
      · have hax := (htail x hx2 hsmall).1 hxS
        let z : ℝ := if x 1 = 0 then ε * bend ((ε⁻¹ * x 0) ^ 2) else 0
        have hy : ∃ i t, L.curve i t = modelPoint (x 0) (x 1) z := by
          refine (hL _ (by simpa using hx.1) (by simpa using hx.2)).2 ?_
          rcases eq_or_ne (x 1) 0 with e | e
          · exact .inl ⟨by simp [e], by simp [z, e, hε.ne']⟩
          · exact .inr ⟨by simp [(mul_eq_zero.1 hax).resolve_right e], by simp [z, e]⟩
        obtain ⟨i, t, hit⟩ := (hR.mem_iff _).2 (.inl ⟨hy, by simpa using hsmall⟩)
        refine ⟨i, t, ?_⟩
        rw [hit, eq_modelPoint_iff]
        refine ⟨by simp, by simp, ?_⟩
        obtain ⟨-, hz, -⟩ := haxes (modelPoint (x 0) (x 1) z) (by simpa using hx.1)
          (by simpa using hx.2) hy (by simpa using hsmall)
        by_cases hs : |x 0| ≤ ε ∧ |x 1| ≤ ε
        · simp [f, hit, hone (x 0, x 1) hs.1 hs.2, hx2]
        · simp [f, hit, hx2, show z = 0 by simpa using hz (by simpa using hs)]
  · constructor
    · rintro ⟨i, t, rfl⟩
      simp only [modelPoint_zero, modelPoint_one] at hx
      have hf : f i t = L'.curve i t 2 := by
        simp [f, hzero (L'.curve i t 0, L'.curve i t 1) hx]
      rw [show modelPoint (L'.curve i t 0) (L'.curve i t 1) (f i t) = L'.curve i t from
        (eq_modelPoint_iff.2 ⟨rfl, rfl, hf.symm⟩).symm]
      exact hout i t hx
    · intro hy
      have hny : (x 0, x 1) ∉ K.square := by
        rw [hsq]
        rintro ⟨h₁, h₂⟩
        simp only at h₁ h₂
        exact hx ⟨by linarith, by linarith⟩
      obtain ⟨i, t, rfl⟩ := (hR.mem_iff x).2 (.inl ⟨hy, hny⟩)
      exact ⟨i, t, eq_modelPoint_iff.2 ⟨rfl, rfl, by
        simp [f, hzero (L'.curve i t 0, L'.curve i t 1) hx]⟩⟩

end Canon.Skein.SpaceBracket
