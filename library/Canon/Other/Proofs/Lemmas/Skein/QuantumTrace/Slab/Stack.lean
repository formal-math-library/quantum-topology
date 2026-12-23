import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.StackExchange

/-!
# The slab band of a stack

The slab band of a stack is homotopic to straight bands of the factors side by side, the lower on
the left, with their top ends exchanged: ends on one side keep their order, those of the side
`y < 0` come first, and in passing these are pushed to the back and the others to the front.

## Main results

* `Canon.QuantumTrace.exists_slabHomotopic_stack`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.Bigon (Spot dom)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {lα aα lβ aβ nα mα nβ mβ n m : ℕ} {c : Fin lα ⊕ Fin aα → ℝ → Spot × Spot}
  {d : Fin lβ ⊕ Fin aβ → ℝ → Spot × Spot}
  {eα : Fin aα × Fin 2 ≃ Fin nα ⊕ Fin mα} {eβ : Fin aβ × Fin 2 ≃ Fin nβ ⊕ Fin mβ}
  {e : Fin (aα + aβ) × Fin 2 ≃ Fin n ⊕ Fin m}

/-- Ends on one side keep their order in the stack. -/
lemma stackBase_lt_of_key_lt (hc : IsBand false c) (hd : IsBand false d)
    (hs : IsBand false (stackBand c d)) {p q : Fin (aβ + aα) × Fin 2}
    (htop : slabTop (stackBand c d) (flipEnd p) = slabTop (stackBand c d) (flipEnd q))
    (hflag : slabTop (stackBand c d) (flipEnd p) = true →
      slabFlag (stackBand c d) (flipEnd p) = slabFlag (stackBand c d) (flipEnd q))
    (hlt : slabKey (stackBand c d) (flipEnd p) < slabKey (stackBand c d) (flipEnd q)) :
    (stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 0 <
      (stackBase c d).1 (.inl q.1) ((q.2 : ℕ) : ℝ) 0 := by
  obtain ⟨h, f, hh, hX, hK, hcase⟩ := stack_end hc hd hs p
  obtain ⟨h', f', hh', hX', hK', hcase'⟩ := stack_end hc hd hs q
  have hf : f = f' := by
    rcases hcase with ⟨h0, hf⟩ | ⟨h0, hf, -⟩ <;> rcases hcase' with ⟨h0', hf'⟩ | ⟨h0', hf', -⟩
    · rw [hf, hf']
    · exact absurd (h0.symm.trans (htop.trans h0')) (by simp)
    · exact absurd (h0.symm.trans (htop.trans h0')) (by simp)
    · rw [hf, hf']
      simp only [flipEnd] at hflag
      rw [hflag h0]
  rw [flipEnd, flipEnd, hK, hK', hf] at hlt
  rw [hX, hX', hf]
  rcases factorShift_cases ((besideComponent aβ lβ aα lα).symm (.inl p.1)) with ho | ho <;>
    rcases factorShift_cases ((besideComponent aβ lβ aα lα).symm (.inl q.1)) with ho' | ho' <;>
    rw [ho, ho'] at hlt ⊢ <;> linarith [hh.1, hh.2, hh'.1, hh'.2]

/-- The ends of the side `y < 0` come first on the top of a stack. -/
lemma stack_key_lt_of_flag (hc : IsBand false c) (hd : IsBand false d)
    (hs : IsBand false (stackBand c d)) {p q : Fin (aβ + aα) × Fin 2}
    (hp : slabTop (stackBand c d) (flipEnd p) = true)
    (hq : slabTop (stackBand c d) (flipEnd q) = true)
    (hpf : slabFlag (stackBand c d) (flipEnd p) = true)
    (hqf : slabFlag (stackBand c d) (flipEnd q) = false) :
    slabKey (stackBand c d) (flipEnd p) < slabKey (stackBand c d) (flipEnd q) := by
  obtain ⟨h, f, hh, -, hK, ⟨h0, -⟩ | ⟨-, hf, -⟩⟩ := stack_end hc hd hs p
  · exact absurd (hp.symm.trans h0) (by simp)
  obtain ⟨h', f', hh', -, hK', ⟨h0, -⟩ | ⟨-, hf', -⟩⟩ := stack_end hc hd hs q
  · exact absurd (hq.symm.trans h0) (by simp)
  simp only [flipEnd] at hpf hqf
  rw [hpf] at hf
  rw [hqf] at hf'
  simp at hf hf'
  rw [flipEnd, flipEnd, hK, hK', hf, hf']
  rcases factorShift_cases ((besideComponent aβ lβ aα lα).symm (.inl p.1)) with ho | ho <;>
    rcases factorShift_cases ((besideComponent aβ lβ aα lα).symm (.inl q.1)) with ho' | ho' <;>
    rw [ho, ho'] <;> linarith [hh.1, hh.2, hh'.1, hh'.2]

/-- The sheared ends may be pushed to their sides and moved to other places in the same order. -/
theorem eventually_slabHomotopic_push (hc : IsBand false c) (hd : IsBand false d)
    (hs : IsBand false (stackBand c d))
    (heα : IsEndNumbering (slabTop c) (slabKey c) eα)
    (heβ : IsEndNumbering (slabTop d) (slabKey d) eβ)
    (he : IsEndNumbering (slabTop (stackBand c d)) (slabKey (stackBand c d)) e)
    {T : Fin (aβ + aα) × Fin 2 → ℝ}
    (hT : StrictMono fun j => T (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inr j))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ K : ℝ, 0 < K →
      SlabHomotopic ((relabelEnd finAddFlip fun _ => false).trans e)
        (topBraidCurve (besideEnds eβ eα) η (fun p => slabKey (stackBand c d) (flipEnd p)) 0
            (stackBase c d).1,
          topBraidField (besideEnds eβ eα) η (fun p => slabKey (stackBand c d) (flipEnd p)) 0
            (stackBase c d).1 (stackBase c d).2)
        (topBraidCurve (besideEnds eβ eα) η T
            (pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p)) (stackBase c d).1,
          topBraidField (besideEnds eβ eα) η T
            (pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p))
            (stackBase c d).1 (stackBase c d).2) := by
  set e' := (relabelEnd finAddFlip fun _ => false).trans e
  set T₀ : Fin (aβ + aα) × Fin 2 → ℝ := fun p => slabKey (stackBand c d) (flipEnd p)
  set X : Fin (aβ + aα) × Fin 2 → ℝ := fun p =>
    (stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 0
  set Y : Fin (aβ + aα) × Fin 2 → ℝ := fun p =>
    (stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 1
  have hB := isSlabBand_stackBase hc hd heα heβ
  have htop : ∀ p, (besideEnds eβ eα p).isRight = slabTop (stackBand c d) (flipEnd p) :=
    isRight_besideEnds hc hd heα heβ
  have htop' : ∀ p, (e' p).isRight = slabTop (stackBand c d) (flipEnd p) := fun p =>
    he.isRight_eq _
  have hTlt : ∀ p q, (besideEnds eβ eα p).isRight → (besideEnds eβ eα q).isRight →
      T₀ p < T₀ q → T p < T q := fun p q hp hq h => by
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 ((htop' p).trans ((htop p).symm.trans hp))
    obtain ⟨k, hk⟩ := Sum.isRight_iff.1 ((htop' q).trans ((htop q).symm.trans hq))
    rw [e'.eq_symm_apply.2 hj, e'.eq_symm_apply.2 hk] at h ⊢
    exact hT (he.top_strictMono.lt_iff_lt.1 (by simpa [T₀, e', flipEnd] using h))
  have hmargin : ∀ p q, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      (besideEnds eβ eα p).isRight → (besideEnds eβ eα q).isRight →
      slabFlag (stackBand c d) (flipEnd p) = slabFlag (stackBand c d) (flipEnd q) →
      T₀ p < T₀ q → 2 * μ < X q - X p ∧ 2 * μ < T₀ q - T₀ p ∧ 2 * μ < T q - T p := fun p q => by
    by_cases h : (besideEnds eβ eα p).isRight ∧ (besideEnds eβ eα q).isRight ∧
        slabFlag (stackBand c d) (flipEnd p) = slabFlag (stackBand c d) (flipEnd q) ∧ T₀ p < T₀ q
    swap
    · exact .of_forall fun μ h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ h
    obtain ⟨hp, hq, hf, hlt⟩ := h
    have hX : X p < X q := stackBase_lt_of_key_lt hc hd hs
      ((htop p).symm.trans (hp.trans (hq.symm.trans (htop q)))) (fun _ => hf) hlt
    filter_upwards [Ioo_mem_nhdsGT
      (show (0 : ℝ) < min (X q - X p) (min (T₀ q - T₀ p) (T q - T p)) / 2 from
        half_pos (lt_min (sub_pos.2 hX) (lt_min (sub_pos.2 hlt)
        (sub_pos.2 (hTlt p q hp hq hlt)))))] with μ hμ _ _ _ _
    have h₁ := min_le_left (X q - X p) (min (T₀ q - T₀ p) (T q - T p))
    have h₂ := min_le_right (X q - X p) (min (T₀ q - T₀ p) (T q - T p))
    have h₃ := min_le_left (T₀ q - T₀ p) (T q - T p)
    have h₄ := min_le_right (T₀ q - T₀ p) (T q - T p)
    exact ⟨by linarith [hμ.2], by linarith [hμ.2], by linarith [hμ.2]⟩
  have hside : ∀ p, ∀ᶠ μ in 𝓝[>] (0 : ℝ), (besideEnds eβ eα p).isRight →
      if slabFlag (stackBand c d) (flipEnd p) then μ < -Y p else μ < Y p := fun p => by
    by_cases hp : (besideEnds eβ eα p).isRight
    swap
    · exact .of_forall fun μ h => absurd h hp
    obtain ⟨h, f, -, -, -, ⟨h0, -⟩ | ⟨-, -, hy, hfl⟩⟩ := stack_end hc hd hs p
    · exact absurd (htop p ▸ hp) (by simp [flipEnd, h0])
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hy)] with μ hμ _
    split_ifs with hflag
    · have := hfl.1 hflag
      rw [abs_of_neg this] at hμ
      exact hμ.2
    · have h0' : ¬ Y p < 0 := fun h => hflag (hfl.2 h)
      rw [abs_of_nonneg (not_lt.1 h0')] at hμ
      exact hμ.2
  obtain ⟨μ, ⟨hgap, hY⟩, hμ₀⟩ := (((eventually_all.2 fun p => eventually_all.2 (hmargin p)).and
    (eventually_all.2 hside)).and eventually_mem_nhdsWithin).exists
  have hF : IsSlabFamily (besideEnds eβ eα) (fun k p => (stackBase c d).1 k p.2)
      fun k p => (stackBase c d).2 k p.2 :=
    ⟨fun k => (hB.smooth k).comp contDiff_snd.contDiffOn fun p hp => hp.2,
      fun k => (hB.smooth_field k).comp contDiff_snd.contDiffOn fun p hp => hp.2, fun _ => hB⟩
  filter_upwards [hF.eventually_topZone hμ₀, eventually_mem_nhdsWithin] with η hzone hη K hK
  obtain ⟨hzone, hcirc⟩ := hzone 0 ⟨le_rfl, zero_le_one⟩
  set φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set Tu : ℝ → Fin (aβ + aα) × Fin 2 → ℝ := fun u p => (1 - φ u) * T₀ p + φ u * T p
  set Su : ℝ → Fin (aβ + aα) × Fin 2 → ℝ := fun u p =>
    φ u * pushSigns K (fun p => slabFlag (stackBand c d) (flipEnd p)) p
  have hz : ∀ u, IsBraidZone (besideEnds eβ eα) η (Tu u) (Su u) (stackBase c d).1 := by
    intro u
    refine ⟨hη, fun i t ht h => (hzone i t ht h).imp fun b hb => ⟨hb.1, hb.2.1⟩, hcirc,
      fun i j b b' s hs' t ht hne hr hr' hb hb' hz hz' he' => ?_⟩
    have hone : ∀ (i : Fin (aβ + aα)) (b : Fin 2) s, s ∈ Icc (0 : ℝ) 1 →
        slabEndParam b s < 1 / 2 → 1 - η < (stackBase c d).1 (.inl i) s 2 → ∀ k,
        |(stackBase c d).1 (.inl i) s k - (stackBase c d).1 (.inl i) ((b : ℕ) : ℝ) k| ≤ μ :=
      fun i b s hs hb hz => by
        obtain ⟨b₁, -, hb₁, hX⟩ := hzone i s hs hz
        obtain rfl : b₁ = b := by
          by_contra hcb
          linarith [slabEndParam_add_slabEndParam hcb s]
        exact hX
    have hs₁ := hone i b s hs' hb hz
    have ht₁ := hone j b' t ht hb' (hz'.symm ▸ hz)
    set τ := braidProfile η ((stackBase c d).1 (.inl i) s 2) with hτ
    set β := braidBump η ((stackBase c d).1 (.inl i) s 2) with hβ
    have e0 := congrArg (fun x : E => x 0) he'
    have e1 := congrArg (fun x : E => x 1) he'
    simp [endShear, ← hτ, ← hβ] at e0 e1
    by_cases hf : slabFlag (stackBand c d) (flipEnd (i, b)) =
        slabFlag (stackBand c d) (flipEnd (j, b'))
    · -- one side: the first coordinates stay apart
      have key : ∀ p q : Fin (aβ + aα) × Fin 2, (besideEnds eβ eα p).isRight →
          (besideEnds eβ eα q).isRight →
          slabFlag (stackBand c d) (flipEnd p) = slabFlag (stackBand c d) (flipEnd q) →
          T₀ p < T₀ q → 2 * μ < (1 - τ) * (X q - X p) + τ * (Tu u q - Tu u p) := by
        intro p q hp hq hf hlt
        obtain ⟨h1, h2, h3⟩ := hgap p q hp hq hf hlt
        have h4 : 2 * μ < Tu u q - Tu u p := by
          have := convex_Ioi (2 * μ) h2 h3 (sub_nonneg.2 (hφ u).2) (hφ u).1 (by ring)
          simp only [mem_Ioi, smul_eq_mul] at this
          simp only [Tu]
          linarith
        have hτI := braidProfile_mem η ((stackBase c d).1 (.inl i) s 2)
        exact convex_Ioi (2 * μ) h1 h4 (sub_nonneg.2 hτI.2) hτI.1 (by ring)
      have hne' : T₀ (i, b) ≠ T₀ (j, b') := fun h => by
        refine hne ((relabelEnd finAddFlip fun _ => false).injective
          (slabKey_injective hs _ _ ?_ h))
        exact (htop _).symm.trans (hr.trans (hr'.symm.trans (htop _)))
      have ha := abs_le.1 (hs₁ 0)
      have hb₂ := abs_le.1 (ht₁ 0)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have := key _ _ hr hr' hf hlt
        simp only [X] at this
        nlinarith
      · have := key _ _ hr' hr hf.symm hlt
        simp only [X] at this
        nlinarith
    · -- two sides: the pushes keep the sides
      have hβ₀ : 0 ≤ φ u * K * β := mul_nonneg (mul_nonneg (hφ u).1 hK.le) (braidBump_nonneg _ _)
      have h1 := abs_le.1 (hs₁ 1)
      have h2 := abs_le.1 (ht₁ 1)
      have h3 := hY (i, b) hr
      have h4 := hY (j, b') hr'
      simp only [Y] at h3 h4
      simp only [Su, pushSigns] at e1
      cases h5 : slabFlag (stackBand c d) (flipEnd (i, b)) <;>
        cases h6 : slabFlag (stackBand c d) (flipEnd (j, b')) <;>
        simp [h5, h6] at hf h3 h4 e1 <;> nlinarith
  have hnum : ∀ u, IsEndNumbering (fun p => (besideEnds eβ eα p).isRight)
      (fun p => if (besideEnds eβ eα p).isRight then Tu u p else X p) e' := by
    refine fun u => ⟨fun p => (htop' p).trans (htop p).symm, fun j k hjk => ?_, fun j k hjk => ?_⟩
    · have hb : ∀ j, slabTop (stackBand c d) (flipEnd (e'.symm (.inl j))) = false := fun j => by
        rw [← htop']; simp
      have hlt : T₀ (e'.symm (.inl j)) < T₀ (e'.symm (.inl k)) := by
        simpa [T₀, e', flipEnd] using he.bottom_strictMono hjk
      simp only [htop, hb, Bool.false_eq_true, if_false]
      exact stackBase_lt_of_key_lt hc hd hs ((hb j).trans (hb k).symm)
        (fun h => absurd ((hb j).symm.trans h) (by simp)) hlt
    · have hb : ∀ j, slabTop (stackBand c d) (flipEnd (e'.symm (.inr j))) = true := fun j => by
        rw [← htop']; simp
      have hlt : T₀ (e'.symm (.inr j)) < T₀ (e'.symm (.inr k)) := by
        simpa [T₀, e', flipEnd] using he.top_strictMono hjk
      simp only [htop, hb, if_true]
      have := convex_Ioi (0 : ℝ) (sub_pos.2 hlt) (sub_pos.2 (hT hjk)) (sub_nonneg.2 (hφ u).2)
        (hφ u).1 (by ring)
      simp only [mem_Ioi, smul_eq_mul] at this
      simp only [Tu]
      linarith
  refine ⟨_, _, hF.topBraid (T := Tu) (sgn := Su)
    (fun p => ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun p => Real.smoothTransition.contDiff.mul contDiff_const) hz hnum, fun k t _ => ?_⟩
  have h0 : Tu 0 = T₀ ∧ Su 0 = 0 := by
    constructor <;> funext p <;> simp [Tu, Su, φ, Real.smoothTransition.zero]
  have h1 : Tu 1 = T ∧ Su 1 = pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p) := by
    constructor <;> funext p <;> simp [Tu, Su, φ, Real.smoothTransition.one]
  simp only [h0.1, h0.2, h1.1, h1.2, and_self]

/-- Squeezed factors side by side are homotopic to straight bands of the factors side by side. -/
theorem slabHomotopic_stackBase (hc : IsBand false c) (hd : IsBand false d)
    (heα : IsEndNumbering (slabTop c) (slabKey c) eα)
    (heβ : IsEndNumbering (slabTop d) (slabKey d) eβ)
    {γα Wα : Fin aα ⊕ Fin lα → ℝ → E} (hα : IsSlabBand eα γα Wα)
    (hα' : SlabHomotopic eα (slabCurve c, slabField c) (γα, Wα))
    {γβ Wβ : Fin aβ ⊕ Fin lβ → ℝ → E} (hβ : IsSlabBand eβ γβ Wβ)
    (hβ' : SlabHomotopic eβ (slabCurve d, slabField d) (γβ, Wβ))
    {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hl : IsLeftOf γβ (levelShift L γα)) :
    SlabHomotopic (besideEnds eβ eα) (stackBase c d)
      (besideShift L (γβ, Wβ) (γα, Wα)) := by
  set φ : ℝ → ℝ := Real.smoothTransition
  set s : ℝ → ℝ := fun u => (1 + φ u) / 2
  have hs : ContDiff ℝ ∞ s := (contDiff_const.add Real.smoothTransition.contDiff).div_const 2
  have hs₀ : ∀ u, 0 < s u := fun u => by
    have : 0 ≤ φ u := Real.smoothTransition.nonneg u
    simp only [s]; linarith
  have fam : ∀ {a l n m : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
      {γ W : Fin a ⊕ Fin l → ℝ → E}, IsSlabBand e γ W →
      IsSlabFamily e (fun k p => slabSqueeze (s p.1) γ k p.2)
        fun k p => slabSqueeze (s p.1) W k p.2 := by
    intro a l n m e γ W h
    have e₂ : (fun k (p : ℝ × ℝ) => slabSqueeze (s p.1) W k p.2) = fun k p =>
        fderiv ℝ (fun x => slabShear (s p.1) (s p.1) (fun _ => 0) x) (γ k p.2) (W k p.2) :=
      funext fun k => funext fun p => (fderiv_slabSqueeze _ _ _).symm
    rw [e₂]
    refine IsSlabFamily.map (F := fun k p => γ k p.2) (G := fun k p => W k p.2)
      (Φ := fun _ x => slabShear (s x.1) (s x.1) (fun _ => 0) x.2)
      ⟨fun k => (h.smooth k).comp contDiff_snd.contDiffOn fun p hp => hp.2,
        fun k => (h.smooth_field k).comp contDiff_snd.contDiffOn fun p hp => hp.2, fun _ => h⟩
      (fun k p _ => contDiffAt_slabShear (f := fun _ _ => 0) (hs.comp contDiff_fst).contDiffAt
        (hs.comp contDiff_fst).contDiffAt contDiffAt_snd contDiffAt_const) fun u => ?_
    simp only [fderiv_slabSqueeze]
    exact h.slabSqueeze (hs₀ u)
  have hc' := isSlabBand_slab hc heα
  have hd' := isSlabBand_slab hd heβ
  have hX : ∀ {a l : ℕ} {b : Fin l ⊕ Fin a → ℝ → Spot × Spot}, IsBand false b → ∀ k,
      ∀ t ∈ slabTimes k, slabCurve b k t 0 ∈ Ioo (0 : ℝ) 1 := fun {a l b} hb k t ht => by
    rw [slabTimes_eq] at ht
    have hh := hb.height _ t ht
    obtain ⟨h1, h2⟩ := slabShift_mem (q := ((b k.swap t).1.1, (b k.swap t).1.2.1))
    simp [slabCurve, slabPoint]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have h1 : SlabHomotopic (besideEnds eβ eα) (stackBase c d)
      (besideShift (fun _ => 1) (slabCurve d, slabField d) (slabCurve c, slabField c)) :=
    (fam hd').slabHomotopic_beside (fam hc') (L := fun x => s x.1) (hs.comp contDiff_fst)
      (fun u k k' v hv t ht _ => by
        simp [slabSqueeze, slabShear, levelShift]
        nlinarith [(hX hd k v hv).2, (hX hc k' t ht).1, hs₀ u])
      (fun k t _ => by simp [s, φ, slabSqueeze, slabShear, Real.smoothTransition.zero,
        Real.smoothTransition.one]; constructor <;> ext j <;> fin_cases j <;> simp)
      (fun k t _ => by simp [s, φ, slabSqueeze, slabShear, Real.smoothTransition.zero,
        Real.smoothTransition.one]; constructor <;> ext j <;> fin_cases j <;> simp)
      (fun z => by simp [s, φ, Real.smoothTransition.zero])
      fun z => by simp [s, φ, Real.smoothTransition.one]
  obtain ⟨M, ⟨hl₀, hl₁, hM⟩, h1M⟩ :=
    ((hβ'.eventually_beside hα').and (eventually_ge_atTop (1 : ℝ))).exists
  have hlone : IsLeftOf (slabCurve d) (levelShift (fun _ => (1 : ℝ)) (slabCurve c)) :=
    fun k k' v hv t ht _ => by
      simp [levelShift]
      linarith [(hX hd k v hv).2, (hX hc k' t ht).1]
  exact h1.trans ((slabHomotopic_besideShift (p := (slabCurve d, slabField d))
    (q := (slabCurve c, slabField c)) hd' hc' contDiff_const contDiff_const hlone hl₀).trans
    (hM.trans (slabHomotopic_besideShift (p := (γβ, Wβ)) (q := (γα, Wα)) hβ hα contDiff_const hL
      hl₁ hl)))

/-- The slab band of a stack is homotopic to straight bands of the factors side by side with the
top ends exchanged, and this is straight. -/
theorem exists_slabHomotopic_stack (hc : IsBand false c) (hd : IsBand false d)
    (hs : IsBand false (stackBand c d))
    (heα : IsEndNumbering (slabTop c) (slabKey c) eα)
    (heβ : IsEndNumbering (slabTop d) (slabKey d) eβ)
    {γα Wα : Fin aα ⊕ Fin lα → ℝ → E} (hα : IsStraightBand eα γα Wα)
    (hα' : SlabHomotopic eα (slabCurve c, slabField c) (γα, Wα))
    {γβ Wβ : Fin aβ ⊕ Fin lβ → ℝ → E} (hβ : IsStraightBand eβ γβ Wβ)
    (hβ' : SlabHomotopic eβ (slabCurve d, slabField d) (γβ, Wβ)) :
    ∃ (e : Fin (aα + aβ) × Fin 2 ≃ Fin (nβ + nα) ⊕ Fin (mβ + mα)) (L : ℝ → ℝ),
      IsEndNumbering (slabTop (stackBand c d)) (slabKey (stackBand c d)) e ∧
      (∀ j, e (flipEnd ((besideEnds eβ eα).symm (.inl j))) = .inl j) ∧
      (∀ j k, j < k → slabFlag (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr j))) =
          slabFlag (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr k))) →
        tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr j)))) 0 <
          tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr k)))) 0) ∧
      (∀ j k, slabFlag (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr j))) = true →
          slabFlag (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr k))) = false →
        tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr j)))) 0 <
          tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr k)))) 0) ∧
      ContDiff ℝ ∞ L ∧ (∃ δ > 0, (∀ z < δ, L z = nβ) ∧ ∀ z > 1 - δ, L z = mβ) ∧
      IsLeftOf γβ (levelShift L γα) ∧
      IsStraightBand (besideEnds eβ eα) (besideShift L (γβ, Wβ) (γα, Wα)).1
        (besideShift L (γβ, Wβ) (γα, Wα)).2 ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop,
        IsStraightBand ((relabelEnd finAddFlip fun _ => false).trans e)
          (topBraidCurve (besideEnds eβ eα) η (fun p => tangleBoundaryPoint (e (flipEnd p)) 0)
            (pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p))
            (besideShift L (γβ, Wβ) (γα, Wα)).1)
          (topBraidField (besideEnds eβ eα) η (fun p => tangleBoundaryPoint (e (flipEnd p)) 0)
            (pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p))
            (besideShift L (γβ, Wβ) (γα, Wα)).1 (besideShift L (γβ, Wβ) (γα, Wα)).2) ∧
        SlabHomotopic ((relabelEnd finAddFlip fun _ => false).trans e)
          (stackCurves c d, stackFields c d)
          (topBraidCurve (besideEnds eβ eα) η (fun p => tangleBoundaryPoint (e (flipEnd p)) 0)
              (pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p))
              (besideShift L (γβ, Wβ) (γα, Wα)).1,
            topBraidField (besideEnds eβ eα) η (fun p => tangleBoundaryPoint (e (flipEnd p)) 0)
              (pushSigns K fun p => slabFlag (stackBand c d) (flipEnd p))
              (besideShift L (γβ, Wβ) (γα, Wα)).1 (besideShift L (γβ, Wβ) (γα, Wα)).2) := by
  obtain ⟨L, hL, hLδ, hl, hst⟩ := hβ.exists_beside hα
  obtain ⟨n, m, e, he, -⟩ := exists_isSlabBand_slab hs
  have htop := isRight_besideEnds hc hd heα heβ
  have hr : ∀ p, (e (flipEnd p)).isRight = (besideEnds eβ eα p).isRight := fun p =>
    (he.isRight_eq _).trans (htop p).symm
  have hle := endCount_le_of_isRight_eq (e₁ := (relabelEnd finAddFlip fun _ => false).trans e)
    (e₂ := besideEnds eβ eα) (fun p => hr p) fun p => rfl
  have hge := endCount_le_of_isRight_eq (e₂ := (relabelEnd finAddFlip fun _ => false).trans e)
    (e₁ := besideEnds eβ eα) (fun p => rfl) fun p => hr p
  obtain rfl : n = nβ + nα := le_antisymm hle.1 hge.1
  obtain rfl : m = mβ + mα := le_antisymm hle.2 hge.2
  -- the bottom ends keep their order
  choose g hg using fun j : Fin (nβ + nα) =>
    show ∃ k, e (flipEnd ((besideEnds eβ eα).symm (.inl j))) = .inl k from
      Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [hr]; simp))
  have hgm : StrictMono g := by
    intro j k hjk
    rcases lt_trichotomy (g j) (g k) with h | h | h
    · exact h
    · have : e (flipEnd ((besideEnds eβ eα).symm (.inl j))) =
          e (flipEnd ((besideEnds eβ eα).symm (.inl k))) := by rw [hg, hg, h]
      exact absurd (Sum.inl_injective ((besideEnds eβ eα).symm.injective
        ((relabelEnd finAddFlip fun _ => false).injective (e.injective this)))) hjk.ne
    · exfalso
      have hk := he.bottom_strictMono h
      simp only [← hg, e.symm_apply_apply] at hk
      have := stackBase_lt_of_key_lt hc hd hs
        (p := (besideEnds eβ eα).symm (.inl k)) (q := (besideEnds eβ eα).symm (.inl j))
        (by rw [← htop, ← htop]; simp) (fun h' => absurd h' (by rw [← htop]; simp)) hk
      linarith [(isSlabBand_stackBase hc hd heα heβ).bottom_strictMono hjk]
  have hbot : ∀ j, e (flipEnd ((besideEnds eβ eα).symm (.inl j))) = .inl j := fun j => by
    rw [hg, hgm.eq_id]; rfl
  -- the top ends
  choose f hf using fun j : Fin (mβ + mα) =>
    show ∃ k, e (flipEnd ((besideEnds eβ eα).symm (.inr j))) = .inr k from
      Sum.isRight_iff.1 (by rw [hr]; simp)
  have hlt : ∀ j k, slabKey (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr j))) <
      slabKey (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr k))) →
      tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr j)))) 0 <
        tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr k)))) 0 := fun j k h => by
    have hjk : f j < f k := he.top_strictMono.lt_iff_lt.1 (by
      simpa only [← hf, e.symm_apply_apply] using h)
    rw [hf, hf]
    simpa [tangleBoundaryPoint] using hjk
  have hsame : ∀ j k, j < k →
      slabFlag (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr j))) =
        slabFlag (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr k))) →
      tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr j)))) 0 <
        tangleBoundaryPoint (e (flipEnd ((besideEnds eβ eα).symm (.inr k)))) 0 := by
    intro j k hjk hflag
    refine hlt j k ?_
    have htp : ∀ j, slabTop (stackBand c d) (flipEnd ((besideEnds eβ eα).symm (.inr j))) = true :=
      fun j => by rw [← htop]; simp
    refine lt_of_not_ge fun hge => ?_
    rcases eq_or_lt_of_le hge with h | h
    · exact hjk.ne' (Sum.inr_injective ((besideEnds eβ eα).symm.injective
        ((relabelEnd finAddFlip fun _ => false).injective
          (slabKey_injective hs _ _ ((htp k).trans (htp j).symm) h))))
    · linarith [stackBase_lt_of_key_lt hc hd hs ((htp k).trans (htp j).symm)
        (fun _ => hflag.symm) h, (isSlabBand_stackBase hc hd heα heβ).top_strictMono hjk]
  refine ⟨e, L, he, hbot, hsame, fun j k h₁ h₂ => hlt j k (stack_key_lt_of_flag hc hd hs
      (by rw [← htop]; simp) (by rw [← htop]; simp) h₁ h₂), hL, hLδ, hl, hst, ?_⟩
  have hhom := slabHomotopic_stackBase hc hd heα heβ hα.toIsSlabBand hα' hβ.toIsSlabBand hβ' hL hl
  have hT : IsEndNumbering (fun p => (besideEnds eβ eα p).isRight)
      (fun p => if (besideEnds eβ eα p).isRight then tangleBoundaryPoint (e (flipEnd p)) 0
        else tangleBoundaryPoint (besideEnds eβ eα p) 0)
      ((relabelEnd finAddFlip fun _ => false).trans e) := by
    have key : ∀ x, (if (besideEnds eβ eα
          (((relabelEnd finAddFlip fun _ => false).trans e).symm x)).isRight then
          tangleBoundaryPoint
            (e (flipEnd (((relabelEnd finAddFlip fun _ => false).trans e).symm x))) 0
        else tangleBoundaryPoint (besideEnds eβ eα
          (((relabelEnd finAddFlip fun _ => false).trans e).symm x)) 0) =
        tangleBoundaryPoint x 0 := by
      intro x
      have hx : e (flipEnd (((relabelEnd finAddFlip fun _ => false).trans e).symm x)) = x := by
        simp [flipEnd]
      split_ifs with h
      · rw [hx]
      · obtain ⟨j, hj⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 h)
        have := hbot j
        rw [← hj, Equiv.symm_apply_apply, hx] at this
        exact congrArg (fun y => tangleBoundaryPoint y 0) this.symm
    exact ⟨hr, fun j k hjk => by simp only [key]; simpa [tangleBoundaryPoint] using hjk,
      fun j k hjk => by simp only [key]; simpa [tangleBoundaryPoint] using hjk⟩
  have hmono : StrictMono fun j : Fin (mβ + mα) => tangleBoundaryPoint
      (e (flipEnd (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inr j)))) 0 :=
    fun j k hjk => by simpa [flipEnd, tangleBoundaryPoint] using hjk
  filter_upwards [eventually_slabHomotopic_exchange hc hd hs heα heβ he,
    eventually_slabHomotopic_push hc hd hs heα heβ he
      (T := fun p => tangleBoundaryPoint (e (flipEnd p)) 0) hmono,
    hhom.eventually_topBraid (σ := fun p => slabFlag (stackBand c d) (flipEnd p)) hT hsame]
    with η hA hP hB
  filter_upwards [hB, eventually_gt_atTop (0 : ℝ)] with K hBK hK
  refine ⟨hst.topBraid hBK.1 hr fun p => ?_, (hA.trans (hP K hK)).trans hBK.2⟩
  cases h : (besideEnds eβ eα p).isRight
  · obtain ⟨j, hj⟩ := Sum.isLeft_iff.1
      (show (besideEnds eβ eα p).isLeft from Sum.not_isRight.1 (by simp [h]))
    have := hbot j
    rw [← hj, Equiv.symm_apply_apply] at this
    simp only [Bool.false_eq_true, if_false]
    exact congrArg (fun y => tangleBoundaryPoint y 0) this
  · simp [flipEnd]

end Canon.QuantumTrace
