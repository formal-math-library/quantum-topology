import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabTopBraidMotion
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.StackLayers

/-!
# A stack as an exchange of the squeezed factors

The slab band of a stack is homotopic, by changing the shift below the top face, to the squeezed
slab bands of the factors side by side with the top ends sheared to their places in the stack, and
these ends may then be pushed apart to the two sides and moved to any places in the same order.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.Bigon (Spot dom)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The shift is locally constant near the top, closer to a side than to the point left out. -/
lemma slabShift_eventually_eq {x y ye : ℝ} (hx : 1 / 2 < x) (hx' : x ≤ 1)
    (hy : |y - ye| < |ye| / 2) (h₁ : 1 - x < |y|) :
    ∀ᶠ q in 𝓝 (x, y), slabShift q = if ye < 0 then 0 else 1 := by
  have hy₀ : 0 < |y| := lt_of_le_of_lt (by linarith) h₁
  have hc : Continuous punctureDist := by unfold punctureDist; fun_prop
  have hd : punctureDist (x, y) < 4 * |y| := by
    rw [punctureDist, Real.sqrt_lt' (by positivity)]
    nlinarith [sq_abs y, mul_pos hy₀ hy₀]
  have he : 0 < |ye| := by linarith [abs_nonneg (y - ye)]
  filter_upwards [continuous_fst.continuousAt.eventually_const_lt hx,
    (hc.continuousAt).eventually_lt ((continuous_const.mul continuous_snd.abs).continuousAt) hd,
    (continuous_snd.abs).continuousAt.eventually_const_lt hy₀,
    ((continuous_snd.sub continuous_const).abs).continuousAt.eventually_lt_const
      (show |y - ye| < |ye| by linarith)] with q h1 h2 h3 h4
  rw [slabShift_eq_of_le h1.le h2.le (fun h => by rw [h] at h3; simp at h3)]
  have h4' := abs_lt.1 (show |q.2 - ye| < |ye| from h4)
  rcases lt_or_gt_of_ne (abs_pos.1 he) with hs | hs
  · rw [abs_of_neg hs] at h4'
    rw [if_pos hs, if_pos (show q.2 < 0 by linarith [h4'.2])]
  · rw [abs_of_pos hs] at h4'
    rw [if_neg (not_lt.2 hs.le), if_neg (not_lt.2 (show 0 ≤ q.2 by linarith [h4'.1]))]

variable {lα aα lβ aβ nα mα nβ mβ n m : ℕ} {c : Fin lα ⊕ Fin aα → ℝ → Spot × Spot}
  {d : Fin lβ ⊕ Fin aβ → ℝ → Spot × Spot}
  {eα : Fin aα × Fin 2 ≃ Fin nα ⊕ Fin mα} {eβ : Fin aβ × Fin 2 ≃ Fin nβ ⊕ Fin mβ}
  {e : Fin (aα + aβ) × Fin 2 ≃ Fin n ⊕ Fin m}

/-- The ends of a stack, the components of the lower factor first. -/
abbrev flipEnd (p : Fin (aβ + aα) × Fin 2) : Fin (aα + aβ) × Fin 2 :=
  relabelEnd finAddFlip (fun _ => false) p

/-- On each face the top flags of the juxtaposition and of the stack agree. -/
lemma isRight_besideEnds (hc : IsBand false c) (hd : IsBand false d)
    (heα : IsEndNumbering (slabTop c) (slabKey c) eα)
    (heβ : IsEndNumbering (slabTop d) (slabKey d) eβ) (p : Fin (aβ + aα) × Fin 2) :
    (besideEnds eβ eα p).isRight = slabTop (stackBand c d) (flipEnd p) := by
  obtain ⟨i, b⟩ := p
  obtain ⟨κ, hκ⟩ := (besideComponent aβ lβ aα lα).surjective (.inl i)
  have hz := (isSlabBand_stackBase hc hd heα heβ).end_height i b
  rw [tangleBoundaryPoint_two, ← hκ, (stackBase_component κ _).1] at hz
  have hz' : slabCurve (stackBand c d) (.inl (finAddFlip i)) ((b : ℕ) : ℝ) 2 =
      if (besideEnds eβ eα (i, b)).isRight then 1 else 0 := by
    rw [← hz]
    rcases κ with (j | j) | (j | j) <;> simp [besideComponent] at hκ <;> subst hκ <;>
      simp [slabCurve, slabPoint, stackBand, heightCoord, factorBand]
  simp only [flipEnd, relabelEnd, Equiv.prodShear_apply, Bool.false_eq_true, if_false,
    Equiv.refl_apply, slabTop, hz']
  cases (besideEnds eβ eα (i, b)).isRight <;> simp

/-- The slab band of a stack is homotopic to the squeezed factors side by side, sheared below the
top face to the places of the stack. -/
theorem eventually_slabHomotopic_exchange (hc : IsBand false c) (hd : IsBand false d)
    (hs : IsBand false (stackBand c d))
    (heα : IsEndNumbering (slabTop c) (slabKey c) eα)
    (heβ : IsEndNumbering (slabTop d) (slabKey d) eβ)
    (he : IsEndNumbering (slabTop (stackBand c d)) (slabKey (stackBand c d)) e) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      SlabHomotopic ((relabelEnd finAddFlip fun _ => false).trans e)
        (stackCurves c d, stackFields c d)
        (topBraidCurve (besideEnds eβ eα) η (fun p => slabKey (stackBand c d) (flipEnd p)) 0
            (stackBase c d).1,
          topBraidField (besideEnds eβ eα) η (fun p => slabKey (stackBand c d) (flipEnd p)) 0
            (stackBase c d).1 (stackBase c d).2) := by
  have hS : IsSlabBand ((relabelEnd finAddFlip fun _ => false).trans e) (stackCurves c d)
      (stackFields c d) := (isSlabBand_slab hs he).relabel
  have hB := isSlabBand_stackBase hc hd heα heβ
  obtain ⟨F, G, hF, hF₀⟩ := SlabHomotopic.refl (p := stackBase c d) hB
  -- a margin for the sides
  have hmargin : ∀ p, ∀ᶠ μ in 𝓝[>] (0 : ℝ), (besideEnds eβ eα p).isRight →
      2 * μ < |(stackBase c d).1 (.inl p.1) ((p.2 : ℕ) : ℝ) 1| := fun p => by
    by_cases hp : (besideEnds eβ eα p).isRight
    swap
    · exact .of_forall fun μ h => absurd h hp
    obtain ⟨h, f, -, -, -, ⟨h0, -⟩ | ⟨-, -, hy, -⟩⟩ := stack_end hc hd hs p
    · exact absurd (isRight_besideEnds hc hd heα heβ p ▸ hp) (by simp [flipEnd, h0])
    filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.2 hy))] with μ hμ _
    linarith [hμ.2]
  obtain ⟨μ, hμ, hμ₀⟩ :=
    ((eventually_all.2 hmargin).and eventually_mem_nhdsWithin).exists
  filter_upwards [hF.eventually_topZone hμ₀,
    Ioo_mem_nhdsGT (lt_min hμ₀ (show (0 : ℝ) < 1 / 4 by norm_num))] with η hzone hη
  have hη₁ := lt_min_iff.1 hη.2
  set φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let off : Fin (aβ + aα) ⊕ Fin (lβ + lα) → ℝ := fun k =>
    factorShift ((besideComponent aβ lβ aα lα).symm k)
  let f : ℝ → ℝ → ℝ × ℝ → ℝ := fun u r q =>
    φ u * (1 - braidProfile η q.2) * (2 * r - slabShift (q.2, q.1)) / 4
  let Φ : Fin (aβ + aα) ⊕ Fin (lβ + lα) → ℝ × E → E := fun k x =>
    slabShear 1 (1 - φ x.1 / 2) (f x.1 (off k)) x.2
  have hq : ∀ k, ∀ t ∈ slabTimes k,
      (stackCurves c d k t 2, stackCurves c d k t 1) ≠ ((1 : ℝ), (0 : ℝ)) := fun k t ht => by
    obtain ⟨κ, rfl⟩ := (besideComponent aβ lβ aα lα).surjective k
    rw [slabTimes_besideComponent] at ht
    obtain ⟨hm, -⟩ := factorBand_mem hc hd κ ht
    simpa [(stackCurves_component κ t).1, slabPoint, heightCoord, slabDomain] using
      stripSet_subset_slabDomain hm
  have hfd : ∀ u r, ∀ x : E, (x 2, x 1) ≠ ((1 : ℝ), (0 : ℝ)) →
      ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => f z.1 r z.2) (u, (x 1, x 2)) := by
    intro u r x hx
    have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => φ z.1 * (1 - braidProfile η z.2.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.sub ((contDiff_braidProfile η).comp (contDiff_snd.comp contDiff_snd)))
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => 2 * r - slabShift (z.2.2, z.2.1))
        (u, (x 1, x 2)) :=
      contDiffAt_const.sub (ContDiffAt.comp (g := slabShift)
        (f := fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.2.1)) (u, (x 1, x 2))
        (contDiffAt_slabShift hx)
        ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt)
    exact (h1.contDiffAt.mul h2).div_const 4
  have hfu : ∀ u r, ∀ x : E, (x 2, x 1) ≠ ((1 : ℝ), (0 : ℝ)) →
      DifferentiableAt ℝ (f u r) (x 1, x 2) := fun u r x hx =>
    (((hfd u r x hx).comp (f := fun q : ℝ × ℝ => (u, q)) (x 1, x 2)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
  have hΦ : ∀ k u, ∀ t ∈ slabTimes k, ContDiffAt ℝ ∞ (Φ k) (u, stackCurves c d k t) :=
    fun k u t ht => contDiffAt_slabShear (s := fun _ : ℝ × E => (1 : ℝ))
      (r := fun x : ℝ × E => 1 - φ x.1 / 2) (f := fun x : ℝ × E => f x.1 (off k))
      (x := fun x : ℝ × E => x.2) contDiffAt_const
      ((contDiff_const.sub
        ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const 2)).contDiffAt)
      contDiffAt_snd
      (ContDiffAt.comp (g := fun z : ℝ × (ℝ × ℝ) => f z.1 (off k) z.2)
        (f := fun z : (ℝ × E) × (ℝ × ℝ) => (z.1.1, z.2))
        ((u, stackCurves c d k t), (stackCurves c d k t 1, stackCurves c d k t 2))
        (hfd u (off k) _ (hq k t ht))
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  have hr : ∀ u, (1 : ℝ) - φ u / 2 ≠ 0 := fun u => by linarith [(hφ u).2]
  have hD : ∀ k u, ∀ t ∈ slabTimes k, ∀ v : E,
      fderiv ℝ (fun x => Φ k (u, x)) (stackCurves c d k t) v =
        !₂[v 0 + fderiv ℝ (f u (off k)) (stackCurves c d k t 1, stackCurves c d k t 2) (v 1, v 2),
          (1 - φ u / 2) * v 1, v 2] := fun k u t ht v => by
    show fderiv ℝ (slabShear 1 (1 - φ u / 2) (f u (off k))) _ v = _
    rw [(hasFDerivAt_slabShear (hfu u (off k) _ (hq k t ht))).2, one_mul]
  -- the first coordinates of the ends
  have hkey : ∀ u p, ∃ h g o : ℝ, h ∈ Ioo (0 : ℝ) 1 ∧ (o = 0 ∨ o = 1 / 2) ∧
      slabKey (stackBand c d) (flipEnd p) = (h / 2 + o + g) / 2 ∧
      Φ (.inl p.1) (u, stackCurves c d (.inl p.1) ((p.2 : ℕ) : ℝ)) 0 =
        (if slabTop (stackBand c d) (flipEnd p) then (h / 2 + o + g) / 2
          else (h / 2 + o + g) / 2 + φ u * o / 2) ∧
      (slabTop (stackBand c d) (flipEnd p) = false → g = 0) := fun u p => by
    obtain ⟨h, g, hh, -, hK, hcase⟩ := stack_end hc hd hs p
    refine ⟨h, g, off (.inl p.1), hh, factorShift_cases _, hK, ?_, fun hb => ?_⟩
    · have hZ : stackCurves c d (.inl p.1) ((p.2 : ℕ) : ℝ) 2 =
          if slabTop (stackBand c d) (flipEnd p) then 1 else 0 := by
        have := hS.end_height p.1 p.2
        rw [tangleBoundaryPoint_two, Equiv.trans_apply, he.isRight_eq] at this
        exact this
      have hX0 : stackCurves c d (.inl p.1) ((p.2 : ℕ) : ℝ) 0 =
          (h / 2 + off (.inl p.1) + g) / 2 := by
        rw [← hK]
        simp [stackCurves, relabelCurve, relabelTime, slabKey, relabelEnd]
      simp only [Φ, f, slabShear_zero, one_mul, hX0, hZ]
      cases slabTop (stackBand c d) (flipEnd p)
      · simp [(braid_eq_zero hη.1 (show (0 : ℝ) ≤ 1 - 7 * η / 8 by linarith [hη₁.2])).1]
        ring
      · simp [(braid_top hη.1 (show 1 - η / 8 ≤ (1 : ℝ) by linarith [hη.1])).1]
    · rcases hcase with ⟨-, hg⟩ | ⟨ht, -⟩
      exacts [hg, absurd (ht.symm.trans hb) (by simp)]
  have hband : ∀ u, IsSlabBand ((relabelEnd finAddFlip fun _ => false).trans e)
      (fun k t => Φ k (u, stackCurves c d k t))
      fun k t => fderiv ℝ (fun x => Φ k (u, x)) (stackCurves c d k t) (stackFields c d k t) := by
    intro u
    refine hS.map (fun k t ht => (hΦ k u t ht).comp _ (contDiffAt_const.prodMk contDiffAt_id))
      (fun k x => slabShear_two _ _ _ x)
      (fun k t ht => injective_fderiv_slabShear one_ne_zero (hr u)
        (hfu u (off k) _ (hq k t ht))) (fun k k' s hs' t ht heq => ?_) ?_ fun i b => ?_
    · obtain ⟨κ, rfl⟩ := (besideComponent aβ lβ aα lα).surjective k
      obtain ⟨κ', rfl⟩ := (besideComponent aβ lβ aα lα).surjective k'
      rw [slabTimes_besideComponent] at hs' ht
      have hh := (factorBand_mem hc hd κ hs').2
      have hh' := (factorBand_mem hc hd κ' ht).2
      have ho := factorShift_cases κ
      have ho' := factorShift_cases κ'
      rw [(stackCurves_component κ s).1, (stackCurves_component κ' t).1] at heq ⊢
      generalize factorBand c d κ s = q at hh heq ⊢
      generalize factorBand c d κ' t = q' at hh' heq ⊢
      have h1 := congrArg (fun x : E => x 1) heq
      have h2 := congrArg (fun x : E => x 2) heq
      have h0 := congrArg (fun x : E => x 0) heq
      simp [Φ, f, off, slabPoint, heightCoord, hr u] at h0 h1 h2
      rw [h1, h2] at h0
      have hg : 0 ≤ φ u * (1 - braidProfile η q'.1.1) :=
        mul_nonneg (hφ u).1 (by linarith [(braidProfile_mem η q'.1.1).2])
      rcases ho with h | h <;> rcases ho' with h' | h' <;> simp only [h, h'] at h0
      any_goals exfalso; linarith [hh.1, hh.2, hh'.1, hh'.2]
      all_goals
        ext j
        fin_cases j <;> simp [slabPoint, heightCoord, h1, h2, h, h']
        linarith
    · refine ⟨fun p => rfl, fun j k hjk => ?_, fun j k hjk => ?_⟩
      · obtain ⟨h, g, o, hh, ho, hK, hΦ', hg⟩ :=
          hkey u (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inl j))
        obtain ⟨h', g', o', hh', ho', hK', hΦ'', hg'⟩ :=
          hkey u (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inl k))
        have hb : ∀ j, slabTop (stackBand c d)
            (flipEnd (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inl j))) = false :=
          fun j => by rw [← he.isRight_eq]; simp
        have hlt' : slabKey (stackBand c d) _ < slabKey (stackBand c d) _ :=
          he.bottom_strictMono hjk
        simp only [comp_apply, hΦ', hΦ'', hb, Bool.false_eq_true, if_false]
        simp only [hg (hb j), hg' (hb k), add_zero] at hK hK' ⊢
        have hlt'' : (h / 2 + o) / 2 < (h' / 2 + o') / 2 := by
          rw [← hK, ← hK']
          simpa [flipEnd] using hlt'
        rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;>
          nlinarith [hh.1, hh.2, hh'.1, hh'.2, (hφ u).1]
      · obtain ⟨h, g, o, hh, ho, hK, hΦ', hg⟩ :=
          hkey u (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inr j))
        obtain ⟨h', g', o', hh', ho', hK', hΦ'', hg'⟩ :=
          hkey u (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inr k))
        have hb : ∀ j, slabTop (stackBand c d)
            (flipEnd (((relabelEnd finAddFlip fun _ => false).trans e).symm (.inr j))) = true :=
          fun j => by rw [← he.isRight_eq]; simp
        have hlt' : slabKey (stackBand c d) _ < slabKey (stackBand c d) _ :=
          he.top_strictMono hjk
        simp only [comp_apply, hΦ', hΦ'', hb, if_true]
        rw [← hK, ← hK']
        simpa [flipEnd] using hlt'
    · obtain ⟨a, ha, hv⟩ := hs.vertical (finAddFlip i) (finTwoEquiv b)
      rw [← natCast_fin_two] at hv
      show fderiv ℝ (fun x => Φ (.inl i) (u, x)) _ _ 1 < fderiv ℝ (fun x => Φ (.inl i) (u, x)) _ _ 0
      have hbI : ((b : ℕ) : ℝ) ∈ slabTimes (a := aβ + aα) (l := lβ + lα) (.inl i) :=
        natCast_fin_two_mem b
      rw [hD _ _ _ hbI]
      simp [stackFields, relabelCurve, relabelTime, slabField, slabVector, hv, Prod.mk_zero_zero,
        ha]
  obtain ⟨F', G', hF', hF'₀⟩ := SlabHomotopic.refl (p := (stackCurves c d, stackFields c d)) hS
  have hfam : IsSlabFamily ((relabelEnd finAddFlip fun _ => false).trans e)
      (fun k p => Φ k (p.1, stackCurves c d k p.2))
      fun k p => fderiv ℝ (fun x => Φ k (p.1, x)) (stackCurves c d k p.2)
        (stackFields c d k p.2) :=
    IsSlabFamily.map (F := fun k p => stackCurves c d k p.2)
      (G := fun k p => stackFields c d k p.2)
      ⟨fun k => (hS.smooth k).comp contDiff_snd.contDiffOn fun p hp => hp.2,
        fun k => (hS.smooth_field k).comp contDiff_snd.contDiffOn fun p hp => hp.2, fun _ => hS⟩
      (fun k p hp => hΦ k p.1 p.2 hp.2) hband
  refine ⟨_, _, hfam, fun k t ht => ⟨?_, ?_⟩⟩
  · have hz : φ 0 = 0 := Real.smoothTransition.zero
    have hf₀ : ∀ r, f 0 r = fun _ => 0 := fun r => funext fun q => by simp [f, hz]
    refine ⟨?_, ?_⟩
    · ext j; fin_cases j <;> simp [Φ, hf₀, hz, slabShear]
    · rw [hD _ _ _ ht]
      ext j; fin_cases j <;> simp [hf₀, hz]
  obtain ⟨κ, rfl⟩ := (besideComponent aβ lβ aα lα).surjective k
  rw [slabTimes_besideComponent] at ht
  set q := factorBand c d κ t with hqdef
  obtain ⟨hmem, hh⟩ := factorBand_mem hc hd κ ht
  obtain ⟨e₁, e₂⟩ := stackCurves_component (c := c) (d := d) κ t
  obtain ⟨b₁, b₂⟩ := stackBase_component (c := c) (d := d) κ t
  rw [← slabTimes_besideComponent] at ht
  rw [hD _ _ _ ht]
  have ho : off (besideComponent aβ lβ aα lα κ) = factorShift κ := by simp [off]
  have hone : φ 1 = 1 := Real.smoothTransition.one
  -- the differential of the change of shift
  have hdf : ∀ v : ℝ × ℝ, fderiv ℝ (f 1 (factorShift κ)) (q.1.2.1, q.1.1) v =
      (-(deriv (braidProfile η) q.1.1 * v.2) * (2 * factorShift κ - slabShift (q.1.1, q.1.2.1)) -
        (1 - braidProfile η q.1.1) * fderiv ℝ slabShift (q.1.1, q.1.2.1) (v.2, v.1)) / 4 := by
    intro v
    have hne : ((q.1.1, q.1.2.1) : ℝ × ℝ) ≠ ((1 : ℝ), (0 : ℝ)) := stripSet_subset_slabDomain hmem
    have hsw : HasFDerivAt (fun z : ℝ × ℝ => (z.2, z.1))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (q.1.2.1, q.1.1) := hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (q.1.2.1, q.1.1) := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hb : HasDerivAt (braidProfile η) (deriv (braidProfile η) q.1.1) q.1.1 :=
      ((contDiff_braidProfile η).differentiable (by simp) q.1.1).hasDerivAt
    have h1 := (hb.comp_hasFDerivAt (q.1.2.1, q.1.1) hsnd).const_sub 1
    have h2 := (((contDiffAt_slabShift hne).differentiableAt (by simp)).hasFDerivAt.comp
      (q.1.2.1, q.1.1) hsw).const_sub (2 * factorShift κ)
    have h3 := (h1.mul h2).const_mul (1 / 4 : ℝ)
    have : f 1 (factorShift κ) = fun z => 1 / 4 * ((1 - braidProfile η z.2) *
        (2 * factorShift κ - slabShift (z.2, z.1))) := funext fun z => by simp [f, hone]; ring
    rw [this]
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h3.fderiv).trans ?_
    simp
    ring
  have hY : stackCurves c d (besideComponent aβ lβ aα lα κ) t 1 = q.1.2.1 := by
    simp [e₁, slabPoint, heightCoord, ← hqdef]
  have hZ : stackCurves c d (besideComponent aβ lβ aα lα κ) t 2 = q.1.1 := by
    simp [e₁, slabPoint, heightCoord, ← hqdef]
  simp only [ho, hY, hZ, hdf]
  -- below the exchange, or near an end where the shift is constant
  by_cases hlow : q.1.1 < 1 - 7 * η / 8
  · have hτ := (braid_eq_zero hη.1 hlow.le).1
    have hτ' : deriv (braidProfile η) q.1.1 = 0 := by
      rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (eventually_of_mem (Iio_mem_nhds hlow)
        fun z hz => (braid_eq_zero hη.1 (le_of_lt hz)).1)]
      simp
    have hbc : topBraidCurve (besideEnds eβ eα) η (fun p => slabKey (stackBand c d) (flipEnd p)) 0
          (stackBase c d).1 (besideComponent aβ lβ aα lα κ) t =
          (stackBase c d).1 (besideComponent aβ lβ aα lα κ) t ∧
        topBraidField (besideEnds eβ eα) η (fun p => slabKey (stackBand c d) (flipEnd p)) 0
          (stackBase c d).1 (stackBase c d).2 (besideComponent aβ lβ aα lα κ) t =
          (stackBase c d).2 (besideComponent aβ lβ aα lα κ) t := by
      have hz : (stackBase c d).1 (besideComponent aβ lβ aα lα κ) t 2 < 1 - 7 * η / 8 := by
        simpa [b₁] using hlow
      generalize besideComponent aβ lβ aα lα κ = k at hz
      rcases k with i | i
      · simp [topBraidCurve, topBraidField, endShear_eq_zero hη.1 _ _ hz]
      · exact ⟨rfl, rfl⟩
    simp only [hbc.1, hbc.2, b₁, b₂]
    simp only [Φ, e₁, e₂, ho]
    constructor <;> ext j <;> fin_cases j <;>
      simp [slabPoint, slabVector, heightCoord, slabShear, f, hone, hτ, hτ', ← hqdef] <;>
      ring
  have hzone0 := hzone 0 ⟨le_rfl, zero_le_one⟩
  have hbase : ∀ k t, t ∈ slabTimes k → F k (0, t) = (stackBase c d).1 k t := fun k t ht =>
    (hF₀ k t ht).1.1
  obtain ⟨i, hi⟩ : ∃ i, besideComponent aβ lβ aα lα κ = .inl i := by
    rcases hk : besideComponent aβ lβ aα lα κ with i | i
    · exact ⟨i, rfl⟩
    · exfalso
      have := hzone0.2 i t
      rw [hbase _ _ (hk ▸ ht), ← hk, b₁] at this
      simp at this
      linarith [hη.1, not_lt.1 hlow]
  rw [hi] at ht b₁ b₂ ho e₁ e₂ ⊢
  have htI : t ∈ Icc (0 : ℝ) 1 := ht
  obtain ⟨b, hbr, hb, hclose⟩ := hzone0.1 i t htI (by
    rw [hbase _ _ ht, b₁]; simp; linarith [hη.1, not_lt.1 hlow])
  have hclose1 := hclose 1
  rw [hbase _ _ ht, hbase _ _ (natCast_fin_two_mem b), b₁] at hclose1
  obtain ⟨h, g, -, hX, hK, ⟨hb0, -⟩ | ⟨-, hg, hy, hflag⟩⟩ := stack_end hc hd hs (i, b)
  · exact absurd (isRight_besideEnds hc hd heα heβ (i, b) ▸ hbr) (by simp [flipEnd, hb0])
  simp only at hX hK hy hflag
  set Ye := (stackBase c d).1 (.inl i) ((b : ℕ) : ℝ) 1
  have hμ' := hμ (i, b) hbr
  simp at hclose1
  have hev := slabShift_eventually_eq (x := q.1.1) (y := q.1.2.1) (ye := 2 * Ye)
    (by linarith [not_lt.1 hlow]) hmem.1.2
    (by
      rw [show q.1.2.1 - 2 * Ye = 2 * (q.1.2.1 / 2 - Ye) by ring, abs_mul, abs_mul, abs_two]
      linarith)
    (by
      have h₁ : |Ye| - |q.1.2.1 / 2| ≤ |q.1.2.1 / 2 - Ye| := by
        rw [abs_sub_comm (q.1.2.1 / 2)]; exact abs_sub_abs_le_abs_sub _ _
      rw [abs_div, abs_two] at h₁
      linarith [not_lt.1 hlow, hη₁.1, hη.1])
  have hg' : g = if 2 * Ye < 0 then 0 else 1 := by
    rw [hg]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [hflag]
    constructor <;> intro h <;> linarith
  have hχ : slabShift (q.1.1, q.1.2.1) = g := hev.self_of_nhds.trans hg'.symm
  have hχ' : fderiv ℝ slabShift (q.1.1, q.1.2.1) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => if 2 * Ye < 0 then (0 : ℝ) else 1) hev]
    simp
  set o := factorShift ((besideComponent aβ lβ aα lα).symm (.inl i)) with hodef
  have ho₂ : factorShift κ = o := by simp [hodef, ← hi]
  have hcoef : slabKey (stackBand c d) (flipEnd (i, b)) -
      (stackBase c d).1 (.inl i) ((b : ℕ) : ℝ) 0 = (g - 2 * o) / 4 := by
    show slabKey _ (relabelEnd finAddFlip (fun _ => false) (i, b)) - _ = _
    rw [hK, hX]; ring
  have hsd : shearData (besideEnds eβ eα) (fun p => slabKey (stackBand c d) (flipEnd p)) 0
      (stackBase c d).1 i t = ((g - 2 * o) / 4, 0) := by
    rw [shearData_eq hb, if_pos hbr, hcoef]; rfl
  simp only [topBraidCurve, topBraidField, hsd, Φ, e₁, e₂, b₁, b₂, ho, ho₂]
  constructor <;> ext j <;> fin_cases j <;>
    simp [slabPoint, slabVector, heightCoord, slabShear, f, hone, endShear, endShearDeriv,
      hχ, hχ', ← hqdef] <;>
    ring

end Canon.QuantumTrace
