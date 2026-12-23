import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPlanar
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EmbeddedValue

/-!
# The value of a layer

A slab band of arcs whose front projection is embedded and whose field is the line of sight near
the ends is straightened over the straightened planar band of its projection, with the same normal
coordinates. So it has the weights of its matching times the curl factor to the power of the turns
of these coordinates, and the weights alone when its field is the line of sight.

## Main results

* `Canon.IsSlabBand.exists_straight_front`
* `Canon.QuantumTrace.slabValue_eq_of_front`
-/

noncomputable section

open scoped Real
open Set Filter Topology Complex

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin 0 → ℝ → E}

section

open scoped ContDiff

/-- A band with embedded front and the line of sight as field near its ends is homotopic to a
straight band with embedded front and the same normal coordinates. -/
theorem IsSlabBand.exists_straight_front (h : IsSlabBand e γ W)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ (.inl i) s 0 = γ (.inl j) t 0 → γ (.inl i) s 2 = γ (.inl j) t 2 → i = j ∧ s = t)
    (himm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      frontProjection (derivWithin (γ (.inl i)) (Icc 0 1) t) ≠ 0) {η : ℝ} (hη : 0 < η)
    (hsight : ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, slabEndParam b t ≤ η →
      W (.inl i) t = sightVector) :
    ∃ (γ' W' : Fin a ⊕ Fin 0 → ℝ → E) (hs : IsStraightBand e γ' W'),
      SlabHomotopic e (γ, W) (γ', W') ∧ hs.tangle.IsGeneric ∧
      (∀ x y, x.2 ∈ hs.tangle.domain x.1 → y.2 ∈ hs.tangle.domain y.1 →
        hs.tangle.Meets x y → x = y) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, frontNormalCoord (deriv (γ' (.inl i)) t) (W' (.inl i) t) =
        frontNormalCoord (derivWithin (γ (.inl i)) (Icc 0 1) t) (W (.inl i) t) := by
  classical
  set η₁ := min η (1 / 4)
  have hη₁ : 0 < η₁ ∧ η₁ ≤ η ∧ η₁ ≤ 1 / 4 :=
    ⟨lt_min hη (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hends : ∀ i (b : Fin 2), W (.inl i) ((b : ℕ) : ℝ) = sightVector := fun i b =>
    hsight i b _ (hbI b) (by simpa using hη.le)
  -- the planar band of the projection
  set L : E →L[ℝ] E := (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
  have hL : ∀ v, L v 0 = v 0 ∧ L v 1 = 0 ∧ L v 2 = v 2 := fun v => by simp [L]
  set p : Fin a ⊕ Fin 0 → ℝ → E := fun c t => L (γ c t)
  have hp : IsPlanarBand e p := by
    refine ⟨?_, fun c t _ => (hL _).2.1⟩
    exact
    { smooth := fun c => L.contDiff.comp_contDiffOn (h.smooth c)
      smooth_field := fun c => contDiffOn_const
      periodic := fun i => i.elim0
      periodic_field := fun i => i.elim0
      independent := by
        rintro (i | i) t ht
        swap
        · exact i.elim0
        have hd : derivWithin (p (.inl i)) (slabTimes (l := 0) (.inl i)) t =
            L (derivWithin (γ (.inl i)) (slabTimes (l := 0) (.inl i)) t) :=
          (L.hasFDerivAt.comp_hasDerivWithinAt t
            ((h.smooth (.inl i)).differentiableOn (by simp) t ht).hasDerivWithinAt).derivWithin
            (uniqueDiffOn_slabTimes _ t ht)
        rw [hd]
        refine LinearIndependent.pair_iff.2 fun r s hrs => ?_
        have e0 := congrArg (fun x : E => x 0) hrs
        have e1 := congrArg (fun x : E => x 1) hrs
        have e2 := congrArg (fun x : E => x 2) hrs
        simp [sightVector, (hL _).1, (hL _).2.1, (hL _).2.2] at e0 e1 e2
        have hr : r = 0 := by
          by_contra hr
          exact himm i t ht (Prod.ext (e0.resolve_left hr) (e2.resolve_left hr))
        exact ⟨hr, e1⟩
      eq_imp := by
        rintro (i | i) (j | j) s hs t ht he <;> (try exact i.elim0) <;> (try exact j.elim0)
        obtain ⟨rfl, rfl⟩ := hinj i j s hs t ht
          (by simpa [p, (hL _).1] using congrArg (fun x : E => x 0) he)
          (by simpa [p, (hL _).2.2] using congrArg (fun x : E => x 2) he)
        exact ⟨rfl, .inl rfl⟩
      arc_mem_slab := fun i t ht => by rw [(hL _).2.2]; exact h.arc_mem_slab i t ht
      circle_mem_slab := fun i => i.elim0
      end_height := fun i b => by rw [(hL _).2.2]; exact h.end_height i b
      bottom_strictMono := fun j k hjk => by
        simp only [p, (hL _).1]; exact h.bottom_strictMono hjk
      top_strictMono := fun j k hjk => by simp only [p, (hL _).1]; exact h.top_strictMono hjk
      transverse := fun i b => by
        have hd := (L.hasFDerivAt.comp_hasDerivWithinAt ((b : ℕ) : ℝ)
            ((h.smooth (.inl i)).differentiableOn (by simp) _ (hbI b)).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_slabTimes (l := 0) (.inl i) _ (hbI b))
        show 0 < _ * (_ * derivWithin (L ∘ γ (.inl i)) (slabTimes (l := 0) (.inl i)) _ 2)
        rw [hd, (hL _).2.2]
        exact h.transverse i b
      end_field := fun i b => by simp [sightVector] }
  -- the second coordinate cut off near the ends, over planar families
  set y : ℝ → Fin a ⊕ Fin 0 → ℝ → ℝ := fun r c t =>
    (1 - ∑ b : Fin 2, shiftWeight η₁ r b t) * γ c t 1
  have hyself : ∀ r c t, (∀ b, η₁ / 2 ≤ slabEndParam b t) → y r c t = γ c t 1 := fun r c t hb => by
    simp [y, fun b => shiftWeight_eq_zero (r := r) hη₁.1 (hb b)]
  have hy1 : ∀ c b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t ≤ η₁ / 4 → y 1 c t = 0 := by
    intro c b t ht hb
    simp only [y]
    rw [Finset.sum_eq_single b (fun b' _ hne => ?_) (by simp), shiftWeight_eq hη₁.1 hb, sub_self,
      zero_mul]
    exact shiftWeight_eq_zero hη₁.1
      (by linarith [slabEndParam_add_slabEndParam hne t, hη₁.1, hη₁.2.2])
  set e₁ : E := EuclideanSpace.single (1 : Fin 3) 1
  have hlift : ∀ (F : Fin a ⊕ Fin 0 → ℝ × ℝ → E) (r : ℝ → ℝ),
      (∀ c, ContDiffOn ℝ ∞ (F c) (univ ×ˢ slabTimes c)) →
      (∀ u, IsPlanarBand e fun c t => F c (u, t)) → ContDiff ℝ ∞ r →
      (∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, η₁ / 4 ≤ slabEndParam b t) →
        F (.inl i) (u, t) = p (.inl i) t) →
      IsSlabFamily e (fun c x => F c x + y (r x.1) c x.2 • e₁) (fun c x => W c x.2) := by
    intro F r hF hplan hr hout
    have hys : ∀ c, ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => y (r x.1) c x.2) (univ ×ˢ slabTimes c) := by
      intro c
      refine ((contDiff_const.sub (ContDiff.sum fun b _ => ?_)).contDiffOn).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn (h.smooth c)).comp
          contDiff_snd.contDiffOn fun _ hx => hx.2)
      exact (hr.comp contDiff_fst).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
        ((contDiff_const.mul ((contDiff_slabEndParam b).comp contDiff_snd)).div_const η₁)))
    have hsm : ∀ c, ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => F c x + y (r x.1) c x.2 • e₁)
        (univ ×ˢ slabTimes c) := fun c => (hF c).add ((hys c).smul contDiffOn_const)
    refine ⟨hsm, fun c => (h.smooth_field c).comp contDiff_snd.contDiffOn fun _ hx => hx.2,
      fun u => (hplan u).lift (fun c => (hsm c).comp
        ((contDiff_const (c := u)).prodMk contDiff_id).contDiffOn fun t ht => ⟨mem_univ _, ht⟩)
        h.smooth_field (fun i t _ => ⟨by simp [e₁], by simp [e₁]⟩) (fun i t ht => ?_) hends⟩
    by_cases hb : ∃ b, slabEndParam b t ≤ η₁
    · obtain ⟨b, hb⟩ := hb
      exact .inl (hsight i b t ht (hb.trans hη₁.2.1))
    push Not at hb
    right
    have hev : (fun s => F (.inl i) (u, s) + y (r u) (.inl i) s • e₁) =ᶠ[𝓝[Icc 0 1] t]
        γ (.inl i) := by
      filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => nhdsWithin_le_nhds
        (continuousAt_const.eventually_lt (contDiff_slabEndParam b).continuous.continuousAt
          (hb b))] with s hs hs'
      rw [hout u i s hs fun b => by linarith [hs' b, hη₁.1],
        hyself _ _ _ fun b => by linarith [hs' b, hη₁.1]]
      ext j
      fin_cases j <;> simp [p, e₁, (hL _).1, (hL _).2.1, (hL _).2.2]
    rw [hev.derivWithin_eq (hev.self_of_nhdsWithin ht)]
    exact h.independent (.inl i) t ht
  have hρ : 0 < η₁ / 4 := by linarith [hη₁.1]
  obtain ⟨γ₁, γ₂, ⟨F, hF, hFp, hFe, hFout, -⟩, ⟨F', hF', hF'p, hF'e, hF'out, -⟩, hs₂, hp₂⟩ :=
    hp.exists_straight hρ
  have hout₁ : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, η₁ / 4 ≤ slabEndParam b t) →
      F' (.inl i) (u, t) = p (.inl i) t := fun u i t ht hb => by
    rw [hF'out u i t hb, ← (hFe (.inl i) t ht).2]
    exact hFout 1 i t hb
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have H₁ := hlift (fun c x => p c x.2) σ
    (fun c => (hp.band.smooth c).comp contDiff_snd.contDiffOn fun _ hx => hx.2) (fun _ => hp)
    Real.smoothTransition.contDiff fun _ _ _ _ _ => rfl
  have H₂ := hlift F (fun _ => 1) hF hFp contDiff_const fun u i t _ hb => hFout u i t hb
  have H₃ := hlift F' (fun _ => 1) hF' hF'p contDiff_const hout₁
  set g : Fin a ⊕ Fin 0 → ℝ → E := fun c t => γ₂ c t + y 1 c t • e₁
  set γ' := extendEnds e g
  set W' := extendSlabField W
  have hg : IsSlabBand e g W := (H₃.band 1).congr
    (fun c t ht => congrArg (· + y 1 c t • e₁) (hF'e c t ht).2.symm) fun c t _ => rfl
  obtain ⟨η₂, hη₂, hst⟩ := hs₂.straight
  set η' := min η₂ (η₁ / 4)
  have hη' : 0 < η' ∧ η' ≤ η₂ ∧ η' ≤ η₁ / 4 :=
    ⟨lt_min hη₂ hρ, min_le_left _ _, min_le_right _ _⟩
  have hwin : ∀ i (b : Fin 2) t, t ∈ Icc (0 : ℝ) 1 → |t - ((b : ℕ) : ℝ)| < η' →
      g (.inl i) t = endLine (e (i, b)) (slabEndParam b t) ∧ W (.inl i) t = sightVector := by
    intro i b t ht hb
    have hs := slabEndParam_le_of_abs hb
    exact ⟨by simp [g, hy1 _ b t ht (hs.trans hη'.2.2), (hst i b t (hb.trans_le hη'.2.1)).1],
      hsight i b t ht (hs.trans (by linarith [hη'.2.2, hη₁.2.1, hη₁.1]))⟩
  have habs0 : ∀ t ∈ Ico (0 : ℝ) η', |t - (((0 : Fin 2) : ℕ) : ℝ)| < η' := fun t ht => by
    simpa [abs_of_nonneg ht.1] using ht.2
  have habs1 : ∀ t ∈ Ioc (1 - η') 1, |t - (((1 : Fin 2) : ℕ) : ℝ)| < η' := fun t ht => by
    simp only [Fin.val_one, Nat.cast_one]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hlt : η' < 1 / 2 := by linarith [hη'.2.2, hη₁.2.2]
  have hsm : ∀ c, ContDiff ℝ ∞ (γ' c) ∧ ContDiff ℝ ∞ (W' c) := by
    rintro (i | i)
    swap
    · exact i.elim0
    have hincl : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
    have hI0 : ∀ t ∈ Ico (0 : ℝ) η', t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨ht.1, by linarith [ht.2]⟩
    have hI1 : ∀ t ∈ Ioc (1 - η') 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    exact
      ⟨(contDiff_extension ((hg.smooth (.inl i)).comp contDiff_snd.contDiffOn fun _ hx => hx.2)
        ((contDiff_endLine (e (i, 0))).comp ((contDiff_slabEndParam 0).comp contDiff_snd))
        ((contDiff_endLine (e (i, 1))).comp ((contDiff_slabEndParam 1).comp contDiff_snd))
        hη'.1 hlt (fun _ t ht => (hwin i 0 t (hI0 t ht) (habs0 t ht)).1)
        fun _ t ht => (hwin i 1 t (hI1 t ht) (habs1 t ht)).1).comp hincl,
      (contDiff_extension ((h.smooth_field (.inl i)).comp contDiff_snd.contDiffOn fun _ hx => hx.2)
        contDiff_const contDiff_const hη'.1 hlt
        (fun _ t ht => (hwin i 0 t (hI0 t ht) (habs0 t ht)).2)
        fun _ t ht => (hwin i 1 t (hI1 t ht) (habs1 t ht)).2).comp hincl⟩
  have hs : IsStraightBand e γ' W' := by
    refine ⟨hg.congr (fun c => extendEnds_eqOn c) (fun c => extendSlabField_eqOn c),
      fun c => (hsm c).1, fun c => (hsm c).2, η', hη'.1, fun i b t ht => ?_⟩
    have ht' := abs_lt.1 ht
    show extendEnds e g (.inl i) t = _ ∧ extendSlabField W (.inl i) t = _
    simp only [extendEnds, extendSlabField]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at ht'
      simp only [if_neg (show ¬ 1 < t by linarith)]
      by_cases h0 : t < 0
      · simp [h0]
      · simp only [if_neg h0]
        exact hwin i 0 t ⟨not_lt.1 h0, by linarith⟩ ht
    · simp only [Fin.val_one, Nat.cast_one] at ht'
      simp only [if_neg (show ¬ t < 0 by linarith)]
      by_cases h1 : 1 < t
      · simp [h1]
      · simp only [if_neg h1]
        exact hwin i 1 t ⟨by linarith, not_lt.1 h1⟩ ht
  have hfront : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      γ' (.inl i) t 0 = γ₂ (.inl i) t 0 ∧ γ' (.inl i) t 2 = γ₂ (.inl i) t 2 := fun i t ht => by
    rw [show γ' (.inl i) t = g (.inl i) t from extendEnds_eqOn _ ht]
    simp [g, e₁]
  have hhom : SlabHomotopic e (γ, W) (γ', W') := by
    refine SlabHomotopic.trans (q := (fun c t => p c t + y (σ 1) c t • e₁, W))
      ⟨_, _, H₁, fun c t _ => ⟨⟨?_, rfl⟩, rfl, rfl⟩⟩
      (SlabHomotopic.trans (q := (fun c t => F c (1, t) + y 1 c t • e₁, W))
        ⟨_, _, H₂, fun c t ht => ⟨⟨?_, rfl⟩, rfl, rfl⟩⟩
        ⟨_, _, H₃, fun c t ht => ⟨⟨?_, rfl⟩, ?_, (extendSlabField_eqOn c ht).symm⟩⟩)
    · ext j
      fin_cases j <;>
        simp [p, e₁, y, hσ0, shiftWeight, (hL _).1, (hL _).2.1, (hL _).2.2]
    · simp [(hFe c t ht).1, hσ1]
    · simp [(hF'e c t ht).1, (hFe c t ht).2]
    · show F' c (1, t) + y 1 c t • e₁ = γ' c t
      rw [show γ' c t = g c t from extendEnds_eqOn c ht]
      simp [g, (hF'e c t ht).2]
  obtain ⟨hgen, hmeet⟩ := hp₂.isGeneric_lift hs hfront
  refine ⟨γ', W', hs, hhom, hgen, hmeet, fun i t ht => ?_⟩
  rw [show W' (.inl i) t = W (.inl i) t from extendSlabField_eqOn _ ht]
  by_cases hb : ∃ b, slabEndParam b t ≤ η₁
  · obtain ⟨b, hb⟩ := hb
    have hI : ∀ v : E, frontProjection v ≠ 0 → frontNormalCoord v sightVector = I := fun v hv => by
      have := Tangle.frontNormalCoord_angle hv (π / 2) 0
      simpa [exp_pi_div_two_mul_I] using this
    rw [hsight i b t ht (hb.trans hη₁.2.1), hI _ (himm i t ht),
      hI _ (hs.frontProjection_deriv_ne_zero hgen (.inl i) ht)]
  push Not at hb
  have hev : γ' (.inl i) =ᶠ[𝓝[Icc 0 1] t] γ (.inl i) := by
    filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => nhdsWithin_le_nhds
      (continuousAt_const.eventually_lt (contDiff_slabEndParam b).continuous.continuousAt
        (hb b))] with s hs' hsb
    rw [show γ' (.inl i) s = g (.inl i) s from extendEnds_eqOn _ hs']
    have hout : ∀ b, η₁ / 4 ≤ slabEndParam b s := fun b => by linarith [hsb b, hη₁.1]
    simp only [g]
    rw [← (hF'e (.inl i) s hs').2, hout₁ 1 i s hs' hout,
      hyself _ _ _ fun b => by linarith [hsb b, hη₁.1]]
    ext j
    fin_cases j <;> simp [p, e₁, (hL _).1, (hL _).2.1, (hL _).2.2]
  rw [← hs.derivWithin_eq (.inl i) ht]
  exact congrArg (fun v => frontNormalCoord v _)
    (hev.derivWithin_eq (hev.self_of_nhdsWithin ht))

end

namespace QuantumTrace

open Tangle

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- A band with embedded front and the line of sight near its ends has the weights of its matching
times the curl factor to the power of the turns of its normal coordinates. -/
theorem slabValue_eq_of_front (h : IsSlabBand e γ W)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ (.inl i) s 0 = γ (.inl j) t 0 → γ (.inl i) s 2 = γ (.inl j) t 2 → i = j ∧ s = t)
    (himm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      frontProjection (derivWithin (γ (.inl i)) (Icc 0 1) t) ≠ 0) {η : ℝ} (hη : 0 < η)
    (hsight : ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, slabEndParam b t ≤ η →
      W (.inl i) t = sightVector) (P : PlanarMatching n m)
    (hP : ∀ i, P.partner (e (i, 0)) = e (i, 1)) (k : Fin a → ℤ)
    (hlog : ∀ i, ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ L 0 = (π / 2 : ℝ) * I ∧
      L 1 = (π / 2 + k i * (2 * π) : ℝ) * I ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        exp (L t) = frontNormalCoord (derivWithin (γ (.inl i)) (Icc 0 1) t) (W (.inl i) t)) :
    slabValue ω e (γ, W) = ((curlFactor ω ^ (∑ i, k i) : Rˣ) : R) •
      PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) P := by
  obtain ⟨γ', W', hs, hhom, hgen, hmeet, hcoord⟩ := h.exists_straight_front hinj himm hη hsight
  choose L hL hL0 hL1 hLe using hlog
  exact (slabValue_eq_of_homotopic ω hhom).trans (slabValue_eq_weightMatrix ω hs hgen hmeet P hP
    (hasTurns_of_log (T := hs.tangle) (show IsEmpty (Fin 0) from inferInstance) L k hL hL0 hL1
      fun i t ht => (hLe i t ht).trans (hcoord i t ht).symm))

end QuantumTrace

end Canon
