import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Pulling an outside link into a standard handlebody

A link in space outside one standard handlebody can be moved, without ever meeting a given
compact subset of the handlebody, to a link inside it: translate it off the axes of the holes,
squeeze the plane towards the planar region, keeping a smaller region fixed, and then squeeze the
heights.
-/

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff Manifold

namespace Canon

/-- The point of space over a point of the plane, at height zero. -/
def planeEmbed : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

/-- The planar coordinate of a point over the plane is that point. -/
@[simp] lemma planeCoord_planeEmbed (z : ℂ) : planeCoord (planeEmbed z) = z := by
  rw [planeCoord_apply]
  apply Complex.ext <;> simp [planeEmbed]

/-- A point over the plane has height zero. -/
@[simp] lemma planeEmbed_apply_two (z : ℂ) : planeEmbed z 2 = 0 := by simp [planeEmbed]

/-- An embedding family of the plane gives one of space which keeps the height. -/
lemma IsEmbeddingFamily.exists_planeLift {Φ : ℝ → ℂ → ℂ} (h : IsEmbeddingFamily Φ) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsEmbeddingFamily G ∧
      ∀ s p, planeCoord (G s p) = Φ s (planeCoord p) ∧ G s p 2 = p 2 := by
  let G := fun (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) =>
    p + planeEmbed (Φ s (planeCoord p) - planeCoord p)
  have hG : ∀ s p, planeCoord (G s p) = Φ s (planeCoord p) ∧ G s p 2 = p 2 := fun s p => by
    simp [G]
  refine ⟨G, ⟨contDiff_snd.add (planeEmbed.contDiff.comp ((h.smooth.comp
      (contDiff_fst.prodMk (planeCoord.contDiff.comp contDiff_snd))).sub
        (planeCoord.contDiff.comp contDiff_snd))), fun s p q hpq => ?_, fun s p => ?_, ?_⟩, hG⟩
  · have h1 : planeCoord p = planeCoord q :=
      h.injective s ((hG s p).1.symm.trans ((congrArg planeCoord hpq).trans (hG s q).1))
    simpa [G, h1] using hpq
  · have hd := (hasFDerivAt_id p).add (planeEmbed.hasFDerivAt.comp p
      ((((h.contDiff_member s).differentiable (by simp) _).hasFDerivAt.comp p
        planeCoord.hasFDerivAt).sub planeCoord.hasFDerivAt))
    rw [show fderiv ℝ (G s) p = _ from hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v + planeEmbed (fderiv ℝ (Φ s) (planeCoord p) (planeCoord v) - planeCoord v) = 0 :=
      hv
    have h1 : fderiv ℝ (Φ s) (planeCoord p) (planeCoord v) = 0 := by
      simpa using congrArg planeCoord hv'
    have h2 : planeCoord v = 0 := h.injective_fderiv s _ (h1.trans (map_zero _).symm)
    simpa [h1, h2] using hv'
  · funext p
    simp [G, h.zero]

/-- A smooth function of the height with positive derivative gives an embedding family of space
which keeps the planar coordinate. -/
lemma exists_heightLift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsEmbeddingFamily G ∧
      ∀ s p, planeCoord (G s p) = planeCoord p ∧
        G s p 2 = p 2 + Real.smoothTransition s * (f (p 2) - p 2) := by
  let π₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let G := fun (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) =>
    p + (Real.smoothTransition s * (f (p 2) - p 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hG : ∀ s p, planeCoord (G s p) = planeCoord p ∧
      G s p 2 = p 2 + Real.smoothTransition s * (f (p 2) - p 2) := fun s p => by
    simp [G, planeCoord]
  have hp2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 2 :=
    π₂.contDiff.comp contDiff_snd
  refine ⟨G, ⟨contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hf.comp hp2).sub hp2)).smul contDiff_const), fun s p q hpq => ?_, fun s p => ?_, ?_⟩, hG⟩
  · have h2 : p 2 = q 2 := (strictMono_squeeze_family hf hd s).1.injective
      (show _ = _ from (hG s p).2.symm.trans ((congrArg (· 2) hpq).trans (hG s q).2))
    simpa [G, h2] using hpq
  · have hu : HasDerivAt (fun t => Real.smoothTransition s * (f t - t))
        (Real.smoothTransition s * (deriv f (p 2) - 1)) (p 2) :=
      ((hf.differentiable (by simp) _).hasDerivAt.sub (hasDerivAt_id' _)).const_mul _
    have hd' := (hasFDerivAt_id p).add ((HasDerivAt.comp_hasFDerivAt
      (h₂ := fun t => Real.smoothTransition s * (f t - t)) p hu π₂.hasFDerivAt).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    rw [show fderiv ℝ (G s) p = _ from hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v + (Real.smoothTransition s * (deriv f (p 2) - 1) * v 2) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 := hv
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv'
    simp at h2
    have hpos : 0 < 1 + Real.smoothTransition s * (deriv f (p 2) - 1) := by
      rcases (Real.smoothTransition.le_one s).lt_or_eq with h1 | h1
      · nlinarith [hd (p 2), Real.smoothTransition.nonneg s]
      · rw [h1]; linarith [hd (p 2)]
    have hv2 : v 2 = 0 := (mul_eq_zero.1 (show
      (1 + Real.smoothTransition s * (deriv f (p 2) - 1)) * v 2 = 0 by linarith)).resolve_left
        hpos.ne'
    simpa [hv2] using hv'
  · funext p
    simp [G, Real.smoothTransition.zero_of_nonpos le_rfl]

/-- The centre of the `i`-th hole of the standard planar regions. -/
def holeCentre (i : ℕ) : ℂ := 3 * ((i : ℂ) + 1)

/-- The centres of two holes are at distance at least three. -/
lemma three_le_norm_holeCentre_sub {i j : ℕ} (h : i ≠ j) :
    3 ≤ ‖holeCentre i - holeCentre j‖ := by
  have h1 : holeCentre i - holeCentre j = ((3 * ((i : ℝ) - j) : ℝ) : ℂ) := by
    simp [holeCentre]; ring
  have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases Nat.lt_or_gt_of_ne h with h | h <;>
      · have : ((_ : ℕ) : ℝ) + 1 ≤ ((_ : ℕ) : ℝ) := mod_cast h
        rw [le_abs]
        first
          | exact Or.inl (by linarith)
          | exact Or.inr (by linarith)
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos three_pos]
  linarith

/-- The centre of a hole is at distance at most `3 j` from the origin for the holes before `j`. -/
lemma norm_holeCentre_le {i j : ℕ} (h : i < j) : ‖holeCentre i‖ ≤ 3 * j := by
  have : holeCentre i = ((3 * ((i : ℝ) + 1) : ℝ) : ℂ) := by simp [holeCentre]
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : (i : ℝ) + 1 ≤ j := mod_cast h
  linarith

/-- There is an embedding family of the plane which fixes every point at distance at least
`1 + η` from the first `j` hole centres and moves every point at distance at least `ρ₀` from all
of them to distance more than one from all of them. -/
lemma exists_holes_push {η ρ₀ : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (hρ : 0 < ρ₀) (hρ' : ρ₀ ≤ 1)
    (j : ℕ) :
    ∃ Φ : ℝ → ℂ → ℂ, IsEmbeddingFamily Φ ∧
      (∀ s z, (∀ i < j, 1 + η ≤ ‖z - holeCentre i‖) → Φ s z = z) ∧
      ∀ z, (∀ i < j, ρ₀ ≤ ‖z - holeCentre i‖) → ∀ i < j, 1 < ‖Φ 1 z - holeCentre i‖ := by
  induction j with
  | zero => exact ⟨_, IsEmbeddingFamily.const_id, fun _ _ _ => rfl, fun _ _ i hi => absurd hi
      (Nat.not_lt_zero i)⟩
  | succ j ih =>
    obtain ⟨Φ, hΦ, hfix, hout⟩ := ih
    obtain ⟨h, hh, hhfix, hmono, hhm⟩ := exists_radial_squeeze (holeCentre j)
      (l := ρ₀ / 2) (l' := ρ₀) (m := 1 + η / 2) (r' := 1 + η / 2) (r := 1 + η) (δ := η / 4)
      (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
    have hfar : ∀ z, ‖z - holeCentre j‖ < 1 + η → ∀ i < j, 1 + η ≤ ‖z - holeCentre i‖ :=
      fun z hz i hi => by
        have h3 := three_le_norm_holeCentre_sub hi.ne'
        have := norm_sub_le_norm_sub_add_norm_sub (holeCentre j) z (holeCentre i)
        rw [norm_sub_rev (holeCentre j) z] at this
        linarith
    have hhfix' : ∀ s, ∀ z ∉ ball (holeCentre j) (1 + η), h s z = z := fun s z hz =>
      hhfix s z fun hmem => hz (by rw [mem_ball, dist_eq_norm]; exact hmem.2)
    refine ⟨_, hΦ.comp hh, fun s z hz => ?_, fun z hz i hi => ?_⟩
    · simp only [Function.comp_apply]
      rw [hhfix s z fun hmem => absurd hmem.2 (not_lt.2 (hz j j.lt_succ_self)),
        hfix s z fun i hi => hz i (hi.trans j.lt_succ_self)]
    · simp only [Function.comp_apply]
      rcases lt_or_ge ‖z - holeCentre j‖ (1 + η) with hlt | hge
      · have hmem : h 1 z ∈ ball (holeCentre j) (1 + η) :=
          hh.mem_of_mem hhfix' (by rw [mem_ball, dist_eq_norm]; exact hlt)
        rw [mem_ball, dist_eq_norm] at hmem
        rw [hfix 1 _ (hfar _ hmem)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · linarith [hfar _ hmem i hi']
        · rcases le_or_gt ‖z - holeCentre i‖ (1 + η / 2) with h1 | h1
          · linarith [(abs_lt.1 (hhm z ⟨hz i hi, h1⟩)).1]
          · obtain ⟨w, hw⟩ : ∃ w, ‖w - holeCentre i‖ = 1 + η / 2 := ⟨holeCentre i + (1 + η / 2 : ℝ),
              by rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]⟩
            have := hmono w z (by rw [hw]; exact h1.le)
            linarith [(abs_lt.1 (hhm w ⟨by rw [hw]; linarith, hw.le⟩)).1]
      · rw [hhfix' 1 z (by rw [mem_ball, dist_eq_norm]; linarith)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact hout z (fun k hk => hz k (hk.trans j.lt_succ_self)) i hi'
        · by_contra hcon
          have hball : Φ 1 z ∈ ball (holeCentre i) (1 + η) := by
            rw [mem_ball, dist_eq_norm]; linarith
          rw [mem_ball, dist_eq_norm] at hball
          have hfx := hΦ.injective 1 (hfix 1 _ (hfar _ hball))
          rw [hfx] at hball
          linarith

/-- The standard handlebody of genus `g` as the product of its planar region and an interval. -/
lemma mem_standardHandlebodyUnion_singleton {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodyUnion [g] ↔ ‖planeCoord p‖ < 3 * g + 2 ∧
      (∀ i < g, 1 < ‖planeCoord p - holeCentre i‖) ∧ p 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_standardHandlebodyUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, h1, h2, h3⟩
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨by simpa using h1, fun i hi => by simpa [holeCentre] using h2 ⟨i, hi⟩,
      by simpa using h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨0, by simp⟩, by simpa using h1, fun i => by simpa [holeCentre] using h2 i i.2,
      by simpa using h3⟩

/-- A link outside a standard handlebody is moved, by an embedding family of space, into the
handlebody without meeting a given compact subset of it on the way. -/
theorem exists_push_outside (g : ℕ) {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D)
    (hDU : D ⊆ standardHandlebodyUnion [g])
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsEmbeddingFamily G ∧
      (∀ s, ∀ p ∈ K.image, G s p ∉ D) ∧
      ∀ p ∈ K.image, G 1 p ∈ standardHandlebodyUnion [g] := by
  set R : ℝ := 3 * g + 2 with hR
  let O : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n =>
    {p | ‖planeCoord p‖ < R - 1 / (n + 5)} ∩
      (⋂ i : Fin g, {p | 1 + 1 / ((n : ℝ) + 5) < ‖planeCoord p - holeCentre i‖}) ∩
      (fun p : EuclideanSpace ℝ (Fin 3) => p 2) ⁻¹' Ioo (1 / ((n : ℝ) + 5)) (1 - 1 / (n + 5))
  have hc : Continuous planeCoord := planeCoord.continuous
  have hO : ∀ n, IsOpen (O n) := fun n =>
    ((isOpen_lt hc.norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (hc.sub continuous_const).norm)).inter
        (isOpen_Ioo.preimage (by fun_prop))
  have hanti : Antitone fun n : ℕ => 1 / ((n : ℝ) + 5) := fun a b hab =>
    one_div_le_one_div_of_le (by positivity) (by simpa using hab)
  have hmon : Monotone O := fun a b hab p hp => by
    have hn : 1 / ((b : ℝ) + 5) ≤ 1 / (a + 5) := hanti hab
    have h1 : ‖planeCoord p‖ < R - 1 / ((a : ℝ) + 5) := hp.1.1
    have h2 : ∀ i : Fin g, 1 + 1 / ((a : ℝ) + 5) < ‖planeCoord p - holeCentre i‖ :=
      mem_iInter.1 hp.1.2
    have h3 : 1 / ((a : ℝ) + 5) < p 2 := hp.2.1
    have h4 : p 2 < 1 - 1 / ((a : ℝ) + 5) := hp.2.2
    refine ⟨⟨?_, mem_iInter.2 fun i => ?_⟩, ?_, ?_⟩
    · show ‖planeCoord p‖ < R - 1 / ((b : ℝ) + 5)
      linarith
    · show 1 + 1 / ((b : ℝ) + 5) < ‖planeCoord p - holeCentre i‖
      linarith [h2 i]
    · show 1 / ((b : ℝ) + 5) < p 2
      linarith
    · show p 2 < 1 - 1 / ((b : ℝ) + 5)
      linarith
  have hcover : D ⊆ ⋃ n, O n := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_standardHandlebodyUnion_singleton.1 (hDU hp)
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 5)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have e1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 5) < R - ‖planeCoord p‖ :=
      hlim.eventually_lt_const (by linarith)
    have e2 : ∀ i : Fin g, ∀ᶠ n : ℕ in atTop,
        1 / ((n : ℝ) + 5) < ‖planeCoord p - holeCentre i‖ - 1 := fun i =>
      hlim.eventually_lt_const (by linarith [h2 i i.2])
    have e3 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 5) < p 2 := hlim.eventually_lt_const h3
    have e4 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 5) < 1 - p 2 :=
      hlim.eventually_lt_const (by linarith)
    obtain ⟨n, f1, f2, f3, f4⟩ :=
      (e1.and ((eventually_all.2 e2).and (e3.and e4))).exists
    exact mem_iUnion.2 ⟨n, ⟨by simp only [mem_ofPred_eq]; linarith, mem_iInter.2 fun i => by
      simp only [mem_ofPred_eq]; linarith [f2 i]⟩, f3, by linarith⟩
  obtain ⟨n, hn⟩ := hD.elim_directed_cover O hO hcover hmon.directed_le
  set η : ℝ := 1 / ((n : ℝ) + 5) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 4 :=
    one_div_lt_one_div_of_lt (by norm_num) (by have := (n.cast_nonneg : (0 : ℝ) ≤ n); linarith)
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | ‖planeCoord p‖ ≤ R - η} ∩
      (⋂ i : Fin g, {p | 1 + η ≤ ‖planeCoord p - holeCentre i‖}) ∩
      (fun p : EuclideanSpace ℝ (Fin 3) => p 2) ⁻¹' Icc η (1 - η)
  have hDB : D ⊆ B := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn hp
    exact ⟨⟨le_of_lt (show ‖planeCoord p‖ < R - η from h1), mem_iInter.2 fun i =>
      show 1 + η ≤ ‖planeCoord p - holeCentre i‖ from le_of_lt (mem_iInter.1 h2 i)⟩, le_of_lt h3,
      le_of_lt h4⟩
  have hBc : IsClosed B :=
    ((isClosed_le hc.norm continuous_const).inter (isClosed_iInter fun i =>
      isClosed_le continuous_const (hc.sub continuous_const).norm)).inter
        (isClosed_Icc.preimage (by fun_prop))
  have hBU : B ⊆ standardHandlebodyUnion [g] := fun p hp => by
    refine mem_standardHandlebodyUnion_singleton.2 ⟨?_, fun i hi => ?_, ?_, ?_⟩
    · linarith [show ‖planeCoord p‖ ≤ R - η from hp.1.1]
    · linarith [show 1 + η ≤ ‖planeCoord p - holeCentre i‖ from mem_iInter.1 hp.1.2 ⟨i, hi⟩]
    · linarith [hp.2.1]
    · linarith [hp.2.2]
  have hKc : IsCompact K.image := K.isCompact_image
  obtain ⟨d, hd0, hd⟩ := hKc.exists_thickening_subset_open hBc.isOpen_compl
    (fun p hp hpB => disjoint_left.1 hK hp (hBU hpB))
  let f : Fin K.numComponents × Fin g → ℝ → ℂ := fun a t =>
    holeCentre a.2 - planeCoord (K.curve a.1 t)
  have hf : ∀ a, ContDiff ℝ 1 (f a) := fun a =>
    contDiff_const.sub (planeCoord.contDiff.comp
      ((K.isFramedLinkBand.contMDiff_proj a.1).contDiff.of_le (by simp)))
  have hclosed : ∀ a, IsClosed (range (f a)) := fun a =>
    (Function.Periodic.compact_of_continuous (c := (1 : ℝ))
      (fun t => by simp [f, K.isFramedLinkBand.periodic a.1 t, FramedLink.curve]) one_ne_zero
      (hf a).continuous).isClosed
  have hdense : Dense (⋂ a, (range (f a))ᶜ) :=
    dense_iInter_of_isOpen (fun a => (hclosed a).isOpen_compl) fun a =>
      (hf a).dense_compl_range_of_finrank_lt_finrank
        (by simp [Complex.finrank_real_complex])
  obtain ⟨v, hv, hvd⟩ := hdense.exists_dist_lt (0 : ℂ) hd0
  rw [dist_comm, dist_eq_norm, sub_zero] at hvd
  set v' : EuclideanSpace ℝ (Fin 3) := planeEmbed v with hv'
  have hvn : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖t • v'‖ < d := fun t h0 h1 => by
    have he : ‖v'‖ = ‖v‖ := by
      have h : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp [v', planeEmbed]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
    rw [norm_smul, Real.norm_of_nonneg h0, he]
    nlinarith [norm_nonneg v]
  let T : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p =>
    p + Real.smoothTransition s • v'
  have hT : IsEmbeddingFamily T :=
    ⟨contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const),
      fun s p q h => add_right_cancel h,
      fun s p => by
        rw [show fderiv ℝ (T s) p = _ from ((hasFDerivAt_id p).add_const _).fderiv]
        exact Function.injective_id,
      funext fun p => by simp [T, Real.smoothTransition.zero_of_nonpos le_rfl]⟩
  have hTB : ∀ s, ∀ p ∈ K.image, T s p ∉ B := fun s p hp =>
    hd (mem_thickening_iff.2 ⟨p, hp, by
      rw [dist_eq_norm, show T s p - p = Real.smoothTransition s • v' by simp [T]]
      exact hvn _ (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)⟩)
  set K₁ := T 1 '' K.image with hK₁
  have hK₁c : IsCompact K₁ := hKc.image (hT.contDiff_member 1).continuous
  have hK₁ne : ∀ p ∈ K₁, ∀ i < g, planeCoord p ≠ holeCentre i := by
    rintro _ ⟨q, hq, rfl⟩ i hi he
    obtain ⟨a, t, rfl⟩ := FramedLink.mem_image.1 hq
    refine mem_iInter.1 hv (a, ⟨i, hi⟩) ⟨t, ?_⟩
    simp [T, v', Real.smoothTransition.one_of_one_le le_rfl] at he
    show holeCentre i - planeCoord (K.curve a t) = v
    rw [FramedLink.curve, ← he]
    abel
  obtain ⟨ρ₀, hρ₀, hρ₁, hρ⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ p ∈ K₁, ∀ i < g, ρ₀ ≤ ‖planeCoord p - holeCentre i‖ := by
    rcases K₁.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, by simp [h]⟩
    · have hmin : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ (i < g → ∀ p ∈ K₁, ρ ≤ ‖planeCoord p - holeCentre i‖) := by
        intro i
        by_cases hi : i < g
        · obtain ⟨p, hp, hpm⟩ := hK₁c.exists_isMinOn h
            ((hc.sub continuous_const).norm).continuousOn
          exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hK₁ne p hp i hi)), fun _ q hq => hpm hq⟩
        · exact ⟨1, one_pos, fun h' => absurd h' hi⟩
      choose ρ hρpos hρle using hmin
      have hne : (insert (1 : ℝ) ((Finset.range g).image ρ)).Nonempty := Finset.insert_nonempty _ _
      refine ⟨_, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun p hp i hi =>
        (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.2 hi)))).trans (hρle i hi p hp)⟩
      refine (Finset.lt_min'_iff _ hne).2 fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact one_pos
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hρpos i
  obtain ⟨M, hM⟩ := hK₁c.isBounded.exists_norm_le
  have hM2 : ∀ p ∈ K₁, ‖planeCoord p‖ ≤ M ∧ |p 2| ≤ M := fun p hp => by
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (hM p hp)
      have h : ‖planeCoord p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, planeCoord_apply,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (p 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
    · exact le_trans (by simpa using PiLp.norm_apply_le p 2) (hM p hp)
  obtain ⟨Φ, hΦ, hΦfix, hΦout⟩ := exists_holes_push hη0 (by linarith : η < 1 / 2) hρ₀ hρ₁ g
  obtain ⟨Ψ, hΨ, hΨfix, hΨmono, hΨm⟩ := exists_radial_squeeze (0 : ℂ)
    (l := R - η) (l' := R - η / 2) (m := R - η / 2) (r' := max M R) (r := max M R + 1)
    (δ := η / 4) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by linarith) le_rfl
    (le_trans (by linarith) (le_max_right _ _)) (by linarith) (by linarith)
  obtain ⟨H, hH, hHv⟩ := (hΨ.comp hΦ).exists_planeLift
  obtain ⟨fu, hfu, hfud, hfufix, hfum⟩ := exists_increasing_squeeze
    (l := 1 - η) (l' := 1 - η / 2) (m := 1 - η / 2) (r' := max M 1) (r := max M 1 + 1)
    (δ := η / 4) (by linarith) le_rfl (le_trans (by linarith) (le_max_right _ _)) (by linarith)
    (by linarith)
  obtain ⟨fl, hfl, hfld, hflfix, hflm⟩ := exists_increasing_squeeze
    (l := min (-M) 0 - 1) (l' := min (-M) 0) (m := η / 2) (r' := η / 2) (r := η) (δ := η / 4)
    (by linarith) (le_trans (min_le_right _ _) (by linarith)) le_rfl (by linarith) (by linarith)
  obtain ⟨Vu, hVu, hVuv⟩ := exists_heightLift hfu hfud
  obtain ⟨Vl, hVl, hVlv⟩ := exists_heightLift hfl hfld
  have hG := (hVu.comp hVl).comp (hH.comp hT)
  let SP : Set ℂ := {z | ‖z‖ ≤ R - η ∧ ∀ i < g, 1 + η ≤ ‖z - holeCentre i‖}
  have hPfix : ∀ s, ∀ z ∈ SP, Ψ s (Φ s z) = z := fun s z hz => by
    rw [hΦfix s z hz.2, hΨfix s z fun hm => by linarith [hm.1, show ‖z - 0‖ = ‖z‖ by simp, hz.1]]
  have hufix : ∀ s t, t ∈ Icc η (1 - η) → t + Real.smoothTransition s * (fu t - t) = t :=
    fun s t ht => by simp [hfufix t fun hm => by linarith [hm.1, ht.2]]
  have hlfix : ∀ s t, t ∈ Icc η (1 - η) → t + Real.smoothTransition s * (fl t - t) = t :=
    fun s t ht => by simp [hflfix t fun hm => by linarith [hm.2, ht.1]]
  have hmemB : ∀ p, p ∈ B ↔ planeCoord p ∈ SP ∧ p 2 ∈ Icc η (1 - η) := fun p => by
    simp only [B, SP, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_preimage, Fin.forall_iff]
  have hcoord : ∀ s p, planeCoord (Vu s (Vl s (H s (T s p)))) = Ψ s (Φ s (planeCoord (T s p))) :=
    fun s p => by rw [(hVuv s _).1, (hVlv s _).1, (hHv s _).1]; rfl
  refine ⟨_, hG, fun s p hp hmem => hTB s p hp ?_, fun p hp => ?_⟩
  · have hb := (hmemB _).1 (hDB hmem)
    simp only [Function.comp_apply, hcoord] at hb
    obtain ⟨hbP, hbI⟩ := hb
    have hz : planeCoord (T s p) ∈ SP := by
      have := (hΨ.comp hΦ).injective s
        (a₁ := Ψ s (Φ s (planeCoord (T s p)))) (a₂ := planeCoord (T s p)) (hPfix s _ hbP)
      rwa [this] at hbP
    refine (hmemB _).2 ⟨hz, ?_⟩
    rw [(hVuv s _).2, (hVlv s _).2, (hHv s _).2] at hbI
    set t := T s p 2
    set u := t + Real.smoothTransition s * (fl t - t)
    have hu : u ∈ Icc η (1 - η) := by
      have := (strictMono_squeeze_family hfu hfud s).1.injective
        (a₁ := u + Real.smoothTransition s * (fu u - u)) (a₂ := u) (hufix s _ hbI)
      rwa [this] at hbI
    have := (strictMono_squeeze_family hfl hfld s).1.injective
      (a₁ := u) (a₂ := t) (hlfix s _ hu)
    rwa [this] at hu
  · have hp₁ : T 1 p ∈ K₁ := mem_image_of_mem _ hp
    obtain ⟨hMz, hMt⟩ := hM2 _ hp₁
    obtain ⟨hMt1, hMt2⟩ := abs_le.1 hMt
    set z := planeCoord (T 1 p)
    set t := T 1 p 2
    refine mem_standardHandlebodyUnion_singleton.2 ?_
    simp only [Function.comp_apply, hcoord]
    rw [(hVuv 1 _).2, (hVlv 1 _).2, (hHv 1 _).2, Real.smoothTransition.one_of_one_le le_rfl,
      one_mul, one_mul, add_sub_cancel, add_sub_cancel]
    have hw1 : ∀ i < g, 1 < ‖Φ 1 z - holeCentre i‖ := hΦout z (hρ _ hp₁)
    have hw2 : ‖Φ 1 z‖ ≤ max M R := by
      have hS : Φ 1 z ∈ closedBall (0 : ℂ) (max M R) := by
        refine hΦ.mem_of_mem (fun s y hy => hΦfix s y fun i hi => ?_) ?_
        · rw [mem_closedBall_zero_iff, not_le] at hy
          have := norm_sub_norm_le y (holeCentre i)
          linarith [norm_holeCentre_le hi, le_max_right M R]
        · rw [mem_closedBall_zero_iff]
          exact hMz.trans (le_max_left _ _)
      rwa [mem_closedBall_zero_iff] at hS
    set w := Φ 1 z
    have hwR : ‖Ψ 1 w‖ < R ∧ ∀ i < g, 1 < ‖Ψ 1 w - holeCentre i‖ := by
      rcases le_or_gt ‖w‖ (R - η) with h | h
      · rw [hΨfix 1 w fun hm => by linarith [hm.1, show ‖w - 0‖ = ‖w‖ by simp]]
        exact ⟨by linarith, hw1⟩
      · have hout : R - η < ‖Ψ 1 w‖ := hΨ.mem_of_mem (S := {y : ℂ | R - η < ‖y‖})
          (fun s y hy => hΨfix s y fun hm => hy (by simpa using hm.1)) h
        refine ⟨?_, fun i hi => ?_⟩
        · rcases le_or_gt ‖w‖ (R - η / 2) with h' | h'
          · obtain ⟨u, hu⟩ : ∃ u : ℂ, ‖u - 0‖ = R - η / 2 := ⟨((R - η / 2 : ℝ) : ℂ), by
              rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg w])]⟩
            have h1 := hΨmono w u (by rw [hu]; simpa using h')
            have h2 := (abs_lt.1 (hΨm u ⟨hu.ge, by rw [hu]; linarith [le_max_right M R]⟩)).2
            simp only [sub_zero] at h1 h2
            linarith
          · have h2 := (abs_lt.1 (hΨm w ⟨by simpa using h'.le, by simpa using hw2⟩)).2
            simp only [sub_zero] at h2
            linarith
        · have := norm_sub_norm_le (Ψ 1 w) (holeCentre i)
          linarith [norm_holeCentre_le hi]
    refine ⟨hwR.1, hwR.2, ?_⟩
    rcases lt_trichotomy t η with h | h | h
    · have hl : fl t ∈ Ioo (0 : ℝ) η := by
        refine ⟨?_, ?_⟩
        · rcases le_or_gt t (η / 2) with h' | h'
          · have := (abs_lt.1 (hflm t ⟨by linarith [min_le_left (-M) 0], h'⟩)).1
            linarith
          · have := (strictMono_of_deriv_pos hfld) h'
            linarith [(abs_lt.1 (hflm (η / 2)
              ⟨le_trans (min_le_right _ _) (by linarith), le_rfl⟩)).1]
        · have := (strictMono_of_deriv_pos hfld) h
          rwa [hflfix η fun hm => lt_irrefl _ hm.2] at this
      rw [hfufix _ fun hm => by linarith [hm.1, hl.2]]
      exact ⟨hl.1, by linarith [hl.2]⟩
    · rw [hflfix t fun hm => by linarith [hm.2], hfufix t fun hm => by linarith [hm.1]]
      exact ⟨by linarith, by linarith⟩
    · rw [hflfix t fun hm => by linarith [hm.2]]
      refine ⟨?_, ?_⟩
      · have := (strictMono_of_deriv_pos hfud) h
        rw [hfufix η fun hm => by linarith [hm.1]] at this
        linarith
      · rcases le_or_gt t (1 - η / 2) with h' | h'
        · have := (strictMono_of_deriv_pos hfud).monotone h'
          linarith [(abs_lt.1 (hfum (1 - η / 2)
            ⟨le_rfl, le_trans (by linarith) (le_max_right _ _)⟩)).2]
        · have := (abs_lt.1 (hfum t ⟨h'.le, le_trans (by linarith) (le_max_left _ _)⟩)).2
          linarith

end Canon
