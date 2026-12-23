import Canon.Other.Proofs.Lemmas.Topology.ComplexLog
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The parity of the meetings of two chords of a disc

Two paths across the closed unit disc with four distinct ends on the circle, meeting transversally,
meet in a number of points whose parity depends only on the four ends. The difference
`u s - v t` vanishes on the square just at the meetings, to first order like a linear isomorphism;
dividing by these linear parts leaves a map with a logarithm on the whole square, and each linear
part turns once round zero along the boundary, while each side of the square is sent by
`u s - v t` into a half plane. So the parity is read off from logarithms of ratios at the four
corners. In the same way a closed curve meets a chord, or another closed curve, an even number of
times.

## Main definitions

* `Canon.ChordParity.endsTurn`: the turn along the boundary of the square, from the four ends.

## Main statements

* `Canon.ChordParity.neg_one_pow_ncard_meetings`
* `Canon.ChordParity.IsChordPair.neg_one_pow_card`
* `Canon.ChordParity.even_ncard_meetings_of_closed`
* `Canon.ChordParity.card_mod_two_eq`
-/

noncomputable section

open Set Filter Asymptotics
open scoped Topology ComplexConjugate unitInterval Real
open Complex (log exp slitPlane)

namespace Canon.ChordParity

/-- If a path is the product of a factor and of paths whose ratios to their starts avoid the
negative real axis, then a continuous logarithm of it grows by that of the factor and the principal
logarithms of those ratios. -/
theorem sub_eq_of_exp_eq_prod {ι : Type*} (s : Finset ι) {F G : I → ℂ} {M : ι → I → ℂ}
    {ℓ L : I → ℂ} (hℓ : Continuous ℓ) (hL : Continuous L) (hM : ∀ p, Continuous (M p))
    (hMs : ∀ p ∈ s, ∀ x, M p x / M p 0 ∈ slitPlane) (hexpℓ : ∀ x, exp (ℓ x) = F x)
    (hexp : ∀ x, exp (L x) = G x) (hprod : ∀ x, F x = G x * ∏ p ∈ s, M p x) :
    ℓ 1 - ℓ 0 = L 1 - L 0 + ∑ p ∈ s, log (M p 1 / M p 0) := by
  have hM0 : ∀ p ∈ s, M p 0 ≠ 0 := fun p hp h =>
    Complex.slitPlane_ne_zero (hMs p hp 0) (by simp [h])
  have hP : ∏ p ∈ s, M p 0 ≠ 0 := Finset.prod_ne_zero_iff.2 hM0
  have hlog : ∀ p ∈ s, Continuous fun x => log (M p x / M p 0) := fun p hp =>
    ((hM p).div_const _).clog fun x => hMs p hp x
  have key := eq_of_exp_eq (f := fun x => ℓ x + L 0)
    (g := fun x => L x + ℓ 0 + ∑ p ∈ s, log (M p x / M p 0))
    (hℓ.add continuous_const) ((hL.add continuous_const).add (continuous_finsetSum s hlog))
    (fun x => by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_sum,
        Finset.prod_congr rfl fun p hp =>
          Complex.exp_log (Complex.slitPlane_ne_zero (hMs p hp x)), hexp, hexp, hexpℓ, hexpℓ,
        Finset.prod_div_distrib, hprod x, hprod 0]
      field_simp) 0 (by
        rw [Finset.sum_eq_zero, add_zero, add_comm]
        intro p hp
        rw [div_self (hM0 p hp), Complex.log_one])
  linear_combination congrFun key 1

/-- On a segment that misses the origin, and whose line does, the ratio to an end avoids the
negative real axis. -/
theorem segment_div_mem_slitPlane {z w : ℂ} (h : (conj z * w).im ≠ 0) {t : ℝ} :
    ((1 - t : ℝ) • z + (t : ℝ) • w) / z ∈ slitPlane := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  rw [add_div, Complex.real_smul, Complex.real_smul, mul_div_assoc, mul_div_assoc, div_self hz,
    mul_one, Complex.mem_slitPlane_iff]
  by_cases ht : t = 0
  · simp [ht]
  · refine Or.inr ?_
    have hd : (w / z).im = (conj z * w).im / Complex.normSq z := by
      simp only [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, hd]
    exact mul_ne_zero ht (div_ne_zero h (Complex.normSq_pos.2 hz).ne')

/-- Four complex numbers that turn the same way round zero, each step by less than a half turn,
go round once, so the square root of their turn is `-1`. -/
theorem exp_half_turn {z : Fin 4 → ℂ}
    (hpos : (∀ k, 0 < (conj (z k) * z (k + 1)).im) ∨ ∀ k, (conj (z k) * z (k + 1)).im < 0) :
    exp ((∑ k, log (z (k + 1) / z k)) / 2) = -1 := by
  have hz : ∀ k, z k ≠ 0 := fun k h => by
    rcases hpos with hp | hp <;> simpa [h] using hp k
  set r : Fin 4 → ℂ := fun k => z (k + 1) / z k with hr
  have him : ∀ k, (r k).im = (conj (z k) * z (k + 1)).im / Complex.normSq (z k) := fun k => by
    simp only [hr, Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hexp : exp (∑ k, log (r k)) = 1 := by
    rw [Complex.exp_sum, Finset.prod_congr rfl fun k _ =>
      Complex.exp_log (div_ne_zero (hz (k + 1)) (hz k))]
    simp only [Fin.prod_univ_four]
    have := hz 0; have := hz 1; have := hz 2; have := hz 3
    field_simp
    simp [show (3 : Fin 4) + 1 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl]
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  have hnim : ∑ k, (log (r k)).im = n * (2 * π) := by
    rw [← Complex.im_sum, hn]
    simp
  have hn1 : n = 1 ∨ n = -1 := by
    rcases hpos with hp | hp
    · have hb : ∀ k, 0 < (log (r k)).im ∧ (log (r k)).im < π := fun k => by
        have hk : 0 < (r k).im := him k ▸ div_pos (hp k) (Complex.normSq_pos.2 (hz k))
        rw [Complex.log_im]
        exact ⟨(Complex.arg_nonneg_iff.2 hk.le).lt_of_ne fun h => hk.ne'
            (Complex.arg_eq_zero_iff.1 h.symm).2,
          Complex.arg_lt_pi_iff.2 (Or.inr hk.ne')⟩
      rw [Fin.sum_univ_four] at hnim
      have h1 : (0 : ℝ) < n := by nlinarith [hb 0, hb 1, hb 2, hb 3, Real.pi_pos]
      have h2 : (n : ℝ) < 2 := by nlinarith [hb 0, hb 1, hb 2, hb 3, Real.pi_pos]
      exact Or.inl (by
        have : (0 : ℤ) < n := by exact_mod_cast h1
        have : n < 2 := by exact_mod_cast h2
        omega)
    · have hb : ∀ k, (log (r k)).im < 0 ∧ -π < (log (r k)).im := fun k => by
        have hk : (r k).im < 0 := him k ▸ div_neg_of_neg_of_pos (hp k) (Complex.normSq_pos.2 (hz k))
        rw [Complex.log_im]
        exact ⟨Complex.arg_neg_iff.2 hk, Complex.neg_pi_lt_arg _⟩
      rw [Fin.sum_univ_four] at hnim
      have h1 : (n : ℝ) < 0 := by nlinarith [hb 0, hb 1, hb 2, hb 3, Real.pi_pos]
      have h2 : (-2 : ℝ) < n := by nlinarith [hb 0, hb 1, hb 2, hb 3, Real.pi_pos]
      exact Or.inr (by
        have : n < 0 := by exact_mod_cast h1
        have : -2 < n := by exact_mod_cast h2
        omega)
  show exp ((∑ k, log (r k)) / 2) = -1
  rw [hn]
  rcases hn1 with rfl | rfl
  · rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  · rw [show ((-1 : ℤ) : ℂ) * (2 * ↑π * Complex.I) / 2 = -(↑π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]

/-- The turn of `u s - v t` along the boundary of the square, from the ends `a₀`, `a₁` of `u` and
`b₀`, `b₁` of `v`. -/
def endsTurn (a₀ a₁ b₀ b₁ : ℂ) : ℂ :=
  log ((a₁ - b₀) / (a₀ - b₀)) + log ((a₁ - b₁) / (a₁ - b₀)) + log ((a₀ - b₁) / (a₁ - b₁)) +
    log ((a₀ - b₀) / (a₀ - b₁))

/-- Two points in one open half plane bounded by a line through zero are not opposite. -/
theorem div_mem_slitPlane {κ z w : ℂ} (hz : 0 < (κ * z).re) (hw : 0 < (κ * w).re) :
    z / w ∈ slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have he : κ * z = ((z / w).re : ℂ) * (κ * w) := by
    rw [show ((z / w).re : ℂ) = z / w from Complex.ext (by simp) (by simp [h.2])]
    field_simp
  rw [he, Complex.re_ofReal_mul] at hz
  nlinarith [h.1]

/-- A point of the closed disc other than the point `c` of the circle is on the side of `0` of the
tangent at `c`. -/
theorem re_conj_mul_sub_pos {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ c) :
    0 < (conj c * (c - z)).re := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    have := Complex.normSq_apply c
    rw [Complex.normSq_eq_norm_sq, hc] at this
    linarith
  have h2 : z.re * z.re + z.im * z.im ≤ 1 := by
    have := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg z]
  have h3 : 0 < (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) := by
    have := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
    simpa [Complex.normSq_apply] using this
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- The first order part of `u s - v t` at a meeting. -/
def linearPart (a b : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

@[simp]
theorem linearPart_apply (a b : ℂ) (x : ℝ × ℝ) :
    linearPart a b x = (x.1 : ℂ) * a - (x.2 : ℂ) * b := by
  simp [linearPart, Complex.real_smul]

/-- The cross product of two values of the linear part. -/
theorem im_conj_linearPart_mul (a b : ℂ) (x y : ℝ × ℝ) :
    (conj (linearPart a b x) * linearPart a b y).im =
      -((conj a * b).im * (x.1 * y.2 - x.2 * y.1)) := by
  simp only [linearPart_apply, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Transversality makes the linear part injective. -/
theorem eq_zero_of_linearPart_eq_zero {a b : ℂ} (h : (conj a * b).im ≠ 0) {x : ℝ × ℝ}
    (hx : linearPart a b x = 0) : x = 0 := by
  have h1 := im_conj_linearPart_mul a b x (1, 0)
  have h2 := im_conj_linearPart_mul a b x (0, 1)
  rw [hx] at h1 h2
  simp only [map_zero, zero_mul, Complex.zero_im, mul_zero, mul_one, zero_sub, sub_zero,
    mul_neg, neg_neg, zero_eq_mul, zero_eq_neg, mul_eq_zero, h, false_or] at h1 h2
  exact Prod.ext h2 h1

variable {u v : ℝ → ℂ}

/-- Near a transversal meeting `u s - v t` is equivalent to its linear part. -/
theorem tendsto_sub_div_linearPart {p : ℝ × ℝ} {a b : ℂ} (hp : u p.1 = v p.2)
    (ha : HasDerivAt u a p.1) (hb : HasDerivAt v b p.2) (hab : (conj a * b).im ≠ 0) :
    Tendsto (fun q => (u q.1 - v q.2) / linearPart a b (q - p)) (𝓝[≠] p) (𝓝 1) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => u q.1 - v q.2) (linearPart a b) p := by
    refine ((ha.hasFDerivAt.comp p hasFDerivAt_fst).sub
      (hb.hasFDerivAt.comp p hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [linearPart, Complex.real_smul]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (𝕜 := ℝ)
    (f := (linearPart a b).toLinearMap)
    (LinearMap.ker_eq_bot'.2 fun x hx => eq_zero_of_linearPart_eq_zero hab hx)
  have hbig : (fun q => q - p) =O[𝓝 p] fun q => linearPart a b (q - p) :=
    IsBigO.of_bound K (Eventually.of_forall fun q => by
      simpa using hK.le_mul_norm (map_zero _) (q - p))
  have ho := (hd.isLittleO.trans_isBigO hbig).mono (l := 𝓝[≠] p) nhdsWithin_le_nhds
  have hne : ∀ᶠ q in 𝓝[≠] p, linearPart a b (q - p) ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun q hq h =>
      hq (sub_eq_zero.1 (eq_zero_of_linearPart_eq_zero hab h))
  refine (isEquivalent_iff_tendsto_one hne).1 ?_
  refine ho.congr_left fun q => ?_
  simp only [Pi.sub_apply, hp, sub_self, sub_zero]

/-- At a meeting of inner parameters both paths have independent velocities. -/
def IsTransversal (u v : ℝ → ℂ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, u s = v t →
    ∃ a b : ℂ, HasDerivAt u a s ∧ HasDerivAt v b t ∧ (conj a * b).im ≠ 0

/-- The meetings of two chords: transversal, with four distinct ends on the circle. -/
structure IsChordPair (u v : ℝ → ℂ) : Prop where
  /-- The first chord is continuous. -/
  continuousOn_left : ContinuousOn u (Icc 0 1)
  /-- The second chord is continuous. -/
  continuousOn_right : ContinuousOn v (Icc 0 1)
  /-- The first chord is inside the disc between its ends. -/
  norm_lt_left : ∀ s ∈ Ioo (0 : ℝ) 1, ‖u s‖ < 1
  /-- The second chord is inside the disc between its ends. -/
  norm_lt_right : ∀ t ∈ Ioo (0 : ℝ) 1, ‖v t‖ < 1
  /-- The first chord starts and stops on the circle. -/
  norm_left : ‖u 0‖ = 1 ∧ ‖u 1‖ = 1
  /-- The second chord starts and stops on the circle. -/
  norm_right : ‖v 0‖ = 1 ∧ ‖v 1‖ = 1
  /-- The ends of one chord differ from those of the other. -/
  ends_ne : u 0 ≠ v 0 ∧ u 0 ≠ v 1 ∧ u 1 ≠ v 0 ∧ u 1 ≠ v 1
  /-- At a meeting both chords have independent velocities. -/
  transversal : IsTransversal u v

/-- The parameters of the meetings of two chords. -/
def meetings (u v : ℝ → ℂ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ u p.1 = v p.2}

/-- Transversal meetings inside the square, none on its boundary, are finite in number. -/
theorem finite_meetings (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u p.1 = v p.2 → p ∈ meetings u v)
    (htr : IsTransversal u v) : (meetings u v).Finite := by
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : ContinuousOn (fun q : ℝ × ℝ => u q.1 - v q.2) Q :=
    (hu.comp continuousOn_fst fun _ hq => hq.1).sub
      (hv.comp continuousOn_snd fun _ hq => hq.2)
  have heq : meetings u v = Q ∩ (fun q : ℝ × ℝ => u q.1 - v q.2) ⁻¹' {0} := by
    ext p
    constructor
    · exact fun hp => ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩,
        sub_eq_zero.2 hp.2.2⟩
    · exact fun hp => hbd p hp.1 (sub_eq_zero.1 hp.2)
  have hcomp : IsCompact (meetings u v) := heq ▸
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton)
      inter_subset_left
  refine hcomp.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  intro p hp
  obtain ⟨a, b, ha, hb, hab⟩ := htr _ hp.1 _ hp.2.1 hp.2.2
  have hev := (tendsto_sub_div_linearPart hp.2.2 ha hb hab).eventually_ne one_ne_zero
  rw [inf_principal_eq_bot]
  exact hev.mono fun q hq hm => hq (by rw [sub_eq_zero.2 hm.2.2, zero_div])

/-- The parity of the number of meetings is given by continuous logarithms of `u s - v t` along
the sides of the square, followed round it. -/
theorem neg_one_pow_ncard_meetings (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u p.1 = v p.2 → p ∈ meetings u v)
    (htr : IsTransversal u v) {ℓB ℓR ℓT ℓL : C(I, ℂ)}
    (hB : ∀ x : I, exp (ℓB x) = u x - v 0) (hR : ∀ x : I, exp (ℓR x) = u 1 - v x)
    (hT : ∀ x : I, exp (ℓT x) = u (σ x) - v 1) (hLft : ∀ x : I, exp (ℓL x) = u 0 - v (σ x)) :
    (-1 : ℂ) ^ (meetings u v).ncard =
      exp ((ℓB 1 - ℓB 0 + (ℓR 1 - ℓR 0) + (ℓT 1 - ℓT 0) + (ℓL 1 - ℓL 0)) / 2) := by
  classical
  have hfin := finite_meetings hu hv hbd htr
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set S := hfin.toFinset
  have hS : ∀ p ∈ S, p ∈ meetings u v := fun p hp => hfin.mem_toFinset.1 hp
  choose! a b ha hb hab using fun p (hp : p ∈ S) =>
    htr _ (hS p hp).1 _ (hS p hp).2.1 (hS p hp).2.2
  let F : ℝ × ℝ → ℂ := fun q => u q.1 - v q.2
  let M : ℝ × ℝ → ℝ × ℝ → ℂ := fun p q => linearPart (a p) (b p) (q - p)
  have hMne : ∀ p ∈ S, ∀ q, q ≠ p → M p q ≠ 0 := fun p hp q hq e =>
    hq (sub_eq_zero.1 (eq_zero_of_linearPart_eq_zero (hab p hp) e))
  have hFne : ∀ q ∈ Q, q ∉ S → F q ≠ 0 := fun q hq hqS e =>
    hqS (hfin.mem_toFinset.2 (hbd q hq (sub_eq_zero.1 e)))
  let G : ℝ × ℝ → ℂ := fun q =>
    if q ∈ S then (∏ p ∈ S.erase q, M p q)⁻¹ else F q / ∏ p ∈ S, M p q
  have hGne : ∀ q ∈ Q, G q ≠ 0 := fun q hq => by
    simp only [G]
    split_ifs with hqS
    · exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun p hp =>
        hMne p (Finset.mem_of_mem_erase hp) q (Finset.ne_of_mem_erase hp).symm)
    · exact div_ne_zero (hFne q hq hqS) (Finset.prod_ne_zero_iff.2 fun p hp =>
        hMne p hp q fun e => hqS (e ▸ hp))
  have hMc : ∀ p, Continuous (M p) := fun p =>
    (linearPart (a p) (b p)).continuous.comp (continuous_id.sub continuous_const)
  have hFc : ContinuousOn F Q :=
    (hu.comp continuousOn_fst fun _ hq => hq.1).sub
      (hv.comp continuousOn_snd fun _ hq => hq.2)
  have hGc : ContinuousOn G Q := by
    intro q hq
    by_cases hqS : q ∈ S
    · rw [← continuousWithinAt_sdiff_self]
      have hr : Tendsto (fun x => F x / M q x * (∏ p ∈ S.erase q, M p x)⁻¹) (𝓝[≠] q)
          (𝓝 (1 * (∏ p ∈ S.erase q, M p q)⁻¹)) :=
        (tendsto_sub_div_linearPart (hS q hqS).2.2 (ha q hqS) (hb q hqS) (hab q hqS)).mul
          (((continuous_finsetProd _ fun p _ => hMc p).tendsto q).inv₀
            (Finset.prod_ne_zero_iff.2 fun p hp => hMne p (Finset.mem_of_mem_erase hp) q
              (Finset.ne_of_mem_erase hp).symm) |>.mono_left nhdsWithin_le_nhds)
      show Tendsto G (𝓝[Q \ {q}] q) (𝓝 (G q))
      rw [show G q = 1 * (∏ p ∈ S.erase q, M p q)⁻¹ by simp [G, hqS]]
      refine (hr.congr' ?_).mono_left (nhdsWithin_mono q fun x hx => hx.2)
      have hev : ∀ᶠ x in 𝓝 q, x ∉ S.erase q :=
        (S.erase q).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp)
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne
      have hxS : x ∉ S := fun hxS => hx (Finset.mem_erase.2 ⟨hne, hxS⟩)
      simp only [G, if_neg hxS, ← Finset.mul_prod_erase S (fun p => M p x) hqS]
      rw [div_mul_eq_div_div, div_eq_mul_inv (F x / M q x)]
    · have hcont : ContinuousWithinAt (fun x => F x / ∏ p ∈ S, M p x) Q q :=
        (hFc q hq).div (continuous_finsetProd _ fun p _ => hMc p).continuousWithinAt
          (Finset.prod_ne_zero_iff.2 fun p hp => hMne p hp q fun e => hqS (e ▸ hp))
      have hev : ∀ᶠ x in 𝓝[Q] q, x ∉ S :=
        (S.finite_toSet.isClosed.isOpen_compl.eventually_mem (by simpa using hqS)).filter_mono
          nhdsWithin_le_nhds
      exact hcont.congr_of_eventuallyEq (hev.mono fun x hx => by simp [G, hx]) (by simp [G, hqS])
  -- a logarithm of the quotient on the square
  let ι : I × I → ℝ × ℝ := fun x => ((x.1 : ℝ), (x.2 : ℝ))
  have hι : ∀ x, ι x ∈ Q := fun x => ⟨x.1.2, x.2.2⟩
  let H : C(I × I, ℂ) := ⟨fun x => G (ι x),
    hGc.comp_continuous (by fun_prop : Continuous ι) hι⟩
  let H₀ : C(I × PUnit.{1}, ℂ) := ⟨fun x => H (0, x.1), by fun_prop⟩
  obtain ⟨L₀, hL₀, -⟩ := exists_log_homotopy H₀ (fun x => hGne _ (hι _))
    (ContinuousMap.const _ (log (H (0, 0))))
    (fun _ => Complex.exp_log (hGne _ (hι _)))
  obtain ⟨L, hL, -⟩ := exists_log_homotopy H (fun x => hGne _ (hι _))
    ⟨fun s => L₀ (s, PUnit.unit), by fun_prop⟩ (fun s => hL₀ _)
  -- the four sides
  have hedge : ∀ (e : C(I, I × I)) (ℓ : C(I, ℂ)), (∀ x, exp (ℓ x) = F (ι (e x))) →
      (∀ p ∈ S, ∀ x : I, ι (e x) - p =
        (1 - (x : ℝ)) • (ι (e 0) - p) + (x : ℝ) • (ι (e 1) - p)) →
      (∀ p ∈ S, (conj (M p (ι (e 0))) * M p (ι (e 1))).im ≠ 0) →
      ℓ 1 - ℓ 0 = L (e 1) - L (e 0) + ∑ p ∈ S, log (M p (ι (e 1)) / M p (ι (e 0))) := by
    intro e ℓ hℓ hseg him
    have hnot : ∀ x, ι (e x) ∉ S := fun x hx =>
      Complex.exp_ne_zero _ ((hℓ x).trans (sub_eq_zero.2 (hS _ hx).2.2))
    refine sub_eq_of_exp_eq_prod (G := fun x => H (e x)) S (F := fun x => F (ι (e x)))
      (M := fun p x => M p (ι (e x))) (L := fun x => L (e x)) ℓ.continuous (by fun_prop)
      (fun p => (hMc p).comp (by fun_prop)) (fun p hp x => ?_) hℓ (fun x => hL _) fun x => ?_
    · show M p (ι (e x)) / M p (ι (e 0)) ∈ slitPlane
      have : M p (ι (e x)) = (1 - (x : ℝ)) • M p (ι (e 0)) + (x : ℝ) • M p (ι (e 1)) := by
        simp only [M, hseg p hp x, map_add, map_smul]
      rw [this]
      exact segment_div_mem_slitPlane (him p hp)
    · show F (ι (e x)) = G (ι (e x)) * ∏ p ∈ S, M p (ι (e x))
      simp only [G, if_neg (hnot x)]
      rw [div_mul_cancel₀]
      exact Finset.prod_ne_zero_iff.2 fun p hp => hMne p hp _ fun he => hnot x (he ▸ hp)
  have hIoo : ∀ p ∈ S, (0 < p.1 ∧ p.1 < 1) ∧ 0 < p.2 ∧ p.2 < 1 :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  have hcross : ∀ p ∈ S, ∀ x y : ℝ × ℝ, (conj (M p x) * M p y).im =
      -((conj (a p) * b p).im * ((x.1 - p.1) * (y.2 - p.2) - (x.2 - p.2) * (y.1 - p.1))) :=
    fun p _ x y => im_conj_linearPart_mul _ _ _ _
  have him : ∀ p ∈ S, ∀ {x y : ℝ × ℝ}, (x.1 - p.1) * (y.2 - p.2) - (x.2 - p.2) * (y.1 - p.1) ≠ 0 →
      (conj (M p x) * M p y).im ≠ 0 := fun p hp x y hne => by
    rw [hcross p hp]
    exact neg_ne_zero.2 (mul_ne_zero (hab p hp) hne)
  have hIB := hedge ⟨fun x => (x, 0), by fun_prop⟩ ℓB hB
    (fun p _ x => by ext <;> simp [ι] <;> ring)
    (fun p hp => him p hp (by simp [ι]; nlinarith [hIoo p hp]))
  have hIR := hedge ⟨fun x => (1, x), by fun_prop⟩ ℓR hR
    (fun p _ x => by ext <;> simp [ι] <;> ring)
    (fun p hp => him p hp (by simp [ι]; nlinarith [hIoo p hp]))
  have hIT := hedge ⟨fun x => (σ x, 1), by fun_prop⟩ ℓT hT
    (fun p _ x => by ext <;> simp [ι] <;> ring)
    (fun p hp => him p hp (by simp [ι]; nlinarith [hIoo p hp]))
  have hIL := hedge ⟨fun x => (0, σ x), by fun_prop⟩ ℓL hLft
    (fun p _ x => by ext <;> simp [ι] <;> ring)
    (fun p hp => him p hp (by simp [ι]; nlinarith [hIoo p hp]))
  let z : ℝ × ℝ → Fin 4 → ℂ := fun p => ![M p (0, 0), M p (1, 0), M p (1, 1), M p (0, 1)]
  have hturn : ℓB 1 - ℓB 0 + (ℓR 1 - ℓR 0) + (ℓT 1 - ℓT 0) + (ℓL 1 - ℓL 0) =
      ∑ p ∈ S, ∑ k : Fin 4, log (z p (k + 1) / z p k) := by
    simp only [ι, ContinuousMap.coe_mk, unitInterval.symm_zero, unitInterval.symm_one,
      Set.Icc.coe_zero, Set.Icc.coe_one] at hIB hIR hIT hIL
    simp only [Fin.sum_univ_four, Finset.sum_add_distrib, z]
    simp only [show (3 : Fin 4) + 1 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hIB + hIR + hIT + hIL
  rw [hturn, Finset.sum_div, Complex.exp_sum,
    Finset.prod_congr rfl fun p hp => exp_half_turn (z := z p) ?_, Finset.prod_const,
    Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hIoo p hp
  have key : ∀ k, ∃ e : ℝ, 0 < e ∧
      (conj (z p k) * z p (k + 1)).im = -((conj (a p) * b p).im * e) := by
    intro k
    fin_cases k
    · exact ⟨p.2, h3, (hcross p hp (0, 0) (1, 0)).trans (by ring)⟩
    · exact ⟨1 - p.1, by linarith, (hcross p hp (1, 0) (1, 1)).trans (by ring)⟩
    · exact ⟨1 - p.2, by linarith, (hcross p hp (1, 1) (0, 1)).trans (by ring)⟩
    · exact ⟨p.1, h1, (hcross p hp (0, 1) (0, 0)).trans (by ring)⟩
  rcases lt_or_gt_of_ne (hab p hp) with hd | hd
  · refine Or.inl fun k => ?_
    obtain ⟨e, he, hk⟩ := key k
    nlinarith
  · refine Or.inr fun k => ?_
    obtain ⟨e, he, hk⟩ := key k
    nlinarith

/-- A logarithm of a path in a half plane off zero. -/
private def sideLog (F : C(I, ℂ)) (hF : ∀ x, F x / F 0 ∈ slitPlane) : C(I, ℂ) :=
  ⟨fun x => log (F x / F 0) + log (F 0),
    ((F.continuous.div_const _).clog hF).add continuous_const⟩

private lemma exp_sideLog {F : C(I, ℂ)} (hF : ∀ x, F x / F 0 ∈ slitPlane) (x : I) :
    exp (sideLog F hF x) = F x := by
  have h0 : F 0 ≠ 0 := fun h => Complex.slitPlane_ne_zero (hF 0) (by simp [h])
  simp [sideLog, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hF x)),
    Complex.exp_log h0, h0]

private lemma sideLog_sub {F : C(I, ℂ)} (hF : ∀ x, F x / F 0 ∈ slitPlane) :
    sideLog F hF 1 - sideLog F hF 0 = log (F 1 / F 0) := by
  have h0 : F 0 ≠ 0 := fun h => Complex.slitPlane_ne_zero (hF 0) (by simp [h])
  simp [sideLog, h0]

namespace IsChordPair

variable (h : IsChordPair u v)

include h

theorem norm_le_left {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖u s‖ ≤ 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact h.norm_left.1.le
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact h.norm_left.2.le
  exact (h.norm_lt_left s ⟨h0, h1⟩).le

theorem norm_le_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact h.norm_right.1.le
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact h.norm_right.2.le
  exact (h.norm_lt_right t ⟨h0, h1⟩).le

theorem left_ne {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : u s ≠ v 0 ∧ u s ≠ v 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact ⟨h.ends_ne.1, h.ends_ne.2.1⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact ⟨h.ends_ne.2.2.1, h.ends_ne.2.2.2⟩
  have := h.norm_lt_left s ⟨h0, h1⟩
  exact ⟨fun e => by simp [e, h.norm_right.1] at this, fun e => by simp [e, h.norm_right.2] at this⟩

theorem right_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : v t ≠ u 0 ∧ v t ≠ u 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact ⟨h.ends_ne.1.symm, h.ends_ne.2.2.1.symm⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact ⟨h.ends_ne.2.1.symm, h.ends_ne.2.2.2.symm⟩
  have := h.norm_lt_right t ⟨h0, h1⟩
  exact ⟨fun e => by simp [e, h.norm_left.1] at this, fun e => by simp [e, h.norm_left.2] at this⟩

/-- The meetings are the zeros of `u s - v t` on the closed square. -/
theorem mem_meetings_iff {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    p ∈ meetings u v ↔ u p.1 = v p.2 := by
  refine ⟨fun hm => hm.2.2, fun he => ⟨⟨hp.1.1.lt_of_ne ?_, hp.1.2.lt_of_ne ?_⟩,
    ⟨hp.2.1.lt_of_ne ?_, hp.2.2.lt_of_ne ?_⟩, he⟩⟩ <;> intro e
  · exact (h.right_ne hp.2).1 (by rw [← he, ← e])
  · exact (h.right_ne hp.2).2 (by rw [← he, e])
  · exact (h.left_ne hp.1).1 (by rw [he, ← e])
  · exact (h.left_ne hp.1).2 (by rw [he, e])

/-- The parity of the number of meetings of two chords is given by the turn of their ends. -/
theorem neg_one_pow_card :
    (-1 : ℂ) ^ (meetings u v).ncard = exp (endsTurn (u 0) (u 1) (v 0) (v 1) / 2) := by
  let FB : C(I, ℂ) := ⟨fun x => u x - v 0, (h.continuousOn_left.comp_continuous
    continuous_subtype_val fun x => x.2).sub continuous_const⟩
  let FR : C(I, ℂ) := ⟨fun x => u 1 - v x, continuous_const.sub
    (h.continuousOn_right.comp_continuous continuous_subtype_val fun x => x.2)⟩
  let FT : C(I, ℂ) := ⟨fun x => u (σ x) - v 1, (h.continuousOn_left.comp_continuous
    (continuous_subtype_val.comp unitInterval.continuous_symm) fun x => (σ x).2).sub
      continuous_const⟩
  let FL : C(I, ℂ) := ⟨fun x => u 0 - v (σ x), continuous_const.sub
    (h.continuousOn_right.comp_continuous (continuous_subtype_val.comp unitInterval.continuous_symm)
      fun x => (σ x).2)⟩
  have hsB : ∀ x, FB x / FB 0 ∈ slitPlane := fun x => div_mem_slitPlane (κ := -conj (v 0))
    (by
      have := re_conj_mul_sub_pos h.norm_right.1 (h.norm_le_left x.2) (h.left_ne x.2).1
      simp [FB, mul_sub, neg_mul] at this ⊢; linarith)
    (by
      have := re_conj_mul_sub_pos h.norm_right.1 h.norm_left.1.le h.ends_ne.1
      simp [FB, mul_sub, neg_mul] at this ⊢; linarith)
  have hsR : ∀ x, FR x / FR 0 ∈ slitPlane := fun x => div_mem_slitPlane (κ := conj (u 1))
    (by
      have := re_conj_mul_sub_pos h.norm_left.2 (h.norm_le_right x.2) (h.right_ne x.2).2
      simpa [FR, mul_sub] using this)
    (by
      have := re_conj_mul_sub_pos h.norm_left.2 h.norm_right.1.le h.ends_ne.2.2.1.symm
      simpa [FR, mul_sub] using this)
  have hsT : ∀ x, FT x / FT 0 ∈ slitPlane := fun x => div_mem_slitPlane (κ := -conj (v 1))
    (by
      have := re_conj_mul_sub_pos h.norm_right.2 (h.norm_le_left (σ x).2) (h.left_ne (σ x).2).2
      simp [FT, mul_sub, neg_mul] at this ⊢; linarith)
    (by
      have := re_conj_mul_sub_pos h.norm_right.2 h.norm_left.2.le h.ends_ne.2.2.2
      simp [FT, mul_sub, neg_mul] at this ⊢; linarith)
  have hsL : ∀ x, FL x / FL 0 ∈ slitPlane := fun x => div_mem_slitPlane (κ := conj (u 0))
    (by
      have := re_conj_mul_sub_pos h.norm_left.1 (h.norm_le_right (σ x).2) (h.right_ne (σ x).2).1
      simpa [FL, mul_sub] using this)
    (by
      have := re_conj_mul_sub_pos h.norm_left.1 h.norm_right.2.le h.ends_ne.2.1.symm
      simpa [FL, mul_sub] using this)
  rw [neg_one_pow_ncard_meetings h.continuousOn_left h.continuousOn_right
    (fun p hp he => (h.mem_meetings_iff hp).2 he) h.transversal
    (ℓB := sideLog FB hsB) (ℓR := sideLog FR hsR) (ℓT := sideLog FT hsT) (ℓL := sideLog FL hsL)
    (exp_sideLog hsB) (exp_sideLog hsR) (exp_sideLog hsT) (exp_sideLog hsL),
    sideLog_sub, sideLog_sub, sideLog_sub, sideLog_sub]
  simp [FB, FR, FT, FL, endsTurn]

end IsChordPair

/-- A closed curve meets a chord of the disc that it is inside, or another closed curve, an even
number of times. -/
theorem even_ncard_meetings_of_closed (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hclosed : u 0 = u 1)
    (hseam : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ u 0)
    (hends : (v 0 = v 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, u s ≠ v 0) ∨
      (‖v 0‖ = 1 ∧ ‖v 1‖ = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ < 1))
    (htr : IsTransversal u v) : Even (meetings u v).ncard := by
  have hvu : ∀ s ∈ Icc (0 : ℝ) 1, u s ≠ v 0 ∧ u s ≠ v 1 := fun s hs => by
    rcases hends with ⟨e, hne⟩ | ⟨h0, h1, hlt⟩
    · exact ⟨hne s hs, e ▸ hne s hs⟩
    · exact ⟨fun e => (hlt s hs).ne (by rw [e, h0]), fun e => (hlt s hs).ne (by rw [e, h1])⟩
  have hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u p.1 = v p.2 → p ∈ meetings u v := by
    refine fun p hp he => ⟨⟨hp.1.1.lt_of_ne ?_, hp.1.2.lt_of_ne ?_⟩,
      ⟨hp.2.1.lt_of_ne ?_, hp.2.2.lt_of_ne ?_⟩, he⟩ <;> intro e
    · exact hseam _ hp.2 (by rw [← he, ← e])
    · exact hseam _ hp.2 (by rw [← he, e, hclosed])
    · exact (hvu _ hp.1).1 (by rw [he, ← e])
    · exact (hvu _ hp.1).2 (by rw [he, e])
  -- any nowhere zero path has a logarithm
  have hlog : ∀ F : C(I, ℂ), (∀ x, F x ≠ 0) → ∃ ℓ : C(I, ℂ), ∀ x, exp (ℓ x) = F x := fun F hF => by
    obtain ⟨K, hK, -⟩ := exists_log_homotopy (⟨fun x => F x.1, by fun_prop⟩ : C(I × PUnit.{1}, ℂ))
      (fun x => hF _) (ContinuousMap.const _ (log (F 0))) (fun _ => Complex.exp_log (hF _))
    exact ⟨⟨fun x => K (x, PUnit.unit), by fun_prop⟩, fun x => hK _⟩
  let FB : ℝ → C(I, ℂ) := fun w => ⟨fun x => u x - v w, (hu.comp_continuous
    continuous_subtype_val fun x => x.2).sub continuous_const⟩
  let FR : C(I, ℂ) := ⟨fun x => u 1 - v x, continuous_const.sub
    (hv.comp_continuous continuous_subtype_val fun x => x.2)⟩
  obtain ⟨ℓR, hR⟩ := hlog FR fun x => sub_ne_zero.2 fun e => hseam x x.2 (hclosed ▸ e.symm)
  -- along the bottom and the top together the logarithm returns
  obtain ⟨ℓB, ℓT, hB, hT, hBT⟩ : ∃ ℓB ℓT : C(I, ℂ), (∀ x : I, exp (ℓB x) = u x - v 0) ∧
      (∀ x : I, exp (ℓT x) = u (σ x) - v 1) ∧ ℓB 1 - ℓB 0 + (ℓT 1 - ℓT 0) = 0 := by
    rcases hends with ⟨e, -⟩ | ⟨h0, h1, hlt⟩
    · obtain ⟨ℓ, hℓ⟩ := hlog (FB 0) fun x => sub_ne_zero.2 (hvu x x.2).1
      exact ⟨ℓ, ⟨fun x => ℓ (σ x), by fun_prop⟩, hℓ, fun x => by rw [← e]; exact hℓ (σ x),
        by simp⟩
    · have hslit : ∀ w : ℝ, ‖v w‖ = 1 → ∀ x, FB w x / FB w 0 ∈ slitPlane := fun w hw x => by
        have key : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (-conj (v w) * (u s - v w)).re := fun s hs => by
          have := re_conj_mul_sub_pos hw (hlt s hs).le fun e => (hlt s hs).ne (e ▸ hw)
          simp [mul_sub, neg_mul] at this ⊢
          linarith
        exact div_mem_slitPlane (key _ x.2) (key _ (left_mem_Icc.2 zero_le_one))
      -- each of them by itself returns
      have hside : ∀ w : ℝ, ‖v w‖ = 1 →
          ∃ ℓ : C(I, ℂ), (∀ x : I, exp (ℓ x) = u x - v w) ∧ ℓ 1 = ℓ 0 := fun w hw => by
        refine ⟨sideLog (FB w) (hslit w hw), exp_sideLog (hslit w hw), sub_eq_zero.1 ?_⟩
        rw [sideLog_sub (hslit w hw), show FB w 1 = FB w 0 by simp [FB, hclosed],
          div_self fun e => Complex.slitPlane_ne_zero (hslit w hw 0) (by simp [e]),
          Complex.log_one]
      obtain ⟨ℓ₀, hℓ₀, e₀⟩ := hside 0 h0
      obtain ⟨ℓ₁, hℓ₁, e₁⟩ := hside 1 h1
      exact ⟨ℓ₀, ⟨fun x => ℓ₁ (σ x), by fun_prop⟩, hℓ₀, fun x => hℓ₁ (σ x),
        by simp [e₀, e₁]⟩
  have key := neg_one_pow_ncard_meetings hu hv hbd htr hB (ℓR := ℓR) (fun x => hR x) hT
    (ℓL := ⟨fun x => ℓR (σ x), by fun_prop⟩) (fun x => by rw [hclosed]; exact hR (σ x))
  have hsum : ℓB 1 - ℓB 0 + (ℓR 1 - ℓR 0) + (ℓT 1 - ℓT 0) + (ℓR 0 - ℓR 1) = 0 := by
    linear_combination hBT
  simp only [ContinuousMap.coe_mk, unitInterval.symm_zero, unitInterval.symm_one, hsum, zero_div,
    Complex.exp_zero] at key
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 key

/-- Two pairs of chords with the same ends meet in numbers of points of the same parity. -/
theorem card_mod_two_eq {u' v' : ℝ → ℂ} (h : IsChordPair u v) (h' : IsChordPair u' v')
    (hu₀ : u 0 = u' 0) (hu₁ : u 1 = u' 1) (hv₀ : v 0 = v' 0) (hv₁ : v 1 = v' 1) :
    (meetings u v).ncard % 2 = (meetings u' v').ncard % 2 := by
  have e : (-1 : ℂ) ^ (meetings u v).ncard = (-1) ^ (meetings u' v').ncard := by
    rw [h.neg_one_pow_card, h'.neg_one_pow_card, hu₀, hu₁, hv₀, hv₁]
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (meetings u' v').ncard)] at e
  rcases Nat.mod_two_eq_zero_or_one (meetings u v).ncard with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (meetings u' v').ncard with h2 | h2 <;>
    rw [h1, h2] at e ⊢ <;> norm_num at e

end Canon.ChordParity

end
