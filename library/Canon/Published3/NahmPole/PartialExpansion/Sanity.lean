/-
Tests for expansions at a boundary up to a remainder of a given order.
-/
import Canon.Published3.NahmPole.PartialExpansion
import Canon.Published3.NahmPole.Conormal.Sanity
import Canon.Gauge.NahmPole.Polyhomogeneous.Sanity
import Canon.Lemmas.Links3.NahmPole.Conormal

/-!
# Tests for partial expansions

* Polyhomogeneous functions have expansions to every order, among them the functions that are
  smooth up to the boundary.
* Functions that are conormal of order `M` have expansions to the order `M`, without any terms.
* `1 / log y` has an expansion to the order zero and none to the order one.
* A function that vanishes to infinite order while its derivatives grow faster than every power has
  no expansion of any order.
-/

noncomputable section

namespace Published3.PartialExpansionSanity

open Set Filter KapustinWitten KapustinWitten.PolyhomogeneousSanity ConormalSanity
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of a relatively open part of the half space above its boundary points is relatively
open. -/
theorem above_eq {S : Set Coord} (hS : ∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) :
    ∃ U : Set Coord, IsOpen U ∧
      {z ∈ S | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ S} = U ∩ {z | 0 ≤ z 3} := by
  obtain ⟨U, hU, rfl⟩ := hS
  have hc : Continuous fun z : Coord => (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) := by
    refine continuous_pi fun μ => ?_
    induction μ using Fin.lastCases with
    | last => exact continuous_const.congr fun z =>
        (Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) (Fin.init z : Fin 3 → ℝ)).symm
    | cast a => exact (continuous_apply a.castSucc).congr fun z =>
        (Fin.snoc_castSucc (α := fun _ => ℝ) (0 : ℝ) (Fin.init z : Fin 3 → ℝ) a).symm
  refine ⟨U ∩ (fun z : Coord => (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord)) ⁻¹' U,
    hU.inter (hU.preimage hc), ?_⟩
  have h0 (x : Fin 3 → ℝ) : 0 ≤ (Fin.snoc x 0 : Coord) 3 :=
    (Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) x).ge
  ext z
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h0 _⟩⟩

/-- Conormality on a smaller relatively open part of the half space. -/
theorem isConormalOn_subset {k : ℕ∞} {a : ℝ} {S T : Set Coord} {f : Coord → E} (hTS : T ⊆ S)
    (hT : ∃ U : Set Coord, IsOpen U ∧ T = U ∩ {z | 0 ≤ z 3}) (h : IsConormalOn k a S f) :
    IsConormalOn k a T f :=
  ⟨hT, h.2.1.mono (inter_subset_inter_left _ hTS), fun l hl z₀ hz₀ h0 => by
    obtain ⟨C, hC⟩ := h.2.2 l hl z₀ (hTS hz₀) h0
    exact ⟨C, nhdsWithin_mono _ (inter_subset_inter_left _ hTS) hC⟩⟩

/-- An expansion to some order is one to every lower order. -/
theorem hasExpansionTo_mono {M M' : ℝ} (hM : M' ≤ M) {S : Set Coord} {f : Coord → E}
    (h : HasExpansionTo M S f) : HasExpansionTo M' S f := by
  obtain ⟨hS, hf, I, c, hc, hr⟩ := h
  exact ⟨hS, hf, I, c, hc, isConormalOn_mono le_rfl hM hr⟩

/-- A function that is conormal of order `M` has an expansion to the order `M`, without terms. -/
theorem hasExpansionTo_of_isConormalOn {M : ℝ} {S : Set Coord} {f : Coord → E}
    (h : IsConormalOn ⊤ M S f) : HasExpansionTo M S f :=
  ⟨h.1, h.2.1, ∅, 0, fun _ h => absurd h (Finset.notMem_empty _), by
    simpa using isConormalOn_subset (sep_subset _ _) (above_eq h.1) h⟩

/-- **Polyhomogeneous functions have expansions to every order.** -/
theorem hasExpansionTo_of_isPolyhomogeneousOn {S : Set Coord} {f : Coord → E}
    (h : IsPolyhomogeneousOn S f) (M : ℝ) : HasExpansionTo M S f := by
  obtain ⟨hS, hf, I, c, hfin, hc, hexp⟩ := h
  refine ⟨hS, hf, (hfin M).toFinset, c, fun q hq => hc q ((hfin M).mem_toFinset.1 hq).1,
    above_eq hS, ?_, fun l _ z₀ hz₀ h0 => ?_⟩
  · have hsub : {z ∈ S | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ S} ∩ {z | 0 < z 3} ⊆
        S ∩ {z | 0 < z 3} := inter_subset_inter_left _ (sep_subset _ _)
    refine (hf.mono hsub).sub (ContDiffOn.sum fun q hq => ?_)
    have hy : ContDiffOn ℝ ∞ (fun z : Coord => z 3)
        ({z ∈ S | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ S} ∩ {z | 0 < z 3}) :=
      (contDiff_apply ℝ ℝ 3).contDiffOn
    have hne : ∀ z ∈ {z ∈ S | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ S} ∩ {z | 0 < z 3},
        z 3 ≠ 0 := fun z hz => (show 0 < z 3 from hz.2).ne'
    have hL := hy.log hne
    have hi : ContDiffOn ℝ ∞ (fun z : Coord => c q (Fin.init z))
        ({z ∈ S | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ S} ∩ {z | 0 < z 3}) :=
      (hc q ((hfin M).mem_toFinset.1 hq).1).comp
        (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ _).contDiffOn fun z hz => hz.1.2
    exact ((hy.rpow_const_of_ne hne).mul (hL.pow q.2)).smul
      (((contDiffOn_const.mul hL).cos.smul hi.fst).sub ((contDiffOn_const.mul hL).sin.smul hi.snd))
  · obtain ⟨C, hC⟩ := hexp M l z₀ hz₀.1 h0
    refine ⟨C, ?_⟩
    simp only [finsum_mem_eq_finite_toFinset_sum _ (hfin M)] at hC
    exact nhdsWithin_mono _ (inter_subset_inter_left _ (sep_subset _ _)) hC

/-- Functions that are smooth up to the boundary have expansions to every order. -/
theorem hasExpansionTo_of_contDiff {f : Coord → E} (hf : ContDiff ℝ ∞ f) (M : ℝ) :
    HasExpansionTo M half f :=
  hasExpansionTo_of_isPolyhomogeneousOn (isPolyhomogeneousOn_smooth hf) M

/-- The square root of `y` has an expansion to the order one. -/
theorem hasExpansionTo_sqrt : HasExpansionTo 1 half fun z => z 3 ^ (1 / 2 : ℝ) :=
  hasExpansionTo_of_isPolyhomogeneousOn isPolyhomogeneousOn_sqrt 1

/-- A function with a kink has no expansion, even if the kink is not above a boundary point. -/
theorem not_hasExpansionTo_kink :
    ¬ HasExpansionTo 0 {z : Coord | 1 < z 3} fun z => |z 3 - 2| := by
  rintro ⟨-, hf, -⟩
  have hmem : ({z : Coord | 1 < z 3} ∩ {z | 0 < z 3}) ∈ 𝓝 (Pi.single 3 ((0 : ℝ) + 2) : Coord) :=
    ((isOpen_lt continuous_const (continuous_apply 3)).inter
      (isOpen_lt continuous_const (continuous_apply 3))).mem_nhds (by simp)
  have hline : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 3 (t + 2) : Coord)) 0 :=
    differentiableAt_pi.2 fun μ => by
      by_cases h : μ = 3
      · subst h; simp
      · simp [h]
  have h := ((hf.contDiffAt hmem).differentiableAt (by simp)).comp 0 hline
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using h)

/-- The source's example: `1 / log y` has an expansion to the order zero. -/
theorem hasExpansionTo_inv_log : HasExpansionTo 0 strip fun z => (Real.log (z 3))⁻¹ :=
  hasExpansionTo_of_isConormalOn isConormalOn_inv_log

/-- The part of the half space above its boundary is the half space. -/
theorem above_half : {z ∈ half | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ half} = half :=
  sep_eq_self_iff_mem_true.2 fun z _ =>
    (Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) (Fin.init z : Fin 3 → ℝ)).ge

/-- A function that vanishes to infinite order but has a derivative growing faster than every power
has no expansion of any order. -/
theorem not_hasExpansionTo_flat (M : ℝ) : ¬ HasExpansionTo M half
    fun z => Real.exp (-(z 3)⁻¹) * Real.sin (z 0 * Real.exp (3 * (z 3)⁻¹)) := by
  rintro ⟨-, hf, I, c, hc, hr⟩
  rw [above_half] at hr
  have huniv : {x : Fin 3 → ℝ | (Fin.snoc x 0 : Coord) ∈ half} = univ :=
    eq_univ_of_forall fun x => (Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) x).ge
  rw [huniv] at hc
  have hP := isPolyhomogeneousOn_sum (s := I) (c := c) (fun q hq => contDiffOn_univ.1 (hc q hq))
    (f := fun z => ∑ q ∈ I, expansionTerm q (c q) z) fun _ _ => rfl
  obtain ⟨a, ha⟩ := exists_order hP
  have hmem : (0 : Coord) ∈ half := le_refl (0 : ℝ)
  obtain ⟨C, hC⟩ := hr.2.2 [0] le_top 0 hmem rfl
  obtain ⟨D, hD⟩ := ha [0] 0 hmem rfl
  rw [half_inter_pos] at hC hD
  have hval : ∀ s : ℝ, 0 < s → conormalDeriv [0]
      (fun z : Coord => Real.exp (-(z 3)⁻¹) * Real.sin (z 0 * Real.exp (3 * (z 3)⁻¹)))
        (point 0 s) = Real.exp (2 * s⁻¹) := fun s hs => by
    have hne : point 0 s 3 ≠ 0 := by simp [point, hs.ne']
    have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 (point 0 s)
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 (point 0 s)
    have hi := (hasDerivAt_inv hne).comp_hasFDerivAt (point 0 s) h3
    have hF := hi.neg.exp.mul ((h0.mul (hi.const_mul 3).exp).sin)
    show (if (0 : Fin 4) = 3 then _ else _) • fderiv ℝ (fun z : Coord => _) _ _ = _
    erw [hF.fderiv]
    simp [point, ← Real.exp_add]
    ring_nf
  have hlim := (tendsto_exp_mul_div_rpow_atTop (-min M a) 2 two_pos).comp tendsto_inv_nhdsGT_zero
  have hpath := tendsto_point (a := fun _ => 0) tendsto_const_nhds
  obtain ⟨s, h1, h2, h3, hs⟩ := ((hpath.eventually hC).and ((hpath.eventually hD).and
    ((hlim.eventually_gt_atTop (|C| + |D|)).and (Ioo_mem_nhdsGT one_pos)))).exists
  have hpos : point 0 s ∈ half ∩ {z | 0 < z 3} := half_inter_pos ▸
    (show 0 < point 0 s 3 by simpa [point] using hs.1)
  have hs3 : point 0 s 3 = s := by simp [point]
  have hopen : IsOpen (half ∩ {z | 0 < z 3}) := half_inter_pos ▸ isOpen_pos
  have hd1 := ((hf.contDiffAt (hopen.mem_nhds hpos)).differentiableAt (by simp))
  have hd2 := ((hP.2.1.contDiffAt (hopen.mem_nhds hpos)).differentiableAt (by simp))
  have hsub : conormalDeriv [0] (fun z : Coord => Real.exp (-(z 3)⁻¹) *
      Real.sin (z 0 * Real.exp (3 * (z 3)⁻¹)) - ∑ q ∈ I, expansionTerm q (c q) z) (point 0 s) =
        Real.exp (2 * s⁻¹) - conormalDeriv [0] (fun z => ∑ q ∈ I, expansionTerm q (c q) z)
          (point 0 s) := by
    rw [← hval s hs.1]
    simp only [conormalDeriv, fderiv_fun_sub hd1 hd2]
    exact smul_sub _ _ _
  rw [hsub, hs3] at h1
  rw [hs3] at h2
  rw [Function.comp_apply, Real.inv_rpow hs.1.le, Real.rpow_neg hs.1.le, inv_inv,
    lt_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)] at h3
  have hM := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (min_le_left M a)
  have ha' := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (min_le_right M a)
  have h4 : C * s ^ M ≤ |C| * s ^ min M a :=
    mul_le_mul (le_abs_self C) hM (Real.rpow_nonneg hs.1.le _) (abs_nonneg C)
  have h5 : D * s ^ a ≤ |D| * s ^ min M a :=
    mul_le_mul (le_abs_self D) ha' (Real.rpow_nonneg hs.1.le _) (abs_nonneg D)
  have h6 := norm_sub_norm_le (Real.exp (2 * s⁻¹))
    (conormalDeriv [0] (fun z => ∑ q ∈ I, expansionTerm q (c q) z) (point 0 s))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h6
  linarith

/-- The part of the strip above its boundary is the strip. -/
theorem above_strip :
    {z ∈ strip | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ strip} = strip := by
  refine sep_eq_self_iff_mem_true.2 fun z _ => ?_
  have h : (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) 3 = 0 :=
    Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) (Fin.init z : Fin 3 → ℝ)
  exact ⟨h.trans_lt one_pos, h.ge⟩

/-- The function `1 / log y` has no expansion to the order one: the finite sum would be killed by a
combination of powers of `y ∂_y`, which leaves a power of `1 / log y`. -/
theorem not_hasExpansionTo_inv_log : ¬ HasExpansionTo 1 strip fun z => (Real.log (z 3))⁻¹ := by
  rintro ⟨-, -, s, c, hc, hexp⟩
  rw [above_strip] at hexp
  have hc' : ∀ q ∈ s, ContDiff ℝ ∞ (c q) := fun q hq => by
    have huniv : {x | (Fin.snoc x 0 : Coord) ∈ strip} = univ := by
      refine eq_univ_of_forall fun x => ?_
      have h : (Fin.snoc x 0 : Coord) 3 = 0 := Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) x
      exact ⟨h.trans_lt one_pos, h.ge⟩
    exact contDiffOn_univ.1 (huniv ▸ hc q hq)
  set P : Coord → ℝ := fun w => ∑ q ∈ s, expansionTerm q (c q) w
  have hP : IsTermSum s P := isTermSum_sum hc' fun _ _ => rfl
  -- the functions on the normal axis spanned by the derivatives of the expansion
  set e : ℝ → Coord := fun y => Pi.single 3 y
  have he : ∀ y, e y 3 = y := fun y => Pi.single_eq_same _ _
  have hinit : ∀ y, Fin.init (e y) = (0 : Fin 3 → ℝ) := fun y => funext fun b =>
    Pi.single_eq_of_ne (show b.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last b).ne) _
  let N : ℕ := s.sup fun q => q.2
  let κ := {q // q ∈ s} × Fin (N + 1) × Bool
  let gen : κ → ℝ → ℝ := fun k y => expansionTerm (k.1.1.1, k.2.1.1)
    (fun _ => if k.2.2 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) (e y)
  have hspan : ∀ g : Coord → ℝ, IsTermSum s g →
      ∃ b : κ → ℝ, ∀ y, 0 < y → g (e y) = ∑ k, b k * gen k y := by
    rintro g ⟨m, q, d, hq, -, hg⟩
    have hterm : ∀ i, ∃ b : κ → ℝ, ∀ y, expansionTerm (q i) (d i) (e y) = ∑ k, b k * gen k y := by
      intro i
      obtain ⟨r, hr, h1, h2⟩ := hq i
      have hN : (q i).2 < N + 1 :=
        Nat.lt_succ_of_le (h2.trans (Finset.le_sup (f := fun q : ℂ × ℕ => q.2) hr))
      set k1 : κ := (⟨r, hr⟩, ⟨(q i).2, hN⟩, true)
      set k2 : κ := (⟨r, hr⟩, ⟨(q i).2, hN⟩, false)
      refine ⟨Pi.single k1 (d i 0).1 + Pi.single k2 (d i 0).2, fun y => ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [Fintype.sum_eq_single k1 (fun x hx => by simp [hx]),
        Fintype.sum_eq_single k2 (fun x hx => by simp [hx]), Pi.single_eq_same, Pi.single_eq_same]
      simp only [gen, k1, k2, expansionTerm, hinit, h1, smul_eq_mul, Bool.false_eq_true, if_true,
        if_false]
      ring
    choose b hb using hterm
    refine ⟨∑ i, b i, fun y hy => ?_⟩
    rw [hg (e y) (show 0 < e y 3 by rwa [he])]
    simp only [hb, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  set J : ℕ → List (Fin 4) := fun j => List.replicate j 3
  choose b hb using fun j => hspan _ (hP.conormalDeriv (J j))
  obtain ⟨a, hrel, j₁, hj₁⟩ := (Fintype.not_linearIndependent_iff (R := ℝ)
    (v := fun j : Fin (Fintype.card κ + 1) => b j)).1 fun h => by
      have := h.fintype_card_le_finrank
      simp at this
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun j => a j ≠ 0).exists_min_image id
    ⟨j₁, by simpa using hj₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj₀ hmin
  have hlow : ∀ j < j₀, a j = 0 := fun j hj => by_contra fun h => (hmin j h).not_gt hj
  have hkill : ∀ y, 0 < y → ∑ j, a j * conormalDeriv (J j) P (e y) = 0 := fun y hy => by
    simp only [hb _ y hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hrel k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]
  -- the derivatives of the remainder
  set R : Coord → ℝ := fun w => (Real.log (w 3))⁻¹ - ∑ q ∈ s, expansionTerm q (c q) w
  have hR : ∀ j, ∀ z ∈ openStrip,
      conormalDeriv (J j) R z = logInvDeriv j (z 3) - conormalDeriv (J j) P z := by
    intro j
    induction j with
    | zero =>
      intro z _
      simp [J, conormalDeriv, R, P, logInvDeriv]
    | succ j ih =>
      intro z hz
      have hev : conormalDeriv (J j) R =ᶠ[𝓝 z]
          fun w => logInvDeriv j (w 3) - conormalDeriv (J j) P w :=
        eventually_of_mem (isOpen_openStrip.mem_nhds hz) ih
      have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
      have hL := hasDerivAt_logInvDeriv j (show 0 < z 3 from hz.1) hz.2
      have hF := (hL.comp_hasFDerivAt z h3).fun_sub
          (((hP.conormalDeriv (J j)).deriv 3).1 z hz.1).hasFDerivAt
      simp only [J, List.replicate_succ, conormalDeriv, if_true, smul_eq_mul]
      rw [show fderiv ℝ (conormalDeriv (J j) R) z = _ from hev.fderiv_eq.trans hF.fderiv]
      simp [mul_sub, mul_div_cancel₀ _ (ne_of_gt (show 0 < z 3 from hz.1)), J]
  -- they are `O(y)` on the axis
  have hpath : Tendsto e (𝓝[>] 0) (𝓝[strip ∩ {z | 0 < z 3}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_single (A := fun _ : Fin 4 => ℝ) 3).tendsto' 0 0
      (Pi.single_zero 3)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    exact ⟨⟨(he y).trans_lt hy.2, hy.1.le.trans_eq (he y).symm⟩, hy.1.trans_eq (he y).symm⟩
  have h0 : (0 : Coord) ∈ strip := by simp [strip]
  choose C hC using fun j => hexp.2.2 (J j) le_top 0 h0 rfl
  refine mul_ne_zero hj₀ (by positivity : ((-1 : ℝ) ^ j₀.1 * j₀.1.factorial) ≠ 0) <|
    tendsto_nhds_unique (tendsto_logInv_combination hlow) ?_
  have hsmall := ((tendsto_rpow_mul_log_pow one_pos (j₀.1 + 1)).norm.mul_const
    (∑ j : Fin (Fintype.card κ + 1), |a j| * C j))
  rw [norm_zero, zero_mul] at hsmall
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [eventually_all.2 fun j : Fin (Fintype.card κ + 1) => hpath.eventually (hC j),
    Ioo_mem_nhdsGT one_pos] with y hy hy01
  have hmem : e y ∈ openStrip := ⟨hy01.1.trans_eq (he y).symm, (he y).trans_lt hy01.2⟩
  have hcomb : ∑ j, a j * logInvDeriv j y = ∑ j, a j * conormalDeriv (J j) R (e y) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hkill y hy01.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR j _ hmem, he]
    ring
  rw [hcomb, norm_mul, Real.rpow_one, norm_mul, Real.norm_of_nonneg hy01.1.le, Finset.mul_sum]
  calc _ ≤ ‖Real.log y ^ (j₀.1 + 1)‖ *
        ∑ j : Fin (Fintype.card κ + 1), |a j| * (C j * y) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul, Real.norm_eq_abs (a j)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (hy j).trans_eq (by rw [he, Real.rpow_one])
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end Published3.PartialExpansionSanity

end
