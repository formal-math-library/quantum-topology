import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion
import Canon.VolumeConjecture.Modularity.Proofs.ProgressionExpansion
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Sum

/-!
# The lattice sum of a cusp at a saddle

At the cusp `a / c` a q-Pochhammer sum splits into sums over lattices of level `M / c`, of any
shift, of the exponentials of `splitExponent`.  The exponent is `M / c` times the rate, plus
`signSum / 2` times `log M`, plus a series in `c / M` with coefficients that do not depend on the
shift.  So the part of the sum over the region of a saddle is `exp ((M / c) rate) M ^ (3 / 2)`
times a series in `M⁻¹`, uniformly in the shift.

## Main definitions

* `VolumeConjecture.ModularityAux.splitCoeff`: the coefficients of the exponent in the level
  `M / c`.

## Main results

* `VolumeConjecture.ModularityAux.exists_norm_splitExponent_sub_sum_le`: the uniform expansion of
  the exponent.
* `VolumeConjecture.ModularityAux.exists_split_lattice_expansion`: the expansion of the sum, with
  its leading coefficient.
* `VolumeConjecture.ModularityAux.exists_box_expansion`: the expansion of the sum over a box of
  the splitting, the same in every box.
-/

noncomputable section

open Complex Finset Filter Topology Asymptotics Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open Canon.FiveTwo (strip isOpen_strip)
open scoped Real Matrix

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {c : ℕ} {a e : ℤ}

/-- The points of a lattice of level `L ≥ 1` in a bounded set are finitely many. -/
theorem finite_setOf_shiftedPoint_mem {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K) {L : ℝ}
    (hL : 1 ≤ L) (δ : Fin n → ℝ) : {k | shiftedPoint L δ k ∈ K}.Finite := by
  obtain ⟨C, -, hC⟩ := exists_card_shiftedPoint_le hK
  by_contra h
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq h (⌊C * L ^ n⌋₊ + 1)
  have := hC L hL δ T fun k hk => hT hk
  rw [hcard, Nat.cast_succ] at this
  linarith [Nat.lt_floor_add_one (C * L ^ n)]

/-- The expansion of a sum over a progression at a point displaced by `d / M`. -/
theorem exists_norm_progressionDilog_translate_sub_sum_le (hc : 0 < c) (e σ : ℤ) {Z : Set ℂ}
    (hZ : IsCompact Z) (hZs : Z ⊆ strip) (d : ℂ) (m : ℕ) :
    ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ t ∈ Z,
      ‖progressionDilog c e M σ (t + d / M) - (M / c : ℝ) * dilog t -
          ∑ i ∈ range (m + 1), translateCoeff d (fun t => dilog t / c)
            (progressionCoeff c e σ) i t / (M : ℂ) ^ i‖ ≤ C / M ^ (m + 1) := by
  obtain ⟨R, hR, hsub⟩ := hZ.exists_cthickening_subset_open isOpen_strip hZs
  obtain ⟨C, M₀, hC⟩ := exists_norm_progressionDilog_sub_sum_le hc e hZ.cthickening hsub m
  obtain ⟨C', L₁, hL₁, hT⟩ := exists_norm_translate_sub_sum_le isOpen_strip
    (F := fun t => dilog t / c) 
    (differentiableOn_dilog.div_const _)
    (differentiableOn_progressionCoeff c e σ) hZ hZs d m
  refine ⟨C + C', max (max 1 L₁) (max M₀ (‖d‖ / R)), fun M hM t ht => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans hM)
  have ht' : t + d / M ∈ Metric.cthickening R Z := by
    refine Metric.mem_cthickening_of_dist_le _ t R Z ht ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_real, Real.norm_eq_abs,
      abs_of_pos hM0, div_le_iff₀ hM0, ← div_le_iff₀' hR]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  rw [add_div]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le
    (hC M (((le_max_left _ _).trans (le_max_right _ _)).trans hM) σ _ ht')
    (hT M (((le_max_right _ _).trans (le_max_left _ _)).trans hM) t ht))
  push_cast
  ring

variable (D : DilogData n)

/-- The coefficient of `(c / M) ^ i` of the exponent of the splitting. -/
def splitCoeff (a : ℤ) (c : ℕ) (e : ℤ) (σ : Fin n → ℤ) (i : ℕ) (z : Fin n → ℂ) : ℂ :=
  (-∑ j, ((D.term j).sign : ℂ) *
      (translateCoeff ((D.term j).offset : ℂ) (fun t => dilog t / c)
        (progressionCoeff c e (termResidue (D.term j) e σ)) i ((D.term j).arg z) -
          endpointCoeff c e i) +
    if i = 0 then 2 * π * I * (linForm D z / c + phaseConst D a c σ) else 0) / (c : ℂ) ^ i

/-- The coefficients are holomorphic. -/
theorem differentiableOn_splitCoeff (σ : Fin n → ℤ) (i : ℕ) :
    DifferentiableOn ℂ (splitCoeff D a c e σ i) D.domain := by
  unfold splitCoeff
  simp only [div_eq_mul_inv]
  refine DifferentiableOn.mul_const ?_ _
  refine DifferentiableOn.fun_add (DifferentiableOn.fun_sum fun j _ =>
    DifferentiableOn.const_mul (DifferentiableOn.sub_const ?_ _) _).fun_neg
    (Differentiable.differentiableOn ?_)
  · exact (differentiableOn_translateCoeff isOpen_strip (differentiableOn_dilog.mul_const _)
      (differentiableOn_progressionCoeff c e _) _ i).comp
      (D.term j).differentiable_arg.differentiableOn fun z (hz : z ∈ D.domain) => hz j
  unfold linForm
  split_ifs <;> fun_prop

/-- **The exponent, less the power of `M` and the constant rate, is the level times the potential
plus a series, uniformly on compact sets.** -/
theorem exists_norm_splitExponent_sub_sum_le (hc : 0 < c) (σ : Fin n → ℤ)
    {Z : Set (Fin n → ℂ)} (hZ : IsCompact Z) (hZD : Z ⊆ D.domain) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ z ∈ Z,
      ‖splitExponent D a c e (c * L) σ z -
          D.signSum * ((Real.log (c * L) / 2 : ℝ) - L * (π * I / 8)) - L * D.potential z -
          ∑ i ∈ range (m + 1), splitCoeff D a c e σ i z / (L : ℂ) ^ i‖ ≤ C / L ^ (m + 1) := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hj : ∀ j, ∃ C L₀ : ℝ, ∀ M : ℝ, L₀ ≤ M → ∀ z ∈ Z,
      ‖progressionDilog c e M (termResidue (D.term j) e σ)
            ((D.term j).arg z + (D.term j).offset / M) -
          (M / c : ℝ) * dilog ((D.term j).arg z) -
          ∑ i ∈ range (m + 1), translateCoeff ((D.term j).offset : ℂ) (fun t => dilog t / c)
            (progressionCoeff c e (termResidue (D.term j) e σ)) i ((D.term j).arg z) /
              (M : ℂ) ^ i‖ ≤
        C / M ^ (m + 1) := fun j => by
    obtain ⟨C, L₀, hC⟩ := exists_norm_progressionDilog_translate_sub_sum_le hc e
      (termResidue (D.term j) e σ) (hZ.image (D.term j).differentiable_arg.continuous)
      (Set.image_subset_iff.2 fun z hz => hZD hz j) ((D.term j).offset : ℂ) m
    exact ⟨C, L₀, fun M hM z hz => hC M hM _ (Set.mem_image_of_mem _ hz)⟩
  choose C L₀ hC using hj
  obtain ⟨C', L', hC'⟩ := exists_norm_progressionDilog_zero_sub_sum_le hc e m
  refine ⟨∑ j, |((D.term j).sign : ℝ)| * (|C j| + |C'|), max 1 (|L'| + ∑ j, |L₀ j|),
    fun L hL z hz => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hcL : L ≤ c * L := le_mul_of_one_le_left hL0.le (Nat.one_le_cast.2 hc)
  have hM : |L'| + ∑ j, |L₀ j| ≤ c * L := ((le_max_right _ _).trans hL).trans hcL
  have hsumL : (0 : ℝ) ≤ ∑ j, |L₀ j| := sum_nonneg fun j _ => abs_nonneg _
  have e1 : splitExponent D a c e (c * L) σ z -
      D.signSum * ((Real.log (c * L) / 2 : ℝ) - L * (π * I / 8)) - L * D.potential z -
      ∑ i ∈ range (m + 1), splitCoeff D a c e σ i z / (L : ℂ) ^ i =
      -∑ j, ((D.term j).sign : ℂ) *
        ((progressionDilog c e (c * L) (termResidue (D.term j) e σ)
              ((D.term j).arg z + (D.term j).offset / (c * L : ℝ)) -
            (c * L / c : ℝ) * dilog ((D.term j).arg z) -
            ∑ i ∈ range (m + 1), translateCoeff ((D.term j).offset : ℂ) (fun t => dilog t / c)
              (progressionCoeff c e (termResidue (D.term j) e σ)) i ((D.term j).arg z) /
                ((c * L : ℝ) : ℂ) ^ i) -
          (progressionDilog c e (c * L) 0 0 -
            ((Real.log (c * L) / 2 : ℝ) - π * I * (c * L : ℝ) / (12 * c)) -
            ∑ i ∈ range (m + 1), endpointCoeff c e i / ((c * L : ℝ) : ℂ) ^ i)) := by
    have hsum : ∑ i ∈ range (m + 1), splitCoeff D a c e σ i z / (L : ℂ) ^ i =
        -∑ j, ((D.term j).sign : ℂ) *
          (∑ i ∈ range (m + 1), translateCoeff ((D.term j).offset : ℂ) (fun t => dilog t / c)
              (progressionCoeff c e (termResidue (D.term j) e σ)) i ((D.term j).arg z) /
                ((c * L : ℝ) : ℂ) ^ i -
            ∑ i ∈ range (m + 1), endpointCoeff c e i / ((c * L : ℝ) : ℂ) ^ i) +
          2 * π * I * (linForm D z / c + phaseConst D a c σ) := by
      simp only [splitCoeff, div_div, ← mul_pow, ← sum_sub_distrib, mul_sum]
      rw [sum_comm, ← sum_neg_distrib]
      push_cast
      simp only [add_div, neg_div, sum_div, sum_add_distrib]
      congr 1
      · exact sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun j _ => by ring)
      · rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
        simp
    have halg : ∀ (u b q : Fin D.numTerms → ℂ) (S t X Y K : ℂ),
        S = (∑ j, ((D.term j).sign : ℂ)) →
        -∑ j, u j + X - S * t - L * (-∑ j, b j + Y) - (-∑ j, q j + K) =
          -∑ j, (u j + ((D.term j).sign : ℂ) * t - L * b j - q j) + (X - L * Y - K) :=
      fun u b q S t X Y K hS => by
        simp only [hS, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
        ring
    rw [hsum, splitExponent, DilogData.potential, mul_div_cancel_left₀ L hcR.ne',
      halg _ _ _ _ _ _ _ _ (by simp [DilogData.signSum])]
    refine (congrArg₂ (· + ·) (congrArg Neg.neg (sum_congr rfl fun j _ => ?_)) ?_).trans
      (add_zero _)
    · rw [dilog_half]
      push_cast
      field_simp
      ring
    · simp only [quadForm, linNForm]
      push_cast
      field_simp
      ring
  rw [e1, norm_neg, sum_div]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, Complex.norm_intCast]
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_div_assoc _ _ _).symm
  refine ((norm_sub_le _ _).trans (add_le_add (hC j _ ?_ z hz) (hC' _ ?_))).trans ?_
  · linarith [single_le_sum (f := fun j => |L₀ j|) (fun _ _ => abs_nonneg _) (mem_univ j),
      le_abs_self (L₀ j), abs_nonneg L']
  · linarith [le_abs_self L']
  · rw [← add_div]
    exact div_le_div₀ (by positivity) (add_le_add (le_abs_self _) (le_abs_self _)) (by positivity)
      (pow_le_pow_left₀ hL0.le hcL _)

/-- The exponent is holomorphic on a compact subset of the domain at large levels. -/
theorem exists_differentiableOn_splitExponent (hc : 0 < c) (σ : Fin n → ℤ)
    {Z : Set (Fin n → ℂ)} (hZ : IsCompact Z) (hZD : Z ⊆ D.domain) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → DifferentiableOn ℂ (splitExponent D a c e (c * L) σ) Z := by
  have hR : ∀ (j : Fin D.numTerms) (g : ℕ), ∃ R : ℝ, 0 < R ∧ (g < c → Metric.cthickening R
      ((fun z => ((g : ℂ) + (D.term j).arg z) / c) '' Z) ⊆ strip) := fun j g => by
    by_cases hg : g < c
    · obtain ⟨R, hR, h⟩ := (hZ.image_of_continuousOn
        ((((D.term j).differentiable_arg.continuous).const_add (g : ℂ)).div_const
          (c : ℂ)).continuousOn).exists_cthickening_subset_open isOpen_strip
        (Set.image_subset_iff.2 fun z hz => mapsTo_progression hg (hZD hz j))
      exact ⟨R, hR, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hg⟩
  choose R hR hsub using hR
  set B : Fin D.numTerms → ℝ := fun j => |((D.term j).offset : ℝ)| + 1
  have hB : ∀ j g, 0 ≤ B j / R j g := fun j g => div_nonneg (by positivity) (hR j g).le
  refine ⟨max 1 (∑ j, ∑ g ∈ range c, B j / R j g), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hM : 1 ≤ c * L := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hc) hL1
  have hM0 : 0 < c * L := one_pos.trans_le hM
  refine DifferentiableOn.add (DifferentiableOn.fun_sum fun j _ =>
    ((DifferentiableOn.fun_sum fun g hg => (differentiableOn_levelDilog hM).comp
      (Differentiable.differentiableOn ?_) fun z hz => hsub j g (mem_range.1 hg)
        (Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem _ hz) ?_)).sub_const
      _).const_mul _).neg (Differentiable.differentiableOn
        (by unfold quadForm linNForm linForm; fun_prop))
  · have := (D.term j).differentiable_arg
    fun_prop
  · rw [dist_eq_norm, show ∀ p q u : ℂ, ((g : ℂ) + ((D.term j).arg z + u)) / c + p / q -
        ((g : ℂ) + (D.term j).arg z) / c = u / c + p / q from fun p q u => by ring]
    obtain ⟨h1, h2⟩ := neg_half_lt_endpointShift hc e (termResidue (D.term j) e σ) g
    have h3 : B j / R j g ≤ c * L := by
      refine le_trans ?_ ((le_max_right _ _).trans (hL.trans (le_mul_of_one_le_left
        (zero_le_one.trans hL1) (Nat.one_le_cast.2 hc))))
      exact (single_le_sum (f := fun g => B j / R j g) (fun g _ => hB j g) hg).trans
        (single_le_sum (f := fun j => ∑ g ∈ range c, B j / R j g)
          (fun j _ => sum_nonneg fun g _ => hB j g) (mem_univ j))
    rw [div_le_iff₀ (hR j g), mul_comm] at h3
    refine le_trans ?_ ((div_le_iff₀ hM0).2 h3)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_div, norm_real, Complex.norm_intCast, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos hM0, B, add_div]
    exact add_le_add (div_le_self (by positivity) (Nat.one_le_cast.2 hc))
      (div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hM0.le)

/-- **The expansion of the lattice sum of a cusp at a saddle**, uniform in the shift of the
lattice of level `M / c`: over the points of `K` the summands add up to `exp ((M / c) rate)`
times `M ^ (3 / 2)` times a series in `M⁻¹` whose leading coefficient is explicit. -/
theorem exists_split_lattice_expansion {x₀ v : Fin n → ℝ} {K R₀ : Set (Fin n → ℝ)} {Y b r : ℝ}
    (B : D.SaddleBounds x₀ v K R₀ Y b r) (hσ : D.signSum + n = 3) (hc : 0 < c)
    (σ : Fin n → ℤ) :
    ∃ φ : ℕ → ℂ, φ 0 = ((Real.sqrt c ^ n : ℝ) : ℂ)⁻¹ *
        (exp (splitCoeff D a c e σ 0 (complexPoint x₀ v)) * ∫ u : Fin n → ℝ,
          exp (saddleForm D.potential (complexPoint x₀ v) (realVec u))) ∧
      ∀ m : ℕ, ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (δ : Fin n → ℝ) (T : Finset (Fin n → ℤ)),
        (∀ k, k ∈ T ↔ shiftedPoint (M / c) δ k ∈ K) →
        ‖(∑ k ∈ T, exp (splitExponent D a c e M σ (complexPoint (shiftedPoint (M / c) δ k) 0))) /
            (((M ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((M / c : ℝ) * D.rate (complexPoint x₀ v))) -
          ∑ i ∈ range (m + 1), φ i / (M : ℂ) ^ i‖ ≤ C / M ^ (m + 1) := by
  classical
  set z₀ := complexPoint x₀ v with hz₀
  set ς := (D.potential z₀).re with hς
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  set Z : Set (Fin n → ℂ) := (⋃ j : Fin n, (fun q : (Fin n → ℝ) × ℝ =>
      complexPoint q.1 (Pi.single j q.2)) '' K ×ˢ Set.Icc (-Y) Y) ∪
    (fun q : (Fin n → ℝ) × ℝ => complexPoint q.1 (q.2 • v)) '' K ×ˢ Set.Icc (0 : ℝ) 1
  have hZ : IsCompact Z := (isCompact_iUnion fun j => (B.isCompact.prod isCompact_Icc).image
    (continuous_complexPoint continuous_fst ((continuous_single j).comp continuous_snd))).union
    ((B.isCompact.prod isCompact_Icc).image
      (continuous_complexPoint continuous_fst (continuous_snd.smul continuous_const)))
  have hZD : Z ⊆ D.domain := by
    rintro z (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.1 hz
      exact B.mem_domain hq.1 _
    · exact B.mem_domain hq.1 _
  obtain ⟨U, hU, hZsub, hUc, hUdom⟩ := D.exists_compact_nhds hZ hZD
  have hUD : U ⊆ D.domain := subset_closure.trans hUdom
  have hmemv : ∀ x ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) 1, complexPoint x (s • v) ∈ U := fun x hx s hs =>
    hZsub (Or.inr ⟨(x, s), ⟨hx, hs⟩, rfl⟩)
  have hmemY : ∀ x ∈ K, ∀ j y, |y| ≤ Y → complexPoint x (Pi.single j y) ∈ U := fun x hx j y hy =>
    hZsub (Or.inl (Set.mem_iUnion.2 ⟨j, (x, y), ⟨hx, abs_le.1 hy⟩, rfl⟩))
  have hfront : ∀ x ∈ frontier K, (D.potential (complexPoint x 0)).re < ς := fun x hx => by
    have hxK := B.isCompact.isClosed.frontier_subset hx
    rw [D.re_potential_real (B.inner x hxK)]
    exact (B.outside x (fun i => Set.Ioo_subset_Icc_self (B.box x hxK i))
      (fun j => Set.Ioo_subset_Icc_self (B.inner x hxK j)) hx.2).trans_le B.le_value
  -- the levels with all shifts
  set lev : {L : ℝ // 1 ≤ L} × (Fin n → ℝ) → ℝ := fun p => p.1 with hlevdef
  set l := Filter.comap lev atTop
  have hlev : Tendsto lev l atTop := tendsto_comap
  have : l.NeBot := Filter.comap_neBot fun s hs => by
    obtain ⟨x, hx⟩ := Filter.mem_atTop_sets.1 hs
    exact ⟨(⟨max 1 x, le_max_left _ _⟩, 0), hx _ (le_max_right _ _)⟩
  set h := fun (p : {L : ℝ // 1 ≤ L} × (Fin n → ℝ)) (z : Fin n → ℂ) =>
    splitExponent D a c e (c * lev p) σ z -
      D.signSum * ((Real.log (c * lev p) / 2 : ℝ) - lev p * (π * I / 8)) with hh
  have hdiff : ∀ᶠ p in l, DifferentiableOn ℂ (h p) U := by
    obtain ⟨L₀, hL₀⟩ := exists_differentiableOn_splitExponent D (a := a) (e := e) hc σ hUc hUdom
    exact (hlev.eventually_ge_atTop L₀).mono fun p hp =>
      ((hL₀ _ hp).mono subset_closure).sub_const _
  have hexp : ∀ Z ⊆ U, IsCompact Z → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ p in l, ∀ z ∈ Z,
      ‖h p z - lev p * D.potential z -
          ∑ i ∈ range (m + 1), splitCoeff D a c e σ i z / (lev p : ℂ) ^ i‖ ≤
        C / lev p ^ (m + 1) := fun W hWU hW m => by
    obtain ⟨C, L₀, hC⟩ :=
      exists_norm_splitExponent_sub_sum_le D (a := a) (e := e) hc σ hW (hWU.trans hUD) m
    exact ⟨C, (hlev.eventually_ge_atTop L₀).mono fun p hp => hC _ hp⟩
  have hbound : ∀ W ⊆ U, IsCompact W → ∀ ε > 0, ∀ᶠ p in l, ∀ z ∈ W,
      ‖exp (h p z)‖ ≤ Real.exp (lev p * ((D.potential z).re + ε)) := fun W hWU hW ε hε => by
    obtain ⟨C, hC⟩ := hexp W hWU hW 0
    obtain ⟨A, hA⟩ := hW.exists_bound_of_continuousOn
      ((differentiableOn_splitCoeff D (a := a) (c := c) (e := e) σ 0).continuousOn.mono
        (hWU.trans hUD))
    filter_upwards [hC, hlev.eventually_ge_atTop ((|C| + A) / ε)] with p hp hpε z hz
    have hp1 : 1 ≤ lev p := p.1.2
    have h1 := hp z hz
    simp only [zero_add, range_one, sum_singleton, pow_zero, div_one, pow_one] at h1
    have h2 : C / lev p ≤ |C| := (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_self (abs_nonneg _) hp1)
    rw [norm_exp, Real.exp_le_exp]
    rw [div_le_iff₀ hε] at hpε
    have h3 := (re_le_norm _).trans (h1.trans h2)
    have h4 := (re_le_norm _).trans (hA z hz)
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h3
    linarith [mul_add (lev p) (D.potential z).re ε]
  have hz₀D : z₀ ∈ D.domain := B.mem_domain B.mem_set v
  have hz₀U : z₀ ∈ U := by simpa using hmemv x₀ B.mem_set 1 (by simp)
  have hcrit := fderiv_eq_zero_of_gradient hU hz₀U (D.differentiableOn_potential.mono hUD)
    (g := D.gradient) (fun q => by
      simpa [DilogData.lineDeriv_eq_sum] using D.hasDerivAt_potential_line (z := z₀) (q := q)
        (t := 0) (by simpa using hz₀D))
    (funext B.critical)
  have hfin := fun p : {L : ℝ // 1 ≤ L} × (Fin n → ℝ) =>
    finite_setOf_shiftedPoint_mem B.isCompact.isBounded p.1.2 p.2
  set T := fun p => (hfin p).toFinset
  obtain ⟨γ, hγ0, hγ⟩ := exists_shifted_lattice_expansion_of_bound (V := U)
    (F := fun p z => exp (h p z)) (h := h) (δ := fun p => p.2) (T := T)
    (E := fun z => (D.potential z).re) (f := D.potential) (a := splitCoeff D a c e σ)
    (A := 0) (Y := fun _ => Y) (c := b / 2) (x₀ := x₀) (v := v) hlev hU
    (hdiff.mono fun p hp => hp.cexp)
    (continuous_re.comp_continuousOn (D.differentiableOn_potential.continuousOn.mono hUD))
    hbound hU hz₀U (D.differentiableOn_potential.mono hUD)
    (fun i => (differentiableOn_splitCoeff D σ i).mono hUD) hdiff hexp
    (Eventually.of_forall fun p z _ => rfl) B.isCompact (fun _ => B.height_pos)
    hmemY (by simpa using hmemv) hcrit (interior_mono B.subset B.mem_interior) hfront
    (fun x hx j y hy => by
      obtain ⟨e', hlt, he⟩ := B.lines x hx j y hy
      have h1 := he 1 (by simp)
      simp only [one_smul, sub_self, zero_mul, one_mul, zero_add] at h1
      linarith [B.le_value])
    (fun x hx j y hy =>
      B.re_side_lt (B.isCompact.isClosed.frontier_subset hx) (hfront x hx) j hy)
    (fun x hx s hs => by
      simpa using B.re_segment_lt (B.isCompact.isClosed.frontier_subset hx) (hfront x hx) hs)
    (fun x hx hne => by simpa using B.re_plane_lt hx hne) (half_pos B.form_pos)
    (by
      simpa using eventually_of_mem (mem_interior_iff_mem_nhds.1 B.mem_interior)
        fun x hx => B.re_plane_le hx)
    (Eventually.of_forall fun p k => (hfin p).mem_toFinset)
  refine ⟨fun i => ((Real.sqrt c ^ n : ℝ) : ℂ)⁻¹ * (γ i * (c : ℂ) ^ i), ?_, fun m => ?_⟩
  · simp [hγ0, hz₀]
  obtain ⟨C, hC⟩ := (hγ m).bound
  obtain ⟨L₀, hL₀⟩ := Filter.mem_atTop_sets.1
    (show ∀ᶠ x in atTop, ∀ p, lev p = x → _ from
      Filter.eventually_comap.1 (show ∀ᶠ p in Filter.comap lev atTop, _ from hC))
  refine ⟨|C| * (c : ℝ) ^ (m + 1), max c (c * L₀), fun M hM δ T' hT' => ?_⟩
  set L := M / c with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, one_le_div hcR]; exact (le_max_left _ _).trans hM
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hML : M = c * L := by rw [hLdef]; field_simp
  have hL₀' : L₀ ≤ L := by rw [hLdef, le_div_iff₀' hcR]; exact (le_max_right _ _).trans hM
  have hM0 : 0 < M := hcR.trans_le ((le_max_left _ _).trans hM)
  have hT : T (⟨L, hL1⟩, δ) = T' := by
    ext k
    rw [hT' k]
    exact (hfin _).mem_toFinset
  have key := hL₀ L hL₀' (⟨L, hL1⟩, δ) rfl
  simp only [hlevdef, hT, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hL0] at key
  have hsum : ∀ k ∈ T', exp (splitExponent D a c e M σ (complexPoint (shiftedPoint L δ k) 0)) /
      (((M ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((L : ℝ) * D.rate z₀)) =
      ((Real.sqrt c ^ n : ℝ) : ℂ)⁻¹ * (exp (h (⟨L, hL1⟩, δ)
          (complexPoint (shiftedPoint L δ k) 0)) / exp (L * D.potential z₀) /
        ((Real.sqrt L ^ n : ℝ) : ℂ)) := fun k _ => by
    have hpow : M ^ ((D.signSum : ℝ) / 2) * (Real.sqrt c ^ n * Real.sqrt L ^ n) =
        M ^ (3 / 2 : ℝ) := by
      rw [← mul_pow, ← Real.sqrt_mul hcR.le, ← hML, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]
      congr 1
      have : (D.signSum : ℝ) + n = 3 := by exact_mod_cast hσ
      linarith
    have hlog : exp ((D.signSum : ℂ) * ((Real.log M / 2 : ℝ) - L * (π * I / 8))) =
        ((M ^ ((D.signSum : ℝ) / 2) : ℝ) : ℂ) / exp (L * (D.signSum * (π * I / 8))) := by
      rw [Real.rpow_def_of_pos hM0, ofReal_exp, ← exp_sub]
      congr 1
      push_cast
      ring
    simp only [hh, hlevdef, ← hML]
    rw [exp_sub (splitExponent D a c e M σ _), hlog, ← hpow]
    have h1 : ((M ^ ((D.signSum : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.rpow_pos_of_pos hM0 _).ne'
    have h2 : ((Real.sqrt c ^ n : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_ne_zero'.2 hcR))
    have h3 : ((Real.sqrt L ^ n : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_ne_zero'.2 hL0))
    rw [DilogData.rate, mul_sub, exp_sub]
    simp only [ofReal_mul]
    field_simp
  rw [sum_div, sum_congr rfl hsum, ← mul_sum, ← sum_div,
    show ∑ i ∈ range (m + 1), ((Real.sqrt c ^ n : ℝ) : ℂ)⁻¹ * (γ i * (c : ℂ) ^ i) / (M : ℂ) ^ i =
      ((Real.sqrt c ^ n : ℝ) : ℂ)⁻¹ * ∑ i ∈ range (m + 1), γ i / (L : ℂ) ^ i by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hML]
      push_cast
      rw [mul_pow, mul_div_assoc, mul_comm (γ i),
        mul_div_mul_left _ _ (pow_ne_zero i (Nat.cast_ne_zero.2 hc.ne'))],
    ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (key.trans ?_)
  · rw [norm_inv, Complex.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀
      (one_le_pow₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hc)))
  · rw [show |C| * (c : ℝ) ^ (m + 1) / M ^ (m + 1) = |C| * (L ^ (m + 1))⁻¹ by
      rw [hML, mul_pow]; field_simp]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

/-- The points of a box with residues `ρ` are those of a lattice of level `M / c`. -/
theorem boxCoord_eq_shiftedPoint (hc : 0 < c) {M : ℝ} (hM : M ≠ 0) (K ρ k : Fin n → ℤ) :
    boxCoord e M K (fun i => ρ i + c * k i) =
      shiftedPoint (M / c) (fun i => ((ρ i : ℝ) + e * K i - M * K i) / c) k := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  ext i
  simp only [boxCoord, shiftedPoint]
  push_cast
  field_simp
  ring

/-- The sum over the points of a box with residues `ρ` as a sum over a lattice. -/
theorem sum_residue_eq_sum_shiftedPoint (hc : 0 < c) {M : ℝ} (hM : M ≠ 0) {R : Set (Fin n → ℝ)}
    {K ρ : Fin n → ℤ} (hρ : ∀ i, ρ i ∈ Finset.Ico (0 : ℤ) c) {T T' : Finset (Fin n → ℤ)}
    (hT : ∀ σ, σ ∈ T ↔ boxCoord e M K σ ∈ R)
    (hT' : ∀ k, k ∈ T' ↔
      shiftedPoint (M / c) (fun i => ((ρ i : ℝ) + e * K i - M * K i) / c) k ∈ R)
    (F : (Fin n → ℂ) → ℂ) :
    ∑ σ ∈ T with (fun i => σ i % (c : ℤ)) = ρ, F (fun i => (boxCoord e M K σ i : ℂ)) =
      ∑ k ∈ T',
        F (complexPoint
          (shiftedPoint (M / c) (fun i => ((ρ i : ℝ) + e * K i - M * K i) / c) k) 0) := by
  have hc' : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hc.ne'
  refine (sum_nbij' (fun k i => ρ i + c * k i) (fun σ i => (σ i - ρ i) / c) ?_ ?_ ?_ ?_ ?_).symm
  · intro k hk
    refine mem_filter.2 ⟨(hT _).2 ?_, funext fun i => ?_⟩
    · rw [boxCoord_eq_shiftedPoint hc hM]
      exact (hT' k).1 hk
    · obtain ⟨h0, h1⟩ := Finset.mem_Ico.1 (hρ i)
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  · intro σ hσ
    obtain ⟨hσT, hσρ⟩ := mem_filter.1 hσ
    refine (hT' _).2 ?_
    rw [← boxCoord_eq_shiftedPoint hc hM]
    convert (hT σ).1 hσT using 2
    funext i
    rw [← congrFun hσρ i, Int.mul_ediv_cancel' (Int.dvd_self_sub_emod)]
    ring
  · intro k _
    funext i
    simp only [add_sub_cancel_left]
    exact Int.mul_ediv_cancel_left _ hc'
  · intro σ hσ
    obtain ⟨-, hσρ⟩ := mem_filter.1 hσ
    funext i
    simp only
    rw [← congrFun hσρ i, Int.mul_ediv_cancel' (Int.dvd_self_sub_emod)]
    ring
  · intro k _
    rw [boxCoord_eq_shiftedPoint hc hM]
    exact congrArg F (funext fun i => by simp)

/-- **The expansion of the sum over a box of the splitting**, one series for all boxes. -/
theorem exists_box_expansion {b : ℤ} (hD : IsSplittable D) {x₀ v : Fin n → ℝ}
    {R R₀ : Set (Fin n → ℝ)} {Y cf r : ℝ} (B : D.SaddleBounds x₀ v R R₀ Y cf r)
    (hσ : D.signSum + n = 3) (hc : 0 < c) (hdet : a * e - b * c = 1) :
    ∃ φ : ℕ → ℂ, φ 0 = ((Real.sqrt c ^ n : ℝ) : ℂ)⁻¹ *
        ((∑ ρ ∈ Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) c,
            exp (splitCoeff D a c e ρ 0 (complexPoint x₀ v))) * ∫ u : Fin n → ℝ,
          exp (saddleForm D.potential (complexPoint x₀ v) (realVec u))) ∧
      ∀ m : ℕ, ∃ C M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (K : Fin n → ℤ) (T : Finset (Fin n → ℤ)),
        (∀ σ, σ ∈ T ↔ boxCoord e M K σ ∈ R) →
        ‖(∑ σ ∈ T, exp (splitExponent D a c e M σ fun i => (boxCoord e M K σ i : ℂ))) /
            (((M ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((M / c : ℝ) * D.rate (complexPoint x₀ v))) -
          ∑ i ∈ range (m + 1), φ i / (M : ℂ) ^ i‖ ≤ C / M ^ (m + 1) := by
  classical
  set P := Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) c
  choose φ hφ0 hφ using fun ρ : Fin n → ℤ =>
    exists_split_lattice_expansion D (a := a) (e := e) B hσ hc ρ
  refine ⟨fun i => ∑ ρ ∈ P, φ ρ i, ?_, fun m => ?_⟩
  · simp only [hφ0, sum_mul, mul_sum]
  choose C M₀ hC using fun ρ => hφ ρ m
  refine ⟨∑ ρ ∈ P, C ρ, max c (∑ ρ ∈ P, |M₀ ρ|), fun M hM K T hT => ?_⟩
  have hMc : (c : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  rw [sum_boxResidues_eq hD hc hdet, sum_div]
  simp only [sum_div]
  rw [sum_comm (t := P), ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun ρ hρ => ?_
  set δ : Fin n → ℝ := fun i => ((ρ i : ℝ) + e * K i - M * K i) / c
  set T' :=
    (finite_setOf_shiftedPoint_mem B.isCompact.isBounded ((one_le_div hcR).2 hMc) δ).toFinset
  have hT' : ∀ k, k ∈ T' ↔ shiftedPoint (M / c) δ k ∈ R := fun k => Set.Finite.mem_toFinset _
  rw [← sum_div, sum_residue_eq_sum_shiftedPoint hc (hcR.trans_le hMc).ne'
    (Fintype.mem_piFinset.1 hρ) hT hT'
    fun z => exp (splitExponent D a c e M ρ z)]
  refine hC ρ M ((le_abs_self _).trans ?_) δ T' hT'
  exact (single_le_sum (f := fun ρ => |M₀ ρ|) (fun _ _ => abs_nonneg _) hρ).trans
    ((le_max_right _ _).trans hM)

end VolumeConjecture.ModularityAux

end
