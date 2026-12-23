import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeExpansion
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Defs

/-!
# The double sum against the integral through the saddle

In the coordinates `u = α / (2 π)` the summation points are the centres `(k + 1/2) / r` of the
cells of level `r`.  For a holomorphic family that obeys the bound of the rate, the inequalities
of `IsShiftable` hold uniformly near the level set by compactness, and make the sum over the
points of high real rate equal the integral over a small ball shifted by the imaginary vector, up
to an exponentially smaller error.

## Main definitions

* `WRT.FigureEightAsymptotics.scale`: the angles of a point in the coordinates of the lattice.
* `WRT.FigureEightAsymptotics.IsRateBounded`: holomorphic families with the bound of the rate.

## Main results

* `WRT.FigureEightAsymptotics.exists_isBigO_sum_sub_integral`: the sum against the integral.
* `WRT.FigureEightAsymptotics.exists_isBigO_sum`: the sum is small when no saddle is crossed.
-/

noncomputable section

open Filter Topology Asymptotics MeasureTheory Metric Set
open VolumeConjecture.Expansion
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The pair of angles of a point in the coordinates of the lattice. -/
def scale (u : Fin 2 → ℝ) : ℝ × ℝ := (2 * π * u 0, 2 * π * u 1)

/-- The point in the coordinates of the lattice of a pair of angles. -/
def unscale (q : ℝ × ℝ) : Fin 2 → ℝ := ![q.1 / (2 * π), q.2 / (2 * π)]

/-- Unscaling then scaling changes nothing. -/
theorem scale_unscale (q : ℝ × ℝ) : scale (unscale q) = q := by
  simp [scale, unscale, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- Scaling then unscaling changes nothing. -/
theorem unscale_scale (u : Fin 2 → ℝ) : unscale (scale u) = u := by
  funext i
  fin_cases i <;> simp [scale, unscale, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- The scaling is continuous. -/
@[fun_prop]
theorem continuous_scale : Continuous scale := by
  unfold scale
  fun_prop

/-- The inverse scaling is continuous. -/
@[fun_prop]
theorem continuous_unscale : Continuous unscale := by
  unfold unscale
  fun_prop

/-- The family `F` is eventually holomorphic on `U`, an open neighbourhood of all points over the
box, and bounded there by the rate with the linear phases of rates `κ`. -/
structure IsRateBounded (p : ℤ) (ρ : ℝ) (κ : ℝ × ℝ) (l : Filter ℕ) (U : Set (Fin 2 → ℂ))
    (F : ℕ → (Fin 2 → ℂ) → ℂ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The domain contains the points over the box. -/
  mem : ∀ x, scale x ∈ box ρ → ∀ y, complexPoint x y ∈ U
  /-- The family is eventually holomorphic. -/
  differentiableOn : ∀ᶠ r in l, DifferentiableOn ℂ (F r) U
  /-- The bound on bounded imaginary parts. -/
  bound : ∀ ε > 0, ∀ B : ℝ, ∀ᶠ r : ℕ in l, ∀ x, scale x ∈ box ρ → ∀ y, ‖y‖ ≤ B →
    ‖F r (complexPoint x y)‖ ≤
      Real.exp (r / (4 * π) * (shiftedBound p κ (scale x) (scale y) + ε))

/-- Where one of two continuous functions is positive at every point of a compact set, it is so
uniformly. -/
theorem eventually_forall_imp_le {α : Type*} [TopologicalSpace α] {K : Set α} {ψ g : α → ℝ}
    {ς : ℝ} (hK : IsCompact K) (hψ : ContinuousOn ψ K) (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, ψ x ≤ 0 → g x < ς) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ψ x ≤ η → g x ≤ ς - η := by
  obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' (f := fun x => max (ψ x) (ς - g x))
    (hψ.sup (continuousOn_const.sub hg)) (a := 0) fun x hx => by
      rcases le_or_gt (ψ x) 0 with hx' | hx'
      · exact lt_max_of_lt_right (sub_pos.2 (h x hx hx'))
      · exact lt_max_of_lt_left hx'
  filter_upwards [Ioo_mem_nhdsGT hm] with η hη x hx hx'
  rcases le_max_iff.1 (hle x hx) with h' | h' <;> linarith [hη.2]

variable {p : ℤ} {ρ θ ς : ℝ} {κ v : ℝ × ℝ} {X : Set (ℝ × ℝ)} {l : Filter ℕ}
  {U : Set (Fin 2 → ℂ)} {F : ℕ → (Fin 2 → ℂ) → ℂ} {T : ℕ → Finset (Fin 2 → ℤ)}

/-- The bound is continuous over the box. -/
theorem continuousOn_shiftedBound
    (hc : ContinuousOn (fun q : ℝ × ℝ => envelope q.1 q.2) (Icc (-ρ) (π / 2 + ρ) ×ˢ univ)) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ => shiftedBound p κ q.1 q.2) (box ρ ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ => envelope q.1.1 q.2.1) (box ρ ×ˢ univ) :=
    hc.comp (f := fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.2.1)) (by fun_prop)
      fun q hq => ⟨hq.1.1, trivial⟩
  have h2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ => envelope q.1.2 q.2.2) (box ρ ×ˢ univ) :=
    hc.comp (f := fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2, q.2.2)) (by fun_prop)
      fun q hq => ⟨hq.1.2, trivial⟩
  simp only [shiftedBound, potentialBound]
  exact (((h1.add h2).sub (by fun_prop)).add (by fun_prop)).add (by fun_prop)

/-- The real rate is continuous over the box. -/
theorem continuousOn_realRate
    (hc : ContinuousOn (fun q : ℝ × ℝ => envelope q.1 q.2) (Icc (-ρ) (π / 2 + ρ) ×ˢ univ)) :
    ContinuousOn realRate (box ρ) :=
  (hc.comp (f := fun x : ℝ × ℝ => (x.1, 0)) (by fun_prop) fun _ hx => ⟨hx.1, trivial⟩).add
    (hc.comp (f := fun x : ℝ × ℝ => (x.2, 0)) (by fun_prop) fun _ hx => ⟨hx.2, trivial⟩)

/-- The sum over the points of high real rate against the integral over a ball that contains the
exceptional set of the shift. -/
theorem exists_isBigO_sum_sub_integral_ball (hl : l ≤ atTop)
    (hc : ContinuousOn (fun q : ℝ × ℝ => envelope q.1 q.2) (Icc (-ρ) (π / 2 + ρ) ×ˢ univ))
    (hedge : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ interior (box ρ))
    (hs : IsShiftable p ρ θ ς κ v X) (hF : IsRateBounded p ρ κ l U F)
    (hT : ∀ᶠ r in l, ∀ k, k ∈ T r ↔
      scale (cellCenter r k) ∈ box ρ ∧ θ ≤ realRate (scale (cellCenter r k)))
    {x₀ : Fin 2 → ℝ} {R : ℝ} (hX : ∀ x, scale x ∈ X → x ∈ ball x₀ R)
    (hball : ∀ x ∈ closedBall x₀ R, scale x ∈ interior (box ρ) ∧ θ < realRate (scale x)) :
    ∃ ε > 0, (fun r : ℕ => (∑ k ∈ T r, F r (complexPoint (cellCenter r k) 0)) -
        (r : ℂ) ^ 2 * ∫ x in closedBall x₀ R, F r (complexPoint x (unscale v))) =O[l]
      fun r : ℕ => Real.exp (r / (4 * π) * (ς - ε)) := by
  have hπ := Real.pi_pos
  have hRc : ContinuousOn realRate (box ρ) := continuousOn_realRate hc
  set K : Set (Fin 2 → ℝ) := unscale '' box ρ with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image continuous_unscale
  have hKiff : ∀ {x}, x ∈ K ↔ scale x ∈ box ρ := fun {x} =>
    ⟨by rintro ⟨q, hq, rfl⟩; rwa [scale_unscale], fun h => ⟨_, h, unscale_scale x⟩⟩
  have hKint : ∀ {x}, scale x ∈ interior (box ρ) → x ∈ interior K := fun {x} hx =>
    (isOpen_interior.preimage continuous_scale).subset_interior_iff.2
      (fun _ hy => hKiff.2 (interior_subset (s := box ρ) hy)) hx
  set φ : (Fin 2 → ℝ) → ℝ := fun x => realRate (scale x) with hφdef
  have hφ : ContinuousOn φ K :=
    hRc.comp continuous_scale.continuousOn fun x hx => hKiff.1 hx
  -- the bounds in one margin
  have hb : ∀ {α : Type} [TopologicalSpace α] (s : Set α) (f g : α → Fin 2 → ℝ), Continuous f →
      Continuous g → MapsTo f s K →
      ContinuousOn (fun a => shiftedBound p κ (scale (f a)) (scale (g a))) s :=
      fun s f g hf hg hm =>
    ContinuousOn.comp (g := fun q : (ℝ × ℝ) × ℝ × ℝ => shiftedBound p κ q.1 q.2)
      (f := fun a => (scale (f a), scale (g a))) (continuousOn_shiftedBound hc)
      ((continuous_scale.comp hf).prodMk (continuous_scale.comp hg)).continuousOn
      fun a ha => ⟨hKiff.1 (hm ha), trivial⟩
  set Y : ℝ := (2 * π)⁻¹ with hYdef
  have hY : 0 < Y := by positivity
  have hψ : ∀ {β : Type} [TopologicalSpace β] (s : Set β),
      ContinuousOn (fun q : (Fin 2 → ℝ) × β => φ q.1) (K ×ˢ s) := fun s =>
    hφ.comp continuousOn_fst fun q hq => hq.1
  have hsingle : ∀ (j : Fin 2) (y : ℝ),
      scale (Pi.single j y) = if j = 0 then (2 * π * y, 0) else (0, 2 * π * y) := fun j y => by
    fin_cases j <;> simp [scale]
  have hsph : IsCompact {y : ℝ | |y| = Y} := by
    simpa [Metric.sphere, Real.dist_eq] using isCompact_sphere (0 : ℝ) Y
  have hE := (eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun j : Fin 2 =>
    (eventually_forall_imp_le (K := K ×ˢ {y : ℝ | |y| = Y}) (ς := ς)
      (ψ := fun q => θ - φ q.1)
      (g := fun q => shiftedBound p κ (scale q.1) (scale (Pi.single j q.2)) -
        8 * π ^ 2 * |q.2|)
      (hK.prod hsph) (continuousOn_const.sub (hψ _))
      ((hb _ _ _ continuous_fst ((continuous_single j).comp continuous_snd) fun q hq => hq.1).sub
        (by fun_prop)) fun q hq h0 => by
          have he : |2 * π * q.2| = 1 := by
            rw [abs_mul, abs_of_pos Real.two_pi_pos, (show |q.2| = Y from hq.2), hYdef,
              mul_inv_cancel₀ Real.two_pi_pos.ne']
          have h1 := hs.line _ (hKiff.1 hq.1) (sub_nonpos.1 h0) _ he
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
          rw [hsingle]
          split_ifs <;> linarith [h1.1, h1.2]).and
    (eventually_forall_imp_le (K := K ×ˢ Icc (-Y) Y) (ς := ς)
      (ψ := fun q => |φ q.1 - θ|)
      (g := fun q => shiftedBound p κ (scale q.1) (scale (Pi.single j q.2)) -
        8 * π ^ 2 * |q.2|)
      (hK.prod isCompact_Icc) ((hψ _).sub continuousOn_const).abs
      ((hb _ _ _ continuous_fst ((continuous_single j).comp continuous_snd) fun q hq => hq.1).sub
        (by fun_prop)) fun q hq h0 => by
          have he : |2 * π * q.2| ≤ 1 := by
            rw [abs_mul, abs_of_pos Real.two_pi_pos, ← le_div_iff₀' Real.two_pi_pos, one_div]
            exact abs_le.2 hq.2
          have h1 := hs.side _ (hKiff.1 hq.1) (sub_eq_zero.1 (abs_nonpos_iff.1 h0)) _ he
          rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
          rw [hsingle]
          split_ifs <;> linarith [h1.1, h1.2])
  obtain ⟨η, hηE, hηseg, hηtop, hη⟩ := (hE.and ((eventually_forall_imp_le
      (K := K ×ˢ Icc (0 : ℝ) 1) (ς := ς) (ψ := fun q => |φ q.1 - θ|)
      (g := fun q => shiftedBound p κ (scale q.1) (scale (q.2 • unscale v)))
      (hK.prod isCompact_Icc) ((hψ _).sub continuousOn_const).abs
      (hb _ _ _ continuous_fst (continuous_snd.smul continuous_const) fun q hq => hq.1)
      fun q hq h0 => by
        have e : scale (q.2 • unscale v) = q.2 • v := by
          conv_rhs => rw [← scale_unscale v]
          simp only [scale, Pi.smul_apply, smul_eq_mul, Prod.smul_mk, mul_left_comm]
        rw [e]
        exact hs.segment _ (hKiff.1 hq.1) (sub_eq_zero.1 (abs_nonpos_iff.1 h0)) _ hq.2).and
    ((eventually_forall_imp_le (K := K \ ball x₀ R) (ς := ς) (ψ := fun x => θ - φ x)
      (g := fun x => shiftedBound p κ (scale x) (scale (unscale v)))
      (hK.diff isOpen_ball) ((continuousOn_const.sub hφ).mono Set.sdiff_subset)
      (hb _ _ _ continuous_id continuous_const fun x hx => hx.1) fun x hx h0 => by
        rw [scale_unscale]
        exact hs.top _ (hKiff.1 hx.1) (sub_nonpos.1 h0) fun h => hx.2 (hX x h)).and
    eventually_mem_nhdsWithin))).exists
  simp only [Set.mem_Ioi] at hη
  -- the cells of the sum and the covering of the ball
  set L := {x ∈ K | θ ≤ φ x}
  have hL : IsCompact L := hK.of_isClosed_subset
    (hφ.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) fun x hx => hx.1
  obtain ⟨δ, hδ, hδK⟩ := hL.exists_thickening_subset_open isOpen_interior fun x hx =>
    hKint (hedge _ (hKiff.1 hx.1) hx.2)
  obtain ⟨δ', hδ', hηφ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hφ) η hη
  have hO : IsOpen (interior K ∩ φ ⁻¹' Ioi θ) :=
    (hφ.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi
  obtain ⟨δ'', hδ'', hcover⟩ := (isCompact_closedBall x₀ R).exists_thickening_subset_open hO
    fun x hx => ⟨hKint (hball x hx).1, (hball x hx).2⟩
  obtain ⟨Ck, hCk0, hCk⟩ := exists_card_le hK.isBounded
  refine ⟨η / 4, by positivity, ?_⟩
  set c := Ck * (1 + 4 * (2 : ℕ) + 4 * (2 : ℕ) * Y + 2 * (2 : ℕ) * ‖unscale v‖ + 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hpoly := ((isBigO_pow_mul_exp_neg (show 0 < η / (16 * π) by positivity) 3 0).mono hl).mul
    (isBigO_refl (fun r : ℕ => Real.exp (r / (4 * π) * (ς - η / 4))) l)
  refine (IsBigO.of_bound c ?_).trans (hpoly.congr_right fun r => by simp)
  have hsmall : ∀ᶠ r : ℕ in l, (r : ℝ)⁻¹ * 4 < min (min δ δ') δ'' :=
    Tendsto.eventually_lt_const (by positivity)
      (by simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const 4).mono_left hl)
  have hYN : ∀ᶠ r : ℕ in l, Real.exp (-(2 * π * r * Y)) ≤ 1 / 2 :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos).atTop_mul_const
        hY)).eventually_le_const one_half_pos).filter_mono hl
  filter_upwards [hF.differentiableOn, hF.bound (η / 2) (by positivity) (max Y ‖unscale v‖), hT,
    hsmall, hYN, (eventually_ge_atTop 1).filter_mono hl] with r hd hbd hTr hir her hr
  have hinv := inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) r)
  have hiδ : (r : ℝ)⁻¹ * 4 < δ :=
    hir.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hiδ' : (r : ℝ)⁻¹ * 4 < δ' :=
    hir.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hiδ'' : (r : ℝ)⁻¹ * 4 < δ'' := hir.trans_le (min_le_right _ _)
  have hTL : ∀ k ∈ T r, cellCenter r k ∈ L := fun k hk =>
    ⟨hKiff.2 ((hTr k).1 hk).1, ((hTr k).1 hk).2⟩
  have hcell : ∀ k ∈ T r, ∀ x ∈ cell r k, x ∈ K ∧ θ - φ x ≤ η := fun k hk x hx => by
    have hxK : x ∈ K := interior_subset (hδK (Metric.mem_thickening_iff.2 ⟨_, hTL k hk, by
      linarith [dist_cellCenter_le hx]⟩))
    have := hηφ x hxK _ (hTL k hk).1 (by linarith [dist_cellCenter_le hx])
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨hxK, by linarith [this.1, (hTL k hk).2]⟩
  have hfacet : ∀ j x, IsOuterFacet r (T r) j x → x ∈ K ∧ |φ x - θ| ≤ η := fun j x hx => by
    obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
    obtain ⟨hxK, hlow⟩ := hcell k hk x hxk
    have hk'K : cellCenter r k' ∈ K := interior_subset (hδK (Metric.mem_thickening_iff.2
      ⟨_, hTL k hk, lt_of_le_of_lt (dist_triangle_left _ _ x)
        (by linarith [dist_cellCenter_le hxk, dist_cellCenter_le hxk'])⟩))
    have h1 : φ (cellCenter r k') < θ := lt_of_not_ge fun h =>
      hk' ((hTr k').2 ⟨hKiff.1 hk'K, h⟩)
    have := hηφ x hxK _ hk'K (by linarith [dist_cellCenter_le hxk'])
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨hxK, abs_le.2 ⟨by linarith, by linarith [this.2]⟩⟩
  set B := Real.exp (r / (4 * π) * (ς - η / 2)) with hBdef
  have hle : ∀ {x y : Fin 2 → ℝ} {w : ℝ}, x ∈ K → ‖y‖ ≤ max Y ‖unscale v‖ →
      shiftedBound p κ (scale x) (scale y) - 4 * π * w ≤ ς - η →
      ‖F r (complexPoint x y)‖ * Real.exp (-(r * w)) ≤ B := fun {x y w} hx hy h => by
    refine (mul_le_mul_of_nonneg_right (hbd x (hKiff.1 hx) y hy) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hBdef]
    refine Real.exp_le_exp.2 ?_
    rw [show (r : ℝ) * w = r / (4 * π) * (4 * π * w) by field_simp, ← sub_eq_add_neg, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hle0 : ∀ {x y : Fin 2 → ℝ}, x ∈ K → ‖y‖ ≤ max Y ‖unscale v‖ →
      shiftedBound p κ (scale x) (scale y) ≤ ς - η → ‖F r (complexPoint x y)‖ ≤ B :=
    fun {x y} hx hy h => by simpa using hle (w := 0) hx hy (by simpa using h)
  have hexp : ∀ y : ℝ, -(2 * π * r * y) = -((r : ℝ) * (2 * π * y)) := fun y => by ring
  have hmain := norm_sum_sub_setIntegral_le (S := T r) (T := T r) (B := B) (L := ‖unscale v‖)
    (ρ := R) (x₀ := x₀) (v := unscale v) (A := 0) hF.isOpen hd hr (fun _ => hY)
    (fun _ => le_refl Y) hY.le (fun _ => her) (Real.exp_pos _).le
    (norm_nonneg _) subset_rfl
    (fun k hk x hx j y _ => hF.mem x (hKiff.1 (hcell k hk x hx).1) _)
    (fun k hk x hx s _ => hF.mem x (hKiff.1 (hcell k hk x hx).1) _)
  simp only [Matrix.zero_mulVec, add_zero, Matrix.map_zero, Complex.ofReal_zero, smul_zero,
    Matrix.det_one, one_mul, norm_one, Matrix.adjugate_one, Matrix.one_mulVec] at hmain
  refine ((hmain (fun k hk x hx j y hy => ?_) (fun j x hx y hy => ?_) (fun j x hx s hs' => ?_)
    (fun j x hx s hs' => ?_) (fun k hk hk' => absurd hk hk') (fun k hk x hx hxb => ?_)
    (fun x hx => ?_))).trans ?_
  · obtain ⟨hxK, hlow⟩ := hcell k hk x hx
    rw [hexp]
    refine hle hxK ((Pi.norm_single _).trans_le (hy.trans_le (le_max_left _ _))) ?_
    have := (hηE j).1 (x, y) ⟨hxK, hy⟩ hlow
    rw [← hy]
    linarith
  · obtain ⟨hxK, hnear⟩ := hfacet j x hx
    rw [hexp]
    refine hle hxK ((Pi.norm_single _).trans_le (hy.trans (le_max_left _ _))) ?_
    have := (hηE j).2 (x, y) ⟨hxK, abs_le.1 hy⟩ hnear
    linarith
  · obtain ⟨hxK, hnear⟩ := hfacet j x hx
    refine hle0 hxK ?_ (hηseg (x, s) ⟨hxK, hs'⟩ hnear)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs'.2).trans (le_max_right _ _)
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact norm_le_pi_norm (unscale v) j
  · obtain ⟨hxK, hlow⟩ := hcell k hk x hx
    exact hle0 hxK (le_max_right _ _) (hηtop x ⟨hxK, hxb⟩ hlow)
  · obtain ⟨k, hk⟩ := exists_mem_cell hr x
    obtain ⟨h1, h2⟩ := hcover (a := cellCenter r k) (Metric.mem_thickening_iff.2
      ⟨x, hx, by rw [dist_comm]; linarith [dist_cellCenter_le hk]⟩)
    exact mem_iUnion₂.2 ⟨k, (hTr k).2 ⟨hKiff.1 (interior_subset h1), le_of_lt h2⟩, hk⟩
  · have hcard := hCk r hr (T r) fun k hk => (hTL k hk).1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), hBdef]
    calc ((T r).card : ℝ) * r * (1 + 4 * (2 : ℕ) + 4 * (2 : ℕ) * Y +
          2 * (2 : ℕ) * ‖unscale v‖ + 1) * Real.exp (r / (4 * π) * (ς - η / 2))
        ≤ Ck * (r : ℝ) ^ 2 * r * (1 + 4 * (2 : ℕ) + 4 * (2 : ℕ) * Y +
          2 * (2 : ℕ) * ‖unscale v‖ + 1) * Real.exp (r / (4 * π) * (ς - η / 2)) := by gcongr
      _ = _ := by
        rw [hcdef, show Real.exp (r / (4 * π) * (ς - η / 2)) =
          Real.exp (-(η / (16 * π) * r)) * Real.exp (r / (4 * π) * (ς - η / 4)) by
            rw [← Real.exp_add]; congr 1; field_simp; ring]
        ring

/-- The sum over the points of high real rate is the integral over a small ball around the
saddle, shifted through it, up to exponentially smaller terms. -/
theorem exists_isBigO_sum_sub_integral (hl : l ≤ atTop)
    (hc : ContinuousOn (fun q : ℝ × ℝ => envelope q.1 q.2) (Icc (-ρ) (π / 2 + ρ) ×ˢ univ))
    (hedge : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ interior (box ρ)) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ interior (box ρ)) (hθ : θ < realRate x₀)
    (hs : IsShiftable p ρ θ ς κ v {x₀}) (hF : IsRateBounded p ρ κ l U F)
    (hT : ∀ᶠ r in l, ∀ k, k ∈ T r ↔
      scale (cellCenter r k) ∈ box ρ ∧ θ ≤ realRate (scale (cellCenter r k))) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ ε > 0,
      (fun r : ℕ => (∑ k ∈ T r, F r (complexPoint (cellCenter r k) 0)) -
        (r : ℂ) ^ 2 * ∫ x in closedBall (unscale x₀) R, F r (complexPoint x (unscale v))) =O[l]
      fun r : ℕ => Real.exp (r / (4 * π) * (ς - ε)) := by
  have hnhds : ∀ᶠ x in 𝓝 (unscale x₀), scale x ∈ interior (box ρ) ∧ θ < realRate (scale x) := by
    have h1 : Tendsto scale (𝓝 (unscale x₀)) (𝓝 x₀) := by
      simpa [scale_unscale] using continuous_scale.tendsto (unscale x₀)
    exact h1.eventually ((Filter.eventually_mem_set.2 (isOpen_interior.mem_nhds hx₀)).and
      ((((continuousOn_realRate hc).mono interior_subset).continuousAt
        (isOpen_interior.mem_nhds hx₀)).eventually_const_lt hθ))
  obtain ⟨R₀, hR₀, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  exact exists_isBigO_sum_sub_integral_ball hl hc hedge hs hF hT
    (fun x hx => by rw [← unscale_scale x, Set.mem_singleton_iff.1 hx]; exact mem_ball_self hR.1)
    fun x hx => hball ((mem_closedBall.1 hx).trans_lt hR.2)

/-- A sum over points of high real rate that can be shifted past no saddle is exponentially
small. -/
theorem exists_isBigO_sum (hl : l ≤ atTop)
    (hc : ContinuousOn (fun q : ℝ × ℝ => envelope q.1 q.2) (Icc (-ρ) (π / 2 + ρ) ×ˢ univ))
    (hedge : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ interior (box ρ))
    (hs : IsShiftable p ρ θ ς κ v ∅) (hF : IsRateBounded p ρ κ l U F)
    (hT : ∀ᶠ r in l, ∀ k, k ∈ T r ↔
      scale (cellCenter r k) ∈ box ρ ∧ θ ≤ realRate (scale (cellCenter r k))) :
    ∃ ε > 0, (fun r : ℕ => ∑ k ∈ T r, F r (complexPoint (cellCenter r k) 0)) =O[l]
      fun r : ℕ => Real.exp (r / (4 * π) * (ς - ε)) := by
  obtain ⟨ε, hε, h⟩ := exists_isBigO_sum_sub_integral_ball (x₀ := 0) (R := -1) hl hc hedge hs hF hT
    (fun x hx => absurd hx (Set.notMem_empty _)) (by simp)
  exact ⟨ε, hε, by simpa using h⟩

end WRT.FigureEightAsymptotics

end
