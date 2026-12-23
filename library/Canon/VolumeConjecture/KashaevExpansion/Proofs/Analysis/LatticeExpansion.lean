import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Cell
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.ContourShift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.ExponentExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeBall
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Saddle
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Expansions of lattice sums by the saddle point method

Let `h N` be `N f + ∑ aᵢ N⁻ⁱ` to every order on a complex neighbourhood `U` of a compact `K ⊆ ℝⁿ`,
with a critical point `z₀ = x₀ + i v` of `f` above the interior of `K`, and a plane
`x ↦ x + i (v + A (x - x₀))` through it.  Strict inequalities for
`Re f` on `K` and on its shifts make the sum of `exp (h N)` over the points `(k + 1/2) / N` of `K`
equal, up to exponentially smaller terms, to the integral through the saddle; so it has an
expansion in powers of `N⁻¹` to every order.

## Main results

* `VolumeConjecture.Expansion.exists_shifted_lattice_expansion_of_bound`: the expansion over a
  lattice of any real level tending to infinity and any shift.
* `VolumeConjecture.Expansion.exists_affine_lattice_expansion_of_bound`: the expansion, on a
  contour of affine height through the saddle, from an upper bound of the summand.
* `VolumeConjecture.Expansion.HasExponentExpansion.eventually_norm_exp_le`: the upper bound from
  an expansion of the exponent.
-/

noncomputable section

open Filter Topology Asymptotics MeasureTheory Metric Finset Set Matrix

namespace VolumeConjecture.Expansion

variable {n : ℕ}

/-- The indices of the cubes centred in a bounded set are at most `(C N) ^ n` in number. -/
theorem exists_card_le {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ T : Finset (Fin n → ℤ),
      (∀ k ∈ T, cellCenter N k ∈ K) → (T.card : ℝ) ≤ C * (N : ℝ) ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_card_shiftedPoint_le hK
  exact ⟨C, hC0, fun N hN T hT => hC N (Nat.one_le_cast.2 hN) (fun _ => 1 / 2) T fun k hk =>
    (shiftedPoint_half N k).symm ▸ hT k hk⟩

/-- A continuous function below `ς` on a compact set is uniformly below it. -/
theorem eventually_forall_le_sub {α : Type*} [TopologicalSpace α] {s : Set α} {g : α → ℝ} {ς : ℝ}
    (hs : IsCompact s) (hg : ContinuousOn g s) (h : ∀ x ∈ s, g x < ς) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ s, g x ≤ ς - ε := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₁, hx₁, hmax⟩ := hs.exists_isMaxOn hne hg
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT (sub_pos.2 (h x₁ hx₁))) fun ε hε x hx => ?_
  have := hmax hx
  simp only [Set.mem_ofPred_eq] at this
  linarith [hε.2]

/-- Exponential decay beats every power of a real level. -/
theorem isBigO_level_pow_mul_exp_neg {τ : Type*} {l : Filter τ} {lev : τ → ℝ}
    (hlev : Tendsto lev l atTop) {ε : ℝ} (hε : 0 < ε) (p q : ℕ) :
    (fun N => lev N ^ p * Real.exp (-(ε * lev N))) =O[l] fun N => (lev N ^ q)⁻¹ := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop (p + q) hε).isBigO.comp_tendsto hlev).mul
    (isBigO_refl (fun N => Real.exp (-(ε * lev N)) * (lev N ^ q)⁻¹) l)
  refine h.congr' ?_ (Eventually.of_forall fun N => ?_)
  · filter_upwards [hlev.eventually_gt_atTop 0] with N hN
    simp only [Function.comp_apply, pow_add]
    field_simp
  · simp only [Function.comp_apply]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Exponential decay beats every power. -/
theorem isBigO_pow_mul_exp_neg {ε : ℝ} (hε : 0 < ε) (p q : ℕ) :
    (fun N : ℕ => (N : ℝ) ^ p * Real.exp (-(ε * N))) =O[atTop] fun N : ℕ => ((N : ℝ) ^ q)⁻¹ :=
  isBigO_level_pow_mul_exp_neg tendsto_natCast_atTop_atTop hε p q

variable {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} {a : ℕ → (Fin n → ℂ) → ℂ}
  {h : ℕ → (Fin n → ℂ) → ℂ} {K : Set (Fin n → ℝ)} {x₀ v : Fin n → ℝ} {Y c : ℝ}
  {A : Matrix (Fin n) (Fin n) ℝ}
  {T : ℕ → Finset (Fin n → ℤ)}

/-- The plane of heights `v + A u` through `x₀ + i v` is the image of the real plane. -/
theorem add_mulVec_realVec (x₀ v u : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    complexPoint x₀ v + (1 + Complex.I • A.map Complex.ofReal) *ᵥ realVec u =
      complexPoint (x₀ + u) (v + A *ᵥ u) := by
  ext i
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, realVec, Matrix.mulVec, dotProduct]
  ring

/-- The saddle point method on the plane of heights `v + A u` through `z₀ = x₀ + i v`, for levels
tending to infinity along a filter. -/
theorem exists_affine_saddle_expansion {τ : Type*} {l : Filter τ} [l.NeBot] {lev : τ → ℝ}
    {h : τ → (Fin n → ℂ) → ℂ} {S : Set (Fin n → ℝ)} (hlev : Tendsto lev l atTop) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ha : ∀ i, DifferentiableOn ℂ (a i) U)
    (hh : ∀ᶠ N in l, DifferentiableOn ℂ (h N) U) (hcrit : fderiv ℂ f (complexPoint x₀ v) = 0)
    (hS : IsCompact S) (hS0 : S ∈ 𝓝 0)
    (hSU : ∀ u ∈ S, complexPoint (x₀ + u) (v + A *ᵥ u) ∈ U) (hc : 0 < c)
    (hmax : ∀ u ∈ S, (f (complexPoint (x₀ + u) (v + A *ᵥ u))).re ≤
      (f (complexPoint x₀ v)).re - c * ‖u‖ ^ 2)
    (hexp : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ N in l, ∀ u ∈ S,
      ‖h N (complexPoint (x₀ + u) (v + A *ᵥ u)) - lev N * f (complexPoint (x₀ + u) (v + A *ᵥ u)) -
        ∑ i ∈ range (m + 1), a i (complexPoint (x₀ + u) (v + A *ᵥ u)) / (lev N : ℂ) ^ i‖ ≤
          C / lev N ^ (m + 1)) :
    ∃ γ : ℕ → ℂ, γ 0 = Complex.exp (a 0 (complexPoint x₀ v)) * ∫ u : Fin n → ℝ, Complex.exp
        (saddleForm f (complexPoint x₀ v) ((1 + Complex.I • A.map Complex.ofReal) *ᵥ realVec u)) ∧
      ∀ m : ℕ, (fun N => ((Real.sqrt (lev N) ^ n : ℝ) : ℂ) *
            (∫ u in S, Complex.exp (h N (complexPoint (x₀ + u) (v + A *ᵥ u)) -
              lev N * f (complexPoint x₀ v))) -
          ∑ i ∈ range (m + 1), γ i / (lev N : ℂ) ^ i)
        =O[l] fun N => (lev N ^ (m + 1))⁻¹ := by
  set z₀ := complexPoint x₀ v with hz₀
  set M := 1 + Complex.I • A.map Complex.ofReal with hM
  set ψ : (Fin n → ℂ) → Fin n → ℂ := fun w => z₀ + M *ᵥ (w - z₀) with hψ
  set Λ := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hψd : ∀ w, HasFDerivAt ψ Λ w := fun w => by
    have := (Λ.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z₀)).const_add z₀
    simpa [hψ, Λ, Function.comp_def] using this
  have hψdiff : Differentiable ℂ ψ := fun w => (hψd w).differentiableAt
  have hψ0 : ψ z₀ = z₀ := by simp [hψ]
  have hψu : ∀ u : Fin n → ℝ, ψ (z₀ + realVec u) = complexPoint (x₀ + u) (v + A *ᵥ u) :=
    fun u => by simp only [hψ, add_sub_cancel_left, hz₀, hM, add_mulVec_realVec]
  have hz₀U : z₀ ∈ U := by simpa [hz₀] using hSU 0 (mem_of_mem_nhds hS0)
  have hcrit' : fderiv ℂ (f ∘ ψ) z₀ = 0 := by
    rw [fderiv_comp z₀ (hf.differentiableAt (hU.mem_nhds (hψ0.symm ▸ hz₀U))) (hψdiff z₀), hψ0,
      hcrit, ContinuousLinearMap.zero_comp]
  obtain ⟨γ, hγ0, hγ⟩ := exists_saddle_expansion_of_tendsto (z₀ := z₀) (f := f ∘ ψ)
    (a := fun i => a i ∘ ψ)
    (h := fun N u => h N (ψ (z₀ + realVec u)))
    hlev (hU.preimage hψdiff.continuous) hS hS0
    (fun u hu => show ψ _ ∈ U from (hψu u).symm ▸ hSU u hu)
    (hf.comp hψdiff.differentiableOn fun w hw => hw) hcrit' hc
    (fun u hu => by simpa [hψ0, hψu] using hmax u hu)
    (fun i => (ha i).comp hψdiff.differentiableOn fun w hw => hw)
    (hh.mono fun N hN => hN.continuousOn.comp
      (hψdiff.continuous.comp (continuous_const.add continuous_realVec)).continuousOn
      fun u hu => show ψ _ ∈ U from (hψu u).symm ▸ hSU u hu)
    (fun m => by simpa only [Function.comp_apply, hψu] using hexp m)
  refine ⟨γ, ?_, fun m => ?_⟩
  · rw [hγ0]
    simp only [Function.comp_apply, hψ0]
    congr 2
    funext u
    simp [saddleForm, hψ, Matrix.mulVec_smul]
  · simpa only [Function.comp_apply, hψ0, hψu, Fintype.card_fin] using hγ m

/-- A strict inequality over the frontier of a compact set holds near the frontier. -/
theorem exists_forall_cthickening_frontier_lt {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {I : Set ℝ} (hI : IsCompact I) {g : (Fin n → ℝ) × ℝ → ℝ} (hg : ContinuousOn g (K ×ˢ I))
    {ς : ℝ} (h : ∀ x ∈ frontier K, ∀ b ∈ I, g (x, b) < ς) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ K ∩ cthickening η (frontier K), ∀ b ∈ I, g (x, b) < ς := by
  set B := K ×ˢ I ∩ g ⁻¹' Set.Ici ς with hBdef
  have hB : IsCompact (Prod.fst '' B) := ((hK.prod hI).of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed (hK.isClosed.prod hI.isClosed) isClosed_Ici)
    Set.inter_subset_left).image continuous_fst
  obtain ⟨δ, hδ, hsub⟩ := (hK.of_isClosed_subset isClosed_frontier
    hK.isClosed.frontier_subset).exists_cthickening_subset_open hB.isClosed.isOpen_compl
      fun x hx => fun ⟨⟨_, b⟩, ⟨⟨_, hb⟩, hge⟩, e⟩ => (h x hx b hb).not_ge (e ▸ hge)
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT hδ) fun η hη x hx b hb => lt_of_not_ge fun hge =>
    hsub (cthickening_mono hη.2 _ hx.2) ⟨(x, b), ⟨⟨hx.1, hb⟩, hge⟩, rfl⟩

/-- A point of a set within `r` of a point outside it is within `r` of the frontier. -/
theorem mem_cthickening_frontier {K : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r : ℝ} (hx : x ∈ K)
    (h : ¬closedBall x r ⊆ K) : x ∈ cthickening r (frontier K) := by
  by_contra hfar
  have hcover : closedBall x r ⊆ interior K ∪ (closure K)ᶜ := fun y hy => by
    by_contra hy'
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hy'
    exact hfar (mem_cthickening_of_dist_le x y r _ ⟨hy'.2, hy'.1⟩ (mem_closedBall'.1 hy))
  rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hcover
    (convex_closedBall x r).isPreconnected with h' | h'
  · exact h (h'.trans interior_subset)
  · rcases lt_or_ge r 0 with hr | hr
    · exact h (by simp [closedBall_eq_empty.2 hr])
    · exact h' (mem_closedBall_self hr) (subset_closure hx)

/-- **Lattice sums as integrals over a small ball.** Let `E` bound `log ‖F N‖ / N` from above on
the compact subsets of `U`.  If `E (x + i t eⱼ) - 2π |t| < Re ζ` on `K` for `|t| = Y j`, and over
the frontier of `K` for `|t| ≤ Y j`, if `E < Re ζ` on the frontier and on its segments to the plane
`x ↦ x + i (v + A (x - x₀))`, and on that plane away from `x₀`, then the sum of `F N / exp (N ζ)`
over the points `(k + δ) / L` of `K` in a lattice of level `L = lev N` and any shift is `Lⁿ` times
its integral over the ball about `x₀` in the plane, up to exponentially smaller terms. -/
theorem exists_eventually_norm_sum_sub_setIntegral_le {τ : Type*} {l : Filter τ} {lev : τ → ℝ}
    {δ : τ → Fin n → ℝ} {T : τ → Finset (Fin n → ℤ)} {F : τ → (Fin n → ℂ) → ℂ}
    {E : (Fin n → ℂ) → ℝ} {Y : Fin n → ℝ} {ζ : ℂ} {ρ : ℝ}
    (hlev : Tendsto lev l atTop) (hU : IsOpen U)
    (hF : ∀ᶠ N in l, DifferentiableOn ℂ (F N) U) (hE : ContinuousOn E U)
    (hbound : ∀ Z ⊆ U, IsCompact Z → ∀ ε > 0, ∀ᶠ N in l, ∀ z ∈ Z,
      ‖F N z‖ ≤ Real.exp (lev N * (E z + ε)))
    (hK : IsCompact K) (hY : ∀ j, 0 < Y j)
    (hmemY : ∀ x ∈ K, ∀ j y, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hρ : 0 < ρ) (hball : closedBall x₀ (2 * ρ) ⊆ K)
    (hfront : ∀ x ∈ frontier K, E (complexPoint x 0) < ζ.re)
    (hline : ∀ x ∈ K, ∀ j y, |y| = Y j →
      E (complexPoint x (Pi.single j y)) - 2 * Real.pi * Y j < ζ.re)
    (hside : ∀ x ∈ frontier K, ∀ j y, |y| ≤ Y j →
      E (complexPoint x (Pi.single j y)) - 2 * Real.pi * |y| < ζ.re)
    (hseg : ∀ x ∈ frontier K, ∀ s ∈ Icc (0 : ℝ) 1,
      E (complexPoint x (s • (v + A *ᵥ (x - x₀)))) < ζ.re)
    (hlt : ∀ x ∈ K, x ≠ x₀ →
      E (complexPoint x (v + A *ᵥ (x - x₀))) < ζ.re)
    (hT : ∀ᶠ N in l, ∀ k, k ∈ T N ↔ shiftedPoint (lev N) (δ N) k ∈ K) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ᶠ N in l,
      ‖(∑ k ∈ T N, F N (complexPoint (shiftedPoint (lev N) (δ N) k) 0) / Complex.exp (lev N * ζ)) -
        (lev N : ℂ) ^ n * ((1 + Complex.I • A.map Complex.ofReal).det *
          ∫ x in closedBall x₀ ρ,
            F N (complexPoint x (v + A *ᵥ (x - x₀))) / Complex.exp (lev N * ζ))‖ ≤
        C * ((lev N) ^ (n + 1) * Real.exp (-(ε * lev N))) := by
  set M := 1 + Complex.I • A.map Complex.ofReal
  set yv : (Fin n → ℝ) → Fin n → ℝ := fun x => v + A *ᵥ (x - x₀) with hyv
  have hyc : Continuous yv := continuous_const.add (Continuous.matrix_mulVec continuous_const
    (continuous_id.sub continuous_const))
  set ς := ζ.re with hς
  have hcE : ∀ {α : Type} [TopologicalSpace α] (s : Set α) (p q : α → Fin n → ℝ), Continuous p →
      Continuous q → MapsTo (fun a => complexPoint (p a) (q a)) s U →
      ContinuousOn (fun a => E (complexPoint (p a) (q a))) s := fun s p q hp hq hm =>
    hE.comp (continuous_complexPoint hp hq).continuousOn hm
  have hmem0 : ∀ x ∈ K, complexPoint x 0 ∈ U := fun x hx => by
    simpa using hmemv x hx 0 (by simp)
  have hv1 : ∀ x ∈ K, complexPoint x (yv x) ∈ U := fun x hx => by
    simpa [hyv] using hmemv x hx 1 (by simp)
  -- the margins
  have hI : ∀ j, IsCompact (Icc (-Y j) (Y j)) := fun j => isCompact_Icc
  obtain ⟨η, hη, hηfront, hηside, hηseg⟩ := (eventually_mem_nhdsWithin.and
    ((exists_forall_cthickening_frontier_lt hK (isCompact_singleton (x := (0 : ℝ))) (ς := ς)
        (g := fun q => E (complexPoint q.1 0))
        (hcE _ _ _ continuous_fst continuous_const fun q hq => hmem0 _ hq.1)
        fun x hx _ _ => hfront x hx).and
    (((eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun j : Fin n =>
      exists_forall_cthickening_frontier_lt hK (hI j) (ς := ς)
        (g := fun q => E (complexPoint q.1 (Pi.single j q.2)) - 2 * Real.pi * |q.2|)
        ((hcE _ _ _ continuous_fst ((continuous_single j).comp continuous_snd)
          fun q hq => hmemY _ hq.1 j _ (abs_le.2 hq.2)).sub (by fun_prop))
        fun x hx y hy => hside x hx j y (abs_le.2 hy)).and
      (exists_forall_cthickening_frontier_lt hK (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (ς := ς)
        (g := fun q => E (complexPoint q.1 (q.2 • yv q.1)))
        (hcE _ _ _ continuous_fst (continuous_snd.smul (hyc.comp continuous_fst))
          fun q hq => hmemv _ hq.1 _ hq.2)
        fun x hx s hs => hseg x hx s hs)))).exists
  simp only [Set.mem_Ioi] at hη
  set P := K ∩ cthickening η (frontier K)
  have hP : IsCompact P := hK.inter_right isClosed_cthickening
  have hsph : ∀ j, IsCompact {y : ℝ | |y| = Y j} := fun j => by
    simpa [Metric.sphere, Real.dist_eq] using isCompact_sphere (0 : ℝ) (Y j)
  have hEv := ((eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun j : Fin n =>
    (eventually_forall_le_sub (s := K ×ˢ {y : ℝ | |y| = Y j}) (ς := ς)
      (g := fun q => E (complexPoint q.1 (Pi.single j q.2)) - 2 * Real.pi * Y j)
      (hK.prod (hsph j))
      ((hcE _ _ _ continuous_fst ((continuous_single j).comp continuous_snd)
        fun q hq => hmemY _ hq.1 j _ (le_of_eq hq.2)).sub continuousOn_const)
      fun q hq => hline _ hq.1 j _ hq.2).and
    (eventually_forall_le_sub (s := P ×ˢ Icc (-Y j) (Y j)) (ς := ς)
      (g := fun q => E (complexPoint q.1 (Pi.single j q.2)) - 2 * Real.pi * |q.2|)
      (hP.prod (hI j))
      ((hcE _ _ _ continuous_fst ((continuous_single j).comp continuous_snd)
        fun q hq => hmemY _ hq.1.1 j _ (abs_le.2 hq.2)).sub (by fun_prop))
      fun q hq => hηside j _ hq.1 _ hq.2))
  obtain ⟨ε, hε, hεE, hεfront, hεseg, hεfar⟩ := (eventually_mem_nhdsWithin.and (hEv.and
    ((eventually_forall_le_sub (s := P) (g := fun x => E (complexPoint x 0)) (ς := ς) hP
      (hcE _ _ _ continuous_id continuous_const fun x hx => hmem0 x hx.1)
      fun x hx => hηfront x hx 0 rfl).and
    ((eventually_forall_le_sub (s := P ×ˢ Icc (0 : ℝ) 1) (ς := ς)
      (g := fun q => E (complexPoint q.1 (q.2 • yv q.1))) (hP.prod isCompact_Icc)
      (hcE _ _ _ continuous_fst (continuous_snd.smul (hyc.comp continuous_fst))
        fun q hq => hmemv _ hq.1.1 _ hq.2)
      fun q hq => hηseg _ hq.1 _ hq.2).and
    (eventually_forall_le_sub (s := K \ ball x₀ ρ) (g := fun x => E (complexPoint x (yv x)))
      (ς := ς) (hK.diff isOpen_ball) (hcE _ _ _ continuous_id hyc fun x hx => hv1 x hx.1)
      fun x hx => hlt x hx.1 fun e => hx.2 (e ▸ mem_ball_self hρ)))))).exists
  simp only [Set.mem_Ioi] at hε
  -- the size of the integrand
  set Z := (⋃ j : Fin n, (fun q : (Fin n → ℝ) × ℝ => complexPoint q.1 (Pi.single j q.2)) ''
      K ×ˢ Icc (-Y j) (Y j)) ∪
    (fun q : (Fin n → ℝ) × ℝ => complexPoint q.1 (q.2 • yv q.1)) '' K ×ˢ Icc (0 : ℝ) 1 with hZdef
  have hZ : IsCompact Z := (isCompact_iUnion fun j => (hK.prod (hI j)).image
    (continuous_complexPoint continuous_fst ((continuous_single j).comp continuous_snd))).union
    ((hK.prod isCompact_Icc).image
      (continuous_complexPoint continuous_fst (continuous_snd.smul (hyc.comp continuous_fst))))
  have hZU : Z ⊆ U := by
    rintro z (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact hmemY _ hq.1 j _ (abs_le.2 hq.2)
    · exact hmemv _ hq.1 _ hq.2
  set G : τ → (Fin n → ℂ) → ℂ := fun N z => F N z / Complex.exp (lev N * ζ) with hGdef
  have hsize : ∀ᶠ N in l, ∀ z ∈ Z, ‖G N z‖ ≤ Real.exp (lev N * (E z - ς + ε / 2)) := by
    filter_upwards [hbound Z hZU hZ (ε / 2) (half_pos hε)] with N hN z hz
    rw [hGdef, norm_div, Complex.norm_exp, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine (hN z hz).trans (Real.exp_le_exp.2 (le_of_eq ?_))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hς]
    ring
  set B : τ → ℝ := fun N => Real.exp (-(ε / 2 * lev N)) with hBdef
  have hB : ∀ {N : τ} {z : Fin n → ℂ} {w : ℝ}, 0 ≤ lev N →
      ‖G N z‖ ≤ Real.exp (lev N * (E z - ς + ε / 2)) →
      E z - w ≤ ς - ε → ‖G N z‖ * Real.exp (-(lev N * w)) ≤ B N := fun {N z w} h0 h1 h2 => by
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    simp only [hBdef]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h2 h0
    linarith
  have hB' : ∀ {N : τ} {z : Fin n → ℂ}, 0 ≤ lev N →
      ‖G N z‖ ≤ Real.exp (lev N * (E z - ς + ε / 2)) →
      E z ≤ ς - ε → ‖G N z‖ ≤ B N := fun {N z} h0 h1 h2 => by
    simpa using hB (w := 0) h0 h1 (by simpa using h2)
  have hreal : ∀ x ∈ K, complexPoint x 0 ∈ Z := fun x hx =>
    Or.inr ⟨(x, 0), ⟨hx, by simp⟩, by simp⟩
  have hvZ : ∀ x ∈ K, complexPoint x (yv x) ∈ Z :=
    fun x hx => Or.inr ⟨(x, 1), ⟨hx, by simp⟩, by simp⟩
  obtain ⟨Ck, hCk0, hCk⟩ := exists_card_shiftedPoint_le hK.isBounded
  obtain ⟨L', hL'⟩ := (hP.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun q : (Fin n → ℝ) × ℝ =>
      (1 + ((q.2 : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
        fun i => Complex.I * (yv q.1 i : ℂ))
    (Continuous.continuousOn (Continuous.matrix_mulVec
      (Continuous.matrix_adjugate (by fun_prop)) (by fun_prop)))
  set Ym := ∑ j, Y j with hYmdef
  have hYm0 : 0 ≤ Ym := Finset.sum_nonneg fun j _ => (hY j).le
  refine ⟨2 * Ck * (1 + 4 * n + 4 * n * Ym + 2 * n * max L' 0 + ‖M.det‖), ε / 2, half_pos hε, ?_⟩
  have hsmallN : ∀ᶠ N in l, (lev N)⁻¹ < min η ρ / 6 :=
    (tendsto_inv_atTop_zero.comp hlev).eventually_lt_const
      (div_pos (lt_min hη hρ) (by norm_num))
  have hYN : ∀ᶠ N in l, ∀ j, Real.exp (-(2 * Real.pi * lev N * Y j)) ≤ 1 / 2 :=
    eventually_all.2 fun j =>
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((hlev.const_mul_atTop
        (show 0 < 2 * Real.pi by positivity)).atTop_mul_const (hY j)))).eventually_le_const
          one_half_pos
  filter_upwards [hsize, hF, hT, hsmallN, hYN, hlev.eventually_ge_atTop 1]
    with N hN hFN hTN hiN heN hN1
  have hN0 : 0 < lev N := one_pos.trans_le hN1
  have hiη : (lev N)⁻¹ * 6 < η := by linarith [min_le_left η ρ]
  have hiρ : (lev N)⁻¹ * 6 < ρ := by linarith [min_le_right η ρ]
  have hi0 : 0 ≤ (lev N)⁻¹ := by positivity
  classical
  set S := (T N).filter fun k => closedBall (shiftedPoint (lev N) (δ N) k) (3 * (lev N)⁻¹) ⊆ K
  have hcell : ∀ k ∈ S, ∀ x ∈ closedBall (shiftedPoint (lev N) (δ N) k) (lev N)⁻¹, x ∈ K :=
    fun k hk x hx =>
      (Finset.mem_filter.1 hk).2 (mem_closedBall.2 ((mem_closedBall.1 hx).trans (by linarith)))
  have hrestP : ∀ k ∈ T N, k ∉ S → shiftedPoint (lev N) (δ N) k ∈ P := fun k hk hk' =>
    ⟨(hTN k).1 hk, cthickening_mono (by linarith) _ (mem_cthickening_frontier ((hTN k).1 hk)
      fun hsub => hk' (Finset.mem_filter.2 ⟨hk, hsub⟩))⟩
  have hfacet : ∀ k ∈ S, ∀ k', k' ∉ S → ∀ x ∈ closedBall (shiftedPoint (lev N) (δ N) k) (lev N)⁻¹,
      x ∈ closedBall (shiftedPoint (lev N) (δ N) k') (lev N)⁻¹ → x ∈ P := by
    intro k hk k' hk' x hxk hxk' 
    refine ⟨hcell k hk x hxk, ?_⟩
    rw [mem_closedBall] at hxk hxk'
    have hd : dist (shiftedPoint (lev N) (δ N) k') (shiftedPoint (lev N) (δ N) k) ≤ 2 * (lev N)⁻¹ :=
      (dist_triangle_left _ _ x).trans (by linarith)
    have hk'T : k' ∈ T N :=
      (hTN k').2 ((Finset.mem_filter.1 hk).2 (mem_closedBall.2 (by linarith)))
    have hnot : ¬closedBall x (4 * (lev N)⁻¹) ⊆ K := fun hsub =>
      hk' (Finset.mem_filter.2 ⟨hk'T, (closedBall_subset_closedBall'
        (by linarith [dist_comm x (shiftedPoint (lev N) (δ N) k')])).trans hsub⟩)
    exact cthickening_mono (by linarith) _
      (mem_cthickening_frontier (hcell k hk x (mem_closedBall.2 hxk)) hnot)
  have hGd : DifferentiableOn ℂ (G N) U := by
    rw [hGdef]
    simpa only [div_eq_mul_inv] using hFN.mul_const (Complex.exp (lev N * ζ))⁻¹
  have hB0 : 0 ≤ B N := by positivity
  refine (norm_shifted_sum_sub_setIntegral_le (δ := δ N) (S := S) (B := B N) (C := max L' 0) hU hGd
    hN1 hY (fun j => Finset.single_le_sum (fun j _ => (hY j).le) (Finset.mem_univ j)) hYm0 heN hB0
    (le_max_right _ _) (Finset.filter_subset _ _)
    (fun k hk x hx j y hy => hmemY x (hcell k hk x hx) j y hy)
    (fun k hk x hx s hs => hmemv x (hcell k hk x hx) s hs)
    (fun k hk x hx j y hy => by
      have := hB hN0.le (hN _ (Or.inl (mem_iUnion.2
        ⟨j, (x, y), ⟨hcell k hk x hx, abs_le.1 hy.le⟩, rfl⟩)))
        ((hεE j).1 (x, y) ⟨hcell k hk x hx, hy⟩)
      rwa [show -(2 * Real.pi * lev N * Y j) = -(lev N * (2 * Real.pi * Y j)) by ring])
    (fun k hk k' hk' x hxk hxk' j y hy => by
      have hxP := hfacet k hk k' hk' x hxk hxk'
      have := hB hN0.le (hN _ (Or.inl (mem_iUnion.2 ⟨j, (x, y), ⟨hxP.1, abs_le.1 hy⟩, rfl⟩)))
        ((hεE j).2 (x, y) ⟨hxP, abs_le.1 hy⟩)
      rwa [show -(2 * Real.pi * lev N * |y|) = -(lev N * (2 * Real.pi * |y|)) by ring])
    (fun k hk k' hk' x hxk hxk' s hs => ?_)
    (fun k hk hk' => ?_) (fun k hk x hx hxb => ?_) (fun x hx k hk => ?_)).trans ?_
  · have hxP := hfacet k hk k' hk' x hxk hxk'
    exact ⟨hB' hN0.le (hN _ (Or.inr ⟨(x, s), ⟨hxP.1, hs⟩, rfl⟩)) (hεseg (x, s) ⟨hxP, hs⟩),
      (hL' (x, s) ⟨hxP, hs⟩).trans (le_max_left _ _)⟩
  · exact hB' hN0.le (hN _ (hreal _ ((hTN k).1 hk))) (hεfront _ (hrestP k hk hk'))
  · exact hB' hN0.le (hN _ (hvZ _ (hcell k hk x hx))) (hεfar x ⟨hcell k hk x hx, hxb⟩)
  · have hsub : closedBall (shiftedPoint (lev N) (δ N) k) (3 * (lev N)⁻¹) ⊆ K := fun y hy => by
      refine hball (mem_closedBall.2 ?_)
      rw [mem_closedBall] at hy hx hk
      linarith [dist_triangle4 y (shiftedPoint (lev N) (δ N) k) x x₀,
        dist_comm x (shiftedPoint (lev N) (δ N) k)]
    exact Finset.mem_filter.2 ⟨(hTN k).2 (hsub (mem_closedBall_self (by positivity))), hsub⟩
  · simp only [hBdef]
    have hsv : 0 ≤ 1 + 4 * n + 4 * n * Ym + 2 * n * max L' 0 + ‖M.det‖ := by positivity
    have hcard : ((T N).card : ℝ) * (2 * lev N) ≤ 2 * Ck * lev N ^ (n + 1) := by
      refine (mul_le_mul_of_nonneg_right (hCk _ hN1 _ _ fun k hk => (hTN k).1 hk)
        (by positivity)).trans_eq ?_
      ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hsv)
      (by positivity)).trans_eq (by ring)

/-- **Lattice sums of real level and arbitrary shift by the saddle point method.** Let `E` bound
`log ‖F N‖ / lev N`
from above, uniformly on compact subsets of `U`, let `F N = exp (h N)` near the critical point
`z₀ = x₀ + i v` of `f`, `ς = Re f z₀`, and `y x = v + A (x - x₀)`.  Suppose that on the compact `K`:
`E (x + i t eⱼ) - 2π |t| < ς` for `|t| = Y j`, and for `|t| ≤ Y j` over the frontier; `E < ς` on
the frontier and on its segments `x + i s y x`; and `E (x + i y x) < ς` away from `x₀`, with a
quadratic bound of `f` near it.  Then the sum over the points `(k + δ N) / lev N` of `K` has the
expansion of the integral through the saddle, whatever the shifts. -/
theorem exists_shifted_lattice_expansion_of_bound {τ : Type*} {l : Filter τ} [l.NeBot]
    {lev : τ → ℝ} {δ : τ → Fin n → ℝ} {T : τ → Finset (Fin n → ℤ)} {V : Set (Fin n → ℂ)}
    {F h : τ → (Fin n → ℂ) → ℂ} {E : (Fin n → ℂ) → ℝ} {Y : Fin n → ℝ}
    (hlev : Tendsto lev l atTop) (hU : IsOpen U)
    (hF : ∀ᶠ N in l, DifferentiableOn ℂ (F N) U) (hE : ContinuousOn E U)
    (hbound : ∀ Z ⊆ U, IsCompact Z → ∀ ε > 0, ∀ᶠ N in l, ∀ z ∈ Z,
      ‖F N z‖ ≤ Real.exp (lev N * (E z + ε)))
    (hV : IsOpen V) (hz₀ : complexPoint x₀ v ∈ V) (hf : DifferentiableOn ℂ f V)
    (ha : ∀ i, DifferentiableOn ℂ (a i) V) (hh : ∀ᶠ N in l, DifferentiableOn ℂ (h N) V)
    (hexp : ∀ Z ⊆ V, IsCompact Z → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ N in l, ∀ z ∈ Z,
      ‖h N z - lev N * f z - ∑ i ∈ range (m + 1), a i z / (lev N : ℂ) ^ i‖ ≤
        C / lev N ^ (m + 1))
    (hFh : ∀ᶠ N in l, ∀ z ∈ V, F N z = Complex.exp (h N z))
    (hK : IsCompact K) (hY : ∀ j, 0 < Y j)
    (hmemY : ∀ x ∈ K, ∀ j y, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hcrit : fderiv ℂ f (complexPoint x₀ v) = 0) (hint : x₀ ∈ interior K)
    (hfront : ∀ x ∈ frontier K, E (complexPoint x 0) < (f (complexPoint x₀ v)).re)
    (hline : ∀ x ∈ K, ∀ j y, |y| = Y j →
      E (complexPoint x (Pi.single j y)) - 2 * Real.pi * Y j < (f (complexPoint x₀ v)).re)
    (hside : ∀ x ∈ frontier K, ∀ j y, |y| ≤ Y j →
      E (complexPoint x (Pi.single j y)) - 2 * Real.pi * |y| < (f (complexPoint x₀ v)).re)
    (hseg : ∀ x ∈ frontier K, ∀ s ∈ Icc (0 : ℝ) 1,
      E (complexPoint x (s • (v + A *ᵥ (x - x₀)))) < (f (complexPoint x₀ v)).re)
    (hlt : ∀ x ∈ K, x ≠ x₀ →
      E (complexPoint x (v + A *ᵥ (x - x₀))) < (f (complexPoint x₀ v)).re)
    (hc : 0 < c)
    (hnear : ∀ᶠ x in 𝓝 x₀,
      (f (complexPoint x (v + A *ᵥ (x - x₀)))).re ≤ (f (complexPoint x₀ v)).re - c * ‖x - x₀‖ ^ 2)
    (hT : ∀ᶠ N in l, ∀ k, k ∈ T N ↔ shiftedPoint (lev N) (δ N) k ∈ K) :
    ∃ γ : ℕ → ℂ, γ 0 = (1 + Complex.I • A.map Complex.ofReal).det *
          (Complex.exp (a 0 (complexPoint x₀ v)) * ∫ u : Fin n → ℝ, Complex.exp
            (saddleForm f (complexPoint x₀ v)
              ((1 + Complex.I • A.map Complex.ofReal) *ᵥ realVec u))) ∧
      ∀ m : ℕ, (fun N => (∑ k ∈ T N, F N (complexPoint (shiftedPoint (lev N) (δ N) k) 0) /
            Complex.exp (lev N * f (complexPoint x₀ v))) / ((Real.sqrt (lev N) ^ n : ℝ) : ℂ) -
          ∑ i ∈ range (m + 1), γ i / (lev N : ℂ) ^ i)
        =O[l] fun N => (lev N ^ (m + 1))⁻¹ := by
  set z₀ := complexPoint x₀ v with hz₀def
  set M := 1 + Complex.I • A.map Complex.ofReal with hM
  set yv : (Fin n → ℝ) → Fin n → ℝ := fun x => v + A *ᵥ (x - x₀) with hyv
  have hyc : Continuous yv := continuous_const.add (Continuous.matrix_mulVec continuous_const
    (continuous_id.sub continuous_const))
  set ς := (f z₀).re with hς
  -- the chart
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1 (hnear.and
    ((eventually_mem_nhds_iff.2 (mem_interior_iff_mem_nhds.1 hint) |>.mono fun x hx =>
      mem_interior_iff_mem_nhds.2 hx).and
      ((continuous_complexPoint continuous_id hyc).tendsto x₀ |>.eventually_mem (hV.mem_nhds
        (show complexPoint (id x₀) (yv x₀) ∈ V by simpa [hyv, hz₀def] using hz₀)))))
  set ρ := r / 4 with hρdef
  have hρ : 0 < ρ := by linarith
  -- the integral through the saddle
  have hchart : ∀ u ∈ closedBall (0 : Fin n → ℝ) ρ, x₀ + u ∈ K ∧
      (f (complexPoint (x₀ + u) (v + A *ᵥ u))).re ≤ ς - c * ‖u‖ ^ 2 ∧
        complexPoint (x₀ + u) (v + A *ᵥ u) ∈ V :=
    fun u hu => by
      rw [mem_closedBall_zero_iff] at hu
      have hd : dist (x₀ + u) x₀ < r := by rw [dist_self_add_left]; linarith
      obtain ⟨h1, h2, h3⟩ := hrball hd
      exact ⟨interior_subset h2, by simpa using h1, by simpa [hyv] using h3⟩
  have hchartZ : IsCompact ((fun u : Fin n → ℝ => complexPoint (x₀ + u) (v + A *ᵥ u)) ''
      closedBall 0 ρ) := (isCompact_closedBall _ _).image
    (continuous_complexPoint (continuous_const.add continuous_id)
      (continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)))
  obtain ⟨γ, hγ0, hγ⟩ := exists_affine_saddle_expansion (S := closedBall 0 ρ) hlev hV hf ha hh hcrit
    (isCompact_closedBall _ _) (closedBall_mem_nhds _ hρ)
    (fun u hu => (hchart u hu).2.2) hc (fun u hu => (hchart u hu).2.1)
    (fun m => by
      obtain ⟨C, hC⟩ := hexp _ (Set.image_subset_iff.2 fun u hu => (hchart u hu).2.2) hchartZ m
      exact ⟨C, hC.mono fun N hN u hu => hN _ ⟨u, hu, rfl⟩⟩)
  refine ⟨fun i => M.det * γ i, congrArg (M.det * ·) hγ0, fun m => ?_⟩
  -- the sum against that integral
  obtain ⟨C, ε, hε, hdiff⟩ := exists_eventually_norm_sum_sub_setIntegral_le (ζ := f z₀) hlev hU hF
    hE
    hbound hK hY hmemY hmemv hρ
    (fun y hy => interior_subset (hrball (y := y) (by rw [mem_closedBall] at hy; linarith)).2.1)
    hfront hline hside hseg hlt hT
  have hsmall := (IsBigO.of_bound _ ((hdiff.and (hlev.eventually_ge_atTop 0)).mono fun N hN =>
    hN.1.trans_eq (by
      have := hN.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]))).trans
    (isBigO_level_pow_mul_exp_neg hlev hε (n + 1) (m + 1))
  have hone : (fun N => (((Real.sqrt (lev N) ^ n : ℝ) : ℂ))⁻¹) =O[l] fun _ => (1 : ℝ) :=
    IsBigO.of_bound 1 ((hlev.eventually_ge_atTop 1).mono fun N hN => by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa using inv_le_one_of_one_le₀
        (one_le_pow₀ (n := n) (Real.one_le_sqrt.2 hN)))
  have h1 := (hsmall.mul hone).congr_right fun N => mul_one _
  refine (((hγ m).const_mul_left M.det).add h1).congr'
    (((hlev.eventually_gt_atTop 0).and hFh).mono fun N hN => ?_) EventuallyEq.rfl
  obtain ⟨hN, hFhN⟩ := hN
  beta_reduce
  rw [← (measurePreserving_add_left volume x₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x₀)
    (fun x => F N (complexPoint x (v + A *ᵥ (x - x₀))) / Complex.exp (lev N * f z₀))
    (closedBall x₀ ρ)]
  simp only [preimage_add_closedBall, sub_self, add_sub_cancel_left]
  rw [setIntegral_congr_fun measurableSet_closedBall fun u hu => show
    F N (complexPoint (x₀ + u) (v + A *ᵥ u)) / Complex.exp (lev N * f z₀) =
      Complex.exp (h N (complexPoint (x₀ + u) (v + A *ᵥ u)) - lev N * f z₀) by
    rw [Complex.exp_sub]
    exact congrArg (· / _) (hFhN _ (hchart u hu).2.2)]
  have hpow : ((Real.sqrt (lev N) ^ n : ℝ) : ℂ) * ((Real.sqrt (lev N) ^ n : ℝ) : ℂ) =
      (lev N : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt hN.le, Complex.ofReal_pow]
  have hne : ((Real.sqrt (lev N) ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (pow_ne_zero _ (Real.sqrt_ne_zero'.2 hN))
  simp only [← hpow, mul_div_assoc, ← Finset.mul_sum]
  field_simp
  ring

/-- **Lattice sums by the saddle point method, from an upper bound.** Let `E` bound `log ‖F N‖ / N`
from above, uniformly on compact subsets of `U`, let `F N = exp (h N)` near the critical point
`z₀ = x₀ + i v` of `f`, `ς = Re f z₀`, and `y x = v + A (x - x₀)`.  Suppose that on the compact `K`:
`E (x + i t eⱼ) - 2π |t| < ς` for `|t| = Y j`, and for `|t| ≤ Y j` over the frontier; `E < ς` on
the frontier and on its segments `x + i s y x`; and `E (x + i y x) < ς` away from `x₀`, with a
quadratic bound of `f` near it.  Then the sum over the lattice points of `K` has the expansion of
the integral through the saddle. -/
theorem exists_affine_lattice_expansion_of_bound {V : Set (Fin n → ℂ)}
    {F : ℕ → (Fin n → ℂ) → ℂ} {E : (Fin n → ℂ) → ℝ} {Y : Fin n → ℝ} (hU : IsOpen U)
    (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U) (hE : ContinuousOn E U)
    (hbound : ∀ Z ⊆ U, IsCompact Z → ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ Z,
      ‖F N z‖ ≤ Real.exp (N * (E z + ε)))
    (hV : IsOpen V) (hz₀ : complexPoint x₀ v ∈ V) (hf : DifferentiableOn ℂ f V)
    (ha : ∀ i, DifferentiableOn ℂ (a i) V) (hh : ∀ᶠ N in atTop, DifferentiableOn ℂ (h N) V)
    (hexp : HasExponentExpansion V h f a)
    (hFh : ∀ᶠ N in atTop, ∀ z ∈ V, F N z = Complex.exp (h N z))
    (hK : IsCompact K) (hY : ∀ j, 0 < Y j)
    (hmemY : ∀ x ∈ K, ∀ j y, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hcrit : fderiv ℂ f (complexPoint x₀ v) = 0) (hint : x₀ ∈ interior K)
    (hfront : ∀ x ∈ frontier K, E (complexPoint x 0) < (f (complexPoint x₀ v)).re)
    (hline : ∀ x ∈ K, ∀ j y, |y| = Y j →
      E (complexPoint x (Pi.single j y)) - 2 * Real.pi * Y j < (f (complexPoint x₀ v)).re)
    (hside : ∀ x ∈ frontier K, ∀ j y, |y| ≤ Y j →
      E (complexPoint x (Pi.single j y)) - 2 * Real.pi * |y| < (f (complexPoint x₀ v)).re)
    (hseg : ∀ x ∈ frontier K, ∀ s ∈ Icc (0 : ℝ) 1,
      E (complexPoint x (s • (v + A *ᵥ (x - x₀)))) < (f (complexPoint x₀ v)).re)
    (hlt : ∀ x ∈ K, x ≠ x₀ →
      E (complexPoint x (v + A *ᵥ (x - x₀))) < (f (complexPoint x₀ v)).re)
    (hc : 0 < c)
    (hnear : ∀ᶠ x in 𝓝 x₀,
      (f (complexPoint x (v + A *ᵥ (x - x₀)))).re ≤ (f (complexPoint x₀ v)).re - c * ‖x - x₀‖ ^ 2)
    (hT : ∀ᶠ N in atTop, ∀ k, k ∈ T N ↔ cellCenter N k ∈ K) :
    ∃ γ : ℕ → ℂ, γ 0 = (1 + Complex.I • A.map Complex.ofReal).det *
          (Complex.exp (a 0 (complexPoint x₀ v)) * ∫ u : Fin n → ℝ, Complex.exp
            (saddleForm f (complexPoint x₀ v)
              ((1 + Complex.I • A.map Complex.ofReal) *ᵥ realVec u))) ∧
      ∀ m : ℕ, (fun N : ℕ => (∑ k ∈ T N, F N (complexPoint (cellCenter N k) 0) /
            Complex.exp (N * f (complexPoint x₀ v))) / ((Real.sqrt N ^ n : ℝ) : ℂ) -
          ∑ i ∈ range (m + 1), γ i / (N : ℂ) ^ i)
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (m + 1))⁻¹ := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_shifted_lattice_expansion_of_bound (lev := fun N : ℕ => (N : ℝ))
    (δ := fun _ _ => 1 / 2) (T := T) (h := h) (a := a) tendsto_natCast_atTop_atTop hU hF hE
    (fun Z hZU hZ ε hε => hbound Z hZU hZ ε hε) hV hz₀ hf ha hh
    (fun Z hZV hZ m => by simpa only [Complex.ofReal_natCast] using hexp Z hZV hZ m)
    hFh hK hY hmemY hmemv hcrit hint hfront hline hside hseg hlt hc hnear (by simpa only [shiftedPoint_half] using hT)
  exact ⟨γ, hγ0, by simpa only [shiftedPoint_half, Complex.ofReal_natCast] using hγ⟩

/-- An exponent with an expansion bounds its exponential by the leading term. -/
theorem HasExponentExpansion.eventually_norm_exp_le (hexp : HasExponentExpansion U h f a)
    (ha : ContinuousOn (a 0) U) {Z : Set (Fin n → ℂ)} (hZU : Z ⊆ U) (hZ : IsCompact Z) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Z, ‖Complex.exp (h N z)‖ ≤ Real.exp (N * ((f z).re + ε)) := by
  obtain ⟨C₁, hC₁⟩ := hexp Z hZU hZ 0
  obtain ⟨A₀, hA⟩ := hZ.exists_bound_of_continuousOn (ha.mono hZU)
  filter_upwards [hC₁, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|C₁| + A₀) / ε)] with N hN hN1 hNε z hz
  have h1 := hN z hz
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one, pow_one] at h1
  have h2 : ‖h N z - N * f z - a 0 z‖ ≤ |C₁| :=
    h1.trans ((div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 hN1)))
  rw [Complex.norm_exp, Real.exp_le_exp]
  rw [div_le_iff₀ hε] at hNε
  have h3 := (Complex.re_le_norm _).trans h2
  have h4 := (Complex.re_le_norm _).trans (hA z hz)
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] at h3
  linarith [mul_add (N : ℝ) (f z).re ε]

end VolumeConjecture.Expansion

end
