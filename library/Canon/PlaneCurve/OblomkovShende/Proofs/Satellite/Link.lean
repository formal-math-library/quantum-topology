/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.HopfBraid
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RayLoop
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Branches
import Canon.PlaneCurve.OblomkovShende.Proofs.Satellite.Growth

/-!
# The link of a germ times a staircase

At a small radius the link of a germ of degree `n` along the axis `x = 0` times a staircase is the
union of the link of the germ, in the solid torus about `y = 0` seen over `x`, and of that of the
branches `x = y ^ N`, seen over `y` about `x = 0`: along the first `‖y / x‖` grows like a negative
power of the radius below `n`, along the second `‖x / y‖` is at most the power `N - 1` of it.
So the link is the closure of the full twist on all strands times the two braids, each divided by
its full twist, side by side.

## Main results

* `SkeinStructure.PlaneCurve.exists_isClosure_satellite`.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Braid Homfly.AnnulusLoop

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve PlaneGerm

variable {n : ℕ}

/-- The swap of the coordinates is unitary. -/
theorem norm_swapAxis : ‖((1 : ℂ), (0 : ℂ)).1‖ ^ 2 + ‖((1 : ℂ), (0 : ℂ)).2‖ ^ 2 = 1 := by simp

/-- The bound on `‖y / x‖` along the roots of a germ on a small sphere. -/
theorem RootSystem.IsTameRadius.norm_rayLoop_le {S : RootSystem n} {δ r : ℝ}
    (h : S.IsTameRadius δ) (hr : 0 < r) (hrδ : r < δ) {C : ℝ} (hC : 0 ≤ C) (i : Fin n) (θ : ℝ)
    (hroot : ∀ T : ℂ, ‖T‖ ≤ r → ‖S.root i T‖ ^ n ≤ C * ‖T ^ S.N‖) :
    ‖S.rayLoop r i θ‖ ≤ 1 + r ^ S.N * (2 ^ n * C / (r ^ S.N) ^ n) := by
  set ρ := S.levelRadius i 1 r θ with hρdef
  obtain ⟨hρ, hlev⟩ := h.levelRadius_spec hr hrδ zero_le_one i θ
  rw [← hρdef] at hρ hlev
  set ε := r ^ S.N
  set x := ρ ^ S.N
  set y := ‖S.root i (S.param ρ θ)‖
  have hε : 0 < ε := pow_pos hr _
  have hx : 0 < x := pow_pos hρ.1 _
  have hy : 0 ≤ y := norm_nonneg _
  have hlev' : x ^ 2 + y ^ 2 = ε ^ 2 := by
    rw [RootSystem.level, one_mul] at hlev
    exact hlev
  have hn : ‖S.rayLoop r i θ‖ = y / x := by
    rw [RootSystem.rayLoop, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn, div_le_iff₀ hx]
  rcases le_or_gt y x with hyx | hyx
  · nlinarith [mul_nonneg (mul_nonneg hε.le (show (0 : ℝ) ≤ 2 ^ n * C / ε ^ n by positivity)) hx.le]
  · have hpow : (ε / 2) ^ n ≤ C * x := by
      have h2 : ε / 2 ≤ y := by nlinarith
      refine (pow_le_pow_left₀ (by positivity) h2 n).trans ?_
      have e := hroot (S.param ρ θ) (by rw [S.norm_param, abs_of_pos hρ.1]; exact hρ.2)
      rwa [norm_pow (S.param ρ θ), S.norm_param, abs_of_pos hρ.1] at e
    have hyε : y ≤ ε := by nlinarith
    have h1 : ε ≤ ε * (2 ^ n * C / ε ^ n) * x := by
      rw [div_pow, div_le_iff₀ (by positivity)] at hpow
      calc ε = ε * (ε ^ n / ε ^ n) := by rw [div_self (by positivity), mul_one]
        _ ≤ ε * (C * x * 2 ^ n / ε ^ n) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow (by positivity)) hε.le
        _ = _ := by ring
    nlinarith

/-- The bound on `‖x / y‖` along the branches of a staircase on a small sphere. -/
theorem norm_rayLoop_powerSystem_le {j : ℕ} {k : Fin j → ℕ} (hk : Function.Injective k) {δ ε : ℝ}
    (h : (powerSystem k hk).IsTameRadius δ) (hε : 0 < ε) (hεδ : ε < δ) (hε1 : ε ≤ 1) {d : ℕ}
    (hd : ∀ i, d < k i) (i : Fin j) (θ : ℝ) : ‖(powerSystem k hk).rayLoop ε i θ‖ ≤ ε ^ d := by
  set H := powerSystem k hk
  obtain ⟨hρ, -⟩ := h.levelRadius_spec hε hεδ zero_le_one i θ
  have e : ‖H.root i (H.param (H.levelRadius i 1 ε θ) θ)‖ = H.levelRadius i 1 ε θ ^ k i := by
    show ‖(H.param _ θ) ^ k i‖ = _
    rw [norm_pow, H.norm_param, abs_of_pos hρ.1]
  rw [RootSystem.rayLoop, norm_div, e, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hρ.1.le _),
    show H.N = 1 from rfl, pow_one, div_le_iff₀ hρ.1]
  calc H.levelRadius i 1 ε θ ^ k i = H.levelRadius i 1 ε θ ^ (k i - 1) * H.levelRadius i 1 ε θ := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := hd i; omega)]
    _ ≤ ε ^ d * H.levelRadius i 1 ε θ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hρ.1.le hρ.2 _).trans
          (pow_le_pow_of_le_one hε.le hε1 (by have := hd i; omega))) hρ.1.le

/-- The points of the two tori on the sphere differ. -/
theorem sphereRay_ne_swap {θ θ' : ℝ} {y y' : ℂ} (h : ‖y‖ * ‖y'‖ < 1) :
    sphereRay (Complex.exp (θ * Complex.I), y) ≠ sphereRay (y', Complex.exp (θ' * Complex.I)) := by
  intro e
  obtain ⟨c, hc, hcq⟩ := exists_smul_of_sphereRay_eq
    (fun h0 => Complex.exp_ne_zero _ (congrArg Prod.fst h0))
    (fun h0 => Complex.exp_ne_zero _ (congrArg Prod.snd h0)) e
  simp only [Prod.smul_mk, Prod.mk.injEq, Complex.real_smul] at hcq
  have h1 := congrArg (‖·‖) hcq.1
  have h2 := congrArg (‖·‖) hcq.2
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Complex.norm_exp_ofReal_mul_I, mul_one] at h1 h2
  rw [h1, mul_comm, ← h2] at h
  exact lt_irrefl _ h

/-- **The link of a germ times a staircase** is the closure of the braid of the satellite. -/
theorem exists_isClosure_satellite {W : Polynomial xSeries} {S : RootSystem n}
    (hS : S.IsSliceRoots W) (hc : S.IsCentred) (hp : S.Parametrizes (germFun (toSeries W)))
    {β : BraidGroup n} (hβ : S.HasBraid β) {Ns : List ℕ} (hN : IsStaircase n Ns)
    {γ : BraidGroup Ns.length} (hγ : (powerSystem Ns.get hN.get_injective).HasBraid γ)
    {f : convergentSeries}
    (hf : f = toSeries W *
      (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod)
    {k : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hL : IsSingularityLink f L) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      IsClosure (garside (n + Ns.length) ^ 2 *
        (BraidGroup.shiftHom 0 (show 0 + n ≤ n + Ns.length by omega) ((garside n ^ 2)⁻¹ * β) *
          BraidGroup.shiftHom n (le_refl (n + Ns.length)) ((garside Ns.length ^ 2)⁻¹ * γ))) K ∧
        L.Equivalent K.toSphere := by
  classical
  set H := powerSystem Ns.get hN.get_injective
  have hget : ∀ i, 2 * n < Ns.get i := fun i => hN.two_mul_lt _ (Ns.get_mem i)
  obtain ⟨δ, hδ⟩ := hc.exists_isTameRadius
  obtain ⟨δ', hδ'⟩ := (isCentred_powerSystem hN.get_injective fun i => by
    have := hget i; omega : H.IsCentred).exists_isTameRadius
  obtain ⟨δ₀, hδ₀, hev⟩ := hp
  obtain ⟨C₀, hC₀⟩ := hS.exists_norm_root_pow_le hc
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  obtain ⟨η₁, hη₁, hroot⟩ := eventually_nhds_iff_ball.1 (eventually_all.2 hC₀)
  obtain ⟨η, hη, hzero⟩ := eventually_nhds_iff_ball.1
    (hev.and (eventually_germFun_mul_staircase_eq_zero (toSeries W) Ns))
  obtain ⟨ε₀, hε₀, hlink⟩ := hL
  -- the radius
  have ht : Tendsto (fun r : ℝ => r ^ S.N) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) =>
      pow_pos hr _⟩
    simpa [S.N_pos.ne'] using ((continuous_pow S.N).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hm : ∀ {a : ℝ}, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ S.N < a := fun ha =>
    ht.eventually (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha))
  obtain ⟨r, hr, hrs, hε0, hεη, hεδ', hεsmall, hrβ, hεγ⟩ :=
    (Eventually.and (Ioo_mem_nhdsGT (lt_min (lt_min hδ.pos hδ₀.pos) hη₁))
      (Eventually.and self_mem_nhdsWithin ((hm hε₀).and ((hm hη).and ((hm hδ'.pos).and
        ((hm (show (0 : ℝ) < 1 / (2 + 2 * (2 ^ n * C)) by positivity)).and
          (Eventually.and hβ (ht.eventually hγ)))))))).exists
  simp only [lt_min_iff] at hr
  obtain ⟨hr0, ⟨hrδ, hrδ₀⟩, hrη₁⟩ := hr
  clear hrs
  set ε : ℝ := r ^ S.N with hεdef
  have hε : 0 < ε := pow_pos hr0 _
  rw [lt_div_iff₀ (by positivity)] at hεsmall
  have hC2 : 0 ≤ 2 ^ n * C * ε := by positivity
  have hε1 : ε < 1 / 2 := by nlinarith
  have hεC : 2 ^ n * C * ε < 1 / 2 := by nlinarith
  -- the two loops
  set Y := S.rayLoop r
  set Y' := H.rayLoop ε
  set B : ℝ := 1 + ε * (2 ^ n * C / ε ^ n) with hB
  have hYB : ∀ a θ, ‖Y a θ‖ ≤ B := fun a θ => hδ.norm_rayLoop_le hr0 hrδ hC a θ fun T hT =>
    (hroot T (mem_ball_zero_iff.2 (hT.trans_lt hrη₁)) a).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hY'B : ∀ c θ, ‖Y' c θ‖ ≤ ε ^ (2 * n) := fun c θ =>
    norm_rayLoop_powerSystem_le hN.get_injective hδ' hε hεδ' (by linarith) hget c θ
  have hlt : ∀ a θ c θ', ‖Y a θ‖ * ‖Y' c θ'‖ < 1 := fun a θ c θ' => by
    have hn : 0 < n := a.pos
    refine (mul_le_mul (hYB a θ) (hY'B c θ') (norm_nonneg _) (by positivity)).trans_lt ?_
    have h1 : ε ^ (2 * n) ≤ ε := by
      simpa using pow_le_pow_of_le_one hε.le (by linarith : ε ≤ 1) (show 1 ≤ 2 * n by omega)
    have h2 : ε * (2 ^ n * C / ε ^ n) * ε ^ (2 * n) ≤ 2 ^ n * C * ε := by
      rw [show ε * (2 ^ n * C / ε ^ n) * ε ^ (2 * n) =
          2 ^ n * C * ε * (ε ^ (2 * n) / ε ^ n) by ring,
        show ε ^ (2 * n) / ε ^ n = ε ^ n by rw [two_mul, pow_add]; field_simp]
      exact mul_le_of_le_one_right hC2 (pow_le_one₀ hε.le (by linarith))
    rw [hB, add_mul, one_mul]
    linarith
  -- the representatives of the cycles
  let s := Equiv.Perm.SameCycle.setoid S.perm
  obtain ⟨k', ⟨idx⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  let b : Fin k' → Fin n := fun c => (idx.symm c).out
  have hb : ∀ a, ∃! c : Fin k', S.perm.SameCycle (b c) a := fun a =>
    ⟨idx ⟦a⟧, Quotient.exact (s := s) (by simp [b]), fun c hc' => by
      have : ⟦b c⟧ = (⟦a⟧ : Quotient s) := Quotient.sound hc'
      simp only [b, Quotient.out_eq] at this
      rw [← this, Equiv.apply_symm_apply]⟩
  have hb' : ∀ a, ∃! c : Fin Ns.length, H.perm.SameCycle (id c) a := fun a =>
    ⟨a, Equiv.Perm.SameCycle.refl _ _, fun c hc' => Equiv.Perm.sameCycle_one.1 hc'⟩
  -- the two groups of curves
  set Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ := rotate ((1 : ℂ), (0 : ℂ))
  have hΦ : ∀ q q', herm (Φ q) (Φ q') = herm q q' := herm_rotate norm_swapAxis
  have hswap : ∀ q : ℂ × ℂ, Φ q = (q.2, q.1) := fun q => by simp [Φ, rotate_apply]
  have hΦi : Function.Injective Φ :=
    Function.LeftInverse.injective (g := unrotate _) (unrotate_rotate norm_swapAxis)
  set I₂ := ContinuousLinearMap.id ℂ (ℂ × ℂ)
  let A : Fin k' → ℝ → EuclideanSpace ℝ (Fin 4) := fun c => S.sphereCurve I₂ r (b c)
  let B' : Fin Ns.length → ℝ → EuclideanSpace ℝ (Fin 4) := fun c => H.sphereCurve Φ ε c
  have hA : ∀ c t, A c t = sphereRay (Complex.exp ((Function.minimalPeriod S.perm (b c) * t : ℝ) *
      Complex.I), Y (b c) (Function.minimalPeriod S.perm (b c) * t)) := fun c t =>
    hδ.sphereCurve_eq_sphereRay hr0 hrδ (fun _ _ => rfl) (b c) t
  have hB' : ∀ c t, B' c t = sphereRay (Y' c (Function.minimalPeriod H.perm c * t),
      Complex.exp ((Function.minimalPeriod H.perm c * t : ℝ) * Complex.I)) := fun c t => by
    refine (hδ'.sphereCurve_eq_sphereRay hε hεδ' hΦ c t).trans ?_
    rw [hswap]
  have hne : ∀ c d x y, A c x ≠ B' d y := fun c d x y => by
    rw [hA, hB']
    exact sphereRay_ne_swap (hlt _ _ _ _)
  have hcases : ∀ i : Fin (k' + Ns.length), (∃ c, Fin.append A B' i = A c ∧
      i = Fin.castAdd Ns.length c) ∨ ∃ c, Fin.append A B' i = B' c ∧ i = Fin.natAdd k' c :=
    fun i => by
    refine Fin.addCases (fun c => Or.inl ⟨c, Fin.append_left .., rfl⟩)
      (fun c => Or.inr ⟨c, Fin.append_right .., rfl⟩) i
  have hsmA : ∀ c, ContDiff ℝ ∞ (A c) := fun c => (toReal.comp (I₂.restrictScalars ℝ)).contDiff.comp
    ((hδ.contDiff_spherePair hr0 hrδ (b c)).comp (contDiff_const.mul contDiff_id))
  have hsmB : ∀ c, ContDiff ℝ ∞ (B' c) := fun c => (toReal.comp (Φ.restrictScalars ℝ)).contDiff.comp
    ((hδ'.contDiff_spherePair hε hεδ' c).comp (contDiff_const.mul contDiff_id))
  have hposi : ∀ i, IsPositiveCurve (Fin.append A B' i) := fun i => by
    rcases hcases i with ⟨c, e, -⟩ | ⟨c, e, -⟩ <;> rw [e]
    · exact hδ.isPositiveCurve_sphereCurve hr0 hrδ (fun _ _ => rfl) (b c)
    · exact hδ'.isPositiveCurve_sphereCurve hε hεδ' hΦ c
  let L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k' + Ns.length) :=
    Knot.Link.ofSphereCurve (Fin.append A B')
      (fun i => by
        rcases hcases i with ⟨c, e, -⟩ | ⟨c, e, -⟩ <;> rw [e]
        exacts [hsmA c, hsmB c])
      (fun i t => by
        rcases hcases i with ⟨c, e, -⟩ | ⟨c, e, -⟩ <;> rw [e]
        exacts [hδ.sphereCurve_mem hr0 hrδ (fun _ _ => rfl) (b c) t,
          hδ'.sphereCurve_mem hε hεδ' hΦ c t])
      (fun i => by
        rcases hcases i with ⟨c, e, -⟩ | ⟨c, e, -⟩ <;> rw [e]
        exacts [hδ.periodic_sphereCurve hr0 hrδ I₂ (b c), hδ'.periodic_sphereCurve hε hεδ' Φ c])
      (fun i t e => by
        have h' := hposi i t
        simp [e, complexCoords, show (⟨0, 0⟩ : ℂ) = 0 from rfl, Fin.sum_univ_two] at h')
      (fun i i' x y e => by
        rcases hcases i with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
          rcases hcases i' with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ <;> rw [hc, hd] at e
        · obtain ⟨h1, h2⟩ := hδ.sphereCurve_eq hr0 hrδ Function.injective_id e
          obtain rfl : c = d := (hb (b d)).unique h1 (Equiv.Perm.SameCycle.refl _ _)
          exact ⟨rfl, h2 rfl⟩
        · exact absurd e (hne c d x y)
        · exact absurd e.symm (hne d c y x)
        · obtain ⟨h1, h2⟩ := hδ'.sphereCurve_eq hε hεδ' hΦi e
          obtain rfl : c = d := Equiv.Perm.sameCycle_one.1 h1
          exact ⟨rfl, h2 rfl⟩)
  -- the zeros at this radius
  have hat : IsLinkAtRadius f ε L₀ := by
    refine ⟨Set.ext fun p => ?_, hposi⟩
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, zeroLocus, Set.mem_ofPred_eq]
    have hp1 : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    set z : ℂ × ℂ := ((ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
      (ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1) with hz
    have hzη : ‖z‖ < η := by
      refine (norm_le_of_herm_le hε.le (le_of_eq ?_)).trans_lt hεη
      have hn := norm_sq_complexCoords (p : EuclideanSpace ℝ (Fin 4))
      rw [hp1, one_pow] at hn
      rw [show herm z z = ((ε ^ 2 : ℝ) : ℂ) *
          herm (complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
            complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1)
            (complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
              complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1) by simp [hz, herm]; ring,
        Complex.re_ofReal_mul, hn, mul_one]
    have eA := hδ.exists_sphereCurve_eq_iff hr0 hrδ (Φ := I₂) (Ψ := id) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun q hq => (hzero q hq).1) hrδ₀ hεη hb hp1
    have eB := hδ'.exists_sphereCurve_eq_iff hε hεδ' (Φ := Φ) hΦ (rotate_unrotate norm_swapAxis)
      (unrotate_rotate norm_swapAxis) (G := fun q => ∏ i, (q.2 - q.1 ^ Ns.get i)) (η := η)
      (δ₀ := η) (fun q hq => by
        rw [Finset.prod_eq_zero_iff]
        simp only [Finset.mem_univ, true_and, sub_eq_zero]
        refine exists_congr fun i => ⟨fun hi => ⟨q.1, mem_ball_zero_iff.2
          ((norm_fst_le q).trans_lt (mem_ball_zero_iff.1 hq)), Prod.ext (pow_one _).symm hi⟩, ?_⟩
        rintro ⟨T, -, rfl⟩
        simp [powerSystem])
      hεη (by simpa [H, powerSystem] using hεη) hb' hp1
    have hN1 : ε ^ H.N = ε := pow_one ε
    rw [hN1, ← hz] at eB
    rw [← hεdef, ← hz, id_eq] at eA
    show _ ↔ germFun f z = 0
    rw [hf, (hzero z (mem_ball_zero_iff.2 hzη)).2, ← eA]
    refine Iff.trans ⟨?_, ?_⟩ (or_congr Iff.rfl (eB.trans ?_))
    · rintro ⟨i, t, rfl⟩
      rcases hcases i with ⟨c, e, -⟩ | ⟨c, e, -⟩
      · exact Or.inl ⟨c, t, (congrFun e t).symm⟩
      · exact Or.inr ⟨c, t, (congrFun e t).symm⟩
    · rintro (⟨c, t, e⟩ | ⟨c, t, e⟩)
      · exact ⟨Fin.castAdd Ns.length c, t,
          Subtype.ext ((congrFun (Fin.append_left A B' c) t).trans e)⟩
      · exact ⟨Fin.natAdd k' c, t, Subtype.ext ((congrFun (Fin.append_right A B' c) t).trans e)⟩
    · simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, unrotate,
        map_one, map_zero, neg_zero, zero_mul, one_mul, zero_add, add_zero, List.mem_iff_get]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi.symm⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi.symm⟩⟩
  obtain ⟨L₁, hL₁, hL₁L⟩ := hlink ε hε hε0
  obtain rfl : k' + Ns.length = k := numComponents_eq_of_carrier_eq L₀ L₁ (hat.1.trans hL₁.1.symm)
  have hsame : L₀.Equivalent L₁ :=
    equivalent_of_isPositiveCurve L₀ L₁ (hat.1.trans hL₁.1.symm) hat.2 hL₁.2
  -- shrink to the two circles
  have hYl := hδ.isPlaneLoop_rayLoop hr0 hrδ
  have hY'l := hδ'.isPlaneLoop_rayLoop hε hεδ'
  have hBpos : 0 ≤ B := by positivity
  have he : ∀ {x : ℝ}, x ≤ B + 1 → 0 ≤ x → (B + 2)⁻¹ * x < 1 := fun hx _ => by
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hεY : ∀ a θ, (B + 2)⁻¹ * ‖Y a θ‖ < 1 := fun a θ =>
    he (by linarith [hYB a θ]) (norm_nonneg _)
  have hεY' : ∀ c θ, (B + 2)⁻¹ * ‖Y' c θ‖ < 1 := fun c θ =>
    he (by linarith [hY'B c θ, pow_le_one₀ (n := 2 * n) hε.le (by linarith)]) (norm_nonneg _)
  obtain ⟨K, hK, hKL⟩ := exists_isClosure_of_hopfPair hYl hY'l hlt hb hb'
    (inv_pos.2 (by positivity)) hεY hεY'
    (HasPlaneBraid.hopfLoop hYl hY'l (inv_pos.2 (by positivity)) hεY hεY'
      (hδ.hasPlaneBraid_rayLoop hr0 hrδ hrβ) (hδ'.hasPlaneBraid_rayLoop hε hεδ' hεγ)) L₀
    (fun i t => (congrFun (Fin.append_left A B' i) t).trans (hA i t))
    (fun i t => (congrFun (Fin.append_right A B' i) t).trans (hB' i t))
  exact ⟨K, hK, ((hsame.trans hL₁L).symm).trans hKL⟩

end SkeinStructure.PlaneCurve
