import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCutExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingSystem
import Mathlib.Analysis.Calculus.Darboux

/-!
# Paths among the points of a diagram

A regular path through points of a diagram away from the marked points runs along one of its
curves: it is that curve read through a strictly monotone change of parameter, which is unique up
to a period, since at a crossing the two strands have different directions.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_lift`, `Canon.MarkedSurface.CurveDiagram.lift_unique`;
* `Canon.MarkedSurface.CurveDiagram.samePlace_of_velocity`.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} (D : CurveDiagram S)

/-- An interval of parameters of a curve is a regular path. -/
lemma isRegularPath_affine {i : Fin D.numCurves} {p q : ℝ} (hpq : p < q)
    (hsub : Icc p q ⊆ paramDomain (D.isArc i)) :
    IsRegularPath S (fun x => D.curve i (p + (q - p) * x)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true (fun x => D.curve i (p + (q - p) * x)) x =
        (q - p) • curveVelocityWithin S (D.isArc i) (D.curve i) (p + (q - p) * x) := by
  set g : ℝ → ℝ := fun x => p + (q - p) * x with hg
  have hmaps : MapsTo g (Icc 0 1) (paramDomain (D.isArc i)) := fun x hx => hsub
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true (D.curve i ∘ g) x =
      (q - p) • curveVelocityWithin S (D.isArc i) (D.curve i) (g x) := fun x hx =>
    curveVelocityWithin_comp_domain
      ((D.isTransverse.contMDiffOn i _ (hmaps hx)).mdifferentiableWithinAt (by simp))
      ((hasDerivAt_const_mul (q - p)).const_add p).hasDerivWithinAt hx hmaps
  refine ⟨⟨(D.isTransverse.contMDiffOn i).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff).contMDiffOn hmaps,
    fun x hx h => ?_⟩, hv⟩
  rw [show curveVelocityWithin S true (fun x => D.curve i (p + (q - p) * x)) x = _ from hv x hx]
    at h
  exact D.isTransverse.2.2.1 i _ (hmaps hx)
      ((smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hpq.ne'))

/-- Two interior places with one point and parallel velocities are one place. -/
lemma samePlace_of_velocity {i j : Fin D.numCurves} {p q : ℝ} (hp : p ∈ innerDomain (D.isArc i))
    (hq : q ∈ innerDomain (D.isArc j)) (he : D.curve i p = D.curve j q) {r : ℝ}
    (hv : curveVelocityWithin S (D.isArc i) (D.curve i) p =
      r • curveVelocityWithin S (D.isArc j) (D.curve j) q) :
    i = j ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ q = p + z := by
  by_cases h : i = j ∧ ∃ z : ℤ, q = p + z
  · obtain ⟨rfl, z, rfl⟩ := h
    refine ⟨rfl, z, fun hA => ?_, rfl⟩
    rw [hA] at hp hq
    have h1 : (z : ℝ) < 1 := by linarith [hp.1, hq.2]
    have h2 : (-1 : ℝ) < z := by linarith [hp.2, hq.1]
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    omega
  · refine absurd ((LinearIndependent.pair_iff.1
      (D.isTransverse.2.2.2.2.2.1 i j p hp q hq he h)) 1 (-r) ?_).1 one_ne_zero
    rw [one_smul, hv, neg_smul, add_neg_cancel]

variable {D}

/-- An unmarked point of a curve has an interior parameter. -/
lemma mem_innerDomain_of_notMem {i : Fin D.numCurves} {p : ℝ} (hp : p ∈ paramDomain (D.isArc i))
    (hm : D.curve i p ∉ S.marked) : p ∈ innerDomain (D.isArc i) :=
  (mem_innerDomain_or_eq_endParam hp).resolve_right fun h =>
    hm ((D.isTransverse.mem_marked_iff hp).2 h)

variable {γ : ℝ → S.carrier} (hγ : IsRegularPath S γ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
include hγ ht₀

/-- A continuous lift of a path has a derivative, the factor between the two velocities. -/
theorem hasDerivWithinAt_lift {i : Fin D.numCurves} {v : ℝ → ℝ}
    (hv : ContinuousWithinAt v (Icc 0 1) t₀) (hin : v t₀ ∈ innerDomain (D.isArc i))
    (he : ∀ᶠ t in 𝓝[Icc 0 1] t₀, D.curve i (v t) = γ t) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ HasDerivWithinAt v ρ (Icc 0 1) t₀ ∧
      curveVelocityWithin S true γ t₀ =
        ρ • curveVelocityWithin S (D.isArc i) (D.curve i) (v t₀) := by
  obtain ⟨h, hh, hball⟩ := Metric.isOpen_iff.1 (isOpen_innerDomain (D.isArc i)) _ hin
  set p := v t₀ - h / 2
  set q := v t₀ + h / 2
  have hpq : p < q := by simp only [p, q]; linarith
  obtain ⟨hc, hcv⟩ := D.isRegularPath_affine (i := i) hpq fun x hx => innerDomain_subset _ (hball
    (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2,
          show p = v t₀ - h / 2 from rfl,
        show q = v t₀ + h / 2 from rfl]))
  have hmid : p + (q - p) * (1 / 2) = v t₀ := by simp only [p, q]; ring
  set c := fun x => D.curve i (p + (q - p) * x)
  -- the claim along one sequence
  have key : ∀ σ : ℕ → ℝ, (∀ n, σ n ∈ Icc (0 : ℝ) 1) → (∀ n, σ n ≠ t₀) →
      Tendsto σ atTop (𝓝 t₀) → ∃ ρ : ℝ, ρ ≠ 0 ∧
        curveVelocityWithin S true γ t₀ =
          ρ • curveVelocityWithin S (D.isArc i) (D.curve i) (v t₀) ∧
        Tendsto (fun n => slope v t₀ (σ n)) atTop (𝓝 ρ) := by
    intro σ hσ hne hlim
    have hw : Tendsto σ atTop (𝓝[Icc 0 1] t₀) := tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hσ⟩
    have hvσ : Tendsto (fun n => v (σ n)) atTop (𝓝 (v t₀)) := hv.tendsto.comp hw
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hw.eventually he).and
      (hvσ.eventually (ball_mem_nhds _ (half_pos hh))))
    have hN' := fun n => hN (n + N) (Nat.le_add_left N n)
    have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
    set τ : ℕ → ℝ := fun n => (v (σ (n + N)) - p) / (q - p)
    have hτI : ∀ n, τ n ∈ Icc (0 : ℝ) 1 := fun n => by
      have := (hN' n).2
      rw [Real.dist_eq, abs_lt] at this
      constructor
      · exact div_nonneg (by simp only [p]; linarith) (sub_pos.2 hpq).le
      · rw [div_le_one (sub_pos.2 hpq)]; simp only [q]; linarith
    have hτ : Tendsto τ atTop (𝓝 (1 / 2)) := by
      have := ((hvσ.comp hshift).sub_const p).div_const (q - p)
      rwa [show (v t₀ - p) / (q - p) = 1 / 2 by
        rw [div_eq_iff (sub_ne_zero.2 hpq.ne')]; linear_combination -hmid] at this
    obtain ⟨-, ρ, hρ, hvel, hlimρ, -⟩ := hγ.exists_smul_velocity hc (fun n => hσ (n + N)) hτI
      (fun n => hne (n + N)) (hlim.comp hshift) hτ fun n => by
        show γ _ = D.curve i (p + (q - p) * τ n)
        rw [mul_div_cancel₀ _ (sub_ne_zero.2 hpq.ne'), add_sub_cancel]
        exact (hN' n).1.symm
    refine ⟨(q - p) * ρ, mul_ne_zero (sub_ne_zero.2 hpq.ne') hρ, ?_, ?_⟩
    · rw [hvel, hcv _ (by norm_num), hmid, smul_smul, mul_comm]
    · rw [← tendsto_add_atTop_iff_nat N]
      refine (hlimρ.const_mul (q - p)).congr fun n => ?_
      simp only [τ]
      rw [slope_def_field, ← mul_div_assoc]
      congr 1
      rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.2 hpq.ne')]
      linear_combination hmid
  have := neBot_punctured ht₀
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_seq_forall_of_frequently
    (eventually_mem_nhdsWithin (a := t₀) (s := Icc (0 : ℝ) 1 \ {t₀})).frequently
  obtain ⟨ρ, hρ, hvel, -⟩ := key σ₀ (fun n => (hσ₀' n).1) (fun n => (hσ₀' n).2)
    (tendsto_nhdsWithin_iff.1 hσ₀).1
  refine ⟨ρ, hρ, hasDerivWithinAt_iff_tendsto_slope.2 (tendsto_iff_seq_tendsto.2 fun σ hσ => ?_),
    hvel⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hσ).2
  have hN' := fun n => hN (n + N) (Nat.le_add_left N n)
  obtain ⟨ρ', -, hvel', hlim⟩ := key (fun n => σ (n + N)) (fun n => (hN' n).1) (fun n => (hN' n).2)
    ((tendsto_nhdsWithin_iff.1 hσ).1.comp (tendsto_add_atTop_nat N))
  obtain rfl : ρ' = ρ := smul_left_injective ℝ
    (D.isTransverse.2.2.1 i _ (innerDomain_subset _ hin)) (hvel'.symm.trans hvel)
  exact (tendsto_add_atTop_iff_nat N).1 hlim

variable (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D.image) (hm : γ t₀ ∉ S.marked)
include hmem hm

/-- Near a time a path meets only the strand with its direction. -/
lemma exists_strand :
    ∃ i, ∃ τ₀ ∈ innerDomain (D.isArc i), D.curve i τ₀ = γ t₀ ∧ ∀ η > 0,
      ∀ᶠ t in 𝓝[Icc 0 1 \ {t₀}] t₀, ∀ k, ∀ r ∈ paramDomain (D.isArc k), D.curve k r = γ t →
        k = i ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ |r + z - τ₀| < η := by
  have hneb := neBot_punctured ht₀
  -- the limit of witnesses is a strand with the direction of the path
  have hlimit : ∀ σ : ℕ → ℝ, (∀ n, σ n ∈ Icc (0 : ℝ) 1 \ {t₀}) → Tendsto σ atTop (𝓝 t₀) →
      ∀ k u (ψ : ℕ → ℕ) (τ : ℕ → ℝ), u ∈ Icc (0 : ℝ) 1 → StrictMono ψ →
      (∀ n, τ n ∈ Icc (0 : ℝ) 1) → Tendsto τ atTop (𝓝 u) →
      (∀ n, D.curve k (τ n) = γ (σ (ψ n))) →
      u ∈ innerDomain (D.isArc k) ∧ D.curve k u = γ t₀ ∧ ∃ ρ : ℝ, ρ ≠ 0 ∧
        curveVelocityWithin S true γ t₀ =
          ρ • curveVelocityWithin S (D.isArc k) (D.curve k) u := by
    intro σ hσ hlim k u ψ τ hu hψ hτ hτu he
    obtain ⟨hx, ρ, hρ, hv, -, -⟩ := hγ.exists_smul_velocity (D.isRegularPath k)
      (fun n => (hσ (ψ n)).1) hτ (fun n => (hσ (ψ n)).2) (hlim.comp hψ.tendsto_atTop) hτu
      fun n => (he n).symm
    refine ⟨mem_innerDomain_of_notMem (D.Icc_subset_paramDomain k hu) (hx ▸ hm), hx.symm, ρ, hρ, ?_⟩
    rw [hv, D.curveVelocityWithin_true k hu]
  have hwit : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k, ∃ u ∈ Icc (0 : ℝ) 1, D.curve k u = γ t := fun t ht => by
    simpa [← D.image_toStrands, Strands.image] using hmem t ht
  obtain ⟨σ, hσ, hσ'⟩ := exists_seq_forall_of_frequently
    (eventually_mem_nhdsWithin (a := t₀) (s := Icc (0 : ℝ) 1 \ {t₀})).frequently
  obtain ⟨i, τ₀, hτ₀, ψ, hψ, τ, hτ, hτlim, he⟩ :=
    exists_subseq_witness (P := fun n k u => D.curve k u = γ (σ n)) fun n => hwit _ (hσ' n).1
  obtain ⟨hi, hx, ρ, hρ, hv⟩ :=
    hlimit σ hσ' (tendsto_nhdsWithin_iff.1 hσ).1 i τ₀ ψ τ hτ₀ hψ hτ hτlim he
  refine ⟨i, τ₀, hi, hx, fun η hη => ?_⟩
  by_contra hnot
  obtain ⟨σ, hσ, hσ'⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hnot).and_eventually
    self_mem_nhdsWithin)
  obtain ⟨k, u, hu, ψ, hψ, τ, hτ, hτlim, he⟩ :=
    exists_subseq_witness (P := fun n k u => D.curve k u = γ (σ n) ∧
      ¬(k = i ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ |u + z - τ₀| < η)) fun n => by
      have := (hσ' n).1
      push Not at this
      obtain ⟨k, r, hr, he, hbad⟩ := this
      cases hA : D.isArc k
      · refine ⟨k, Int.fract r, ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_, ?_⟩
        · rw [← he, ← D.isTransverse.apply_add_int (z := ⌊r⌋) (i := k) (by simp [hA]),
            Int.fract_add_floor]
        · rintro ⟨rfl, z, hz, hlt⟩
          refine hbad rfl (z - ⌊r⌋) (fun h => by simp [hA] at h) |>.not_gt ?_
          rwa [Int.cast_sub, ← add_sub_assoc, add_sub_right_comm r, Int.self_sub_floor]
      · refine ⟨k, r, by simpa [paramDomain, hA] using hr, he, ?_⟩
        rintro ⟨rfl, z, hz, hlt⟩
        exact (hbad rfl z hz).not_gt hlt
  obtain ⟨huk, hxk, ρ', hρ', hv'⟩ := hlimit σ (fun n => (hσ' n).2) (tendsto_nhdsWithin_iff.1 hσ).1
    k u ψ τ hu hψ hτ hτlim fun n => (he n).1
  obtain ⟨rfl, z, hz, hzu⟩ := D.samePlace_of_velocity huk hi (hxk.trans hx.symm) (r := ρ'⁻¹ * ρ) (by
    rw [mul_smul, ← hv, hv', smul_smul, inv_mul_cancel₀ hρ', one_smul])
  obtain ⟨n, hn⟩ := (hτlim.eventually (ball_mem_nhds u hη)).exists
  refine (he n).2 ⟨rfl, z, hz, ?_⟩
  rw [Real.dist_eq] at hn
  rwa [hzu, add_sub_add_right_eq_sub]

/-- Near a time a path is one curve read through a continuous change of parameter. -/
lemma exists_local_lift :
    ∃ i, ∃ N ∈ 𝓝[Icc 0 1] t₀, ∃ v : ℝ → ℝ, ContinuousOn v N ∧
      (∀ t ∈ N, v t ∈ innerDomain (D.isArc i) ∧ D.curve i (v t) = γ t) ∧
      ∀ t ∈ N, t ≠ t₀ → ∀ k, ∀ r ∈ paramDomain (D.isArc k), D.curve k r = γ t →
        k = i ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ r + z = v t := by
  obtain ⟨i, τ₀, hi, hx, hev⟩ := exists_strand hγ ht₀ hmem hm
  obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds i hi
  obtain ⟨h, hh, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU ((isOpen_innerDomain _).mem_nhds hi))
  set K := closedBall τ₀ (h / 2)
  have hK : K ⊆ U ∩ innerDomain (D.isArc i) :=
    (closedBall_subset_ball (half_lt_self hh)).trans hball
  have hinjK : InjOn (D.curve i) K := hinj.mono fun x hx => (hK hx).1
  have hcK : ContinuousOn (D.curve i) K :=
    (D.isTransverse.continuousOn i).mono fun x hx => innerDomain_subset _ (hK hx).2
  obtain ⟨N, hN, hNh⟩ := (eventually_nhdsWithin_iff.1 (hev (h / 2) (half_pos hh))).exists_mem
  set v := Function.invFunOn (D.curve i) K ∘ γ
  have himg : ∀ t ∈ Icc (0 : ℝ) 1 ∩ N, γ t ∈ D.curve i '' K ∧ (t ≠ t₀ →
      ∀ k, ∀ r ∈ paramDomain (D.isArc k), D.curve k r = γ t →
        k = i ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ r + z ∈ K ∧
          D.curve i (r + z) = γ t) := by
    intro t ht
    have key : t ≠ t₀ → ∀ k, ∀ r ∈ paramDomain (D.isArc k), D.curve k r = γ t →
        k = i ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ r + z ∈ K ∧
          D.curve i (r + z) = γ t := fun hne k r hr he => by
      obtain ⟨rfl, z, hz, hlt⟩ := hNh t ht.2 ⟨ht.1, hne⟩ k r hr he
      exact ⟨rfl, z, hz, by simpa [K, Real.dist_eq] using hlt.le,
        by rw [D.isTransverse.apply_add_int hz, he]⟩
    refine ⟨?_, key⟩
    rcases eq_or_ne t t₀ with rfl | hne
    · exact ⟨τ₀, mem_closedBall_self (half_pos hh).le, hx⟩
    · obtain ⟨k, r, hr, he⟩ : ∃ k, ∃ r ∈ paramDomain (D.isArc k), D.curve k r = γ t := by
        simpa [CurveDiagram.image, component] using hmem t ht.1
      obtain ⟨rfl, z, -, hz, hz'⟩ := key hne k r hr he
      exact ⟨_, hz, hz'⟩
  have hinv : ContinuousOn (Function.invFunOn (D.curve i) K) (D.curve i '' K) := by
    rw [continuousOn_iff_isClosed]
    intro A hA
    refine ⟨D.curve i '' (A ∩ K),
      (((isCompact_closedBall τ₀ (h / 2)).inter_left hA).image_of_continuousOn
      (hcK.mono inter_subset_right)).isClosed, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxA, hx'⟩
      exact ⟨⟨_, ⟨hxA, Function.invFunOn_mem hx'⟩, Function.invFunOn_eq hx'⟩, hx'⟩
    · rintro _ ⟨⟨x, ⟨hxA, hxK⟩, rfl⟩, hx'⟩
      exact ⟨by rwa [mem_preimage, hinjK.leftInvOn_invFunOn hxK], hx'⟩
  refine ⟨i, Icc 0 1 ∩ N, inter_mem_nhdsWithin _ hN, v,
    hinv.comp (hγ.continuousOn.mono inter_subset_left) fun t ht => (himg t ht).1, fun t ht =>
    ⟨(hK (Function.invFunOn_mem (himg t ht).1)).2, Function.invFunOn_eq (himg t ht).1⟩,
    fun t ht hne k r hr he => ?_⟩
  obtain ⟨rfl, z, hz, hzK, hze⟩ := (himg t ht).2 hne k r hr he
  exact ⟨rfl, z, hz, by rw [show v t = Function.invFunOn (D.curve k) K (γ t) from rfl, ← hze,
    hinjK.leftInvOn_invFunOn hzK]⟩

omit ht₀ hm

/-- **A regular path among the points of a diagram, away from the marked points, runs along one
of its curves.** -/
theorem exists_lift (hm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.marked) :
    ∃ i, ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧
      (StrictMonoOn v (Icc 0 1) ∨ StrictAntiOn v (Icc 0 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ innerDomain (D.isArc i) ∧ D.curve i (v t) = γ t := by
  -- the times up to which there is a continuous lift
  set C : Set ℝ := {T | T ∈ Icc (0 : ℝ) 1 ∧ ∃ i, ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, v t ∈ innerDomain (D.isArc i) ∧ D.curve i (v t) = γ t} with hC
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hC0 : (0 : ℝ) ∈ C := by
    obtain ⟨i, N, hN, v, -, hv, -⟩ := exists_local_lift hγ h0 hmem (hm 0 h0)
    refine ⟨h0, i, v, by simp [Icc_self], fun t ht => ?_⟩
    obtain rfl : t = 0 := by simpa using ht
    exact hv 0 (mem_of_mem_nhdsWithin h0 hN)
  have hbdd : BddAbove C := ⟨1, fun T hT => hT.1.2⟩
  set T := sSup C
  have hT : T ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hbdd hC0, csSup_le ⟨0, hC0⟩ fun x hx => hx.1.2⟩
  obtain ⟨i', N, hN, v', hv'c, hv', huniq⟩ := exists_local_lift hγ hT hmem (hm T hT)
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 hN
  -- a lift beyond the supremum, unless that is one
  set b := min (T + δ / 2) 1 with hb
  have hTb : T ≤ b := le_min (by linarith) hT.2
  have hbC : b ∈ C := by
    obtain ⟨a, ⟨ha, i, v, hvc, hv⟩, haT⟩ : ∃ a ∈ C, T - δ / 2 < a :=
      exists_lt_of_lt_csSup ⟨0, hC0⟩ (by linarith)
    have haT' : a ≤ T := le_csSup hbdd ⟨ha, i, v, hvc, hv⟩
    have hsub : ∀ {c}, T - δ / 2 < c → Icc c b ∩ Icc 0 1 ⊆ N := fun {c} hc t ht => hδN
      ⟨by rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1.1, ht.1.2, min_le_left (T + δ / 2) 1], ht.2⟩
    refine ⟨⟨hT.1.trans hTb, min_le_right _ _⟩, ?_⟩
    rcases eq_or_lt_of_le hT.1 with hT0 | hT0
    · refine ⟨i', v', hv'c.mono fun t ht => hsub (c := 0) (by linarith)
        ⟨ht, ht.1, ht.2.trans (min_le_right _ _)⟩, fun t ht => hv' t (hsub (c := 0) (by linarith)
          ⟨ht, ht.1, ht.2.trans (min_le_right _ _)⟩)⟩
    -- glue at a time before the supremum
    obtain ⟨c, hcd, hca, hcT⟩ : ∃ c, T - δ / 2 < c ∧ c ∈ Icc 0 a ∧ c ≠ T := by
      rcases haT'.eq_or_lt with h | h
      · exact ⟨max (T - δ / 4) 0, by linarith [le_max_left (T - δ / 4) 0],
          ⟨le_max_right _ _, by rw [h]; exact max_le (by linarith) hT.1⟩,
          (max_lt (by linarith) hT0).ne⟩
      · exact ⟨a, haT, ⟨ha.1, le_rfl⟩, h.ne⟩
    have hcb : c ≤ b := hca.2.trans (haT'.trans hTb)
    have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hca.1, hca.2.trans ha.2⟩
    obtain ⟨rfl, z, hz, hzc⟩ := huniq c (hsub hcd ⟨⟨le_rfl, hcb⟩, hcI⟩) hcT i (v c)
      (innerDomain_subset _ (hv c hca).1) (hv c hca).2
    have hsub' : Icc c b ⊆ N := fun t ht =>
      hsub hcd ⟨ht, hca.1.trans ht.1, ht.2.trans (min_le_right _ _)⟩
    refine ⟨i, fun t => if t ≤ c then v t else v' t - z, ?_, fun t ht => ?_⟩
    · rw [← Icc_union_Icc_eq_Icc hca.1 hcb]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (hvc.mono (Icc_subset_Icc le_rfl hca.2)).congr fun t ht => if_pos ht.2
      · refine ((hv'c.mono hsub').sub (continuousOn_const (c := (z : ℝ)))).congr fun t ht => ?_
        show (if t ≤ c then v t else v' t - z) = v' t - z
        rcases ht.1.eq_or_lt with rfl | h
        · rw [if_pos le_rfl]; linarith
        · exact if_neg h.not_ge
    · simp only
      by_cases h : t ≤ c
      · rw [if_pos h]; exact hv t ⟨ht.1, h.trans hca.2⟩
      · obtain ⟨h1, h2⟩ := hv' t (hsub' ⟨(not_le.1 h).le, ht.2⟩)
        have hz' : D.isArc i = true → (-z) = 0 := fun hA => by simp [hz hA]
        simp only [if_neg h]
        refine ⟨?_, by rw [sub_eq_add_neg, ← Int.cast_neg, D.isTransverse.apply_add_int hz', h2]⟩
        cases hA : D.isArc i
        · trivial
        · rw [hA] at h1
          simpa [hz hA] using h1
  have hb1 : b = 1 := by
    by_contra h
    have h1 : b ≤ T := le_csSup hbdd hbC
    rw [hb, min_eq_left (le_of_not_ge fun h' => h (min_eq_right h'))] at h1
    linarith
  obtain ⟨-, i, v, hvc, hv⟩ := hb1 ▸ hbC
  refine ⟨i, v, hvc, ?_, hv⟩
  choose! ρ hρ hd using fun t (ht : t ∈ Icc (0 : ℝ) 1) => hasDerivWithinAt_lift hγ ht (hvc t ht)
    (hv t ht).1 (eventually_mem_nhdsWithin.mono fun s hs => (hv s hs).2)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 1)
      (fun t ht => (hd t ht).1) (m := 0) (fun t ht => hρ t ht) with h | h
  · exact .inr (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1) hvc (fun t ht => ((hd t
      (interior_subset ht)).1).mono interior_subset) fun t ht => h t (interior_subset ht))
  · exact .inl (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hvc (fun t ht => ((hd t
      (interior_subset ht)).1).mono interior_subset) fun t ht => h t (interior_subset ht))

omit hmem

/-- Two lifts of one path are on one curve and differ by a period. -/
theorem lift_unique {i j : Fin D.numCurves} {v w : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1))
    (hvl : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ innerDomain (D.isArc i) ∧ D.curve i (v t) = γ t)
    (hwl : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ innerDomain (D.isArc j) ∧ D.curve j (w t) = γ t) :
    i = j ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ ∀ t ∈ Icc (0 : ℝ) 1, w t = v t + z := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1,
      i = j ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ w t = v t + z := fun t ht => by
    obtain ⟨ρ, hρ, -, h1⟩ := hasDerivWithinAt_lift hγ ht (hv t ht) (hvl t ht).1
      (eventually_mem_nhdsWithin.mono fun s hs => (hvl s hs).2)
    obtain ⟨σ, -, -, h2⟩ := hasDerivWithinAt_lift hγ ht (hw t ht) (hwl t ht).1
      (eventually_mem_nhdsWithin.mono fun s hs => (hwl s hs).2)
    refine D.samePlace_of_velocity (hvl t ht).1 (hwl t ht).1
      ((hvl t ht).2.trans (hwl t ht).2.symm) (r := ρ⁻¹ * σ) ?_
    rw [mul_smul, ← h2, h1, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hij, z, hz, e⟩ := key 0 h0
  refine ⟨hij, z, hz, fun t ht => ?_⟩
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    ⟨Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology⟩
  have hc := isPreconnected_Icc.constant_of_mapsTo hd (hw.sub hv)
    (fun s hs => by obtain ⟨-, y, -, hy⟩ := key s hs; exact ⟨y, by simp [hy]⟩) ht h0
  simp only [Pi.sub_apply] at hc
  linarith

end Canon.MarkedSurface.CurveDiagram

end
