import Canon.Lemmas.TangleGeneral.PairCrossing
import Canon.TangleGeneral.Generation.Proofs.Pair.Form

/-!
# The centre of a form of a pair

Two pair arcs with the same marked family have the same centre, the point at time `0`.  Inside the
boxes the two curves of a member differ by a change of time; the speeds are constant and the marks
positive, so the change is affine and increasing, and it keeps the time of the least slope.

## Main definitions

* `TangleGeneral.Generation.PairArc.boxTimes`: the times at which a curve is inside the box.

## Main results

* `TangleGeneral.Generation.PairArc.IsFormOf.exists_hasDerivAt_time`: the change of time.
* `TangleGeneral.Generation.PairArc.IsFormOf.exists_scale`: two forms differ by a scale of time.
* `TangleGeneral.Generation.PairArc.IsFormOf.path_zero_eq`, `cell_eq`: the centre and the cell
  are unique.
-/

open Set Filter HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral

namespace Generation

namespace PairArc

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {A A' : PairArc k l} {σ : MarkedSimplex kk l}
  {c c' : ∀ i, Fin (kk i)}

/-- The times at which the curve is inside the box. -/
def boxTimes (A : PairArc k l) (σ : MarkedSimplex kk l) (s : ExtSimplex l) : Set ℝ :=
  {v | v ∈ A.times s ∧ (A.path (v, s.1), s) ∈ boxFamily σ.I}

namespace IsFormOf

variable (hA : A.IsFormOf σ c) (s : ExtSimplex l)
include hA

omit hA in
/-- The gap of the form lies strictly inside the outer levels in each direction. -/
theorem gap_mem (i : Fin (k + 1)) {y : ℝ}
    (hy : y ∈ Ioo ((σ.I i).b (c i).castSucc s) ((σ.I i).a (c i).succ s)) :
    y ∈ Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last (kk i)) s) :=
  ⟨((σ.I i).lt 0 s).trans_le (((σ.I i).b_mono 0 _ (Fin.zero_le _) s).trans hy.1.le),
    hy.2.trans_le ((((σ.I i).lt _ s).le).trans ((σ.I i).b_mono _ _ (Fin.le_last _) s))⟩

/-- Only the height decides whether a point of the curve is inside the box. -/
theorem mem_boxTimes_iff {v : ℝ} :
    v ∈ A.boxTimes σ s ↔ v ∈ A.times s ∧ A.height s v ∈
      Ioo ((σ.I (Fin.last k)).a 0 s) ((σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) :=
  ⟨fun h ↦ ⟨h.1, h.2 (Fin.last k)⟩, fun h ↦ ⟨h.1, Fin.lastCases h.2 fun i ↦
    gap_mem (c := c) s i.castSucc (hA.cell s v h.1 i)⟩⟩

/-- The time `0` is inside the box. -/
theorem zero_mem_boxTimes : (0 : ℝ) ∈ A.boxTimes σ s :=
  (hA.mem_boxTimes_iff s).2 ⟨A.zero_mem s, gap_mem (c := c) s _
    ⟨(hA.profile s).above 0 (A.zero_mem s) le_rfl, (hA.profile s).below 0 (A.zero_mem s) le_rfl⟩⟩

/-- The times inside the box form an open set. -/
theorem isOpen_boxTimes : IsOpen (A.boxTimes σ s) := by
  convert (hA.profile s).smooth.continuousOn.isOpen_inter_preimage (A.isOpen_times s)
    (isOpen_Ioo (a := (σ.I (Fin.last k)).a 0 s)
      (b := (σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s)) using 1
  exact Set.ext fun v ↦ hA.mem_boxTimes_iff s

/-- The times inside the box form an interval. -/
theorem ordConnected_boxTimes : (A.boxTimes σ s).OrdConnected := by
  refine ⟨fun u hu w hw v hv ↦ ?_⟩
  rw [hA.mem_boxTimes_iff] at hu hw ⊢
  have hvt : v ∈ A.times s := (A.ordConnected s).out hu.1 hw.1 hv
  refine ⟨hvt, ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩⟩
  · rcases hv.1.eq_or_lt with rfl | huv
    · exact hle.not_gt hu.2.1
    · have := ((hA.profile s).lt_iff_lt_of_le (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s)
        hvt (hle.trans (((σ.I (Fin.last k)).lt 0 s).le.trans
          ((σ.I (Fin.last k)).b_mono 0 _ (Fin.zero_le _) s))) hu.1).2 huv
      linarith [hu.2.1]
  · rcases hv.2.eq_or_lt with rfl | hvw
    · exact hge.not_gt hw.2.2
    · have := ((hA.profile s).lt_iff_lt_of_ge (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s)
        hvt ((((σ.I (Fin.last k)).lt _ s).le.trans
          ((σ.I (Fin.last k)).b_mono _ _ (Fin.le_last _) s)).trans hge) hw.1).2 hvw
      linarith [hw.2.2]

/-- The curve is in the family at the times inside the box. -/
theorem mem_of_mem_boxTimes {v : ℝ} (hv : v ∈ A.boxTimes σ s) :
    ((0, A.path (v, s.1), s) : Total 0 (k + 1) l) ∈ σ.M :=
  (hA.carrier _).2 ⟨hv.2, v, hv.1, rfl⟩

section Sub

variable {kk' : Fin (k + 1) → ℕ} {σ' : MarkedSimplex kk' l} {d : ∀ i, Fin (kk' i)}
  (hA' : A'.IsFormOf σ' d)
  (hsub : ∀ x (hx : x ∈ σ'.M), ∃ hx' : x ∈ σ.M, σ'.markAt hx = σ.markAt hx')
include hA' hsub

/-- Inside the smaller box each point of the second curve is one of the first. -/
theorem exists_boxTimes_path_eq {u : ℝ} (hu : u ∈ A'.boxTimes σ' s) :
    ∃ v ∈ A.boxTimes σ s, A.path (v, s.1) = A'.path (u, s.1) := by
  obtain ⟨hb, v, hv, e⟩ := (hA.carrier _).1 (hsub _ (hA'.mem_of_mem_boxTimes s hu)).1
  exact ⟨v, ⟨hv, e.symm ▸ hb⟩, e⟩

/-- **The change of time** between two forms of a family has a constant positive derivative. -/
theorem exists_hasDerivAt_time :
    ∃ φ : ℝ → ℝ, ∃ a, 0 < a ∧ ∀ u ∈ A'.boxTimes σ' s,
      φ u ∈ A.boxTimes σ s ∧ A.path (φ u, s.1) = A'.path (u, s.1) ∧ HasDerivAt φ a u := by
  obtain ⟨ξ, hξ⟩ := A.forward s
  set T := A.boxTimes σ s
  set g : ℝ → ℝ := fun v ↦ ξ ⬝ᵥ fun i ↦ A.path (v, s.1) i.castSucc
  set g' : ℝ → ℝ := fun u ↦ ξ ⬝ᵥ fun i ↦ A'.path (u, s.1) i.castSucc
  have hd : ∀ v ∈ A.times s,
      HasDerivAt g (ξ ⬝ᵥ fun i : Fin k ↦ A.velocity s v i.castSucc) v :=
    fun v hv ↦ HasDerivAt.fun_sum fun i _ ↦ (A.hasDerivAt_path hv i.castSucc).const_mul (ξ i)
  have hd' : ∀ u ∈ A'.times s,
      HasDerivAt g' (ξ ⬝ᵥ fun i : Fin k ↦ A'.velocity s u i.castSucc) u :=
    fun u hu ↦ HasDerivAt.fun_sum fun i _ ↦ (A'.hasDerivAt_path hu i.castSucc).const_mul (ξ i)
  have hpos : ∀ v ∈ A.times s, 0 < ξ ⬝ᵥ fun i : Fin k ↦ A.velocity s v i.castSucc :=
    fun v hv ↦ (hξ v hv).trans_eq (congrArg (ξ ⬝ᵥ ·) (funext fun i ↦
      (A.hasDerivAt_path hv i.castSucc).deriv))
  have hmono : StrictMonoOn g T := by
    refine (strictMonoOn_of_deriv_pos (A.ordConnected s).convex
      (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_).mono fun v hv ↦ hv.1
    exact ((hpos v (interior_subset hv)).trans_eq (hd v (interior_subset hv)).deriv.symm)
  let G := Function.invFunOn g T
  let φ : ℝ → ℝ := G ∘ g'
  have hφ : ∀ u ∈ A'.boxTimes σ' s, φ u ∈ T ∧ A.path (φ u, s.1) = A'.path (u, s.1) := fun u hu ↦ by
    obtain ⟨v, hv, e⟩ := hA.exists_boxTimes_path_eq s hA' hsub hu
    have hv' : g v = g' u := congrArg (fun p : Fin (k + 1) → ℝ ↦ ξ ⬝ᵥ fun i ↦ p i.castSucc) e
    have : G (g' u) = v :=
      hmono.injOn (Function.invFunOn_mem ⟨v, hv, hv'⟩) hv
        ((Function.invFunOn_eq ⟨v, hv, hv'⟩).trans hv'.symm)
    exact ⟨(this ▸ hv : G (g' u) ∈ T), (show A.path (G (g' u), s.1) = _ from this.symm ▸ e)⟩
  have hG : ∀ v ∈ T, ∀ ε > 0, ∀ᶠ y in 𝓝 (g v), |G y - v| < ε ∧ g (G y) = y := fun v hv ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hA.isOpen_boxTimes s) v hv
    obtain ⟨r, hr, hrδ, hrε⟩ : ∃ r, 0 < r ∧ r < δ ∧ r < ε :=
      ⟨min (δ / 2) (ε / 2), lt_min (half_pos hδ) (half_pos hε),
        (min_le_left _ _).trans_lt (half_lt_self hδ), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
    have hsub : Icc (v - r) (v + r) ⊆ T := fun z hz ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans_lt hrδ)
    filter_upwards [Ioo_mem_nhds
      (hmono (hsub (left_mem_Icc.2 (show v - r ≤ v + r by linarith))) hv (by linarith))
      (hmono hv (hsub (right_mem_Icc.2 (show v - r ≤ v + r by linarith))) (by linarith))] with y hy
    obtain ⟨z, hz, hzy⟩ := intermediate_value_Ioo (show v - r ≤ v + r by linarith)
      (fun z hz ↦ (hd z (hsub hz).1).continuousAt.continuousWithinAt) hy
    have hz' := hsub (Ioo_subset_Icc_self hz)
    have hGz : G y = z := hmono.injOn (Function.invFunOn_mem ⟨z, hz', hzy⟩) hz'
      ((Function.invFunOn_eq ⟨z, hz', hzy⟩).trans hzy.symm)
    rw [hGz]
    exact ⟨(abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩ : |z - v| < r).trans hrε, hzy⟩
  set S : ℝ := ∑ i : Fin k, A.velocity s 0 i.castSucc ^ 2
  set S' : ℝ := ∑ i : Fin k, A'.velocity s 0 i.castSucc ^ 2
  have hS : ∀ (B : PairArc k l), ∀ v ∈ B.times s,
      ∑ i : Fin k, B.velocity s v i.castSucc ^ 2 = ∑ i : Fin k, B.velocity s 0 i.castSucc ^ 2 :=
    fun B v hv ↦ by
      refine Eq.trans ?_ ((B.speed s v hv).trans ?_) <;>
        refine Finset.sum_congr rfl fun i _ ↦ ?_
      · rw [(B.hasDerivAt_path hv i.castSucc).deriv]
      · rw [(B.hasDerivAt_path (B.zero_mem s) i.castSucc).deriv]
  have hS0 : 0 < S := by
    refine (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne fun h ↦ (hpos 0 (A.zero_mem s)).ne ?_
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    exact mul_eq_zero_of_right _ (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h.symm i hi))
  have hS' : 0 < S' := by
    obtain ⟨η, hη⟩ := A'.forward s
    refine (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne fun h ↦
      (hη 0 (A'.zero_mem s)).ne ?_
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    refine mul_eq_zero_of_right _ ((A'.hasDerivAt_path (A'.zero_mem s) i.castSucc).deriv.trans ?_)
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h.symm i hi)
  refine ⟨φ, √(S' / S), Real.sqrt_pos.2 (div_pos hS' hS0), fun u hu ↦
    ⟨(hφ u hu).1, (hφ u hu).2, ?_⟩⟩
  obtain ⟨hv, e⟩ := hφ u hu
  have hgv : g (φ u) = g' u :=
    congrArg (fun p : Fin (k + 1) → ℝ ↦ ξ ⬝ᵥ fun i ↦ p i.castSucc) e
  have hGc : ContinuousAt G (g (φ u)) := by
    have hGv : G (g (φ u)) = φ u := hmono.injOn (Function.invFunOn_mem ⟨φ u, hv, rfl⟩) hv
      (Function.invFunOn_eq ⟨φ u, hv, rfl⟩)
    refine Metric.tendsto_nhds.2 fun ε hε ↦ (hG _ hv ε hε).mono fun y hy ↦ ?_
    rw [hGv, Real.dist_eq]
    exact hy.1
  have hGd := HasDerivAt.of_local_left_inverse hGc
    (by rw [show G (g (φ u)) = φ u from congrArg G hgv]; exact hd _ hv.1) (hpos _ hv.1).ne'
    ((hG _ hv 1 one_pos).mono fun y hy ↦ hy.2)
  rw [hgv] at hGd
  have hφd := hGd.comp u (hd' u hu.1)
  set b := (ξ ⬝ᵥ fun i : Fin k ↦ A.velocity s (φ u) i.castSucc)⁻¹ *
    (ξ ⬝ᵥ fun i : Fin k ↦ A'.velocity s u i.castSucc)
  have hvel : A'.velocity s u = b • A.velocity s (φ u) := by
    funext i
    have h1 := (A.hasDerivAt_path hv.1 i).comp u hφd
    have h2 : HasDerivAt (fun z ↦ A'.path (z, s.1) i) (A.velocity s (φ u) i * b) u :=
      h1.congr_of_eventuallyEq (eventually_of_mem ((hA'.isOpen_boxTimes s).mem_nhds hu)
        fun z hz ↦ (congrFun (hφ z hz).2 i).symm)
    rw [← (A'.hasDerivAt_path hu.1 i).unique h2 |>.symm, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hm : ((0, A.path (φ u, s.1), s) : Total 0 (k + 1) l) ∈ σ.M := hA.mem_of_mem_boxTimes s hv
  have hb : 0 < b := by
    have h₁ := hA.mark s (φ u) hv.1 hm
    have h₂ := hA'.mark s u hu.1 (hA'.mem_of_mem_boxTimes s hu)
    rw [(hsub _ (hA'.mem_of_mem_boxTimes s hu)).2, hvel, dotProduct_smul, smul_eq_mul] at h₂
    refine pos_of_mul_pos_left h₂ ?_
    exact (h₁.trans_eq (by congr 2; simp only [e])).le
  have hsq : S' = b ^ 2 * S := by
    change (∑ i : Fin k, A'.velocity s 0 i.castSucc ^ 2) = _
    rw [← hS A' u hu.1, hvel, show S = _ from (hS A (φ u) hv.1).symm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hsq, mul_div_assoc, div_self hS0.ne', mul_one, Real.sqrt_sq hb.le]
  exact hφd

/-- **A form of a family and one of a part of it differ by a positive scale of time.** -/
theorem exists_scale_of_subset : ∃ a, 0 < a ∧ ∀ u ∈ A'.boxTimes σ' s,
    a * u ∈ A.boxTimes σ s ∧ A.path (a * u, s.1) = A'.path (u, s.1) := by
  obtain ⟨φ, a, ha, hφ⟩ := hA.exists_hasDerivAt_time s hA' hsub
  have h0 := hA'.zero_mem_boxTimes s
  have hslope : ∀ u ∈ A'.boxTimes σ' s, deriv (A'.height s) u = deriv (A.height s) (φ u) * a :=
    fun u hu ↦ ((hasDerivAt_deriv_of_mem (A.isOpen_times s) (hA.profile s).smooth
      (hφ u hu).1.1).comp u (hφ u hu).2.2 |>.congr_of_eventuallyEq
        (eventually_of_mem ((hA'.isOpen_boxTimes s).mem_nhds hu) fun z hz ↦
          (congrFun (hφ z hz).2.1 (Fin.last k)).symm)).deriv
  have hmono : StrictMonoOn φ (A'.boxTimes σ' s) :=
    strictMonoOn_of_deriv_pos (hA'.ordConnected_boxTimes s).convex
      (fun v hv ↦ (hφ v hv).2.2.continuousAt.continuousWithinAt) fun v hv ↦ by
        rwa [(hφ v (interior_subset hv)).2.2.deriv]
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ A'.boxTimes σ' s :=
    (hA'.isOpen_boxTimes s).mem_nhds h0
  have hp := hA.profile s
  have hlt : ∀ u ∈ A'.boxTimes σ' s, u ≠ 0 →
      deriv (A.height s) (φ 0) < deriv (A.height s) (φ u) := fun u hu hne ↦ by
    have h := (hA'.profile s).deriv_zero_lt (A'.isOpen_times s) (A'.ordConnected s)
      (A'.zero_mem s) hu.1 hne
    rw [hslope 0 h0, hslope u hu] at h
    exact lt_of_mul_lt_mul_right h ha.le
  have hc : ∀ᶠ u in 𝓝 (0 : ℝ), φ 0 ≠ 0 → 0 < φ u * φ 0 := by
    by_cases h : φ 0 = 0
    · exact Eventually.of_forall fun u h' ↦ absurd h h'
    · filter_upwards [((hφ 0 h0).2.2.continuousAt.mul continuousAt_const).eventually_const_lt
        (mul_self_pos.2 h)] with u hu _ using hu
  have h00 : φ 0 = 0 := by
    by_contra hne
    rcases Ne.lt_or_gt hne with hneg | hposi
    · obtain ⟨u, ⟨hu, hu'⟩, hu0⟩ := (((hnear.and hc).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hu0' : (0 : ℝ) < u := hu0
      have hφu : φ u < 0 := by nlinarith [hu' hne]
      have := hp.strictAntiOn_deriv (A.isOpen_times s) (A.ordConnected s)
        ⟨(hφ 0 h0).1.1, hneg.le⟩ ⟨(hφ u hu).1.1, hφu.le⟩ (hmono h0 hu hu0')
      linarith [hlt u hu hu0'.ne']
    · obtain ⟨u, ⟨hu, hu'⟩, hu0⟩ := (((hnear.and hc).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      have hu0' : u < (0 : ℝ) := hu0
      have hφu : 0 < φ u := by nlinarith [hu' hne]
      have := hp.strictMonoOn_deriv (A.isOpen_times s) (A.ordConnected s)
        ⟨(hφ u hu).1.1, hφu.le⟩ ⟨(hφ 0 h0).1.1, hposi.le⟩ (hmono hu h0 hu0')
      linarith [hlt u hu hu0'.ne]
  refine ⟨a, ha, fun u hu ↦ ?_⟩
  have hlin : φ u = a * u :=
    (hA'.isOpen_boxTimes s).eqOn_of_deriv_eq (hA'.ordConnected_boxTimes s).isPreconnected
      (fun v hv ↦ (hφ v hv).2.2.differentiableAt.differentiableWithinAt)
      (differentiableOn_id.const_mul a)
      (fun v hv ↦ by rw [(hφ v hv).2.2.deriv]; simp) h0
      (h00.trans (mul_zero a).symm) hu
  exact hlin ▸ ⟨(hφ u hu).1, (hφ u hu).2.1⟩

/-- **The centre of a form is that of a form of a part.** -/
theorem path_zero_eq_of_subset : A.path (0, s.1) = A'.path (0, s.1) := by
  obtain ⟨a, -, ha⟩ := hA.exists_scale_of_subset s hA' hsub
  simpa using (ha 0 (hA'.zero_mem_boxTimes s)).2

end Sub

variable (hA' : A'.IsFormOf σ c')
include hA'

/-- **Two forms of a family differ by a positive scale of time.** -/
theorem exists_scale : ∃ a, 0 < a ∧ ∀ u ∈ A'.boxTimes σ s,
    a * u ∈ A.boxTimes σ s ∧ A.path (a * u, s.1) = A'.path (u, s.1) :=
  hA.exists_scale_of_subset s hA' fun _ hx ↦ ⟨hx, rfl⟩

/-- **The centre of a form is unique.** -/
theorem path_zero_eq : A.path (0, s.1) = A'.path (0, s.1) :=
  hA.path_zero_eq_of_subset s hA' fun _ hx ↦ ⟨hx, rfl⟩

omit s in
/-- **The cell of a form is unique.** -/
theorem cell_eq : c = c' := by
  let s : ExtSimplex l := ExtSimplex.vertex 0
  have hgap : ∀ i {K : ℕ} (I : IntSimplex K l) (d d' : Fin K),
      A.path (0, s.1) i ∈ Ioo (I.b d.castSucc s) (I.a d.succ s) →
      A.path (0, s.1) i ∈ Ioo (I.b d'.castSucc s) (I.a d'.succ s) → d = d' := by
    intro i K I d d' h h'
    by_contra hne
    rcases Ne.lt_or_gt hne with hlt | hlt
    · have := (I.lt d.succ s).trans_le (I.b_mono d.succ d'.castSucc
        (Fin.succ_le_castSucc_iff.2 hlt) s)
      linarith [h.2, h'.1]
    · have := (I.lt d'.succ s).trans_le
        (I.b_mono d'.succ d.castSucc (Fin.succ_le_castSucc_iff.2 hlt) s)
      linarith [h'.2, h.1]
  have e := hA.path_zero_eq s hA'
  funext i
  induction i using Fin.lastCases with
  | last =>
    exact hgap _ (σ.I (Fin.last k)) _ _
      ⟨(hA.profile s).above 0 (A.zero_mem s) le_rfl, (hA.profile s).below 0 (A.zero_mem s) le_rfl⟩
      (congrFun e (Fin.last k) ▸ ⟨(hA'.profile s).above 0 (A'.zero_mem s) le_rfl,
        (hA'.profile s).below 0 (A'.zero_mem s) le_rfl⟩)
  | cast i =>
    exact hgap _ (σ.I i.castSucc) _ _ (hA.cell s 0 (A.zero_mem s) i)
      (congrFun e i.castSucc ▸ hA'.cell s 0 (A'.zero_mem s) i)

end IsFormOf

end PairArc

end Generation

end TangleGeneral
