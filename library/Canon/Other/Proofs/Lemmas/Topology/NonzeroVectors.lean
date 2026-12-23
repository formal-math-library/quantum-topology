import Canon.Other.Proofs.Lemmas.Topology.BundleTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Path

/-!
# Homotopy lifting to the nonzero vectors of a vector bundle

A homotopy of maps from the interval to the base lifts to the nonzero vectors, from any given
lift of its start, and stands still where the homotopy does. So the nonzero vectors over a path
connected base are path connected when the fibres minus zero are, every loop of the base lifts to
a loop of nonzero vectors, and a loop of vectors over a null-homotopic loop can be deformed into
one fibre.
-/

noncomputable section

open Bundle Set Filter
open scoped Topology unitInterval

namespace Canon

variable {B : Type*} [TopologicalSpace B] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]
  [VectorBundle ℝ V E]

variable [T2Space B] [LocallyCompactSpace B] [FiniteDimensional ℝ V]

/-- Homotopy lifting to the nonzero vectors: from any lift of the start, standing still where the
homotopy does. -/
theorem exists_lift_nonzero (H : C(I × I, B)) (L₀ : C(I, {p : TotalSpace V E // p.2 ≠ 0}))
    (h₀ : ∀ t, (L₀ t).1.proj = H (0, t)) :
    ∃ L : C(I × I, {p : TotalSpace V E // p.2 ≠ 0}), (∀ q, (L q).1.proj = H q) ∧
      (∀ t, L (0, t) = L₀ t) ∧ ∀ t, (∀ s, H (s, t) = H (0, t)) → ∀ s, L (s, t) = L₀ t := by
  set K := range H with hKdef
  obtain ⟨T, hT, hid, hne⟩ := exists_transport (V := V) (E := E) (isCompact_range H.continuous)
  choose U hUne hU hUx using fun z : I × I => eventually_nhds_iff.1 (hne (H z) (mem_range_self z))
  have hnhds : ∀ z : I × I, ∃ W : Set (I × I), IsOpen W ∧ z ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, (H a, H b) ∈ U z := fun z => by
    obtain ⟨P, Q, hP, hQ, hzP, hzQ, hPQ⟩ := isOpen_prod_iff.1 (hU z) _ _ (hUx z)
    exact ⟨H ⁻¹' (P ∩ Q), (hP.inter hQ).preimage H.continuous, ⟨hzP, hzQ⟩,
      fun a ha b hb => hPQ ⟨ha.1, hb.2⟩⟩
  choose W hW hzW hWU using hnhds
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (I × I)))
    isCompact_univ hW (fun z _ => mem_iUnion.2 ⟨z, hzW z⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let S : TotalSpace V E × B → TotalSpace V E := fun p => ⟨p.2, T p⟩
  have hSid : ∀ (w : TotalSpace V E) (x : B), w.proj = x → x ∈ K → S (w, x) = w := by
    rintro ⟨y, w⟩ x rfl hx
    exact congrArg (TotalSpace.mk y) (hid ⟨y, w⟩ hx)
  have hnear : ∀ (a b : I × I) (w : TotalSpace V E), dist b a < δ → w.proj = H a → w.2 ≠ 0 →
      (S (w, H b)).2 ≠ 0 := by
    rintro a b ⟨y, w⟩ hab rfl hw
    obtain ⟨z, hz⟩ := hball a trivial
    exact hUne z _ (hWU z a (hz (Metric.mem_ball_self hδ)) b (hz hab)) w hw
  set d : ℝ := 1 / ((n : ℝ) + 1) with hd
  have hd0 : 0 < d := by positivity
  let clamp : ℝ → I := projIcc 0 1 zero_le_one
  let Hk : ℕ → I × I → B := fun k q => H (clamp (min (q.1 : ℝ) (k * d)), q.2)
  suffices h : ∀ k : ℕ, ∃ L : C(I × I, {p : TotalSpace V E // p.2 ≠ 0}),
      (∀ q, (L q).1.proj = Hk k q) ∧ (∀ t, L (0, t) = L₀ t) ∧
        ∀ t, (∀ s, H (s, t) = H (0, t)) → ∀ s, L (s, t) = L₀ t by
    obtain ⟨L, hL, hL0, hLs⟩ := h (n + 1)
    refine ⟨L, fun q => (hL q).trans ?_, hL0, hLs⟩
    have e : ((n + 1 : ℕ) : ℝ) * d = 1 := by rw [hd]; push_cast; field_simp
    simp only [Hk, clamp, e, min_eq_left q.1.2.2, projIcc_val]
  intro k
  induction k with
  | zero =>
    refine ⟨L₀.comp ⟨Prod.snd, continuous_snd⟩, fun q => (h₀ q.2).trans ?_, fun _ => rfl,
      fun t _ _ => rfl⟩
    simp [Hk, clamp, min_eq_right q.1.2.1]
  | succ k ih =>
    obtain ⟨L, hL, hL0, hLs⟩ := ih
    let a : I := clamp (k * d)
    let step : I × I → TotalSpace V E := fun q => S ((L (a, q.2)).1, Hk (k + 1) q)
    let f : I × I → TotalSpace V E := fun q =>
      if (q.1 : ℝ) ≤ k * d then (L q).1 else step q
    have hle : (k : ℝ) * d ≤ ((k + 1 : ℕ) : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by simp) hd0.le
    have hHk : ∀ j, Continuous (Hk j) := fun j => H.continuous.comp
      ((continuous_projIcc.comp (Continuous.min (continuous_subtype_val.comp continuous_fst)
        continuous_const)).prodMk continuous_snd)
    have hstep : Continuous step := hT.comp
      (((continuous_subtype_val.comp L.continuous).comp
        (continuous_const.prodMk continuous_snd)).prodMk (hHk (k + 1)))
    have hLa : ∀ t, (L (a, t)).1.proj = H (a, t) := fun t => by
      refine (hL _).trans ?_
      rcases le_or_gt ((k : ℝ) * d) 1 with hk | hk
      · simp [Hk, a, clamp, projIcc_of_mem zero_le_one (show (k : ℝ) * d ∈ Icc (0 : ℝ) 1 from
          ⟨by positivity, hk⟩), min_self]
      · simp [Hk, a, clamp, projIcc_of_right_le zero_le_one hk.le,
          min_eq_left hk.le]
    have hsame : ∀ q : I × I, Hk (k + 1) q = H (a, q.2) → step q = (L (a, q.2)).1 := fun q e => by
      simp only [step, e]
      exact hSid _ _ (hLa q.2) (mem_range_self _)
    have hseam : ∀ q : I × I, (q.1 : ℝ) = k * d → (L q).1 = step q := fun q hq => by
      have e : q.1 = a := by simp only [a, clamp, ← hq, projIcc_val]
      rw [hsame q (by simp only [Hk, clamp, a, hq, min_eq_left hle]), ← e]
    have hf : Continuous f := continuous_if_le (continuous_subtype_val.comp continuous_fst)
      continuous_const (continuous_subtype_val.comp L.continuous).continuousOn
      hstep.continuousOn hseam
    have hf0 : ∀ q, (f q).2 ≠ 0 := fun q => by
      by_cases hq : (q.1 : ℝ) ≤ k * d
      · have e : f q = (L q).1 := if_pos hq
        rw [e]
        exact (L q).2
      have e : f q = step q := if_neg hq
      rw [e]
      refine hnear _ _ _ ?_ (hLa q.2) (L _).2
      push Not at hq
      have h1 : (k : ℝ) * d ≤ 1 := hq.le.trans q.1.2.2
      have h2 : (k : ℝ) * d ≤ min (q.1 : ℝ) ((k + 1 : ℕ) * d) := le_min hq.le hle
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      simp only [a, clamp]
      rw [projIcc_of_mem zero_le_one (show (k : ℝ) * d ∈ Icc (0 : ℝ) 1 from ⟨by positivity, h1⟩),
        projIcc_of_mem zero_le_one (show min (q.1 : ℝ) ((k + 1 : ℕ) * d) ∈ Icc (0 : ℝ) 1 from
          ⟨le_min q.1.2.1 (by positivity), (min_le_left _ _).trans q.1.2.2⟩)]
      rw [abs_of_nonneg (sub_nonneg.2 h2)]
      have h3 := min_le_right (q.1 : ℝ) ((k + 1 : ℕ) * d)
      push_cast at h3 ⊢
      linarith
    refine ⟨⟨fun q => ⟨f q, hf0 q⟩, hf.subtype_mk _⟩, fun q => ?_, fun t => Subtype.ext ?_,
      fun t ht s => Subtype.ext ?_⟩
    · show (f q).proj = _
      by_cases hq : (q.1 : ℝ) ≤ k * d
      · rw [show f q = (L q).1 from if_pos hq, hL]
        simp only [Hk, min_eq_left hq, min_eq_left (hq.trans hle)]
      · rw [show f q = step q from if_neg hq]
    · show f (0, t) = _
      rw [show f (0, t) = (L (0, t)).1 from if_pos (by simp only [Icc.coe_zero]; positivity), hL0]
    · show f (s, t) = _
      by_cases hs : (s : ℝ) ≤ k * d
      · rw [show f (s, t) = (L (s, t)).1 from if_pos hs, hLs t ht]
      · rw [show f (s, t) = step (s, t) from if_neg hs,
          hsame (s, t) (by simp only [Hk]; rw [ht, ht a]), hLs t ht a]

/-- Over a path connected base the nonzero vectors are path connected, if the fibres have
dimension at least two. -/
theorem pathConnectedSpace_nonzero [PathConnectedSpace B] (hV : 1 < Module.finrank ℝ V) :
    PathConnectedSpace {p : TotalSpace V E // p.2 ≠ 0} := by
  set e := fun x : B => trivializationAt V E x
  have hfib : ∀ p q : {p : TotalSpace V E // p.2 ≠ 0}, p.1.proj = q.1.proj → Joined p q := by
    rintro ⟨⟨x, v⟩, hv⟩ ⟨⟨y, w⟩, hw⟩ (rfl : x = y)
    have hx := mem_baseSet_trivializationAt V E x
    let φ := (e x).continuousLinearEquivAt ℝ x hx
    have hc := isPathConnected_compl_singleton_of_one_lt_rank (E := V)
      (Module.lt_rank_of_lt_finrank (n := 1) hV) 0
    have hmem : ∀ u : E x, u ≠ 0 → φ u ∈ ({0}ᶜ : Set V) := fun u hu h =>
      hu (φ.injective (h.trans (map_zero φ).symm))
    have hj := hc.joinedIn (φ v) (hmem v hv) (φ w) (hmem w hw)
    refine ⟨{ toFun := fun t => ⟨⟨x, φ.symm (hj.somePath t)⟩, fun h =>
                hj.somePath_mem t (φ.symm.injective (h.trans (map_zero φ.symm).symm))⟩
              continuous_toFun := Continuous.subtype_mk
                ((FiberBundle.totalSpaceMk_isInducing V E x).continuous.comp
                  (φ.symm.continuous.comp hj.somePath.continuous)) _
              source' := by simp
              target' := by simp }⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty B)
  have hne : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨⟨⟨⟨x₀, ((e x₀).continuousLinearEquivAt ℝ x₀
    (mem_baseSet_trivializationAt V E x₀)).symm v⟩, fun h => hv ?_⟩⟩, fun p q => ?_⟩
  · exact (((e x₀).continuousLinearEquivAt ℝ x₀
      (mem_baseSet_trivializationAt V E x₀)).symm.map_eq_zero_iff).1 h
  obtain ⟨γ⟩ := PathConnectedSpace.joined p.1.proj q.1.proj
  obtain ⟨L, hL, hL0, -⟩ := exists_lift_nonzero ⟨fun z : I × I => γ z.1, by fun_prop⟩
    (ContinuousMap.const I p) (fun t => γ.source.symm)
  have hj : Joined p (L (1, 0)) := ⟨⟨⟨fun s => L (s, 0), by fun_prop⟩, hL0 0, rfl⟩⟩
  exact hj.trans (hfib _ _ ((hL (1, 0)).trans γ.target))

/-- Every path of the base starting under a nonzero vector lifts. -/
theorem exists_lift_path {v : {p : TotalSpace V E // p.2 ≠ 0}} {y : B}
    (γ : Path v.1.proj y) :
    ∃ (w : {p : TotalSpace V E // p.2 ≠ 0}) (P : Path v w), w.1.proj = y ∧
      ∀ t, (P t).1.proj = γ t := by
  obtain ⟨L, hL, hL0, -⟩ := exists_lift_nonzero ⟨fun z : I × I => γ z.1, by fun_prop⟩
    (ContinuousMap.const I v) (fun t => γ.source.symm)
  exact ⟨L (1, 0), ⟨⟨fun s => L (s, 0), by fun_prop⟩, hL0 0, rfl⟩,
    (hL (1, 0)).trans γ.target, fun t => hL (t, 0)⟩

/-- A loop of vectors whose loop of feet is null-homotopic can be deformed into the fibre. -/
theorem exists_fibre_loop {v : {p : TotalSpace V E // p.2 ≠ 0}} (ℓ : Path v v)
    (h : ∃ F : C(I × I, B), (∀ t, F (0, t) = (ℓ t).1.proj) ∧ (∀ t, F (1, t) = v.1.proj) ∧
      (∀ s, F (s, 0) = v.1.proj) ∧ ∀ s, F (s, 1) = v.1.proj) :
    ∃ m : Path v v, (∀ t, (m t).1.proj = v.1.proj) ∧ ℓ.Homotopic m := by
  obtain ⟨F, h0, h1, hs0, hs1⟩ := h
  obtain ⟨L, hL, hL0, hLs⟩ := exists_lift_nonzero F ℓ.toContinuousMap fun t => (h0 t).symm
  have e0 : ∀ s, L (s, 0) = v := fun s =>
    (hLs 0 (fun s => (hs0 s).trans (hs0 0).symm) s).trans ℓ.source
  have e1 : ∀ s, L (s, 1) = v := fun s =>
    (hLs 1 (fun s => (hs1 s).trans (hs1 0).symm) s).trans ℓ.target
  refine ⟨⟨⟨fun t => L (1, t), by fun_prop⟩, e0 1, e1 1⟩, fun t => (hL _).trans (h1 t),
    ⟨⟨⟨⟨fun p => L p, by fun_prop⟩, hL0, fun t => rfl⟩, fun s t ht => ?_⟩⟩⟩
  rcases ht with rfl | ht
  · exact (e0 s).trans ℓ.source.symm
  · rw [mem_singleton_iff] at ht
    subst ht
    exact (e1 s).trans ℓ.target.symm

end Canon
