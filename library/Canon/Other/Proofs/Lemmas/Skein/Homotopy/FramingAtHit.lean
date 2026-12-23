import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingChange
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Prescribing the framing near one point

Near one point of the parameters the framing of a family can be made equal to any vector field
that is independent of the velocity there, by two changes of framing through a vector outside two
planes.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- In dimension three two planes through a line leave out some vector. -/
lemma exists_independent_both (hE : finrank ℝ E = 3) {c w v : E}
    (hw : LinearIndependent ℝ ![c, w]) (hv : LinearIndependent ℝ ![c, v]) :
    ∃ q, LinearIndependent ℝ ![c, w, q] ∧ LinearIndependent ℝ ![c, q, v] := by
  set A := Submodule.span ℝ (range ![c, w])
  set B := Submodule.span ℝ (range ![c, v])
  have hne : ∀ {u : E}, LinearIndependent ℝ ![c, u] → Submodule.span ℝ (range ![c, u]) ≠ ⊤ :=
    fun hu h => by
      have := finrank_span_eq_card hu
      rw [h, finrank_top, hE] at this
      simp at this
  obtain ⟨a, -, ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 (hne hw))
  obtain ⟨b, -, hb⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 (hne hv))
  obtain ⟨q, hqA, hqB⟩ : ∃ q, q ∉ A ∧ q ∉ B := by
    by_cases ha' : a ∈ B
    · by_cases hb' : b ∈ A
      · exact ⟨a + b, fun h => ha (by simpa only [add_sub_cancel_right] using A.sub_mem h hb'),
          fun h => hb (by simpa only [add_sub_cancel_left] using B.sub_mem h ha')⟩
      · exact ⟨b, hb', hb⟩
    · exact ⟨a, ha, ha'⟩
  have snoc : ∀ {u : E}, LinearIndependent ℝ ![c, u] → q ∉ Submodule.span ℝ (range ![c, u]) →
      LinearIndependent ℝ ![c, u, q] := fun {u} hu hq => by
    rw [show (![c, u, q] : Fin 3 → E) = Fin.snoc ![c, u] q from funext fun i => by
      fin_cases i <;> rfl]
    exact linearIndependent_finSnoc.2 ⟨hu, hq⟩
  refine ⟨q, snoc hw hqA, ?_⟩
  have := (snoc hv hqB).comp _ (Equiv.swap (1 : Fin 3) 2).injective
  convert this using 1
  funext i; fin_cases i <;> rfl

/-- A condition of period one in the second variable that holds near a point holds on a periodic
square around it. -/
lemma exists_periodicSquare_subset {Q : ℝ × ℝ → Prop} {s₀ t₀ : ℝ}
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), Q (p.1, p.2 - k) → Q p) (h : ∀ᶠ p in 𝓝 (s₀, t₀), Q p) :
    ∃ r > 0, ∀ p ∈ periodicSquare s₀ t₀ r, Q p := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, by positivity, fun p hp => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_dist_le hp
  exact hper p k (hball (hk.trans_lt (by linarith)))

omit [FiniteDimensional ℝ E] in
/-- The derivative of a function that repeats in the second variable repeats too. -/
lemma fderiv_sub_int {f : ℝ × ℝ → E} (hf : ∀ (p : ℝ × ℝ) (k : ℤ), f (p.1, p.2 - k) = f p)
    (p : ℝ × ℝ) (k : ℤ) : fderiv ℝ f (p.1, p.2 - k) = fderiv ℝ f p := by
  have e : (fun q : ℝ × ℝ => f (q + ((0 : ℝ), -(k : ℝ)))) = f := funext fun q => by
    simpa [Prod.add_def, sub_eq_add_neg] using hf q k
  conv_rhs => rw [← e, fderiv_comp_add_right]
  simp [Prod.add_def, sub_eq_add_neg]

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open FramedLink (IsSmoothFamily)

variable {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

omit [FiniteDimensional ℝ E] in
lemma apply_sub_int (hΦ : IsSmoothFamily Φ) (i : Fin n) (p : ℝ × ℝ) (k : ℤ) :
    Φ i (p.1, p.2 - k) = Φ i p := by
  simpa using ((hΦ.2 p.1).periodic i).sub_int_mul_eq (x := p.2) k

omit [FiniteDimensional ℝ E] in
/-- In coordinates the velocity and the framing of a member are independent. -/
lemma linearIndependent_coord (hΦ : IsSmoothFamily Φ) (i : Fin n) {x : M} {p : ℝ × ℝ}
    (hp : (Φ i p).proj ∈ (extChartAt I x).source) :
    LinearIndependent ℝ ![fderiv ℝ (fun q => (tangentCoord I x (Φ i q)).1) p (0, 1),
      (tangentCoord I x (Φ i p)).2] := by
  have h := (linearIndependent_extChartAt_pair_iff hp _ _).2 ((hΦ.2 p.1).independent i p.2)
  have hv := mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (p.1, u)) (r := p.2)
    (hΦ.1 i p) (hasDerivAt_slice p.1 p.2) hp
  rw [show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (Φ i p).proj
    (curveVelocity I (fun u => (Φ i (p.1, u)).proj) p.2) = _ from hv] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- Near one point of the parameters the framing of a family becomes a given periodic vector
field independent of the velocity, without moving the curves. -/
theorem exists_framing_at (hE : finrank ℝ E = 3) (hΦ : IsSmoothFamily Φ) (i : Fin n) {x : M}
    {W : ℝ × ℝ → E} {s₀ t₀ ε : ℝ} (hε : 0 < ε)
    (hx : (Φ i (s₀, t₀)).proj ∈ (extChartAt I x).source)
    (hW : ∀ p, (Φ i p).proj ∈ (extChartAt I x).source → ContDiffAt ℝ ∞ W p)
    (hWper : ∀ (p : ℝ × ℝ) (k : ℤ), W (p.1, p.2 - k) = W p)
    (hli : LinearIndependent ℝ
      ![fderiv ℝ (fun q => (tangentCoord I x (Φ i q)).1) (s₀, t₀) (0, 1), W (s₀, t₀)]) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Ψ ∧
      (∀ j p, (Ψ j p).proj = (Φ j p).proj) ∧
      (∀ j, ∀ p : ℝ × ℝ, ε ≤ |p.1 - s₀| → Ψ j p = Φ j p) ∧
      ∃ r > 0, ∀ p ∈ periodicSquare s₀ t₀ r,
        (Ψ i p).proj ∈ (extChartAt I x).source ∧ (tangentCoord I x (Ψ i p)).2 = W p := by
  set C : ℝ × ℝ → E := fun q => (tangentCoord I x (Φ i q)).1
  obtain ⟨q, hq1, hq2⟩ := exists_independent_both hE (linearIndependent_coord hΦ i hx) hli
  have hCper : ∀ (p : ℝ × ℝ) (k : ℤ), C (p.1, p.2 - k) = C p := fun p k => by
    simp [C, apply_sub_int hΦ i p k]
  let Q : ℝ × ℝ → Prop := fun p => (Φ i p).proj ∈ (extChartAt I x).source ∧
    LinearIndependent ℝ ![fderiv ℝ C p (0, 1), (tangentCoord I x (Φ i p)).2, q] ∧
    LinearIndependent ℝ ![fderiv ℝ C p (0, 1), q, W p] ∧ |p.1 - s₀| < ε / 2
  have hQper : ∀ (p : ℝ × ℝ) (k : ℤ), Q (p.1, p.2 - k) → Q p := fun p k h => by
    simpa only [Q, apply_sub_int hΦ i p k, fderiv_sub_int hCper p k, hWper p k] using h
  have hQ : ∀ᶠ p in 𝓝 (s₀, t₀), Q p := by
    have hC : ContinuousAt (fun p => fderiv ℝ C p (0, 1)) (s₀, t₀) :=
      (((contDiffAt_tangentCoord (hΦ.1 i _) hx).fst.fderiv_right (m := ∞) le_rfl).clm_apply
        contDiffAt_const).continuousAt
    have hw := (contDiffAt_tangentCoord (hΦ.1 i _) hx).snd.continuousAt
    have h1 : ContinuousAt (fun p => (![fderiv ℝ C p (0, 1), (tangentCoord I x (Φ i p)).2, q] :
        Fin 3 → E)) (s₀, t₀) := continuousAt_pi.2 fun j => by
      fin_cases j
      exacts [hC, hw, continuousAt_const]
    have h2 : ContinuousAt (fun p => (![fderiv ℝ C p (0, 1), q, W p] : Fin 3 → E)) (s₀, t₀) :=
      continuousAt_pi.2 fun j => by
        fin_cases j
        exacts [hC, continuousAt_const, (hW _ hx).continuousAt]
    have h3 : ContinuousAt (fun p : ℝ × ℝ => |p.1 - s₀|) (s₀, t₀) := by fun_prop
    filter_upwards [(contMDiffAt_proj_comp (hΦ.1 i (s₀, t₀))).continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds hx),
      h1.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hq1),
      h2.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hq2),
      h3.eventually_lt_const (show |(s₀, t₀).1 - s₀| < ε / 2 by simpa using half_pos hε)]
      with p a b c d using ⟨a, b, c, d⟩
  obtain ⟨R, hR, hRQ⟩ := exists_periodicSquare_subset hQper hQ
  have hmono : ∀ {a b : ℝ}, a ≤ b → ∀ p ∈ periodicSquare s₀ t₀ a, p ∈ periodicSquare s₀ t₀ b :=
    fun hab p hp => ⟨hp.1.trans hab, hp.2.trans hab⟩
  have hfar : ∀ {a : ℝ}, a ≤ R → ∀ p : ℝ × ℝ, ε ≤ |p.1 - s₀| → a < |p.1 - s₀| :=
    fun {a} ha p hp => by
      by_contra hle
      have hmem : (p.1, t₀) ∈ periodicSquare s₀ t₀ R :=
        ⟨(not_lt.1 hle).trans ha, by simpa using hR.le⟩
      linarith [(hRQ _ hmem).2.2.2]
  obtain ⟨Ψ₁, hΨ₁, hproj₁, hout₁, hin₁⟩ := exists_reframed_family hΦ i (W := fun _ => q)
    (s₀ := s₀) (t₀ := t₀) (r := R / 2) (by positivity)
    (fun p hp => (hRQ p (hmono (by linarith) p hp)).1) (fun p _ => contDiffAt_const)
    (fun p _ => rfl) fun p hp => (hRQ p (hmono (by linarith) p hp)).2.1
  have hcur : ∀ p, (fun q => (tangentCoord I x (Ψ₁ i q)).1) p = C p := fun p =>
    congrArg (extChartAt I x) (hproj₁ i p)
  obtain ⟨Ψ₂, hΨ₂, hproj₂, hout₂, hin₂⟩ := exists_reframed_family hΨ₁ i (W := W)
    (s₀ := s₀) (t₀ := t₀) (r := R / 4) (by positivity)
    (fun p hp => (hproj₁ i p).symm ▸ (hRQ p (hmono (by linarith) p hp)).1)
    (fun p hp => hW p (hRQ p (hmono (by linarith) p hp)).1)
    (fun p _ => by simpa [sub_eq_add_neg] using hWper p (-1)) fun p hp => by
      rw [funext hcur]
      rw [hin₁ p (hmono (by linarith) p hp)]
      exact (hRQ p (hmono (by linarith) p hp)).2.2.1
  refine ⟨Ψ₂, hΨ₂, fun j p => (hproj₂ j p).trans (hproj₁ j p), fun j p hp => ?_, R / 4,
    by positivity, fun p hp => ⟨?_, congrArg Prod.snd (hin₂ p hp)⟩⟩
  · rw [hout₂ j p (.inr fun h => (hfar (by linarith) p hp).not_ge h.1),
      hout₁ j p (.inr fun h => (hfar (by linarith) p hp).not_ge h.1)]
  · rw [hproj₂, hproj₁]
    exact (hRQ p (hmono (by linarith) p hp)).1

end Canon.Skein
