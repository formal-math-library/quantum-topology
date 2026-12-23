import Canon.Other.Proofs.Lemmas.Skein.Homotopy.KnotLoop
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PairHit
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PushedFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# General position of a family of closed curves

A parameter of a family of closed curves is general if the curve is immersed there and meets
itself or the other curves of its time there only regularly. A small push in a chart window, which
adds a constant and a multiple of a periodic function with non-zero derivative, makes all the
parameters on which its bump is one general, and embedded at one given time, for almost all
amounts.
-/

noncomputable section

open Set Filter Bundle Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

variable (I) in
/-- At the parameter `x = (i, s, t)` the member at `s` is immersed, and it passes the point there at
other parameters only regularly. -/
def IsGeneralAt (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (x : Fin n × ℝ × ℝ) : Prop :=
  curveVelocity I (fun t => (Φ x.1 (x.2.1, t)).proj) x.2.2 ≠ 0 ∧
    ∀ j u, (Φ x.1 x.2).proj = (Φ j (x.2.1, u)).proj →
      (x.1 = j ∧ ∃ k : ℤ, u = x.2.2 + k) ∨ IsRegularPair I (Φ x.1) (Φ j) (x.2.1, x.2.2, u)

variable (I) in
/-- At the parameter `x = (i, s, t)` the member at `s` is immersed, and it passes the point there
only there. -/
def IsEmbeddedAt (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (x : Fin n × ℝ × ℝ) : Prop :=
  curveVelocity I (fun t => (Φ x.1 (x.2.1, t)).proj) x.2.2 ≠ 0 ∧
    ∀ j u, (Φ x.1 x.2).proj = (Φ j (x.2.1, u)).proj → x.1 = j ∧ ∃ k : ℤ, u = x.2.2 + k

omit [IsManifold I ∞ M] in
lemma IsEmbeddedAt.isGeneralAt {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {x : Fin n × ℝ × ℝ}
    (h : IsEmbeddedAt I Φ x) : IsGeneralAt I Φ x :=
  ⟨h.1, fun j u e => .inl (h.2 j u e)⟩

/-- The pushes by which a family may be moved in a window. -/
def pairParams (W : PushWindow I M) : Set (ℝ × E × E) :=
  (fun θ => (θ.1, θ.2.1, θ.2.2, (0 : E))) ⁻¹' bandParams W

omit [IsManifold I ∞ M] in
lemma isOpen_pairParams (W : PushWindow I M) : IsOpen (pairParams W) :=
  (isOpen_bandParams W).preimage (by fun_prop)

omit [IsManifold I ∞ M] in
lemma zero_mem_pairParams (W : PushWindow I M) : (0 : ℝ × E × E) ∈ pairParams W :=
  zero_mem_bandParams W

variable (I) in
/-- The family `Φ` pushed in the window `W` around `a` by `θ = (c, u, v)`, cut off by `β`: points
move by `c ^ 2` times the direction plus `v + phaseSin a · u`. -/
def familyPush (W : PushWindow I M) (β : ℝ × ℝ → ℝ) (a : ℝ) (Φ : ℝ × ℝ → TangentBundle I M)
    (r : (ℝ × E × E) × ℝ × ℝ) : TangentBundle I M :=
  pushed I W β Φ ((r.1.1, r.1.2.2 + phaseSin a r.2.2 • r.1.2.1), r.2)

variable {W : PushWindow I M} {β : ℝ × ℝ → ℝ} {a : ℝ} {Φ : ℝ × ℝ → TangentBundle I M}
  (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1) (hdom : ∀ p ∈ tsupport β, (Φ p).proj ∈ W.dom)

include hdom in
lemma familyPush_zero (p : ℝ × ℝ) : familyPush I W β a Φ (0, p) = Φ p :=
  pushed_eq_self hdom (by simp [PushWindow.shift])

include hdom in
omit [IsManifold I ∞ M] in
lemma proj_mem_source_of_familyPush {θ : ℝ × E × E} {p : ℝ × ℝ}
    (h : (familyPush I W β a Φ (θ, p)).proj ∈ (extChartAt I W.centre).source) :
    (Φ p).proj ∈ (extChartAt I W.centre).source := by
  unfold familyPush pushed at h
  split_ifs at h with h'
  · exact h
  · exact (hdom p (subset_closure h')).1

include hβ01 hdom in
lemma tangentCoord_familyPush {θ : ℝ × E × E} (hθ : θ ∈ pairParams W) {p : ℝ × ℝ}
    (hp : (Φ p).proj ∈ (extChartAt I W.centre).source) :
    (familyPush I W β a Φ (θ, p)).proj ∈ (extChartAt I W.centre).source ∧
    tangentCoord I W.centre (familyPush I W β a Φ (θ, p)) = tangentCoord I W.centre (Φ p) +
      (β p • W.shift (θ.1, θ.2.2 + phaseSin a p.2 • θ.2.1), 0) := by
  by_cases h : β p = 0
  · have e : familyPush I W β a Φ (θ, p) = Φ p := if_pos h
    exact ⟨e.symm ▸ hp, by simp [e, h, Prod.mk_zero_zero]⟩
  · exact tangentCoord_pushed hβ01 (shift_params (a := a) hθ p.2) (hdom p (subset_closure h))

include hβ01 hdom in
lemma contMDiffOn_familyPush (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ) (hβ : ContDiff ℝ ∞ β) :
    ContMDiffOn 𝓘(ℝ, (ℝ × E × E) × ℝ × ℝ) I.tangent ∞ (familyPush I W β a Φ)
      (pairParams W ×ˢ univ) := by
  refine (contMDiffOn_pushed hΦ hβ hβ01 hdom).comp (f := fun r : (ℝ × E × E) × ℝ × ℝ =>
    ((r.1.1, r.1.2.2 + phaseSin a r.2.2 • r.1.2.1), r.2)) ?_
    fun r hr => ⟨shift_params (a := a) hr.1 r.2.2, trivial⟩
  refine ContDiff.contMDiff ?_ |>.contMDiffOn
  unfold phaseSin
  fun_prop

variable [FiniteDimensional ℝ E]

/-- Arbitrarily small pushes make general all parameters of the pushed component on which the bump
is one, and embedded those of them at the time `s₀`. -/
lemma exists_familyPush_core (hE : Module.finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    {i₀ : Fin n} (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1)
    (hdom : ∀ p ∈ tsupport β, (Φ i₀ p).proj ∈ W.dom) {r : ℝ} (hr : r ≤ 1 / 4)
    (hsupp : ∀ p, β p ≠ 0 → p.2 ∈ periodicInterval a r) {C : Set (ℝ × ℝ)} (hC : IsOpen C)
    (hone : ∀ p ∈ C, β p = 1) (s₀ : ℝ) {P : Set (ℝ × E × E)} (hP : P ∈ 𝓝 0) :
    ∃ θ ∈ P, θ ∈ pairParams W ∧ ∀ p ∈ C,
      IsGeneralAt I (update Φ i₀ fun p => familyPush I W β a (Φ i₀) (θ, p)) (i₀, p) ∧
      (p.1 = s₀ →
        IsEmbeddedAt I (update Φ i₀ fun p => familyPush I W β a (Φ i₀) (θ, p)) (i₀, p)) := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaarMeasure (Module.finBasis ℝ E).parallelepiped
  set c := W.centre
  let p : Fin n → ℝ × ℝ → E := fun j x => (tangentCoord I c (Φ j x)).1
  let D : Fin n → Set (ℝ × ℝ) := fun j => {x | (Φ j x).proj ∈ (extChartAt I c).source}
  have hp : ∀ j, ∀ x ∈ D j, ContDiffAt ℝ ∞ (p j) x := fun j x hx =>
    (contDiffAt_tangentCoord (hΦ j x) hx).fst
  have hD : ∀ j, IsOpen (D j) := fun j => (isOpen_extChartAt_source c).preimage
    ((FiberBundle.continuous_proj E _).comp (hΦ j).continuous)
  have hCD : ∀ x ∈ C, x ∈ D i₀ := fun x hx =>
    (hdom x (subset_closure (by simp [hone x hx]))).1
  let ρ' : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * (t - a)) * (2 * Real.pi)
  have hρ' : ∀ t, HasDerivAt (phaseSin a) (ρ' t) t := fun t => by
    have := (((hasDerivAt_id t).sub_const a).const_mul (2 * Real.pi)).sin
    simp only [id, mul_one] at this
    exact this
  have hρd : Differentiable ℝ (phaseSin a) := fun t => (hρ' t).differentiableAt
  have hρ0 : ∀ x ∈ C, ρ' x.2 ≠ 0 := fun x hx =>
    mul_ne_zero (cos_phase_ne_zero hr (hsupp x (by simp [hone x hx]))) (by positivity)
  let βof : Fin n → ℝ × ℝ → ℝ := fun j => if j = i₀ then β else 0
  have hβof : ∀ j, ContDiff ℝ ∞ (βof j) := fun j => by
    by_cases h : j = i₀
    · simpa [βof, h] using hβ
    · simp only [βof, h, if_false]; exact contDiff_const
  have hdim2 : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E := by simp [hE]
  have hdim3 : Module.finrank ℝ (ℝ × ℝ × ℝ) ≤ Module.finrank ℝ E := by simp [hE]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hP ((isOpen_pairParams W).mem_nhds (zero_mem_pairParams W)))
  set l : ℝ := ε / 2
  have hl : 0 < l := by positivity
  have hl2 : l ^ 2 ≠ 0 := by positivity
  let A : Fin n → ℝ × ℝ × ℝ → E := fun j q => p j (q.1, q.2.2) - p i₀ (q.1, q.2.1)
  have hA : ∀ (j) (q : ℝ × ℝ × ℝ), (q.1, q.2.1) ∈ C → (q.1, q.2.2) ∈ D j →
      DifferentiableAt ℝ (A j) q := fun j q h1 h2 =>
    (((hp j _ h2).differentiableAt (by simp)).comp q
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop)).sub
    (((hp i₀ _ (hCD _ h1)).differentiableAt (by simp)).comp q
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop))
  -- the phase multiple
  let f₁ : ℝ × ℝ → E := fun x => -((l ^ 2 * ρ' x.2)⁻¹ • fderiv ℝ (p i₀) x (0, 1))
  have hf₁ : ∀ x ∈ C, DifferentiableAt ℝ f₁ x := fun x hx => by
    refine (DifferentiableAt.smul ((show DifferentiableAt ℝ (fun x : ℝ × ℝ => l ^ 2 * ρ' x.2) x by
      simp only [ρ']; fun_prop).inv (mul_ne_zero hl2 (hρ0 x hx))) ?_).neg
    exact ((((hp i₀ x (hCD x hx)).fderiv_right (m := ∞) le_rfl).clm_apply
      contDiffAt_const).differentiableAt (by simp))
  let f₂ : ℝ × ℝ × ℝ → E := fun q =>
    (l ^ 2 * (phaseSin a q.2.1 - phaseSin a q.2.2))⁻¹ • A i₀ q
  let S₂ : Set (ℝ × ℝ × ℝ) := {q | (q.1, q.2.1) ∈ C ∧ (q.1, q.2.2) ∈ D i₀ ∧
    phaseSin a q.2.1 ≠ phaseSin a q.2.2}
  have hf₂ : ∀ q ∈ S₂, DifferentiableAt ℝ f₂ q := fun q hq =>
    ((show DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ => l ^ 2 * (phaseSin a q.2.1 - phaseSin a q.2.2)) q by fun_prop).inv
      (mul_ne_zero hl2 (sub_ne_zero.2 hq.2.2))).smul (hA i₀ q hq.1 hq.2.1)
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_null μ (U := Metric.ball (0 : E) l)
    Metric.isOpen_ball (Metric.nonempty_ball.2 hl)
    (B := f₁ '' C ∪ (f₂ '' {q ∈ S₂ | ¬Surjective (fderiv ℝ f₂ q)} ∪
      (fun x : ℝ × ℝ => f₂ (s₀, x)) '' {x | (s₀, x) ∈ S₂}))
    (measure_union_null (null_image_of_finrank_lt μ hdim2 f₁ hf₁) (measure_union_null
      (null_image_of_not_surjective μ hdim3 f₂ (fun q hq => hf₂ q hq.1) fun q hq => hq.2)
      (null_image_of_finrank_lt μ hdim2 _ fun x hx =>
        (hf₂ _ hx).comp x ((differentiableAt_const s₀).prodMk differentiableAt_id))))
  -- the constant
  let f₃ : Fin n → ℝ × ℝ × ℝ → E := fun j q =>
    ((1 - βof j (q.1, q.2.2)) * l ^ 2)⁻¹ • (A j q +
      (βof j (q.1, q.2.2) * (l ^ 2 * phaseSin a q.2.2) - l ^ 2 * phaseSin a q.2.1) • u) -
      W.direction
  let S₃ : Fin n → Set (ℝ × ℝ × ℝ) := fun j =>
    {q | (q.1, q.2.1) ∈ C ∧ (q.1, q.2.2) ∈ D j ∧ βof j (q.1, q.2.2) ≠ 1}
  have hβd : ∀ (j) (q : ℝ × ℝ × ℝ),
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => βof j (q.1, q.2.2)) q := fun j q =>
    (((hβof j).differentiable (by simp)) _).comp q
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop)
  have hf₃ : ∀ j, ∀ q ∈ S₃ j, DifferentiableAt ℝ (f₃ j) q := fun j q hq => by
    refine (DifferentiableAt.smul ((((differentiableAt_const _).sub (hβd j q)).mul_const _).inv
      (mul_ne_zero (sub_ne_zero.2 (Ne.symm hq.2.2)) hl2)) ?_).sub_const _
    exact (hA j q hq.1 hq.2.1).add
      ((((hβd j q).mul (by fun_prop)).sub (by fun_prop)).smul_const u)
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_null μ (U := Metric.ball (0 : E) l)
    Metric.isOpen_ball (Metric.nonempty_ball.2 hl)
    (B := ⋃ j, (f₃ j '' {q ∈ S₃ j | ¬Surjective (fderiv ℝ (f₃ j) q)} ∪
      (fun x : ℝ × ℝ => f₃ j (s₀, x)) '' {x | (s₀, x) ∈ S₃ j}))
    (measure_iUnion_null fun j => measure_union_null
      (null_image_of_not_surjective μ hdim3 (f₃ j) (fun q hq => hf₃ j q hq.1) fun q hq => hq.2)
      (null_image_of_finrank_lt μ hdim2 _ fun x hx =>
        (hf₃ j _ hx).comp x ((differentiableAt_const s₀).prodMk differentiableAt_id)))
  set θ : ℝ × E × E := (l, u, v)
  have hθball : θ ∈ Metric.ball 0 ε := by
    simp only [Metric.mem_ball, dist_zero_right] at hu hv
    simp only [θ, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      abs_of_pos hl]
    exact ⟨half_lt_self hε, hu.trans (half_lt_self hε), hv.trans (half_lt_self hε)⟩
  obtain ⟨hθP, hθ⟩ := hball hθball
  refine ⟨θ, hθP, hθ, ?_⟩
  rintro ⟨s, t⟩ hst
  set Φ' := update Φ i₀ fun p => familyPush I W β a (Φ i₀) (θ, p)
  let sh : ℝ → E := fun x => l ^ 2 • (W.direction + (v + phaseSin a x • u))
  have hsh : ∀ x, W.shift (θ.1, θ.2.2 + phaseSin a x • θ.2.1) = sh x := fun x => rfl
  have hsmooth : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ' j) := fun j => by
    by_cases h : j = i₀
    · subst h
      simp only [Φ', update_self]
      exact (contMDiffOn_familyPush hβ01 hdom (hΦ j) hβ).comp_contMDiff
        (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨hθ, trivial⟩
    · simpa [Φ', h] using hΦ j
  have hcoord : ∀ j x, x ∈ D j → (tangentCoord I c (Φ' j x)).1 = p j x + βof j x • sh x.2 := by
    intro j x hx
    by_cases h : j = i₀
    · subst h
      simp only [Φ', update_self, βof, if_true, p, ← hsh]
      rw [(tangentCoord_familyPush (a := a) hβ01 hdom hθ hx).2]
      rfl
    · simp [Φ', h, βof, p]
  have hsource : ∀ j x, (Φ' j x).proj ∈ (extChartAt I c).source → x ∈ D j := by
    intro j x hx
    by_cases h : j = i₀
    · subst h
      simp only [Φ', update_self] at hx
      exact proj_mem_source_of_familyPush hdom hx
    · simpa [Φ', h, D] using hx
  have hsrc : (Φ' i₀ (s, t)).proj ∈ (extChartAt I c).source := by
    simp only [Φ', update_self]
    exact (tangentCoord_familyPush (a := a) hβ01 hdom hθ (hCD _ hst)).1
  have hC1 : βof i₀ (s, t) = 1 := by simp [βof, hone _ hst]
  suffices himm : curveVelocity I (fun y => (Φ' i₀ (s, y)).proj) t ≠ 0 ∧
      ∀ j x, (Φ' i₀ (s, t)).proj = (Φ' j (s, x)).proj → (i₀ = j ∧ ∃ k : ℤ, x = t + k) ∨
        (s ≠ s₀ ∧ IsRegularPair I (Φ' i₀) (Φ' j) (s, t, x)) from
    ⟨⟨himm.1, fun j x e => (himm.2 j x e).imp_right And.right⟩, fun h =>
      ⟨himm.1, fun j x e => (himm.2 j x e).resolve_right fun hne => hne.1 h⟩⟩
  refine ⟨fun h0 => ?_, fun j x hhit => ?_⟩
  · -- immersion
    have hd := mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (s, u)) (r := t)
      (hsmooth i₀ (s, t)) (hasDerivAt_slice s t) hsrc
    rw [h0, map_zero] at hd
    have hev : (fun y => (tangentCoord I c (Φ' i₀ y)).1) =ᶠ[𝓝 (s, t)]
        fun y => p i₀ y + sh y.2 := by
      filter_upwards [hC.mem_nhds hst] with y hy
      simp [hcoord i₀ y (hCD y hy), βof, hone y hy]
    have hsd : HasFDerivAt (fun y : ℝ × ℝ => sh y.2)
        ((l ^ 2 • ((ρ' t • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u))) (s, t) :=
      ((((((hρ' t).comp_hasFDerivAt (f := fun y : ℝ × ℝ => y.2) (s, t) hasFDerivAt_snd)).smul_const
        u).const_add v).const_add W.direction).const_smul (l ^ 2)
    rw [hev.fderiv_eq, (((hp i₀ _ (hCD _ hst)).differentiableAt (by simp)).hasFDerivAt.fun_add
      hsd).fderiv] at hd
    refine hu' (.inl ⟨(s, t), hst, ?_⟩)
    have h2 : fderiv ℝ (p i₀) (s, t) (0, 1) = -((l ^ 2 * ρ' t) • u) := by
      refine eq_neg_of_add_eq_zero_left ?_
      have hd' := hd.symm
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, smul_smul] at hd'
      exact hd'
    simp only [f₁, h2, smul_neg, neg_neg, smul_smul]
    rw [inv_mul_cancel₀ (mul_ne_zero hl2 (hρ0 _ hst)), one_smul]
  · -- the coincidences
    set q : ℝ × ℝ × ℝ := (s, t, x)
    have hxD : (s, x) ∈ D j := hsource j _ (hhit ▸ hsrc)
    have hval : pairCoord I c (Φ' i₀) (Φ' j) q = 0 := by
      simp [pairCoord, q, tangentCoord, hhit]
    have hev : pairCoord I c (Φ' i₀) (Φ' j) =ᶠ[𝓝 q]
        fun q => A j q + βof j (q.1, q.2.2) • sh q.2.2 - sh q.2.1 := by
      filter_upwards [(hC.preimage (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
        (q.1, q.2.1))).mem_nhds (show q ∈ _ from hst), ((hD j).preimage (by fun_prop :
        Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2))).mem_nhds (show q ∈ _ from hxD)] with y hy hy'
      simp only [pairCoord, hcoord j _ hy', hcoord i₀ _ (hCD _ hy), A]
      simp only [βof, if_true, hone _ hy, one_smul]
      abel
    have hint : I.IsInteriorPoint (Φ' i₀ (s, t)).proj := by
      rw [isInteriorPoint_iff_extChartAt hsrc]
      show (tangentCoord I c (Φ' i₀ (s, t))).1 ∈ _
      rw [hcoord i₀ _ (hCD _ hst), hC1]
      exact (W.push_mem (hdom _ (subset_closure (by simp [hone _ hst])))
        (shift_params (a := a) hθ t) zero_le_one le_rfl).2 (by simpa [θ] using hl2)
    suffices hkey : (i₀ = j ∧ ∃ k : ℤ, x = t + k) ∨
        (s ≠ s₀ ∧ Surjective (fderiv ℝ (pairCoord I c (Φ' i₀) (Φ' j)) q)) by
      refine hkey.imp_right fun ⟨hne, hsurj⟩ => ⟨hne, fun _ => ⟨hint,
        (injective_fderiv_pairCoord_iff (x := c) (hsmooth i₀ _) (hsmooth j _) hsrc hhit).1 ?_⟩⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hE])).2 hsurj
    rw [hev.fderiv_eq]
    have hval' := hev.self_of_nhds ▸ hval
    -- a product with a factor that does not vanish
    have hsmul : ∀ {g : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → E} {w : E},
        DifferentiableAt ℝ g q → DifferentiableAt ℝ f q → g q ≠ 0 → f q = w →
        Surjective (fderiv ℝ f q) → Surjective (fderiv ℝ (fun y => g y • (f y - w)) q) := by
      intro g f w hg hf hg0 hfw hsurj
      rw [(hg.hasFDerivAt.fun_smul (hf.hasFDerivAt.sub_const w)).fderiv]
      rw [show f q - w = 0 by rw [hfw, sub_self]]
      exact fun e => let ⟨d, hd⟩ := hsurj ((g q)⁻¹ • e)
        ⟨d, by simp [hd, smul_smul, hg0]⟩
    by_cases h1 : βof j (s, x) = 1
    · have hji : j = i₀ := by
        by_contra h
        simp [βof, h] at h1
      subst hji
      simp only [βof, if_true] at h1
      by_cases hph : phaseSin a t = phaseSin a x
      · exact .inl ⟨rfl, exists_int_of_phaseSin_eq hr (hsupp (s, t) (by simp [hone _ hst]))
          (hsupp (s, x) (by simp [h1])) hph⟩
      refine .inr ?_
      have hs₀ : f₂ q = u → s ≠ s₀ := fun hfu h => by
        subst h
        exact hu' (.inr (.inr ⟨(t, x), ⟨hst, hxD, hph⟩, hfu⟩))
      set g : ℝ × ℝ × ℝ → ℝ := fun q => l ^ 2 * (phaseSin a q.2.1 - phaseSin a q.2.2)
      have hg0 : g q ≠ 0 := mul_ne_zero hl2 (sub_ne_zero.2 hph)
      have hgd : DifferentiableAt ℝ g q := by simp only [g]; fun_prop
      have hsplit : (fun q => A j q + βof j (q.1, q.2.2) • sh q.2.2 - sh q.2.1) =ᶠ[𝓝 q]
          fun q => g q • (f₂ q - u) + (β (q.1, q.2.2) - 1) • sh q.2.2 := by
        filter_upwards [hgd.continuousAt.eventually_ne hg0] with y hy
        simp only [f₂, g, sh, βof, if_true, smul_sub, smul_smul, mul_inv_cancel₀ hy, one_smul]
        module
      have hmax : IsLocalMax (fun q : ℝ × ℝ × ℝ => β (q.1, q.2.2)) q :=
        .of_forall fun y => by simpa [q, h1] using (hβ01 (y.1, y.2.2)).2
      have hβq : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => β (q.1, q.2.2)) q :=
        ((hβ.differentiable (by simp)) _).comp q
          (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop)
      have hrest : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (β (q.1, q.2.2) - 1) • sh q.2.2)
          (0 : ℝ × ℝ × ℝ →L[ℝ] E) q := by
        have := (hβq.hasFDerivAt.sub_const (1 : ℝ)).fun_smul
          (show DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => sh q.2.2) q by fun_prop).hasFDerivAt
        simpa [q, h1, hmax.fderiv_eq_zero] using this
      have hq₂ : q ∈ S₂ := ⟨hst, hxD, hph⟩
      have hfu : f₂ q = u := by
        have := hsplit.self_of_nhds ▸ hval'
        simpa [q, h1, hg0, sub_eq_zero] using this
      refine ⟨hs₀ hfu, ?_⟩
      rw [hsplit.fderiv_eq, ((show DifferentiableAt ℝ (fun q => g q • (f₂ q - u)) q from
        hgd.smul ((hf₂ q hq₂).sub_const u)).hasFDerivAt.fun_add
          hrest).fderiv, add_zero]
      exact hsmul hgd (hf₂ q hq₂) hg0 hfu
        (not_not.1 fun h => hu' (.inr (.inl ⟨q, ⟨hq₂, h⟩, hfu⟩)))
    · refine .inr ?_
      set g : ℝ × ℝ × ℝ → ℝ := fun q => (1 - βof j (q.1, q.2.2)) * l ^ 2
      have hgd : DifferentiableAt ℝ g q := (((differentiableAt_const _).sub (hβd j q)).mul_const _)
      have hg0 : g q ≠ 0 := mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) hl2
      have hsplit : (fun q => A j q + βof j (q.1, q.2.2) • sh q.2.2 - sh q.2.1) =ᶠ[𝓝 q]
          fun q => g q • (f₃ j q - v) := by
        filter_upwards [hgd.continuousAt.eventually_ne hg0] with y hy
        simp only [f₃, g, sh, smul_sub, smul_smul, mul_inv_cancel₀ hy, one_smul]
        module
      have hq₃ : q ∈ S₃ j := ⟨hst, hxD, h1⟩
      have hfv : f₃ j q = v := by
        have := hsplit.self_of_nhds ▸ hval'
        simpa [hg0, sub_eq_zero] using this
      refine ⟨fun h => hv' (mem_iUnion.2 ⟨j, .inr ⟨(t, x), ?_, ?_⟩⟩), ?_⟩
      · subst h; exact hq₃
      · subst h; exact hfv
      rw [hsplit.fderiv_eq]
      exact hsmul hgd (hf₃ j q hq₃) hg0 hfv
        (not_not.1 fun h => hv' (mem_iUnion.2 ⟨j, .inl ⟨q, ⟨hq₃, h⟩, hfv⟩⟩))

end Canon.Skein
