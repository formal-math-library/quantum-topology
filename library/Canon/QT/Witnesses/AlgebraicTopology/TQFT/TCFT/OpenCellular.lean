import Canon.AlgebraicTopology.TQFT.TCFT.OpenCellular
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle


open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TCFT.OpenCellular

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace Sphere

instance : TopologicalSpace Sphere :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

noncomputable def stereographicChart (s : ℝ) (hs : s ^ 2 = 1) :
    OpenPartialHomeomorph Sphere ℂ where
  toFun p := ⟨p.1 0 * (1 - s * p.1 2)⁻¹, s * p.1 1 * (1 - s * p.1 2)⁻¹⟩
  invFun w := (⟨!₂[2 * w.re * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹,
      2 * s * w.im * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹,
      s * (w.re ^ 2 + w.im ^ 2 - 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹], by
    have key : ∀ a b D : ℝ, (a ^ 2 + b ^ 2 + 1) * D = 1 →
        (2 * a * D) ^ 2 + (2 * s * b * D) ^ 2 + (s * (a ^ 2 + b ^ 2 - 1) * D) ^ 2 = 1 :=
      fun a b D hD => by
        linear_combination ((a ^ 2 + b ^ 2 + 1) * D + 1) * hD +
          D ^ 2 * (4 * b ^ 2 + (a ^ 2 + b ^ 2 - 1) ^ 2) * hs
    have h := key w.re w.im _ (mul_inv_cancel₀ (a := w.re ^ 2 + w.im ^ 2 + 1) (by positivity))
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact h⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  source := {p | p.1 2 ≠ s}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := by
    have hD : (w.re ^ 2 + w.im ^ 2 + 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    intro h
    change s * (w.re ^ 2 + w.im ^ 2 - 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = s at h
    apply right_ne_zero_of_mul_eq_one hD
    generalize (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = D at hD h ⊢
    linear_combination (1 / 2) * hD - (s / 2) * h + ((w.re ^ 2 + w.im ^ 2 - 1) * D - 1) / 2 * hs
  left_inv' p hp := by
    have hsph : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq p.1
      rw [mem_sphere_zero_iff_norm.mp p.2, Fin.sum_univ_three] at this
      linarith
    have ht : 1 - s * p.1 2 ≠ 0 := fun h => hp (by linear_combination (-s) * h - p.1 2 * hs)
    have key : ∀ x y z u D : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → (1 - s * z) * u = 1 →
        ((x * u) ^ 2 + (s * y * u) ^ 2 + 1) * D = 1 → 2 * (x * u) * D = x ∧
          2 * s * (s * y * u) * D = y ∧ s * ((x * u) ^ 2 + (s * y * u) ^ 2 - 1) * D = z := by
      intro x y z u D hsph hu hD
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (-(x * D)) * ((u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2) * hs + u ^ 2 * hsph +
          (u * (1 + s * z) - 1) * hu) + x * hD
      · linear_combination (-(y * D)) * ((u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2) * hs + u ^ 2 * hsph +
          (u * (1 + s * z) - 1) * hu) + y * hD + 2 * y * u * D * hs
      · linear_combination s * hD - s * (1 - s * z) *
          (hD - D * ((u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2) * hs + u ^ 2 * hsph +
            (u * (1 + s * z) - 1) * hu)) + 2 * s * D * hu + z * hs
    have h := key (p.1 0) (p.1 1) (p.1 2) _ _ hsph (mul_inv_cancel₀ ht)
      (mul_inv_cancel₀ (by positivity))
    apply Subtype.ext
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  right_inv' w _ := by
    have key : ∀ a b D u : ℝ, (a ^ 2 + b ^ 2 + 1) * D = 1 →
        (1 - s * (s * (a ^ 2 + b ^ 2 - 1) * D)) * u = 1 →
          2 * a * D * u = a ∧ s * (2 * s * b * D) * u = b := fun a b D u hD hu =>
      ⟨by linear_combination a * u * hD + a * u * (a ^ 2 + b ^ 2 - 1) * D * hs + a * hu,
        by linear_combination b * u * hD + b * u * (a ^ 2 + b ^ 2 - 1) * D * hs + b * hu +
          2 * b * D * u * hs⟩
    have ht : ∀ a b D : ℝ, (a ^ 2 + b ^ 2 + 1) * D = 1 →
        1 - s * (s * (a ^ 2 + b ^ 2 - 1) * D) ≠ 0 := fun a b D hD h =>
      right_ne_zero_of_mul_eq_one hD (by
        linear_combination (1 / 2) * h + (1 / 2) * hD + (1 / 2) * (a ^ 2 + b ^ 2 - 1) * D * hs)
    have hD := mul_inv_cancel₀ (a := w.re ^ 2 + w.im ^ 2 + 1) (by positivity)
    have h := key _ _ _ _ hD (mul_inv_cancel₀ (ht _ _ _ hD))
    exact Complex.ext h.1 h.2
  open_source := isOpen_ne_fun (show Continuous fun p : Sphere => p.1 2 from
    (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun p : Sphere => p.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hu : ContinuousOn (fun p : Sphere => (1 - s * p.1 2)⁻¹) {p | p.1 2 ≠ s} :=
      (continuous_const.sub (continuous_const.mul (hc 2))).continuousOn.inv₀ fun p hp h =>
        hp (by
          have h' : 1 - s * p.1 2 = 0 := h
          linear_combination (-s) * h' - p.1 2 * hs)
    exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((hc 0).continuousOn.mul hu).prodMk
        ((continuous_const.mul (hc 1)).continuousOn.mul hu))).congr
      fun p _ => rfl
  continuousOn_invFun := by
    have hD : Continuous fun w : ℂ => (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun w => by positivity
    exact (Continuous.subtype_mk (by fun_prop) _).continuousOn

noncomputable def northChart : OpenPartialHomeomorph Sphere ℂ :=
  stereographicChart 1 (by norm_num)

noncomputable def southChart : OpenPartialHomeomorph Sphere ℂ :=
  stereographicChart (-1) (by norm_num)

noncomputable instance : ChartedSpace ℂ Sphere where
  atlas := {northChart, southChart}
  chartAt p := if p.1 2 = 1 then southChart else northChart
  mem_chart_source p := by
    show p ∈ (if p.1 2 = 1 then southChart else northChart).source
    split_ifs with h
    · show p.1 2 ≠ -1
      rw [h]
      norm_num
    · exact h
  chart_mem_atlas p := by
    show (if p.1 2 = 1 then southChart else northChart) ∈ ({northChart, southChart} : Set _)
    split_ifs <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

end Sphere

open Sphere

theorem isHolomorphicCompatible_of_eqOn {X : Type*} [TopologicalSpace X]
    (e e' : OpenPartialHomeomorph X ℂ) (f : ℂ → ℂ)
    (hf : ∀ w ∈ (e'.symm.trans e).source, e (e'.symm w) = f w)
    (hd : ∀ w ∈ (e'.symm.trans e).source, DifferentiableAt ℂ f w ∧ deriv f w ≠ 0) :
    e.IsHolomorphicCompatible e' := by
  have hev : ∀ w ∈ (e'.symm.trans e).source, (↑(e'.symm.trans e) : ℂ → ℂ) =ᶠ[𝓝 w] f :=
    fun w hw => Filter.eventually_of_mem ((e'.symm.trans e).open_source.mem_nhds hw)
      fun v hv => hf v hv
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact ((hd w hw).1.congr_of_eventuallyEq (hev w hw)).differentiableWithinAt
  · rw [(hev w hw).deriv_eq]
    exact (hd w hw).2

theorem isHolomorphicCompatible_self {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) : e.IsHolomorphicCompatible e :=
  isHolomorphicCompatible_of_eqOn e e id (fun _ hw => e.right_inv hw.1)
    fun _ _ => ⟨differentiableAt_id, by rw [deriv_id]; exact one_ne_zero⟩

theorem isHolomorphicCompatible_of_mul_eq_one {X : Type*} [TopologicalSpace X]
    (e e' : OpenPartialHomeomorph X ℂ) (h : ∀ x ∈ e.source, x ∈ e'.source → e x * e' x = 1) :
    e.IsHolomorphicCompatible e' := by
  have key : ∀ w ∈ (e'.symm.trans e).source, e (e'.symm w) * w = 1 := by
    intro w hw
    have := h (e'.symm w) hw.2 (e'.map_target hw.1)
    rwa [e'.right_inv hw.1] at this
  refine isHolomorphicCompatible_of_eqOn e e' (fun w => w⁻¹)
    (fun w hw => eq_inv_of_mul_eq_one_left (key w hw)) fun w hw => ?_
  have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one (key w hw)
  refine ⟨differentiableAt_inv hw0, ?_⟩
  rw [deriv_inv]
  simpa using hw0

theorem northChart_mul_southChart_eq_one (x : Sphere) (hn : x ∈ northChart.source)
    (hs : x ∈ southChart.source) : northChart x * southChart x = 1 := by
  have h : (Subtype.val x : E3).ofLp 0 ^ 2 + (Subtype.val x : E3).ofLp 1 ^ 2 +
      (Subtype.val x : E3).ofLp 2 ^ 2 = 1 := by
    have h := Subtype.property x
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  simp [northChart, southChart, stereographicChart] at hn hs ⊢
  have h1 : (1 : ℝ) - (Subtype.val x : E3).ofLp 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have h2 : (1 : ℝ) + (Subtype.val x : E3).ofLp 2 ≠ 0 := by
    intro h0; exact hs (by linarith)
  apply Complex.ext <;> simp <;> field_simp <;> first | ring1 | linarith

theorem atlas_sphere : atlas ℂ Sphere = {northChart, southChart} := rfl

theorem riemannSurface_sphere : RiemannSurface Sphere := by
  have : T2Space Sphere := inferInstanceAs (T2Space (Metric.sphere (0 : E3) 1))
  have hA : IsHolomorphicAtlas (atlas ℂ Sphere) := by
    rw [atlas_sphere]
    refine ⟨fun x => ?_, fun e he e' he' => ?_⟩
    · by_cases h : x ∈ northChart.source
      · exact ⟨northChart, by simp, h⟩
      · refine ⟨southChart, by simp, ?_⟩
        simp [northChart, southChart, stereographicChart] at h ⊢
        rw [h]
        norm_num
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl
      · exact isHolomorphicCompatible_self _
      · exact isHolomorphicCompatible_of_mul_eq_one _ _ northChart_mul_southChart_eq_one
      · exact isHolomorphicCompatible_of_mul_eq_one _ _ fun x hs hn => by
          rw [mul_comm]; exact northChart_mul_southChart_eq_one x hn hs
      · exact isHolomorphicCompatible_self _
  have : IsManifold 𝓘(ℂ) ω Sphere := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    have hc := hA.2 e' he' e he
    simpa using hc.1.contDiffOn (e.symm.trans e').open_source
  exact ⟨⟩

attribute [instance] riemannSurface_sphere

theorem compactSpace_sphere : CompactSpace Sphere :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : E3) 1))

theorem connectedSpace_sphere : ConnectedSpace Sphere := by
  have hr : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hr (0 : E3) zero_le_one)

attribute [instance] compactSpace_sphere connectedSpace_sphere

def northPole : Sphere :=
  (⟨!₂[0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩ : Metric.sphere (0 : E3) 1)

def southPole : Sphere :=
  (⟨!₂[0, 0, -1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩ :
    Metric.sphere (0 : E3) 1)

def capCoords : BoundaryCoordinates Sphere 1 where
  point _ := southPole
  coord _ := northChart
  coord_mem _ := IsManifold.subset_maximalAtlas (by rw [atlas_sphere]; simp)
  point_mem _ := show (-1 : ℝ) ≠ 1 by norm_num
  coord_point _ := by simp [northChart, stereographicChart, southPole, Complex.ext_iff]
  closedBall_subset _ := subset_univ _
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h


theorem injOn_circleExp : InjOn Circle.exp (Icc 0 Real.pi) := by
  intro x hx y hy h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith [hx.1, hy.2]
  · simpa using hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith [hx.2, hy.1]

abbrev intervalBoundary : OpenClosedBoundary Bool := ⟨0, 1, fun _ => true, fun _ => true⟩

def discIn : Fin 1 → Fin 1 × Circle := fun _ => (0, Circle.exp 0)

def discOut : Fin 1 → Fin 1 × Circle := fun _ => (0, Circle.exp Real.pi)

theorem specialPoints_disc (s : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Bool) :
    ∃ θ ∈ ({0, Real.pi} : Set ℝ), s.isLeft = decide (θ = 0) ∧
      BorderedNodalSurface.specialPoints discIn discOut Fin.elim0 s = (0, Circle.exp θ) := by
  rcases s with a | b | ⟨k, -⟩
  · exact ⟨0, by simp, by simp, rfl⟩
  · exact ⟨Real.pi, by simp, by simp [Real.pi_ne_zero], rfl⟩
  · exact k.elim0

def disc : BorderedNodalSurface intervalBoundary intervalBoundary where
  numClosed_in_eq_zero := rfl
  carrier := Sphere
  holes := 1
  coords := capCoords
  nodes := 0
  node := Fin.elim0
  closedOut := ⟨Fin.elim0, fun a => a.elim0⟩
  closedMark := Fin.elim0
  openIn := discIn
  openOut := discOut
  label _ := true
  injective_special s t h := by
    obtain ⟨θ, hθ, hs, hθs⟩ := specialPoints_disc s
    obtain ⟨φ, hφ, ht, hφt⟩ := specialPoints_disc t
    have hmem : ∀ {x : ℝ}, x ∈ ({0, Real.pi} : Set ℝ) → x ∈ Icc 0 Real.pi := by
      rintro x (rfl | rfl)
      · exact ⟨le_rfl, Real.pi_pos.le⟩
      · exact ⟨Real.pi_pos.le, le_rfl⟩
    have he : θ = φ := injOn_circleExp (hmem hθ) (hmem hφ)
      (congrArg Prod.snd (hθs.symm.trans (h.trans hφt)))
    subst he
    rcases s with a | b | ⟨k, -⟩ <;> rcases t with c | d | ⟨l, -⟩
    · exact congrArg Sum.inl (Subsingleton.elim a c)
    · simp at hs ht; simp [hs] at ht
    · exact l.elim0
    · simp at hs ht; simp [ht] at hs
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim b d)
    · exact l.elim0
    all_goals exact k.elim0
  special_not_closed _ := fun ⟨c, _⟩ => c.elim0
  label_locallyConstant _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  label_openIn _ := Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_openOut _ := Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_node k := k.elim0
  free_boundary x := ⟨0, Circle.exp (Real.pi / 2), fun ⟨c, _⟩ => c.elim0, by
      rintro ⟨s, hs⟩
      obtain ⟨θ, hθ, -, hθs⟩ := specialPoints_disc s
      have hπ := Real.pi_pos
      have hθ' : θ ∈ Icc 0 Real.pi := by
        rcases hθ with rfl | rfl <;> constructor <;> linarith
      have h : θ = Real.pi / 2 := injOn_circleExp hθ' ⟨by linarith, by linarith⟩
        (congrArg Prod.snd (hθs.symm.trans hs))
      rcases hθ with rfl | rfl <;> linarith,
    .rel _ _ (.inl (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _))⟩
  stable _ _ _ := fun ⟨_, ⟨k, _⟩, _⟩ => k.1.elim0

theorem intervalPoint_disc (p : (Fin 1 ⊕ Fin 1) × unitInterval) :
    BorderedNodalSurface.intervalPoint discIn discOut (fun _ => 1) p =
      (0, Circle.exp (Sum.elim (fun _ => (p.2 : ℝ)) (fun _ => Real.pi - p.2) p.1)) := by
  obtain ⟨a | b, t⟩ := p
  · simp [BorderedNodalSurface.intervalPoint, circleArc, discIn]
  · simp only [BorderedNodalSurface.intervalPoint, circleArc, discOut, Sum.elim_inr]
    rw [← Circle.exp_add]
    congr 2
    ring

def intervalDisc : IntervalNodalSurface intervalBoundary intervalBoundary where
  toBorderedNodalSurface := disc
  length _ := 1
  length_pos _ := one_pos
  injective_interval p q h := by
    have h2 := congrArg Prod.snd
      ((intervalPoint_disc p).symm.trans (h.trans (intervalPoint_disc q)))
    have hπ := Real.pi_gt_three
    have hmem : ∀ r : (Fin 1 ⊕ Fin 1) × unitInterval,
        Sum.elim (fun _ => (r.2 : ℝ)) (fun _ => Real.pi - r.2) r.1 ∈ Icc 0 Real.pi := by
      rintro ⟨a | b, t⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        constructor <;> linarith [t.2.1, t.2.2]
    have he := injOn_circleExp (hmem p) (hmem q) h2
    obtain ⟨a | b, t⟩ := p <;> obtain ⟨c | d, s⟩ := q <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at he
    · rw [Subsingleton.elim a c, Subtype.ext he]
    · linarith [t.2.2, s.2.2]
    · linarith [t.2.2, s.2.2]
    · rw [Subsingleton.elim b d, Subtype.ext (by linarith : (t : ℝ) = s)]
  interval_not_node _ k := k.elim0
  weight _ := ⟨0, le_rfl, by norm_num⟩

theorem nonempty_intervalNodalSurface :
    Nonempty (IntervalNodalSurface intervalBoundary intervalBoundary) :=
  ⟨intervalDisc⟩

end QT.Witnesses.AlgebraicTopology.TQFT.TCFT.OpenCellular
