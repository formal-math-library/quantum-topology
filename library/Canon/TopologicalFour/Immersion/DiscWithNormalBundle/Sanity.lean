/-
Tests for discs with normal bundles and for the framings of their boundaries.
-/
import Canon.TopologicalFour.Immersion.DiscWithNormalBundle
import Canon.Lemmas.TopologicalFour.Immersion.FlatDisc
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for discs with normal bundles

* A disc with normal bundle is embedded; so a constant disc has none.
* A tube that induces the framing of a disc agrees with it on the boundary.
* In `D² × ℝ²` the flat disc has the identity as normal bundle, and this induces the framing of
  the flat disc; the tube twisted once along the boundary, `(x, v) ↦ (x, x v)`, has the same
  boundary circle and does not induce that framing.
-/

namespace TopologicalFour.DiscWithNormalBundleTests

open scoped Manifold ContDiff
open Set Filter Topology Metric
open FlatDisc

noncomputable section

section General

variable {M : Type*} [TopologicalSpace M]

/-- A disc with a normal bundle is embedded. -/
theorem isEmbedding {d : ClosedDisc → M} {e : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M}
    (h : IsDiscWithNormalBundle d e) : IsEmbedding d := by
  rw [show d = e ∘ fun x => (x, 0) from funext fun x => (h.2 x).symm]
  exact h.1.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- A constant disc has no normal bundle. -/
theorem not_isDiscWithNormalBundle_const (p : M)
    (e : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M) :
    ¬ IsDiscWithNormalBundle (fun _ => p) e := fun h => by
  have := (isEmbedding h).injective
    (a₁ := ClosedDisc.mk 0 (by simp)) (a₂ := ClosedDisc.mk 1 (by simp)) rfl
  simpa using congrArg ClosedDisc.val this

variable [ChartedSpace (EuclideanHalfSpace 4) M]

/-- A tube with the same framing has the same boundary circle, in the boundary. -/
theorem eq_on_boundary {f : ClosedDisc → M} {e : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M}
    (h : InducesSameFraming f e) {x : ClosedDisc} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    e (x, 0) = f x ∧ (𝓡∂ 4).IsBoundaryPoint (f x) := by
  obtain ⟨F, -, δ, hδ, h, -, hbd, hcore, h0, -⟩ := h
  have h1 := h0 (⟨x, hx⟩, ⟨0, mem_closedBall_self hδ.le⟩)
  have h2 := hcore 0 (⟨x, hx⟩, ⟨0, mem_closedBall_self hδ.le⟩) rfl
  exact ⟨h1.symm.trans h2, h2 ▸ hbd 0 _⟩

end General

/-- The identity frames the flat disc. -/
theorem isNormalFraming_param : IsNormalFraming (𝓡∂ 2) (𝓡∂ 4) core param := by
  refine ⟨param.contMDiff, fun p => ?_, fun x => rfl, isBoundaryPoint_param⟩
  rw [← param.mfderivToContinuousLinearEquiv_coe (x := p) (by simp)]
  exact (param.mfderivToContinuousLinearEquiv (by simp) p).bijective

/-- The flat disc has the identity as a normal bundle. -/
theorem isDiscWithNormalBundle_flat : IsDiscWithNormalBundle core param :=
  ⟨param.toHomeomorph.isOpenEmbedding, fun _ => rfl⟩

/-- The identity induces the framing of the flat disc. -/
theorem inducesSameFraming_flat : InducesSameFraming core param := by
  refine ⟨param, isNormalFraming_param, 1, one_pos,
    ⟨fun q => param (q.2.1.1, q.2.2.1), param.continuous.comp (by fun_prop)⟩,
    fun t => param.toHomeomorph.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal),
    fun t p => (isBoundaryPoint_param _).2 p.1.2, fun t p hp => ?_, fun p => rfl, fun p => rfl⟩
  change param (p.1.1, p.2.1) = param (p.1.1, 0)
  rw [hp]

/-- The twisted tube has the boundary circle of the flat disc. -/
theorem twisted_zero (x : ClosedDisc) : twisted (x, 0) = core x := by
  simp [twisted, core]

/-- The point of the circle over a point of norm one of the plane. -/
def direction {X : Type*} [TopologicalSpace X] (g : C(X, ℂ)) (hg : ∀ x, g x ≠ 0) : C(X, Circle) :=
  ⟨fun x => ⟨g x / (‖g x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hg x))])⟩,
    Continuous.subtype_mk (g.continuous.div (Complex.continuous_ofReal.comp g.continuous.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg x))) _⟩

/-- The point of the boundary of the disc over a point of the circle. -/
def rim (z : Circle) : {x : ClosedDisc // (𝓡∂ 2).IsBoundaryPoint x} :=
  ⟨ClosedDisc.mk z (le_of_eq (Circle.norm_coe z)),
    (ClosedDisc.isBoundaryPoint_iff _).2 (Circle.norm_coe z)⟩

theorem continuous_rim : Continuous rim :=
  Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- The fibre coordinate of a point of the flat model. -/
def fibre (m : Flat) : ℂ := toC (param.symm m).2

theorem continuous_fibre : Continuous fibre :=
  toC.continuous.comp (continuous_snd.comp param.symm.continuous)

theorem eq_core_of_fibre_eq_zero {m : Flat} (h : fibre m = 0) :
    m = core (param.symm m).1 := by
  have h2 : (param.symm m).2 = 0 := by simpa [fibre] using h
  calc m = param (param.symm m) := (param.apply_symm_apply m).symm
    _ = core (param.symm m).1 := by rw [core, ← h2]

/-- A normal framing of the flat disc takes small nonzero fibre vectors off the disc. -/
theorem exists_fibre_ne_zero {F : ClosedDisc × EuclideanSpace ℝ (Fin 2) → Flat}
    (hF : IsNormalFraming (𝓡∂ 2) (𝓡∂ 4) core F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x v, ‖v‖ ≤ ε → v ≠ 0 → fibre (F (x, v)) ≠ 0 := by
  have key : ∀ x₀ : ClosedDisc, ∀ᶠ p : ClosedDisc × EuclideanSpace ℝ (Fin 2) in 𝓝 (x₀, 0),
      p.2 ≠ 0 → fibre (F p) ≠ 0 := by
    intro x₀
    obtain ⟨U, hU, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hF.1 (x₀, 0)).of_le (by simp)) (hF.2.1 _).1
    have hc : ContinuousAt (fun p => ((param.symm (F p)).1, (0 : EuclideanSpace ℝ (Fin 2))))
        (x₀, 0) :=
      ((continuous_fst.comp (param.symm.continuous.comp hF.1.continuous)).prodMk
        continuous_const).continuousAt
    have hc0 : ((param.symm (F (x₀, 0))).1, (0 : EuclideanSpace ℝ (Fin 2))) = (x₀, 0) := by
      rw [hF.2.2.1, core, Diffeomorph.symm_apply_apply]
    rw [ContinuousAt, hc0] at hc
    filter_upwards [hU, hc hU] with p hp hp' hv h
    have hq : p = ((param.symm (F p)).1, 0) := hinj hp hp' <| by
      rw [hF.2.2.1]
      exact eq_core_of_fibre_eq_zero h
    exact hv (congrArg Prod.snd hq)
  have h := (isCompact_univ (X := ClosedDisc)).eventually_forall_of_forall_eventually
    (P := fun (v : EuclideanSpace ℝ (Fin 2)) (x : ClosedDisc) => v ≠ 0 → fibre (F (x, v)) ≠ 0)
    (x₀ := 0) fun x _ => (continuous_swap.tendsto ((0 : EuclideanSpace ℝ (Fin 2)), x)).eventually
      (key x)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, fun x v hv => hball ?_ x trivial⟩
  rw [dist_zero_right]
  linarith

/-- The tube twisted once does not induce the framing of the flat disc. -/
theorem not_inducesSameFraming_twisted : ¬ InducesSameFraming core twisted := by
  rintro ⟨F, hF, δ, hδ, h, hemb, hbd, hcore, h0, h1⟩
  obtain ⟨ε, hε, hne⟩ := exists_fibre_ne_zero hF
  set r : ℝ := min δ ε with hr
  have hr0 : 0 < r := lt_min hδ hε
  set u : EuclideanSpace ℝ (Fin 2) := toC.symm (r : ℂ) with hu
  have hnu : ‖u‖ = r := by rw [hu, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_of_nonneg hr0.le]
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hnu ▸ hr0)
  let w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ :=
    ⟨u, mem_closedBall_zero_iff.2 (hnu ▸ min_le_left _ _)⟩
  let L : C(unitInterval × Circle, ℂ) :=
    ⟨fun q => fibre (h (q.1, (rim q.2, w))),
      continuous_fibre.comp (h.continuous.comp
        (continuous_fst.prodMk ((continuous_rim.comp continuous_snd).prodMk continuous_const)))⟩
  have hL : ∀ q, L q ≠ 0 := by
    rintro ⟨t, z⟩ hz
    have hm := eq_core_of_fibre_eq_zero hz
    set m := h (t, (rim z, w)) with hmdef
    have hy : (𝓡∂ 2).IsBoundaryPoint (param.symm m).1 := by
      have := hbd t (rim z, w)
      rw [← hmdef, hm] at this
      exact (isBoundaryPoint_param (((param.symm m).1, 0))).1 this
    have heq := (hemb t).injective (a₁ := (rim z, w))
      (a₂ := (⟨_, hy⟩, ⟨0, mem_closedBall_self hδ.le⟩))
      (by
        show h (t, (rim z, w)) = h (t, (⟨_, hy⟩, ⟨0, _⟩))
        exact hm.trans (hcore t (⟨_, hy⟩, ⟨0, mem_closedBall_self hδ.le⟩) rfl).symm)
    exact hu0 (congrArg (fun p : _ × closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ => p.2.1) heq)
  let D : C(ClosedDisc, ℂ) :=
    ⟨fun x => fibre (F (x, u)),
      continuous_fibre.comp (hF.1.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hD : ∀ x, D x ≠ 0 := fun x => hne x u (hnu ▸ min_le_right _ _) hu0
  have hstart : ∀ z : Circle, direction L hL (0, z) = z := by
    intro z
    refine Subtype.ext ?_
    show fibre (h (0, (rim z, w))) / (‖fibre (h (0, (rim z, w)))‖ : ℂ) = (z : ℂ)
    rw [h0]
    simp [fibre, twisted, w, hu, rim, abs_of_pos hr0, Circle.norm_coe,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
  let inner : C(Circle, ClosedDisc) :=
    ⟨fun z => (rim z).1, continuous_subtype_val.comp continuous_rim⟩
  have hnull : ((direction D hD).comp inner).Nullhomotopic := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have hD2 : ContractibleSpace ClosedDisc :=
      Homeomorph.contractibleSpace (Y := closedBall (0 : ℂ) 1)
        { toFun := fun x => ⟨x.val, mem_closedBall_zero_iff.2 x.norm_val_le⟩
          invFun := fun z => ClosedDisc.mk z.1 (mem_closedBall_zero_iff.1 z.2)
          left_inv := fun x => rfl
          right_inv := fun z => rfl
          continuous_toFun := Continuous.subtype_mk ClosedDisc.continuous_val _
          continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
    exact ((id_nullhomotopic ClosedDisc).comp_right (direction D hD)).comp_left inner
  refine Circle.not_nullhomotopic_of_odd (ContinuousMap.id Circle) (fun z => rfl) ?_
  obtain ⟨c, ⟨K⟩⟩ := hnull
  refine ⟨c, ⟨(ContinuousMap.Homotopy.mk (direction L hL) hstart fun z => ?_).trans K⟩⟩
  refine Subtype.ext ?_
  show fibre (h (1, (rim z, w))) / (‖fibre (h (1, (rim z, w)))‖ : ℂ) = _
  rw [h1]
  rfl

/-- The identity is no normal bundle of a parallel disc. -/
theorem not_isDiscWithNormalBundle_parallel :
    ¬ IsDiscWithNormalBundle (fun x => shifted (x, 0)) param := fun h => by
  have := param.injective (h.2 (ClosedDisc.mk 0 (by simp)))
  simpa [shift] using congrArg (fun v : ClosedDisc × EuclideanSpace ℝ (Fin 2) => v.2 0) this

/-- The projection of `D² × ℝ²` to the flat disc is no normal bundle of it. -/
theorem not_isDiscWithNormalBundle_collapsed :
    ¬ IsDiscWithNormalBundle core (fun p => core p.1) := fun h => by
  have := h.1.injective (a₁ := (ClosedDisc.mk 0 (by simp), shift))
    (a₂ := (ClosedDisc.mk 0 (by simp), 0)) rfl
  simpa [shift] using congrArg (fun v : ClosedDisc × EuclideanSpace ℝ (Fin 2) => v.2 0) this

/-- A tube along another circle induces no framing of the flat disc. -/
theorem not_inducesSameFraming_shifted : ¬ InducesSameFraming core shifted := fun h => by
  have := param.injective
    (eq_on_boundary h (x := ClosedDisc.mk 1 (by simp)) (by simp [ClosedDisc.isBoundaryPoint_iff])).1
  simpa [shift] using congrArg (fun v : ClosedDisc × EuclideanSpace ℝ (Fin 2) => v.2 0) this

/-- A tube that leaves the boundary of the manifold induces no framing. -/
theorem not_inducesSameFraming_pushedIn : ¬ InducesSameFraming core pushedIn := by
  rintro ⟨F, -, δ, hδ, h, -, hbd, -, h0, -⟩
  let v : EuclideanSpace ℝ (Fin 2) := min δ 1 • EuclideanSpace.single 0 1
  have hpos : 0 < min δ 1 := lt_min hδ one_pos
  have hv : ‖v‖ = min δ 1 := by simp [v, norm_smul, abs_of_pos hpos]
  let p : {x : ClosedDisc // (𝓡∂ 2).IsBoundaryPoint x} ×
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ :=
    (rim 1, ⟨v, mem_closedBall_zero_iff.2 (hv ▸ min_le_left _ _)⟩)
  have hb := hbd 0 p
  rw [h0, pushedIn] at hb
  have h1 := (ClosedDisc.isBoundaryPoint_iff _).1 ((isBoundaryPoint_param _).1 hb)
  simp only [ClosedDisc.val_mk, p, rim, Circle.coe_one, mul_one, Complex.norm_real, pushFactor,
    hv, min_assoc, min_self] at h1
  rw [Real.norm_of_nonneg (by linarith [min_le_right δ 1])] at h1
  linarith

/-- A thinner tube induces the same framing. -/
theorem inducesSameFraming_thinner :
    InducesSameFraming core fun p => param (p.1, (1 / 2 : ℝ) • p.2) := by
  refine ⟨param, isNormalFraming_param, 1, one_pos,
    ⟨fun q => param (q.2.1.1, ((1 + (q.1 : ℝ)) / 2) • q.2.2.1),
      param.continuous.comp (by fun_prop)⟩,
    fun t => (Continuous.isClosedEmbedding (param.continuous.comp (by fun_prop))
      fun a b hab => ?_).isEmbedding,
    fun t p => (isBoundaryPoint_param _).2 p.1.2, fun t p hp => ?_, fun p => ?_, fun p => ?_⟩
  · have h := Prod.ext_iff.1 (param.injective hab)
    exact Prod.ext (Subtype.ext h.1)
      (Subtype.ext (smul_right_injective _ (by linarith [t.2.1] : ((1 + (t : ℝ)) / 2) ≠ 0) h.2))
  · change param (p.1.1, ((1 + (t : ℝ)) / 2) • p.2.1) = param (p.1.1, 0)
    rw [hp, smul_zero]
  · simp
  · simp

end

end TopologicalFour.DiscWithNormalBundleTests
