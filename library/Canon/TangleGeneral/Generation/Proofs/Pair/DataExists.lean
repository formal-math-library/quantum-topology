import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.Generation.Proofs.Pair.DataUnique
import Canon.TangleGeneral.Generation.Proofs.Pair.FormPoints
import Canon.TangleGeneral.Generation.Proofs.Pair.Member
import Canon.TangleGeneral.Generation.Proofs.Pair.Standard
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# A family with the form of a pair comes from pair data

An arc with the form of a pair of a marked family, reparametrised to unit horizontal speed and cut
to the times in the boxes, carries the framing of the family: the unit normals which end at the
upward vector, unsheared by the slope, are its turns, and their starts give the sign.

## Main definitions

* `TangleGeneral.Generation.PairArc.IsFormOf.unitArc`: the reparametrised arc.
* `TangleGeneral.Generation.PairArc.IsFormOf.toData`: the data.

## Main results

* `TangleGeneral.Generation.PairArc.IsFormOf.toMarked_toData`: every family with the form is
  that of data.
-/

open Set Filter Metric HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

namespace PairArc

variable (A : PairArc k l)

/-- The horizontal velocity at time `0` is smooth in the parameter. -/
theorem contDiff_dir_zero :
    ContDiff ℝ ∞ fun x ↦ A.dir (OpenCurve.simplexPoint x) 0 := by
  have hs : ContDiff ℝ ∞ fun x ↦ (OpenCurve.simplexPoint (l := l) x).1 :=
    contDiff_comp_simplexPoint (g := Subtype.val) ⟨id, contDiff_id, fun _ ↦ rfl⟩
  have h : ContDiff ℝ ∞ fun x ↦
      fderiv ℝ A.path (0, (OpenCurve.simplexPoint (l := l) x).1) (1, 0) :=
    contDiffOn_univ.1 (((A.smooth.fderiv_of_isOpen (m := ∞) A.isOpen_domain le_rfl).clm_apply
      contDiffOn_const).comp (contDiff_const.prodMk hs).contDiffOn fun x _ ↦ A.zero_mem _)
  refine contDiff_pi.2 fun i ↦ ?_
  convert contDiff_pi.1 h i.castSucc using 1
  funext x
  rw [dir, A.velocity_eq_fderiv (A.zero_mem _)]

/-- The horizontal velocity at time `0` is not zero. -/
theorem dir_zero_dotProduct_pos (s : ExtSimplex l) : 0 < A.dir s 0 ⬝ᵥ A.dir s 0 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun e ↦ ?_
  obtain ⟨ξ, hξ⟩ := A.forward s
  refine (hξ 0 (A.zero_mem s)).ne' ?_
  rw [show (fun i : Fin k ↦ deriv (fun u ↦ A.path (u, s.1) i.castSucc) 0) = A.dir s 0 from
    funext fun i ↦ (A.hasDerivAt_path (A.zero_mem s) i.castSucc).deriv,
    dotProduct_self_eq_zero.1 e.symm, dotProduct_zero]

/-- The horizontal speed on the extended simplex, at any last coordinates. -/
def speedAt (x : Fin (l + 1) → ℝ) : ℝ :=
  Real.sqrt (A.dir (OpenCurve.simplexPoint x) 0 ⬝ᵥ A.dir (OpenCurve.simplexPoint x) 0)

/-- It is positive. -/
theorem speedAt_pos (x : Fin (l + 1) → ℝ) : 0 < A.speedAt x :=
  Real.sqrt_pos.2 (A.dir_zero_dotProduct_pos _)

/-- It is smooth. -/
theorem contDiff_speedAt : ContDiff ℝ ∞ A.speedAt := by
  refine ContDiff.sqrt ?_ fun x ↦ (A.dir_zero_dotProduct_pos _).ne'
  exact ContDiff.sum fun i _ ↦ (contDiff_pi.1 A.contDiff_dir_zero i).mul
    (contDiff_pi.1 A.contDiff_dir_zero i)

namespace IsFormOf

variable {A} {σ : MarkedSimplex kk l} (hA : A.IsFormOf σ c)

/-- The point of the given arc of a time of the reparametrised one. -/
def timeMap (_ : A.IsFormOf σ c) (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ × (Fin (l + 1) → ℝ) :=
  ((A.speedAt q.2)⁻¹ * q.1, (OpenCurve.simplexPoint q.2).1)

include hA in
/-- It is smooth. -/
theorem contDiff_timeMap : ContDiff ℝ ∞ hA.timeMap :=
  (((A.contDiff_speedAt.comp contDiff_snd).inv fun _ ↦ (A.speedAt_pos _).ne').mul
    contDiff_fst).prodMk ((contDiff_comp_simplexPoint (g := Subtype.val)
      ⟨id, contDiff_id, fun _ ↦ rfl⟩).comp contDiff_snd)

/-- Over the extended simplex it scales the time. -/
theorem timeMap_val (v : ℝ) (s : ExtSimplex l) :
    hA.timeMap (v, s.1) = ((A.speedAt s.1)⁻¹ * v, s.1) := by
  simp [timeMap, OpenCurve.simplexPoint_val]

/-- The times of the reparametrised arc. -/
def unitDomain : Set (ℝ × (Fin (l + 1) → ℝ)) :=
  {q | hA.timeMap q ∈ A.domain ∧ A.path (hA.timeMap q) (Fin.last k) ∈
    Ioo ((σ.I (Fin.last k)).a 0 (OpenCurve.simplexPoint q.2))
      ((σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) (OpenCurve.simplexPoint q.2))}

/-- They are the scaled times in the box. -/
theorem mem_unitDomain_iff {v : ℝ} {s : ExtSimplex l} :
    (v, s.1) ∈ hA.unitDomain ↔ (A.speedAt s.1)⁻¹ * v ∈ A.boxTimes σ s := by
  rw [unitDomain, mem_ofPred_eq, hA.timeMap_val, hA.mem_boxTimes_iff]
  simp only [OpenCurve.simplexPoint_val]
  rfl

/-- The velocity of the reparametrised curves. -/
theorem hasDerivAt_timeMap {s : ExtSimplex l} {v : ℝ}
    (hv : (A.speedAt s.1)⁻¹ * v ∈ A.times s) (i : Fin (k + 1)) :
    HasDerivAt (fun u ↦ A.path (hA.timeMap (u, s.1)) i)
      ((A.speedAt s.1)⁻¹ * A.velocity s ((A.speedAt s.1)⁻¹ * v) i) v := by
  simp only [hA.timeMap_val]
  exact ((A.hasDerivAt_path hv i).comp v
    ((hasDerivAt_id' v).const_mul (A.speedAt s.1)⁻¹)).congr_deriv (by ring)

/-- **The arc of unit horizontal speed on the times in the boxes.** -/
def unitArc : PairArc k l where
  domain := hA.unitDomain
  path q := A.path (hA.timeMap q)
  isOpen_domain := by
    have h₁ : IsOpen (hA.timeMap ⁻¹' A.domain) :=
      A.isOpen_domain.preimage hA.contDiff_timeMap.continuous
    have h₂ : ContinuousOn (fun q ↦ A.path (hA.timeMap q) (Fin.last k))
        (hA.timeMap ⁻¹' A.domain) := (contDiffOn_pi.1 A.smooth _).continuousOn.comp
      hA.contDiff_timeMap.continuous.continuousOn fun _ hq ↦ hq
    have ha : Continuous fun q : ℝ × (Fin (l + 1) → ℝ) ↦
        (σ.I (Fin.last k)).a 0 (OpenCurve.simplexPoint q.2) :=
      ((contDiff_comp_simplexPoint ((σ.I _).smooth_a _)).continuous).comp continuous_snd
    have hb : Continuous fun q : ℝ × (Fin (l + 1) → ℝ) ↦
        (σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) (OpenCurve.simplexPoint q.2) :=
      ((contDiff_comp_simplexPoint ((σ.I _).smooth_b _)).continuous).comp continuous_snd
    refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
    filter_upwards [h₁.mem_nhds hq.1,
      ha.continuousAt.eventually_lt (h₂.continuousAt (h₁.mem_nhds hq.1)) hq.2.1,
      (h₂.continuousAt (h₁.mem_nhds hq.1)).eventually_lt hb.continuousAt hq.2.2]
      with q' hd hlo hhi using ⟨hd, hlo, hhi⟩
  zero_mem s := hA.mem_unitDomain_iff.2 (by rw [mul_zero]; exact hA.zero_mem_boxTimes s)
  ordConnected s := ⟨fun u hu w hw v hv ↦ hA.mem_unitDomain_iff.2
    ((hA.ordConnected_boxTimes s).out (hA.mem_unitDomain_iff.1 hu) (hA.mem_unitDomain_iff.1 hw)
      ⟨mul_le_mul_of_nonneg_left hv.1 (inv_pos.2 (A.speedAt_pos _)).le,
        mul_le_mul_of_nonneg_left hv.2 (inv_pos.2 (A.speedAt_pos _)).le⟩)⟩
  bounded s₀ := by
    obtain ⟨R, hR⟩ := A.bounded s₀
    refine ⟨|R| * (A.speedAt s₀.1 + 1), ?_⟩
    filter_upwards [hR, (A.contDiff_speedAt.continuous.comp
      continuous_subtype_val).continuousAt.eventually_lt_const
        (lt_add_one (A.speedAt s₀.1))] with s hs hρ v hv
    have h := hs _ (hA.mem_unitDomain_iff.1 hv).1
    have hp := A.speedAt_pos s.1
    rw [abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp] at h
    exact h.trans ((mul_comm _ _).trans_le
      (mul_le_mul (le_abs_self R) hρ.le hp.le (abs_nonneg R)))
  smooth := A.smooth.comp hA.contDiff_timeMap.contDiffOn fun _ hq ↦ hq.1
  speed s v hv := by
    have hv' := (hA.mem_unitDomain_iff.1 hv).1
    have h0 : (A.speedAt s.1)⁻¹ * 0 ∈ A.times s := by rw [mul_zero]; exact A.zero_mem s
    simp only [(hA.hasDerivAt_timeMap hv' _).deriv, (hA.hasDerivAt_timeMap h0 _).deriv, mul_zero,
      mul_pow, ← Finset.mul_sum]
    have h := A.speed s _ hv'
    simp only [(A.hasDerivAt_path hv' _).deriv,
      (A.hasDerivAt_path (show (0 : ℝ) ∈ A.times s from A.zero_mem s) _).deriv] at h
    rw [h]
  forward s := by
    obtain ⟨ξ, hξ⟩ := A.forward s
    refine ⟨ξ, fun v hv ↦ ?_⟩
    have hv' := (hA.mem_unitDomain_iff.1 hv).1
    have h := hξ _ hv'
    simp only [(A.hasDerivAt_path hv' _).deriv] at h
    simp only [(hA.hasDerivAt_timeMap hv' _).deriv]
    rw [show (fun i : Fin k ↦ (A.speedAt s.1)⁻¹ *
        A.velocity s ((A.speedAt s.1)⁻¹ * v) i.castSucc) = (A.speedAt s.1)⁻¹ •
          fun i : Fin k ↦ A.velocity s ((A.speedAt s.1)⁻¹ * v) i.castSucc from rfl,
      dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 (A.speedAt_pos _)) h

/-- The velocity of the reparametrised arc. -/
theorem velocity_unitArc {s : ExtSimplex l} {v : ℝ} (hv : v ∈ hA.unitArc.times s) :
    hA.unitArc.velocity s v = (A.speedAt s.1)⁻¹ • A.velocity s ((A.speedAt s.1)⁻¹ * v) :=
  funext fun i ↦ (hA.unitArc.hasDerivAt_path hv i).unique
    (hA.hasDerivAt_timeMap (hA.mem_unitDomain_iff.1 hv).1 i)

/-- The curves of the reparametrised arc. -/
theorem path_unitArc (v : ℝ) (s : ExtSimplex l) :
    hA.unitArc.path (v, s.1) = A.path ((A.speedAt s.1)⁻¹ * v, s.1) :=
  congrArg A.path (hA.timeMap_val v s)

/-- The height of the reparametrised arc is a pair profile. -/
theorem profile_unitArc (s : ExtSimplex l) :
    IsPairProfile (hA.unitArc.times s) ((σ.I (Fin.last k)).a 0 s)
      ((σ.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
      ((σ.I (Fin.last k)).a (c (Fin.last k)).succ s)
      ((σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) (hA.unitArc.height s) := by
  have hD := A.isOpen_times s
  have hgap := levels_lt (I := σ.I) (c := c) (s := s)
  have hlev := (hA.profile s).restrict_levels hD (A.ordConnected s) (A.zero_mem s) hgap.1 hgap.2
  have hset : A.times s ∩ A.height s ⁻¹' Ioo ((σ.I (Fin.last k)).a 0 s)
      ((σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) = A.boxTimes σ s :=
    Set.ext fun v ↦ (hA.mem_boxTimes_iff s).symm
  rw [hset] at hlev
  have h := hlev.comp_mul (inv_pos.2 (A.speedAt_pos s.1))
  rw [show ((A.speedAt s.1)⁻¹ * ·) ⁻¹' A.boxTimes σ s = hA.unitArc.times s from
    Set.ext fun v ↦ hA.mem_unitDomain_iff.symm] at h
  rwa [show hA.unitArc.height s = fun v ↦ A.height s ((A.speedAt s.1)⁻¹ * v) from
    funext fun v ↦ congrFun (hA.path_unitArc v s) (Fin.last k)]

/-- The horizontal speed of the reparametrised arc is one. -/
theorem unit_unitArc (s : ExtSimplex l) : hA.unitArc.dir s 0 ⬝ᵥ hA.unitArc.dir s 0 = 1 := by
  have h : hA.unitArc.dir s 0 = (A.speedAt s.1)⁻¹ • A.dir s 0 := funext fun i ↦ by
    rw [PairArc.dir, hA.velocity_unitArc (hA.unitArc.zero_mem s), mul_zero]
    rfl
  have hsp : A.speedAt s.1 * A.speedAt s.1 = A.dir s 0 ⬝ᵥ A.dir s 0 := by
    rw [speedAt, OpenCurve.simplexPoint_val]
    exact Real.mul_self_sqrt (A.dir_zero_dotProduct_pos s).le
  rw [h, smul_dotProduct, dotProduct_smul, ← hsp, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_mul_mul_comm, inv_mul_cancel₀ (A.speedAt_pos _).ne', one_mul]

/-- The point of the family at a time of the reparametrised arc. -/
theorem mem_unitArc {s : ExtSimplex l} {v : ℝ} (hv : v ∈ hA.unitArc.times s) :
    ((0, hA.unitArc.path (v, s.1), s) : Total 0 (k + 1) l) ∈ σ.M := by
  rw [hA.path_unitArc]
  exact hA.mem_of_mem_boxTimes s (hA.mem_unitDomain_iff.1 hv)

/-- The times and parameters of the reparametrised arc. -/
def unitPoints : Set (ℝ × ExtSimplex l) :=
  {p | p.1 ∈ hA.unitArc.times p.2}

/-- The point of a member at a time and parameter. -/
def pointAt : C(hA.unitPoints, MemberPoint σ.toTangSimplex) :=
  ⟨fun p ↦ ⟨(euclid 0 (k + 1) (0, hA.unitArc.path (p.1.1, p.1.2.1)), p.1.2),
      euclid_mem_fibre (hA.mem_unitArc p.2)⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ((euclid 0 (k + 1)).continuous.comp
      (continuous_const.prodMk ?_)) (continuous_snd.comp continuous_subtype_val)) _
    exact hA.unitArc.smooth.continuousOn.comp_continuous ((continuous_fst.comp
      continuous_subtype_val).prodMk (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val))) fun p ↦ p.2⟩

/-- The coordinates of the unit normal of the framing at a time and parameter. -/
def liftAt (p : hA.unitPoints) (t : unitInterval) : Fin (k + 1) → ℝ :=
  fun i ↦ (tangentLift σ.toTangSimplex (hA.pointAt p, t) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)

/-- The velocity at a time and parameter. -/
def velocityAt (p : hA.unitPoints) : Fin (k + 1) → ℝ :=
  hA.unitArc.velocity p.1.2 p.1.1

/-- It is continuous. -/
theorem continuous_velocityAt : Continuous hA.velocityAt :=
  hA.unitArc.continuousOn_velocity.comp_continuous continuous_subtype_val fun p ↦ p.2

/-- The unit normals are continuous. -/
theorem continuous_liftAt :
    Continuous fun q : hA.unitPoints × unitInterval ↦ hA.liftAt q.1 q.2 :=
  continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp
    ((tangentLift σ.toTangSimplex).continuous.comp
      ((hA.pointAt.continuous.comp continuous_fst).prodMk continuous_snd)))

/-- The unit normal starts along the velocity. -/
theorem exists_velocityAt_eq (p : hA.unitPoints) :
    ∃ a : ℝ, a ≠ 0 ∧ hA.velocityAt p = a • hA.liftAt p 0 := by
  have hv' := hA.mem_unitDomain_iff.1 p.2
  let x : Total 0 (k + 1) l := (0, A.path ((A.speedAt p.1.2.1)⁻¹ * p.1.1, p.1.2.1), p.1.2)
  have hx : x ∈ σ.M := hA.mem_of_mem_boxTimes p.1.2 hv'
  obtain ⟨hc, hd⟩ := hA.isCurveAt (x := x) hv' rfl
  have hm : euclid 0 (k + 1) (0, A.velocity p.1.2 ((A.speedAt p.1.2.1)⁻¹ * p.1.1)) ∈
      tangentSpace (fibre σ.M p.1.2) (hA.pointAt p).1.1 := by
    have h := (σ.toTangSimplex.tangentSpace_fibre_eq hx).ge ⟨_, hc.mem_verticalSpace, rfl⟩
    rw [hd] at h
    change _ ∈ tangentSpace (fibre σ.M p.1.2)
      (euclid 0 (k + 1) (0, hA.unitArc.path (p.1.1, p.1.2.1)))
    rw [hA.path_unitArc]
    exact h
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
    ((tangentSpace_eq_span_tangentLift σ.toTangSimplex (hA.pointAt p)).le hm)
  have he : hA.velocityAt p = ((A.speedAt p.1.2.1)⁻¹ * b) • hA.liftAt p 0 := by
    rw [velocityAt, hA.velocity_unitArc p.2, mul_smul]
    refine congrArg ((A.speedAt p.1.2.1)⁻¹ • ·) (funext fun i ↦ ?_)
    exact (congrArg (fun w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ w (Sum.inr i)) hb).symm
  exact ⟨_, fun h0 ↦ hA.unitArc.velocity_ne_zero p.2 (by
    rw [← velocityAt, he, h0, zero_smul]), he⟩

/-- The pairing of the start of the unit normal with the velocity. -/
def pairing (p : hA.unitPoints) : ℝ :=
  hA.liftAt p 0 ⬝ᵥ hA.velocityAt p

/-- It is continuous. -/
theorem continuous_pairing : Continuous hA.pairing :=
  ((hA.continuous_liftAt.comp (continuous_id.prodMk continuous_const))).dotProduct
    hA.continuous_velocityAt

/-- It does not vanish. -/
theorem pairing_ne_zero (p : hA.unitPoints) : hA.pairing p ≠ 0 := fun e ↦ by
  obtain ⟨a, ha, he⟩ := hA.exists_velocityAt_eq p
  rw [pairing, he, dotProduct_smul, smul_eq_mul, mul_eq_zero] at e
  have h0 := dotProduct_self_eq_zero.1 (e.resolve_left ha)
  exact hA.unitArc.velocity_ne_zero p.2 (by
    change hA.velocityAt p = 0
    rw [he, h0, smul_zero])

/-- The point at time `0`. -/
def centreAt (s : ExtSimplex l) : hA.unitPoints :=
  ⟨(0, s), hA.unitArc.zero_mem s⟩

open Classical in
/-- The sign of the framing against the arc. -/
def sign : Bool :=
  decide (0 < hA.pairing (hA.centreAt (ExtSimplex.vertex 0)))

/-- **The pairing has one sign.** -/
theorem pairing_pos_iff (p : hA.unitPoints) : 0 < hA.pairing p ↔ hA.sign = true := by
  rw [sign, decide_eq_true_iff]
  have := ExtSimplex.preconnectedSpace l
  have hcentre : Continuous fun s ↦ hA.pairing (hA.centreAt s) :=
    hA.continuous_pairing.comp ((continuous_const.prodMk continuous_id).subtype_mk _)
  have key : ∀ s : ExtSimplex l, 0 < hA.pairing (hA.centreAt s) ↔
      0 < hA.pairing (hA.centreAt (ExtSimplex.vertex 0)) := fun s ↦ by
    constructor <;> intro h <;> by_contra h' <;>
      [obtain ⟨z, hz⟩ := intermediate_value_univ (ExtSimplex.vertex 0) s hcentre
          ⟨not_lt.1 h', h.le⟩;
       obtain ⟨z, hz⟩ := intermediate_value_univ s (ExtSimplex.vertex 0) hcentre
          ⟨not_lt.1 h', h.le⟩] <;> exact hA.pairing_ne_zero _ hz
  rw [← key p.1.2]
  have hpre : IsPreconnected (hA.unitArc.times p.1.2) :=
    (hA.unitArc.ordConnected p.1.2).isPreconnected
  have := Subtype.preconnectedSpace hpre
  have hline : Continuous fun v : hA.unitArc.times p.1.2 ↦ hA.pairing ⟨(v.1, p.1.2), v.2⟩ :=
    hA.continuous_pairing.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  constructor <;> intro h <;> by_contra h'
  · obtain ⟨z, hz⟩ := intermediate_value_univ
      (⟨0, hA.unitArc.zero_mem _⟩ : hA.unitArc.times p.1.2) ⟨p.1.1, p.2⟩ hline
        ⟨not_lt.1 h', h.le⟩
    exact hA.pairing_ne_zero _ hz
  · obtain ⟨z, hz⟩ := intermediate_value_univ
      (⟨p.1.1, p.2⟩ : hA.unitArc.times p.1.2) ⟨0, hA.unitArc.zero_mem _⟩ hline
        ⟨not_lt.1 h', h.le⟩
    exact hA.pairing_ne_zero _ hz

/-- The velocity is the signed length times the start of the unit normal. -/
theorem liftAt_zero_eq (p : hA.unitPoints) :
    ‖boxVector (hA.velocityAt p)‖ • hA.liftAt p 0 = orientation hA.sign • hA.velocityAt p := by
  obtain ⟨a, ha, he⟩ := hA.exists_velocityAt_eq p
  have hsphere : boxVector (hA.liftAt p 0) =
      (tangentLift σ.toTangSimplex (hA.pointAt p, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) :=
    boxVector_eq _
  have hnorm : ‖boxVector (hA.velocityAt p)‖ = |a| := by
    rw [he, ← boxVectorL_apply, map_smul, boxVectorL_apply, norm_smul, hsphere,
      norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  have hpos : 0 < hA.liftAt p 0 ⬝ᵥ hA.liftAt p 0 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun e ↦
      hA.unitArc.velocity_ne_zero p.2 (show hA.velocityAt p = 0 by
        rw [he, dotProduct_self_eq_zero.1 e.symm, smul_zero])
  have hsign : orientation hA.sign * a = |a| := by
    have h := hA.pairing_pos_iff p
    rw [pairing, he, dotProduct_smul, smul_eq_mul, mul_pos_iff_of_pos_right hpos] at h
    rcases ha.lt_or_gt with hlt | hgt
    · rw [Bool.eq_false_iff.2 fun e ↦ hlt.not_gt (h.2 e), abs_of_neg hlt, orientation]
      simp
    · rw [h.1 hgt, abs_of_pos hgt, orientation]
      simp
  rw [hnorm, he, smul_smul, hsign]

/-- The turn at a time and parameter. -/
def turnVector (p : hA.unitPoints) (t : unitInterval) : Fin (k + 1) → ℝ :=
  shear (hA.unitArc.dir p.1.2 p.1.1) (-hA.unitArc.rise p.1.2 p.1.1) t
    (((1 - (t : ℝ)) * ‖boxVector (hA.velocityAt p)‖ + t) • hA.liftAt p t)

/-- The scale of the unit normal is positive. -/
theorem scale_pos (p : hA.unitPoints) (t : unitInterval) :
    0 < (1 - (t : ℝ)) * ‖boxVector (hA.velocityAt p)‖ + t := by
  have hV : 0 < ‖boxVector (hA.velocityAt p)‖ := norm_pos_iff.2 fun e ↦
    hA.unitArc.velocity_ne_zero p.2 (funext fun i ↦ congrArg (fun w ↦ w (Sum.inr i)) e)
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]; simpa using hV
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hV.le) h

/-- The turns vanish nowhere. -/
theorem turnVector_ne_zero (p : hA.unitPoints) (t : unitInterval) : hA.turnVector p t ≠ 0 := by
  refine shear_ne_zero _ _ _ (smul_ne_zero (hA.scale_pos p t).ne' fun e ↦ ?_)
  refine ne_of_mem_sphere (tangentLift σ.toTangSimplex (hA.pointAt p, t)).2 one_ne_zero ?_
  rw [← boxVector_eq (tangentLift σ.toTangSimplex (hA.pointAt p, t) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))]
  change boxVector (hA.liftAt p t) = 0
  rw [e, ← boxVectorL_apply, map_zero]

/-- The turns are continuous. -/
theorem continuous_turnVector :
    Continuous fun q : hA.unitPoints × unitInterval ↦ hA.turnVector q.1 q.2 := by
  have hv : Continuous fun q : hA.unitPoints × unitInterval ↦ hA.velocityAt q.1 :=
    hA.continuous_velocityAt.comp continuous_fst
  have ht : Continuous fun q : hA.unitPoints × unitInterval ↦ (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine continuousOn_univ.1 (continuousOn_shear
    (continuous_pi fun i : Fin k ↦ (continuous_apply i.castSucc).comp hv).continuousOn
    ((continuous_apply (Fin.last k)).comp hv).neg.continuousOn ht.continuousOn ?_)
  have hn : Continuous fun q : hA.unitPoints × unitInterval ↦
      ‖boxVector (hA.velocityAt q.1)‖ := ((boxVectorL k).continuous.comp hv).norm
  exact ((((continuous_const.sub ht).mul hn).add ht).smul hA.continuous_liftAt).continuousOn

open Classical in
/-- The marks along the arc. -/
def markVector (q : ℝ × ExtSimplex l) : Fin (k + 1) → ℝ :=
  if h : q ∈ hA.unitPoints then σ.markAt (hA.mem_unitArc h) else 0

open Classical in
/-- The turns along the arc. -/
def turnAlong (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  if h : (q.1, q.2.1) ∈ hA.unitPoints then hA.turnVector ⟨_, h⟩ q.2.2 else 0

/-- **The data of a family with the form.** -/
def toData : PairData kk c l where
  I := σ.I
  arc := hA.unitArc
  cell s v hv i := by
    rw [hA.path_unitArc]
    exact hA.cell s _ (hA.mem_unitDomain_iff.1 hv).1 i
  profile := hA.profile_unitArc
  unit := hA.unit_unitArc
  up := hA.sign
  turn := hA.turnAlong
  continuousOn_turn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hA.continuous_turnVector.comp ((((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
        fun q ↦ q.2).prodMk (continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val)))).congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, turnAlong, Function.comp_apply]
    rw [dif_pos (show (q.1.1, q.1.2.1) ∈ hA.unitPoints from q.2)]
  turn_ne_zero q hq := by
    rw [turnAlong, dif_pos (show (q.1, q.2.1) ∈ hA.unitPoints from hq)]
    exact hA.turnVector_ne_zero _ _
  turn_zero s v hv := by
    rw [turnAlong, dif_pos (show (v, s) ∈ hA.unitPoints from hv)]
    let p : hA.unitPoints := ⟨(v, s), hv⟩
    change shear (hA.unitArc.dir s v) (-hA.unitArc.rise s v) (0 : unitInterval)
      (((1 - ((0 : unitInterval) : ℝ)) * ‖boxVector (hA.velocityAt p)‖ + (0 : unitInterval)) •
        hA.liftAt p 0) = _
    rw [Icc.coe_zero, sub_zero, one_mul, add_zero, hA.liftAt_zero_eq, shear_smul,
      show hA.velocityAt p = shear (hA.unitArc.dir s v) (hA.unitArc.rise s v) 0
        (Fin.snoc (α := fun _ ↦ ℝ) (hA.unitArc.dir s v) 0) from by
        rw [shear_snoc _ _ ((hA.unitArc.dir_dotProduct_self hv).trans (hA.unit_unitArc s)),
          PairArc.snoc_dir_rise]
        rfl, shear_neg_shear]
  turn_one s v hv := by
    rw [turnAlong, dif_pos (show (v, s) ∈ hA.unitPoints from hv)]
    simp only [turnVector, Icc.coe_one, sub_self, zero_mul, zero_add, one_smul, shear_one]
    funext i
    change (tangentLift σ.toTangSimplex (_, 1) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
      (Sum.inr i) = _
    rw [tangentLift_one]
    simp [upward, Pi.single_apply]
  mark := hA.markVector
  continuousOn_mark := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (σ.mark.continuous.comp hA.pointAt.continuous).congr fun q ↦ ?_
    change σ.mark (hA.pointAt ⟨q.1, q.2⟩) = hA.markVector q.1
    rw [markVector, dif_pos (show q.1 ∈ hA.unitPoints from q.2)]
    rfl
  mark_pos s v hv := by
    rw [markVector, dif_pos (show (v, s) ∈ hA.unitPoints from hv), hA.velocity_unitArc hv,
      dotProduct_smul, smul_eq_mul]
    refine mul_pos (inv_pos.2 (A.speedAt_pos _)) ?_
    have hv' := hA.mem_unitDomain_iff.1 hv
    exact (hA.mark s _ hv'.1 (hA.mem_of_mem_boxTimes s hv')).trans_eq (congrArg (· ⬝ᵥ _)
      (congrArg σ.mark (Subtype.ext (Prod.ext (congrArg (fun y ↦ euclid 0 (k + 1) (0, y))
        (hA.path_unitArc v s).symm) rfl))))

/-- **The data give the family.** -/
theorem toMarked_toData : hA.toData.toMarked = σ := by
  have hM : hA.toData.openCurve.carrier = σ.M := Set.ext fun x ↦ by
    rw [hA.toData.mem_carrier_iff, hA.carrier]
    refine and_congr_right fun hbox ↦ ⟨?_, ?_⟩
    · rintro ⟨v, hv, e⟩
      exact ⟨_, (hA.mem_unitDomain_iff.1 hv).1, (hA.path_unitArc v x.2.2).symm.trans e⟩
    · rintro ⟨v, hv, e⟩
      refine ⟨A.speedAt x.2.2.1 * v, hA.mem_unitDomain_iff.2 ?_, ?_⟩
      · rw [inv_mul_cancel_left₀ (A.speedAt_pos _).ne']
        exact ⟨hv, e.symm ▸ hbox⟩
      · refine (hA.path_unitArc _ x.2.2).trans ?_
        rw [inv_mul_cancel_left₀ (A.speedAt_pos _).ne']
        exact e
  have htime : ∀ (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l),
      q.1 ∈ fibre hA.toData.openCurve.carrier q.2 →
      ∃ h : (hA.toData.time (fun i ↦ q.1 (Sum.inr i), q.2), q.2) ∈ hA.unitPoints,
        (hA.pointAt ⟨_, h⟩).1 = q := fun q hq ↦ by
    obtain ⟨-, v, hv, e⟩ :=
      (hA.toData.mem_carrier_iff (fun i ↦ q.1 (Sum.inl i), fun i ↦ q.1 (Sum.inr i), q.2)).1 hq
    have ht : hA.toData.time (fun i ↦ q.1 (Sum.inr i), q.2) = v := by
      rw [show (fun i ↦ q.1 (Sum.inr i)) = hA.toData.arc.path (v, q.2.1) from e.symm]
      exact hA.toData.time_path hv
    refine ⟨ht ▸ hv, Prod.ext ?_ rfl⟩
    change euclid 0 (k + 1)
      (0, hA.unitArc.path (hA.toData.time (fun i ↦ q.1 (Sum.inr i), q.2), q.2.1)) = q.1
    rw [ht, show hA.unitArc.path (v, q.2.1) = fun i ↦ q.1 (Sum.inr i) from e]
    exact (euclid 0 (k + 1)).apply_symm_apply q.1 |>.trans rfl |> fun h ↦ by
      ext (i | i)
      · exact i.elim0
      · rfl
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext rfl hM)
    fun s v hv hv' t ↦ ?_) fun q hq hq' ↦ ?_
  · obtain ⟨hp, he⟩ := htime (v, s) hv
    change Curve.normalPlane (hA.toData.openCurve.boxVector_line_ne_zero (q := (v, s)) hv t) =
      framingPlanes σ.toTangSimplex (⟨(v, s), hv'⟩, t)
    rw [← orthHyperplane_tangentLift σ.toTangSimplex (⟨(v, s), hv'⟩, t)]
    refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      (Curve.normalPlane _).2.1 (orthHyperplane _ _).2.1).2 ?_)
    refine (Curve.toSubmodule_normalPlane _).trans (Eq.trans ?_
      (toSubmodule_orthHyperplane _ _).symm)
    let p : hA.unitPoints := ⟨(hA.toData.time (fun i ↦ v (Sum.inr i), s), s), hp⟩
    have hline : hA.toData.openCurve.line
        (hA.toData.openCurve.coord (fun i ↦ v (Sum.inr i), s), s, t) =
        ((1 - (t : ℝ)) * ‖boxVector (hA.velocityAt p)‖ + t) • hA.liftAt p t := by
      change shear (hA.unitArc.dir s p.1.1) (hA.unitArc.rise s p.1.1) t
        (hA.turnAlong (p.1.1, s, t)) = _
      rw [turnAlong, dif_pos (show (p.1.1, s) ∈ hA.unitPoints from hp)]
      simp only [turnVector]
      have h := shear_neg_shear (hA.unitArc.dir s p.1.1) (-hA.unitArc.rise s p.1.1) (t : ℝ)
        (((1 - (t : ℝ)) * ‖boxVector (hA.velocityAt p)‖ + t) • hA.liftAt p t)
      rw [neg_neg] at h
      exact h
    have hlift : boxVector (hA.liftAt p t) = (tangentLift σ.toTangSimplex (⟨(v, s), hv'⟩, t) :
        EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) := (boxVector_eq _).trans
      (congrArg (fun z ↦ (tangentLift σ.toTangSimplex (z, t) :
        EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))) (Subtype.ext he))
    change (ℝ ∙ boxVector (hA.toData.openCurve.line _))ᗮ = _
    rw [hline, ← boxVectorL_apply, map_smul, boxVectorL_apply,
      Submodule.span_singleton_smul_eq (Ne.isUnit (hA.scale_pos p t).ne'), hlift]
  · obtain ⟨hp, he⟩ := htime q hq
    change hA.markVector (_, q.2) = _
    rw [markVector, dif_pos hp]
    exact congrArg σ.mark (Subtype.ext he)

end IsFormOf

end PairArc

end TangleGeneral.Generation
