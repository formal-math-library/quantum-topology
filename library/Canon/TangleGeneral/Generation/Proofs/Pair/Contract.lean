import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.TangleGeneral.ContractPath
import Canon.TangleGeneral.Generation.Proofs.Pair.Form

/-!
# Contracting a pair arc to straight lines

The horizontal part of a pair arc is rescaled about its point at time `0`, keeping the times and
the heights. The stretch and the scale may depend smoothly on the parameters, and the arc may be
pulled back along a smooth map of parameters, so homotopies are arcs over more parameters. At
stretch and scale `1` the arc is the given one; at scale `0` it is straight.

## Main definitions

* `TangleGeneral.Generation.Shrinking`: a map of parameters with a stretch and a scale.
* `TangleGeneral.Generation.PairArc.contract`: the rescaled arc.

## Main results

* `TangleGeneral.Generation.PairArc.contract_path_of_one`, `contract_path_of_scale_zero`.
* `TangleGeneral.Generation.PairArc.velocity_contract_castSucc`: the velocity.
-/

open Set Filter HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ}

/-- A smooth map of parameters together with a positive stretch and a scale between `0` and
`1`. -/
structure Shrinking (l m : ℕ) where
  /-- The map of parameters. -/
  param : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ
  /-- The stretch. -/
  stretch : (Fin (m + 1) → ℝ) → ℝ
  /-- The scale of the times. -/
  scale : (Fin (m + 1) → ℝ) → ℝ
  /-- The map of parameters is smooth. -/
  smooth_param : ContDiff ℝ ∞ param
  /-- It maps the extended simplex into the extended simplex. -/
  sum_param : ∀ s : ExtSimplex m, ∑ i, param s.1 i = 1
  /-- The stretch is smooth. -/
  smooth_stretch : ContDiff ℝ ∞ stretch
  /-- The stretch is positive. -/
  stretch_pos : ∀ x, 0 < stretch x
  /-- The scale is smooth. -/
  smooth_scale : ContDiff ℝ ∞ scale
  /-- The scale is between `0` and `1`. -/
  scale_mem : ∀ x, scale x ∈ Icc (0 : ℝ) 1

namespace Shrinking

variable (p : Shrinking l m)

/-- The map of extended simplices. -/
def map (s : ExtSimplex m) : ExtSimplex l :=
  ⟨p.param s.1, p.sum_param s⟩

/-- It is continuous. -/
theorem continuous_map : Continuous p.map :=
  (p.smooth_param.continuous.comp continuous_subtype_val).subtype_mk _

end Shrinking

namespace PairArc

variable (A : PairArc k l)

/-- The horizontal part of the curves. -/
def horizontal (q : ℝ × (Fin (l + 1) → ℝ)) : Fin k → ℝ :=
  fun i ↦ A.path q i.castSucc

/-- The part of the domain joined to time `0` inside it. -/
def starDomain : Set (ℝ × (Fin (l + 1) → ℝ)) :=
  {q | ∀ a ∈ Icc (0 : ℝ) 1, (a * q.1, q.2) ∈ A.domain}

/-- It is open. -/
theorem isOpen_starDomain : IsOpen A.starDomain := by
  refine isOpen_iff_eventually.2 fun q hq ↦
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha ↦ ?_
  have hc : Continuous fun z : (ℝ × (Fin (l + 1) → ℝ)) × ℝ ↦ (z.2 * z.1.1, z.1.2) := by
    fun_prop
  exact (hc.tendsto (q, a)).eventually (A.isOpen_domain.mem_nhds (hq a ha))

/-- It lies in the domain. -/
theorem starDomain_subset : A.starDomain ⊆ A.domain := fun q hq ↦ by
  simpa using hq 1 (right_mem_Icc.2 zero_le_one)

/-- It contains with each point the segment to time `0`. -/
theorem mul_mem_starDomain :
    ∀ q ∈ A.starDomain, ∀ a ∈ Icc (0 : ℝ) 1, (a * q.1, q.2) ∈ A.starDomain :=
  fun q hq a ha b hb ↦ by
    simpa [mul_assoc] using hq (b * a) ⟨mul_nonneg hb.1 ha.1, mul_le_one₀ hb.2 ha.1 ha.2⟩

/-- The times over the extended simplex lie in it. -/
theorem mem_starDomain {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    (v, s.1) ∈ A.starDomain := fun _ ha ↦
  mul_mem_of_ordConnected (A.ordConnected s) (A.zero_mem s) hv ha

/-- The horizontal part is smooth there. -/
theorem contDiffOn_horizontal : ContDiffOn ℝ ∞ A.horizontal A.starDomain :=
  (contDiffOn_pi.2 fun (i : Fin k) ↦ contDiffOn_pi.1 A.smooth i.castSucc).mono A.starDomain_subset

/-- Its derivative in the time is the horizontal velocity. -/
theorem fderiv_horizontal {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    fderiv ℝ A.horizontal (v, s.1) (1, 0) = fun i ↦ A.velocity s v i.castSucc := by
  have h := ((A.contDiffOn_horizontal.differentiableOn (by simp) _
    (A.mem_starDomain hv)).differentiableAt (A.isOpen_starDomain.mem_nhds
      (A.mem_starDomain hv))).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_id v).prodMk (hasDerivAt_const v s.1))
  funext i
  exact (hasDerivAt_pi.1 h i).unique (A.hasDerivAt_path hv i.castSucc)

/-- The horizontal speed. -/
def horizontalSpeed (s : ExtSimplex l) : ℝ :=
  Real.sqrt (∑ i : Fin k, A.velocity s 0 i.castSucc ^ 2)

/-- It bounds every horizontal velocity. -/
theorem norm_fderiv_horizontal_le {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    ‖fderiv ℝ A.horizontal (v, s.1) (1, 0)‖ ≤ A.horizontalSpeed s := by
  have he : ∑ i : Fin k, A.velocity s v i.castSucc ^ 2 =
      ∑ i : Fin k, A.velocity s 0 i.castSucc ^ 2 := by
    have h := A.speed s v hv
    simpa only [(A.hasDerivAt_path hv _).deriv,
      (A.hasDerivAt_path (show (0 : ℝ) ∈ A.times s from A.zero_mem s) _).deriv] using h
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
  rw [A.fderiv_horizontal hv, ← he, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j : Fin k ↦ A.velocity s v j.castSucc ^ 2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i))

variable (p : Shrinking l m)

/-- The rescaled horizontal part over the new parameters. -/
def contractHorizontal (q : ℝ × (Fin (m + 1) → ℝ)) : Fin k → ℝ :=
  contraction A.horizontal (p.stretch q.2) (p.scale q.2) (q.1, p.param q.2)

/-- The times scaled down are times. -/
theorem scale_mul_mem {s : ExtSimplex m} {v : ℝ} (hv : v ∈ A.times (p.map s)) :
    p.scale s.1 * v ∈ A.times (p.map s) :=
  mul_mem_of_ordConnected (A.ordConnected _) (A.zero_mem _) hv (p.scale_mem s.1)

/-- The velocity of the rescaled horizontal part is the stretched velocity at the scaled time. -/
theorem hasDerivAt_contractHorizontal {s : ExtSimplex m} {v : ℝ} (hv : v ∈ A.times (p.map s))
    (i : Fin k) :
    HasDerivAt (fun u ↦ A.contractHorizontal p (u, s.1) i)
      (p.stretch s.1 * A.velocity (p.map s) (p.scale s.1 * v) i.castSucc) v := by
  have h := hasDerivAt_contraction (f := A.horizontal) A.isOpen_starDomain A.mul_mem_starDomain
    A.contDiffOn_horizontal (p.stretch s.1) (p.scale s.1) v
    (A.mem_starDomain (A.scale_mul_mem p hv))
  rw [A.fderiv_horizontal (A.scale_mul_mem p hv)] at h
  exact hasDerivAt_pi.1 h i

/-- **The rescaled arc.** Its times and heights are those of the given one. -/
def contract : PairArc k m where
  domain := (fun q ↦ (q.1, p.param q.2)) ⁻¹' A.starDomain
  path q := Fin.snoc (A.contractHorizontal p q) (A.path (q.1, p.param q.2) (Fin.last k))
  isOpen_domain := A.isOpen_starDomain.preimage
    (continuous_fst.prodMk (p.smooth_param.continuous.comp continuous_snd))
  zero_mem s := A.mem_starDomain (A.zero_mem (p.map s))
  ordConnected s := by
    convert A.ordConnected (p.map s) using 1
    exact Set.ext fun v ↦ ⟨fun h ↦ A.starDomain_subset h, fun h ↦ A.mem_starDomain h⟩
  bounded s₀ := (A.bounded (p.map s₀)).imp fun _ h ↦
    (p.continuous_map.continuousAt.eventually h).mono fun _ hs v hv ↦
      hs v (A.starDomain_subset hv)
  smooth := by
    have hr : ContDiff ℝ ∞ fun q : ℝ × (Fin (m + 1) → ℝ) ↦ (q.1, p.param q.2) :=
      contDiff_fst.prodMk (p.smooth_param.comp contDiff_snd)
    refine contDiffOn_pi.2 (Fin.lastCases ?_ fun i ↦ ?_)
    · simp only [Fin.snoc_last]
      exact (contDiffOn_pi.1 A.smooth _).comp hr.contDiffOn fun q hq ↦ A.starDomain_subset hq
    · simp only [Fin.snoc_castSucc]
      exact contDiffOn_pi.1 (contDiffOn_contraction A.isOpen_starDomain A.mul_mem_starDomain
        A.contDiffOn_horizontal (p.smooth_stretch.comp contDiff_snd).contDiffOn
        (p.smooth_scale.comp contDiff_snd).contDiffOn hr.contDiffOn
        fun q hq ↦ A.mul_mem_starDomain _ hq _ (p.scale_mem q.2)) i
  speed s v hv := by
    have hv' : v ∈ A.times (p.map s) := A.starDomain_subset hv
    have h0 : (0 : ℝ) ∈ A.times (p.map s) := A.zero_mem (p.map s)
    simp only [Fin.snoc_castSucc, (A.hasDerivAt_contractHorizontal p hv' _).deriv,
      (A.hasDerivAt_contractHorizontal p h0 _).deriv, mul_zero, mul_pow, ← Finset.mul_sum]
    have h := A.speed (p.map s) _ (A.scale_mul_mem p hv')
    simp only [(A.hasDerivAt_path (A.scale_mul_mem p hv') _).deriv,
      (A.hasDerivAt_path h0 _).deriv] at h
    rw [h]
  forward s := by
    obtain ⟨ξ, hξ⟩ := A.forward (p.map s)
    refine ⟨ξ, fun v hv ↦ ?_⟩
    have hv' : v ∈ A.times (p.map s) := A.starDomain_subset hv
    have h := hξ _ (A.scale_mul_mem p hv')
    simp only [Fin.snoc_castSucc, (A.hasDerivAt_contractHorizontal p hv' _).deriv]
    rw [funext fun i : Fin k ↦ (A.hasDerivAt_path (A.scale_mul_mem p hv') i.castSucc).deriv] at h
    rw [show (fun i : Fin k ↦ p.stretch s.1 *
      A.velocity (p.map s) (p.scale s.1 * v) i.castSucc) = p.stretch s.1 • fun i : Fin k ↦
        A.velocity (p.map s) (p.scale s.1 * v) i.castSucc from rfl, dotProduct_smul, smul_eq_mul]
    exact mul_pos (p.stretch_pos s.1) h

/-- The last coordinate is the given one. -/
theorem contract_path_last (q : ℝ × (Fin (m + 1) → ℝ)) :
    (A.contract p).path q (Fin.last k) = A.path (q.1, p.param q.2) (Fin.last k) := by
  simp [contract]

/-- The other coordinates are the rescaled ones. -/
theorem contract_path_castSucc (q : ℝ × (Fin (m + 1) → ℝ)) (i : Fin k) :
    (A.contract p).path q i.castSucc = A.contractHorizontal p q i := by
  simp [contract]

/-- The times are those of the given arc. -/
theorem times_contract (s : ExtSimplex m) : (A.contract p).times s = A.times (p.map s) :=
  Set.ext fun _ ↦ ⟨fun h ↦ A.starDomain_subset h, fun h ↦ A.mem_starDomain h⟩

/-- The heights are those of the given arc. -/
theorem height_contract (s : ExtSimplex m) : (A.contract p).height s = A.height (p.map s) :=
  funext fun v ↦ A.contract_path_last p (v, s.1)

/-- The horizontal velocity is the stretched one at the scaled time. -/
theorem velocity_contract_castSucc {s : ExtSimplex m} {v : ℝ} (hv : v ∈ A.times (p.map s))
    (i : Fin k) : (A.contract p).velocity s v i.castSucc =
      p.stretch s.1 * A.velocity (p.map s) (p.scale s.1 * v) i.castSucc :=
  ((A.contract p).hasDerivAt_path (s := s) (A.mem_starDomain hv) _).unique
    ((A.hasDerivAt_contractHorizontal p hv i).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ A.contract_path_castSucc p (u, s.1) i))

/-- At scale `1` the horizontal part is stretched about the point at time `0`. -/
theorem contract_path_castSucc_of_scale_one {s : ExtSimplex m} {v : ℝ}
    (hv : v ∈ A.times (p.map s)) (h₁ : p.scale s.1 = 1) (i : Fin k) :
    (A.contract p).path (v, s.1) i.castSucc =
      (1 - p.stretch s.1) * A.path (0, (p.map s).1) i.castSucc +
        p.stretch s.1 * A.path (v, (p.map s).1) i.castSucc := by
  have h := contraction_eq (f := A.horizontal) A.isOpen_starDomain A.mul_mem_starDomain
    A.contDiffOn_horizontal (t := 1) one_ne_zero (p.stretch s.1) (q := (v, (p.map s).1))
    (by simpa using A.mem_starDomain hv)
  simp only [contract, Fin.snoc_castSucc, contractHorizontal, h₁]
  rw [show p.param s.1 = (p.map s).1 from rfl, h]
  simp [horizontal]
  ring

/-- **At stretch and scale `1` the arc is the given one.** -/
theorem contract_path_of_one {s : ExtSimplex m} {v : ℝ} (hv : v ∈ A.times (p.map s))
    (hc : p.stretch s.1 = 1) (h₁ : p.scale s.1 = 1) :
    (A.contract p).path (v, s.1) = A.path (v, (p.map s).1) :=
  funext (Fin.lastCases (A.contract_path_last p (v, s.1)) fun i ↦ by
    rw [A.contract_path_castSucc_of_scale_one p hv h₁, hc]
    ring)

/-- **At scale `0` the horizontal part is straight.** -/
theorem contract_path_of_scale_zero {s : ExtSimplex m} (h₀ : p.scale s.1 = 0) (v : ℝ)
    (i : Fin k) : (A.contract p).path (v, s.1) i.castSucc =
      A.path (0, (p.map s).1) i.castSucc +
        p.stretch s.1 * v * A.velocity (p.map s) 0 i.castSucc := by
  simp only [contract, Fin.snoc_castSucc, contractHorizontal, h₀, contraction_zero]
  rw [show p.param s.1 = (p.map s).1 from rfl, A.fderiv_horizontal (A.zero_mem _)]
  rfl

/-- The distance from the point at time `0` is at most the stretched time times the speed. -/
theorem abs_contract_sub_le {s : ExtSimplex m} {v : ℝ} (hv : v ∈ A.times (p.map s)) (i : Fin k) :
    |(A.contract p).path (v, s.1) i.castSucc - A.path (0, (p.map s).1) i.castSucc| ≤
      p.stretch s.1 * |v| * A.horizontalSpeed (p.map s) := by
  have h := norm_contraction_sub_le (f := A.horizontal) (p.stretch s.1) (p.scale s.1)
    (q := (v, (p.map s).1)) fun a ha ↦ A.norm_fderiv_horizontal_le
      (mul_mem_of_ordConnected (A.ordConnected _) (A.zero_mem _) (A.scale_mul_mem p hv) ha)
  rw [abs_of_pos (p.stretch_pos s.1)] at h
  simp only [contract, Fin.snoc_castSucc, contractHorizontal]
  exact (norm_le_pi_norm _ i).trans h

end PairArc

end TangleGeneral.Generation
