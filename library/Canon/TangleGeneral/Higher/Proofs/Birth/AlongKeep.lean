import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMemberChart
import Canon.TangleGeneral.Higher.Proofs.Birth.ShearFollowData

/-!
# Contracting along the axis keeps the form of a birth

On the axis of a member contracted along it the height keeps its profile and has across the axis
the block of the member at the shrunk point, the horizontal velocities are those there and the
marks follow the shear between the planes.  So the data at a point are those of the member at the
shrunk point with the second derivatives along the axis between zero and that of the profile at
the point, and the contracted members have the form when these are in the class of births.

## Main results

* `TangleGeneral.Higher.IsBirthChart.velocity_alongPoint_single`: the velocities on the axis.
* `TangleGeneral.Higher.IsBirthChart.hasAxisValueAt_alongMember`: the data of a pushed mark.
* `TangleGeneral.Higher.IsBirthChart.orthogonal_alongPlane`: the planes on the axis.
* `TangleGeneral.Higher.exists_pushed_label_along`: the marks of contracted families.
* `TangleGeneral.Higher.hasBirthFormNear_alongLabelled`: **contracted families keep the form.**
-/

open Set Filter Function Matrix HigherBord HigherTangle
open Canon.Bordism (fibreDeriv)
open CobordismGeneral (IsAxisFunction axisRestriction)
open CobordismGeneral.Generation
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff Topology Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

namespace IsBirthChart

variable {m : ℕ} {M : Set (Total 0 (k + (n + 1)) m)}
  {D : Set ((Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
  {sg : ℝ × (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ} (g : IsBirthChart p M D ψ G sg)
  {c t X : ℝ} {w : Fin (m + 1) → ℝ} (hX : HoldsAxis p D w c t X) (hn : 1 ≤ n)
include g hX hn

/-- The horizontal velocities on the axis are injective. -/
theorem injective_horizontal_velocity :
    Injective ((horizontal k n).comp
      (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))))) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_cases hvp : v p = 0
  · refine g.eq_zero_of_horizontal hX.shrunk ?_ ((g.isAxisFunction w).axis _ _ hvp)
    exact (DFunLike.congr_fun (((horizontal k n).hasFDerivAt.comp _
      ((g.contDiffAt_slice hX.shrunk).differentiableAt (by simp)).hasFDerivAt).fderiv) v).trans hv
  · refine absurd ?_ hvp
    rw [← g.fderiv_axisDir hn hX.shrunk v, ← castSucc_eq_axisDir (k := k) (n := n) (by omega)]
    exact congrFun hv ⟨k + n - 1, by omega⟩

omit hn in
/-- **The velocities of a contracted point of the axis**: horizontally those of the member at the
shrunk point, vertically the slope of the profile at the point. -/
theorem velocity_alongPoint_single (v : Fin (n + 1) → ℝ) :
    horizontal k n (fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) v) =
        horizontal k n (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))) v) ∧
      fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) v (Fin.last (k + n)) =
        v p * deriv (axisRestriction (fun y ↦ G (y, w)) p) X := by
  refine ⟨g.horizontal_fderiv_alongPoint_single hX v, ?_⟩
  have hx : ((Pi.single p X : Fin (n + 1) → ℝ), w) ∈ alongDom p D (fun _ ↦ c) (fun _ ↦ t) := by
    simpa [alongDom] using hX
  have hd : DifferentiableAt ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) :=
    (ContDiffAt.comp (g := fun q ↦ alongPoint p ψ G c t q) (f := fun y ↦ (y, w)) _
      ((g.contDiffOn_alongPoint (ζ := fun _ ↦ c) (T := fun _ ↦ t) contDiff_const
        contDiff_const).contDiffAt
          ((g.isOpen_alongDom contDiff_const contDiff_const).mem_nhds hx))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hF : Differentiable ℝ fun y ↦ contractHeight p G (fun _ ↦ c) t (y, w) :=
    (contDiff_contractHeight g.contDiff_height contDiff_const contDiff_const
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  rw [← axisRestriction_contractHeight (p := p) (F := G) (ζ := fun _ ↦ c) t w,
    ← (isAxisFunction_contractHeight g.contDiff_height (g.isAxisFunction w) t).fderiv_single hF X v]
  refine DFunLike.congr_fun ((hasFDerivAt_pi'.1 hd.hasFDerivAt (Fin.last (k + n))).unique
    ((hF _).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y ↦ ?_))) v
  simp [alongPoint, contractHeight, shrinkPoint]

/-- **The shear between the planes at a contracted point of the axis and at the shrunk point**
takes the velocities there to those at the point and keeps all coordinates but the last. -/
theorem timesMatrix_shearPath_along {P Q : Plane k (n + 1)}
    (hP : P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp
      (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))))).toLinearMap)
    (hQ : Q.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp
      (fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X))).toLinearMap) :
    (∀ u, timesMatrix (shearPath (verticalVector k n)
        (horizontalVector (⟨k + n - 1, by omega⟩ : Fin (k + n))) P Q 0) *ᵥ
          fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))) u =
        fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) u) ∧
      ∀ z i, i ≠ Fin.last (k + n) →
        (timesMatrix (shearPath (verticalVector k n)
          (horizontalVector (⟨k + n - 1, by omega⟩ : Fin (k + n))) P Q 0) *ᵥ z) i = z i := by
  have hr := castSucc_eq_axisDir (k := k) (n := n) (by omega)
  have hvel := g.velocity_alongPoint_single hX
  have hA := g.injective_horizontal_velocity hX hn
  have haxis := g.fderiv_axisDir hn hX.shrunk
  refine timesMatrix_shearPath_mulVec hP hQ hA
    (fun u v huv ↦ hA ((hvel u).1.symm.trans (huv.trans (hvel v).1)))
    ⟨Pi.single p 1, by rw [hr, haxis]; simp⟩ (fun u ↦ (hvel u).1)
    (a := deriv (axisRestriction (fun y ↦ G (y, w)) p) (c + t • (X - c)))
    (b := deriv (axisRestriction (fun y ↦ G (y, w)) p) X) (fun u ↦ ?_) fun u ↦ ?_
  · rw [g.fderiv_coord hX.shrunk _ (fun y hy ↦ g.last_eq _ hy) u,
      (g.isAxisFunction w).fderiv_single ((g.contDiff_height.comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _ u, hr, haxis, mul_comm]
  · have hu : fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) u
        (⟨k + n - 1, by omega⟩ : Fin (k + n)).castSucc = u p :=
      (congrFun (hvel u).1 _).trans ((congrArg _ hr).trans (haxis u))
    rw [(hvel u).2, hu, mul_comm]

variable {j : ℕ} {ι : Type*} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

omit hX hn in
/-- **The data of a pushed mark on a contracted axis**: those at the shrunk point with the same
second derivative. -/
theorem hasAxisValueAt_alongMember {μ : Mark k n}
    {B : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hB : IsUnit B)
    (hkeep : ∀ z i, i ≠ Fin.last (k + n) → (B *ᵥ z) i = z i)
    (hV : ∀ u, fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) u =
      B *ᵥ fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))) u) {a : ℝ}
    (h : HasAxisValueAt p (IsPairClass A j) μ
      (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c)))) (fun y ↦ G (y, w))
      (c + t • (X - c)) a) :
    HasAxisValueAt p (IsPairClass A j) (μ.pushMatrix B)
      (fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X))
      (fun y ↦ contractHeight p G (fun _ ↦ c) t (y, w)) X a := by
  have hG : ContDiff ℝ 2 fun y ↦ G (y, w) :=
    (g.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  refine h.of_pushed hB hkeep hV zero_lt_one (fun u v ↦ ?_) fun b hb ↦ ?_
  · rw [hessian_contractHeight g.contDiff_height contDiff_const (g.isAxisFunction w),
      axisRestriction_contractHeight, (g.isAxisFunction w).hessian_eq hG (c + t • (X - c)) u v]
    simp only [shrinkPoint]
    ring
  · rw [axisRestriction_contractHeight]
    exact mul_pos (pos_of_mul_pos_left hb ((g.isAxisFunction w).third _).le)
      ((g.isAxisFunction w).third _)

end IsBirthChart

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {J : ∀ i, IntSimplex (K' i) l} {ζ T C : (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l}
  {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) (hn : 1 ≤ n)

include g

/-- **The plane at the shrunk point of a member** holds the velocities there. -/
theorem IsBirthChart.orthogonal_shrunkPlane {Y c t : ℝ} (hY : HoldsAxis p D pointParam c t Y)
    {P : Plane k (n + 1)} (hP : P.toSubmodule = (StableFraming.self _).gaussPlane (fibre σ.M s)
      (euclid 0 _ ((0 : Fin 0 → ℝ), ψ (Pi.single p (c + t • (Y - c)), pointParam)))) :
    P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp
      (fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p (c + t • (Y - c))))).toLinearMap := by
  obtain ⟨V, dom, φ, F, sh, -, h, -, -, hax, hφ⟩ :=
    g.exists_chart_of_holdsAxis isCompact_empty (by simp) hY
  have hev : (fun y ↦ φ (y, s.1)) =ᶠ[𝓝 (Pi.single p (c + t • (Y - c)))]
      fun y ↦ ψ (y, pointParam) :=
    (h.eventually_mem hax.shrunk).mono fun y hy ↦ (hφ _ hy).2
  have := h.orthogonal_toSubmodule inter_subset_left hax.shrunk
    (congrArg (fun y ↦ euclid 0 _ ((0 : Fin 0 → ℝ), y)) hev.self_of_nhds.symm) hP
  rwa [hev.fderiv_eq] at this

/-- **The plane at a point of the axis of a contracted member** holds the velocities there. -/
theorem IsBirthChart.orthogonal_alongPlane {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
    (hn : 1 ≤ n) (hν : ν.M = alongSet p σ.M ζ T J) (hc : HasMemberCharts σ.toPBordSimplex p)
    (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T) {Y : ℝ}
    (hY : HoldsAxis p D pointParam (ζ s.1) (T s.1) Y)
    (hbox : (alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p Y, pointParam), s) ∈ boxFamily J)
    {P : Plane k (n + 1)} (hP : P.toSubmodule = (StableFraming.self _).gaussPlane (fibre ν.M s)
      (euclid 0 _ ((0 : Fin 0 → ℝ),
        alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p Y, pointParam)))) :
    P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp (fderiv ℝ (fun y ↦
      alongPoint p ψ G (ζ s.1) (T s.1) (y, pointParam)) (Pi.single p Y))).toLinearMap := by
  obtain ⟨V, dom, φ, F, sh, -, h, hF, -, hax, hφ⟩ :=
    g.exists_chart_of_holdsAxis isCompact_empty (by simp) hY
  set c := ζ s.1
  set t := T s.1
  have hcentre : (fun y ↦ φ (y, s.1)) =ᶠ[𝓝 (Pi.single p c)] fun y ↦ ψ (y, pointParam) :=
    (h.eventually_mem hax.centre).mono fun y hy ↦ (hφ _ hy).2
  have hl : Continuous fun y : Fin (n + 1) → ℝ ↦ c + t • (y p - c) := by fun_prop
  have hp : Tendsto (fun y : Fin (n + 1) → ℝ ↦ (Pi.single p (c + t • (y p - c)) : Fin (n + 1) → ℝ))
      (𝓝 (Pi.single p Y)) (𝓝 (Pi.single p (c + t • (Y - c)))) :=
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp hl).tendsto' _ _ (by simp)
  have halong : (fun y ↦ alongPoint p φ F c t (y, s.1)) =ᶠ[𝓝 (Pi.single p Y)]
      fun y ↦ alongPoint p ψ G c t (y, pointParam) := by
    filter_upwards [hp.eventually ((h.eventually_mem hax.shrunk).eventually_nhds)] with y hy
    exact IsBirthChart.alongPoint_congr (hy.mono fun u hu ↦ (hφ _ hu).2) hcentre hF
  obtain ⟨M', dom', hM', h', hx'⟩ := h.exists_along_part hn inter_subset_left hc hζ hT hbox
    (x := Pi.single p Y) (by simpa [alongDom] using hax) halong.self_of_nhds
  have := h'.orthogonal_toSubmodule (hν ▸ hM') hx'
    (congrArg (fun y ↦ euclid 0 _ ((0 : Fin 0 → ℝ), y)) halong.self_of_nhds.symm) hP
  rwa [halong.fderiv_eq] at this

omit g

section Marks

variable (hroom : IsAlongRoom p σ.toPBordSimplex J ζ) (hζ : ContDiff ℝ ∞ ζ)
  (hT : ContDiff ℝ ∞ T) (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hC : ContDiff ℝ ∞ C) (hC' : ∀ s : ExtSimplex l, C s.1 ∈ Icc (0 : ℝ) 1)
  (hTC : ∀ s : ExtSimplex l, T s.1 = 1 ∨ C s.1 = 0)
  (hcut : AlongCuts p σ.toPBordSimplex J ζ T)
include g

/-- **The marks on the axis of a contracted family** are those of the member
at the shrunk point, pushed by a matrix which takes the velocities there to those at the point
and keeps all coordinates but the last. -/
theorem exists_pushed_label_along
    {Y : ℝ} (hY : HoldsAxis p D pointParam (ζ s.1) (T s.1) Y) {z}
    (hz : (simplexMembers
      (alongLabelled (markTwistAction k n) hn hroom hζ hT hT' hC hC' hTC hcut) s).label
        ((0 : ℕ → ℝ),
      alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p Y, pointParam)) = some z) :
    ∃ z₀ B, (simplexMembers σ s).label ((0 : ℕ → ℝ),
        ψ (Pi.single p (ζ s.1 + T s.1 • (Y - ζ s.1)), pointParam)) = some z₀ ∧
      z.1.1.2 = z₀.1.1.2.pushMatrix B ∧ IsUnit B ∧
      (∀ u i, i ≠ Fin.last (k + n) → (B *ᵥ u) i = u i) ∧
      ∀ u, fderiv ℝ (fun y ↦ alongPoint p ψ G (ζ s.1) (T s.1) (y, pointParam)) (Pi.single p Y) u =
        B *ᵥ fderiv ℝ (fun y ↦ ψ (y, pointParam))
          (Pi.single p (ζ s.1 + T s.1 • (Y - ζ s.1))) u := by
  let c := ζ s.1
  let t := T s.1
  let Y' := c + t • (Y - c)
  let μ := alongLabelled (markTwistAction k n) hn hroom hζ hT hT' hC hC' hTC hcut
  let e : Canon.Bordism.Ambient (k + (n + 1)) :=
    ((0 : ℕ → ℝ), alongPoint p ψ G c t (Pi.single p Y, pointParam))
  let e₀ : Canon.Bordism.Ambient (k + (n + 1)) := ((0 : ℕ → ℝ), ψ (Pi.single p Y', pointParam))
  have he : e ∈ (simplexMembers μ s).base.union :=
    by_contra fun he ↦
      Option.some_ne_none z (hz.symm.trans (Continuous.label_simplexMembers_of_notMem _ he))
  have hmem₀ : ((0 : Fin 0 → ℝ), ψ (Pi.single p Y', pointParam), s) ∈ σ.M :=
    (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY.shrunk, rfl⟩
  have he₀ : e₀ ∈ (simplexMembers σ s).base.union :=
    (mem_union_simplexMembers_iff σ).2 ⟨rfl, hmem₀⟩
  have hmem : ((0 : Fin 0 → ℝ), alongPoint p ψ G c t (Pi.single p Y, pointParam), s) ∈
      alongSet p σ.M ζ T J := by
    exact ((mem_union_simplexMembers_iff μ).1 he).2
  rw [Continuous.label_simplexMembers_of_mem μ he, Option.some.injEq] at hz
  subst hz
  have hqA : toEuclid (k + (n + 1)) e ∈
      fibre (alongBordism hn hroom hζ hT hT' hcut).M s :=
    (mem_union_stableTuple.1 he).2
  let q : points (alongBordism hn hroom hζ hT hT' hcut).M := ⟨(toEuclid (k + (n + 1)) e, s), hqA⟩
  let U := alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q
  -- the source of the point
  have heuclid : ∀ y : Fin (k + (n + 1)) → ℝ,
      euclid 0 _ ((0 : Fin 0 → ℝ), y) = toEuclid (k + (n + 1)) ((0 : ℕ → ℝ), y) := fun y ↦ by
    refine PiLp.ext fun i ↦ ?_
    rcases i with i | i
    · exact i.elim0
    · rfl
  have hU : U.1 = (toEuclid (k + (n + 1)) e₀, s) := by
    refine Prod.ext ?_ rfl
    show euclid 0 _ ((0 : Fin 0 → ℝ), alongSource σ.toPBordSimplex ζ T C
      (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).1) = _
    rw [show (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).1 =
        ((0 : Fin 0 → ℝ), alongPoint p ψ G c t (Pi.single p Y, pointParam), s) from
      Prod.ext (Subsingleton.elim _ _) rfl, g.alongSource_single hn (hTC s) hY]
    exact heuclid _
  have hlabel : σ.label U =
      σ.label ⟨(toEuclid (k + (n + 1)) e₀, s), (mem_union_stableTuple.1 he₀).2⟩ :=
    σ.label_congr hU
  refine ⟨_, timesMatrix (shearPath (verticalVector k n) (horizontalVector ⟨k + n - 1, by omega⟩)
      (pathStart (markProj π (Mark k n)) (σ.label U))
      (normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q) 0),
    Continuous.label_simplexMembers_of_mem σ he₀, ?_, ?_, ?_⟩
  · exact (congrArg Prod.snd (value_alongLabelled (markTwistAction k n) hn hroom hζ hT hT' hC hC'
      hTC hcut q)).trans (congrArg (fun w : Labels.PathSpace (markProj π (Mark k n)) ↦
      (markTwistAction k n).act _ w.1.1.2) hlabel)
  · exact isUnit_timesMatrix ((isShearable_alongSource hn hroom hζ hT hT' hC hC' hTC hcut
      q).isUnit_shearPath norm_verticalVector (inner_verticalVector_horizontalVector _) 0)
  have hP' := g.orthogonal_shrunkPlane hY (P := pathStart (markProj π (Mark k n)) (σ.label U))
    ((σ.toSubmodule_label U).trans (by rw [hU, heuclid]))
  have hQ' := g.orthogonal_alongPlane hn rfl hroom.hasMemberCharts hζ hT hY
    (alongSet_subset_box hmem) (ν := alongBordism hn hroom hζ hT hT' hcut)
    (P := normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q)
    (by rw [toSubmodule_normalPlanes, heuclid])
  obtain ⟨hmap, hkeep⟩ := g.timesMatrix_shearPath_along hY hn hP' hQ'
  exact ⟨hkeep, fun u ↦ (hmap u).symm⟩

end Marks

variable {ι : Type*} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  (hroom : IsAlongRoom p σ.toPBordSimplex J ζ) (hζ : ContDiff ℝ ∞ ζ)
  (hT : ContDiff ℝ ∞ T) (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hC : ContDiff ℝ ∞ C) (hC' : ∀ s : ExtSimplex l, C s.1 ∈ Icc (0 : ℝ) 1)
  (hTC : ∀ s : ExtSimplex l, T s.1 = 1 ∨ C s.1 = 0)
  (hcut : AlongCuts p σ.toPBordSimplex J ζ T)
include g

/-- **A contracted family keeps the form of a birth**, where the data of the
member at the shrunk points allow the second derivatives up to those of the profile at the
points. -/
theorem hasBirthFormNear_alongLabelled (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hdata : ∀ Y, HoldsAxis p D pointParam (ζ s.1) (T s.1) Y →
      (alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p Y, pointParam), s) ∈ boxFamily J →
      ∀ z₀, (simplexMembers σ s).label ((0 : ℕ → ℝ),
          ψ (Pi.single p (ζ s.1 + T s.1 • (Y - ζ s.1)), pointParam)) = some z₀ →
        ∀ a ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) Y),
          HasAxisValueAt p (IsPairClass A j) z₀.1.1.2
            (sheetVelocity ψ (Pi.single p (ζ s.1 + T s.1 • (Y - ζ s.1)), pointParam))
            (fun y ↦ G (y, pointParam)) (ζ s.1 + T s.1 • (Y - ζ s.1)) a) :
    HasBirthFormNear p (IsPairClass A j) (simplexMembers
      (alongLabelled (markTwistAction k n) hn hroom hζ hT hT' hC hC' hTC hcut) s) := by
  have g' := g.alongMember (J := J) (ζ := ζ) (T := T) hn
  refine hasBirthFormNear_of_hasBirthForm _ s
    (hasBirthForm_of_memberChart
      (σ := alongLabelled (markTwistAction k n) hn hroom hζ hT hT' hC hC' hTC hcut) hπ g'
      fun Y hY z hz ↦ ?_)
  have hY' : HoldsAxis p D pointParam (ζ s.1) (T s.1) Y := by simpa [alongDom] using hY.1
  obtain ⟨z₀, B, hz₀, hmark, hB, hkeep, hV⟩ :=
    exists_pushed_label_along g hn hroom hζ hT hT' hC hC' hTC hcut hY' hz
  refine hasAxisDataAt_iff.2 fun a ha ↦ ?_
  simp only [axisRestriction_contractHeight] at ha
  rw [hmark, g'.sheetVelocity_eq_fderiv hY]
  refine g.hasAxisValueAt_alongMember hB hkeep hV ?_
  rw [← g.sheetVelocity_eq_fderiv hY'.shrunk]
  exact hdata Y hY' hY.2 z₀ hz₀ a ha

end TangleGeneral.Higher
