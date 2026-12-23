import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongBordism
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongScale
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongSource
import Canon.TangleGeneral.Higher.Proofs.ShearFollow
import Canon.TangleGeneral.Higher.Proofs.TurnLoops

/-!
# Labels of members contracted along their axis

The source of a contracted point moves continuously, and its plane and that at the point contain
no vertical vector and lie over the same horizontal vectors across the axis.  So the label of the
source follows by the shear between them, and so does its value, by an action of the maps of
coordinates.  At scale `1` with factor `1` the labels stay.

## Main definitions

* `TangleGeneral.Higher.alongLabelled`: **the contracted family with its labels.**

## Main results

* `TangleGeneral.Higher.isShearable_alongSource`: the planes are shearable.
* `TangleGeneral.Higher.label_alongLabelled_of_eq_one`: the start.
* `TangleGeneral.Higher.alongLabelled_congr`, `alongLabelled_spatial`: naturality.
-/

open Set Filter Function HigherBord HigherTangle
open CobordismGeneral.Generation
open TangleGeneral.Continuous (Plane markProj exists_isLocalEquationAt_fibre)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

/-- **The point of the fold moves continuously.** -/
theorem HasMemberCharts.continuousAt_foldPoint {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    (hc : HasMemberCharts σ p) (hn : 1 ≤ n) {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2) :
    ContinuousAt (foldPoint σ) z := by
  obtain ⟨M, dom, φ, F, sh, hM, h, hx⟩ := hc.exists_chart hn hz
  let r : ℝ × ExtSimplex l → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
    fun w ↦ (Pi.single p w.1, w.2.1)
  have hr : Continuous r := ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
    continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  refine ((h.contDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds hx)).comp
    (f := r) hr.continuousAt).congr ?_
  filter_upwards [hr.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hx)] with w hw
  exact (h.foldPoint_single hn hc hM hw).2.1.symm

/-- The last horizontal coordinate is the axis direction. -/
theorem castSucc_eq_axisDir (h : k + n - 1 < k + n) :
    (⟨k + n - 1, h⟩ : Fin (k + n)).castSucc = axisDir k n :=
  Fin.ext rfl

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart p M dom φ F sh)
include h

/-- A map which is contracted along the axis near a point and reads the axis coordinate there has
an injective horizontal differential. -/
theorem eq_zero_of_horizontal_alongPoint (hn : 1 ≤ n)
    {f : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} {c t : ℝ} {x : Fin (n + 1) → ℝ}
    {w : Fin (l + 1) → ℝ} (hd : DifferentiableAt ℝ f x)
    (hf : f =ᶠ[𝓝 x] fun y ↦ alongPoint p φ F c t (y, w))
    (hax : ∀ v, fderiv ℝ f x v (axisDir k n) = v p)
    (hc : (Pi.single p (c + t • (x p - c)), w) ∈ dom)
    {v : Fin (n + 1) → ℝ} (hv : horizontal k n (fderiv ℝ f x v) = 0) : v = 0 := by
  have hvp : v p = 0 := by
    rw [← hax v, ← castSucc_eq_axisDir (k := k) (n := n) (by omega)]
    exact congrFun hv ⟨k + n - 1, by omega⟩
  exact h.eq_zero_of_horizontal hc
    ((horizontal_fderiv_of_eventuallyEq_alongPoint hd hf hvp).symm.trans hv)
    ((h.isAxisFunction w).axis _ _ hvp)

/-- The differential of a chart moves the axis direction by the axis coordinate. -/
theorem fderiv_axisDir (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ}
    (hx : (x, w) ∈ dom) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y ↦ φ (y, w)) x v (axisDir k n) = v p := by
  rw [h.fderiv_coord hx _ (f := fun y ↦ y p) fun y hy ↦ h.part_axisDir hn hy]
  exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv v

/-- A contracted chart cut to the boxes is a chart of a part of the contracted family. -/
theorem exists_along_part {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {J : ∀ i, IntSimplex (K' i) l} {ζ T : (Fin (l + 1) → ℝ) → ℝ} (hn : 1 ≤ n) (hM : M ⊆ σ.M)
    (hc : HasMemberCharts σ p) (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l} (hy : (y, s) ∈ boxFamily J)
    {x : Fin (n + 1) → ℝ} (hx : (x, s.1) ∈ alongDom p dom ζ T)
    (he : alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) = y) :
    ∃ M' dom', M' ⊆ alongSet p σ.M ζ T J ∧
      IsBirthChart p M' dom' (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q)
        (fun q ↦ contractHeight p F ζ (T q.2) q) (contractShift sh ζ T) ∧ (x, s.1) ∈ dom' := by
  let M₀ : Set (Total 0 (k + (n + 1)) l) := {y | ∃ u, (u, y.2.2.1) ∈ alongDom p dom ζ T ∧
    alongPoint p φ F (ζ y.2.2.1) (T y.2.2.1) (u, y.2.2.1) = y.2.1}
  obtain ⟨dom', hsub, h'⟩ := (h.along hn hζ hT (M' := M₀) fun _ _ ↦ Iff.rfl).inter_box J
  refine ⟨_, dom', ?_, h', ?_⟩
  · rintro ⟨a, v, t⟩ ⟨hv, hbox⟩
    obtain rfl : a = 0 := Subsingleton.elim _ _
    exact ((h.mem_alongSet_iff hn hM (ζ := ζ) (T := T) (J := J) hc v t).2 ⟨hbox, hv⟩).1
  · obtain ⟨u, hu, hue⟩ := (h'.mem_iff y s).1 ⟨⟨x, hx, he⟩, hy⟩
    obtain rfl : u = x := h.eq_of_alongPoint_eq hn (hsub hu) hx (hue.trans he.symm)
    exact hu

end IsBirthChart

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {J J' : ∀ i, IntSimplex (K' i) l} {ζ ζ' T T' C C' : (Fin (l + 1) → ℝ) → ℝ}

variable (α : TwistAction k (n + 1) V)
  (hn : 1 ≤ n) (hroom : IsAlongRoom p σ.toPBordSimplex J ζ) (hζ : ContDiff ℝ ∞ ζ)
  (hT : ContDiff ℝ ∞ T) (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hC : ContDiff ℝ ∞ C) (hC' : ∀ s : ExtSimplex l, C s.1 ∈ Icc (0 : ℝ) 1)
  (hTC : ∀ s : ExtSimplex l, T s.1 = 1 ∨ C s.1 = 0)
  (hcut : AlongCuts p σ.toPBordSimplex J ζ T)
include hn hroom hT' hC' hTC

omit hζ hT hC hcut in
/-- The source is a point of the family. -/
theorem alongSource_mem {z : Total 0 (k + (n + 1)) l} (hz : z ∈ alongSet p σ.M ζ T J) :
    ((0 : Fin 0 → ℝ), alongSource σ.toPBordSimplex ζ T C z, z.2.2) ∈ σ.M := by
  obtain ⟨M, dom, φ, F, sh, hM, h, x, τ, -, -, hτ, hτe, -⟩ :=
    hroom.exists_sourceChart hn hT' hC' hTC hz
  exact hM ((h.mem_iff _ z.2.2).2 ⟨τ, hτ, hτe⟩)

include hζ hT hC

omit hC' hTC hcut in
/-- **The source moves continuously.** -/
theorem continuous_alongSource :
    Continuous fun z : {z // z ∈ alongSet p σ.M ζ T J} ↦
      alongSource σ.toPBordSimplex ζ T C z.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨z, hz⟩ ↦ ?_
  obtain ⟨hX, hX'⟩ := hroom.axis_mem hT' (alongSet_subset_box hz)
  obtain ⟨D, ψ, G, sg, g, hax, -⟩ := hroom.exists_chart z.2.2
  have hc := hroom.hasMemberCharts
  have h₀ := hc.continuousAt_foldPoint hn (z := (z.2.1 (axisDir k n), z.2.2))
    ((mem_foldSet_iff hn g).2 (hax _ hX))
  have h₁ := hc.continuousAt_foldPoint hn (z := shrunkAxis ζ T z)
    ((mem_foldSet_iff hn g).2 (hax _ hX'))
  have hs : Continuous fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦ u.1.2.2 :=
    continuous_snd.snd.comp continuous_subtype_val
  have hy : Continuous fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦ u.1.2.1 :=
    continuous_snd.fst.comp continuous_subtype_val
  have hX₀ : Continuous fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦
      (u.1.2.1 (axisDir k n), u.1.2.2) := ((continuous_apply _).comp hy).prodMk hs
  have hw : Continuous fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦ u.1.2.2.1 :=
    continuous_subtype_val.comp hs
  have hX₁ : Continuous fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦ shrunkAxis ζ T u.1 :=
    ((hζ.continuous.comp hw).add ((hT.continuous.comp hw).smul
      (((continuous_apply _).comp hy).sub (hζ.continuous.comp hw)))).prodMk hs
  have a₀ : ContinuousAt (fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦
      foldPoint σ.toPBordSimplex (u.1.2.1 (axisDir k n), u.1.2.2)) ⟨z, hz⟩ :=
    ContinuousAt.comp (g := foldPoint σ.toPBordSimplex) h₀ hX₀.continuousAt
  have a₁ : ContinuousAt (fun u : {z // z ∈ alongSet p σ.M ζ T J} ↦
      foldPoint σ.toPBordSimplex (shrunkAxis ζ T u.1)) ⟨z, hz⟩ :=
    ContinuousAt.comp (g := foldPoint σ.toPBordSimplex) h₁ hX₁.continuousAt
  have hCu := (hC.continuous.comp hw).continuousAt (x := ⟨z, hz⟩)
  refine continuousAt_pi.2 fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [alongSource, Fin.snoc_last]
    exact ((continuous_apply _).continuousAt.comp a₁).add ((hCu.pow 2).mul
      (((continuous_apply _).comp hy).continuousAt.sub ((continuous_apply _).continuousAt.comp a₀)))
  | cast i =>
    simp only [alongSource, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      horizontal, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact ((continuous_apply _).continuousAt.comp a₁).add (hCu.mul
      (((continuous_apply _).comp hy).continuousAt.sub ((continuous_apply _).continuousAt.comp a₀)))

/-- The source points of the contracted family. -/
def alongSourceMap : C(points (alongBordism hn hroom hζ hT hT' hcut).M, points σ.M) where
  toFun q := ⟨(euclid 0 _ ((0 : Fin 0 → ℝ),
      alongSource σ.toPBordSimplex ζ T C (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).1),
      q.1.2),
    euclid_mem_fibre (alongSource_mem hn hroom hT' hC' hTC
      (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (((euclid 0 _).continuous.comp (continuous_const.prodMk
      ((continuous_alongSource hn hroom hζ hT hT' hC).comp
        (Continuous.subtype_mk ?_ _)))).prodMk (continuous_snd.comp continuous_subtype_val)) _
    fun_prop

include hcut

omit hC hcut in
/-- **One chart for a point and its source**, with the contracted chart around the point. -/
theorem exists_chart_alongSource {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hz : ((0 : Fin 0 → ℝ), y, s) ∈ alongSet p σ.M ζ T J) :
    ∃ M dom φ F sh M' dom', M ⊆ σ.M ∧ IsBirthChart (l := l) p M dom φ F sh ∧
      M' ⊆ alongSet p σ.M ζ T J ∧
      IsBirthChart p M' dom' (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q)
        (fun q ↦ contractHeight p F ζ (T q.2) q) (contractShift sh ζ T) ∧ ∃ x τ,
      (x, s.1) ∈ alongDom p dom ζ T ∧ (x, s.1) ∈ dom' ∧
      alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) = y ∧ (τ, s.1) ∈ dom ∧
      φ (τ, s.1) = alongSource σ.toPBordSimplex ζ T C ((0 : Fin 0 → ℝ), y, s) ∧
      τ p = shrinkPoint ζ (T s.1) (x p, s.1) ∧ (T s.1 = 1 → C s.1 = 1 → τ = x) ∧
      (fun u ↦ φ (u, s.1)) =ᶠ[𝓝 τ] fun u ↦ alongPoint p φ F 0 1 (u, s.1) := by
  obtain ⟨M, dom, φ, F, sh, hM, h, x, τ, hx, he, hτ, hτe, hτp, hone, hline⟩ :=
    hroom.exists_sourceChart hn hT' hC' hTC hz
  obtain ⟨M', dom', hM', h', hx'⟩ := h.exists_along_part hn hM hroom.hasMemberCharts hζ hT
    (alongSet_subset_box hz) hx he
  exact ⟨M, dom, φ, F, sh, M', dom', hM, h, hM', h', x, τ, hx, hx', he, hτ, hτe, hτp, hone, hline⟩

/-- **One chart for the planes at a point and at its source.** -/
theorem exists_planes_alongSource (q : points (alongBordism hn hroom hζ hT hT' hcut).M) :
    ∃ M dom φ F sh, IsBirthChart (l := l) p M dom φ F sh ∧ ∃ x τ,
      (x, q.1.2.1) ∈ alongDom p dom ζ T ∧ (τ, q.1.2.1) ∈ dom ∧
      τ p = shrinkPoint ζ (T q.1.2.1) (x p, q.1.2.1) ∧
      (fun y ↦ φ (y, q.1.2.1)) =ᶠ[𝓝 τ] (fun y ↦ alongPoint p φ F 0 1 (y, q.1.2.1)) ∧
      (∀ v, fderiv ℝ (fun y ↦ alongPoint p φ F (ζ q.1.2.1) (T q.1.2.1)
        (y, q.1.2.1)) x v (axisDir k n) = v p) ∧
      (pathStart (markProj π V)
          (σ.label (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q))).toSubmoduleᗮ =
        LinearMap.range ((euclidVectorL (k + (n + 1))).comp
          (fderiv ℝ (fun y ↦ φ (y, q.1.2.1)) τ)).toLinearMap ∧
      (normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q).toSubmoduleᗮ =
        LinearMap.range ((euclidVectorL (k + (n + 1))).comp
          (fderiv ℝ (fun y ↦ alongPoint p φ F (ζ q.1.2.1) (T q.1.2.1)
        (y, q.1.2.1)) x)).toLinearMap ∧
      (T q.1.2.1 = 1 → C q.1.2.1 = 1 → τ = x) := by
  have hz : ((0 : Fin 0 → ℝ), (fun i ↦ q.1.1 (Sum.inr i)), q.1.2) ∈ alongSet p σ.M ζ T J :=
    mem_of_eq_of_mem (Prod.ext (Subsingleton.elim _ _) rfl) q.2
  obtain ⟨M, dom, φ, F, sh, M', dom', hM, h, hM', h', x, τ, hx, hx', he, hτ, hτe, hτp, hone,
    hline⟩ := exists_chart_alongSource hn hroom hζ hT hT' hC' hTC hz
  refine ⟨M, dom, φ, F, sh, h, x, τ, hx, hτ, hτp, hline, fun v ↦ h'.fderiv_axisDir hn hx' v,
    h.orthogonal_toSubmodule hM hτ (v := euclid 0 _ ((0 : Fin 0 → ℝ),
        alongSource σ.toPBordSimplex ζ T C
          (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).1))
      (congrArg (fun y ↦ euclid 0 _ ((0 : Fin 0 → ℝ), y)) hτe.symm)
      (σ.toSubmodule_label _),
    h'.orthogonal_toSubmodule hM' (v := q.1.1) hx' ?_
      (toSubmodule_normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q), hone⟩
  change q.1.1 = euclid 0 _ ((0 : Fin 0 → ℝ),
    alongPoint p φ F (ζ q.1.2.1) (T q.1.2.1)
        (x, q.1.2.1))
  rw [show alongPoint p φ F (ζ q.1.2.1) (T q.1.2.1)
        (x, q.1.2.1) =
    fun i ↦ q.1.1 (Sum.inr i) from he, euclid_zero_eq_euclidVectorL]
  exact (euclidVectorL_eq q.1.1).symm

/-- **The planes are shearable.** -/
theorem isShearable_alongSource (q : points (alongBordism hn hroom hζ hT hT' hcut).M) :
    IsShearable (verticalVector k n) (horizontalVector ⟨k + n - 1, by omega⟩)
      (pathStart (markProj π V)
        (σ.label (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q)))
      (normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q) := by
  obtain ⟨M, dom, φ, F, sh, h, x, τ, hx, hτ, hτp, hline, hax', hP, hQ, -⟩ :=
    exists_planes_alongSource hn hroom hζ hT hT' hC hC' hTC hcut q
  have hd := (h.contDiffAt_slice hτ).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ
      (fun y ↦ alongPoint p φ F (ζ q.1.2.1) (T q.1.2.1) (y, q.1.2.1)) x :=
    (((h.contDiffOn_alongPoint hζ hT).contDiffAt ((h.isOpen_alongDom hζ hT).mem_nhds hx)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hax := h.fderiv_axisDir hn hτ
  have hr := castSucc_eq_axisDir (k := k) (n := n) (by omega)
  have hτd : (Pi.single p ((0 : ℝ) + (1 : ℝ) • (τ p - 0)), q.1.2.1) ∈ dom := by
    simpa [hτp, shrinkPoint] using hx.shrunk
  refine isShearable_of_velocity hP hQ
    ((injective_iff_map_eq_zero _).2 fun v hv ↦
      h.eq_zero_of_horizontal_alongPoint hn hd hline hax hτd hv)
    ((injective_iff_map_eq_zero _).2 fun v hv ↦
      h.eq_zero_of_horizontal_alongPoint hn hd' (EventuallyEq.refl _ _) hax' hx.shrunk hv)
    ⟨Pi.single p 1, ?_⟩ ⟨Pi.single p 1, ?_⟩ fun v hv ↦ ⟨v, ?_⟩
  · rw [hr, hax]
    simp
  · rw [hr, hax']
    simp
  · rw [hr, hax] at hv
    rw [horizontal_fderiv_of_eventuallyEq_alongPoint hd hline hv,
      horizontal_fderiv_of_eventuallyEq_alongPoint hd' (EventuallyEq.refl _ _) hv]
    simp [hτp, shrinkPoint]

/-- **The contracted family with its labels.** -/
def alongLabelled :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K' l :=
  shearFollowed (e := verticalVector k n) (f := horizontalVector ⟨k + n - 1, by omega⟩)
    norm_verticalVector (inner_verticalVector_horizontalVector _) α σ
    (alongBordism hn hroom hζ hT hT' hcut) (fun _ _ hx ↦ exists_isLocalEquationAt_fibre _ hx)
    (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut) (normalPlanes _)
    (toSubmodule_normalPlanes _) (isShearable_alongSource hn hroom hζ hT hT' hC hC' hTC hcut)
    (ContinuousMap.const _ 0)

/-- The value is that of the source, following the shear between the planes. -/
theorem value_alongLabelled (q : points (alongBordism hn hroom hζ hT hT' hcut).M) :
    ((alongLabelled α hn hroom hζ hT hT' hC hC' hTC hcut).label q).1.1 =
      ((σ.label (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q)).1.1.1,
        α.act (shearPath (verticalVector k n) (horizontalVector ⟨k + n - 1, by omega⟩)
            (pathStart (markProj π V)
              (σ.label (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q)))
            (normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q) 0)
          (σ.label (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q)).1.1.2) :=
  rfl

/-- **At scale `1` with factor `1` the labels stay.** -/
theorem label_alongLabelled_of_eq_one (q : points (alongBordism hn hroom hζ hT hT' hcut).M)
    (hT1 : T q.1.2.1 = 1) (hC1 : C q.1.2.1 = 1) (hq : q.1.1 ∈ fibre σ.M q.1.2) :
    (alongLabelled α hn hroom hζ hT hT' hC hC' hTC hcut).label q = σ.label ⟨q.1, hq⟩ := by
  obtain ⟨M, dom, φ, F, sh, h, x, τ, hx, hτ, hτp, hline, -, hP, hQ, hone⟩ :=
    exists_planes_alongSource hn hroom hζ hT hT' hC hC' hTC hcut q
  obtain rfl : τ = x := hone hT1 hC1
  have hU : alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q = ⟨q.1, hq⟩ :=
    Subtype.ext (Prod.ext (by
      change euclid 0 _ ((0 : Fin 0 → ℝ), alongSource σ.toPBordSimplex ζ T C
        (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).1) = q.1.1
      rw [alongSource_eq_self (z := (familyPoint _ q).1) hT1 hC1, euclid_zero_eq_euclidVectorL]
      exact euclidVectorL_eq q.1.1) rfl)
  refine Eq.trans (label_shearFollowed_of_eq _ _ q ?_) (congrArg σ.label hU)
  have hd : fderiv ℝ (fun y ↦ alongPoint p φ F (ζ q.1.2.1) (T q.1.2.1)
        (y, q.1.2.1)) τ = fderiv ℝ (fun y ↦ φ (y, q.1.2.1)) τ :=
    Filter.EventuallyEq.fderiv_eq (EventuallyEq.trans
      (.of_forall fun y ↦ by simp [hT1, alongPoint_one]) hline.symm)
  rw [hd, ← hP] at hQ
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (normalPlanes (alongBordism hn hroom hζ hT hT' hcut) q).2.1
    (pathStart (markProj π V) (σ.label
      (alongSourceMap hn hroom hζ hT hT' hC hC' hTC hcut q))).2.1).2 ?_)
  have := congrArg Submodule.orthogonal hQ
  rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at this

/-- **The labelled family depends on the family and the values at the parameters alone.** -/
theorem alongLabelled_congr (hroom' : IsAlongRoom p σ'.toPBordSimplex J' ζ')
    (hζ' : ContDiff ℝ ∞ ζ') (hTd : ContDiff ℝ ∞ T')
    (hT'' : ∀ s : ExtSimplex l, T' s.1 ∈ Icc (0 : ℝ) 1) (hCd : ContDiff ℝ ∞ C')
    (hC'' : ∀ s : ExtSimplex l, C' s.1 ∈ Icc (0 : ℝ) 1)
    (hTC' : ∀ s : ExtSimplex l, T' s.1 = 1 ∨ C' s.1 = 0)
    (hcut' : AlongCuts p σ'.toPBordSimplex J' ζ' T')
    (hσ : σ = σ') (hJ : J = J') (hζζ : ∀ s : ExtSimplex l, ζ s.1 = ζ' s.1)
    (hTT : ∀ s : ExtSimplex l, T s.1 = T' s.1) (hCC : ∀ s : ExtSimplex l, C s.1 = C' s.1) :
    alongLabelled α hn hroom hζ hT hT' hC hC' hTC hcut =
      alongLabelled α hn hroom' hζ' hTd hT'' hCd hC'' hTC' hcut' := by
  subst hσ hJ
  refine shearFollowed_congr _ _ rfl (PBordSimplex.ext rfl (alongSet_congr σ.M hζζ hTT))
    (fun q q' e ↦ ?_) fun _ _ _ ↦ rfl
  change (euclid 0 _ ((0 : Fin 0 → ℝ), alongSource σ.toPBordSimplex ζ T C
      (familyPoint (alongBordism hn hroom hζ hT hT' hcut) q).1), q.1.2) =
    (euclid 0 _ ((0 : Fin 0 → ℝ), alongSource σ.toPBordSimplex ζ' T' C'
      (familyPoint (alongBordism hn hroom' hζ' hTd hT'' hcut') q').1), q'.1.2)
  simp only [familyPoint, alongSource, shrunkAxis, shrinkPoint, e, hζζ, hTT, hCC]

/-- **The labelled family restricts along maps of vertices.** -/
theorem alongLabelled_spatial (f : Fin (m + 1) → Fin (l + 1))
    (hcut' : AlongCuts p (σ.spatial f).toPBordSimplex (fun i ↦ (J i).spatial f)
      (ζ ∘ ExtSimplex.pushforward f) (T ∘ ExtSimplex.pushforward f)) :
    (alongLabelled α hn hroom hζ hT hT' hC hC' hTC hcut).spatial f =
      alongLabelled α hn (hroom.spatial f) (hζ.comp (ExtSimplex.pushforward f).contDiff)
        (hT.comp (ExtSimplex.pushforward f).contDiff) (fun s ↦ hT' (ExtSimplex.map f s))
        (hC.comp (ExtSimplex.pushforward f).contDiff) (fun s ↦ hC' (ExtSimplex.map f s))
        (fun s ↦ hTC (ExtSimplex.map f s)) hcut' := by
  refine shearFollowed_spatial _ _ f (fun q q' e ↦ ?_) (a := ContinuousMap.const _ 0)
    (a' := ContinuousMap.const _ 0) fun _ _ _ ↦ rfl
  change (euclid 0 _ ((0 : Fin 0 → ℝ), alongSource (σ.toPBordSimplex.spatial f)
      (ζ ∘ ExtSimplex.pushforward f) (T ∘ ExtSimplex.pushforward f)
      (C ∘ ExtSimplex.pushforward f)
      (familyPoint ((alongBordism hn hroom hζ hT hT' hcut).spatial f) q).1),
      ExtSimplex.map f q.1.2) = _
  rw [alongSource_spatial]
  obtain ⟨q', hq'⟩ := q'
  obtain rfl : (q.1.1, ExtSimplex.map f q.1.2) = q' := e
  rfl

end TangleGeneral.Higher
