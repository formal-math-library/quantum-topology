import Canon.TangleGeneral.Continuous.Proofs.Descent
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossNear
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossShear
import Canon.TangleGeneral.Higher.Proofs.Birth.SheetShear
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.CentreFrame
import Canon.TangleGeneral.Higher.Proofs.NormalPlanes

/-!
# Labels of members contracted across their axis

A point at a scale has a source point in the member: the point at the scaled coordinates, which
does not depend on the chart and moves continuously with the point, also at scale `0`, where it is
the point of the axis.  The plane at the point and the plane at its source lie over the same
horizontal vectors across the axis, so the label of the source follows by the shear between them.

## Main definitions

* `TangleGeneral.Higher.acrossSource p M T z`: the source point.
* `TangleGeneral.Higher.acrossLabelled`: the contracted family with its labels.

## Main results

* `TangleGeneral.Higher.acrossSource_eq`: it is the scaled point in every chart.
* `TangleGeneral.Higher.label_acrossLabelled_of_eq_one`: at scale `1` the labels stay.
* `TangleGeneral.Higher.acrossLabelled_congr`, `acrossLabelled_spatial`: naturality.
-/

open Set Filter Function HigherBord HigherTangle
open CobordismGeneral.Generation
open TangleGeneral.Continuous (Plane markProj exists_isLocalEquationAt_fibre)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology InnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)}

/-- **The source of a point at a scale**: the point at the scaled coordinates. -/
def acrossSource (p : Fin (n + 1)) (M : Set (Total 0 (k + (n + 1)) l))
    (T : (Fin (l + 1) → ℝ) → ℝ) (z : Total 0 (k + (n + 1)) l) : Fin (k + (n + 1)) → ℝ :=
  Classical.epsilon fun y ↦ ∃ dom φ F sh,
    IsBirthChart (l := 0) p (memberOverPoint M z.2.2) dom φ F sh ∧
      ∃ x, (x, pointParam, T z.2.2.1) ∈ blowDom p dom ∧
        acrossPath p φ F (T z.2.2.1) (x, pointParam) = z.2.1 ∧
          φ (axisScale p (T z.2.2.1) x, pointParam) = y

/-- **The source restricts along maps of vertices.** -/
theorem acrossSource_spatial (f : Fin (m + 1) → Fin (l + 1))
    (M : Set (Total 0 (k + (n + 1)) l)) (T : (Fin (l + 1) → ℝ) → ℝ)
    (z : Total 0 (k + (n + 1)) m) :
    acrossSource p (Total.map f ⁻¹' M) (T ∘ ExtSimplex.pushforward f) z =
      acrossSource p M T (Total.map f z) :=
  rfl

variable {K K' : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {J : ∀ i, IntSimplex (K' i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
  {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}

section Source

variable (hn : 1 ≤ n) {z : Total 0 (k + (n + 1)) l} (hz : z ∈ acrossSet p σ.M T J)
include hn hz

/-- **The source is the scaled point in every chart of a part.** -/
theorem acrossSource_eq {M : Set (Total 0 (k + (n + 1)) l)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
    (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ} (hx : (x, z.2.2.1, T z.2.2.1) ∈ blowDom p dom)
    (he : acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1) :
    acrossSource p σ.M T z = φ (axisScale p (T z.2.2.1) x, z.2.2.1) := by
  obtain ⟨-, D₀, ψ₀, G₀, sg₀, g₀, x₀, hx₀, he₀⟩ := hz
  obtain ⟨D, ψ, G, sg, g, y, hy, hye, hys⟩ :=
    Classical.epsilon_spec (p := fun y ↦ ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint σ.M z.2.2) dom φ F sh ∧
        ∃ x, (x, pointParam, T z.2.2.1) ∈ blowDom p dom ∧
          acrossPath p φ F (T z.2.2.1) (x, pointParam) = z.2.1 ∧
            φ (axisScale p (T z.2.2.1) x, pointParam) = y)
      ⟨_, D₀, ψ₀, G₀, sg₀, g₀, x₀, hx₀, he₀, rfl⟩
  obtain ⟨y', hy', he', hs'⟩ := h.exists_acrossPath_member hn hM g (t := T z.2.2.1) hx
  obtain rfl : y' = y := g.eq_of_acrossPath_eq hn hy' hy ((he'.trans he).trans hye.symm)
  exact hys.symm.trans hs'

/-- **A point at a scale is one of a chart of a part of the family.** -/
theorem exists_isBirthChart_acrossPath : ∃ M dom φ F sh, M ⊆ σ.M ∧
    IsBirthChart p M dom φ F sh ∧ ∃ x, (x, z.2.2.1, T z.2.2.1) ∈ blowDom p dom ∧
      acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1 := by
  obtain ⟨-, D, ψ, G, sg, g, x, hx, he⟩ := hz
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    {ψ (Pi.single p (x p), pointParam), ψ (axisScale p (T z.2.2.1) x, pointParam)}
  have hC : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, z.2.2) ∈ σ.M := by
    rintro _ (rfl | rfl)
    · exact (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hx.1, rfl⟩
    · exact (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hx.2, rfl⟩
  obtain ⟨V, dom, φ, F, sh, -, hCV, -, h, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ (W₀ := univ) (by simpa using g)
      (((finite_singleton _).insert _).isCompact : IsCompact C) (subset_univ _) hC
  obtain ⟨x', hx', he', -⟩ := h.exists_acrossPath_of_member hn inter_subset_left g hx
    ⟨hC _ (mem_insert _ _), hCV _ (mem_insert _ _)⟩
    ⟨hC _ (mem_insert_of_mem _ rfl), hCV _ (mem_insert_of_mem _ rfl)⟩
  exact ⟨_, dom, φ, F, sh, inter_subset_left, h, x', hx', he'.trans he⟩

/-- The source is a point of the family. -/
theorem acrossSource_mem : ((0 : Fin 0 → ℝ), acrossSource p σ.M T z, z.2.2) ∈ σ.M := by
  obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
  rw [acrossSource_eq hn hz h hM hx he]
  exact hM ((h.mem_iff _ z.2.2).2 ⟨_, hx.2, rfl⟩)

end Source

section Family

variable (hn : 1 ≤ n) (hroom : IsAcrossRoom p σ J) (hT : ContDiff ℝ ∞ T)
  (hν : ν.M = acrossSet p σ.M T J)
include hn hroom hT hν

/-- **Near a point of the contracted family a contracted chart covers it.** -/
theorem exists_chart_acrossSet {z : Total 0 (k + (n + 1)) l} (hz : z ∈ ν.M) :
    ∃ M dom φ F sh M' dom', M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧ M' ⊆ ν.M ∧
      dom' ⊆ acrossDom p dom T ∧
      IsBirthChart p M' dom' (fun q ↦ acrossPath p φ F (T q.2) q)
        (fun q ↦ acrossHeight p F (T q.2) q) sh ∧
      ∃ x, (x, z.2.2.1) ∈ dom' ∧ acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1 := by
  rw [hν] at hz ⊢
  obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
  let M₀ : Set (Total 0 (k + (n + 1)) l) := {y | ∃ u, (u, y.2.2.1) ∈ acrossDom p dom T ∧
    acrossPath p φ F (T y.2.2.1) (u, y.2.2.1) = y.2.1}
  have h₀ := h.across (M' := M₀) hn hT fun y s ↦ Iff.rfl
  obtain ⟨dom', hsub, h'⟩ := h₀.inter_box J
  refine ⟨M, dom, φ, F, sh, _, dom', hM, h, ?_, hsub, h', ?_⟩
  · rintro y ⟨⟨u, hu, hue⟩, hy⟩
    exact hroom.mem_acrossSet hn h hM hy hu hue
  · obtain ⟨u, hu, hue⟩ := (h'.mem_iff z.2.1 z.2.2).1 ⟨⟨x, hx, he⟩, hz.1⟩
    exact ⟨u, hu, hue⟩

/-- **The source moves continuously**, also through scale `0`. -/
theorem continuous_acrossSource :
    Continuous fun z : {z // z ∈ ν.M} ↦ acrossSource p σ.M T z.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨z, hz⟩ ↦ ?_
  obtain ⟨M, dom, φ, F, sh, M', dom', hM, h, hM', hsub, h', x, hx, he⟩ :=
    exists_chart_acrossSet hn hroom hT hν hz
  have hmem : ∀ {y : Total 0 (k + (n + 1)) l}, y ∈ ν.M → y ∈ acrossSet p σ.M T J :=
    fun hy ↦ hν ▸ hy
  let a : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ :=
    fun q ↦ φ (axisScale p (T q.2) q.1, q.2)
  have hxd : (x, z.2.2.1, T z.2.2.1) ∈ blowDom p dom := hsub hx
  have ha : ContinuousAt a (x, z.2.2.1) := by
    refine ContinuousAt.comp (g := φ) (f := fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      (axisScale p (T q.2) q.1, q.2)) (h.contDiffOn.continuousOn.continuousAt
        (h.isOpen.mem_nhds hxd.2)) (Continuous.continuousAt ?_)
    simp only [axisScale_apply]
    exact (((continuous_single p).comp ((continuous_apply p).comp continuous_fst)).add
      ((hT.continuous.comp continuous_snd).smul
        ((axisCross p).continuous.comp continuous_fst))).prodMk continuous_snd
  refine tendsto_iff_forall_eventually_mem.2 fun N hN ↦ ?_
  dsimp only at hN
  rw [acrossSource_eq hn (hmem hz) h hM hxd he] at hN
  have hc : Continuous fun y : {z // z ∈ ν.M} ↦ y.1.2 := continuous_snd.comp continuous_subtype_val
  have hev := h'.eventually_exists_coord hM' (s := z.2.2) hx (ha.preimage_mem_nhds hN)
  rw [show acrossPath p φ F (T z.2.2.1) (x, z.2.2.1) = z.2.1 from he] at hev
  have hev' := ((hc.continuousAt (x := ⟨z, hz⟩)).tendsto).eventually hev
  filter_upwards [hev'] with y hy
  obtain ⟨τ, hτN, hτ, hτe⟩ := hy (by convert y.2)
  show acrossSource p σ.M T y.1 ∈ N
  rw [acrossSource_eq hn (hmem y.2) h hM (hsub hτ) hτe]
  exact hτN

/-- The source points of the contracted family. -/
def acrossSourceMap : C(points ν.M, points σ.M) where
  toFun q := ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p σ.M T (familyPoint ν q).1), q.1.2),
    euclid_mem_fibre (acrossSource_mem hn (hν.subset (familyPoint ν q).2))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (((euclid 0 _).continuous.comp (continuous_const.prodMk
      ((continuous_acrossSource hn hroom hT hν).comp (Continuous.subtype_mk ?_ _)))).prodMk
        (continuous_snd.comp continuous_subtype_val)) _
    fun_prop

end Family

/-- **The normal planes in a chart**: they are orthogonal to the range of its differential. -/
theorem IsBirthChart.orthogonal_toSubmodule {M : Set (Total 0 (k + (n + 1)) l)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
    (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ} {s : ExtSimplex l} (hx : (x, s.1) ∈ dom)
    {P : Plane k (n + 1)} {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}
    (hv : v = euclid 0 _ ((0 : Fin 0 → ℝ), φ (x, s.1)))
    (hP : P.toSubmodule = (StableFraming.self _).gaussPlane (fibre σ.M s) v) :
    P.toSubmoduleᗮ = LinearMap.range
      ((euclidVectorL (k + (n + 1))).comp (fderiv ℝ (fun y ↦ φ (y, s.1)) x)).toLinearMap := by
  have hm : ((0 : Fin 0 → ℝ), φ (x, s.1), s) ∈ σ.M := hM ((h.mem_iff _ s).2 ⟨x, hx, rfl⟩)
  rw [hP, hv, StableFraming.gaussPlane_self, Bridge.tangentSpace_fibre_bord σ hm,
    Submodule.orthogonal_orthogonal, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    ← h.verticalCoords_eq_range hM hx, verticalCoords, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun u ↦ ?_)
  exact (congrArg (euclid 0 _) (show u = ((0 : Fin 0 → ℝ), u.2) from
    Prod.ext (Subsingleton.elim _ _) rfl)).trans (euclid_zero_eq_euclidVectorL u.2)

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}

/-- The planes of the labels at the sources contain no vertical vector. -/
def MissesVertical (p : Fin (n + 1))
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l)
    (T : (Fin (l + 1) → ℝ) → ℝ) (J : ∀ i, IntSimplex (K' i) l) : Prop :=
  ∀ z ∈ acrossSet p σ.M T J, ∀ q : points σ.M,
    q.1 = (euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p σ.M T z), z.2.2) →
      (pathStart (markProj π V) (σ.label q)).1 (verticalVector k n) ≠ 0

variable (hn : 1 ≤ n) (hroom : IsAcrossRoom p σ.toPBordSimplex J) (hT : ContDiff ℝ ∞ T)
  (hν : ν.M = acrossSet p σ.M T J) (hmiss : MissesVertical p σ T J)
include hn hroom hT hν hmiss

/-- **The planes are shearable.** -/
theorem isShearable_acrossSource (q : points ν.M) :
    IsShearable (verticalVector k n) (horizontalVector ⟨k + n - 1, by omega⟩)
      (pathStart (markProj π V) (σ.label (acrossSourceMap hn hroom hT hν q)))
      (normalPlanes ν q) := by
  obtain ⟨M, dom, φ, F, sh, M', dom', hM, h, hM', hsub, h', x, hx, he⟩ :=
    exists_chart_acrossSet hn hroom hT hν (familyPoint ν q).2
  have hxd : (x, q.1.2.1, T q.1.2.1) ∈ blowDom p dom := hsub hx
  have hz := hν.subset (familyPoint ν q).2
  have hsrc := acrossSource_eq hn hz h hM hxd he
  have hQ := h'.orthogonal_toSubmodule hM' (P := normalPlanes ν q) (v := q.1.1) hx (by
    show q.1.1 = euclid 0 _ ((0 : Fin 0 → ℝ), acrossPath p φ F (T q.1.2.1) (x, q.1.2.1))
    rw [show acrossPath p φ F (T q.1.2.1) (x, q.1.2.1) = fun i ↦ q.1.1 (Sum.inr i) from he,
      euclid_zero_eq_euclidVectorL]
    exact (euclidVectorL_eq q.1.1).symm) (toSubmodule_normalPlanes ν q)
  have hP := h.orthogonal_toSubmodule hM (P := pathStart (markProj π V)
    (σ.label (acrossSourceMap hn hroom hT hν q))) hxd.2 (congrArg (fun y ↦ euclid 0 _
      ((0 : Fin 0 → ℝ), y)) hsrc) (σ.toSubmodule_label _)
  have himm : ∀ u, horizontal k n (fderiv ℝ (fun y ↦ φ (y, q.1.2.1))
      (axisScale p (T q.1.2.1) x) u) = 0 → u = 0 := by
    intro u hu
    refine h.injective_fderiv _ hxd.2 ((?_ : _ = (0 : Fin (k + (n + 1)) → ℝ)).trans
      (map_zero _).symm)
    let w := fderiv ℝ (fun y ↦ φ (y, q.1.2.1)) (axisScale p (T q.1.2.1) x) u
    have hw : w = w (Fin.last (k + n)) • lastUnit k n := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [lastUnit]
      | cast i => simpa [horizontal, lastUnit, Fin.castSucc_ne_last, w] using congrFun hu i
    have h0 := (mem_orthogonal_toSubmodule_iff _).1 (hP.ge ⟨u, rfl⟩)
    change (pathStart (markProj π V) (σ.label (acrossSourceMap hn hroom hT hν q))).1
      (euclidVectorL _ w) = 0 at h0
    rw [hw, map_smul, map_smul, smul_eq_zero] at h0
    show w = 0
    rw [hw, h0.resolve_right (hmiss _ hz _ rfl), zero_smul]
  have hr : ∀ v, fderiv ℝ (fun y ↦ φ (y, q.1.2.1)) (axisScale p (T q.1.2.1) x) v (axisDir k n) =
      v p ∧ fderiv ℝ (fun y ↦ acrossPath p φ F (T q.1.2.1) (y, q.1.2.1)) x v (axisDir k n) =
        v p := fun v ↦ by
    have := h.fderiv_acrossPath_axis hxd hn v
    rw [axisDir_eq_row] at this
    exact this.symm
  exact isShearable_of_velocity hP hQ ((injective_iff_map_eq_zero _).2 himm)
    ((injective_iff_map_eq_zero _).2 fun v hv ↦
      h.eq_zero_of_horizontal_fderiv_acrossPath hxd hn himm hv)
    ⟨Pi.single p 1, (hr _).1.trans_ne (by simp)⟩ ⟨Pi.single p 1, (hr _).2.trans_ne (by simp)⟩
    (fun v hv ↦ ⟨v, h.horizontal_fderiv_acrossPath hxd ((hr v).1.symm.trans hv)⟩)

/-- **The contracted family with its labels.** -/
def acrossLabelled :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K' l :=
  shearLabelled (e := verticalVector k n) (f := horizontalVector ⟨k + n - 1, by omega⟩)
    (by simp [verticalVector, euclidVectorL, EuclideanSpace.norm_eq, Fintype.sum_sum_type,
      lastUnit, Pi.single_apply])
    (inner_verticalVector_horizontalVector _)
    σ ν (fun _ _ hx ↦ exists_isLocalEquationAt_fibre ν hx) (acrossSourceMap hn hroom hT hν)
    (normalPlanes ν) (toSubmodule_normalPlanes ν) (isShearable_acrossSource hn hroom hT hν hmiss)

/-- Its members are the contracted ones. -/
theorem M_acrossLabelled : (acrossLabelled hn hroom hT hν hmiss).M = acrossSet p σ.M T J :=
  hν

/-- The value is that of the source. -/
theorem value_acrossLabelled (q : points ν.M) :
    ((acrossLabelled hn hroom hT hν hmiss).label q).1.1 =
      (σ.label (acrossSourceMap hn hroom hT hν q)).1.1 :=
  rfl

/-- **At scale `1` the labels stay.** -/
theorem label_acrossLabelled_of_eq_one (q : points ν.M) (hT1 : T q.1.2.1 = 1)
    (hq : q.1.1 ∈ fibre σ.M q.1.2) :
    (acrossLabelled hn hroom hT hν hmiss).label q = σ.label ⟨q.1, hq⟩ := by
  have hz := hν.subset (familyPoint ν q).2
  obtain ⟨M, dom, φ, F, sh, M', dom', hM, h, hM', hsub, h', x, hx, he⟩ :=
    exists_chart_acrossSet hn hroom hT hν (familyPoint ν q).2
  have hxd : (x, q.1.2.1, T q.1.2.1) ∈ blowDom p dom := hsub hx
  have hxe : (x, q.1.2.1) ∈ dom := by simpa [hT1, axisScale_one] using hxd.2
  have hv : q.1.1 = euclid 0 _ ((0 : Fin 0 → ℝ), φ (x, q.1.2.1)) := by
    have he' : acrossPath p φ F (T q.1.2.1) (x, q.1.2.1) = fun i ↦ q.1.1 (Sum.inr i) := he
    rw [hT1, h.acrossPath_one hxe] at he'
    rw [he', euclid_zero_eq_euclidVectorL]
    exact (euclidVectorL_eq q.1.1).symm
  have hU : acrossSourceMap hn hroom hT hν q = ⟨q.1, hq⟩ := Subtype.ext (Prod.ext (by
    show euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p σ.M T (familyPoint ν q).1) = q.1.1
    rw [acrossSource_eq hn hz h hM hxd he, hv]
    simp [familyPoint, hT1, axisScale_one]) rfl)
  refine Eq.trans (label_shearLabelled_of_eq _ _ q ?_) (congrArg σ.label hU)
  have hP := h.orthogonal_toSubmodule hM (P := pathStart (markProj π V)
    (σ.label ⟨q.1, hq⟩)) hxe hv (σ.toSubmodule_label _)
  have hQ := h'.orthogonal_toSubmodule hM' (P := normalPlanes ν q) (v := q.1.1) hx (by
    show q.1.1 = euclid 0 _ ((0 : Fin 0 → ℝ), acrossPath p φ F (T q.1.2.1) (x, q.1.2.1))
    rw [hT1, h.acrossPath_one hxe, hv]) (toSubmodule_normalPlanes ν q)
  have hd : fderiv ℝ (fun y ↦ acrossPath p φ F (T q.1.2.1) (y, q.1.2.1)) x =
      fderiv ℝ (fun y ↦ φ (y, q.1.2.1)) x :=
    Filter.EventuallyEq.fderiv_eq ((h.eventually_mem hxe).mono fun y hy ↦
      show acrossPath p φ F (T q.1.2.1) (y, q.1.2.1) = φ (y, q.1.2.1) by
        rw [hT1, h.acrossPath_one hy])
  rw [hU]
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlanes ν q).2.1
    (pathStart (markProj π V) (σ.label ⟨q.1, hq⟩)).2.1).2 ?_)
  have := congrArg Submodule.orthogonal
    ((hQ.trans (by dsimp only [familyPoint]; rw [hd])).trans hP.symm)
  rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at this

/-- **The labelled family depends on the families alone.** -/
theorem acrossLabelled_congr
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    {T' : (Fin (l + 1) → ℝ) → ℝ} {ν' : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
    {J' : ∀ i, IntSimplex (K' i) l}
    (hroom' : IsAcrossRoom p σ'.toPBordSimplex J') (hT' : ContDiff ℝ ∞ T')
    (hν' : ν'.M = acrossSet p σ'.M T' J') (hmiss' : MissesVertical p σ' T' J')
    (hσ : σ = σ') (hTT : ∀ s : ExtSimplex l, T s.1 = T' s.1) (hνν : ν = ν') :
    acrossLabelled hn hroom hT hν hmiss = acrossLabelled hn hroom' hT' hν' hmiss' := by
  refine shearLabelled_congr _ _ hσ hνν fun q q' e ↦ ?_
  subst hσ hνν
  obtain rfl : q = q' := Subtype.ext e
  show (euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p σ.M T _), q.1.2) = _
  simp only [acrossSource, hTT]
  rfl

/-- **The labelled family restricts along maps of vertices.** -/
theorem acrossLabelled_spatial (f : Fin (m + 1) → Fin (l + 1))
    (hroom' : IsAcrossRoom p (σ.spatial f).toPBordSimplex fun i ↦ (J i).spatial f)
    (hT' : ContDiff ℝ ∞ (T ∘ ExtSimplex.pushforward f))
    (hν' : (ν.spatial f).M = acrossSet p (σ.spatial f).M (T ∘ ExtSimplex.pushforward f)
      fun i ↦ (J i).spatial f)
    (hmiss' : MissesVertical p (σ.spatial f) (T ∘ ExtSimplex.pushforward f)
      fun i ↦ (J i).spatial f) :
    (acrossLabelled hn hroom hT hν hmiss).spatial f =
      acrossLabelled hn hroom' hT' hν' hmiss' :=
  shearLabelled_spatial _ _ f fun q q' e ↦ by
    show (euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p (Total.map f ⁻¹' σ.M)
      (T ∘ ExtSimplex.pushforward f) (familyPoint (ν.spatial f) q).1), ExtSimplex.map f q.1.2) = _
    rw [acrossSource_spatial]
    show _ = (euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p σ.M T (familyPoint ν q').1), q'.1.2)
    obtain ⟨q', hq'⟩ := q'
    obtain rfl : (q.1.1, ExtSimplex.map f q.1.2) = q' := e
    rfl

end TangleGeneral.Higher
