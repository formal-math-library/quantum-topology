import Canon.TangleGeneral.Higher.Proofs.Birth.FoldCurve
import Canon.TangleGeneral.Higher.Proofs.Birth.Inflection
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothForm

/-!
# The fold of a family without charts

Over the axis direction and the parameters the points of the fold of a family form a set, with the
last time as their value.  When each member has an aligned birth chart this set is the axis of each
chart and the value is the profile along it, so there is one point over each of its elements, it
is open and the value is jointly smooth on it.  It avoids the intervals of the axis direction,
over those of the last time the value has no critical point, and it is closed in the box.

## Main definitions

* `TangleGeneral.Higher.foldPoints σ z`: the points of the fold over an axis value and a parameter.
* `TangleGeneral.Higher.foldSet σ s`, `TangleGeneral.Higher.foldValue σ`: the fold and its value,
  put below the box off the fold.
* `TangleGeneral.Higher.HasMemberCharts p σ`: each member has an aligned birth chart.

## Main results

* `TangleGeneral.Higher.mem_foldPoints_iff`, `foldValue_eq`: they are those of each member chart.
* `TangleGeneral.Higher.HasMemberCharts.exists_profile`, `isOpen_foldSet`: joint smoothness.
* `TangleGeneral.Higher.mem_foldSet_of_mem_closure`: it is closed in the box.
* `TangleGeneral.Higher.foldSet_map`, `foldValue_map`: faces.
-/

open Set Filter HigherBord
open CobordismGeneral (axisRestriction)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)

/-- The points of the fold over an axis value and a parameter. -/
def foldPoints (z : ℝ × ExtSimplex l) : Set (Fin (k + (n + 1)) → ℝ) :=
  {y | ((0 : Fin 0 → ℝ), y, z.2) ∈ σ.M ∧ IsFoldTangent σ.M ((0 : Fin 0 → ℝ), y, z.2) ∧
    y (axisDir k n) = z.1}

/-- The axis values over which a member has a point of the fold. -/
def foldSet (s : ExtSimplex l) : Set ℝ :=
  {X | (foldPoints σ (X, s)).Nonempty}

open Classical in
/-- The last time at the fold, and a time below the box off it. -/
def foldValue (z : ℝ × ExtSimplex l) : ℝ :=
  if h : z.1 ∈ foldSet σ z.2 then h.some (Fin.last (k + n))
  else (σ.I (Fin.last (k + n))).a 0 z.2 - 1

/-- **Each member has an aligned birth chart** with axis `p`. -/
def HasMemberCharts (p : Fin (n + 1)) : Prop :=
  ∀ s : ExtSimplex l, ∃ dom φ F sh, IsBirthChart p (memberOverPoint σ.M s) dom φ F sh

variable {σ} (hn : 1 ≤ n)

section Part

variable {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ} {s : ExtSimplex l} (hx : (x, s.1) ∈ dom)
include hn h

omit hM hx in
/-- In a chart of a part the axis direction reads the axis. -/
theorem IsBirthChart.part_axisDir {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom) :
    φ q (axisDir k n) = q.1 p :=
  (congrArg _ (Fin.ext (by simp [axisDir]; omega))).trans (h.axis_row hn hq)

include hM hx

/-- In a chart of a part the points of the fold are on the axis. -/
theorem IsBirthChart.eq_single_of_isFoldTangent
    (hf : IsFoldTangent σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s)) : x = Pi.single p (x p) := by
  have hv : ∀ u, ∃ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s),
      v.2 = fderiv ℝ (fun y ↦ φ (y, s.1)) x u := fun u ↦ by
    obtain ⟨v, hv, e⟩ : fderiv ℝ (fun y ↦ φ (y, s.1)) x u ∈
        verticalCoords σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s) := by
      rw [h.verticalCoords_eq_range hM hx]
      exact ⟨u, rfl⟩
    exact ⟨v, hv, e⟩
  have hrow : ∀ u, fderiv ℝ (fun y ↦ φ (y, s.1)) x u (axisDir k n) = u p := fun u ↦
    (h.fderiv_coord hx _ (fun y hy ↦ h.part_axisDir hn hy) u).trans
      (DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv u)
  refine (h.isAxisFunction s.1).eq_single
    ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)) fun u hu ↦ ?_
  obtain ⟨v, hv₁, ev⟩ := hv (Pi.single p 1)
  obtain ⟨w, hw₁, ew⟩ := hv u
  have := hf v hv₁ w hw₁
  rw [ev, ew, hrow, hrow, hu, h.fderiv_coord hx _ (fun y hy ↦ h.last_eq _ hy),
    h.fderiv_coord hx _ (fun y hy ↦ h.last_eq _ hy)] at this
  simpa using this

end Part

section Member

variable {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  {s : ExtSimplex l} (h : IsBirthChart p (memberOverPoint σ.M s) dom φ F sh) {X : ℝ}
include hn h

/-- **The points of the fold of a member** are the axis of each of its charts. -/
theorem mem_foldPoints_iff {y : Fin (k + (n + 1)) → ℝ} :
    y ∈ foldPoints σ (X, s) ↔
      (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ∧
        φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) = y := by
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  have h' : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ}) dom φ F sh := by
    simpa using h
  have key : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → ∃ x, (x, o.1) ∈ dom ∧ φ (x, o.1) = y ∧
      (IsFoldTangent σ.M ((0 : Fin 0 → ℝ), y, s) ↔ x = Pi.single p (x p)) ∧
      y (axisDir k n) = x p := fun y hy ↦ by
    obtain ⟨V, dom', φ', F', sh', -, hyV, -, hc, -, -, -, hq⟩ :=
      exists_isBirthChart_near σ isOpen_univ h' isCompact_singleton (subset_univ {y})
        fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hy
    obtain ⟨x, hx, rfl⟩ := (hc.mem_iff y s).1 ⟨hy, hyV y rfl⟩
    obtain ⟨hx₀, e⟩ := hq _ hx rfl
    refine ⟨x, hx₀, e.symm, ⟨hc.eq_single_of_isFoldTangent hn inter_subset_left hx,
      fun hax ↦ ?_⟩, hc.part_axisDir hn hx⟩
    rw [hax] at hx ⊢
    exact hc.isFoldTangent_single hn inter_subset_left hx
  refine ⟨fun ⟨hy, hf, hX⟩ ↦ ?_, fun ⟨hx, e⟩ ↦ ?_⟩
  · obtain ⟨x, hx, e, hiff, hxp⟩ := key y hy
    obtain rfl : x = Pi.single p X := (hiff.1 hf).trans (by rw [← hxp, hX])
    exact ⟨hx, e⟩
  · have hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := (h.mem_iff y o).2 ⟨_, hx, e⟩
    obtain ⟨x, hx', e', hiff, hxp⟩ := key y hy
    obtain rfl : x = Pi.single p X :=
      (Prod.mk.inj (h.injOn hx' hx (Prod.ext (e'.trans e.symm) rfl))).1
    exact ⟨hy, hiff.2 (by simp), hxp.trans (by simp)⟩

/-- The fold of a member is the axis in the domain. -/
theorem mem_foldSet_iff :
    X ∈ foldSet σ s ↔ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom :=
  ⟨fun ⟨_, hy⟩ ↦ ((mem_foldPoints_iff hn h).1 hy).1,
    fun hx ↦ ⟨_, (mem_foldPoints_iff hn h).2 ⟨hx, rfl⟩⟩⟩

/-- **The value at the fold is the profile** of each chart of the member. -/
theorem foldValue_eq (hX : X ∈ foldSet σ s) :
    foldValue σ (X, s) =
      axisRestriction (fun y ↦ F (y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p X := by
  obtain ⟨hx, e⟩ := (mem_foldPoints_iff hn h).1 hX.some_mem
  rw [foldValue, dif_pos hX, ← e, h.last_eq _ hx]
  rfl

end Member

namespace HasMemberCharts

variable (hc : HasMemberCharts σ p) {z : ℝ × ExtSimplex l} {y : Fin (k + (n + 1)) → ℝ}
include hn hc

/-- There is one point of the fold over each of its elements. -/
theorem foldPoints_eq {y' : Fin (k + (n + 1)) → ℝ} (hy : y ∈ foldPoints σ z)
    (hy' : y' ∈ foldPoints σ z) : y = y' := by
  obtain ⟨dom, φ, F, sh, h⟩ := hc z.2
  exact ((mem_foldPoints_iff hn h).1 hy).2.symm.trans ((mem_foldPoints_iff hn h).1 hy').2

/-- The value at the fold is the last time of its point. -/
theorem foldValue_eq_last (hy : y ∈ foldPoints σ z) :
    foldValue σ z = y (Fin.last (k + n)) := by
  have hz : z.1 ∈ foldSet σ z.2 := ⟨y, hy⟩
  rw [foldValue, dif_pos hz, hc.foldPoints_eq hn hz.some_mem hy]

/-- **The fold is open and its value is jointly smooth**: near each of its elements it is a
smooth function of the axis value and the parameter with positive third derivative, and at a
critical point of this function the vertical space is horizontal. -/
theorem exists_profile (hz : z.1 ∈ foldSet σ z.2) :
    ∃ g : ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
      (∀ w X, 0 < iteratedDeriv 3 (fun Y ↦ g (Y, w)) X) ∧
      (∀ᶠ w in 𝓝 z, w.1 ∈ foldSet σ w.2 ∧ foldValue σ w = g (w.1, w.2.1)) ∧
      ∀ y ∈ foldPoints σ z, deriv (fun Y ↦ g (Y, z.2.1)) z.1 = 0 →
        ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, z.2), v.2 (Fin.last (k + n)) = 0 := by
  obtain ⟨y, hy, hfold, hyX⟩ := hz
  obtain ⟨dom, φ, F, sh, h⟩ := hc z.2
  have h' : IsBirthChart p (memberOverPoint σ.M z.2 ∩ {y | y.2.1 ∈ univ}) dom φ F sh := by
    simpa using h
  obtain ⟨V, dom', φ', F', sh', -, hyV, -, hch, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ h' isCompact_singleton (subset_univ {y})
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hy
  obtain ⟨x, hx, rfl⟩ := (hch.mem_iff y z.2).1 ⟨hy, hyV y rfl⟩
  obtain rfl : x = Pi.single p z.1 := (hch.eq_single_of_isFoldTangent hn inter_subset_left hx
    hfold).trans (by rw [← hyX, hch.part_axisDir hn hx])
  have hax : ContDiff ℝ ∞ fun w : ℝ × (Fin (l + 1) → ℝ) ↦
      ((Pi.single p w.1 : Fin (n + 1) → ℝ), w.2) :=
    ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp contDiff_fst).prodMk
      contDiff_snd
  refine ⟨fun w ↦ F' (Pi.single p w.1, w.2), hch.contDiff_height.comp hax,
    fun w X ↦ (hch.isAxisFunction w).third X, ?_, fun y' hy' hd v hv ↦ ?_⟩
  · filter_upwards [(hax.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).continuousAt.preimage_mem_nhds
        (hch.isOpen.mem_nhds hx)] with w hw
    have hmem : φ' (Pi.single p w.1, w.2.1) ∈ foldPoints σ w :=
      ⟨inter_subset_left ((hch.mem_iff _ w.2).2 ⟨_, hw, rfl⟩),
        hch.isFoldTangent_single hn inter_subset_left hw,
        (hch.part_axisDir hn hw).trans (by simp)⟩
    exact ⟨⟨_, hmem⟩, (hc.foldValue_eq_last hn hmem).trans (hch.last_eq _ hw)⟩
  · rw [hc.foldPoints_eq hn hy' ⟨hy, hfold, hyX⟩] at hv
    obtain ⟨u, hu⟩ : v.2 ∈ LinearMap.range
        (fderiv ℝ (fun y ↦ φ' (y, z.2.1)) (Pi.single p z.1)).toLinearMap := by
      rw [← hch.verticalCoords_eq_range inter_subset_left hx]
      exact ⟨v, hv, rfl⟩
    rw [← hu, ContinuousLinearMap.coe_coe, hch.fderiv_coord hx _ (fun y hy ↦ hch.last_eq _ hy),
      (hch.isAxisFunction z.2.1).fderiv_single ((hch.contDiff_height.comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp))]
    exact mul_eq_zero_of_right _ hd

/-- The fold is open. -/
theorem isOpen_foldSet : IsOpen {z : ℝ × ExtSimplex l | z.1 ∈ foldSet σ z.2} :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦
    let ⟨_, _, _, hg, _⟩ := hc.exists_profile hn hz
    hg.mono fun _ hw ↦ hw.1

/-- The value at the fold has no critical point over the intervals of the last time. -/
theorem deriv_foldValue_ne_zero (hz : z.1 ∈ foldSet σ z.2) {c : Fin (K (Fin.last (k + n)) + 1)}
    (hv : foldValue σ z ∈
      Icc ((σ.I (Fin.last (k + n))).a c z.2) ((σ.I (Fin.last (k + n))).b c z.2)) :
    deriv (fun Y ↦ foldValue σ (Y, z.2)) z.1 ≠ 0 := fun hd ↦ by
  obtain ⟨g, -, -, hg, hhor⟩ := hc.exists_profile hn hz
  obtain ⟨y, hy⟩ := hz
  have hd' : deriv (fun Y ↦ g (Y, z.2.1)) z.1 = 0 :=
    (EventuallyEq.deriv_eq (((Continuous.prodMk_left z.2).tendsto z.1).eventually hg |>.mono
      fun _ hY ↦ hY.2.symm)).trans hd
  rw [hc.foldValue_eq_last hn hy] at hv
  exact not_mem_interval_of_horizontal σ hy.1 le_rfl (fun v hv' ↦ hhor y hy hd' v hv') c hv

end HasMemberCharts

include hn in
/-- The fold lies in the box of the axis direction and avoids its intervals. -/
theorem notMem_interval_of_mem_foldSet {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2)
    (c : Fin (K (axisDir k n) + 1)) :
    z.1 ∈ Ioo ((σ.I (axisDir k n)).a 0 z.2) ((σ.I (axisDir k n)).b (Fin.last _) z.2) ∧
      z.1 ∉ Icc ((σ.I (axisDir k n)).a c z.2) ((σ.I (axisDir k n)).b c z.2) := by
  obtain ⟨y, hy, hf, hX⟩ := hz
  rw [← hX]
  exact ⟨σ.subset_box _ hy (axisDir k n),
    hf.notMem_interval hn hy (axisDir_ne_last hn) c⟩

/-- The value at the fold lies in the box of the last time. -/
theorem foldValue_mem_Ioo {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2) :
    foldValue σ z ∈ Ioo ((σ.I (Fin.last (k + n))).a 0 z.2)
      ((σ.I (Fin.last (k + n))).b (Fin.last _) z.2) := by
  rw [foldValue, dif_pos hz]
  exact σ.subset_box _ hz.some_mem.1 _

include hn in
/-- **The fold is closed in the box.**  A limit of points of the fold with last time inside the
box is a point of the fold. -/
theorem mem_foldSet_of_mem_closure {z : ℝ × ExtSimplex l} {v : ℝ}
    (hz : (z, v) ∈ closure ((fun w ↦ (w, foldValue σ w)) '' {w | w.1 ∈ foldSet σ w.2}))
    (hv : v ∈ Ioo ((σ.I (Fin.last (k + n))).a 0 z.2)
      ((σ.I (Fin.last (k + n))).b (Fin.last _) z.2)) :
    ∃ y ∈ foldPoints σ z, y (Fin.last (k + n)) = v := by
  set T := σ.I (Fin.last (k + n))
  obtain ⟨α, hα, hαv⟩ := exists_between hv.1
  obtain ⟨β, hβv, hβ⟩ := exists_between hv.2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((T.continuous_a 0).continuousAt.eventually_lt continuousAt_const hα).and
      (continuousAt_const.eventually_lt (T.continuous_b _).continuousAt hβ))
  let S : Set (ExtSimplex l) := Metric.closedBall z.2 (r / 2)
  have hS : IsCompact S :=
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const :
      IsClosed {x : Fin (l + 1) → ℝ | ∑ i, x i = 1}).isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_closedBall z.2.1 (r / 2))
  let A : ∀ i, ExtSimplex l → ℝ := fun i t ↦
    if i = Fin.last (k + n) then α else (σ.I i).b 0 t
  let B : ∀ i, ExtSimplex l → ℝ := fun i t ↦
    if i = Fin.last (k + n) then β else (σ.I i).a (Fin.last _) t
  have hA : ∀ i, Continuous (A i) := fun i ↦ by
    by_cases hi : i = Fin.last (k + n) <;> simp only [A, hi, ite_true, ite_false]
    exacts [continuous_const, (σ.I i).continuous_b 0]
  have hB : ∀ i, Continuous (B i) := fun i ↦ by
    by_cases hi : i = Fin.last (k + n) <;> simp only [B, hi, ite_true, ite_false]
    exacts [continuous_const, (σ.I i).continuous_a _]
  let C : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l) :=
    {w | w.2 ∈ S ∧ ∀ i, w.1 i ∈ Icc (A i w.2) (B i w.2)}
  have hC : IsCompact C := by
    refine ((hS.prod (isCompact_univ_pi
      fun _ : Fin (k + (n + 1)) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
      (f := fun w : ExtSimplex l × (Fin (k + (n + 1)) → ℝ) ↦
        ((fun i ↦ A i w.1 + w.2 i * (B i w.1 - A i w.1)), w.1)) ?_).of_isClosed_subset ?_
      fun w ⟨hwS, hw⟩ ↦ ?_
    · exact (continuous_pi fun i ↦ ((hA i).comp continuous_fst).add
        (((continuous_apply i).comp continuous_snd).mul
          (((hB i).comp continuous_fst).sub ((hA i).comp continuous_fst)))).prodMk continuous_fst
    · simp only [C, Set.ofPred_and, Set.ofPred_forall]
      exact (Metric.isClosed_closedBall.preimage continuous_snd).inter <| isClosed_iInter fun i ↦
        (isClosed_le ((hA i).comp continuous_snd) ((continuous_apply i).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply i).comp continuous_fst) ((hB i).comp continuous_snd))
    · choose θ hθ he using fun i ↦ CobordismGeneral.Generation.exists_add_mul_sub_eq (hw i)
      exact ⟨(w.2, θ), ⟨hwS, fun i _ ↦ hθ i⟩, Prod.ext (funext he) rfl⟩
  have hCbox : C ⊆ boxFamily σ.I := fun w ⟨hwS, hw⟩ i ↦ by
    have hwi := hw i
    by_cases hi : i = Fin.last (k + n)
    · subst hi
      simp only [A, B, ite_true] at hwi
      obtain ⟨h₁, h₂⟩ := hball (y := w.2) ((Metric.mem_closedBall.1 hwS).trans_lt (by linarith))
      exact ⟨h₁.trans_le hwi.1, hwi.2.trans_lt h₂⟩
    · simp only [A, B, hi, ite_false] at hwi
      exact ⟨((σ.I i).lt 0 w.2).trans_le hwi.1, hwi.2.trans_lt ((σ.I i).lt _ w.2)⟩
  -- the points of the fold in the window and their limit
  let N : Set (Total 0 (k + (n + 1)) l) :=
    {x | x ∈ σ.M ∧ x.2 ∈ C ∧ IsFoldTangent σ.M x}
  let read : Total 0 (k + (n + 1)) l → (ℝ × ExtSimplex l) × ℝ :=
    fun x ↦ ((x.2.1 (axisDir k n), x.2.2), x.2.1 (Fin.last (k + n)))
  have hread : Continuous read := by fun_prop
  have hzN : (z, v) ∈ closure (read '' N) := by
    refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
    obtain ⟨_, ⟨hwU, hwS, hwα, hwβ⟩, w, hw, rfl⟩ := mem_closure_iff_nhds.1 hz _
      (inter_mem hU (prod_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds z.2 (half_pos hr))) (Icc_mem_nhds hαv hβv)))
    set y : Fin (k + (n + 1)) → ℝ := hw.some
    obtain ⟨hy, hf, hX⟩ : y ∈ foldPoints σ w := hw.some_mem
    have e : foldValue σ w = y (Fin.last (k + n)) := dif_pos hw
    refine ⟨read ((0 : Fin 0 → ℝ), y, w.2), by simpa [read, hX, ← e] using hwU, _,
      ⟨hy, ⟨hwS, fun i ↦ ?_⟩, hf⟩, rfl⟩
    by_cases hi : i = Fin.last (k + n)
    · subst hi
      simp only [A, B, ite_true]
      exact e ▸ ⟨hwα, hwβ⟩
    · simp only [A, B, hi, ite_false]
      have hb := σ.subset_box _ hy i
      have hnot := hf.notMem_interval hn hy hi
      exact ⟨le_of_lt (not_le.1 fun e ↦ hnot 0 ⟨hb.1.le, e⟩),
        le_of_lt (not_le.1 fun e ↦ hnot _ ⟨e, hb.2.le⟩)⟩
  have hMC : IsCompact (σ.M ∩ Prod.snd ⁻¹' C) := σ.proper C hCbox hC
  obtain ⟨y, ⟨hyM, -⟩, hy⟩ : ∃ y ∈ σ.M ∩ Prod.snd ⁻¹' C,
      ClusterPt y (comap read (𝓝 (z, v)) ⊓ 𝓟 N) := by
    have : NeBot (comap read (𝓝 (z, v)) ⊓ 𝓟 N) := by
      refine inf_principal_neBot_iff.2 fun U hU ↦ ?_
      obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
      obtain ⟨_, hxW, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hzN W hW
      exact ⟨x, hWU hxW, hx⟩
    exact hMC (inf_le_right.trans (principal_mono.2 fun x hx ↦ ⟨hx.1, hx.2.1⟩))
  have hy' : read y = (z, v) := tendsto_nhds_unique'
    (l := 𝓝 y ⊓ (comap read (𝓝 (z, v)) ⊓ 𝓟 N)) hy ((hread.tendsto y).mono_left inf_le_left)
    (tendsto_comap.mono_left (inf_le_right.trans inf_le_left))
  have hfold : IsFoldTangent σ.M y := isFoldTangent_of_mem_closure hyM fun U hU ↦ by
    obtain ⟨x, hxU, hxN⟩ := clusterPt_principal_iff.1 (hy.mono inf_le_right) U hU
    exact ⟨x, hxU, hxN.1, hxN.2.2⟩
  obtain ⟨y₀, y₁, s⟩ := y
  obtain rfl : y₀ = 0 := Subsingleton.elim _ _
  simp only [read, Prod.mk.injEq] at hy'
  obtain ⟨⟨hX, rfl⟩, hv'⟩ : ((y₁ (axisDir k n) = z.1 ∧ s = z.2) ∧ _ = v) :=
    ⟨Prod.mk.inj (hy'.1 : (y₁ (axisDir k n), s) = (z.1, z.2)), hy'.2⟩
  exact ⟨y₁, ⟨hyM, hfold, hX⟩, hv'⟩

section Faces

variable {m : ℕ} {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K m} {f : Fin (m + 1) → Fin (l + 1)}
  (hM : σ'.M = Total.map f ⁻¹' σ.M) {z : ℝ × ExtSimplex m}
include hM

omit hn in
/-- The points of the fold of a face. -/
theorem foldPoints_map : foldPoints σ' z = foldPoints σ (z.1, ExtSimplex.map f z.2) := by
  ext y
  simp only [foldPoints, hM, mem_preimage, IsFoldTangent, mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ?_
  rw [σ.verticalSpace_spatial f _ hy]
  rfl

omit hn in
/-- The fold of a face. -/
theorem foldSet_map : z.1 ∈ foldSet σ' z.2 ↔ z.1 ∈ foldSet σ (ExtSimplex.map f z.2) := by
  simp only [foldSet, mem_ofPred_eq, foldPoints_map hM]

omit hn in
/-- The value at the fold of a face. -/
theorem foldValue_map (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
    (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s)) :
    foldValue σ' z = foldValue σ (z.1, ExtSimplex.map f z.2) := by
  by_cases hz : z.1 ∈ foldSet σ' z.2
  · have hz' := (foldSet_map hM).1 hz
    simp only [foldValue, dif_pos hz, dif_pos hz']
    refine congrArg (fun y : Fin (k + (n + 1)) → ℝ ↦ y (Fin.last (k + n))) ?_
    simp only [Set.Nonempty.some, foldPoints_map hM]
  · simp [foldValue, hz, mt (foldSet_map hM).2 hz, hI]

omit hn in
/-- Faces keep charts of the members. -/
theorem HasMemberCharts.map (hc : HasMemberCharts σ p) : HasMemberCharts σ' p := fun s ↦ by
  obtain ⟨dom, φ, F, sh, h⟩ := hc (ExtSimplex.map f s)
  exact ⟨dom, φ, F, sh, by
    rwa [show memberOverPoint σ'.M s = memberOverPoint σ.M (ExtSimplex.map f s) from
      Set.ext fun y ↦ by simp [memberOverPoint, hM, Total.map, ExtSimplex.map]]⟩

end Faces

end TangleGeneral.Higher
