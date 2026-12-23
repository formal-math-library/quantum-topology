import Canon.TangleGeneral.Generation.Proofs.Pair.Data
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Deformations of pair data

Pair data pull back along maps of vertices, as their families of curves do, and agreement is an
equivalence kept by pulling back. A deformation of pair data takes data and a number at each
vertex, respects agreement and commutes with pulling back; the numbers give a smooth function
with values in the unit interval on the extended simplex.

## Main definitions

* `TangleGeneral.Generation.PairData.comap`: data over a map of vertices.
* `TangleGeneral.Generation.vertexRamp`: the function of numbers at the vertices.
* `TangleGeneral.Generation.PairDeformation`: the deformations.

## Main results

* `TangleGeneral.Generation.PairData.toMarked_comap`: naturality of the families.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

/-- The value in the unit interval of numbers at the vertices. -/
def vertexRamp (w : Fin (l + 1) → ℝ) (x : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ i, w i * x i)

/-- It is smooth. -/
theorem contDiff_vertexRamp (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (vertexRamp w) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- It lies in the unit interval. -/
theorem vertexRamp_mem (w x : Fin (l + 1) → ℝ) : vertexRamp w x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- It commutes with maps of vertices. -/
theorem vertexRamp_comp (w : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1))
    (x : Fin (m + 1) → ℝ) :
    vertexRamp (w ∘ f) x = vertexRamp w (ExtSimplex.pushforward f x) := by
  refine congrArg Real.smoothTransition ?_
  simp only [ExtSimplex.pushforward, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, Finset.mul_sum, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ f fun i ↦ w (f i) * x i]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The numbers `0` give the constant `0`. -/
@[simp]
theorem vertexRamp_zero (x : Fin (l + 1) → ℝ) : vertexRamp (fun _ ↦ 0) x = 0 := by
  simp [vertexRamp]

/-- The numbers `1` give `1` on the extended simplex. -/
@[simp]
theorem vertexRamp_one (s : ExtSimplex l) : vertexRamp (fun _ ↦ 1) s.1 = 1 := by
  simp [vertexRamp, s.2]

namespace PairData

/-- The data over a map of vertices. -/
def comap (f : Fin (m + 1) → Fin (l + 1)) (D : PairData kk c l) : PairData kk c m where
  I i := (D.I i).spatial f
  arc := D.arc.comap f
  cell s := D.cell (ExtSimplex.map f s)
  profile s := D.profile (ExtSimplex.map f s)
  unit s := D.unit (ExtSimplex.map f s)
  up := D.up
  turn q := D.turn (q.1, ExtSimplex.map f q.2.1, q.2.2)
  continuousOn_turn := D.continuousOn_turn.comp (continuous_fst.prodMk
    (((ExtSimplex.continuous_map f).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn fun _ hq ↦ hq
  turn_ne_zero _ hq := D.turn_ne_zero _ hq
  turn_zero s := D.turn_zero (ExtSimplex.map f s)
  turn_one s := D.turn_one (ExtSimplex.map f s)
  mark p := D.mark (p.1, ExtSimplex.map f p.2)
  continuousOn_mark := D.continuousOn_mark.comp (continuous_fst.prodMk
    ((ExtSimplex.continuous_map f).comp continuous_snd)).continuousOn fun _ hp ↦ hp
  mark_pos s := D.mark_pos (ExtSimplex.map f s)

/-- **The families of curves commute with maps of vertices.** -/
theorem toMarked_comap (f : Fin (m + 1) → Fin (l + 1)) (D : PairData kk c l) :
    (D.comap f).toMarked = D.toMarked.spatial f := by
  have htime : ∀ x ∈ (D.comap f).openCurve.carrier,
      (D.comap f).openCurve.coord x.2 = D.openCurve.coord (x.2.1, ExtSimplex.map f x.2.2) := by
    intro x hx
    obtain ⟨hv, hxe⟩ := (D.comap f).openCurve.coord_spec hx
    refine ((congrArg D.openCurve.coord ?_).trans
      (D.openCurve.coord_path (s := ExtSimplex.map f x.2.2) hv)).symm
    exact Prod.ext hxe rfl
  refine MarkedSimplex.ext_mark
    (TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun s v hv _ t ↦ ?_) fun q hq _ ↦ ?_
  · refine Curve.normalPlane_congr
      (hv := (D.comap f).openCurve.boxVector_line_ne_zero (q := (v, s)) hv t)
      (hw := D.openCurve.boxVector_line_ne_zero (q := (v, ExtSimplex.map f s)) hv t)
      (congrArg boxVector ?_)
    show (D.comap f).openCurve.line _ = D.openCurve.line _
    rw [htime (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s) hv]
    rfl
  · change (D.comap f).mark ((D.comap f).time _, q.2) = D.mark (D.time _, ExtSimplex.map f q.2)
    rw [time, htime (fun i ↦ q.1 (Sum.inl i), fun i ↦ q.1 (Sum.inr i), q.2) hq]
    rfl

/-- Data agree with themselves. -/
theorem Agree.refl (D : PairData kk c l) : Agree D D :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩⟩

/-- Agreement is symmetric. -/
theorem Agree.symm {D D' : PairData kk c l} (h : Agree D D') : Agree D' D :=
  ⟨h.I_eq.symm, h.up_eq.symm, fun s ↦ (h.times_eq s).symm,
    fun s v hv ↦ (h.path_eq s v ((h.times_eq s).superset hv)).symm,
    fun s v hv ↦ (h.mark_eq s v ((h.times_eq s).superset hv)).symm, fun s v hv t ↦ by
      obtain ⟨a, ha, e⟩ := h.turn_eq s v ((h.times_eq s).superset hv) t
      exact ⟨a⁻¹, inv_pos.2 ha, by rw [e, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]⟩⟩

/-- Agreement is transitive. -/
theorem Agree.trans {D D' D'' : PairData kk c l} (h : Agree D D') (h' : Agree D' D'') :
    Agree D D'' :=
  ⟨h.I_eq.trans h'.I_eq, h.up_eq.trans h'.up_eq, fun s ↦ (h.times_eq s).trans (h'.times_eq s),
    fun s v hv ↦ (h.path_eq s v hv).trans (h'.path_eq s v ((h.times_eq s).subset hv)),
    fun s v hv ↦ (h.mark_eq s v hv).trans (h'.mark_eq s v ((h.times_eq s).subset hv)),
    fun s v hv t ↦ by
      obtain ⟨a, ha, e⟩ := h.turn_eq s v hv t
      obtain ⟨b, hb, e'⟩ := h'.turn_eq s v ((h.times_eq s).subset hv) t
      exact ⟨b * a, mul_pos hb ha, by rw [e', e, smul_smul]⟩⟩

/-- Agreement is kept by pulling back. -/
theorem Agree.comap (f : Fin (m + 1) → Fin (l + 1)) {D D' : PairData kk c l} (h : Agree D D') :
    Agree (D.comap f) (D'.comap f) :=
  ⟨funext fun i ↦ congrArg (IntSimplex.spatial f) (congrFun h.I_eq i), h.up_eq,
    fun s ↦ h.times_eq (ExtSimplex.map f s), fun s ↦ h.path_eq (ExtSimplex.map f s),
    fun s ↦ h.mark_eq (ExtSimplex.map f s), fun s ↦ h.turn_eq (ExtSimplex.map f s)⟩

/-- The least slopes lie in a set. -/
def HasSlopes (D : PairData kk c l) (J : Set ℝ) : Prop :=
  ∀ s : ExtSimplex l, deriv (D.arc.height s) 0 ∈ J

end PairData

variable (kk c) in
/-- **A deformation of pair data**: data from data and numbers at the vertices, up to agreement,
natural in the vertices. -/
structure PairDeformation (J : Set ℝ) where
  /-- The deformed data. -/
  deform : ∀ {l : ℕ}, (Fin (l + 1) → ℝ) → PairData kk c l → PairData kk c l
  /-- They depend on the data up to agreement. -/
  agree : ∀ {l : ℕ} (w : Fin (l + 1) → ℝ) {D D' : PairData kk c l}, D.HasSlopes J →
    D.Agree D' → (deform w D).Agree (deform w D')
  /-- They commute with maps of vertices. -/
  comap : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (D : PairData kk c l), D.HasSlopes J →
      ((deform w D).comap f).Agree (deform (w ∘ f) (D.comap f))
  /-- They keep the least slopes in the set. -/
  slopes : ∀ {l : ℕ} (w : Fin (l + 1) → ℝ) (D : PairData kk c l), D.HasSlopes J →
    (deform w D).HasSlopes J

end TangleGeneral.Generation
