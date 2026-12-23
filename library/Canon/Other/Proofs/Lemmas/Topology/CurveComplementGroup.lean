import Canon.Other.Proofs.Lemmas.Topology.PathClassModulo
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Subpath

/-!
# The fundamental group of a complement of curves is generated near the curves

Let `S` be a union of finitely many smooth curves in a convex set `K` of space with interior
points. A normal subgroup of the fundamental group of `K \ S` that holds the small loops around
each point of `S` is everything: a loop may be replaced by a polygon, the polygon coned from a
point in general position, and the triangles cut up until they are small.

## Main results

* `Canon.isPathConnected_sdiff_curves`
* `Canon.eq_top_of_killsLoops`
-/

noncomputable section

open scoped unitInterval
open AffineMap (lineMap)
open Set Metric

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} (γ : ι → ℝ → Space) (K : Set Space)

/-- The union of finitely many arcs. -/
def curveUnion : Set Space := ⋃ i, γ i '' Icc 0 1

variable {γ K}

/-- Finitely many arcs make up a compact set. -/
theorem isCompact_curveUnion [Finite ι] (hγ : ∀ i, ContDiff ℝ 1 (γ i)) :
    IsCompact (curveUnion γ) :=
  isCompact_iUnion fun i => isCompact_Icc.image (hγ i).continuous

/-- The straight path between two points of a set that holds their segment. -/
def straightPath {s : Set Space} (a b : s) (h : segment ℝ a.1 b.1 ⊆ s) : Path a b where
  toFun t := ⟨lineMap a.1 b.1 (t : ℝ),
    h (segment_eq_image_lineMap ℝ a.1 b.1 ▸ mem_image_of_mem _ t.2)⟩
  continuous_toFun :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := by simp
  target' := by simp

/-- A straight path stays in a convex set that holds its ends. -/
theorem straightPath_mem {s W : Set Space} (hW : Convex ℝ W) {a b : s}
    {h : segment ℝ a.1 b.1 ⊆ s} (ha : a.1 ∈ W) (hb : b.1 ∈ W) (t : I) :
    (straightPath a b h t : Space) ∈ W :=
  hW.lineMap_mem ha hb t.2

/-- Two paths in a convex part of a set are homotopic in the set. -/
theorem homotopic_of_convex_subset {s W : Set Space} (hW : Convex ℝ W) (hWs : W ⊆ s) {a b : s}
    {α β : Path a b} (hα : ∀ t, (α t : Space) ∈ W) (hβ : ∀ t, (β t : Space) ∈ W) :
    α.Homotopic β :=
  ⟨{ toFun := fun z => ⟨lineMap (α z.2 : Space) (β z.2) (z.1 : ℝ),
        hWs (hW.lineMap_mem (hα _) (hβ _) z.1.2)⟩
     continuous_toFun := by
       refine Continuous.subtype_mk ?_ _
       simp only [AffineMap.lineMap_apply_module]
       fun_prop
     map_zero_left := fun t => Subtype.ext (by simp)
     map_one_left := fun t => Subtype.ext (by simp)
     prop' := fun u t ht => Subtype.ext (by
       rcases ht with rfl | rfl <;> simp [AffineMap.lineMap_apply_module, ← add_smul]) }⟩

section GeneralPosition

variable (γ)

/-- The apices `q` for which the segment from `x • q + c` to `x' • q + c'` meets a curve at a
point that moves with `q`. -/
def badApices (x x' : ℝ) (c c' : Space) : Set Space :=
  ⋃ i, (fun z : ℝ × ℝ => ((1 - z.2) * x + z.2 * x')⁻¹ •
    (γ i z.1 - ((1 - z.2) • c + z.2 • c'))) '' {z | 0 < (1 - z.2) * x + z.2 * x'}

variable {γ}

/-- For an apex in general position a segment meets the curves only where it does not move. -/
theorem notMem_curveUnion_of_notMem_badApices {x x' : ℝ} {c c' q : Space}
    (hq : q ∉ badApices γ x x' c c') {t : ℝ} (ht : 0 < (1 - t) * x + t * x') :
    (1 - t) • (x • q + c) + t • (x' • q + c') ∉ curveUnion γ := by
  intro h
  obtain ⟨i, s, -, hs⟩ := mem_iUnion.1 h
  refine hq (mem_iUnion.2 ⟨i, (s, t), ht, ?_⟩)
  show ((1 - t) * x + t * x')⁻¹ • (γ i s - ((1 - t) • c + t • c')) = q
  rw [inv_smul_eq_iff₀ ht.ne', hs]
  module

/-- Bad apices form a thin set. -/
theorem dimH_badApices_le [Finite ι] (hγ : ∀ i, ContDiff ℝ 1 (γ i)) (x x' : ℝ) (c c' : Space) :
    dimH (badApices γ x x' c c') ≤ 2 := by
  rw [badApices, dimH_iUnion]
  refine iSup_le fun i => ?_
  have hconv : Convex ℝ {z : ℝ × ℝ | 0 < (1 - z.2) * x + z.2 * x'} := by
    intro z hz w hw a b ha hb hab
    show 0 < (1 - (a • z + b • w).2) * x + (a • z + b • w).2 * x'
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    rcases ha.eq_or_lt with rfl | ha
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith
    · nlinarith [mul_pos ha hz, mul_nonneg hb (le_of_lt hw)]
  have hd : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => ((1 - z.2) * x + z.2 * x')⁻¹ •
      (γ i z.1 - ((1 - z.2) • c + z.2 • c'))) {z | 0 < (1 - z.2) * x + z.2 * x'} := by
    refine ContDiffOn.smul (((show ContDiff ℝ 1 fun z : ℝ × ℝ => (1 - z.2) * x + z.2 * x' by
      fun_prop).contDiffOn).inv fun z hz => ne_of_gt hz) ?_
    exact ((hγ i).comp contDiff_fst).contDiffOn.sub (by fun_prop)
  refine (hd.dimH_image_le hconv subset_rfl).trans ((dimH_mono (subset_univ _)).trans ?_)
  simp [Real.dimH_univ_eq_finrank]

/-- An open set holds an apex in general position for countably many segments. -/
theorem exists_apex [Finite ι] (hγ : ∀ i, ContDiff ℝ 1 (γ i)) {O : Set Space} (hO : IsOpen O)
    (hne : O.Nonempty) {κ : Type*} [Countable κ] (x x' : κ → ℝ) (c c' : κ → Space) :
    ∃ q ∈ O, ∀ k, q ∉ badApices γ (x k) (x' k) (c k) (c' k) := by
  have hd : Dense (⋃ k, badApices γ (x k) (x' k) (c k) (c' k))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun k => dimH_badApices_le hγ _ _ _ _) ?_
    simp
    norm_num
  obtain ⟨q, hqO, hq⟩ := hd.inter_open_nonempty O hO hne
  exact ⟨q, hqO, fun k hk => hq (mem_iUnion.2 ⟨k, hk⟩)⟩

/-- The complement of the curves in a convex set with interior points is path connected. -/
theorem isPathConnected_sdiff_curves [Finite ι] (hγ : ∀ i, ContDiff ℝ 1 (γ i))
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) :
    IsPathConnected (K \ curveUnion γ) := by
  have join : ∀ a ∈ K \ curveUnion γ, ∀ q ∈ interior K,
      q ∉ badApices γ 0 1 a 0 → JoinedIn (K \ curveUnion γ) a q := fun a ha q hq hb => by
    refine JoinedIn.of_segment_subset fun y hy => ⟨hK.segment_subset ha.1 (interior_subset hq) hy,
      ?_⟩
    rw [segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa using ha.2
    · simpa using notMem_curveUnion_of_notMem_badApices hb (t := t) (by simpa using ht0)
  have hne : (K \ curveUnion γ).Nonempty := by
    obtain ⟨q, hqi, hq⟩ := exists_apex hγ isOpen_interior hKi (κ := Unit)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    refine ⟨q, interior_subset hqi, ?_⟩
    simpa using notMem_curveUnion_of_notMem_badApices (hq ()) (t := 0) (by norm_num)
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨q, hqi, hq⟩ := exists_apex hγ isOpen_interior hKi (κ := Bool)
    (fun _ => 0) (fun _ => 1) (fun e => bif e then a else b) (fun _ => 0)
  exact (join a ha q hqi (hq true)).trans (join b hb q hqi (hq false)).symm

end GeneralPosition

section Generation

variable {x₀ : ↥(K \ curveUnion γ)} (p : ∀ a, Path x₀ a)
  (N : Subgroup (FundamentalGroup ↥(K \ curveUnion γ) x₀)ᵐᵒᵖ) [N.Normal]

open scoped Classical in
/-- The class modulo `N` of the segment between two points, where that lies in the complement. -/
def segmentClass (a b : Space) : (FundamentalGroup ↥(K \ curveUnion γ) x₀)ᵐᵒᵖ ⧸ N :=
  if h : segment ℝ a b ⊆ K \ curveUnion γ then
    QuotientGroup.mk (basedClass p (straightPath ⟨a, h (left_mem_segment ℝ a b)⟩
      ⟨b, h (right_mem_segment ℝ a b)⟩ h))
  else 1

/-- The class of a segment between points of the complement. -/
theorem segmentClass_eq {a b : ↥(K \ curveUnion γ)}
    (h : segment ℝ a.1 b.1 ⊆ K \ curveUnion γ) :
    segmentClass p N a.1 b.1 = QuotientGroup.mk (basedClass p (straightPath a b h)) := by
  rw [segmentClass, dif_pos h]

/-- A segment split at one of its points. -/
theorem segmentClass_mul {a b d : Space} (h : segment ℝ a b ⊆ K \ curveUnion γ)
    (hd : d ∈ segment ℝ a b) :
    segmentClass p N a d * segmentClass p N d b = segmentClass p N a b := by
  have h1 : segment ℝ a d ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hd
  have h2 : segment ℝ d b ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset hd (right_mem_segment ℝ a b)
  rw [segmentClass_eq p N (a := ⟨a, h (left_mem_segment ℝ a b)⟩) (b := ⟨d, h hd⟩) (h1.trans h),
    segmentClass_eq p N (a := ⟨d, h hd⟩) (b := ⟨b, h (right_mem_segment ℝ a b)⟩) (h2.trans h),
    segmentClass_eq p N (a := ⟨a, h (left_mem_segment ℝ a b)⟩)
      (b := ⟨b, h (right_mem_segment ℝ a b)⟩) h, ← QuotientGroup.mk_mul, ← basedClass_trans]
  refine congrArg _ (basedClass_congr p (homotopic_of_convex_subset
    (convex_segment a b) h ?_ fun t => ?_))
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact straightPath_mem (convex_segment a b) (left_mem_segment ℝ a b) hd _
    · exact straightPath_mem (convex_segment a b) hd (right_mem_segment ℝ a b) _
  · exact straightPath_mem (convex_segment a b) (left_mem_segment ℝ a b)
      (right_mem_segment ℝ a b) _

/-- A segment run back. -/
theorem segmentClass_symm {a b : Space} (h : segment ℝ a b ⊆ K \ curveUnion γ) :
    segmentClass p N a b * segmentClass p N b a = 1 := by
  have h' : segment ℝ b a ⊆ K \ curveUnion γ := segment_symm ℝ a b ▸ h
  rw [segmentClass_eq p N (a := ⟨a, h (left_mem_segment ℝ a b)⟩)
      (b := ⟨b, h (right_mem_segment ℝ a b)⟩) h,
    segmentClass_eq p N (a := ⟨b, h (right_mem_segment ℝ a b)⟩)
      (b := ⟨a, h (left_mem_segment ℝ a b)⟩) h', ← QuotientGroup.mk_mul, ← basedClass_trans,
    basedClass_congr p (homotopic_of_convex_subset (convex_segment a b) h
      (β := Path.refl (⟨a, h (left_mem_segment ℝ a b)⟩ : ↥(K \ curveUnion γ))) ?_
      fun _ => left_mem_segment ℝ a b), basedClass_refl, QuotientGroup.mk_one]
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact straightPath_mem (convex_segment a b) (left_mem_segment ℝ a b)
      (right_mem_segment ℝ a b) _
  · exact straightPath_mem (convex_segment a b) (right_mem_segment ℝ a b)
      (left_mem_segment ℝ a b) _

variable [Finite ι] (hγ : ∀ i, ContDiff ℝ 1 (γ i)) (hK : Convex ℝ K)
  (hkill : ∀ x ∈ K, x ∈ curveUnion γ →
    ∃ V, IsOpen V ∧ x ∈ V ∧ KillsLoops p N (Subtype.val ⁻¹' V))

omit [N.Normal] in
include hγ hK hkill in
/-- Every point of the convex set has a neighbourhood whose loops are killed. -/
theorem exists_killed_nhd {x : Space} (hx : x ∈ K) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ KillsLoops p N (Subtype.val ⁻¹' V) := by
  by_cases hS : x ∈ curveUnion γ
  · exact hkill x hx hS
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (isCompact_curveUnion hγ).isClosed.isOpen_compl x hS
  refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, fun a α hα => ?_⟩
  have hsub : ball x ε ∩ K ⊆ K \ curveUnion γ := fun y hy => ⟨hy.2, hball hy.1⟩
  have h : α.Homotopic (Path.refl a) := homotopic_of_convex_subset ((convex_ball x ε).inter hK) hsub
    (fun t => ⟨hα ⟨t, rfl⟩, (α t).2.1⟩) fun _ => ⟨hα ⟨0, α.source⟩, a.2.1⟩
  rw [basedClass_congr p h, basedClass_refl]
  exact one_mem N

/-- The point of a triangle with given rational weights. -/
def trianglePoint (q a b : Space) (w : ℚ × ℚ) : Space :=
  (w.1 : ℝ) • q + ((w.2 : ℝ) • a + (1 - (w.1 : ℝ) - (w.2 : ℝ)) • b)

/-- The weights of points of a triangle. -/
def IsTriangleWeight (w : ℚ × ℚ) : Prop := 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1

/-- Half-way between two weights. -/
def midWeight (v w : ℚ × ℚ) : ℚ × ℚ := ((v.1 + w.1) / 2, (v.2 + w.2) / 2)

omit [Finite ι] in
/-- Mid weights are weights. -/
theorem IsTriangleWeight.mid {v w : ℚ × ℚ} (hv : IsTriangleWeight v) (hw : IsTriangleWeight w) :
    IsTriangleWeight (midWeight v w) := by
  obtain ⟨a, b, c⟩ := hv
  obtain ⟨a', b', c'⟩ := hw
  refine ⟨?_, ?_, ?_⟩ <;> simp only [midWeight] <;> linarith

omit [Finite ι] in
/-- Weights give points of the triangle. -/
theorem trianglePoint_mem_convexHull (q a b : Space) {w : ℚ × ℚ} (hw : IsTriangleWeight w) :
    trianglePoint q a b w ∈ convexHull ℝ ({q, a, b} : Set Space) := by
  have h1 : (0 : ℝ) ≤ w.1 := by exact_mod_cast hw.1
  have h2 : (0 : ℝ) ≤ w.2 := by exact_mod_cast hw.2.1
  have h3 : (w.1 : ℝ) + w.2 ≤ 1 := by exact_mod_cast hw.2.2
  let z : Fin 3 → Space := ![q, a, b]
  let c : Fin 3 → ℝ := ![(w.1 : ℝ), (w.2 : ℝ), 1 - (w.1 : ℝ) - (w.2 : ℝ)]
  have he : trianglePoint q a b w = ∑ i, c i • z i := by
    simp [Fin.sum_univ_three, c, z, trianglePoint, add_assoc]
  rw [he]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => subset_convexHull ℝ _ ?_
  · fin_cases i <;> simp [c] <;> linarith [hw.1, hw.2.1, h3]
  · simp [Fin.sum_univ_three, c]
  · fin_cases i <;> simp [z]

omit [Finite ι] in
/-- Half-way between two weights is half-way between the points. -/
theorem trianglePoint_mid (q a b : Space) (v w : ℚ × ℚ) :
    trianglePoint q a b (midWeight v w) =
      lineMap (trianglePoint q a b v) (trianglePoint q a b w) (1 / 2 : ℝ) := by
  simp only [trianglePoint, midWeight, AffineMap.lineMap_apply_module]
  push_cast
  module

include hγ hK hkill in
/-- The boundary of a triangle is killed when its rational grid is off the curves. -/
theorem triangle_eq_one {q a b : Space} (hq : q ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hgrid : ∀ v w, IsTriangleWeight v → IsTriangleWeight w →
      segment ℝ (trianglePoint q a b v) (trianglePoint q a b w) ⊆ K \ curveUnion γ) :
    segmentClass p N q a * segmentClass p N a b * segmentClass p N b q = 1 := by
  set P := trianglePoint q a b with hP
  choose V hVo hVm hV using fun x : K => exists_killed_nhd p N hγ hK hkill x.2
  have hsub : convexHull ℝ ({q, a, b} : Set Space) ⊆ K :=
    convexHull_min (by simp [Set.insert_subset_iff, hq, ha, hb]) hK
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s := ({q, a, b} : Set Space)) (by simp)) hVo
    fun x hx => mem_iUnion.2 ⟨⟨x, hsub hx⟩, hVm _⟩
  have key : ∀ n : ℕ, ∀ u v w, IsTriangleWeight u → IsTriangleWeight v → IsTriangleWeight w →
      dist (P u) (P v) ≤ 2 ^ n * (δ / 2) → dist (P v) (P w) ≤ 2 ^ n * (δ / 2) →
      dist (P w) (P u) ≤ 2 ^ n * (δ / 2) →
      segmentClass p N (P u) (P v) * segmentClass p N (P v) (P w) *
        segmentClass p N (P w) (P u) = 1 := by
    intro n
    induction n with
    | zero =>
      intro u v w hu hv hw d1 d2 d3
      obtain ⟨x, hx⟩ := hleb (P u) (trianglePoint_mem_convexHull q a b hu)
      let A : ↥(K \ curveUnion γ) := ⟨P u, hgrid u u hu hu (left_mem_segment ℝ _ _)⟩
      let B : ↥(K \ curveUnion γ) := ⟨P v, hgrid v v hv hv (left_mem_segment ℝ _ _)⟩
      let C : ↥(K \ curveUnion γ) := ⟨P w, hgrid w w hw hw (left_mem_segment ℝ _ _)⟩
      rw [segmentClass_eq p N (a := A) (b := B) (hgrid u v hu hv),
        segmentClass_eq p N (a := B) (b := C) (hgrid v w hv hw),
        segmentClass_eq p N (a := C) (b := A) (hgrid w u hw hu), ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, ← basedClass_trans, ← basedClass_trans, QuotientGroup.eq_one_iff]
      refine hV x _ ?_
      have hA : A.1 ∈ ball (P u) δ := mem_ball_self hδ
      have hB : B.1 ∈ ball (P u) δ := by
        rw [mem_ball, dist_comm]
        simp at d1
        linarith
      have hC : C.1 ∈ ball (P u) δ := by
        rw [mem_ball]
        simp at d3
        linarith
      rintro _ ⟨t, rfl⟩
      refine hx ?_
      simp only [Path.trans_apply]
      split_ifs <;> exact straightPath_mem (convex_ball _ _) ‹_› ‹_› _
    | succ n ih =>
      intro u v w hu hv hw d1 d2 d3
      set d := midWeight u v with hd
      set e := midWeight v w with he
      set f := midWeight w u with hf
      have hd' := hu.mid hv
      have he' := hv.mid hw
      have hf' := hw.mid hu
      rw [← hd] at hd'
      rw [← he] at he'
      rw [← hf] at hf'
      have hmem : ∀ v w, P (midWeight v w) ∈ segment ℝ (P v) (P w) := fun v w => by
        rw [hP, trianglePoint_mid, segment_eq_image_lineMap]
        exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
      have hdiff : ∀ x y x' y', ∀ r : ℝ, P x' - P y' = r • (P x - P y) → |r| ≤ 1 / 2 →
          dist (P x) (P y) ≤ 2 ^ (n + 1) * (δ / 2) → dist (P x') (P y') ≤ 2 ^ n * (δ / 2) :=
        fun x y x' y' r h hr hxy => by
          rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          rw [pow_succ'] at hxy
          nlinarith [dist_nonneg (x := P x) (y := P y), abs_nonneg r]
      have hh : |(1 / 2 : ℝ)| ≤ 1 / 2 ∧ |-(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
      have E : ∀ v w, P (midWeight v w) = (1 / 2 : ℝ) • P v + (1 / 2 : ℝ) • P w := fun v w => by
        rw [hP, trianglePoint_mid, AffineMap.lineMap_apply_module]
        norm_num
      -- the four small triangles
      have t1 := ih u d f hu hd' hf'
        (hdiff u v u d (1 / 2) (by rw [hd, E]; module) hh.1 d1)
        (hdiff v w d f (1 / 2) (by rw [hd, hf, E, E]; module) hh.1 d2)
        (hdiff w u f u (1 / 2) (by rw [hf, E]; module) hh.1 d3)
      have t2 := ih d v e hd' hv he'
        (hdiff u v d v (1 / 2) (by rw [hd, E]; module) hh.1 d1)
        (hdiff v w v e (1 / 2) (by rw [he, E]; module) hh.1 d2)
        (hdiff w u e d (1 / 2) (by rw [hd, he, E, E]; module) hh.1 d3)
      have t3 := ih f e w hf' he' hw
        (hdiff u v f e (1 / 2) (by rw [hf, he, E, E]; module) hh.1 d1)
        (hdiff v w e w (1 / 2) (by rw [he, E]; module) hh.1 d2)
        (hdiff w u w f (1 / 2) (by rw [hf, E]; module) hh.1 d3)
      have t4 := ih e f d he' hf' hd'
        (hdiff u v e f (-(1 / 2)) (by rw [hf, he, E, E]; module) hh.2 d1)
        (hdiff v w f d (-(1 / 2)) (by rw [hd, hf, E, E]; module) hh.2 d2)
        (hdiff w u d e (-(1 / 2)) (by rw [hd, he, E, E]; module) hh.2 d3)
      have s : ∀ {v w}, IsTriangleWeight v → IsTriangleWeight w →
          segmentClass p N (P v) (P w) * segmentClass p N (P w) (P v) = 1 :=
        fun hv hw => segmentClass_symm p N (hgrid _ _ hv hw)
      rw [← segmentClass_mul p N (hgrid u v hu hv) (hmem u v),
        ← segmentClass_mul p N (hgrid v w hv hw) (hmem v w),
        ← segmentClass_mul p N (hgrid w u hw hu) (hmem w u), ← hd, ← he, ← hf]
      set ud := segmentClass p N (P u) (P d)
      set df := segmentClass p N (P d) (P f)
      set fu := segmentClass p N (P f) (P u)
      set dv := segmentClass p N (P d) (P v)
      set ve := segmentClass p N (P v) (P e)
      set ed := segmentClass p N (P e) (P d)
      set ew := segmentClass p N (P e) (P w)
      set wf := segmentClass p N (P w) (P f)
      set fe := segmentClass p N (P f) (P e)
      set ef := segmentClass p N (P e) (P f)
      set fd := segmentClass p N (P f) (P d)
      set de := segmentClass p N (P d) (P e)
      have e1 : ud = fu⁻¹ * fd := by
        have hfd : df⁻¹ = fd :=
          (inv_eq_iff_eq_inv.2 (eq_inv_of_mul_eq_one_left (s hd' hf' : df * fd = 1)))
        calc ud = (ud * df * fu) * fu⁻¹ * df⁻¹ := by group
          _ = fu⁻¹ * fd := by rw [t1, one_mul, hfd]
      have e2 : dv * ve = de := (eq_inv_of_mul_eq_one_left t2).trans
        (eq_inv_of_mul_eq_one_left (s hd' he' : de * ed = 1)).symm
      have e3 : ew * wf = ef :=
        (eq_inv_of_mul_eq_one_right ((mul_assoc fe ew wf).symm.trans t3)).trans
          (eq_inv_of_mul_eq_one_left (s he' hf' : ef * fe = 1)).symm
      calc ud * dv * (ve * ew) * (wf * fu) = ud * (dv * ve) * (ew * wf) * fu := by group
        _ = fu⁻¹ * (fd * de * ef) * fu := by rw [e1, e2, e3]; group
        _ = 1 := by
          have : fd * de * ef = 1 :=
            mul_eq_one_comm.1 ((mul_assoc ef fd de).symm.trans t4)
          rw [this]
          group
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((dist q a + dist a b + dist b q) / (δ / 2)) one_lt_two
  have hpt : P (1, 0) = q ∧ P (0, 1) = a ∧ P (0, 0) = b := by simp [hP, trianglePoint]
  rw [div_lt_iff₀ (half_pos hδ)] at hn
  have hd3 := And.intro (dist_nonneg (x := q) (y := a))
    (And.intro (dist_nonneg (x := a) (y := b)) (dist_nonneg (x := b) (y := q)))
  have :=
    key n (1, 0) (0, 1) (0, 0) (by norm_num [IsTriangleWeight]) (by norm_num [IsTriangleWeight])
    (by norm_num [IsTriangleWeight]) (by rw [hpt.1, hpt.2.1]; linarith [hd3.1, hd3.2.1, hd3.2.2])
    (by rw [hpt.2.1, hpt.2.2]; linarith [hd3.1, hd3.2.1, hd3.2.2])
    (by rw [hpt.1, hpt.2.2]; linarith [hd3.1, hd3.2.1, hd3.2.2])
  rwa [hpt.1, hpt.2.1, hpt.2.2] at this

include hγ hK hkill in
/-- A normal subgroup that holds the small loops around the curves is the whole group. -/
theorem eq_top_of_killsLoops (hKi : (interior K).Nonempty) : N = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
  obtain ⟨α, rfl⟩ : ∃ α, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) = g := by
    induction g using Path.Homotopic.Quotient.ind with
    | mk α => exact ⟨α, rfl⟩
  suffices h : (QuotientGroup.mk (basedClass p α) :
      (FundamentalGroup ↥(K \ curveUnion γ) x₀)ᵐᵒᵖ ⧸ N) = 1 by
    rw [QuotientGroup.eq_one_iff, basedClass_loop] at h
    have := ‹N.Normal›.conj_mem _ h
      (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p x₀))))⁻¹
    simpa [mul_assoc] using this
  -- a partition into pieces that lie in balls off the curves
  obtain ⟨δ, hδ, hball⟩ := IsCompact.exists_thickening_subset_open
    (isCompact_range (continuous_subtype_val.comp α.continuous))
    (isCompact_curveUnion hγ).isClosed.isOpen_compl
    (range_subset_iff.2 fun t => (α t).2.2)
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous
      (continuous_subtype_val.comp α.continuous)) δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  let t : ℕ → I := fun k => ⟨min ((k : ℝ) / (n + 1)) 1, le_min (by positivity) zero_le_one,
    min_le_right _ _⟩
  have ht0 : t 0 = 0 := Subtype.ext (by simp [t])
  have ht1 : t (n + 1) = 1 :=
    Subtype.ext (by simp [t, div_self (Nat.cast_add_one_ne_zero n : (n : ℝ) + 1 ≠ 0)])
  have htd : ∀ k, ∀ s ∈ Set.uIcc (t k) (t (k + 1)), dist s (t k) < η := fun k s hs => by
    have hle : (t k : ℝ) ≤ t (k + 1) :=
      min_le_min (by gcongr; exact Nat.cast_le.2 k.le_succ) le_rfl
    rw [Set.uIcc_of_le (show t k ≤ t (k + 1) from hle)] at hs
    have : (t (k + 1) : ℝ) - t k ≤ 1 / (n + 1) := by
      show min (((k + 1 : ℕ) : ℝ) / (n + 1)) 1 - min ((k : ℝ) / (n + 1)) 1 ≤ _
      have e : (((k + 1 : ℕ) : ℝ) / (n + 1)) = (k : ℝ) / (n + 1) + 1 / (n + 1) := by
        push_cast; ring
      rw [e]
      rcases le_total ((k : ℝ) / (n + 1)) 1 with h | h
      · rw [min_eq_left h]; linarith [min_le_left ((k : ℝ) / (n + 1) + 1 / (n + 1)) 1]
      · rw [min_eq_right h]
        linarith [min_le_right ((k : ℝ) / (n + 1) + 1 / (n + 1)) 1,
          (by positivity : (0 : ℝ) < 1 / (n + 1))]
    have hs1 : (t k : ℝ) ≤ s := hs.1
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs1)]
    have hs2 : (s : ℝ) ≤ t (k + 1) := hs.2
    linarith
  let a : ℕ → Space := fun k => (α (t k)).1
  have hpiece : ∀ k, ∀ s ∈ Set.uIcc (t k) (t (k + 1)),
      (α s).1 ∈ ball (a k) δ ∩ K := fun k s hs => ⟨hunif (htd k s hs), (α s).2.1⟩
  have hsub : ∀ k, ball (a k) δ ∩ K ⊆ K \ curveUnion γ := fun k y hy =>
    ⟨hy.2, hball (mem_thickening_iff.2 ⟨a k, ⟨t k, rfl⟩, hy.1⟩)⟩
  have hseg : ∀ k, segment ℝ (a k) (a (k + 1)) ⊆ K \ curveUnion γ := fun k =>
    (((convex_ball _ _).inter hK).segment_subset (hpiece k _ left_mem_uIcc)
      (hpiece k _ right_mem_uIcc)).trans (hsub k)
  -- an apex in general position
  obtain ⟨q, hqi, hq⟩ := exists_apex hγ isOpen_interior hKi
    (κ := Fin (n + 1) × (ℚ × ℚ) × (ℚ × ℚ))
    (fun z => (z.2.1.1 : ℝ)) (fun z => (z.2.2.1 : ℝ))
    (fun z => (z.2.1.2 : ℝ) • a z.1 + (1 - (z.2.1.1 : ℝ) - (z.2.1.2 : ℝ)) • a (z.1 + 1))
    (fun z => (z.2.2.2 : ℝ) • a z.1 + (1 - (z.2.2.1 : ℝ) - (z.2.2.2 : ℝ)) • a (z.1 + 1))
  have hgrid : ∀ k : Fin (n + 1), ∀ v w, IsTriangleWeight v → IsTriangleWeight w →
      segment ℝ (trianglePoint q (a k) (a (k + 1)) v)
        (trianglePoint q (a k) (a (k + 1)) w) ⊆ K \ curveUnion γ := by
    intro k v w hv hw y hy
    have hyK : y ∈ K := by
      refine hK.segment_subset ?_ ?_ hy <;>
        refine convexHull_min ?_ hK (trianglePoint_mem_convexHull _ _ _ ‹_›) <;>
        simp [Set.insert_subset_iff, interior_subset hqi, a, (α _).2.1]
    rw [segment_eq_image] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨v1, v2, v3⟩ : (0 : ℝ) ≤ v.1 ∧ (0 : ℝ) ≤ v.2 ∧ (v.1 : ℝ) + v.2 ≤ 1 := by
      exact_mod_cast hv
    obtain ⟨w1, w2, w3⟩ : (0 : ℝ) ≤ w.1 ∧ (0 : ℝ) ≤ w.2 ∧ (w.1 : ℝ) + w.2 ≤ 1 := by
      exact_mod_cast hw
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    rcases (add_nonneg (mul_nonneg hs1 v1) (mul_nonneg hs.1 w1)).eq_or_lt with h0 | hpos
    · refine hseg k ⟨(1 - s) * v.2 + s * w.2, 1 - ((1 - s) * v.2 + s * w.2),
        add_nonneg (mul_nonneg hs1 v2) (mul_nonneg hs.1 w2), ?_, by ring, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left (show (v.2 : ℝ) ≤ 1 by linarith) hs1,
          mul_le_mul_of_nonneg_left (show (w.2 : ℝ) ≤ 1 by linarith) hs.1]
      · simp only [trianglePoint]
        match_scalars <;> linarith
    · exact ⟨hyK, notMem_curveUnion_of_notMem_badApices (hq (k, v, w)) hpos⟩
  have hqa : ∀ k ≤ n + 1, segment ℝ q (a k) ⊆ K \ curveUnion γ := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · have := hgrid (Fin.last n) (1, 0) (0, 0) (by norm_num [IsTriangleWeight])
        (by norm_num [IsTriangleWeight])
      simpa [trianglePoint] using this
    · have := hgrid ⟨k, hk⟩ (1, 0) (0, 1) (by norm_num [IsTriangleWeight])
        (by norm_num [IsTriangleWeight])
      simpa [trianglePoint] using this
  -- the loop read piece by piece
  have hstep : ∀ k ≤ n + 1,
      (QuotientGroup.mk (basedClass p (α.subpath (t 0) (t k))) : _ ⧸ N) =
        segmentClass p N (a 0) q * segmentClass p N q (a k) := by
    intro k hk
    induction k with
    | zero =>
      rw [segmentClass_symm p N (segment_symm ℝ q (a 0) ▸ hqa 0 (Nat.zero_le _)),
        Path.subpath_self, basedClass_refl, QuotientGroup.mk_one]
    | succ k ih =>
      have hk' : k ≤ n + 1 := (Nat.le_succ k).trans hk
      have htri := triangle_eq_one p N hγ hK hkill (q := q) (a := a k) (b := a (k + 1))
        (interior_subset hqi) (α _).2.1 (α _).2.1 (hgrid ⟨k, hk⟩)
      have hp : basedClass p (α.subpath (t k) (t (k + 1))) =
          basedClass p (straightPath (α (t k)) (α (t (k + 1))) (hseg k)) :=
        basedClass_congr p (homotopic_of_convex_subset ((convex_ball (a k) δ).inter hK) (hsub k)
          (fun s => by
            obtain ⟨u, hu, e⟩ := (Path.range_subpath α (t k) (t (k + 1))).le ⟨s, rfl⟩
            rw [← e]
            exact hpiece k u hu)
          fun s => straightPath_mem ((convex_ball (a k) δ).inter hK)
            (hpiece k _ left_mem_uIcc) (hpiece k _ right_mem_uIcc) s)
      rw [← basedClass_congr p ⟨Path.Homotopy.subpathTransSubpath α (t 0) (t k) (t (k + 1))⟩,
        basedClass_trans, QuotientGroup.mk_mul, ih hk', hp, ← segmentClass_eq p N (hseg k)]
      rw [mul_eq_one_iff_eq_inv, eq_comm] at htri
      rw [mul_assoc]
      refine congrArg _ ?_
      rw [← htri]
      exact inv_eq_of_mul_eq_one_left (segmentClass_symm p N (hqa (k + 1) hk))
  have := hstep (n + 1) le_rfl
  have ha0 : a (n + 1) = a 0 := by simp [a, ht0, ht1]
  rw [ha0, segmentClass_symm p N (segment_symm ℝ q (a 0) ▸ hqa 0 (Nat.zero_le _))] at this
  rw [← this]
  have e : ∀ s s' : I, ∀ (h : s = 0) (h' : s' = 1),
      basedClass p (α.subpath s s') = basedClass p α := by
    rintro _ _ rfl rfl
    rw [Path.subpath_zero_one, basedClass_cast]
  rw [e _ _ ht0 ht1]

end Generation

end Canon
