import Canon.Other.Proofs.Lemmas.Manifold.Marked.ClopenPart
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Part
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Diagrams on a closed and open part of a marked surface

The components over a closed and open part of a stated tangle on a marked surface form a stated
tangle on the marked surface of that part. Simplicity and positive order are read off the parts.

## Main definitions

* `Canon.Skein.StatedTangle.pushPart`: a stated tangle on a part as one on the surface;
* `Canon.Skein.IsMarkedPart`: the components over a part, seen up to a change of heights that
  keeps their order.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

namespace MarkedSurface

variable {S : MarkedSurface} {W : Opens S.carrier} (hW : IsClosed (W : Set S.carrier))

lemma isBoundaryPoint_partPoint_iff (x : (S.restrictClopen W hW).punctured) :
    (𝓡∂ 2).IsBoundaryPoint (S.partPoint W hW x) ↔ (𝓡∂ 2).IsBoundaryPoint x :=
  ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).symm.trans
    (Skein.isBoundaryPoint_diffeomorph (S.puncturedPartDiffeomorph W hW) x)

/-- A map of a connected set that meets a part lifts to it. -/
lemma exists_partPoint_lift {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {H : X → S.punctured} (hH : ContinuousOn H s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h₀ : (H x₀ : S.carrier) ∈ W) :
    ∃ H' : X → (S.restrictClopen W hW).punctured, ContinuousOn H' s ∧
      ∀ x ∈ s, S.partPoint W hW (H' x) = H x := by
  classical
  have hall : ∀ x ∈ s, H x ∈ S.puncturedPart W := fun x hx =>
    (hs.image H hH).subset_isClopen (t := (S.puncturedPart W : Set S.punctured))
      ⟨isClosed_puncturedPart hW, (S.puncturedPart W).isOpen⟩
      ⟨_, ⟨x₀, hx₀, rfl⟩, h₀⟩ ⟨x, hx, rfl⟩
  let H' : X → (S.restrictClopen W hW).punctured := fun x =>
    (S.puncturedPartDiffeomorph W hW).symm
      (if h : H x ∈ S.puncturedPart W then ⟨H x, h⟩ else ⟨H x₀, h₀⟩)
  have he : ∀ x ∈ s, S.partPoint W hW (H' x) = H x := fun x hx => by
    simp only [partPoint, H', Diffeomorph.apply_symm_apply, dif_pos (hall x hx)]
  refine ⟨H', ?_, he⟩
  rw [(isEmbedding_partPoint hW).isInducing.continuousOn_iff]
  exact hH.congr he

end MarkedSurface

namespace Skein

variable {S : MarkedSurface} {W : Opens S.carrier} (hW : IsClosed (W : Set S.carrier))

/-- The identification of the punctured surface of a part with a part of the punctured surface
keeps the vectors of framed points. -/
lemma vector_framedMap_puncturedPart (q : FramedPoint (S.restrictClopen W hW).punctured) :
    (framedMap (S.puncturedPartDiffeomorph W hW) q).vector = q.vector := by
  rw [vector_framedMap, S.mfderiv_puncturedPartDiffeomorph W hW]
  rfl

/-- A change of height by a positive factor keeps vertical vectors vertical. -/
lemma exists_vertical_heightMap {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {a b : ℝ} (ha : 0 < a) (q : FramedPoint F) :
    (∃ c > (0 : ℝ), (heightMap a b q).vector = (0, c)) ↔ ∃ c > (0 : ℝ), q.vector = (0, c) := by
  show (∃ c > (0 : ℝ), (q.vector.1, a * q.vector.2) = (0, c)) ↔ _
  constructor
  · rintro ⟨c, hc, e⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact ⟨q.vector.2, pos_of_mul_pos_right (hc.trans_eq e₂.symm) ha.le,
      Prod.ext e₁ rfl⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨a * c, mul_pos ha hc, by rw [e]⟩

/-- A change of height by a positive factor keeps the order of heights. -/
lemma height_heightMap_lt {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {a b : ℝ} (ha : 0 < a) (q q' : FramedPoint F) :
    (heightMap a b q).height < (heightMap a b q').height ↔ q.height < q'.height := by
  show a * q.proj.2 + b < a * q'.proj.2 + b ↔ _
  exact (add_lt_add_iff_right b).trans (mul_lt_mul_iff_of_pos_left ha)

/-- A stated tangle on the punctured surface of a part as one on the punctured surface. -/
@[reducible] def StatedTangle.pushPart (A : StatedTangle (S.restrictClopen W hW).punctured) :
    StatedTangle S.punctured :=
  (A.map (S.puncturedPartDiffeomorph W hW)).pushOpens
    (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart hW))

/-- The components of `α` over the part `W` are those of `A`: over the same points, with vertical
framing at the same times, with the same signs, and with the heights of the ends in the same
order. -/
structure IsMarkedPart (α : StatedTangle S.punctured)
    (A : StatedTangle (S.restrictClopen W hW).punctured)
    (σ : Fin A.numLoops → Fin α.numLoops) (τ : Fin A.numArcs → Fin α.numArcs) : Prop where
  injective_loop : Injective σ
  injective_arc : Injective τ
  loop_point : ∀ k t, (α.loop (σ k) t).proj.1 = S.partPoint W hW (A.loop k t).proj.1
  arc_point : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
    (α.arc (τ k) t).proj.1 = S.partPoint W hW (A.arc k t).proj.1
  loop_vertical : ∀ k t, (∃ c > (0 : ℝ), (α.loop (σ k) t).vector = (0, c)) ↔
    ∃ c > (0 : ℝ), (A.loop k t).vector = (0, c)
  arc_vertical : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (∃ c > (0 : ℝ), (α.arc (τ k) t).vector = (0, c)) ↔
    ∃ c > (0 : ℝ), (A.arc k t).vector = (0, c)
  height_lt : ∀ p q : A.End,
    (α.endPoint (τ p.1, p.2)).height < (α.endPoint (τ q.1, q.2)).height ↔
      (A.endPoint p).height < (A.endPoint q).height
  state_eq : ∀ k b, A.state (k, b) = α.state (τ k, b)
  mem_range_loop : ∀ i t, ((α.loop i t).proj.1 : S.carrier) ∈ W → i ∈ range σ
  mem_range_arc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((α.arc i t).proj.1 : S.carrier) ∈ W → i ∈ range τ

/-- The components over a part form a marked part. -/
theorem IsOpensSelection.isMarkedPart {α : StatedTangle S.punctured}
    {A : StatedTangle (S.restrictClopen W hW).punctured}
    {σ : Fin A.numLoops → Fin α.numLoops} {τ : Fin A.numArcs → Fin α.numArcs}
    (h : IsOpensSelection α (A.map (S.puncturedPartDiffeomorph W hW)) σ τ) :
    IsMarkedPart hW α A σ τ where
  injective_loop := h.injective_loop
  injective_arc := h.injective_arc
  loop_point k t := (congrArg (fun z : FramedPoint S.punctured => z.proj.1) (h.loop_eq k t)).symm
  arc_point k t ht :=
    (congrArg (fun z : FramedPoint S.punctured => z.proj.1) (h.arc_eq k t ht)).symm
  loop_vertical k t := by
    rw [← h.loop_eq k t]
    exact iff_of_eq (congrArg (fun v => ∃ c > (0 : ℝ), v = ((0 : EuclideanSpace ℝ (Fin 2)), c))
      (vector_framedMap_puncturedPart hW (A.loop k t)))
  arc_vertical k t ht := by
    rw [← h.arc_eq k t ht]
    exact iff_of_eq (congrArg (fun v => ∃ c > (0 : ℝ), v = ((0 : EuclideanSpace ℝ (Fin 2)), c))
      (vector_framedMap_puncturedPart hW (A.arc k t)))
  height_lt p q := by
    have e := fun r : A.End =>
      congrArg FramedPoint.height (h.arc_eq r.1 (endTime r.2) (endTime_mem r.2))
    show (α.arc (τ p.1) (endTime p.2)).height < (α.arc (τ q.1) (endTime q.2)).height ↔ _
    exact iff_of_eq (congrArg₂ (· < ·) (e p).symm (e q).symm)
  state_eq := h.state_eq
  mem_range_loop := h.mem_range_loop
  mem_range_arc := h.mem_range_arc

/-- Every tangle has a marked part, which is its part over the punctured part. -/
theorem exists_isMarkedPart (α : StatedTangle S.punctured) :
    ∃ (A : StatedTangle (S.restrictClopen W hW).punctured)
      (σ : Fin A.numLoops → Fin α.numLoops) (τ : Fin A.numArcs → Fin α.numArcs),
      IsMarkedPart hW α A σ τ ∧
        IsOpensPart α (A.map (S.puncturedPartDiffeomorph W hW)) := by
  obtain ⟨B, σ, τ, h⟩ := exists_isOpensSelection (MarkedSurface.isClosed_puncturedPart hW) α
  set φ := S.puncturedPartDiffeomorph W hW
  have h' : IsOpensSelection α ((B.map φ.symm).map φ) σ τ :=
    { h with
      loop_eq := fun k t => (congrArg _ (framedMap_symm_apply φ _)).trans (h.loop_eq k t)
      arc_eq := fun k t ht => (congrArg _ (framedMap_symm_apply φ _)).trans (h.arc_eq k t ht) }
  exact ⟨B.map φ.symm, σ, τ, h'.isMarkedPart hW, h'.isOpensPart⟩

variable {hW} {A : StatedTangle (S.restrictClopen W hW).punctured}

variable (A) in
lemma isOpensSelection_pushPart :
    IsOpensSelection (A.pushPart hW) (A.map (S.puncturedPartDiffeomorph W hW)) id id :=
  ⟨injective_id, injective_id, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun i _ _ => ⟨i, rfl⟩, fun i _ _ _ => ⟨i, rfl⟩⟩

variable (A) in
/-- A tangle on a part is its own part. -/
lemma isMarkedPart_pushPart : IsMarkedPart hW (A.pushPart hW) A id id :=
  (isOpensSelection_pushPart A).isMarkedPart hW

namespace IsMarkedPart

variable {α β : StatedTangle S.punctured} {σ : Fin A.numLoops → Fin α.numLoops}
  {τ : Fin A.numArcs → Fin α.numArcs} (h : IsMarkedPart hW α A σ τ)
include h

lemma loop_mem (k : Fin A.numLoops) (t : ℝ) : ((α.loop (σ k) t).proj.1 : S.carrier) ∈ W := by
  rw [h.loop_point]
  exact MarkedSurface.partPoint_mem hW _

lemma arc_mem (k : Fin A.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((α.arc (τ k) t).proj.1 : S.carrier) ∈ W := by
  rw [h.arc_point k t ht]
  exact MarkedSurface.partPoint_mem hW _

/-- A part of the lower tangle of a stack is one of the stack when the upper one misses it. -/
theorem stack_left (hβ : ∀ z ∈ β.support, (z.proj.1 : S.carrier) ∉ W) :
    IsMarkedPart hW (α.stack β) A (fun k => Fin.castAdd _ (σ k)) fun k => Fin.castAdd _ (τ k) where
  injective_loop _ _ e := h.injective_loop (Fin.castAdd_injective _ _ e)
  injective_arc _ _ e := h.injective_arc (Fin.castAdd_injective _ _ e)
  loop_point k t := by simp only [Fin.append_left]; exact h.loop_point k t
  arc_point k t ht := by simp only [Fin.append_left]; exact h.arc_point k t ht
  loop_vertical k t := by
    simp only [Fin.append_left]
    exact (exists_vertical_heightMap (by norm_num) _).trans (h.loop_vertical k t)
  arc_vertical k t ht := by
    simp only [Fin.append_left]
    exact (exists_vertical_heightMap (by norm_num) _).trans (h.arc_vertical k t ht)
  height_lt p q := by
    simp only [Tangle.endPoint, Fin.append_left]
    exact (height_heightMap_lt (by norm_num) _ _).trans (h.height_lt p q)
  state_eq k b := by simp only [Fin.append_left]; exact h.state_eq k b
  mem_range_loop i t hi := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left] at hi
      obtain ⟨k, rfl⟩ := h.mem_range_loop i t hi
      exact ⟨k, rfl⟩
    | right i =>
      simp only [Fin.append_right] at hi
      exact absurd hi (hβ (β.loop i t) (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
  mem_range_arc i t ht hi := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left] at hi
      obtain ⟨k, rfl⟩ := h.mem_range_arc i t ht hi
      exact ⟨k, rfl⟩
    | right i =>
      simp only [Fin.append_right] at hi
      exact absurd hi (hβ (β.arc i t) (.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)))

/-- A part of the upper tangle of a stack is one of the stack when the lower one misses it. -/
theorem stack_right (hβ : ∀ z ∈ β.support, (z.proj.1 : S.carrier) ∉ W) :
    IsMarkedPart hW (β.stack α) A (fun k => Fin.natAdd _ (σ k)) fun k => Fin.natAdd _ (τ k) where
  injective_loop _ _ e := h.injective_loop (Fin.natAdd_injective _ _ e)
  injective_arc _ _ e := h.injective_arc (Fin.natAdd_injective _ _ e)
  loop_point k t := by simp only [Fin.append_right]; exact h.loop_point k t
  arc_point k t ht := by simp only [Fin.append_right]; exact h.arc_point k t ht
  loop_vertical k t := by
    simp only [Fin.append_right]
    exact (exists_vertical_heightMap (by norm_num) _).trans (h.loop_vertical k t)
  arc_vertical k t ht := by
    simp only [Fin.append_right]
    exact (exists_vertical_heightMap (by norm_num) _).trans (h.arc_vertical k t ht)
  height_lt p q := by
    simp only [Tangle.endPoint, Fin.append_right]
    exact (height_heightMap_lt (by norm_num) _ _).trans (h.height_lt p q)
  state_eq k b := by simp only [Fin.append_right]; exact h.state_eq k b
  mem_range_loop i t hi := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left] at hi
      exact absurd hi (hβ (β.loop i t) (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
    | right i =>
      simp only [Fin.append_right] at hi
      obtain ⟨k, rfl⟩ := h.mem_range_loop i t hi
      exact ⟨k, rfl⟩
  mem_range_arc i t ht hi := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left] at hi
      exact absurd hi (hβ (β.arc i t) (.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)))
    | right i =>
      simp only [Fin.append_right] at hi
      obtain ⟨k, rfl⟩ := h.mem_range_arc i t ht hi
      exact ⟨k, rfl⟩

/-- The part of an embedded diagram is one. -/
lemma isEmbeddedDiagram (hα : α.toTangle.IsEmbeddedDiagram) :
    A.toTangle.IsEmbeddedDiagram := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hα
  refine ⟨fun k t => (h.loop_vertical k t).1 (h₁ _ t),
    fun k t ht => (h.arc_vertical k t ht).1 (h₂ _ t ht), fun k l s t e => ?_,
    fun k l s t ht e => ?_, fun k l s hs t ht e => ?_⟩
  · obtain ⟨e', hn⟩ := h₃ (σ k) (σ l) s t (by rw [h.loop_point, h.loop_point, e])
    exact ⟨h.injective_loop e', hn⟩
  · exact h₄ (σ k) (τ l) s t ht (by rw [h.loop_point, h.arc_point l t ht, e])
  · obtain ⟨e', hn⟩ := h₅ (τ k) (τ l) s hs t ht (by
      rw [h.arc_point k s hs, h.arc_point l t ht, e])
    exact ⟨h.injective_arc e', hn⟩

/-- An arc of the part is trivial exactly when the arc it comes from is. -/
lemma isTrivialArc_iff (k : Fin A.numArcs) :
    α.toTangle.IsTrivialArc (τ k) ↔ A.toTangle.IsTrivialArc k := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj := (MarkedSurface.isEmbedding_partPoint hW).injective
  constructor
  · rintro ⟨H, hH, h0, hb, he, hav⟩
    obtain ⟨H', hH', hl⟩ := MarkedSurface.exists_partPoint_lift hW
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected hH
      (mk_mem_prod h01 h01) (by rw [h0 0 h01]; exact h.arc_mem k h01)
    refine ⟨H', hH', fun t ht => hinj ?_, fun t ht => ?_, fun s hs => ⟨hinj ?_, hinj ?_⟩,
      fun q hq => ⟨fun j u e => ?_, fun j hj u hu e => ?_⟩⟩
    · rw [hl _ (mk_mem_prod h01 ht), h0 t ht, h.arc_point k t ht]
    · exact (MarkedSurface.isBoundaryPoint_partPoint_iff hW _).1
        ((hl _ (mk_mem_prod h11 ht)).symm ▸ hb t ht)
    · rw [hl _ (mk_mem_prod hs h01), (he s hs).1, h.arc_point k 0 h01]
    · rw [hl _ (mk_mem_prod hs h11), (he s hs).2, h.arc_point k 1 h11]
    · exact (hav q hq).1 (σ j) u (by rw [← hl q hq, e, h.loop_point])
    · exact (hav q hq).2 (τ j) (fun e' => hj (h.injective_arc e')) u hu
        (by rw [← hl q hq, e, h.arc_point j u hu])
  · rintro ⟨H, hH, h0, hb, he, hav⟩
    refine ⟨fun q => S.partPoint W hW (H q),
      (MarkedSurface.isEmbedding_partPoint hW).continuous.comp_continuousOn hH,
      fun t ht => (congrArg _ (h0 t ht)).trans (h.arc_point k t ht).symm,
      fun t ht => (MarkedSurface.isBoundaryPoint_partPoint_iff hW _).2 (hb t ht),
      fun s hs => ⟨(congrArg _ (he s hs).1).trans (h.arc_point k 0 h01).symm,
        (congrArg _ (he s hs).2).trans (h.arc_point k 1 h11).symm⟩,
      fun q hq => ⟨fun i u e => ?_, fun i hi u hu e => ?_⟩⟩
    · have hm : ((α.loop i u).proj.1 : S.carrier) ∈ W := e ▸ MarkedSurface.partPoint_mem hW _
      obtain ⟨j, rfl⟩ := h.mem_range_loop i u hm
      exact (hav q hq).1 j u (hinj (e.trans (h.loop_point j u)))
    · have hm : ((α.arc i u).proj.1 : S.carrier) ∈ W := e ▸ MarkedSurface.partPoint_mem hW _
      obtain ⟨j, rfl⟩ := h.mem_range_arc i u hu hm
      exact (hav q hq).2 j (fun e' => hi (congrArg τ e')) u hu
        (hinj (e.trans (h.arc_point j u hu)))

/-- A loop of the part is trivial exactly when the loop it comes from is. -/
lemma isTrivialLoop_iff (k : Fin A.numLoops) :
    α.toTangle.IsTrivialLoop (σ k) ↔ A.toTangle.IsTrivialLoop k := by
  have hemb := MarkedSurface.isEmbedding_partPoint hW (S := S)
  have hloop : (range fun t => (α.loop (σ k) t).proj.1) =
      S.partPoint W hW '' range fun t => (A.loop k t).proj.1 := by
    rw [← range_comp]
    exact congrArg range (funext fun t => h.loop_point k t)
  constructor
  · rintro ⟨f, hf, hc⟩
    have hx : (α.loop (σ k) 0).proj.1 ∈ f '' {z | ‖(z : ℂ)‖ = 1} := hc.symm ▸ mem_range_self 0
    obtain ⟨z₀, -, hz₀⟩ := hx
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
    obtain ⟨f', hf', hl⟩ := MarkedSurface.exists_partPoint_lift hW isPreconnected_univ
      hf.continuous.continuousOn (mem_univ z₀) (by rw [hz₀]; exact h.loop_mem k 0)
    have e : S.partPoint W hW ∘ f' = f := funext fun z => hl z (mem_univ z)
    refine ⟨f', Topology.IsEmbedding.of_comp (continuousOn_univ.1 hf') hemb.continuous (e ▸ hf),
      hemb.injective.image_injective ?_⟩
    rw [← hloop, ← hc, ← image_comp, e]
  · rintro ⟨f, hf, hc⟩
    exact ⟨S.partPoint W hW ∘ f, hemb.comp hf, by rw [image_comp, hc, hloop]⟩

/-- The part of a simple diagram is simple. -/
lemma isSimple (hα : α.toTangle.IsSimple) : A.toTangle.IsSimple :=
  ⟨h.isEmbeddedDiagram hα.1, fun k hk => hα.2.1 _ ((h.isTrivialLoop_iff k).2 hk),
    fun k hk => hα.2.2 _ ((h.isTrivialArc_iff k).2 hk)⟩

/-- The part of a positively ordered tangle is positively ordered. -/
lemma isPositivelyOrdered (hα : α.toTangle.IsPositivelyOrdered) :
    A.toTangle.IsPositivelyOrdered := fun p q hpq => by
  refine (h.height_lt p q).1 (hα (τ p.1, p.2) (τ q.1, q.2) ?_)
  show S.BoundaryPrecedes ((α.arc (τ p.1) (endTime p.2)).proj.1 : S.carrier)
    ((α.arc (τ q.1) (endTime q.2)).proj.1 : S.carrier)
  rw [h.arc_point _ _ (endTime_mem p.2), h.arc_point _ _ (endTime_mem q.2)]
  exact (MarkedSurface.boundaryPrecedes_restrictClopen_iff hW).1 hpq

end IsMarkedPart

section Union

variable {W' : Opens S.carrier} {hW' : IsClosed (W' : Set S.carrier)}
  (hWW' : IsCompl (W : Set S.carrier) W')
  {α : StatedTangle S.punctured} {σ : Fin A.numLoops → Fin α.numLoops}
  {τ : Fin A.numArcs → Fin α.numArcs} {B : StatedTangle (S.restrictClopen W' hW').punctured}
  {σ' : Fin B.numLoops → Fin α.numLoops} {τ' : Fin B.numArcs → Fin α.numArcs}
  (h : IsMarkedPart hW α A σ τ) (h' : IsMarkedPart hW' α B σ' τ')
include hWW' h h'

lemma mem_range_arc_union (i : Fin α.numArcs) : i ∈ range τ ∨ i ∈ range τ' :=
  (hWW'.sup_eq_top.ge (mem_univ ((α.arc i 0).proj.1 : S.carrier))).imp
    (h.mem_range_arc i 0 (left_mem_Icc.2 zero_le_one))
    (h'.mem_range_arc i 0 (left_mem_Icc.2 zero_le_one))

lemma mem_range_loop_union (i : Fin α.numLoops) : i ∈ range σ ∨ i ∈ range σ' :=
  (hWW'.sup_eq_top.ge (mem_univ ((α.loop i 0).proj.1 : S.carrier))).imp
    (h.mem_range_loop i 0) (h'.mem_range_loop i 0)

/-- A tangle whose parts are embedded diagrams is one. -/
lemma isEmbeddedDiagram_union (hA : A.toTangle.IsEmbeddedDiagram)
    (hB : B.toTangle.IsEmbeddedDiagram) : α.toTangle.IsEmbeddedDiagram := by
  have hne : ∀ {x y : S.punctured}, (x : S.carrier) ∈ W → (y : S.carrier) ∈ W' → x ≠ y :=
    fun hx hy e => hWW'.disjoint.notMem_of_mem_left hx (e ▸ hy)
  have hi := (MarkedSurface.isEmbedding_partPoint hW (S := S)).injective
  have hi' := (MarkedSurface.isEmbedding_partPoint hW' (S := S)).injective
  have hL := mem_range_loop_union hWW' h h'
  have hR := mem_range_arc_union hWW' h h'
  refine ⟨fun i t => ?_, fun i t ht => ?_, fun i j s t e => ?_, fun i j s t ht e => ?_,
    fun i j s hs t ht e => ?_⟩
  · rcases hL i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [(h.loop_vertical k t).2 (hA.1 k t), (h'.loop_vertical k t).2 (hB.1 k t)]
  · rcases hR i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [(h.arc_vertical k t ht).2 (hA.2.1 k t ht), (h'.arc_vertical k t ht).2 (hB.2.1 k t ht)]
  · rcases hL i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases hL j with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [h.loop_point, h.loop_point] at e
      exact (hA.2.2.1 k l s t (hi e)).imp (congrArg σ) id
    · exact absurd e (hne (h.loop_mem k s) (h'.loop_mem l t))
    · exact absurd e.symm (hne (h.loop_mem l t) (h'.loop_mem k s))
    · rw [h'.loop_point, h'.loop_point] at e
      exact (hB.2.2.1 k l s t (hi' e)).imp (congrArg σ') id
  · rcases hL i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases hR j with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [h.loop_point, h.arc_point l t ht] at e
      exact hA.2.2.2.1 k l s t ht (hi e)
    · exact absurd e (hne (h.loop_mem k s) (h'.arc_mem l ht))
    · exact absurd e.symm (hne (h.arc_mem l ht) (h'.loop_mem k s))
    · rw [h'.loop_point, h'.arc_point l t ht] at e
      exact hB.2.2.2.1 k l s t ht (hi' e)
  · rcases hR i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases hR j with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [h.arc_point k s hs, h.arc_point l t ht] at e
      exact (hA.2.2.2.2 k l s hs t ht (hi e)).imp (congrArg τ) id
    · exact absurd e (hne (h.arc_mem k hs) (h'.arc_mem l ht))
    · exact absurd e.symm (hne (h.arc_mem l ht) (h'.arc_mem k hs))
    · rw [h'.arc_point k s hs, h'.arc_point l t ht] at e
      exact (hB.2.2.2.2 k l s hs t ht (hi' e)).imp (congrArg τ') id

/-- A tangle whose parts are simple is simple. -/
lemma isSimple_union (hA : A.toTangle.IsSimple) (hB : B.toTangle.IsSimple) :
    α.toTangle.IsSimple := by
  refine ⟨isEmbeddedDiagram_union hWW' h h' hA.1 hB.1, fun i hi => ?_, fun i hi => ?_⟩
  · rcases mem_range_loop_union hWW' h h' i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [hA.2.1 k ((h.isTrivialLoop_iff k).1 hi), hB.2.1 k ((h'.isTrivialLoop_iff k).1 hi)]
  · rcases mem_range_arc_union hWW' h h' i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [hA.2.2 k ((h.isTrivialArc_iff k).1 hi), hB.2.2 k ((h'.isTrivialArc_iff k).1 hi)]

/-- A tangle whose parts are positively ordered is positively ordered. -/
lemma isPositivelyOrdered_union (hA : A.toTangle.IsPositivelyOrdered)
    (hB : B.toTangle.IsPositivelyOrdered) : α.toTangle.IsPositivelyOrdered := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hpq
  have hb := endTime_mem b
  have hc := endTime_mem c
  rcases mem_range_arc_union hWW' h h' i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases mem_range_arc_union hWW' h h' j with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · refine (h.height_lt (k, b) (l, c)).2 (hA (k, b) (l, c) ?_)
    change S.BoundaryPrecedes ((α.arc (τ k) (endTime b)).proj.1 : S.carrier)
      ((α.arc (τ l) (endTime c)).proj.1 : S.carrier) at hpq
    rw [h.arc_point k _ hb, h.arc_point l _ hc] at hpq
    exact (MarkedSurface.boundaryPrecedes_restrictClopen_iff hW).2 hpq
  · exact absurd ((MarkedSurface.BoundaryPrecedes.mem_iff hW hpq).1 (h.arc_mem k hb))
      (hWW'.disjoint.notMem_of_mem_right (h'.arc_mem l hc))
  · exact absurd ((MarkedSurface.BoundaryPrecedes.mem_iff hW hpq).2 (h.arc_mem l hc))
      (hWW'.disjoint.notMem_of_mem_right (h'.arc_mem k hb))
  · refine (h'.height_lt (k, b) (l, c)).2 (hB (k, b) (l, c) ?_)
    change S.BoundaryPrecedes ((α.arc (τ' k) (endTime b)).proj.1 : S.carrier)
      ((α.arc (τ' l) (endTime c)).proj.1 : S.carrier) at hpq
    rw [h'.arc_point k _ hb, h'.arc_point l _ hc] at hpq
    exact (MarkedSurface.boundaryPrecedes_restrictClopen_iff hW').2 hpq

end Union

end Skein

end Canon

end
