import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueReductions
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningDirections
import Canon.Other.Proofs.Skein.Marked.Relations

/-!
# A curve that splits off a link

A loop that can be removed from a diagram is a simple curve which meets no other. A link of which
one curve is over the others wherever they meet is the superposition of that curve over the rest.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {D D' : CurveDiagram S}

/-- A circle which lies in the points of a diagram, holds them nearby and bounds a disc without
points of the diagram has no crossing. -/
lemma disjoint_circle_crossingPoints {f : closedBall (0 : ℂ) 1 → S.carrier}
    (hf : Topology.IsEmbedding f) {U : Set S.carrier} (hU : IsOpen U)
    (hsub : ∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1}, x ∉ S.marked → x ∈ U)
    (hDU : D.image ∩ U ⊆ f '' {z | ‖(z : ℂ)‖ = 1})
    (hdis : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) D.image) :
    Disjoint (f '' {z | ‖(z : ℂ)‖ = 1}) D.crossingPoints :=
  disjoint_right.2 fun _ hx hK =>
    (crossingCalculus S).notMem_range_of_mem_crossingPoints hf hU hsub hDU hdis hx
      (image_subset_range _ _ hK)

lemma isSimple_of_disjoint_crossingPoints {i : Fin D.numCurves}
    (h : Disjoint (D.innerComponent i) D.crossingPoints) {s t : ℝ}
    (hs : s ∈ innerDomain (D.isArc i)) (ht : t ∈ innerDomain (D.isArc i))
    (e : D.curve i s = D.curve i t) : ∃ k : ℤ, t = s + k :=
  by_contra fun hne => disjoint_left.1 h (mem_image_of_mem _ hs)
    ⟨i, i, s, hs, t, ht, rfl, e.symm, fun h => hne h.2⟩

/-- A removable loop is a curve of the diagram: a simple loop around a disc without marked points,
meeting no other curve. -/
lemma IsLoopRemoval.exists_component (h : IsLoopRemoval 0 D D') :
    ∃ i, D.isArc i = false ∧
      (∀ s t, D.curve i s = D.curve i t → ∃ k : ℤ, t = s + k) ∧
      (∀ j ≠ i, Disjoint (D.component j) (D.component i)) ∧
      D'.image = D.image \ D.component i ∧ D.BoundsDisc i 0 := by
  obtain ⟨f, hf, hKD, hKi, hdis, hfk, himg⟩ := h
  set K := f '' {z | ‖(z : ℂ)‖ = 1}
  have hKc : IsClosed K :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
      hf.continuous).isClosed
  have hKU : K ⊆ D'.imageᶜ := fun x hx hx' => (himg.le hx').2 hx
  have hDU : D.image ∩ D'.imageᶜ ⊆ K :=
    fun x hx => by_contra fun hxK => hx.2 (himg.ge ⟨hx.1, hxK⟩)
  have hX : Disjoint K D.crossingPoints := disjoint_circle_crossingPoints hf
    D'.isClosed_image.isOpen_compl (fun x hx _ => hKU hx) hDU hdis
  obtain ⟨i, hi, hi'⟩ := exists_component_eq_of_disjoint_crossingPoints hX
    (isPreconnected_setOf_norm_eq_one.image _ hf.continuous.continuousOn)
    ⟨_, mem_image_of_mem f (show (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} by simp)⟩
    (fun x hx => ⟨hKD hx, (hKi x hx).2⟩) (sdiff_subset.trans hKc.closure_subset)
    D'.isClosed_image.isOpen_compl hKU hDU
  rw [hKc.closure_eq] at hi
  have hloop : D.isArc i = false :=
    isArc_eq_false_of_disjoint_marked (hi ▸ disjoint_left.2 fun x hx => (hKi x hx).2)
  have hall : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by simp [hloop, innerDomain]
  refine ⟨i, hloop, fun s t e =>
    isSimple_of_disjoint_crossingPoints (hi' ▸ hX) (hall s) (hall t) e,
    fun j hj => disjoint_left.2 fun x hxj hxi => ?_, by rw [hi, himg], f, hf, hi.symm, hfk⟩
  obtain ⟨t, ht, rfl⟩ := hxi
  obtain ⟨s, hs, e⟩ := hxj
  have hm := D.isTransverse.notMem_marked (hall t)
  exact disjoint_left.1 hX (hi.le (mem_image_of_mem _ ht))
    ⟨j, i, s, mem_innerDomain_of_notMem_marked hs (e ▸ hm), t, hall t, e, rfl, fun h => hj h.1⟩

end CurveDiagram

namespace Link

variable (L : Link S)

/-- Some of the curves of a link, at their heights. -/
def selectLink {n : ℕ} (e : Fin n → Fin L.numCurves) (he : Function.Injective e) : Link S where
  toCurveDiagram := L.toCurveDiagram.select e he
  height := fun a => L.height (e a)
  continuous_height := fun _ => L.continuous_height _
  periodic_height := fun _ => L.periodic_height _
  height_ne := fun _ _ s hs t ht hij hne =>
    L.height_ne _ _ s hs t ht hij fun h => hne ⟨he h.1, h.2⟩

variable {L}

lemma selectLink_image {n : ℕ} {e : Fin n → Fin L.numCurves} (he : Function.Injective e) :
    (L.selectLink e he).image = ⋃ a, L.component (e a) := rfl

/-- A link is the superposition of some of its curves over the others, when they are over the
others wherever they meet. -/
lemma isSuperposition_selectLink {m n : ℕ} {e₁ : Fin m → Fin L.numCurves}
    {e₂ : Fin n → Fin L.numCurves} (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (hr : range e₂ = (range e₁)ᶜ)
    (hover : ∀ a, ∀ s ∈ paramDomain (L.isArc (e₁ a)), ∀ b, ∀ t ∈ paramDomain (L.isArc (e₂ b)),
      L.curve (e₁ a) s = L.curve (e₂ b) t → L.height (e₂ b) t < L.height (e₁ a) s) :
    IsSuperposition (L.selectLink e₁ h₁) (L.selectLink e₂ h₂) L := by
  have hcases : ∀ i, (∃ a, e₁ a = i) ∨ ∃ b, e₂ b = i := fun i =>
    (em (i ∈ range e₁)).imp id fun h => hr.ge h
  have hne : ∀ a b, e₁ a ≠ e₂ b := fun a b e =>
    hr.le (mem_range_self b) ⟨a, e⟩
  refine ⟨⟨?_, fun x => disjoint_left.2 fun u ⟨a, s, hs, hx, hu⟩ ⟨b, t, ht, hy, hw⟩ => ?_⟩,
    fun x u w => ⟨?_, ?_⟩⟩
  · refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset ?_ ?_)
    · rcases hcases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [subset_union_of_subset_left (subset_iUnion (fun a => L.component (e₁ a)) a) _,
        subset_union_of_subset_right (subset_iUnion (fun b => L.component (e₂ b)) b) _]
    all_goals exact iUnion_subset fun a => subset_iUnion L.component _
  · exact hne a b (CurveDiagram.IsStrandDirection.unique (D := L.toCurveDiagram) (i := e₁ a)
      (j := e₂ b) hu hw hs ht (hx.trans hy.symm)).1
  · rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩
    rcases hcases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcases j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact .inl ⟨a, s, hs, b, t, ht, hi, hj, hlt, hu, hw⟩
    · exact .inr (.inr ⟨⟨a, s, hs, hi, hu⟩, ⟨b, t, ht, hj, hw⟩⟩)
    · exact absurd hlt (hover b t ht a s hs (hj.trans hi.symm)).not_gt
    · exact .inr (.inl ⟨a, s, hs, b, t, ht, hi, hj, hlt, hu, hw⟩)
  · rintro (⟨a, s, hs, b, t, ht, hi, hj, hlt, hu, hw⟩ | ⟨a, s, hs, b, t, ht, hi, hj, hlt, hu, hw⟩ |
      ⟨⟨a, s, hs, hi, hu⟩, ⟨b, t, ht, hj, hw⟩⟩)
    · exact ⟨e₁ a, s, hs, e₁ b, t, ht, hi, hj, hlt, hu, hw⟩
    · exact ⟨e₂ a, s, hs, e₂ b, t, ht, hi, hj, hlt, hu, hw⟩
    · exact ⟨e₁ a, s, hs, e₂ b, t, ht, hi, hj, hover a s hs b t ht (hi.trans hj.symm), hu, hw⟩

end Link

end Canon.MarkedSurface

end
