import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ArcsTools
import Canon.Other.Proofs.TQFT.Extended.Sum

/-!
# Composites and disjoint unions made of arcs

A bordism is made of arcs exactly if the component of each of its points reaches out to a time
outside the bordism. So disjoint unions of arcs are arcs, and so is a composite of two bordisms of
arcs if the component of each junction point reaches out.

## Main results

* `MooreBordism.isArcs_iff_reaches`, `MooreBordism.IsArcs.comp`, `MooreBordism.IsArcs.disjUnion`.
* `MooreBordism.mem_component_of_linked`: the two ends of an arc share a component.
-/

open Set Filter Topology Function

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y Z X' Y' : BordismPoints ε}

/-- A continuous map carries connected components into components. -/
theorem mapsTo_connectedComponentIn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {S : Set α} {T : Set β} (hf : ContinuousOn f S) (hST : MapsTo f S T) {p : α}
    (hp : p ∈ S) : MapsTo f (connectedComponentIn S p) (connectedComponentIn T (f p)) := fun q hq ↦
  (isPreconnected_connectedComponentIn.image f
    (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
    ⟨p, mem_connectedComponentIn hp, rfl⟩
    ((image_mono (connectedComponentIn_subset _ _)).trans hST.image_subset) ⟨q, hq, rfl⟩

namespace MooreBordism

variable {M : MooreBordism X Y} {N : MooreBordism X' Y'} {γ : ℝ → ℝ × BordismAmbient}

/-- The two ends of an arc share a component. -/
theorem mem_component_of_linked {z z' : BordismAmbient ⊕ BordismAmbient} (h : M.Linked z z') :
    M.endPoint z' ∈ connectedComponentIn M.toSubmanifold.carrier (M.endPoint z) := by
  obtain ⟨γ, hγ, h₁, h₂⟩ := h
  obtain ⟨t, ht⟩ := (h₁.isEnd hγ).2.2
  rw [← ht, ← hγ.range_eq_connectedComponentIn t, ← range_comp_neg γ]
  exact (h₂.isEnd hγ.comp_neg).2.2

/-- A bordism is made of arcs exactly if the component of each point reaches outside it. -/
theorem isArcs_iff_reaches : M.IsArcs ↔ ∀ p ∈ M.toSubmanifold.carrier,
    ∃ q ∈ connectedComponentIn M.toSubmanifold.carrier p, q.1 ∉ Ioo 0 M.length := by
  refine ⟨fun h p hp ↦ ?_, fun h γ hγ ↦ hγ.periodic_or_injective.resolve_right ?_⟩
  · rcases M.mem_circles_or_linked hp with hC | ⟨z, z', -, hmem⟩
    · exact absurd hC (eq_empty_iff_forall_notMem.1 (isArcs_iff_circles_eq_empty.1 h) _)
    · exact ⟨_, hmem, by rcases z with x | y <;> simp [endPoint]⟩
  · rintro ⟨T, hT, hper⟩
    obtain ⟨q, hq, hq'⟩ := h (γ 0) (hγ.mem 0)
    rw [← hγ.range_eq_connectedComponentIn 0] at hq
    obtain ⟨t, rfl⟩ := hq
    exact hq' (hγ.fst_mem_Ioo_of_periodic hT hper t)

section Comp

variable (A : MooreBordism X Y) (B : MooreBordism Y Z)

/-- The first bordism maps into a composite by stopping at its length. -/
theorem mapsTo_min_comp : MapsTo (fun q : ℝ × BordismAmbient ↦ (min q.1 A.length, q.2))
    A.toSubmanifold.carrier (A.comp B).toSubmanifold.carrier := fun q hq ↦
  (image_min_subset_comp A B (isPreconnected_singleton (x := q))
    (singleton_subset_iff.2 hq)).2 ⟨q, rfl, rfl⟩

/-- The second bordism maps into a composite by starting at time zero, translated. -/
theorem mapsTo_max_comp : MapsTo (fun q : ℝ × BordismAmbient ↦ (max q.1 0 + A.length, q.2))
    B.toSubmanifold.carrier (A.comp B).toSubmanifold.carrier := fun q hq ↦
  (image_max_subset_comp A B (isPreconnected_singleton (x := q))
    (singleton_subset_iff.2 hq)).2 ⟨q, rfl, rfl⟩

variable {A B}

/-- Points joined in the first bordism are joined in a composite. -/
theorem mem_component_comp_left {p q : ℝ × BordismAmbient} (hp : p ∈ A.toSubmanifold.carrier)
    (hq : q ∈ connectedComponentIn A.toSubmanifold.carrier p) :
    (min q.1 A.length, q.2) ∈
      connectedComponentIn (A.comp B).toSubmanifold.carrier (min p.1 A.length, p.2) :=
  mapsTo_connectedComponentIn (f := fun q : ℝ × BordismAmbient ↦ (min q.1 A.length, q.2))
    (by fun_prop : Continuous _).continuousOn (mapsTo_min_comp A B) hp hq

/-- Points joined in the second bordism are joined in a composite. -/
theorem mem_component_comp_right {p q : ℝ × BordismAmbient} (hp : p ∈ B.toSubmanifold.carrier)
    (hq : q ∈ connectedComponentIn B.toSubmanifold.carrier p) :
    (max q.1 0 + A.length, q.2) ∈
      connectedComponentIn (A.comp B).toSubmanifold.carrier (max p.1 0 + A.length, p.2) :=
  mapsTo_connectedComponentIn (f := fun q : ℝ × BordismAmbient ↦ (max q.1 0 + A.length, q.2))
    (by fun_prop : Continuous _).continuousOn (mapsTo_max_comp A B) hp hq

/-- A composite of bordisms of arcs is made of arcs if the component of each junction point
reaches out. -/
theorem IsArcs.comp (hA : A.IsArcs) (hB : B.IsArcs)
    (hJ : ∀ y ∈ Y.toSubmanifold.carrier,
      ∃ q ∈ connectedComponentIn (A.comp B).toSubmanifold.carrier (A.length, y),
        q.1 ∉ Ioo 0 (A.comp B).length) : (A.comp B).IsArcs := by
  refine isArcs_iff_reaches.2 fun p hp ↦ ?_
  have hlen : (A.comp B).length = A.length + B.length := rfl
  rcases hp with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
  · obtain ⟨q, hq, hq'⟩ := isArcs_iff_reaches.1 hA p hp₂
    have h := mem_component_comp_left (B := B) hp₂ hq
    rw [min_eq_left hp₁] at h
    by_cases h0 : q.1 ≤ 0
    · rw [min_eq_left (h0.trans A.length_nonneg)] at h
      exact ⟨q, h, fun h' ↦ h'.1.not_ge h0⟩
    · have hl : A.length ≤ q.1 := not_lt.1 fun h' ↦ hq' ⟨lt_of_not_ge h0, h'⟩
      rw [min_eq_right hl] at h
      obtain ⟨r, hr, hr'⟩ :=
        hJ q.2 ((A.mem_iff_of_length_le hl).1.1 (connectedComponentIn_subset _ _ hq)).2
      exact ⟨r, connectedComponentIn_eq h ▸ hr, hr'⟩
  · obtain ⟨q, hq, hq'⟩ := isArcs_iff_reaches.1 hB _ hp₂
    have h := mem_component_comp_right (A := A) hp₂ hq
    rw [max_eq_left (sub_nonneg.2 hp₁.le), sub_add_cancel] at h
    by_cases h0 : q.1 ≤ 0
    · rw [max_eq_right h0, zero_add] at h
      obtain ⟨r, hr, hr'⟩ :=
        hJ q.2 ((B.mem_iff_of_neg h0).1.1 (connectedComponentIn_subset _ _ hq)).2
      exact ⟨r, connectedComponentIn_eq h ▸ hr, hr'⟩
    · have hl : B.length ≤ q.1 := not_lt.1 fun h' ↦ hq' ⟨lt_of_not_ge h0, h'⟩
      rw [max_eq_left (le_of_not_ge h0)] at h
      exact ⟨_, h, fun h' ↦ by simp only [hlen, mem_Ioo] at h'; linarith⟩

end Comp

/-- Points joined in the first summand are joined in a disjoint union. -/
theorem mem_component_disjUnion_left {p q : ℝ × BordismAmbient} (hp : p ∈ M.toSubmanifold.carrier)
    (hq : q ∈ connectedComponentIn M.toSubmanifold.carrier p) :
    pointTags.prodId.left.toFun q ∈ connectedComponentIn (M.disjUnion N).toSubmanifold.carrier
      (pointTags.prodId.left.toFun p) :=
  mapsTo_connectedComponentIn (f := pointTags.prodId.left.toFun)
    (pointTags.prodId.left.contDiffOn_toFun.continuousOn.mono (pointTags.prodId.subset_left _))
    (fun x hx ↦ Or.inl ⟨x, hx, rfl⟩) hp hq

/-- Points joined in the second summand are joined in a disjoint union. -/
theorem mem_component_disjUnion_right {p q : ℝ × BordismAmbient} (hp : p ∈ N.toSubmanifold.carrier)
    (hq : q ∈ connectedComponentIn N.toSubmanifold.carrier p) :
    pointTags.prodId.right.toFun q ∈ connectedComponentIn (M.disjUnion N).toSubmanifold.carrier
      (pointTags.prodId.right.toFun p) :=
  mapsTo_connectedComponentIn (f := pointTags.prodId.right.toFun)
    (pointTags.prodId.right.contDiffOn_toFun.continuousOn.mono (pointTags.prodId.subset_right _))
    (fun x hx ↦ Or.inr ⟨x, hx, rfl⟩) hp hq

/-- Beyond its length a bordism stays joined along the line over a target point. -/
theorem mem_component_of_length_le {q : ℝ × BordismAmbient} (hq : q ∈ M.toSubmanifold.carrier)
    (hl : M.length ≤ q.1) {t : ℝ} (ht : q.1 ≤ t) :
    (t, q.2) ∈ connectedComponentIn M.toSubmanifold.carrier q :=
  (M.ray_subset_component hq).2 hl ⟨ht, rfl⟩

/-- A disjoint union of bordisms of arcs is made of arcs. -/
theorem IsArcs.disjUnion (hM : M.IsArcs) (hN : N.IsArcs) : (M.disjUnion N).IsArcs := by
  refine isArcs_iff_reaches.2 fun p hp ↦ ?_
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · obtain ⟨q, hq, hq'⟩ := isArcs_iff_reaches.1 hM x hx
    by_cases h0 : q.1 ≤ 0
    · exact ⟨_, mem_component_disjUnion_left hx hq, fun h ↦ h.1.not_ge h0⟩
    · have hl : M.length ≤ q.1 := not_lt.1 fun h' ↦ hq' ⟨lt_of_not_ge h0, h'⟩
      have hq₂ := connectedComponentIn_eq hq ▸
        mem_component_of_length_le (connectedComponentIn_subset _ _ hq) hl
          (le_max_left q.1 (max M.length N.length))
      exact ⟨_, mem_component_disjUnion_left hx hq₂, fun h ↦ h.2.not_ge (le_max_right q.1 _)⟩
  · obtain ⟨q, hq, hq'⟩ := isArcs_iff_reaches.1 hN x hx
    by_cases h0 : q.1 ≤ 0
    · exact ⟨_, mem_component_disjUnion_right hx hq, fun h ↦ h.1.not_ge h0⟩
    · have hl : N.length ≤ q.1 := not_lt.1 fun h' ↦ hq' ⟨lt_of_not_ge h0, h'⟩
      have hq₂ := connectedComponentIn_eq hq ▸
        mem_component_of_length_le (connectedComponentIn_subset _ _ hq) hl
          (le_max_left q.1 (max M.length N.length))
      exact ⟨_, mem_component_disjUnion_right hx hq₂, fun h ↦ h.2.not_ge (le_max_right q.1 _)⟩

/-- The arcs over a bijection are made of arcs. -/
theorem isArcs_arcs (e : X.DiffeoRep X') : (arcs e).IsArcs := by
  refine isArcs_iff_reaches.2 fun p hp ↦ ?_
  obtain ⟨S, hS, hSA, hpS, ⟨x, hx⟩, -⟩ := exists_isPreconnected_mem_arcs e hp
  exact ⟨_, hS.subset_connectedComponentIn hpS hSA hx, fun h ↦ lt_irrefl _ h.1⟩

end MooreBordism

end Canon
