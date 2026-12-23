/-
Graphs cut into directed arcs.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Separation.Hausdorff

/-!
# Flows

A flow on a graph cuts it into arcs with parameters from `0` to `1`.  Where exactly two arcs meet
one ends and the other begins, and at each leaf the value of the parameter is prescribed.

* `HandleCalculus.Shadow.IsFlow`: these flows.
* `HandleCalculus.Shadow.IsFlow.union`, `HandleCalculus.Shadow.IsFlow.image`,
  `HandleCalculus.Shadow.IsFlow.symm`: union, transport and reversal.
* `HandleCalculus.Shadow.isFlow_singleton`: one segment.
-/

noncomputable section

open Set Function

namespace HandleCalculus.Shadow

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A graph `Γ` cut into directed arcs, with the parameters `p` at the leaves `R`. -/
structure IsFlow (Γ R : Set X) (p : X → ℝ) (𝒜 : Finset (Set X × (X → ℝ))) : Prop where
  /-- The arcs fill the graph. -/
  iUnion_eq : ⋃ a ∈ 𝒜, a.1 = Γ
  /-- An arc is compact. -/
  compact : ∀ a ∈ 𝒜, IsCompact a.1
  /-- Its parameter is continuous. -/
  continuous : ∀ a ∈ 𝒜, ContinuousOn a.2 a.1
  /-- Its parameter is injective. -/
  injective : ∀ a ∈ 𝒜, InjOn a.2 a.1
  /-- Its parameter runs from zero to one. -/
  image_eq : ∀ a ∈ 𝒜, a.2 '' a.1 = Icc 0 1
  /-- Arcs meet in their ends only. -/
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → ∀ x ∈ a.1, x ∈ b.1 → a.2 x = 0 ∨ a.2 x = 1
  /-- Where two arcs meet, one ends and one begins. -/
  flow : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → ∀ x ∈ a.1, x ∈ b.1 →
    (∀ c ∈ 𝒜, x ∈ c.1 → c = a ∨ c = b) → a.2 x + b.2 x = 1
  /-- At a leaf one arc has the prescribed end. -/
  leaf : ∀ x ∈ R, ∃ a ∈ 𝒜, x ∈ a.1 ∧ a.2 x = p x ∧ (p x = 0 ∨ p x = 1) ∧
    ∀ c ∈ 𝒜, x ∈ c.1 → c = a
  /-- An end that is no leaf is in another arc. -/
  inner : ∀ a ∈ 𝒜, ∀ x ∈ a.1, x ∉ R → a.2 x = 0 ∨ a.2 x = 1 →
    ∃ b ∈ 𝒜, b ≠ a ∧ x ∈ b.1

variable {Γ Γ' R R' : Set X} {p p' : X → ℝ} {𝒜 𝒜' : Finset (Set X × (X → ℝ))}

/-- An arc lies in the graph. -/
theorem IsFlow.subset (h : IsFlow Γ R p 𝒜) {a : Set X × (X → ℝ)} (ha : a ∈ 𝒜) : a.1 ⊆ Γ :=
  h.iUnion_eq ▸ subset_biUnion_of_mem (u := fun a : Set X × (X → ℝ) => a.1) ha

/-- A point of the graph is in an arc. -/
theorem IsFlow.exists_mem (h : IsFlow Γ R p 𝒜) {x : X} (hx : x ∈ Γ) : ∃ a ∈ 𝒜, x ∈ a.1 := by
  rw [← h.iUnion_eq] at hx
  simpa using hx

/-- Two flows on graphs that meet in common leaves, with opposite prescriptions there, make up a
flow. -/
theorem IsFlow.union [DecidableEq (Set X × (X → ℝ))] (h : IsFlow Γ R p 𝒜)
    (h' : IsFlow Γ' R' p' 𝒜') (hm : Γ ∩ Γ' ⊆ R ∩ R') (hp : ∀ x ∈ Γ ∩ Γ', p x + p' x = 1)
    {R'' : Set X} {q : X → ℝ} (hR : R'' = (R \ Γ') ∪ (R' \ Γ))
    (hq : ∀ x ∈ R \ Γ', q x = p x) (hq' : ∀ x ∈ R' \ Γ, q x = p' x) :
    IsFlow (Γ ∪ Γ') R'' q (𝒜 ∪ 𝒜') := by
  subst hR
  have hdis : Disjoint 𝒜 𝒜' := Finset.disjoint_left.2 fun a ha ha' => by
    obtain ⟨x, hx, hx'⟩ : (1 / 2 : ℝ) ∈ a.2 '' a.1 := by
      rw [h.image_eq a ha]; norm_num
    obtain ⟨b, -, -, hb, hb', huniq⟩ := h.leaf x (hm ⟨h.subset ha hx, h'.subset ha' hx⟩).1
    rw [← huniq a ha hx, hx'] at hb
    rcases hb' with e | e <;> rw [e] at hb <;> norm_num at hb
  have hcase : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜', ∀ x ∈ a.1, x ∈ b.1 → (a.2 x = 0 ∨ a.2 x = 1) ∧
      (b.2 x = 0 ∨ b.2 x = 1) ∧ a.2 x + b.2 x = 1 := by
    intro a ha b hb x hxa hxb
    have hmem : x ∈ Γ ∩ Γ' := ⟨h.subset ha hxa, h'.subset hb hxb⟩
    obtain ⟨a', -, -, e, e01, hu⟩ := h.leaf x (hm hmem).1
    obtain ⟨b', -, -, f, f01, hu'⟩ := h'.leaf x (hm hmem).2
    rw [← hu a ha hxa] at e
    rw [← hu' b hb hxb] at f
    exact ⟨e ▸ e01, f ▸ f01, e ▸ f ▸ hp x hmem⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.set_biUnion_union, h.iUnion_eq, h'.iUnion_eq]
  · exact Finset.forall_mem_union.2 ⟨h.compact, h'.compact⟩
  · exact Finset.forall_mem_union.2 ⟨h.continuous, h'.continuous⟩
  · exact Finset.forall_mem_union.2 ⟨h.injective, h'.injective⟩
  · exact Finset.forall_mem_union.2 ⟨h.image_eq, h'.image_eq⟩
  · intro a ha b hb hab x hxa hxb
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact h.meet a ha b hb hab x hxa hxb
    · exact (hcase a ha b hb x hxa hxb).1
    · exact (hcase b hb a ha x hxb hxa).2.1
    · exact h'.meet a ha b hb hab x hxa hxb
  · intro a ha b hb hab x hxa hxb hc
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact h.flow a ha b hb hab x hxa hxb fun c hc' => hc c (Finset.mem_union_left _ hc')
    · exact (hcase a ha b hb x hxa hxb).2.2
    · rw [add_comm]; exact (hcase b hb a ha x hxb hxa).2.2
    · exact h'.flow a ha b hb hab x hxa hxb fun c hc' => hc c (Finset.mem_union_right _ hc')
  · rintro x (⟨hx, hxΓ'⟩ | ⟨hx, hxΓ⟩)
    · obtain ⟨a, ha, hxa, e, e01, hu⟩ := h.leaf x hx
      rw [← hq x ⟨hx, hxΓ'⟩] at e e01
      exact ⟨a, Finset.mem_union_left _ ha, hxa, e, e01, fun c hc hxc =>
        (Finset.mem_union.1 hc).elim (fun hc => hu c hc hxc)
          fun hc => absurd (h'.subset hc hxc) hxΓ'⟩
    · obtain ⟨a, ha, hxa, e, e01, hu⟩ := h'.leaf x hx
      rw [← hq' x ⟨hx, hxΓ⟩] at e e01
      exact ⟨a, Finset.mem_union_right _ ha, hxa, e, e01, fun c hc hxc =>
        (Finset.mem_union.1 hc).elim (fun hc => absurd (h.subset hc hxc) hxΓ)
          fun hc => hu c hc hxc⟩
  · intro a ha x hxa hxR hend
    rcases Finset.mem_union.1 ha with ha | ha
    · by_cases hxΓ' : x ∈ Γ'
      · obtain ⟨b, hb, hxb⟩ := h'.exists_mem hxΓ'
        exact ⟨b, Finset.mem_union_right _ hb, fun e => Finset.disjoint_left.1 hdis ha (e ▸ hb),
          hxb⟩
      · obtain ⟨b, hb, hba, hxb⟩ := h.inner a ha x hxa (fun hx => hxR (Or.inl ⟨hx, hxΓ'⟩)) hend
        exact ⟨b, Finset.mem_union_left _ hb, hba, hxb⟩
    · by_cases hxΓ : x ∈ Γ
      · obtain ⟨b, hb, hxb⟩ := h.exists_mem hxΓ
        exact ⟨b, Finset.mem_union_left _ hb, fun e => Finset.disjoint_left.1 hdis hb (e ▸ ha),
          hxb⟩
      · obtain ⟨b, hb, hba, hxb⟩ := h'.inner a ha x hxa (fun hx => hxR (Or.inr ⟨hx, hxΓ⟩)) hend
        exact ⟨b, Finset.mem_union_right _ hb, hba, hxb⟩

open Classical in
/-- The reversed flow. -/
theorem IsFlow.symm (h : IsFlow Γ R p 𝒜) :
    IsFlow Γ R (fun x => 1 - p x) (𝒜.image fun a => (a.1, fun x => 1 - a.2 x)) := by
  have hend : ∀ {t : ℝ}, t = 0 ∨ t = 1 → 1 - t = 0 ∨ 1 - t = 1 := fun ht => by
    rcases ht with rfl | rfl <;> simp
  have hinj : Injective fun a : Set X × (X → ℝ) => (a.1, fun x => 1 - a.2 x) := fun a b e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (funext fun x => by simpa using congrFun e.2 x)
  constructor
  · rw [Finset.set_biUnion_finset_image]
    exact h.iUnion_eq
  all_goals simp only [Finset.forall_mem_image]
  · exact h.compact
  · exact fun a ha => continuousOn_const.sub (h.continuous a ha)
  · exact fun a ha x hx y hy e => h.injective a ha hx hy (by simpa using e)
  · intro a ha
    rw [← image_image (fun t : ℝ => 1 - t) a.2 a.1, h.image_eq a ha, image_const_sub_Icc]
    norm_num
  · exact fun a ha b hb hab x hxa hxb =>
      hend (h.meet a ha b hb (fun e => hab (by rw [e])) x hxa hxb)
  · intro a ha b hb hab x hxa hxb hc
    have := h.flow a ha b hb (fun e => hab (by rw [e])) x hxa hxb fun c hc' hxc =>
      (hc hc' hxc).imp (fun e => hinj e) fun e => hinj e
    linarith
  · intro x hx
    obtain ⟨a, ha, hxa, e, e01, hu⟩ := h.leaf x hx
    exact ⟨_, Finset.mem_image_of_mem _ ha, hxa, by simp [e], hend e01,
      fun c hc hxc => by rw [hu c hc hxc]⟩
  · intro a ha x hxa hxR he
    obtain ⟨b, hb, hba, hxb⟩ :=
      h.inner a ha x hxa hxR (by rcases he with e | e <;> [right; left] <;> linarith)
    exact ⟨_, Finset.mem_image_of_mem _ hb, fun e => hba (hinj e), hxb⟩

open Classical in
/-- A continuous injective map carries a flow along, with any left inverse of it. -/
theorem IsFlow.image [T2Space Y] (h : IsFlow Γ R p 𝒜) (hR : R ⊆ Γ) {f : X → Y}
    (hf : ContinuousOn f Γ) {g : Y → X} (hgf : LeftInvOn g f Γ) :
    IsFlow (f '' Γ) (f '' R) (p ∘ g) (𝒜.image fun a => (f '' a.1, a.2 ∘ g)) := by
  have hinj : InjOn f Γ := hgf.injOn
  have hmem : ∀ a ∈ 𝒜, ∀ x ∈ Γ, f x ∈ f '' a.1 → x ∈ a.1 := fun a ha x hx hfx => by
    obtain ⟨z, hz, e⟩ := hfx
    exact hinj (h.subset ha hz) hx e ▸ hz
  have hval : ∀ a ∈ 𝒜, ∀ x ∈ a.1, (a.2 ∘ g) (f x) = a.2 x := fun a ha x hx =>
    congrArg a.2 (hgf (h.subset ha hx))
  have hne : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → (f '' a.1, a.2 ∘ g) ≠ (f '' b.1, b.2 ∘ g) := by
    intro a ha b hb hab e
    obtain ⟨x, hx, hx'⟩ : (1 / 2 : ℝ) ∈ a.2 '' a.1 := by rw [h.image_eq a ha]; norm_num
    have hxb : x ∈ b.1 := hmem b hb x (h.subset ha hx)
      ((congrArg Prod.fst e).subset (mem_image_of_mem f hx))
    rcases h.meet a ha b hb hab x hx hxb with e' | e' <;> rw [hx'] at e' <;> norm_num at e'
  have hgcont : ∀ a ∈ 𝒜, ContinuousOn (a.2 ∘ g) (f '' a.1) := fun a ha => by
    have : CompactSpace a.1 := isCompact_iff_compactSpace.1 (h.compact a ha)
    have hfa : Continuous (a.1.domRestrict f) := (hf.mono (h.subset ha)).domRestrict
    rw [continuousOn_iff_isClosed]
    intro t ht
    obtain ⟨u, hu, hut⟩ := (continuousOn_iff_isClosed.1 (h.continuous a ha)) t ht
    refine ⟨f '' (u ∩ a.1), (((h.compact a ha).inter_left hu).image_of_continuousOn
      (hf.mono (inter_subset_right.trans (h.subset ha)))).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      rw [mem_preimage, hval a ha x hx] at hy
      exact ⟨mem_image_of_mem f (hut ▸ ⟨hy, hx⟩ : x ∈ u ∩ a.1), mem_image_of_mem f hx⟩
    · rintro ⟨⟨x, hx, rfl⟩, -⟩
      have hx' : x ∈ a.2 ⁻¹' t ∩ a.1 := hut.symm ▸ hx
      refine ⟨?_, mem_image_of_mem f hx.2⟩
      rw [mem_preimage, hval a ha x hx.2]
      exact hx'.1
  constructor
  · rw [Finset.set_biUnion_finset_image, ← image_iUnion₂, h.iUnion_eq]
  all_goals simp only [Finset.forall_mem_image]
  · exact fun a ha => (h.compact a ha).image_of_continuousOn (hf.mono (h.subset ha))
  · exact hgcont
  · rintro a ha _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [hval a ha x hx, hval a ha y hy] at e
    rw [h.injective a ha hx hy e]
  · intro a ha
    rw [image_image, ← h.image_eq a ha]
    exact image_congr fun x hx => hval a ha x hx
  · rintro a ha b hb hab _ ⟨x, hxa, rfl⟩ hxb
    rw [hval a ha x hxa]
    exact h.meet a ha b hb (fun e => hab (by rw [e])) x hxa (hmem b hb x (h.subset ha hxa) hxb)
  · rintro a ha b hb hab _ ⟨x, hxa, rfl⟩ hxb hc
    have hxb' := hmem b hb x (h.subset ha hxa) hxb
    rw [hval a ha x hxa, hval b hb x hxb']
    refine h.flow a ha b hb (fun e => hab (by rw [e])) x hxa hxb' fun c hc' hxc => ?_
    by_contra! hcon
    rcases hc hc' (mem_image_of_mem f hxc) with e | e
    · exact hne c hc' a ha hcon.1 e
    · exact hne c hc' b hb hcon.2 e
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa, e, e01, hu⟩ := h.leaf x hx
    have hp : (p ∘ g) (f x) = p x := congrArg p (hgf (hR hx))
    refine ⟨_, Finset.mem_image_of_mem _ ha, mem_image_of_mem f hxa, ?_, hp.symm ▸ e01, ?_⟩
    · rw [hp]; exact (hval a ha x hxa).trans e
    · exact fun c hc hxc => by rw [hu c hc (hmem c hc x (h.subset ha hxa) hxc)]
  · rintro a ha _ ⟨x, hxa, rfl⟩ hxR he
    rw [hval a ha x hxa] at he
    obtain ⟨b, hb, hba, hxb⟩ := h.inner a ha x hxa (fun hx => hxR (mem_image_of_mem f hx)) he
    exact ⟨_, Finset.mem_image_of_mem _ hb, hne b hb a ha hba, mem_image_of_mem f hxb⟩

/-- A compact set with an injective continuous parameter onto the unit interval is a flow of one
arc, its two ends being leaves. -/
theorem isFlow_singleton {A : Set X} {τ : X → ℝ} (hA : IsCompact A) (hτ : ContinuousOn τ A)
    (hinj : InjOn τ A) (himg : τ '' A = Icc 0 1) (hR : ∀ x ∈ R, x ∈ A ∧ τ x = p x)
    (hR' : ∀ x ∈ A, x ∈ R ↔ τ x = 0 ∨ τ x = 1) : IsFlow A R p {(A, τ)} := by
  refine ⟨Finset.set_biUnion_singleton (A, τ) fun a => a.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Finset.mem_singleton, forall_eq]
  · exact hA
  · exact hτ
  · exact hinj
  · exact himg
  · exact fun hne => absurd rfl hne
  · exact fun hne => absurd rfl hne
  · intro x hx
    obtain ⟨hxA, e⟩ := hR x hx
    exact ⟨_, rfl, hxA, e, e ▸ (hR' x hxA).1 hx, fun _ => rfl⟩
  · exact fun x hx hxR he => absurd ((hR' x hx).2 he) hxR

end HandleCalculus.Shadow
