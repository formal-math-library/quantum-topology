/-
The tetrahedra of a filling of the cells and their gluings.
-/
import Canon.Lemmas.SpineCalculus.Filling.CellSets
import Canon.Lemmas.SpineCalculus.Filling.FlipStack
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Orientation

/-!
# Layouts

A layout triangulates each cell, says for each two-dimensional cell which of its two cells is
below, and gives a sequence of flips between the triangulations induced from below and from above.
Its tetrahedra are the simplices of the cells and one flat tetrahedron for each flip; the flat
ones are laid on the triangles exposed below them and the last exposed ones are capped by the
simplices of the cell above. Then each side of each tetrahedron has exactly one mate.

## Main definitions

* `SpineCalculus.Filling.Layout`, `IsLayout`: layouts.
* `SpineCalculus.Filling.Layout.IsTet`, `verts`: the tetrahedra.
* `SpineCalculus.Filling.Layout.Mate`, `Conn`: the gluings and the relation around a support.

## Main results

* `SpineCalculus.Filling.IsLayout.existsUnique_mate`: each side has exactly one mate.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells
open Finsupp (linearCombination)

namespace SpineCalculus.Filling

variable {ι : Type*} [DecidableEq ι]

/-- A tetrahedron: a simplex in a cell, or a numbered flat one on a two-dimensional cell. -/
abbrev Node (ι : Type*) := (Finset ι × Finset ι) ⊕ (Finset ι × ℕ)

/-- The choices of a filling. -/
structure Layout (ι : Type*) where
  /-- The triangulation of a cell. -/
  tri : Finset ι → Finset (Finset ι)
  /-- The cell below a two-dimensional cell. -/
  below : Finset ι → Finset ι
  /-- The cell above a two-dimensional cell. -/
  above : Finset ι → Finset ι
  /-- The number of flips on a two-dimensional cell. -/
  len : Finset ι → ℕ
  /-- The flips. -/
  flip : Finset ι → ℕ → Fin 4 → ι
  /-- The triangulations between the flips. -/
  stage : Finset ι → ℕ → Finset (Finset ι)

namespace Layout

variable (L : Layout ι) (S : Sites ι)

/-- The vector from a two-dimensional cell into the cell below, of height one above it, along the
level of that cell. -/
def dir (F : Finset ι) : Space :=
  (facetForm S (L.below F) (L.above F) (siteMean S (L.below F)))⁻¹ •
    (siteMean S (L.below F) - siteMean S F)

/-- The tetrahedra of the layout. -/
def IsTet : Node ι → Prop
  | Sum.inl (A, s) => IsCellSet S A ∧ s ∈ L.tri A
  | Sum.inr (F, j) => IsTwoCell S F ∧ j < L.len F

/-- The vertices of a tetrahedron. -/
def verts : Node ι → Finset ι
  | Sum.inl (_, s) => s
  | Sum.inr (F, j) => quadSet (L.flip F j)

/-- The tetrahedron `u` carries the triangle `t` exposed on `F` at the stage `k`. -/
def IsCarrier (F : Finset ι) (k : ℕ) (t : Finset ι) (u : Node ι) : Prop :=
  match owner (L.flip F) k t with
  | none => ∃ s ∈ L.tri (L.below F), t ⊆ s ∧ u = Sum.inl (L.below F, s)
  | some j => u = Sum.inr (F, j)

/-- One tetrahedron is glued to another along a triangle, the first one lying below. -/
inductive Glued : Node ι → Node ι → Finset ι → Prop
  /-- Two simplices of a cell. -/
  | inner {A s s' t : Finset ι} : IsCellSet S A → s ∈ L.tri A → s' ∈ L.tri A → s ≠ s' →
      s ∩ s' = t → t.card = 3 → Glued (Sum.inl (A, s)) (Sum.inl (A, s')) t
  /-- A flat tetrahedron on an exposed triangle. -/
  | lay {F t : Finset ι} {k : ℕ} {u : Node ι} : IsTwoCell S F → k < L.len F →
      t ∈ oldPair (L.flip F k) → L.IsCarrier F k t u → Glued u (Sum.inr (F, k)) t
  /-- A simplex of the cell above on a triangle exposed last. -/
  | cap {F t s : Finset ι} {u : Node ι} : IsTwoCell S F → t ∈ L.stage F (L.len F) →
      L.IsCarrier F (L.len F) t u → s ∈ L.tri (L.above F) → t ⊆ s →
      Glued u (Sum.inl (L.above F, s)) t

/-- Two tetrahedra are mates at a triangle. -/
def Mate (u u' : Node ι) (t : Finset ι) : Prop := L.Glued S u u' t ∨ L.Glued S u' u t

/-- Two tetrahedra are connected by gluings around the support `σ`. -/
def Conn (σ : Finset ι) (u u' : Node ι) : Prop :=
  Relation.EqvGen (fun v v' => ∃ t, σ ⊆ t ∧ L.Mate S v v' t) u u'

/-- Mates are mates in both orders. -/
theorem Mate.symm {L : Layout ι} {S : Sites ι} {u u' : Node ι} {t : Finset ι}
    (h : L.Mate S u u' t) : L.Mate S u' u t :=
  h.elim Or.inr Or.inl

end Layout

/-- The layout is valid. -/
structure IsLayout (S : Sites ι) (L : Layout ι) : Prop where
  null : ∀ a, quad (S.site a) = 0
  tri_isTriangulation : ∀ A, IsCellSet S A → IsConeTriangulation S.site A (L.tri A)
  cells : ∀ F, IsTwoCell S F → IsCellSet S (L.below F) ∧ IsCellSet S (L.above F) ∧
    L.below F ≠ L.above F ∧ L.below F ∩ L.above F = F
  isTriangulation : ∀ F, IsTwoCell S F → ∀ j ≤ L.len F,
    IsConeTriangulation S.site F (L.stage F j)
  isFlip : ∀ F, IsTwoCell S F → ∀ j < L.len F,
    IsFlip S.site (L.stage F j) (L.stage F (j + 1)) (L.flip F j)
  stage_zero : ∀ F, IsTwoCell S F → L.stage F 0 = faceTrace S.site F (L.tri (L.below F))
  stage_len : ∀ F, IsTwoCell S F →
    L.stage F (L.len F) = faceTrace S.site F (L.tri (L.above F))

namespace IsLayout

variable {S : Sites ι} {L : Layout ι} (hL : IsLayout S L) {F A s t : Finset ι}

include hL

/-- The basic facts at a two-dimensional cell. -/
theorem twoCell_spec (hF : IsTwoCell S F) :
    F ⊆ L.below F ∧ F ⊆ L.above F ∧ 3 ≤ F.card ∧
      Submodule.span ℝ (S.site '' F) = LinearMap.ker (facetForm S (L.below F) (L.above F)) ∧
      Module.finrank ℝ (Submodule.span ℝ (S.site '' F)) = 3 := by
  obtain ⟨h1, h2, hne, hi⟩ := hL.cells F hF
  obtain ⟨_, _, -, -, -, -, h3⟩ := hF
  have h := span_inter_eq_ker hL.null h1 h2 hne (by rwa [hi])
  rw [hi] at h
  exact ⟨fun a ha => (Finset.mem_inter.1 (hi.symm ▸ ha)).1,
    fun a ha => (Finset.mem_inter.1 (hi.symm ▸ ha)).2, h3, h⟩

/-- A cell containing a two-dimensional cell is below or above it. -/
theorem eq_below_or_above (hF : IsTwoCell S F) (hA : IsCellSet S A) (h : F ⊆ A) :
    A = L.below F ∨ A = L.above F := by
  obtain ⟨h1, h2, hne, hi⟩ := hL.cells F hF
  exact eq_or_eq_of_subset hL.null h1 h2 hne (hi.symm ▸ (hL.twoCell_spec hF).2.2.1) hA
    (hi.symm ▸ h)

/-- The triangles of a two-dimensional cell have three vertices. -/
theorem card_of_mem_stage (hF : IsTwoCell S F) {j : ℕ} (hj : j ≤ L.len F)
    (ht : t ∈ L.stage F j) : t.card = 3 :=
  ((hL.isTriangulation F hF j hj).card_eq ht).trans (hL.twoCell_spec hF).2.2.2.2

/-- The simplices of a cell have four vertices. -/
theorem card_of_mem_tri (hA : IsCellSet S A) (hs : s ∈ L.tri A) : s.card = 4 := by
  rw [(hL.tri_isTriangulation A hA).card_eq hs, hA.span_eq_top, finrank_top, finrank_space]

/-- The form of a two-dimensional cell at the mean of the cell below is positive, and its
direction is of height one and level. -/
theorem dir_spec (hF : IsTwoCell S F) :
    0 < facetForm S (L.below F) (L.above F) (siteMean S (L.below F)) ∧
      facetForm S (L.below F) (L.above F) (L.dir S F) = 1 ∧
      polar (centre S (L.below F)) (L.dir S F) = 0 := by
  obtain ⟨h1, h2, hne, hi⟩ := hL.cells F hF
  obtain ⟨hFb, hFa, h3, -, -⟩ := hL.twoCell_spec hF
  set φ := facetForm S (L.below F) (L.above F)
  have hzero : φ (siteMean S F) = 0 := by
    rw [siteMean, map_smul, map_sum, Finset.sum_eq_zero fun a ha =>
      (h1.facetForm_nonneg h2 (hFb ha)).2.2 (hFa ha), smul_zero]
  have hpos : 0 < φ (siteMean S (L.below F)) := by
    obtain ⟨a, ha, hna⟩ := Finset.not_subset.1 fun h => hne (h1.eq_of_subset h2 h)
    rw [siteMean, map_smul, map_sum, smul_eq_mul]
    refine mul_pos (inv_pos.2 (Nat.cast_pos.2 (by linarith [h1.four_le_card]))) ?_
    exact Finset.sum_pos' (fun b hb => (h1.facetForm_nonneg h2 hb).1) ⟨a, ha,
      (h1.facetForm_nonneg h2 ha).1.lt_of_ne' fun h => hna ((h1.facetForm_nonneg h2 ha).2.1 h)⟩
  refine ⟨hpos, ?_, ?_⟩
  · rw [Layout.dir, map_smul, map_sub, hzero, sub_zero, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · have hone : ∀ B ⊆ L.below F, B.Nonempty →
        polar (centre S (L.below F)) (siteMean S B) = 1 := fun B hB hBne => by
      rw [siteMean, map_smul, map_sum, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun a ha =>
        (polar_comm _ _).trans (h1.value_centre (hB ha)), Finset.sum_const, nsmul_eq_mul, mul_one,
        smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hBne.card_pos.ne')]
    rw [Layout.dir, map_smul, map_sub, hone _ Finset.Subset.rfl
      (Finset.card_pos.1 (by linarith [h1.four_le_card])),
      hone F hFb (Finset.card_pos.1 (by omega)), sub_self, smul_zero]

/-- **The flips on a two-dimensional cell form a sequence.** -/
theorem isFlipSequence (hF : IsTwoCell S F) :
    IsFlipSequence S.site frameBasis.det (L.dir S F) F (L.len F) (L.flip F) (L.stage F) := by
  refine ⟨hL.isTriangulation F hF, hL.isFlip F hF, fun j hj => ?_⟩
  have hT := hL.isTriangulation F hF j hj.le
  have hf := hL.isFlip F hF j hj
  have hmem : ({L.flip F j 0, L.flip F j 1, L.flip F j 2} : Finset ι) ∈ L.stage F j :=
    hf.old_subset (by simp [oldPair])
  have hker : ∀ i : Fin 3, facetForm S (L.below F) (L.above F)
      (S.site (L.flip F j i.castSucc)) = 0 := fun i => by
    refine LinearMap.mem_ker.1 ((hL.twoCell_spec hF).2.2.2.1 ▸ Submodule.subset_span ⟨_, ?_, rfl⟩)
    exact hT.subset _ hmem (by fin_cases i <;> simp)
  refine isUnit_iff_ne_zero.1 ((frameBasis.is_basis_iff_det).1 ?_)
  suffices hli : LinearIndependent ℝ ![S.site (L.flip F j 0), S.site (L.flip F j 1),
      S.site (L.flip F j 2), L.dir S F] from
    ⟨hli, hli.span_eq_top_of_card_eq_finrank (by rw [finrank_space]; rfl)⟩
  refine Fintype.linearIndependent_iff.2 fun r hr => ?_
  rw [Fin.sum_univ_four] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
  have h3 : r 3 = 0 := by
    have := congrArg (facetForm S (L.below F) (L.above F)) hr
    have e0 : facetForm S (L.below F) (L.above F) (S.site (L.flip F j 0)) = 0 := hker 0
    have e1 : facetForm S (L.below F) (L.above F) (S.site (L.flip F j 1)) = 0 := hker 1
    have e2 : facetForm S (L.below F) (L.above F) (S.site (L.flip F j 2)) = 0 := hker 2
    simpa [map_add, map_smul, (hL.dir_spec hF).2.1, e0, e1, e2] using this
  have hc := linearIndepOn_iff.1 (hT.indep _ hmem)
    (Finsupp.single (L.flip F j 0) (r 0) + Finsupp.single (L.flip F j 1) (r 1) +
      Finsupp.single (L.flip F j 2) (r 2))
    (Submodule.add_mem _ (Submodule.add_mem _
      (Finsupp.single_mem_supported ℝ _ (by simp)) (Finsupp.single_mem_supported ℝ _ (by simp)))
      (Finsupp.single_mem_supported ℝ _ (by simp)))
    (by simpa [h3] using hr)
  have hc' := fun i : Fin 4 => DFunLike.congr_fun hc (L.flip F j i)
  intro i
  fin_cases i
  · simpa [hf.injective.eq_iff] using hc' 0
  · simpa [hf.injective.eq_iff] using hc' 1
  · simpa [hf.injective.eq_iff] using hc' 2
  · exact h3

/-- The two-dimensional cell of a triangle in a cell is that of the sites in its span. -/
theorem mem_iff_mem_span (hF : IsTwoCell S F) (hA : IsCellSet S A) (hFA : F ⊆ A) (htF : t ⊆ F)
    (hi : LinearIndepOn ℝ S.site (t : Set ι)) (ht : t.card = 3) {a : ι} :
    a ∈ F ↔ a ∈ A ∧ S.site a ∈ Submodule.span ℝ (S.site '' t) := by
  obtain ⟨h1, h2, -, hinter⟩ := hL.cells F hF
  obtain ⟨-, -, -, hker, hrank⟩ := hL.twoCell_spec hF
  have hspan : Submodule.span ℝ (S.site '' t) = Submodule.span ℝ (S.site '' F) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono
      (image_mono (Finset.coe_subset.2 htF))) (le_of_eq ?_)
    have h := finrank_span_eq_card hi.linearIndependent
    rw [← Set.image_eq_range S.site (t : Set ι)] at h
    rw [hrank, h]
    simp [ht]
  refine ⟨fun ha => ⟨hFA ha, hspan ▸ Submodule.subset_span ⟨a, ha, rfl⟩⟩, fun ⟨ha, hsp⟩ => ?_⟩
  rw [hspan, hker, LinearMap.mem_ker] at hsp
  rw [← hinter, Finset.mem_inter]
  rcases hL.eq_below_or_above hF hA hFA with rfl | rfl
  · exact ⟨ha, (h1.facetForm_nonneg h2 ha).2.1 hsp⟩
  · rw [facetForm_swap, neg_eq_zero] at hsp
    exact ⟨(h2.facetForm_nonneg h1 ha).2.1 hsp, ha⟩

/-- A triangle is in one two-dimensional cell of a cell. -/
theorem twoCell_unique {F' : Finset ι} (hF : IsTwoCell S F) (hF' : IsTwoCell S F')
    (hA : IsCellSet S A) (hFA : F ⊆ A) (hFA' : F' ⊆ A) (htF : t ⊆ F) (htF' : t ⊆ F')
    (hi : LinearIndepOn ℝ S.site (t : Set ι)) (ht : t.card = 3) : F = F' := by
  ext a
  rw [hL.mem_iff_mem_span hF hA hFA htF hi ht, hL.mem_iff_mem_span hF' hA hFA' htF' hi ht]

/-- One simplex of a cell is on a triangle of its boundary. -/
theorem eq_of_subset_twoCell (hF : IsTwoCell S F) (hA : IsCellSet S A) (hFA : F ⊆ A)
    (htF : t ⊆ F) (ht : t.card = 3) {s' : Finset ι} (hs : s ∈ L.tri A) (hs' : s' ∈ L.tri A)
    (hts : t ⊆ s) (hts' : t ⊆ s') : s = s' := by
  obtain ⟨h1, h2, -, hinter⟩ := hL.cells F hF
  obtain ⟨-, -, -, hker, -⟩ := hL.twoCell_spec hF
  have hT := hL.tri_isTriangulation A hA
  have hzero : ∀ a ∈ t, facetForm S (L.below F) (L.above F) (S.site a) = 0 := fun a ha =>
    LinearMap.mem_ker.1 (hker ▸ Submodule.subset_span ⟨a, htF ha, rfl⟩)
  obtain ⟨φ, hφt, hφ⟩ : ∃ φ : Space →ₗ[ℝ] ℝ, (∀ a ∈ t, φ (S.site a) = 0) ∧
      ∀ a ∈ A, a ∉ F → 0 < φ (S.site a) := by
    rcases hL.eq_below_or_above hF hA hFA with rfl | rfl
    · exact ⟨_, hzero, fun a ha hn => (h1.facetForm_nonneg h2 ha).1.lt_of_ne' fun h =>
        hn (hinter ▸ Finset.mem_inter.2 ⟨ha, (h1.facetForm_nonneg h2 ha).2.1 h⟩)⟩
    · exact ⟨facetForm S (L.above F) (L.below F), fun a ha => by
        rw [facetForm_swap, hzero a ha, neg_zero], fun a ha hn =>
        (h2.facetForm_nonneg h1 ha).1.lt_of_ne' fun h =>
          hn (hinter ▸ Finset.mem_inter.2 ⟨(h2.facetForm_nonneg h1 ha).2.1 h, ha⟩)⟩
  have hapex : ∀ u ∈ L.tri A, t ⊆ u → ∃ a, a ∉ t ∧ insert a t = u ∧ 0 < φ (S.site a) := by
    intro u hu htu
    obtain ⟨a, hau, hat⟩ := Finset.not_subset.1 fun h : u ⊆ t => by
      have := Finset.card_le_card h
      rw [hL.card_of_mem_tri hA hu, ht] at this
      omega
    have he : insert a t = u := Finset.eq_of_subset_of_card_le (Finset.insert_subset hau htu)
      (by rw [hL.card_of_mem_tri hA hu, Finset.card_insert_of_notMem hat, ht])
    refine ⟨a, hat, he, hφ a (hT.subset u hu hau) fun haF => ?_⟩
    have hsp : Submodule.span ℝ (S.site '' u) ≤ Submodule.span ℝ (S.site '' F) :=
      Submodule.span_mono (image_mono (Finset.coe_subset.2 (he ▸ Finset.insert_subset haF htF)))
    have := Submodule.finrank_mono hsp
    rw [hT.span_eq u hu, hA.span_eq_top, finrank_top, finrank_space,
      (hL.twoCell_spec hF).2.2.2.2] at this
    omega
  obtain ⟨a, hat, ha, hφa⟩ := hapex s hs hts
  obtain ⟨b, hbt, hb, hφb⟩ := hapex s' hs' hts'
  rw [← ha, ← hb, hT.eq_of_same_side hat hbt (ha.symm ▸ hs) (hb.symm ▸ hs') hφt hφa hφb]

/-- The triangles of the trace are the triangles in simplices. -/
theorem mem_faceTrace (hF : IsTwoCell S F) (hA : IsCellSet S A) :
    t ∈ faceTrace S.site F (L.tri A) ↔ t ⊆ F ∧ t.card = 3 ∧ ∃ s ∈ L.tri A, t ⊆ s := by
  classical
  have hT := hL.tri_isTriangulation A hA
  have hrank := (hL.twoCell_spec hF).2.2.2.2
  have hcard : ∀ {u : Finset ι}, LinearIndepOn ℝ S.site (u : Set ι) →
      Module.finrank ℝ (Submodule.span ℝ (S.site '' u)) = u.card := fun {u} hu => by
    have h := finrank_span_eq_card hu.linearIndependent
    rw [← Set.image_eq_range S.site (u : Set ι)] at h
    simpa using h
  simp only [faceTrace, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hsp⟩
    refine ⟨Finset.inter_subset_right, ?_, s, hs, Finset.inter_subset_left⟩
    have := hcard ((hT.indep s hs).mono (Finset.coe_subset.2 Finset.inter_subset_left) :
      LinearIndepOn ℝ S.site ((s ∩ F : Finset ι) : Set ι))
    rw [hsp, hrank] at this
    exact this.symm
  · rintro ⟨htF, ht, s, hs, hts⟩
    have hi : LinearIndepOn ℝ S.site ((s ∩ F : Finset ι) : Set ι) :=
      (hT.indep s hs).mono (Finset.coe_subset.2 Finset.inter_subset_left)
    have hle : Submodule.span ℝ (S.site '' (s ∩ F : Finset ι)) ≤ Submodule.span ℝ (S.site '' F) :=
      Submodule.span_mono (image_mono (Finset.coe_subset.2 Finset.inter_subset_right))
    have h := Submodule.finrank_mono hle
    rw [hcard hi, hrank] at h
    have he : t = s ∩ F := Finset.eq_of_subset_of_card_le (Finset.subset_inter hts htF) (ht ▸ h)
    refine ⟨⟨s, hs, he.symm⟩, Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (image_mono (Finset.coe_subset.2 htF))) ?_⟩
    rw [hrank, he, hcard hi, ← he, ht]

/-- Exposed triangles have exactly one carrier, a tetrahedron around them. -/
theorem carrier_spec (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) (ht : t ∈ L.stage F k) :
    ∃! u, L.IsCarrier F k t u := by
  obtain ⟨hb, -, -, -⟩ := hL.cells F hF
  obtain ⟨hFb, -, -, -, -⟩ := hL.twoCell_spec hF
  unfold Layout.IsCarrier
  cases ho : owner (L.flip F) k t with
  | some j => exact ⟨_, rfl, fun u h => h⟩
  | none =>
    have ht0 : t ∈ L.stage F 0 := by
      by_contra hn
      obtain ⟨j, -, hj⟩ := (hL.isFlipSequence hF).owner_of_notMem (Nat.zero_le k) hk hn ht
      rw [ho] at hj
      exact absurd hj (by simp)
    rw [hL.stage_zero F hF, hL.mem_faceTrace hF hb] at ht0
    obtain ⟨htF, h3, s, hs, hts⟩ := ht0
    exact ⟨_, ⟨s, hs, hts, rfl⟩, fun u ⟨s', hs', hts', hu⟩ => by
      rw [hu, hL.eq_of_subset_twoCell hF hb hFb htF h3 hs' hs hts' hts]⟩

/-- The carrier of an exposed triangle is a tetrahedron containing it. -/
theorem carrier_isTet (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) {u : Node ι}
    (hu : L.IsCarrier F k t u) : L.IsTet S u ∧ t ⊆ L.verts u := by
  rw [Layout.IsCarrier.eq_def] at hu
  cases ho : owner (L.flip F) k t with
  | none =>
    rw [ho] at hu
    obtain ⟨s, hs, hts, rfl⟩ := hu
    exact ⟨⟨(hL.cells F hF).1, hs⟩, hts⟩
  | some j =>
    rw [ho] at hu
    obtain rfl := hu
    obtain ⟨hj, hnew⟩ := owner_lt ho
    refine ⟨⟨hF, by omega⟩, ?_⟩
    simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at hnew
    rcases hnew with rfl | rfl <;> simp [Layout.verts, quadSet_eq, Finset.insert_subset_iff]

/-- Glued tetrahedra are tetrahedra containing the triangle, and differ. -/
theorem glued_spec {u u' : Node ι} (h : L.Glued S u u' t) :
    (L.IsTet S u ∧ L.IsTet S u' ∧ u ≠ u') ∧ t ⊆ L.verts u ∧ t ⊆ L.verts u' ∧ t.card = 3 := by
  cases h with
  | inner hA hs hs' hne hi h3 =>
    exact ⟨⟨⟨hA, hs⟩, ⟨hA, hs'⟩, fun h => hne (Prod.ext_iff.1 (Sum.inl.inj h)).2⟩,
      hi ▸ Finset.inter_subset_left, hi ▸ Finset.inter_subset_right, h3⟩
  | @lay F _ k _ hF hk ht hu =>
    obtain ⟨h1, h2⟩ := hL.carrier_isTet hF hk.le hu
    have h3 := hL.card_of_mem_stage hF hk.le ((hL.isFlip F hF k hk).old_subset ht)
    refine ⟨⟨h1, ⟨hF, hk⟩, ?_⟩, h2, ?_, h3⟩
    · rintro rfl
      rw [Layout.IsCarrier.eq_def] at hu
      cases ho : owner (L.flip F) k t with
      | none => simp [ho] at hu
      | some j =>
        simp only [ho, Sum.inr.injEq, Prod.mk.injEq, true_and] at hu
        have := (owner_lt ho).1
        omega
    · simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [Layout.verts, quadSet_eq, Finset.insert_subset_iff]
  | @cap F _ s _ hF ht hu hs hts =>
    obtain ⟨h1, h2⟩ := hL.carrier_isTet hF le_rfl hu
    refine ⟨⟨h1, ⟨(hL.cells F hF).2.1, hs⟩, ?_⟩, h2, hts, hL.card_of_mem_stage hF le_rfl ht⟩
    rintro rfl
    rw [Layout.IsCarrier.eq_def] at hu
    cases ho : owner (L.flip F) (L.len F) t with
    | none =>
      simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hu
      obtain ⟨_, _, _, hu, -⟩ := hu
      exact (hL.cells F hF).2.2.1 hu.symm
    | some j => simp [ho] at hu

/-- An exposed triangle is covered by one tetrahedron: a later flat one or the one capping it. -/
theorem existsUnique_cover (hF : IsTwoCell S F) {i : ℕ} (hi : i ≤ L.len F)
    (ht : t ∈ L.stage F i) :
    ∃! u', (∃ k, k < L.len F ∧ t ∈ oldPair (L.flip F k) ∧
        owner (L.flip F) k t = owner (L.flip F) i t ∧ u' = Sum.inr (F, k)) ∨
      (t ∈ L.stage F (L.len F) ∧ owner (L.flip F) (L.len F) t = owner (L.flip F) i t ∧
        ∃ s ∈ L.tri (L.above F), t ⊆ s ∧ u' = Sum.inl (L.above F, s)) := by
  obtain ⟨-, ha, -, -⟩ := hL.cells F hF
  obtain ⟨-, hFa, -, -, -⟩ := hL.twoCell_spec hF
  have hs := hL.isFlipSequence hF
  have hexcl : ∀ {k k'}, k < k' → k' ≤ L.len F → t ∈ oldPair (L.flip F k) → t ∈ L.stage F k' →
      owner (L.flip F) k' t ≠ owner (L.flip F) k t := fun h1 h2 h3 h4 => hs.owner_ne h1 h2 h3 h4
  have hold : ∀ {k}, k < L.len F → t ∈ oldPair (L.flip F k) → t ∈ L.stage F k := fun hk h =>
    (hL.isFlip F hF _ hk).old_subset h
  rcases hs.fate hi ht with ⟨k, -, hk, hkt, hko⟩ | ⟨hn, hno⟩
  · refine ⟨_, Or.inl ⟨k, hk, hkt, hko, rfl⟩, ?_⟩
    rintro u' (⟨k', hk', hkt', hko', rfl⟩ | ⟨hn, hno, -⟩)
    · rcases lt_trichotomy k k' with hlt | rfl | hlt
      · exact absurd (hko'.trans hko.symm) (hexcl hlt hk'.le hkt (hold hk' hkt'))
      · rfl
      · exact absurd (hko.trans hko'.symm) (hexcl hlt hk.le hkt' (hold hk hkt))
    · exact absurd (hno.trans hko.symm) (hexcl hk le_rfl hkt hn)
  · have hn' := hn
    rw [hL.stage_len F hF, hL.mem_faceTrace hF ha] at hn'
    obtain ⟨htF, h3, s, hs', hts⟩ := hn'
    refine ⟨_, Or.inr ⟨hn, hno, s, hs', hts, rfl⟩, ?_⟩
    rintro u' (⟨k, hk, hkt, hko, rfl⟩ | ⟨-, -, s', hs'', hts', rfl⟩)
    · exact absurd (hno.trans hko.symm) (hexcl hk le_rfl hkt hn)
    · rw [hL.eq_of_subset_twoCell hF ha hFa htF h3 hs'' hs' hts' hts]

/-- A triangle of a simplex either has a simplex on its other side or lies in a two-dimensional
cell on the boundary, and not both. -/
theorem exists_twoCell_of_no_neighbour (hA : IsCellSet S A) (hs : s ∈ L.tri A) (hts : t ⊆ s)
    (ht : t.card = 3) :
    ((∃! s', s' ∈ L.tri A ∧ s' ≠ s ∧ s ∩ s' = t) ∧ ∀ F, IsTwoCell S F → F ⊆ A → ¬ t ⊆ F) ∨
      ((∀ s' ∈ L.tri A, s' ≠ s → s ∩ s' ≠ t) ∧ ∃ F, IsTwoCell S F ∧ F ⊆ A ∧ t ⊆ F) := by
  have hT := hL.tri_isTriangulation A hA
  have hbd : ∀ F, IsTwoCell S F → F ⊆ A → t ⊆ F → ∀ s' ∈ L.tri A, t ⊆ s' → s' = s :=
    fun F hF hFA htF s' hs' hts' => hL.eq_of_subset_twoCell hF hA hFA htF ht hs' hs hts' hts
  obtain ⟨a, has, hat⟩ := Finset.not_subset.1 fun h : s ⊆ t => by
    have := Finset.card_le_card h
    rw [hL.card_of_mem_tri hA hs, ht] at this
    omega
  have hsa : insert a t = s := Finset.eq_of_subset_of_card_le (Finset.insert_subset has hts)
    (by rw [hL.card_of_mem_tri hA hs, Finset.card_insert_of_notMem hat, ht])
  obtain ⟨φ, hφa, hφt⟩ : ∃ φ : Space →ₗ[ℝ] ℝ, φ (S.site a) = 1 ∧
      ∀ b ∈ t, φ (S.site b) = 0 := by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Module.Basis.span (hT.indep s hs).linearIndependent).constr ℝ
        fun b : (s : Set ι) => if (b : ι) = a then (1 : ℝ) else 0)
    have hval : ∀ b (hb : b ∈ s), φ (S.site b) = if b = a then 1 else 0 := fun b hb => by
      have := LinearMap.congr_fun hφ
        (Module.Basis.span (hT.indep s hs).linearIndependent ⟨b, hb⟩)
      rw [Module.Basis.constr_basis] at this
      simpa [Module.Basis.span_apply] using this
    exact ⟨φ, by rw [hval a has, if_pos rfl],
      fun b hb => by rw [hval b (hts hb), if_neg fun h => hat (by rwa [h] at hb)]⟩
  have hpos : 0 < φ (S.site a) := by rw [hφa]; exact one_pos
  by_cases hneg : ∃ g ∈ A, φ (S.site g) < 0
  · obtain ⟨g, hg, hφg⟩ := hneg
    obtain ⟨b, hbt, hφb, hb⟩ :=
      hT.exists_neighbour hat (hsa.symm ▸ hs) hφt hg hφg
    have hne : insert b t ≠ s := fun h => by
      have : b ∈ insert a t := hsa.symm ▸ h ▸ Finset.mem_insert_self b t
      rcases Finset.mem_insert.1 this with rfl | h'
      · linarith
      · exact hbt h'
    have hinter : ∀ s' ∈ L.tri A, s' ≠ s → t ⊆ s' → s ∩ s' = t := fun s' hs' hne' hts' => by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter hts hts') ?_).symm
      by_contra! hc
      rw [ht] at hc
      have h4 : (s ∩ s') = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hL.card_of_mem_tri hA hs]; omega)
      exact hne' (hT.eq_of_subset hs hs' (h4 ▸ Finset.inter_subset_right)).symm
    refine Or.inl ⟨⟨_, ⟨hb, hne, hinter _ hb hne (Finset.subset_insert b t)⟩, ?_⟩,
      fun F hF hFA htF => hne (hbd F hF hFA htF _ hb (Finset.subset_insert b t))⟩
    rintro s' ⟨hs', hne', hi⟩
    obtain ⟨c, hcs, hct⟩ := Finset.not_subset.1 fun h : s' ⊆ t => by
      have := Finset.card_le_card h
      rw [hL.card_of_mem_tri hA hs', ht] at this
      omega
    have hsc : insert c t = s' := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hcs (hi ▸ Finset.inter_subset_right))
      (by rw [hL.card_of_mem_tri hA hs', Finset.card_insert_of_notMem hct, ht])
    have hφc : φ (S.site c) < 0 := by
      rcases lt_trichotomy (φ (S.site c)) 0 with h | h | h
      · exact h
      · -- a fourth vertex on the plane of the triangle contradicts independence
        exfalso
        have hle : Submodule.span ℝ (S.site '' s') ≤ LinearMap.ker φ := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          rcases Finset.mem_insert.1 (hsc.symm ▸ hx : x ∈ insert c t) with rfl | hx'
          · exact h
          · exact hφt x hx'
        rw [hT.span_eq s' hs', hA.span_eq_top, top_le_iff] at hle
        exact hpos.ne' (LinearMap.mem_ker.1 (hle.symm ▸ Submodule.mem_top))
      · exact absurd (by rw [← hsc, ← hT.eq_of_same_side hat hct (hsa.symm ▸ hs) (hsc.symm ▸ hs')
          hφt hpos h, hsa]) hne'
    rw [← hsc, hT.eq_of_same_side (φ := -φ) hct hbt (hsc.symm ▸ hs') hb
      (fun i hi => by simp [hφt i hi]) (by simpa using hφc) (by simpa using hφb)]
  · push Not at hneg
    obtain ⟨B, hB, hBne, htB⟩ := exists_twoCell hL.null hA
      (fun h => by simp [h] at hpos) hneg (hts.trans (hT.subset s hs)) ht.ge hφt
    have hF : IsTwoCell S (A ∩ B) := ⟨A, B, hA, hB, hBne.symm, rfl,
      ht.symm.le.trans (Finset.card_le_card htB)⟩
    exact Or.inr ⟨fun s' hs' hne hi => hne
      (hbd _ hF Finset.inter_subset_left htB s' hs' (hi ▸ Finset.inter_subset_right)),
      _, hF, Finset.inter_subset_left, htB⟩

/-- **Each side of each tetrahedron has exactly one mate.** -/
theorem existsUnique_mate {u : Node ι} (hu : L.IsTet S u) (htu : t ⊆ L.verts u)
    (ht : t.card = 3) : ∃! u', L.Mate S u u' t := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · obtain ⟨hA, hs⟩ := hu
    have hts : t ⊆ s := htu
    have hi : LinearIndepOn ℝ S.site (t : Set ι) :=
      ((hL.tri_isTriangulation A hA).indep s hs).mono (Finset.coe_subset.2 hts)
    rcases hL.exists_twoCell_of_no_neighbour hA hs hts ht with
      ⟨⟨s', ⟨hs', hne, hst⟩, huniq⟩, hnoF⟩ | ⟨hno, F, hF, hFA, htF⟩
    · refine ⟨_, Or.inl (.inner hA hs hs' hne.symm hst ht), ?_⟩
      rintro u' (h | h)
      · generalize hG : (Sum.inl (A, s) : Node ι) = g at h
        cases h with
        | inner _ _ h2 h3 h4 _ =>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
          rw [huniq _ ⟨h2, h3.symm, h4⟩]
        | @lay F _ k _ hF hk hkt hc =>
          subst hG
          rw [Layout.IsCarrier.eq_def] at hc
          cases ho : owner (L.flip F) k t with
          | none =>
            simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hc
            obtain ⟨_, _, _, rfl, -⟩ := hc
            exact (hnoF F hF (hL.twoCell_spec hF).1 ((hL.isTriangulation F hF k hk.le).subset _
              ((hL.isFlip F hF k hk).old_subset hkt))).elim
          | some j => simp [ho] at hc
        | @cap F _ s₁ _ hF hst' hc h1 h2 =>
          subst hG
          rw [Layout.IsCarrier.eq_def] at hc
          cases ho : owner (L.flip F) (L.len F) t with
          | none =>
            simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hc
            obtain ⟨_, _, _, rfl, -⟩ := hc
            exact (hnoF F hF (hL.twoCell_spec hF).1
              ((hL.isTriangulation F hF _ le_rfl).subset _ hst')).elim
          | some j => simp [ho] at hc
      · generalize hG : (Sum.inl (A, s) : Node ι) = g at h
        cases h with
        | inner _ h1 _ h3 h4 _ =>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
          rw [huniq _ ⟨h1, h3, (Finset.inter_comm _ _).trans h4⟩]
        | lay => simp at hG
        | @cap F _ s₁ _ hF hst' hc h1 h2 =>
          obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
          exact (hnoF F hF (hL.twoCell_spec hF).2.1
            ((hL.isTriangulation F hF _ le_rfl).subset _ hst')).elim
    · -- the gluings of a boundary triangle are at its two-dimensional cell
      have hone : ∀ F', IsTwoCell S F' → F' ⊆ A → t ⊆ F' → F' = F := fun F' hF' hA' ht' =>
        hL.twoCell_unique hF' hF hA hA' hFA ht' htF hi ht
      obtain ⟨hb, hab, hba, -⟩ := hL.cells F hF
      rcases hL.eq_below_or_above hF hA hFA with rfl | rfl
      · have ht0 : t ∈ L.stage F 0 := by
          rw [hL.stage_zero F hF, hL.mem_faceTrace hF hA]
          exact ⟨htF, ht, s, hs, hts⟩
        have hown0 : owner (L.flip F) 0 t = none := rfl
        have hcar : ∀ {k}, owner (L.flip F) k t = none →
            L.IsCarrier F k t (Sum.inl (L.below F, s)) := fun {k} ho => by
          rw [Layout.IsCarrier.eq_def, ho]
          exact ⟨s, hs, hts, rfl⟩
        obtain ⟨u', hu', huniq⟩ := hL.existsUnique_cover hF (Nat.zero_le _) ht0
        refine ⟨u', ?_, ?_⟩
        · rcases hu' with ⟨k, hk, hkt, hko, rfl⟩ | ⟨hn, hno', s', hs', hts', rfl⟩
          · exact Or.inl (.lay hF hk hkt (hcar hko))
          · exact Or.inl (.cap hF hn (hcar hno') hs' hts')
        · rintro v (h | h)
          · refine huniq v ?_
            generalize hG : (Sum.inl (L.below F, s) : Node ι) = g at h
            cases h with
            | inner _ _ h2 h3 h4 _ =>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
              exact absurd h4 (hno _ h2 h3.symm)
            | @lay F' _ k _ hF' hk hkt hc =>
              subst hG
              rw [Layout.IsCarrier.eq_def] at hc
              cases ho : owner (L.flip F') k t with
              | none =>
                simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hc
                obtain ⟨_, _, _, he, -⟩ := hc
                obtain rfl := hone F' hF' (he.symm ▸ (hL.twoCell_spec hF').1)
                  ((hL.isTriangulation F' hF' k hk.le).subset _
                    ((hL.isFlip F' hF' k hk).old_subset hkt))
                exact Or.inl ⟨k, hk, hkt, ho, rfl⟩
              | some j => simp [ho] at hc
            | @cap F' _ s' _ hF' hn hc h1 h2 =>
              subst hG
              rw [Layout.IsCarrier.eq_def] at hc
              cases ho : owner (L.flip F') (L.len F') t with
              | none =>
                simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hc
                obtain ⟨_, _, _, he, -⟩ := hc
                obtain rfl := hone F' hF' (he.symm ▸ (hL.twoCell_spec hF').1)
                  ((hL.isTriangulation F' hF' _ le_rfl).subset _ hn)
                exact Or.inr ⟨hn, ho, s', h1, h2, rfl⟩
              | some j => simp [ho] at hc
          · exfalso
            generalize hG : (Sum.inl (L.below F, s) : Node ι) = g at h
            cases h with
            | inner _ h1 _ h3 h4 _ =>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
              exact hno _ h1 h3 ((Finset.inter_comm _ _).trans h4)
            | lay => simp at hG
            | @cap F' _ s' _ hF' hn hc h1 h2 =>
              obtain ⟨he, -⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
              obtain rfl := hone F' hF' (he.trans_ge (hL.twoCell_spec hF').2.1)
                ((hL.isTriangulation F' hF' _ le_rfl).subset _ hn)
              exact hba he
      · have hn : t ∈ L.stage F (L.len F) := by
          rw [hL.stage_len F hF, hL.mem_faceTrace hF hA]
          exact ⟨htF, ht, s, hs, hts⟩
        obtain ⟨u', hu', huniq⟩ := hL.carrier_spec hF le_rfl hn
        refine ⟨u', Or.inr (.cap hF hn hu' hs hts), ?_⟩
        rintro v (h | h)
        · exfalso
          generalize hG : (Sum.inl (L.above F, s) : Node ι) = g at h
          cases h with
          | inner _ _ h2 h3 h4 _ =>
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
            exact hno _ h2 h3.symm h4
          | @lay F' _ k _ hF' hk hkt hc =>
            subst hG
            rw [Layout.IsCarrier.eq_def] at hc
            cases ho : owner (L.flip F') k t with
            | none =>
              simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hc
              obtain ⟨_, _, _, he, -⟩ := hc
              obtain rfl := hone F' hF' (he.symm ▸ (hL.twoCell_spec hF').1)
                ((hL.isTriangulation F' hF' k hk.le).subset _
                  ((hL.isFlip F' hF' k hk).old_subset hkt))
              exact hba he.symm
            | some j => simp [ho] at hc
          | @cap F' _ s' _ hF' hn' hc h1 h2 =>
            subst hG
            rw [Layout.IsCarrier.eq_def] at hc
            cases ho : owner (L.flip F') (L.len F') t with
            | none =>
              simp only [ho, Sum.inl.injEq, Prod.mk.injEq] at hc
              obtain ⟨_, _, _, he, -⟩ := hc
              obtain rfl := hone F' hF' (he.symm ▸ (hL.twoCell_spec hF').1)
                ((hL.isTriangulation F' hF' _ le_rfl).subset _ hn')
              exact hba he.symm
            | some j => simp [ho] at hc
        · generalize hG : (Sum.inl (L.above F, s) : Node ι) = g at h
          cases h with
          | inner _ h1 _ h3 h4 _ =>
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
            exact absurd ((Finset.inter_comm _ _).trans h4) (hno _ h1 h3)
          | lay => simp at hG
          | @cap F' _ s' _ hF' hn' hc h1 h2 =>
            obtain ⟨he, -⟩ := Prod.ext_iff.1 (Sum.inl.inj hG)
            obtain rfl := hone F' hF' (he.trans_ge (hL.twoCell_spec hF').2.1)
              ((hL.isTriangulation F' hF' _ le_rfl).subset _ hn')
            exact huniq v hc
  · obtain ⟨hF, hj⟩ := hu
    have hsq := hL.isFlipSequence hF
    have hmem : t ∈ oldPair (L.flip F j) ∨ t ∈ newPair (L.flip F j) := by
      have hq := quadSet_eq (L.flip F j)
      have hinj := (hL.isFlip F hF j hj).injective
      obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 fun h : quadSet (L.flip F j) ⊆ t => by
        have := Finset.card_le_card h
        rw [quadSet, Finset.card_image_of_injective _ hinj, ht, Finset.card_univ,
          Fintype.card_fin] at this
        omega
      have he : t = (quadSet (L.flip F j)).erase x := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.2 ⟨htu, hxt⟩) (by
          rw [Finset.card_erase_of_mem hx, quadSet, Finset.card_image_of_injective _ hinj, ht,
            Finset.card_univ, Fintype.card_fin])
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      fin_cases i <;> simp only [oldPair, newPair, Finset.mem_insert, Finset.mem_singleton]
      all_goals rw [he, quadSet]
      · refine Or.inr (Or.inr ?_)
        ext a
        simp [Fin.exists_fin_succ]
        grind [hinj.eq_iff]
      · refine Or.inl (Or.inr ?_)
        ext a
        simp [Fin.exists_fin_succ]
        grind [hinj.eq_iff]
      · refine Or.inr (Or.inl ?_)
        ext a
        simp [Fin.exists_fin_succ]
        grind [hinj.eq_iff]
      · refine Or.inl (Or.inl ?_)
        ext a
        simp [Fin.exists_fin_succ]
        grind [hinj.eq_iff]
    rcases hmem with hold | hnew
    · obtain ⟨u', hu', huniq⟩ :=
        hL.carrier_spec hF hj.le ((hL.isFlip F hF j hj).old_subset hold)
      refine ⟨u', Or.inr (.lay hF hj hold hu'), ?_⟩
      rintro v (h | h)
      · exfalso
        generalize hG : (Sum.inr (F, j) : Node ι) = g at h
        cases h with
        | inner => simp at hG
        | @lay F' _ k _ hF' hk hkt hc =>
          subst hG
          rw [Layout.IsCarrier.eq_def] at hc
          cases ho : owner (L.flip F') k t with
          | none => simp [ho] at hc
          | some i =>
            simp only [ho, Sum.inr.injEq, Prod.mk.injEq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            exact (hsq.mem_newPair hj (owner_lt ho).2).2 ((hL.isFlip _ hF j hj).old_subset hold)
        | @cap F' _ s' _ hF' hn hc h1 h2 =>
          subst hG
          rw [Layout.IsCarrier.eq_def] at hc
          cases ho : owner (L.flip F') (L.len F') t with
          | none => simp [ho] at hc
          | some i =>
            simp only [ho, Sum.inr.injEq, Prod.mk.injEq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            exact (hsq.mem_newPair hj (owner_lt ho).2).2 ((hL.isFlip _ hF j hj).old_subset hold)
      · generalize hG : (Sum.inr (F, j) : Node ι) = g at h
        cases h with
        | inner => simp at hG
        | @lay F' _ k _ hF' hk hkt hc =>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr.inj hG)
          exact huniq v hc
        | cap => simp at hG
    · obtain ⟨hmem1, hmem0⟩ := hsq.mem_newPair hj hnew
      have hown : owner (L.flip F) (j + 1) t = some j := if_pos hnew
      have hcar : ∀ {k}, owner (L.flip F) k t = some j → L.IsCarrier F k t (Sum.inr (F, j)) :=
        fun {k} ho => by rw [Layout.IsCarrier.eq_def, ho]
      obtain ⟨u', hu', huniq⟩ := hL.existsUnique_cover hF hj hmem1
      refine ⟨u', ?_, ?_⟩
      · rcases hu' with ⟨k, hk, hkt, hko, rfl⟩ | ⟨hn, hno', s', hs', hts', rfl⟩
        · exact Or.inl (.lay hF hk hkt (hcar (hko.trans hown)))
        · exact Or.inl (.cap hF hn (hcar (hno'.trans hown)) hs' hts')
      · rintro v (h | h)
        · refine huniq v ?_
          generalize hG : (Sum.inr (F, j) : Node ι) = g at h
          cases h with
          | inner => simp at hG
          | @lay F' _ k _ hF' hk hkt hc =>
            subst hG
            rw [Layout.IsCarrier.eq_def] at hc
            cases ho : owner (L.flip F') k t with
            | none => simp [ho] at hc
            | some i =>
              simp only [ho, Sum.inr.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              exact Or.inl ⟨k, hk, hkt, ho.trans hown.symm, rfl⟩
          | @cap F' _ s' _ hF' hn hc h1 h2 =>
            subst hG
            rw [Layout.IsCarrier.eq_def] at hc
            cases ho : owner (L.flip F') (L.len F') t with
            | none => simp [ho] at hc
            | some i =>
              simp only [ho, Sum.inr.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              exact Or.inr ⟨hn, ho.trans hown.symm, s', h1, h2, rfl⟩
        · exfalso
          generalize hG : (Sum.inr (F, j) : Node ι) = g at h
          cases h with
          | inner => simp at hG
          | @lay F' _ k _ hF' hk hkt hc =>
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr.inj hG)
            exact hmem0 ((hL.isFlip _ hF _ hj).old_subset hkt)
          | cap => simp at hG

end IsLayout

end SpineCalculus.Filling
