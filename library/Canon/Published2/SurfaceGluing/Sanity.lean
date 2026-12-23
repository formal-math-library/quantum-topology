/-
Tests for surfaces glued from pieces.
-/
import Canon.Published2.SurfaceGluing
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.TriangleDiffeomorph
import Canon.Surface.EdgeGluing.Sanity
import Canon.Surface.IdealTriangulation.Smooth.Sanity

/-!
# Tests for surfaces glued from pieces

* With one piece and one pair of edges, or with two pieces and an edge of each, the notion is the
  gluing of two boundary edges of a surface, `Surface.IsEdgeGluing` (`isGluing_one_iff`,
  `isGluing_two_iff`). A surface can be glued along one pair of edges after another
  (`isGluing_comp`).
* The arcs along which the surface is cut into the pieces are disjoint (`disjoint_cut`).
* Two half-planes are glued to a plane if their orientations agree, and only then
  (`isGluing_halfPlanes_iff`).
* A surface with a smooth ideal triangulation is glued from ideal triangles along its interior edges
  (`exists_isGluing_triangles`).
-/

namespace Published2.SurfaceGluing.Sanity

universe u

open scoped Manifold ContDiff
open Set

section General

variable {ι κ : Type*} {P : ι → Type u} [∀ i, TopologicalSpace (P i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {oP : ∀ i, Manifold.Orientation (𝓡∂ 2) (P i)} {o : Manifold.Orientation I S}
  {a b : κ → Set (Σ i, P i)} {pr : (Σ i, P i) → S}

omit [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)] in
/-- Two boundary edges of the pieces with a common point are equal. -/
theorem edge_eq_of_mem {c d : Set (Σ i, P i)}
    (hc : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
      c = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x)
    (hd : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
      d = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x)
    {z : Σ i, P i} (hzc : z ∈ c) (hzd : z ∈ d) : c = d := by
  obtain ⟨i, x, -, rfl⟩ := hc
  obtain ⟨j, y, -, rfl⟩ := hd
  obtain ⟨z, hz, rfl⟩ := hzc
  obtain ⟨z', hz', h⟩ := hzd
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- Every glued edge is a boundary edge of a piece. -/
theorem exists_eq_edge (h : IsGluing oP o a b pr) (p : κ ⊕ κ) : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
    Sum.elim a b p = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x :=
  p.rec h.left_edge h.right_edge

/-- Two glued edges with a common point are one and the same edge of one and the same pair. -/
theorem eq_of_mem_edge (h : IsGluing oP o a b pr) {p q : κ ⊕ κ} {z : Σ i, P i}
    (hp : z ∈ Sum.elim a b p) (hq : z ∈ Sum.elim a b q) : p = q :=
  h.injective (edge_eq_of_mem (exists_eq_edge h p) (exists_eq_edge h q) hp hq)

/-- The projection is injective on every glued edge. -/
theorem injOn_edge (h : IsGluing oP o a b pr) (p : κ ⊕ κ) : InjOn pr (Sum.elim a b p) := by
  intro x hx y hy hxy
  rcases h.eq_or_mem x y hxy with h' | ⟨k, h' | h'⟩
  · exact h'
  · exact absurd ((eq_of_mem_edge h (q := .inl k) hx h'.1).symm.trans
      (eq_of_mem_edge h (q := .inr k) hy h'.2)) Sum.inl_ne_inr
  · exact absurd ((eq_of_mem_edge h (q := .inl k) hy h'.2).symm.trans
      (eq_of_mem_edge h (q := .inr k) hx h'.1)) Sum.inl_ne_inr

/-- A point of a glued edge is identified with exactly one other point, which lies on the other edge
of the pair. -/
theorem preimage_eq_pair (h : IsGluing oP o a b pr) {k : κ} {x : Σ i, P i} (hx : x ∈ a k) :
    ∃ y ∈ b k, y ≠ x ∧ pr ⁻¹' {pr x} = {x, y} := by
  obtain ⟨y, hy, hyx⟩ := (h.image_eq k).subset (mem_image_of_mem pr hx)
  refine ⟨y, hy, ?_, ?_⟩
  · rintro rfl
    exact absurd (eq_of_mem_edge h (p := .inl k) (q := .inr k) hx hy) Sum.inl_ne_inr
  · ext z
    constructor
    · intro hz
      rcases h.eq_or_mem z x hz with h' | ⟨l, h' | h'⟩
      · exact Or.inl h'
      · exact absurd (eq_of_mem_edge h (p := .inl k) (q := .inr l) hx h'.2) Sum.inl_ne_inr
      · obtain rfl : k = l := Sum.inl_injective (eq_of_mem_edge h (q := .inl l) hx h'.2)
        exact Or.inr (injOn_edge h (.inr k) h'.1 hy (hz.trans hyx.symm))
    · rintro (rfl | rfl)
      · rfl
      · exact hyx

/-- A point on no glued edge is identified with no other point. -/
theorem preimage_eq_singleton (h : IsGluing oP o a b pr) {x : Σ i, P i}
    (hx : ∀ k, x ∉ a k ∧ x ∉ b k) : pr ⁻¹' {pr x} = {x} := by
  ext y
  refine ⟨fun hy => ?_, fun hy => congrArg pr hy⟩
  rcases h.eq_or_mem y x hy with h' | ⟨k, h' | h'⟩
  · exact h'
  · exact absurd h'.2 (hx k).2
  · exact absurd h'.2 (hx k).1

/-- The arcs along which the surface is cut into the pieces are disjoint. -/
theorem disjoint_cut (h : IsGluing oP o a b pr) {k l : κ} (hkl : k ≠ l) :
    Disjoint (pr '' a k) (pr '' a l) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain ⟨z, hz, -, hp⟩ := preimage_eq_pair h hx
  rcases hp.subset hyx with rfl | rfl
  · exact hkl (Sum.inl_injective (eq_of_mem_edge h (p := .inl k) (q := .inl l) hx hy))
  · exact absurd (eq_of_mem_edge h (p := .inl l) (q := .inr k) hy hz) Sum.inl_ne_inr

/-- Finitely many pairs of edges are glued. -/
theorem finite_pairs (h : IsGluing oP o a b pr) : Finite κ := by
  have := h.finite_pieces
  have hf : (⋃ i, (Sigma.mk i '' ·) '' (connectedComponentIn ((𝓡∂ 2).boundary (P i)) ''
      (𝓡∂ 2).boundary (P i))).Finite :=
    finite_iUnion fun i =>
      (Surface.PuncturedBorderedSanity.finite_boundaryEdges_of_isPuncturedBordered
        (h.isPuncturedBordered i)).image _
  have hr : (range a).Finite := hf.subset <| by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, x, hx, hk⟩ := h.left_edge k
    exact mem_iUnion.2 ⟨i, _, ⟨x, hx, rfl⟩, hk.symm⟩
  have := hr.to_subtype
  exact .of_injective_finite_range (f := a) (h.injective.comp Sum.inl_injective)

/-- A surface glued from finitely many pieces has finitely many connected components. -/
theorem finite_connectedComponents (h : IsGluing oP o a b pr) :
    (range (connectedComponent : S → Set S)).Finite := by
  have := h.finite_pieces
  refine (finite_iUnion fun i =>
    (Surface.PuncturedBorderedSanity.finite_connectedComponents_of_isPuncturedBordered
      (h.isPuncturedBordered i)).image fun C =>
        ⋃ x ∈ C, connectedComponent (pr ⟨i, x⟩)).subset ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨⟨i, x⟩, rfl⟩ := h.isQuotientMap.surjective s
  refine mem_iUnion.2 ⟨i, _, ⟨x, rfl⟩, ?_⟩
  refine Subset.antisymm (iUnion₂_subset fun y hy => ?_)
    (subset_iUnion₂_of_subset x mem_connectedComponent subset_rfl)
  have hm := (h.contMDiff i).continuous.mapsTo_connectedComponent x hy
  exact (connectedComponent_eq hm).ge

/-- **Gluing one pair after another.** Let `S` be glued from the pieces, and let `c` and `d` be
edges of the pieces that have not been glued.  If two edges of `S`, the images of `c` and `d`, are
glued to each other, then the result is the gluing of the pieces along all the pairs. -/
theorem isGluing_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H' S'] [IsManifold I' ∞ S'] {o' : Manifold.Orientation I' S'} {pr' : S → S'}
    (h : IsGluing oP o a b pr) {c d : Set (Σ i, P i)}
    (hc : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
      c = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x)
    (hd : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
      d = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x)
    (hc' : c ∉ range (Sum.elim a b)) (hd' : d ∉ range (Sum.elim a b))
    (h' : Surface.IsEdgeGluing o o' (pr '' c) (pr '' d) pr') :
    IsGluing oP o' (fun k : Option κ => k.elim c a) (fun k => k.elim d b) (pr' ∘ pr) := by
  obtain ⟨-, -, hne, hs, ho, hq, him, -, -, hfib, -⟩ := h'
  have key {e : Set (Σ i, P i)} (he : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
      e = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x)
      (he' : e ∉ range (Sum.elim a b)) {x : Σ i, P i} (hx : pr x ∈ pr '' e) : x ∈ e := by
    obtain ⟨y, hy, hyx⟩ := hx
    have hp := preimage_eq_singleton h (x := y) fun k =>
      ⟨fun hk => he' ⟨.inl k, edge_eq_of_mem (h.left_edge k) he hk hy⟩,
        fun hk => he' ⟨.inr k, edge_eq_of_mem (h.right_edge k) he hk hy⟩⟩
    rwa [show x = y from hp.subset hyx.symm]
  refine ⟨h.finite_pieces, h.isPuncturedBordered, ?_, ?_, ?_, fun i => hs.comp (h.contMDiff i),
    fun i x => (ho _).comp (h.preserves i x) (hs.mdifferentiable (by simp) _)
      ((h.contMDiff i).mdifferentiable (by simp) _), hq.comp h.isQuotientMap, ?_, ?_⟩
  · rintro (_ | k)
    exacts [hc, h.left_edge k]
  · rintro (_ | k)
    exacts [hd, h.right_edge k]
  · rintro ((_ | k) | (_ | k)) ((_ | l) | (_ | l)) hkl
    · rfl
    · exact absurd ⟨.inl l, hkl.symm⟩ hc'
    · exact absurd (congrArg (pr '' ·) hkl) hne
    · exact absurd ⟨.inr l, hkl.symm⟩ hc'
    · exact absurd ⟨.inl k, hkl⟩ hc'
    · rw [Sum.inl_injective (h.injective (a₁ := .inl k) (a₂ := .inl l) hkl)]
    · exact absurd ⟨.inl k, hkl⟩ hd'
    · exact absurd (h.injective (a₁ := .inl k) (a₂ := .inr l) hkl) Sum.inl_ne_inr
    · exact absurd (congrArg (pr '' ·) hkl.symm) hne
    · exact absurd ⟨.inl l, hkl.symm⟩ hd'
    · rfl
    · exact absurd ⟨.inr l, hkl.symm⟩ hd'
    · exact absurd ⟨.inr k, hkl⟩ hc'
    · exact absurd (h.injective (a₁ := .inr k) (a₂ := .inl l) hkl) Sum.inr_ne_inl
    · exact absurd ⟨.inr k, hkl⟩ hd'
    · rw [Sum.inr_injective (h.injective (a₁ := .inr k) (a₂ := .inr l) hkl)]
  · rintro (_ | k)
    · rw [image_comp, image_comp]
      exact him
    · rw [image_comp, image_comp]
      exact congrArg (pr' '' ·) (h.image_eq k)
  · intro x y hxy
    rcases hfib _ _ hxy with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases h.eq_or_mem x y h' with h' | ⟨k, h'⟩
      exacts [Or.inl h', Or.inr ⟨some k, h'⟩]
    · exact Or.inr ⟨none, Or.inl ⟨key hc hc' h₁, key hd hd' h₂⟩⟩
    · exact Or.inr ⟨none, Or.inr ⟨key hd hd' h₁, key hc hc' h₂⟩⟩

end General

section One

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **One piece and one pair of edges.** The gluing of two boundary edges of one surface to each
other is the official notion `Surface.IsEdgeGluing`. -/
theorem isGluing_one_iff (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (o : Manifold.Orientation I S)
    (a b : Set S₀) (pr : S₀ → S) :
    IsGluing (ι := Unit) (κ := Unit) (P := fun _ => S₀) (fun _ => o₀) o
        (fun _ => Sigma.mk () '' a) (fun _ => Sigma.mk () '' b) (fun x => pr x.2) ↔
      Surface.IsEdgeGluing o₀ o a b pr := by
  have hi : Function.Injective (Sigma.mk (β := fun _ : Unit => S₀) ()) := sigma_mk_injective
  have him (c : Set S₀) : (fun x : Σ _ : Unit, S₀ => pr x.2) '' (Sigma.mk () '' c) = pr '' c := by
    rw [image_image]
  have hmem (x : S₀) (c : Set S₀) :
      (⟨(), x⟩ : Σ _ : Unit, S₀) ∈ Sigma.mk (β := fun _ => S₀) () '' c ↔ x ∈ c := hi.mem_set_image
  rw [Surface.EdgeGluingSanity.isEdgeGluing_iff_forall_eq_or_mem]
  constructor
  · intro h
    refine ⟨h.isPuncturedBordered (), ?_, ?_, fun hab => ?_, h.contMDiff (), h.preserves (), ?_,
      ?_, fun x y hxy => ?_⟩
    · obtain ⟨⟨⟩, x, hx, hax⟩ := h.left_edge ()
      exact ⟨x, hx, hi.image_injective hax⟩
    · obtain ⟨⟨⟩, x, hx, hax⟩ := h.right_edge ()
      exact ⟨x, hx, hi.image_injective hax⟩
    · exact Sum.inl_ne_inr (h.injective (a₁ := Sum.inl ()) (a₂ := Sum.inr ()) (by simp [hab]))
    · exact h.isQuotientMap.comp (isOpenMap_sigmaMk.isQuotientMap
        continuous_sigmaMk fun ⟨(), x⟩ => ⟨x, rfl⟩)
    · rw [← him, ← him]
      exact h.image_eq ()
    · rcases h.eq_or_mem ⟨(), x⟩ ⟨(), y⟩ hxy with h' | ⟨_, h'⟩
      · exact Or.inl (hi h')
      · rw [hmem, hmem, hmem, hmem] at h'
        exact Or.inr h'
  · rintro ⟨hpb, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne, hs, ho, hq, him', hfib⟩
    refine ⟨inferInstance, fun _ => hpb, fun _ => ⟨(), x, hx, rfl⟩, fun _ => ⟨(), y, hy, rfl⟩, ?_,
      fun _ => hs, fun _ => ho, ?_, fun _ => ?_, ?_⟩
    · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h'
      · rfl
      · exact absurd (hi.image_injective h') hne
      · exact absurd (hi.image_injective h').symm hne
      · rfl
    · exact .of_comp (f := Sigma.mk ()) continuous_sigmaMk
        (continuous_sigma fun _ => hq.continuous) hq
    · rw [him, him, him']
    · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ hxy
      rcases hfib x y hxy with h' | h'
      · exact Or.inl (by rw [h'])
      · refine Or.inr ⟨(), ?_⟩
        rwa [hmem, hmem, hmem, hmem]

end One

section Two

variable {P : Bool → Type u} [∀ i, TopologicalSpace (P i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {oP : ∀ i, Manifold.Orientation (𝓡∂ 2) (P i)} {o : Manifold.Orientation I S}

omit [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)] in
/-- The disjoint union of two spaces is the disjoint union of the family that they form. -/
theorem isHomeomorph_sumElim :
    IsHomeomorph (Sum.elim (Sigma.mk false) (Sigma.mk true) : P false ⊕ P true → Σ i, P i) := by
  refine ⟨continuous_sigmaMk.sumElim continuous_sigmaMk,
    isOpenMap_sigmaMk.sumElim isOpenMap_sigmaMk, ?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg _ (sigma_mk_injective h)
    · cases h
    · cases h
    · exact congrArg _ (sigma_mk_injective h)
  · rintro ⟨⟨⟩ | ⟨⟩, x⟩
    exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]

/-- The component of a point of the first part of a disjoint union lies in that part. -/
private theorem connectedComponentIn_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {x : X} (hx : x ∈ A) :
    connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inl x) =
      Sum.inl '' connectedComponentIn A x := by
  have hm : (Sum.inl x : X ⊕ Y) ∈ (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) :=
    Or.inl ⟨x, hx, rfl⟩
  refine Subset.antisymm ?_ (((isPreconnected_connectedComponentIn (F := A) (x := x)).image
    (Sum.inl : X → X ⊕ Y) continuous_inl.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
      ((Set.image_mono (connectedComponentIn_subset A x)).trans subset_union_left))
  have hxC := mem_connectedComponentIn hm
  have hs := connectedComponentIn_subset (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inl x)
  obtain ⟨t, ht, h⟩ | ⟨t, -, h⟩ := Sum.isPreconnected_iff.1 (isPreconnected_connectedComponentIn
    (F := (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y))) (x := Sum.inl x))
  · rw [h] at hxC hs ⊢
    refine Set.image_mono (ht.subset_connectedComponentIn
      (Sum.inl_injective.mem_set_image.1 hxC) fun y hy => ?_)
    simpa using hs (mem_image_of_mem _ hy)
  · rw [h] at hxC
    simp at hxC

/-- The component of a point of the second part of a disjoint union lies in that part. -/
private theorem connectedComponentIn_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {y : Y} (hy : y ∈ B) :
    connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inr y) =
      Sum.inr '' connectedComponentIn B y := by
  have hm : (Sum.inr y : X ⊕ Y) ∈ (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) :=
    Or.inr ⟨y, hy, rfl⟩
  refine Subset.antisymm ?_ (((isPreconnected_connectedComponentIn (F := B) (x := y)).image
    (Sum.inr : Y → X ⊕ Y) continuous_inr.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy))
      ((Set.image_mono (connectedComponentIn_subset B y)).trans subset_union_right))
  have hyC := mem_connectedComponentIn hm
  have hs := connectedComponentIn_subset (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inr y)
  obtain ⟨t, -, h⟩ | ⟨t, ht, h⟩ := Sum.isPreconnected_iff.1 (isPreconnected_connectedComponentIn
    (F := (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y))) (x := Sum.inr y))
  · rw [h] at hyC
    simp at hyC
  · rw [h] at hyC hs ⊢
    refine Set.image_mono (ht.subset_connectedComponentIn
      (Sum.inr_injective.mem_set_image.1 hyC) fun z hz => ?_)
    simpa using hs (mem_image_of_mem _ hz)

omit [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)] in
/-- The boundary edges of a disjoint union of two surfaces are the boundary edges of the two. -/
theorem exists_edge_iff (c : Set (P false ⊕ P true)) :
    (∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i), Sum.elim (Sigma.mk false) (Sigma.mk true) '' c =
        (Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x : Set (Σ i, P i))) ↔
      ∃ z ∈ (𝓡∂ 2).boundary (P false ⊕ P true),
        c = connectedComponentIn ((𝓡∂ 2).boundary (P false ⊕ P true)) z := by
  have hi := (isHomeomorph_sumElim (P := P)).injective.image_injective
  rw [ModelWithCorners.boundary_disjointUnion]
  constructor
  · rintro ⟨⟨⟩ | ⟨⟩, x, hx, h⟩
    · refine ⟨.inl x, .inl ⟨x, hx, rfl⟩, hi ?_⟩
      rw [h, connectedComponentIn_inl hx, image_image]
      rfl
    · refine ⟨.inr x, .inr ⟨x, hx, rfl⟩, hi ?_⟩
      rw [h, connectedComponentIn_inr hx, image_image]
      rfl
  · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩
    · refine ⟨false, x, hx, ?_⟩
      rw [connectedComponentIn_inl hx, image_image]
      rfl
    · refine ⟨true, x, hx, ?_⟩
      rw [connectedComponentIn_inr hx, image_image]
      rfl

/-- **Two pieces glued along one edge of each.** The gluing of an edge of one surface to an edge of
another one is the gluing of two edges of their disjoint union, `Surface.IsEdgeGluing`. -/
theorem isGluing_two_iff (hP : ∀ i, Surface.IsPuncturedBordered (oP i)) (a : Set (P false))
    (b : Set (P true)) (pr : (Σ i, P i) → S) :
    IsGluing oP o (fun _ : Unit => Sigma.mk false '' a) (fun _ => Sigma.mk true '' b) pr ↔
      Surface.IsEdgeGluing ((oP false).sum (oP true)) o (Sum.inl '' a) (Sum.inr '' b)
        (pr ∘ Sum.elim (Sigma.mk false) (Sigma.mk true)) := by
  have hjh := isHomeomorph_sumElim (P := P)
  have hja : (Sum.elim (Sigma.mk false) (Sigma.mk true) : P false ⊕ P true → Σ i, P i) ''
      (Sum.inl '' a) = Sigma.mk false '' a := by rw [image_image]; rfl
  have hjb : (Sum.elim (Sigma.mk false) (Sigma.mk true) : P false ⊕ P true → Σ i, P i) ''
      (Sum.inr '' b) = Sigma.mk true '' b := by rw [image_image]; rfl
  rw [Surface.EdgeGluingSanity.isEdgeGluing_iff_forall_eq_or_mem, ← exists_edge_iff,
    ← exists_edge_iff, hja, hjb]
  constructor
  · intro h
    refine ⟨Surface.isPuncturedBordered_sum (hP _) (hP _), h.left_edge (), h.right_edge (),
      fun hab => ?_, ?_,
      (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨h.preserves false, h.preserves true⟩,
      h.isQuotientMap.comp hjh.isQuotientMap, ?_, fun x y hxy => ?_⟩
    · have := h.injective (a₁ := .inl ()) (a₂ := .inr ()) (by simp [← hja, ← hjb, hab])
      cases this
    · convert (h.contMDiff false).sumElim (h.contMDiff true) using 1
      ext (x | x) <;> rfl
    · rw [image_comp, image_comp, hja, hjb]
      exact h.image_eq ()
    · rcases h.eq_or_mem _ _ hxy with h' | ⟨_, h'⟩
      · exact Or.inl (hjh.injective h')
      · simp only [← hja, ← hjb, hjh.injective.mem_set_image] at h'
        exact Or.inr h'
  · rintro ⟨-, ha, hb, hab, hs, ho, hq, him, hfib⟩
    rw [Manifold.Orientation.preserves_sum_iff] at ho
    refine ⟨inferInstance, hP, fun _ => ha, fun _ => hb, ?_, ?_, ?_, ?_, fun _ => ?_,
      fun x y hxy => ?_⟩
    · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd (hjh.injective.image_injective (hja.trans (h.trans hjb.symm))) hab
      · exact absurd (hjh.injective.image_injective (hja.trans (h.symm.trans hjb.symm))) hab
      · rfl
    · rintro (⟨⟩ | ⟨⟩)
      exacts [hs.comp .inl, hs.comp .inr]
    · rintro (⟨⟩ | ⟨⟩)
      exacts [ho.1, ho.2]
    · exact .of_comp hjh.continuous (hjh.homeomorph.comp_continuous_iff'.1 hq.continuous) hq
    · rw [image_comp, image_comp, hja, hjb] at him
      exact him
    · obtain ⟨x, rfl⟩ := hjh.surjective x
      obtain ⟨y, rfl⟩ := hjh.surjective y
      rcases hfib x y hxy with h' | h'
      · exact Or.inl (by rw [h'])
      · refine Or.inr ⟨(), ?_⟩
        simpa only [← hja, ← hjb, hjh.injective.mem_set_image] using h'

end Two

section HalfPlanes

open Module

/-- **Two half-planes are glued to a plane** along their boundary lines: the first one is included
in the plane, the second one is included and rotated by a half turn.  This is a gluing exactly when
the two half-planes carry the same orientation and the plane is given that orientation. -/
theorem isGluing_halfPlanes_iff (w : Bool → Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    IsGluing (fun i => Manifold.Orientation.ofModel (𝓡∂ 2) (w i)) o
        (fun _ : Unit => Sigma.mk false '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (fun _ => Sigma.mk true '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (fun x => bif x.1 then -x.2.val else x.2.val) ↔
      w false = w true ∧ o = Manifold.Orientation.ofModel (𝓡 2) (w false) := by
  rw [isGluing_two_iff fun i => Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane _,
    ← Surface.EdgeGluingSanity.isEdgeGluing_halfPlanes_iff]
  exact iff_of_eq (congrArg _ (funext fun x => x.rec (fun _ => rfl) fun _ => rfl))

end HalfPlanes

section Triangles

variable {T : Type u} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {oT : Manifold.Orientation (𝓡∂ 2) T}
  {Δ : Surface.IdealTriangulation T Unit (Fin 3)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {F L : Type*}
  {lam : Surface.IdealTriangulation S F L}

/-- **A triangulated surface is glued from its triangles.** Let `lam` be a smooth ideal
triangulation of `S`, and let `T` be a smooth ideal triangle.  Then `S` is glued from copies of `T`,
one for each face, along the interior edges: `p e` and `q e` are the two sides of faces that lie on
the interior edge `e`.  The arcs along which `S` is cut into triangles are the interior edges. -/
theorem isGluing_of_isSmooth (hside : Δ.side = fun _ k => k) (hΔ : Δ.IsSmooth (𝓡∂ 2) oT)
    (h : lam.IsSmooth I o) {p q : {e // ¬ lam.IsBoundaryEdge e} → F × Fin 3}
    (hp : ∀ e, lam.side (p e).1 (p e).2 = e) (hq : ∀ e, lam.side (q e).1 (q e).2 = e)
    (hpq : ∀ e, p e ≠ q e) {pr : (Σ _ : F, T) → S}
    (hpr : ∀ f x, pr ⟨f, Δ.faceMap () x⟩ = lam.faceMap f x) :
    IsGluing (fun _ => oT) o (fun e => Sigma.mk (p e).1 '' Δ.edgeSet (p e).2)
        (fun e => Sigma.mk (q e).1 '' Δ.edgeSet (q e).2) pr ∧
      ∀ e, pr '' (Sigma.mk (p e).1 '' Δ.edgeSet (p e).2) = lam.edgeSet e := by
  have hinj : Function.Injective (Δ.side ()) := by
    rw [hside]
    exact fun _ _ h => h
  have hb (k : Fin 3) : Δ.IsBoundaryEdge k := by
    refine ⟨((), k), by rw [hside], fun r hr => ?_⟩
    rw [hside] at hr
    exact Prod.ext rfl hr
  have hedge (f : F) (k : Fin 3) : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary T,
      (Sigma.mk f '' Δ.edgeSet k : Set (Σ _ : F, T)) =
        Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary T) x := by
    obtain ⟨x, hx⟩ := Δ.edgeSet_nonempty k
    exact ⟨f, x, Surface.IdealTriangulation.edgeSet_subset_boundary (hb k) hx,
      by rw [Surface.IdealTriangulation.connectedComponentIn_boundary_eq (hb k) hx]⟩
  have hmem (f : F) (k : Fin 3) (g : F) (x : Surface.idealTriangle) :
      (⟨g, Δ.faceMap () x⟩ : Σ _ : F, T) ∈ Sigma.mk (β := fun _ => T) f '' Δ.edgeSet k ↔
        g = f ∧ (x : Fin 3 → ℝ) (k + 2) = 0 := by
    have hk : Δ.side () k = k := by rw [hside]
    have := Surface.IdealTriangulation.faceMap_mem_edgeSet_iff_of_isBoundaryEdge (T := Δ)
      (f := ()) (k := k) (by rw [hk]; exact hb k) (g := ()) (x := x)
    rw [hk] at this
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hyx
      obtain rfl := eq_of_heq h'
      exact ⟨rfl, (this.1 hy).2⟩
    · rintro ⟨rfl, hx⟩
      exact mem_image_of_mem _ (this.2 ⟨rfl, hx⟩)
  have hedge_inj (r s : F × Fin 3) (hrs : (Sigma.mk r.1 '' Δ.edgeSet r.2 : Set (Σ _ : F, T)) =
      Sigma.mk s.1 '' Δ.edgeSet s.2) : r = s := by
    have hx := Surface.sideAt_mem r.2 (t := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨h₁, h₂⟩ := (hmem s.1 s.2 r.1 ⟨_, hx⟩).1
      (hrs ▸ (hmem r.1 r.2 r.1 ⟨_, hx⟩).2 ⟨rfl, Surface.sideAt_add_two _ _⟩)
    exact Prod.ext h₁ (Surface.side_unique hx (Surface.sideAt_add_two _ _) h₂)
  have himage (f : F) (k : Fin 3) :
      pr '' (Sigma.mk f '' Δ.edgeSet k) = lam.edgeSet (lam.side f k) := by
    have hk := Δ.edgeSet_side () k
    rw [show Δ.side () k = k by rw [hside]] at hk
    rw [hk, lam.edgeSet_side, image_image, image_image]
    exact image_congr fun x _ => hpr f x
  have hs (f : F) : ContMDiff (𝓡∂ 2) I ∞ fun x : T => pr ⟨f, x⟩ :=
    hΔ.contMDiff_of_faceMap h () hinj f (hpr f)
  refine ⟨⟨lam.finite_faces, fun _ => hΔ.isPuncturedBordered, fun e => hedge _ _,
    fun e => hedge _ _, ?_, hs, fun f => hΔ.preserves_of_faceMap h () hinj f (hpr f), ?_,
    fun e => ?_, ?_⟩, fun e => ?_⟩
  · rintro (e | e) (e' | e') hee
    · rw [Subtype.ext (((hp e).symm.trans (by rw [hedge_inj _ _ hee])).trans (hp e'))]
    · have he := hedge_inj (p e) (q e') hee
      obtain rfl : e = e' := Subtype.ext (((hp e).symm.trans (by rw [he])).trans (hq e'))
      exact absurd he (hpq e)
    · have he := hedge_inj (q e) (p e') hee
      obtain rfl : e = e' := Subtype.ext (((hq e).symm.trans (by rw [he])).trans (hp e'))
      exact absurd he.symm (hpq e)
    · rw [Subtype.ext (((hq e).symm.trans (by rw [hedge_inj _ _ hee])).trans (hq e'))]
  · refine .of_comp (f := Sigma.map id fun _ => Δ.faceMap ())
      (continuous_sigma fun f => continuous_sigmaMk.comp (Δ.continuous_faceMap ()))
      (continuous_sigma fun f => (hs f).continuous) ?_
    convert lam.isQuotientMap_faceMap using 1
    exact funext fun x => hpr x.1 x.2
  · rw [himage, himage, hp, hq]
  · rintro ⟨f, x⟩ ⟨g, y⟩ hxy
    obtain ⟨⟨⟩, x, rfl⟩ := Δ.exists_faceMap_eq x
    obtain ⟨⟨⟩, y, rfl⟩ := Δ.exists_faceMap_eq y
    rw [hpr, hpr, lam.faceMap_eq_faceMap_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨k, l, hkl, hs', hx, hy, -, -⟩
    · exact Or.inl rfl
    · have he : ¬ lam.IsBoundaryEdge (lam.side f k) := fun hb' =>
        hkl (hb'.unique (y₁ := (f, k)) (y₂ := (g, l)) rfl hs'.symm)
      have key (r : F × Fin 3) (hr : lam.side r.1 r.2 = lam.side f k) :
          r = (f, k) ∨ r = (g, l) := by
        rcases lam.side_le_two r (f, k) (g, l) hr hs' with h' | h' | h'
        exacts [Or.inl h', absurd h' hkl, Or.inr h']
      refine Or.inr ⟨⟨_, he⟩, ?_⟩
      rcases key _ (hp ⟨_, he⟩) with h₁ | h₁ <;> rcases key _ (hq ⟨_, he⟩) with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) (hpq _)
      · left
        rw [h₁, h₂]
        exact ⟨(hmem _ _ _ _).2 ⟨rfl, hx⟩, (hmem _ _ _ _).2 ⟨rfl, hy⟩⟩
      · right
        rw [h₁, h₂]
        exact ⟨(hmem _ _ _ _).2 ⟨rfl, hx⟩, (hmem _ _ _ _).2 ⟨rfl, hy⟩⟩
      · exact absurd (h₁.trans h₂.symm) (hpq _)
  · rw [himage, hp]

/-- **Every surface with a smooth ideal triangulation is glued from ideal triangles**, one for each
face, along the interior edges. -/
theorem exists_isGluing_triangles (h : lam.IsSmooth I o) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace (EuclideanHalfSpace 2) T)
      (_ : IsManifold (𝓡∂ 2) ∞ T) (oT : Manifold.Orientation (𝓡∂ 2) T)
      (a b : {e // ¬ lam.IsBoundaryEdge e} → Set (Σ _ : F, T)) (pr : (Σ _ : F, T) → S),
      IsGluing (fun _ => oT) o a b pr ∧ (∀ e, pr '' a e = lam.edgeSet e) ∧
        ∀ f, range (fun x => pr ⟨f, x⟩) = lam.faceSet f := by
  obtain ⟨T, _, _, _, oT, Δ, hside, hΔ, -⟩ :=
    Surface.IdealTriangulationSmoothSanity.exists_isSmooth_triangle
  have hside' : Function.Injective (Δ.side ()) := by
    rw [hside]
    exact fun _ _ h => h
  have hbij : Function.Bijective (Δ.faceMap ()) :=
    ⟨(Δ.faceMap_injective_iff ()).2 hside', fun x => by
      obtain ⟨⟨⟩, y, hy⟩ := Δ.exists_faceMap_eq x
      exact ⟨y, hy⟩⟩
  have key (e : {e // ¬ lam.IsBoundaryEdge e}) : ∃ r s : F × Fin 3, lam.side r.1 r.2 = e ∧
      lam.side s.1 s.2 = e ∧ r ≠ s := by
    obtain ⟨f, k, hfk⟩ := lam.side_surjective e
    by_contra! hne
    exact e.2 ⟨(f, k), hfk, fun s hs => (hne (f, k) s hfk hs).symm⟩
  choose p q hp hq hpq using key
  let pr : (Σ _ : F, T) → S := fun x => lam.faceMap x.1 ((Equiv.ofBijective _ hbij).symm x.2)
  have hpr (f : F) (x : Surface.idealTriangle) : pr ⟨f, Δ.faceMap () x⟩ = lam.faceMap f x :=
    congrArg (lam.faceMap f) ((Equiv.ofBijective _ hbij).symm_apply_apply x)
  obtain ⟨h₁, h₂⟩ := isGluing_of_isSmooth hside hΔ h hp hq hpq hpr
  refine ⟨T, _, _, _, oT, _, _, pr, h₁, h₂, fun f => ?_⟩
  exact (Equiv.ofBijective _ hbij).symm.surjective.range_comp (lam.faceMap f)

end Triangles

end Published2.SurfaceGluing.Sanity
