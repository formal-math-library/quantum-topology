import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ColumnPosition
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Compression
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The relations at the zero levels

Every instance of a relation of stated tangles is moved by isotopy, all its tangles at once, to an
instance whose chart misses the zero lines of given bands and whose tangles are admissible at the
zero levels.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] {b : ι → LevelBand F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point off the zero lines has an open neighbourhood that misses thin strips about them, and
these strips lie in an open set that misses the neighbourhood. -/
lemma exists_window {x : F} (hx : ∀ e, x ∉ (b e).strip 0 0) :
    ∃ (ε : ι → ℝ) (O U : Set F), (∀ e, 0 < ε e) ∧ IsOpen O ∧
      (∀ e, (b e).strip (-ε e) (ε e) ⊆ O) ∧ IsOpen U ∧ x ∈ U ∧ Disjoint U O := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := F) (𝓡∂ 2)
  set ε : ι → ℝ := fun e =>
    if x ∈ (b e).range then |(b e).level x| / 2 else 1 with hεdef
  have hε : ∀ e, 0 < ε e := fun e => by
    by_cases h : x ∈ (b e).range
    · simp only [hεdef, if_pos h]
      have : (b e).level x ≠ 0 := fun h0 => hx e ((b e).mem_strip.2 ⟨h, by simp [h0]⟩)
      positivity
    · simp [hεdef, if_neg h]
  have hxC : x ∉ ⋃ e, (b e).strip (-ε e) (ε e) := fun h => by
    obtain ⟨e, he⟩ := mem_iUnion.1 h
    obtain ⟨hr, h1, h2⟩ := (b e).mem_strip.1 he
    simp only [hεdef, if_pos hr] at h1 h2
    rcases abs_cases ((b e).level x) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      linarith [hε e, show ε e = |(b e).level x| / 2 from if_pos hr]
  have hC : IsClosed (⋃ e, (b e).strip (-ε e) (ε e)) :=
    isClosed_iUnion_of_finite fun e => (b e).isClosed_strip _ _
  obtain ⟨K, hK, hxK, hKC⟩ := exists_compact_subset hC.isOpen_compl hxC
  exact ⟨ε, Kᶜ, interior K, hε, hK.isClosed.isOpen_compl,
    fun e y hy hyK => hKC hyK (mem_iUnion.2 ⟨e, hy⟩), isOpen_interior, hxK,
    disjoint_compl_right.mono_left interior_subset⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- An open embedding of the plane does not stay on the zero lines. -/
lemma exists_notMem_lines {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : Topology.IsOpenEmbedding ψ) :
    ∃ q, ∀ e, ψ q ∉ (b e).strip 0 0 := by
  classical
  by_contra h
  push Not at h
  have hsub : range ψ ⊆ ⋃ e, (b e).strip 0 0 := range_subset_iff.2 fun q => mem_iUnion.2 (h q)
  have hline : ∀ e, interior ((b e).strip 0 0) = ∅ := fun e => by
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := interior_subset hy
    have hsub' : (b e).toFun ⁻¹' interior ((b e).strip 0 0) ⊆ {(0 : ℝ)} ×ˢ univ := fun p hp => by
      have hl := ((b e).mem_strip.1 (interior_subset hp)).2
      rw [LevelBand.level_toFun, Icc_self] at hl
      exact ⟨hl, trivial⟩
    have h0 := interior_maximal hsub'
      (isOpen_interior.preimage (b e).isOpenEmbedding.continuous) hy
    simp [interior_prod_eq] at h0
  have hfin : ∀ s : Finset ι, interior (⋃ e ∈ s, (b e).strip 0 0) = ∅ := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have hcl : IsClosed ((b a).strip 0 0) := (b a).isClosed_strip 0 0
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty hcl ih, hline a]
  cases nonempty_fintype ι
  have he := hfin Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at he
  have := interior_maximal hsub hψ.isOpen_range (mem_range_self (0 : EuclideanSpace ℝ (Fin 2)))
  rw [he] at this
  exact this

omit [Finite ι] [T2Space F] in
/-- The edge of a half plane chart meets no band. -/
lemma IsPositiveHalfPlaneChart.notMem_range_band {o : ManifoldOrientation (𝓡∂ 2) F}
    {ψ : EuclideanHalfSpace 2 → F} (hψ : IsPositiveHalfPlaneChart o ψ) (b : LevelBand F) :
    ψ (halfPlanePoint 0) ∉ b.range := fun h =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (b.isInteriorPoint h)
    (hψ.isBoundaryPoint (by rw [val_halfPlanePoint (by simp)]; simp))

variable (hb : Pairwise (Disjoint on fun e => (b e).range)) {o : ManifoldOrientation (𝓡∂ 2) F}
  {c r : ℝ} {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {J : Type*} [Nonempty J]
  {α : J → StatedTangle F} {M : J → Set (EuclideanSpace ℝ (Fin 3))}
  {e : J → Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
include hb

/-- Tangles that agree outside a column over a plane chart are moved by isotopy to tangles
admissible at the zero levels which agree outside a column off the zero lines. -/
theorem exists_plane_position {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o ψ)
    (hcol : IsColumn (ψ ∘ planePoint) modelBox c r K) (he : ∀ j, ∀ q ∈ e j, q.1 ∈ modelBox)
    (h : ∀ j, AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (M j) (e j) (α j)) :
    ∃ (ψ' : EuclideanSpace ℝ (Fin 2) → F) (K' : Set (FramedPoint F))
      (E' : Set ((F × ℝ) × ℤˣ)) (β : J → StatedTangle F),
      IsPositivePlaneChart o ψ' ∧ (∀ v i, ψ' v ∉ (b i).strip 0 0) ∧
      IsColumn (ψ' ∘ planePoint) modelBox c r K' ∧
      ∀ j, (α j).IsIsotopic (β j) ∧
        AgreesInColumn (ψ' ∘ planePoint) modelBox c r K' E' (M j) (e j) (β j) ∧
        IsAdmissible b (fun _ => 0) (β j).strands := by
  obtain ⟨q, hq⟩ := exists_notMem_lines (b := b) hψ.1
  obtain ⟨ε, O, U, hε, hO, hεO, hU, hqU, hUO⟩ := exists_window hq
  obtain ⟨Φ, ψ', hψ', hψU, hΦ, hiso⟩ := exists_compress_plane hψ hU hqU
  have hΦ' : EqOn (Φ ∘ ψ ∘ planePoint) (ψ' ∘ planePoint) modelBox := hΦ
  obtain ⟨K', E', β, hcol', -, hβ⟩ := exists_zero_position hb hε hO hεO
    (π := ψ' ∘ planePoint) (box := modelBox) (fun p _ => hUO.notMem_of_mem_left (hψU _))
    ((hcol.map Φ).congr_box hΦ') he fun j => ((h j).map Φ).congr_box hΦ' (he j)
  exact ⟨ψ', K', E', β, hψ', fun v i hi => hUO.notMem_of_mem_left (hψU v)
      (hεO i ((b i).strip_mono (by linarith [hε i]) (hε i).le hi)), hcol',
    fun j => ⟨.trans _ _ _ (hiso (α j)) (hβ j).1, (hβ j).2⟩⟩

/-- Tangles that agree outside a column at a boundary edge are moved by isotopy to tangles
admissible at the zero levels which agree outside a column off the zero lines, the ends in the
column staying consecutive. -/
theorem exists_halfPlane_position {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K) (he : ∀ j, ∀ q ∈ e j, q.1 ∈ halfBox)
    (h : ∀ j, AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E (M j) (e j) (α j)) :
    ∃ (ψ' : EuclideanHalfSpace 2 → F) (K' : Set (FramedPoint F))
      (E' : Set ((F × ℝ) × ℤˣ)) (β : J → StatedTangle F),
      IsPositiveHalfPlaneChart o ψ' ∧ (∀ v i, ψ' v ∉ (b i).strip 0 0) ∧
      IsColumn (ψ' ∘ halfPlanePoint) halfBox c r K' ∧
      IsHeightGap (ψ' (halfPlanePoint 0)) c r K' ∧
      ∀ j, (α j).IsIsotopic (β j) ∧
        AgreesInColumn (ψ' ∘ halfPlanePoint) halfBox c r K' E' (M j) (e j) (β j) ∧
        IsAdmissible b (fun _ => 0) (β j).strands := by
  obtain ⟨ε, O, U, hε, hO, hεO, hU, hqU, hUO⟩ := exists_window (b := b)
    fun i hi => hψ.notMem_range_band (b i) ((b i).strip_subset_range _ _ hi)
  obtain ⟨Φ, ψ', hψ', hψU, hΦ, hiso⟩ := exists_compress_halfPlane hψ hU hqU
  have hΦ' : EqOn (Φ ∘ ψ ∘ halfPlanePoint) (ψ' ∘ halfPlanePoint) halfBox := hΦ
  obtain ⟨K', E', β, hcol', hgap', hβ⟩ := exists_zero_position hb hε hO hεO
    (π := ψ' ∘ halfPlanePoint) (box := halfBox) (fun p _ => hUO.notMem_of_mem_left (hψU _))
    ((hcol.map Φ).congr_box hΦ') he fun j => ((h j).map Φ).congr_box hΦ' (he j)
  have h0 : Φ (ψ (halfPlanePoint 0)) = ψ' (halfPlanePoint 0) :=
    hΦ 0 ⟨by simp, fun i => by simp⟩
  refine ⟨ψ', K', E', β, hψ', fun v i hi => hUO.notMem_of_mem_left (hψU v)
      (hεO i ((b i).strip_mono (by linarith [hε i]) (hε i).le hi)), hcol',
    hgap' _ (hUO.notMem_of_mem_left (hψU _)) ?_,
    fun j => ⟨.trans _ _ _ (hiso (α j)) (hβ j).1, (hβ j).2⟩⟩
  rw [← h0]
  exact hgap.map Φ

end Canon.Skein

end
