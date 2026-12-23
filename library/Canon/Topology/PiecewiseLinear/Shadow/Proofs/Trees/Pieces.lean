/-
Piecewise-linear embeddings, and collapses of the pieces of a union one after another.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.HandleCalculus.Collapse.Calculus
import Canon.Lemmas.HandleCalculus.Collapse.Image

/-!
# Collapsing the pieces of a union

## Main results

* `HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn`,
  `HandleCalculus.Shadow.isPiecewiseAffineOn_invFunOn`: embeddings and their inverses.
* `HandleCalculus.Shadow.polyhedronCollapses_iUnion`: pieces that meet in the parts they collapse
  onto collapse one after another.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Geometry Geometry.SimplicialComplex
open Canon (IsPiecewiseAffineOn)
open Canon.GluingSpines

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E]

/-- A PL embedding is piecewise affine. -/
theorem isPiecewiseAffineOn_of_isPLEmbeddingOn {X : Set E} {f : E → F}
    (h : IsPLEmbeddingOn X f) : IsPiecewiseAffineOn f X := by
  obtain ⟨-, T, rfl, -, S, hS, hST, hg⟩ := h
  have := hS.to_subtype
  rw [← hST] at hg ⊢
  refine Canon.isPiecewiseAffineOn_of_finite_cover (ι := S.faces)
    (s := fun s => convexHull ℝ ((s : Finset E) : Set E))
    (fun s => (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed) ?_ fun s => ?_
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  · obtain ⟨g, hg'⟩ := hg s s.2
    exact (Canon.isPiecewiseAffineOn_continuousAffineMap
      ⟨g, g.continuous_of_finiteDimensional⟩ _).congr fun x hx => hg' ⟨x, hx.1⟩ hx.2

variable [FiniteDimensional ℝ F]

/-- The inverse of an injective piecewise-affine map of a compact polyhedron is piecewise affine
on the image. -/
theorem isPiecewiseAffineOn_invFunOn [Nonempty E] {X : Set E} {f : E → F}
    (hX : IsCompactPolyhedron X) (hf : IsPiecewiseAffineOn f X) (hinj : InjOn f X) :
    IsPiecewiseAffineOn (Function.invFunOn f X) (f '' X) :=
  isPiecewiseAffineOn_of_comp_polyhedron hX hf (u := fun x => x)
    ((Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) X).congr
      fun _ _ => rfl) fun _ hx => hinj.leftInvOn_invFunOn hx

omit [FiniteDimensional ℝ F] in
/-- Pieces that collapse, and meet each other and a fixed polyhedron only in the parts that they
collapse onto, collapse one after another. -/
theorem polyhedronCollapses_iUnion {ι : Type*} [Finite ι] {P Q : ι → Set E} {A : Set E}
    (hc : ∀ i, PolyhedronCollapses (P i) (Q i)) (hA : IsCompactPolyhedron A)
    (hPA : ∀ i, P i ∩ A ⊆ Q i) (hPP : ∀ i j, i ≠ j → P i ∩ P j ⊆ Q i) :
    PolyhedronCollapses (A ∪ ⋃ i, P i) (A ∪ ⋃ i, Q i) := by
  classical
  have := Fintype.ofFinite ι
  have hQP : ∀ i, Q i ⊆ P i := fun i => subset_of_polyhedronCollapses (hc i)
  have hP : ∀ i, IsCompactPolyhedron (P i) := fun i => by
    obtain ⟨S, -, hS, hSP, -, -⟩ := hc i
    exact ⟨S, hS, hSP⟩
  have hQ : ∀ i, IsCompactPolyhedron (Q i) := fun i =>
    exists_triangulation_of_polyhedronCollapses (hc i)
  let part : Finset ι → ι → Set E := fun s i => if i ∈ s then Q i else P i
  have hpart : ∀ s i, IsCompactPolyhedron (part s i) ∧ part s i ⊆ P i := fun s i => by
    simp only [part]
    split_ifs
    · exact ⟨hQ i, hQP i⟩
    · exact ⟨hP i, subset_rfl⟩
  suffices ∀ s : Finset ι, PolyhedronCollapses (A ∪ ⋃ i, P i) (A ∪ ⋃ i, part s i) by
    simpa [part] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (A ∪ ⋃ i, P i) :=
      isCompactPolyhedron_union hA (isCompactPolyhedron_iUnion hP)
    simpa [part, hTs] using polyhedronCollapses_refl T hT
  | @insert j s hjs ih =>
    obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (A ∪ ⋃ i : {i // i ≠ j}, part s i) :=
      isCompactPolyhedron_union hA (isCompactPolyhedron_iUnion fun i => (hpart s i).1)
    have hstep := polyhedronCollapses_union (hc j) T hT (by
      rintro x ⟨hx, hx'⟩
      rw [hTs] at hx'
      rcases hx' with hx' | hx'
      · exact hPA j ⟨hx, hx'⟩
      · simp only [mem_iUnion] at hx'
        obtain ⟨⟨i, hi⟩, hx'⟩ := hx'
        exact hPP j i (Ne.symm hi) ⟨hx, (hpart s i).2 hx'⟩)
    rw [hTs] at hstep
    have hold : A ∪ ⋃ i, part s i = P j ∪ (A ∪ ⋃ i : {i // i ≠ j}, part s i) := by
      ext x
      simp only [part, mem_union, mem_iUnion, Subtype.exists, exists_prop]
      grind
    have hnew : A ∪ ⋃ i, part (insert j s) i = Q j ∪ (A ∪ ⋃ i : {i // i ≠ j}, part s i) := by
      ext x
      simp only [part, mem_union, mem_iUnion, Subtype.exists, exists_prop]
      grind
    rw [hold] at ih
    rw [hnew]
    exact polyhedronCollapses_trans ih hstep

end HandleCalculus.Shadow
