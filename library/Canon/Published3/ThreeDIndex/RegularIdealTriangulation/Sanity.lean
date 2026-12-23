/-
Tests for regular ideal triangulations.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.FlipCrossing
import Canon.Lemmas.Geometry.RegularSubdivision
import Canon.Lemmas.ThreeDIndex.DoubledBall
import Canon.Lemmas.ThreeDIndex.SimplicialCells
import Canon.Published3.ThreeDIndex.RegularIdealTriangulation

/-!
# Tests for regular ideal triangulations

* An ideal tetrahedron has one regular ideal triangulation, itself.
* The members are ideal tetrahedra of positive volume with vertices in the polyhedron: each is given
  by a positively oriented quadruple of vertices.
* They cover the polyhedron, and any two meet in their common face.
* The ideal square pyramid with apex `1` and base `0, i, ∞, -i` is triangulated by the two
  tetrahedra at the diagonal from `0` to `∞`, and not by one of them.
* In a triangulation subordinate to the canonical decomposition the solid tetrahedra of a cell form
  a regular ideal triangulation of it.
-/

namespace Published3.RegularIdealSanity

open Set Hyperbolic
open TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.DoubledBall

variable {P : Set (OnePoint ℂ)} {T : Set (Set (OnePoint ℂ))}

/-- The members have their vertices among those of the polyhedron. -/
theorem subset_of_mem (hT : IsRegularIdealTriangulation P T) {F : Set (OnePoint ℂ)} (hF : F ∈ T) :
    F ⊆ P := by
  obtain ⟨-, h, -, hR⟩ := hT
  obtain ⟨f, -, e, -⟩ := hR.subset (mem_image_of_mem _ hF)
  have : kleinPoint '' F ⊆ kleinPoint '' P := fun x hx => (e.subset hx).1
  exact (image_subset_image_iff FurtherTheory.kleinPoint_injective).1 this

/-- The ideal tetrahedra cover the polyhedron. -/
theorem biUnion_convexHull (hT : IsRegularIdealTriangulation P T) :
    ⋃ F ∈ T, convexHull ℝ (kleinPoint '' F) = convexHull ℝ (kleinPoint '' P) := by
  rw [← Geometry.IsRegularTriangulation.biUnion_convexHull hT, biUnion_image]

/-- Two of the ideal tetrahedra meet in their common face. -/
theorem convexHull_inter (hT : IsRegularIdealTriangulation P T) {F G : Set (OnePoint ℂ)}
    (hF : F ∈ T) (hG : G ∈ T) :
    convexHull ℝ (kleinPoint '' F) ∩ convexHull ℝ (kleinPoint '' G) =
      convexHull ℝ (kleinPoint '' (F ∩ G)) := by
  rw [Geometry.IsRegularTriangulation.convexHull_inter hT (mem_image_of_mem _ hF)
    (mem_image_of_mem _ hG), image_inter FurtherTheory.kleinPoint_injective]

/-- Four points at infinity that are independent in the Klein model are the vertices of a positively
oriented tetrahedron in one of two orders. -/
private theorem isPositive_or_swap {w : Fin 4 → OnePoint ℂ}
    (hw : AffineIndependent ℝ (kleinPoint ∘ w)) :
    IsPositiveTetrahedron w ∨ IsPositiveTetrahedron (w ∘ Equiv.swap 2 3) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => kleinPoint (w i.succ) j - kleinPoint (w 0) j
  have hM : M.det ≠ 0 := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)] at hw
    have hrows : LinearIndependent ℝ M.row :=
      hw.comp (fun i : Fin 3 => ⟨i.succ, Fin.succ_ne_zero i⟩)
        fun i j h => Fin.succ_injective _ (congrArg Subtype.val h)
    exact (M.isUnit_iff_isUnit_det.1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)).ne_zero
  rcases hM.lt_or_gt with h | h
  · right
    have e : (Matrix.of fun (i j : Fin 3) => kleinPoint ((w ∘ Equiv.swap 2 3) i.succ) j -
        kleinPoint ((w ∘ Equiv.swap 2 3) 0) j) = M.submatrix (Equiv.swap 1 2) id := by
      ext i j
      fin_cases i <;> rfl
    rw [IsPositiveTetrahedron, e, Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
    simpa using h
  · exact Or.inl h

/-- The members are ideal tetrahedra of positive volume, positively oriented in a suitable order of
their vertices. -/
theorem exists_isPositiveTetrahedron (hT : IsRegularIdealTriangulation P T)
    (hP : affineSpan ℝ (kleinPoint '' P) = ⊤) {F : Set (OnePoint ℂ)} (hF : F ∈ T) :
    ∃ v : Fin 4 → OnePoint ℂ, IsPositiveTetrahedron v ∧ range v = F := by
  have hfin : F.Finite :=
    (hT.1.of_finite_image FurtherTheory.kleinPoint_injective.injOn).subset (subset_of_mem hT hF)
  obtain ⟨-, h, hsimp, hR⟩ := hT
  have hfac := hR.subset (mem_image_of_mem _ hF)
  have hind := hsimp _ hfac
  have hspan := hfac.choose_spec.2.2.trans hP
  have hcard : F.ncard = 4 := by
    have : Fintype (kleinPoint '' F) := (hfin.image _).fintype
    have h4 := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1
      ((congrArg _ Subtype.range_coe).trans hspan)
    rw [← ncard_image_of_injective F FurtherTheory.kleinPoint_injective, ncard_eq_toFinset_card',
      toFinset_card, h4]
    simp
  have : Fintype F := hfin.fintype
  let e : Fin 4 ≃ F := (Fintype.equivFinOfCardEq
    (by rw [← toFinset_card, ← ncard_eq_toFinset_card', hcard])).symm
  let w : Fin 4 → OnePoint ℂ := fun i => e i
  have hr : range w = F := by
    rw [show w = Subtype.val ∘ e from rfl, range_comp, e.range_eq_univ, image_univ,
      Subtype.range_coe]
  let ι : Fin 4 ↪ kleinPoint '' F := ⟨fun i => ⟨kleinPoint (e i), mem_image_of_mem _ (e i).2⟩,
    fun i j h => e.injective
      (Subtype.ext (FurtherTheory.kleinPoint_injective (congrArg Subtype.val h)))⟩
  have hw : AffineIndependent ℝ (kleinPoint ∘ w) := hind.comp_embedding ι
  rcases isPositive_or_swap hw with h' | h'
  · exact ⟨w, h', hr⟩
  · exact ⟨_, h', ((Equiv.swap (2 : Fin 4) 3).surjective.range_comp w).trans hr⟩

/-- An ideal tetrahedron has itself as its only regular ideal triangulation. -/
theorem isRegularIdealTriangulation_simplex {v : Fin 4 → OnePoint ℂ}
    (hv : IsPositiveTetrahedron v) : IsRegularIdealTriangulation (range v) T ↔ T = {range v} := by
  have hind := affineIndependent_of_isPositiveTetrahedron hv
  refine ⟨fun h => ?_, ?_⟩
  · have hspan : affineSpan ℝ (kleinPoint '' range v) = ⊤ := by
      rw [← range_comp]
      exact hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
    have hall : ∀ F ∈ T, F = range v := fun F hF => by
      obtain ⟨w, hw, rfl⟩ := exists_isPositiveTetrahedron h hspan hF
      refine eq_of_subset_of_ncard_le (subset_of_mem h hF) ?_ (finite_range v)
      rw [ncard_range_of_injective (injective_of_isPositiveTetrahedron hv),
        ncard_range_of_injective (injective_of_isPositiveTetrahedron hw)]
    obtain ⟨_, F, hF, -⟩ := Geometry.IsRegularTriangulation.nonempty h ((range_nonempty v).image _)
    exact subset_antisymm hall (singleton_subset_iff.2 (hall F hF ▸ hF))
  · rintro rfl
    exact isRegular_range hind (image_singleton ..)

/-- The square pyramid is cut along the diagonal of its base from `0` to `∞`. -/
theorem isRegularIdealTriangulation_pyramid : IsRegularIdealTriangulation
    (range simplex ∪ range reflected) {range simplex, range reflected} := by
  rw [IsRegularIdealTriangulation, image_pair]
  exact isRegular_pair

/-- One of the two tetrahedra does not triangulate the pyramid. -/
theorem not_isRegularIdealTriangulation_half : ¬IsRegularIdealTriangulation
    (range simplex ∪ range reflected) {range simplex} := fun h => by
  have hc := biUnion_convexHull h
  rw [biUnion_singleton] at hc
  have hmem : kleinPoint ((-Complex.I : ℂ) : OnePoint ℂ) ∈
      convexHull ℝ (kleinPoint '' range simplex) :=
    hc.ge (subset_convexHull ℝ _ (mem_image_of_mem _ (Or.inr ⟨2, rfl⟩)))
  have hconv : Convex ℝ {p : Fin 3 → ℝ | 0 ≤ p 1} :=
    convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).isLinear 0
  have hle : convexHull ℝ (kleinPoint '' range simplex) ⊆ {p : Fin 3 → ℝ | 0 ≤ p 1} := by
    refine convexHull_min ?_ hconv
    rw [← range_comp, kleinPoint_simplex]
    rintro _ ⟨a, rfl⟩
    fin_cases a <;> simp
  have := hle hmem
  norm_num [kleinPoint, idealPointMatrix] at this

open scoped Manifold in
/-- In a triangulation subordinate to the canonical decomposition the solid tetrahedra of each cell
form a regular ideal triangulation of it. -/
theorem isTriangulatedCell_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {K : TuraevViro.GluedTetrahedra M}
    {S : CompleteStructure ↥((𝓡∂ 3).interior M)} (v : K.Lift S → Fin 4 → OnePoint ℂ) :
    IsTriangulatedCell v P ↔
      IsRegularIdealTriangulation P ((fun L => range (v L)) '' {L | IsSolidIn v P L}) ∧
        InjOn (fun L => range (v L)) {L | IsSolidIn v P L} := by
  rw [IsTriangulatedCell, IsRegularIdealTriangulation, image_image]
  have e : {R | ∃ L, IsSolidIn v P L ∧ R = kleinPoint '' range (v L)} =
      (fun L => kleinPoint '' range (v L)) '' {L | IsSolidIn v P L} := by
    ext R
    simp [eq_comm]
  rw [e]

end Published3.RegularIdealSanity
