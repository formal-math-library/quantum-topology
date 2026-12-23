/-
Tests for cells and spheres in a space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Published2.InvarianceOfDomain.Cells

/-!
# Tests for cells and spheres in a space

Balls, segments, cubes and unit spheres; the descriptions by embeddings and by injective maps of
the cube; the dimension is determined by the set; cells are compact and contractible, and no sphere
is a cell; open balls and the empty set are not cells.
-/

namespace Published2.InvarianceOfDomain.CellsSanity

open Metric Set Module Topology
open scoped Manifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k l : ℕ} {s : Set X}

/-! ### Descriptions -/

/-- A cell is the image of an embedding of the closed ball. -/
theorem isCell_iff_exists_isEmbedding :
    IsCell k s ↔ ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → X,
      IsEmbedding f ∧ range f = s := by
  constructor
  · rintro ⟨e⟩
    exact ⟨fun x => e.symm x, IsEmbedding.subtypeVal.comp e.symm.isEmbedding, by
      rw [show (fun x => (e.symm x : X)) = Subtype.val ∘ e.symm from rfl,
        e.symm.surjective.range_comp, Subtype.range_val]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf.toHomeomorph.symm⟩

/-- A sphere is the image of an embedding of the unit sphere. -/
theorem isSphere_iff_exists_isEmbedding :
    IsSphere k s ↔ ∃ f : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → X,
      IsEmbedding f ∧ range f = s := by
  constructor
  · rintro ⟨e⟩
    exact ⟨fun x => e.symm x, IsEmbedding.subtypeVal.comp e.symm.isEmbedding, by
      rw [show (fun x => (e.symm x : X)) = Subtype.val ∘ e.symm from rfl,
        e.symm.surjective.range_comp, Subtype.range_val]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf.toHomeomorph.symm⟩

/-- In a Hausdorff space a cell is the image of the unit cube under a map that is continuous and
injective on the cube. -/
theorem isCell_iff_exists_cube [T2Space X] :
    IsCell k s ↔ ∃ f : (Fin k → ℝ) → X,
      ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f '' Icc 0 1 = s := by
  classical
  obtain ⟨c⟩ := Metric.nonempty_homeomorph_closedBall_cube (EuclideanSpace ℝ (Fin k)) (m := k)
    (by simp)
  let c' : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ (Icc 0 1 : Set (Fin k → ℝ)) :=
    c.trans (unitInterval.iccPiHomeomorph k).symm
  constructor
  · rintro ⟨e⟩
    let g : (Icc 0 1 : Set (Fin k → ℝ)) ≃ₜ s := c'.symm.trans e.symm
    obtain ⟨x₀⟩ : Nonempty X := ⟨g ⟨0, by simp⟩⟩
    refine ⟨fun x => if hx : x ∈ Icc (0 : Fin k → ℝ) 1 then g ⟨x, hx⟩ else x₀, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp g.continuous).congr fun x => ?_
      simp [Set.domRestrict, x.2]
    · intro x hx y hy hxy
      simp only [hx, hy, dif_pos] at hxy
      exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [hx, dif_pos]
        exact (g ⟨x, hx⟩).2
      · intro hy
        refine ⟨g.symm ⟨y, hy⟩, (g.symm ⟨y, hy⟩).2, ?_⟩
        simp
  · rintro ⟨f, hf, hi, rfl⟩
    have hcomp : CompactSpace (Icc 0 1 : Set (Fin k → ℝ)) := isCompact_iff_compactSpace.1
      (isCompact_Icc)
    let e : (Icc 0 1 : Set (Fin k → ℝ)) ≃ f '' Icc 0 1 := Equiv.Set.imageOfInjOn f _ hi
    have he : Continuous e :=
      (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
    exact ⟨(he.homeoOfEquivCompactToT2 (f := e)).symm.trans c'.symm⟩

/-! ### Examples -/

/-- The closed unit ball of a normed space of dimension `k` is a `k`-cell. -/
theorem isCell_closedBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsCell (finrank ℝ E) (closedBall (0 : E) 1) := by
  obtain ⟨c⟩ := Metric.nonempty_homeomorph_closedBall_cube E rfl
  obtain ⟨c'⟩ := Metric.nonempty_homeomorph_closedBall_cube
    (EuclideanSpace ℝ (Fin (finrank ℝ E))) (m := finrank ℝ E) (by simp)
  exact ⟨c.trans c'.symm⟩

/-- The interval `[0, 1]` is a `1`-cell of the line. -/
theorem isCell_unitInterval : IsCell 1 (Icc (0 : ℝ) 1) := by
  refine isCell_iff_exists_cube.2 ⟨fun x => x 0, (continuous_apply 0).continuousOn, ?_, ?_⟩
  · intro x _ y _ h
    ext i
    rwa [Subsingleton.elim i 0]
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1 0, hx.2 0⟩
    · intro ht
      exact ⟨fun _ => t, ⟨fun _ => ht.1, fun _ => ht.2⟩, rfl⟩

/-- The `0`-cells are the sets with one point. -/
theorem isCell_zero_iff : IsCell 0 s ↔ ∃ x, s = {x} := by
  have : Unique (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    { default := ⟨0, by simp⟩, uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm default, ?_⟩
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨x, hx⟩) (e (e.symm default))))
    · rw [mem_singleton_iff.1 hx]
      exact (e.symm default).2
  · rintro ⟨x, rfl⟩
    exact ⟨Homeomorph.homeomorphOfUnique _ _⟩

/-- The unit sphere of `ℝᵏ⁺¹` is a `k`-sphere; here for the unit circle of the complex plane. -/
theorem isSphere_circle : IsSphere 1 (sphere (0 : ℂ) 1) :=
  ⟨Metric.sphereHomeomorphOfLinearIsometryEquiv
    (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))⟩

/-- Embeddings of the ambient space carry cells to cells. -/
theorem isCell_image_iff {f : X → Y} (hf : IsEmbedding f) : IsCell k (f '' s) ↔ IsCell k s :=
  ⟨fun ⟨e⟩ => ⟨(hf.homeomorphImage s).trans e⟩, fun ⟨e⟩ => ⟨(hf.homeomorphImage s).symm.trans e⟩⟩

/-- Embeddings of the ambient space carry spheres to spheres. -/
theorem isSphere_image_iff {f : X → Y} (hf : IsEmbedding f) : IsSphere k (f '' s) ↔ IsSphere k s :=
  ⟨fun ⟨e⟩ => ⟨(hf.homeomorphImage s).trans e⟩, fun ⟨e⟩ => ⟨(hf.homeomorphImage s).symm.trans e⟩⟩

/-! ### Properties -/

/-- Cells are compact. -/
theorem isCompact_of_isCell (h : IsCell k s) : IsCompact s := by
  obtain ⟨e⟩ := h
  have := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 inferInstance

/-- Cells are contractible. -/
theorem contractibleSpace_of_isCell (h : IsCell k s) : ContractibleSpace s := by
  obtain ⟨e⟩ := h
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact e.contractibleSpace

/-- A sphere is not a cell, whatever the dimensions. -/
theorem not_isCell_of_isSphere (h : IsSphere k s) : ¬ IsCell l s := fun h' => by
  obtain ⟨e⟩ := h
  have := contractibleSpace_of_isCell h'
  exact Brouwer.not_contractibleSpace_sphere e.symm.contractibleSpace

/-- The unit circle of the plane is not a cell. -/
theorem not_isCell_circle : ¬ IsCell k (sphere (0 : ℂ) 1) :=
  not_isCell_of_isSphere isSphere_circle

/-- The empty set is not a cell. -/
theorem not_isCell_empty : ¬ IsCell k (∅ : Set X) := fun ⟨e⟩ =>
  (e.symm ⟨0, by simp⟩).2

/-- The open interval `(0, 1)` is not a cell. -/
theorem not_isCell_Ioo : ¬ IsCell k (Ioo (0 : ℝ) 1) := fun h => by
  have h₁ := (isCompact_of_isCell h).isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at h₁
  have h₂ : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := h₁ ▸ left_mem_Icc.2 zero_le_one
  exact lt_irrefl _ h₂.1

private theorem le_of_homeomorph
    (e : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin l)) 1) : k ≤ l := by
  classical
  have h := Brouwer.finrank_le_of_continuousOn_injOn (F := EuclideanSpace ℝ (Fin l))
    (U := ball (0 : EuclideanSpace ℝ (Fin k)) 1)
    (f := fun x => if hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 then
      (e ⟨x, hx⟩ : EuclideanSpace ℝ (Fin l)) else 0) isOpen_ball ⟨0, by simp⟩ ?_ ?_
  · simpa using h
  · refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.continuous).congr fun x => ?_
    simp only [Set.domRestrict, x.2, dif_pos]
    rfl
  · intro x hx y hy hxy
    have hx' := ball_subset_closedBall hx
    have hy' := ball_subset_closedBall hy
    simp only [hx', hy', dif_pos] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))

/-- The dimension of a cell is determined by the set. -/
theorem isCell_dim_unique (h : IsCell k s) (h' : IsCell l s) : k = l := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact le_antisymm (le_of_homeomorph (e.symm.trans e')) (le_of_homeomorph (e'.symm.trans e))

/-- The dimension of a sphere is determined by the set. -/
theorem isSphere_dim_unique (h : IsSphere k s) (h' : IsSphere l s) : k = l := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  have hk : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
  have hl : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (l + 1))) = l + 1) := ⟨by simp⟩
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let φ := e.symm.trans e'
  have := Brouwer.finrank_eq_of_mem_source (𝓡 k) (𝓡 l)
    (chartAt (EuclideanSpace ℝ (Fin k)) x)
    (φ.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin l)) (φ x)))
    (mem_chart_source _ x) (by simp)
  simpa using this

/-- In a Hausdorff space the `0`-spheres are the sets with two points. -/
theorem isSphere_zero_iff [T2Space X] : IsSphere 0 s ↔ ∃ x y, x ≠ y ∧ s = {x, y} := by
  classical
  let v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b := EuclideanSpace.sphereZeroHomeomorphBool v
  constructor
  · rintro ⟨e⟩
    let c : s ≃ Bool := (e.trans b).toEquiv
    refine ⟨c.symm true, c.symm false, fun h => ?_, ?_⟩
    · simpa using c.symm.injective (Subtype.ext h)
    · ext x
      constructor
      · intro hx
        have h : (c.symm (c ⟨x, hx⟩) : X) = x := by rw [c.symm_apply_apply]
        cases h' : c ⟨x, hx⟩ with
        | true => exact Or.inl (by rw [← h', h])
        | false => exact Or.inr (by rw [← h', h]; rfl)
      · rintro (rfl | rfl)
        · exact (c.symm true).2
        · exact (c.symm false).2
  · rintro ⟨x, y, hxy, rfl⟩
    have c : ({x, y} : Set X) ≃ Bool := Fintype.equivOfCardEq (by simp [hxy])
    exact ⟨c.toHomeomorphOfDiscrete.trans b.symm⟩

end Published2.InvarianceOfDomain.CellsSanity
