/-
Tests for the maps of a Dehn filling.
-/
import Canon.Published2.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Topology.CliffordSplitting
import Canon.Lemmas.Links2.DehnFilling.GluedSpace

/-!
# Tests for `Published2.DehnFilling.IsFillingBy`

* The spaces `M` with such maps are exactly the Dehn fillings of the library.
* The three-sphere is the solid torus filled along its longitude, by the two solid tori of the
  Clifford splitting; the same maps are no filling along the meridian.
* The given solid tori are the ones attached: their interior points make up the space outside `N`,
  and the slopes bound their meridian discs.
* Two fillings along the same tori and slopes are homeomorphic by a map that respects `N`.
* Without tori the map of `N` is a homeomorphism; the circle is not a filling of itself.
* The space that the library glues from a 3-manifold and solid tori is a filling by its inclusions.
-/

namespace Published2.DehnFilling.Sanity

open Metric Topology Manifold3

section Properties

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {T : ι → Set N} {c : ι → Circle → N} {j : N → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M}

/-- Comparison. The space `M` is a Dehn filling of `N` exactly if some maps exhibit it as one. -/
theorem isDehnFilling_iff : IsDehnFilling N T c M ↔ ∃ j g, IsFillingBy (M := M) T c j g :=
  ⟨fun ⟨hN, hT, j, g, h⟩ => ⟨j, g, hN, hT, h⟩, fun ⟨j, g, hN, hT, h⟩ => ⟨hN, hT, j, g, h⟩⟩

/-- Property. The given solid tori are attached: the points of the filled space outside the image of
`N` are the images of the interior points of the solid tori. -/
theorem compl_range_eq (h : IsFillingBy T c j g) :
    (Set.range j)ᶜ = ⋃ i, g i '' {x | ‖(x.1 : ℂ)‖ < 1} := by
  obtain ⟨-, -, -, hg, -, hcov, hint, hbd, -⟩ := h
  refine Set.ext fun y => ⟨fun hy => ?_, fun hy hyj => ?_⟩
  · obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 ((hcov.ge (Set.mem_univ y)).resolve_left hy)
    refine Set.mem_iUnion.2 ⟨i, x, (mem_closedBall_zero_iff.1 x.1.2).lt_of_ne fun hx => ?_, rfl⟩
    exact hy ((hint i).ge ((hbd i).le ⟨x, hx, rfl⟩)).1
  · obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨x', hx', e⟩ := (hbd i).ge ((hint i).le ⟨hyj, Set.mem_range_self x⟩)
    rw [(hg i).injective e] at hx'
    exact hx.ne hx'

/-- Property. Each slope curve bounds an embedded disc in the filled space whose interior lies
outside the image of `N`: the meridian disc of the solid torus that is attached. -/
theorem exists_disc (h : IsFillingBy T c j g) (i : ι) :
    Topology.IsEmbedding (fun z => g i (z, 1)) ∧
      (∀ u : Circle, g i (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, 1) = j (c i u)) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → g i (z, 1) ∉ Set.range j := by
  refine ⟨(h.isGluing.2.1 i).isEmbedding.comp (isEmbedding_prodMkLeft 1), h.isGluing.2.2.2.2.2.2 i,
    fun z hz => (compl_range_eq h).ge (Set.mem_iUnion.2 ⟨i, _, hz, rfl⟩)⟩

/-- Uniqueness. Two fillings of `N` along the same tori with the same slopes are homeomorphic, by
a homeomorphism that respects the inclusions of `N`. -/
theorem exists_homeomorph {M' : Type*} [TopologicalSpace M'] {j' : N → M'}
    {g' : ι → closedBall (0 : ℂ) 1 × Circle → M'} (h : IsFillingBy T c j g)
    (h' : IsFillingBy T c j' g') : ∃ e : M ≃ₜ M', ∀ y, e (j y) = j' y := by
  obtain ⟨e, he, -⟩ := h.isGluing.exists_homeomorph h'.isGluing
  exact ⟨e, he⟩

/-- Degenerate case. Without tori the map of the 3-manifold `N` is a homeomorphism. -/
theorem isFillingBy_iff_isHomeomorph_of_isEmpty [IsEmpty ι] :
    IsFillingBy T c j g ↔ TopManifold.IsTopologicalManifold 3 N ∧ IsHomeomorph j := by
  refine ⟨fun ⟨hN, _, hj, _, _, hcov, _⟩ => ⟨hN, ?_⟩, fun ⟨hN, hj⟩ =>
    ⟨hN, isEmptyElim, hj.isClosedEmbedding, isEmptyElim, isEmptyElim, ?_, isEmptyElim, isEmptyElim,
      isEmptyElim⟩⟩
  · rw [Set.iUnion_of_empty, Set.union_empty, Set.range_eq_univ] at hcov
    exact (hj.isEmbedding.toHomeomorphOfSurjective hcov).isHomeomorph
  · simp [hj.surjective.range_eq]

end Properties

section Examples

/-- Example. The three-sphere is the solid torus `D² × S¹` filled along its longitude `{1} × S¹`:
the two solid tori are the parts `|a| ≤ |b|` and `|b| ≤ |a|` of the unit sphere of `ℂ²`. -/
theorem isFillingBy_sphere :
    IsFillingBy (fun _ : Unit => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩, u)) Complex.cliffordInner
      (fun _ => Complex.cliffordOuter) := by
  have h : IsDehnFillingGluing Complex.cliffordInner (fun _ : Unit => Complex.cliffordOuter)
      (fun _ => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩, u)) :=
    ⟨Complex.isClosedEmbedding_cliffordInner, fun _ => Complex.isClosedEmbedding_cliffordOuter,
      fun i k hik => absurd (Subsingleton.elim i k) hik, by
        rw [Set.iUnion_const]
        exact Complex.range_cliffordInner_union,
      fun _ => Complex.range_cliffordInner_inter, fun _ => by
        rw [← Complex.range_cliffordInner_inter, ← Complex.range_cliffordInner_inter'],
      fun _ u =>
        (Complex.cliffordInner_eq_cliffordOuter_iff.2 ⟨norm_one, rfl, Circle.coe_one⟩).symm⟩
  exact ⟨h.isDehnFilling_solidTorus.1, h.isDehnFilling_solidTorus.2.1, h⟩

/-- Non-example. The same maps do not exhibit the three-sphere as the solid torus filled along its
meridian. -/
theorem not_isFillingBy_sphere_meridian :
    ¬ IsFillingBy (fun _ : Unit => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) Complex.cliffordInner (fun _ => Complex.cliffordOuter) := by
  rintro ⟨-, -, -, -, -, -, -, -, hmer⟩
  have h := (Complex.cliffordInner_eq_cliffordOuter_iff.1 (hmer () (-1)).symm).2.1
  simp only [solidTorusMeridian, Circle.coe_neg, Circle.coe_one] at h
  norm_num at h

/-- Non-example. Only 3-manifolds are filled: the circle is not a filling of itself, not even one
without solid tori. -/
theorem not_isFillingBy_circle :
    ¬ IsFillingBy (fun i : Empty => i.elim) (fun i => i.elim) (id : Circle → Circle)
      (fun i => i.elim) := fun h =>
  absurd (h.isTopologicalManifold.dim_unique TopManifold.isTopologicalManifold_circle) (by decide)

end Examples

/-- The space glued from the 3-manifold `S` and solid tori is a filling of `S` by its inclusions. -/
theorem isFillingBy_glued {S ι : Type*} [TopologicalSpace S] [Finite ι]
    {b : ι → C(Circle × Circle, S)} (hS : TopManifold.IsTopologicalManifold 3 S)
    (hb : Function.Injective fun p : Σ _ : ι, Circle × Circle => b p.1 p.2)
    (hT : ∀ i, ∃ x ∈ TopManifold.boundary 3 S,
      Set.range (b i) = connectedComponentIn (TopManifold.boundary 3 S) x) :
    IsFillingBy (fun i => Set.range (b i)) (fun i u => b i (1, u)) (_root_.DehnFilling.ofSpace b)
      fun i p => _root_.DehnFilling.ofSolidTorus b i p.swap :=
  isFillingBy_ofSpace hS hb hT

end Published2.DehnFilling.Sanity
