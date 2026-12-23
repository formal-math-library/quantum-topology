/-
Tests for the homomorphisms of skein algebras induced by inclusions of marked surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Published2.MarkedSkein.Inclusion

/-!
# Inclusions of marked surfaces and their skein algebras: tests

The homomorphisms are determined by their values on links, and they depend functorially on the
inclusion. The skein algebra of a surface without marked points embeds in the reduced skein algebra
of the surface with marked points. A summand of a disjoint union of marked surfaces is an example of
an inclusion.
-/

namespace Published2.MarkedSkein.InclusionSanity

open scoped Manifold ContDiff
open Set Function Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {F'' : Type*} [TopologicalSpace F''] [ChartedSpace H'' F''] [IsManifold I'' ∞ F'']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {o'' : Manifold.Orientation I'' F''} {B : Set F} {B' : Set F'} {B'' : Set F''}
  {j : F → F'} {k : F' → F''} {R : Type*} [CommRing R] {A : Rˣ}
  (h : IsMarkedInclusion o o' B B' j)
  (hb : ∀ b ∈ B, ∀ x ∈ connectedComponentIn (I.boundary F) b,
    j x ∈ I'.boundary F' ∧ (j x ∈ B' → x ∈ B))

/-- **The values.** The class of a link goes to the class of its image. -/
theorem inclusionMap_mk {L : MarkedLink I B} {L' : MarkedLink I' B'}
    (hL : L'.1 = Prod.map j id '' L.1) :
    inclusionMap h hb R A (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o' R A L' :=
  (exists_algHom_image h hb R A).choose_spec.1 L L' hL

/-- The values on the reduced skein algebra. -/
theorem reducedInclusionMap_mk {L : MarkedLink I B} {L' : MarkedLink I' B'}
    (hL : L'.1 = Prod.map j id '' L.1) :
    reducedInclusionMap h hb R A (ReducedSkeinAlgebra.proj o B R A (MarkedSkeinModule.mk o R A L)) =
      ReducedSkeinAlgebra.proj o' B' R A (MarkedSkeinModule.mk o' R A L') :=
  congrArg (ReducedSkeinAlgebra.proj o' B' R A) (inclusionMap_mk h hb hL)

/-- A homomorphism with these values on the links is the induced one. -/
theorem eq_inclusionMap (φ : MarkedSkeinModule o B R A →ₐ[R] MarkedSkeinModule o' B' R A)
    (hφ : ∀ (L : MarkedLink I B) (L' : MarkedLink I' B'), L'.1 = Prod.map j id '' L.1 →
      φ (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o' R A L') :
    φ = inclusionMap h hb R A :=
  AlgHom.toLinearMap_injective (LinearMap.ext_on_range (MarkedSkeinModule.span_range_mk o R A)
    fun L => (hφ L ⟨_, isMarkedLink_image h hb L.2⟩ rfl).trans (inclusionMap_mk h hb rfl).symm)

/-- The identity induces the identity. -/
theorem inclusionMap_id (h : IsMarkedInclusion o o B B id)
    (hb : ∀ b ∈ B, ∀ x ∈ connectedComponentIn (I.boundary F) b,
      id x ∈ I.boundary F ∧ (id x ∈ B → x ∈ B)) :
    inclusionMap h hb R A = AlgHom.id R _ :=
  (eq_inclusionMap h hb _ fun L L' hL => congrArg (MarkedSkeinModule.mk o R A)
    (Subtype.ext (by rw [hL, Prod.map_id, image_id]))).symm

/-- A composite induces the composite. -/
theorem inclusionMap_comp (h' : IsMarkedInclusion o' o'' B' B'' k)
    (hb' : ∀ b ∈ B', ∀ x ∈ connectedComponentIn (I'.boundary F') b,
      k x ∈ I''.boundary F'' ∧ (k x ∈ B'' → x ∈ B')) (h'' : IsMarkedInclusion o o'' B B'' (k ∘ j))
    (hb'' : ∀ b ∈ B, ∀ x ∈ connectedComponentIn (I.boundary F) b,
      (k ∘ j) x ∈ I''.boundary F'' ∧ ((k ∘ j) x ∈ B'' → x ∈ B)) :
    inclusionMap h'' hb'' R A = (inclusionMap h' hb' R A).comp (inclusionMap h hb R A) :=
  (eq_inclusionMap h'' hb'' _ fun L L' hL => (congrArg (inclusionMap h' hb' R A)
    (inclusionMap_mk h hb (L' := ⟨_, isMarkedLink_image h hb L.2⟩) rfl)).trans
      (inclusionMap_mk h' hb' (hL.trans (by rw [image_image]; rfl)))).symm

/-- **Unmarked surfaces.** The skein algebra of a surface is a subalgebra of the reduced skein
algebra of the surface with marked points. -/
theorem injective_reducedInclusionMap [T2Space F] (h : IsMarkedInclusion o o ∅ B id)
    (hb : ∀ b ∈ (∅ : Set F), ∀ x ∈ connectedComponentIn (I.boundary F) b,
      id x ∈ I.boundary F ∧ (id x ∈ B → x ∈ (∅ : Set F))) :
    Injective (reducedInclusionMap h hb R A) := by
  obtain ⟨ρ, hρ, hρ0⟩ := MarkedSkeinModule.exists_retraction o R A B
  obtain ⟨σ, hσ⟩ := MarkedSkeinModule.exists_linearMap_skeinAlgebra o R A (∅ : Set F)
  have key : (σ.comp ρ).comp (inclusionMap h hb R A).toLinearMap = LinearMap.id :=
    LinearMap.ext_on_range (MarkedSkeinModule.span_range_mk o R A) fun L =>
      (congrArg (σ.comp ρ) (inclusionMap_mk h hb (L' := L.toFramedLink.toMarkedLink B)
        (by rw [Prod.map_id, image_id]; rfl))).trans
        ((congrArg σ (hρ _ L.toFramedLink rfl)).trans (hσ _ L rfl))
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 : inclusionMap h hb R A x ∈ boundaryParallelSubmodule o B R A :=
    Ideal.Quotient.eq_zero_iff_mem.1 hy
  have h2 : boundaryParallelSubmodule o B R A ≤ LinearMap.ker ρ := Submodule.span_le.2 (by
    rintro _ ⟨L, hL, rfl⟩
    exact hρ0 L hL.inter_boundary_nonempty)
  have h3 : x = 0 := (LinearMap.congr_fun key x).symm.trans
    ((congrArg σ (h2 h1)).trans (map_zero σ))
  exact (congrArg _ h3).trans (map_zero _)

omit [FiniteDimensional ℝ E] in
/-- **Summands.** A summand of a disjoint union of marked surfaces is included in it, and its
boundary goes to the boundary. -/
theorem isMarkedInclusion_inl {F₂ : Type*} [TopologicalSpace F₂] [ChartedSpace H F₂]
    [IsManifold I ∞ F₂] (o : Manifold.Orientation I F) (o₂ : Manifold.Orientation I F₂) (B : Set F)
    (B₂ : Set F₂) : IsMarkedInclusion o (o.sum o₂) B (Sum.inl '' B ∪ Sum.inr '' B₂) Sum.inl ∧
      ∀ b ∈ B, ∀ x ∈ connectedComponentIn (I.boundary F) b, Sum.inl x ∈ I.boundary (F ⊕ F₂) ∧
        (Sum.inl x ∈ Sum.inl '' B ∪ Sum.inr '' B₂ → x ∈ B) := by
  have hB (x : F) : (Sum.inl x : F ⊕ F₂) ∈ Sum.inl '' B ∪ Sum.inr '' B₂ ↔ x ∈ B := by simp
  have hd (x : F) (hx : x ∈ I.boundary F) : (Sum.inl x : F ⊕ F₂) ∈ I.boundary (F ⊕ F₂) := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inl ⟨x, hx, rfl⟩
  refine ⟨⟨ContMDiff.inl, Sum.inl_injective, Manifold.Orientation.preserves_inl o o₂,
    fun x hx => (hB x).2 hx, fun x _ hx => hd x hx, fun x hx y hy hxy => ?_⟩, fun b _ x hx =>
    ⟨hd x (connectedComponentIn_subset _ _ hx), (hB x).1⟩⟩
  have hc := (isPreconnected_connectedComponentIn (F := Sum.inl '' B ∪ Sum.inr '' B₂)
    (x := (Sum.inl x : F ⊕ F₂)))
  have hx' := mem_connectedComponentIn ((hB x).2 hx)
  refine connectedComponentIn_eq ((hc.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl
    (hc.subset_isClopen isClopen_range_inl ⟨_, hx', mem_range_self x⟩)).subset_connectedComponentIn
      hx' (fun z hz => (hB z).1 (connectedComponentIn_subset _ _ hz)) ?_)
  exact hxy ▸ mem_connectedComponentIn ((hB y).2 hy)

end Published2.MarkedSkein.InclusionSanity
