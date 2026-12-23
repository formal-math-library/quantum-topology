/-
Tests for images of graph claspers.
-/
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Manifold.Orientation.Sanity
import Canon.Published2.GraphClasper.Image

/-!
# Tests for images of graph claspers

The surface of the image is the image of the surface, and the image depends only on the values of
the map there.  For maps that embed the whole manifold it is the library's transport of graph
claspers.  The identity changes nothing, and images under composite maps are iterated images.  Solid
tori around the framed link of a clasper go over to solid tori around that of the image, and simple
claspers to simple ones. The Y-clasper of the 3-sphere is an image of the flat one, while a
reflection has no image.
-/

namespace Published2.GraphClasper.ImageSanity

open Clasper Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {γ : Set M} (G : Clasper.GraphClasper o γ)
  {o' : Manifold.Orientation I' M'} {γ' : Set M'} {φ : M → M'}

/-- The surface of the image is the image of the surface. -/
theorem carrier_image (h : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ φ U ∧
    InjOn φ U ∧ ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ)) :
    (image G o' γ' φ h).carrier = φ '' G.carrier := by
  simp only [Clasper.GraphClasper.carrier, image_union, image_iUnion]
  rfl

/-- For a smooth orientation-preserving embedding of the whole manifold the image is the library's
transport of graph claspers. -/
theorem image_eq_map (hφ : ContMDiff I I' ∞ φ) (hinj : Function.Injective φ)
    (hor : o.Preserves o' φ) (hint : ∀ x, φ x ∈ I'.interior M') (hγ : ∀ x, φ x ∈ γ' ↔ x ∈ γ) :
    image G o' γ' φ ⟨univ, isOpen_univ, subset_univ _, hφ.contMDiffOn, hinj.injOn,
      fun x _ => ⟨hint x, hor x, hγ x⟩⟩ = G.map o' γ' φ hφ hinj hor hint hγ := rfl

/-- The image depends only on the values of the map on the surface of the clasper. -/
theorem image_congr {ψ : M → M'}
    (hφ : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ φ U ∧ InjOn φ U ∧
      ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ))
    (hψ : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ ψ U ∧ InjOn ψ U ∧
      ∀ x ∈ U, ψ x ∈ I'.interior M' ∧ o.PreservesAt o' ψ x ∧ (ψ x ∈ γ' ↔ x ∈ γ))
    (h : EqOn φ ψ G.carrier) : image G o' γ' φ hφ = image G o' γ' ψ hψ := by
  unfold image
  congr 1
  · exact funext fun l => (h.mono fun x hx => Or.inl (Or.inl (Or.inl
      (mem_iUnion.2 ⟨l, hx⟩)))).image_eq
  · exact funext fun d => (h.mono fun x hx => Or.inl (Or.inl (Or.inr
      (mem_iUnion.2 ⟨d, hx⟩)))).image_eq
  · exact funext fun v => (h.mono fun x hx => Or.inl (Or.inr (mem_iUnion.2 ⟨v, hx⟩))).image_eq
  · exact funext fun e => (h.mono fun x hx => Or.inr (mem_iUnion.2 ⟨e, hx⟩)).image_eq

/-- The identity changes no graph clasper. -/
theorem image_id (h : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I ∞ id U ∧
    InjOn id U ∧ ∀ x ∈ U, id x ∈ I.interior M ∧ o.PreservesAt o id x ∧ (id x ∈ γ ↔ x ∈ γ)) :
    image G o γ id h = G := by
  cases G
  simp [image]

/-- The image of a simple graph clasper is simple, and only that. -/
theorem isSimple_image_iff (h : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ φ U ∧
    InjOn φ U ∧ ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ)) :
    (image G o' γ' φ h).IsSimple ↔ G.IsSimple := by
  obtain ⟨U, hU, hG, hφ, hinj, hor⟩ := id h
  refine forall_congr' fun d => ?_
  have hd : G.diskLeaf d ⊆ U := fun x hx => hG (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hx⟩))))
  have h1 : φ '' G.diskLeaf d ∩ γ' = φ '' (G.diskLeaf d ∩ γ) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (hor x (hd hx)).2.2.1 hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hγ⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hor x (hd hx)).2.2.2 hγ⟩
  show (∃ y, φ '' G.diskLeaf d ∩ γ' = {y}) ↔ ∃ x, G.diskLeaf d ∩ γ = {x}
  rw [h1]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hy.symm.subset rfl
    refine ⟨x, Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 hx)⟩
    exact hinj (hd hz.1) (hd hx.1) (hy.subset (mem_image_of_mem φ hz))
  · rintro ⟨x, hx⟩
    exact ⟨φ x, by rw [hx, image_singleton]⟩

/-- Solid tori around the framed link of a graph clasper, inside the neighbourhood that the map
embeds, are carried to solid tori around the framed link of the image. -/
theorem isSurgeryTube_image {U N : Set M} (hU : IsOpen U) (hG : G.carrier ⊆ U)
    (hφ : ContMDiffOn I I' ∞ φ U) (hinj : InjOn φ U)
    (hor : ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ))
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube N κ) (hN : N ⊆ U) :
    (image G o' γ' φ ⟨U, hU, hG, hφ, hinj, hor⟩).IsSurgeryTube (φ '' N) fun x => φ ∘ κ x := by
  obtain ⟨ends, twist, χ, hχ, rfl, h⟩ := hκ
  refine ⟨ends, twist, fun c => φ ∘ χ c, isAtlas_comp hχ hU (fun c p hp => hN
    (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩)) hφ hinj hor, ?_, fun x t w hw =>
      congrArg φ (h x t w hw)⟩
  rw [image_iUnion]
  exact iUnion_congr fun c => (image_comp φ (χ c) _).symm

/-- The image under a composite map is the image of the image. -/
theorem image_image_eq {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace H'' M''] [IsManifold I'' 1 M''] {o'' : Manifold.Orientation I'' M''}
    {γ'' : Set M''} {ψ : M' → M''}
    (hφ : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ φ U ∧ InjOn φ U ∧
      ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ))
    (hψ : ∃ U : Set M', IsOpen U ∧ (image G o' γ' φ hφ).carrier ⊆ U ∧ ContMDiffOn I' I'' ∞ ψ U ∧
      InjOn ψ U ∧ ∀ x ∈ U, ψ x ∈ I''.interior M'' ∧ o'.PreservesAt o'' ψ x ∧ (ψ x ∈ γ'' ↔ x ∈ γ'))
    (h : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I'' ∞ (ψ ∘ φ) U ∧ InjOn (ψ ∘ φ) U ∧
      ∀ x ∈ U, (ψ ∘ φ) x ∈ I''.interior M'' ∧ o.PreservesAt o'' (ψ ∘ φ) x ∧
        ((ψ ∘ φ) x ∈ γ'' ↔ x ∈ γ)) :
    image G o'' γ'' (ψ ∘ φ) h = image (image G o' γ' φ hφ) o'' γ'' ψ hψ := by
  unfold image
  congr 1 <;> exact funext fun _ => Set.image_comp ψ φ _

end General

/-- **Example.**  The Y-clasper of the 3-sphere is the image of the flat Y-clasper of `ℝ × ℂ` under
the inverse stereographic projection. -/
theorem image_flatY : image (flatY ∅ (fun _ _ _ => id) (fun _ _ => id))
    (Manifold.sphereOrientation 3) ∅ modelToSphere ⟨univ, isOpen_univ, subset_univ _,
      contMDiff_modelToSphere.contMDiffOn, injective_modelToSphere.injOn, fun x _ => ⟨by
        rw [ModelWithCorners.interior_eq_univ]
        exact mem_univ _, preserves_modelToSphere x, Iff.rfl⟩⟩ = sphereY := rfl

/-- **Non-example.**  A graph clasper of `ℝ × ℂ` that is not empty has no image under the reflection
in the plane of height `0`, which reverses the orientation. -/
theorem not_exists_reflection {γ γ' : Set (ℝ × ℂ)} (G : Clasper.GraphClasper stdOr γ)
    (hG : G.carrier.Nonempty) : ¬ ∃ U : Set (ℝ × ℂ), IsOpen U ∧ G.carrier ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Prod.map Neg.neg id) U ∧
      InjOn (Prod.map Neg.neg id) U ∧ ∀ x ∈ U,
        (Prod.map Neg.neg id x : ℝ × ℂ) ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) ∧
        stdOr.PreservesAt stdOr (Prod.map Neg.neg id) x ∧ (Prod.map Neg.neg id x ∈ γ' ↔ x ∈ γ) := by
  rintro ⟨U, -, hU, -, -, h⟩
  obtain ⟨x, hx⟩ := hG
  have h1 := (Manifold.Orientation.preservesAt_ofModel_self_iff _ _ _).1 (h x (hU hx)).2.1
  have h2 : HasFDerivAt (Prod.map Neg.neg id : ℝ × ℂ → ℝ × ℂ)
      ((-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)) x :=
    ((-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)).hasFDerivAt
  have h3 : (((-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ) :
      ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
    LinearMap.prodMap (-LinearMap.id) LinearMap.id := rfl
  rw [h2.fderiv, h3, LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ,
    LinearMap.det_smul, LinearMap.det_id] at h1
  norm_num at h1

end Published2.GraphClasper.ImageSanity
