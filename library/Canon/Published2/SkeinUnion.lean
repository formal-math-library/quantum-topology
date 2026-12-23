/-
The union of skeins in disjoint pieces of an oriented manifold.
-/
import Canon.Lemmas.Links2.SkeinUnion

/-!
# Unions of skeins

An embedding `j : M → N` of oriented manifolds carries the framed links of `M` to framed links of
`N`.  Together with a fixed framed link `K` outside the image they form framed links `j(L) ∪ K` of
`N`, and `L ↦ [j(L) ∪ K]` respects isotopy and the skein relations: it is a linear map of Kauffman
bracket skein modules.  If two pieces `M₁` and `M₂` of `N` meet at most along their boundaries, both
links may vary, and `(L₁, L₂) ↦ [j₁(L₁) ∪ j₂(L₂)]` is a bilinear map.

## Main definitions

* `Published2.SkeinUnion.unionMap`: the linear map `[L] ↦ [j(L) ∪ K]`.
* `Published2.SkeinUnion.unionPairing`: the bilinear map `([L₁], [L₂]) ↦ [j₁(L₁) ∪ j₂(L₂)]`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.SkeinUnion

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] [IsManifold I' ∞ N] [T2Space N]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I₁ M₁} {o₂ : Manifold.Orientation I₂ M₂}
  {o' : Manifold.Orientation I' N}

/-- The **union with a fixed framed link**: for an orientation-preserving embedding `j : M → N` of
oriented manifolds and a framed link `K` of `N` outside the image of `j`, the linear map of Kauffman
bracket skein modules which sends the class of a framed link `L` of `M` to the class of the framed
link `j(L) ∪ K` of `N`.

See more: przytycki-fundamentals-kbsm p.5
See more: gmw-integral-bases-tqft p.8
Convention: an embedding is given as a smooth injective map which preserves orientations; the manifolds are oriented smooth manifolds of any dimension, as for `Skein.SkeinModule`. -/
def unionMap (R : Type*) [CommRing R] (A : Rˣ) {j : M → N} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) (K : FramedLink I' N)
    (hK : Disjoint (range j) (K : Set N)) : SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
  have h := isSkeinFunction_union hj hinj ho hK fun _ => rfl
  SkeinModule.lift o R A
    (fun L => SkeinModule.mk o' R A
      ⟨j '' (L : Set M) ∪ (K : Set N), exists_bands_image_union hj hinj ho hK L⟩)
    h.1 h.2.1 h.2.2

/-- The **union pairing**: for orientation-preserving embeddings `j₁ : M₁ → N` and `j₂ : M₂ → N` of
oriented manifolds whose images meet in common boundary points only, the bilinear map of Kauffman
bracket skein modules which sends the classes of a framed link `L₁` of `M₁` and of a framed link
`L₂` of `M₂` to the class of the framed link `j₁(L₁) ∪ j₂(L₂)` of `N`.

See more: berest-samuelson-double-affine-hecke p.13
See more: gilmer-masbaum-integral-lattices-tqft p.16
Convention: the two pieces are disjoint or glued along parts of their boundaries, and need not cover `N`; an embedding is given as a smooth injective map which preserves orientations; links have no ends on the boundary. -/
def unionPairing (R : Type*) [CommRing R] (A : Rˣ) {j₁ : M₁ → N} {j₂ : M₂ → N}
    (h₁ : ContMDiff I₁ I' ∞ j₁) (hinj₁ : Injective j₁) (ho₁ : o₁.Preserves o' j₁)
    (h₂ : ContMDiff I₂ I' ∞ j₂) (hinj₂ : Injective j₂) (ho₂ : o₂.Preserves o' j₂)
    (hd : ∀ x₁ x₂, j₁ x₁ = j₂ x₂ → x₁ ∈ I₁.boundary M₁ ∧ x₂ ∈ I₂.boundary M₂) :
    SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule o' R A :=
  have image₂ (L₂ : FramedLink I₂ M₂) := FramedLink.exists_bands_image_of_preserves h₂ hinj₂ ho₂ L₂
  have hK₂ (L₂ : FramedLink I₂ M₂) := disjoint_range_image (fun x₂ x₁ h => (hd x₁ x₂ h.symm).2) L₂
  lift₂ (fun L₁ L₂ => SkeinModule.mk o' R A ⟨j₁ '' (L₁ : Set M₁) ∪ j₂ '' (L₂ : Set M₂),
      exists_bands_image_union (K := ⟨_, image₂ L₂⟩) h₁ hinj₁ ho₁ (hK₂ L₂) L₁⟩)
    (fun L₂ => isSkeinFunction_union (K := ⟨_, image₂ L₂⟩) h₁ hinj₁ ho₁ (hK₂ L₂) fun _ => rfl)
    (fun L₁ => isSkeinFunction_union
      (K := ⟨_, FramedLink.exists_bands_image_of_preserves h₁ hinj₁ ho₁ L₁⟩) h₂ hinj₂ ho₂
      (disjoint_range_image (fun x₁ x₂ h => (hd x₁ x₂ h).1) L₁) fun _ => union_comm _ _)

end Published2.SkeinUnion
