/-
The union of skeins in finitely many disjoint pieces of an oriented manifold.
-/
import Canon.Lemmas.Links2.SkeinUnion.Family

/-!
# Unions of skeins in finitely many pieces

Let finitely many oriented manifolds `M i` be embedded in `N` so that they meet at most along their
boundaries.  Framed links `L i` of the pieces form a framed link of `N`, and its class is
multilinear in the classes of the `L i`.  If the pieces are tubes around the components of a framed
link, this map puts skeins of solid tori on the components.

## Main definitions

* `Published2.SkeinUnion.unionFamily`: the multilinear map `([L i])ᵢ ↦ [⋃ i, j i (L i)]`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.SkeinUnion

open Skein

variable {κ : Type*} [Finite κ] {E : κ → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {H : κ → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : κ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N] {o : ∀ i, Manifold.Orientation (I i) (M i)}
  {o' : Manifold.Orientation I' N}

/-- The **union of skeins in finitely many pieces**: for orientation-preserving embeddings
`j i : M i → N` of finitely many oriented manifolds whose images meet in common boundary points
only, the multilinear map of Kauffman bracket skein modules which sends the classes of framed links
`L i` of the manifolds `M i` to the class of the framed link `⋃ i, j i (L i)` of `N`.

See more: detcherry-kalfagianni-yang-tv-volume p.5
See more: przytycki-fundamentals-kbsm p.5
Convention: in the first source the pieces are solid tori, tubes around the components of a framed link in the 3-sphere, and the value is the bracket; here they are any oriented manifolds, disjoint or glued along parts of their boundaries, and the value is a skein. -/
def unionFamily (R : Type*) [CommRing R] (A : Rˣ) {j : ∀ i, M i → N}
    (hj : ∀ i, ContMDiff (I i) I' ∞ (j i)) (hinj : ∀ i, Injective (j i))
    (ho : ∀ i, (o i).Preserves o' (j i))
    (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i)) :
    MultilinearMap R (fun i => SkeinModule (o i) R A) (SkeinModule o' R A) :=
  let union (L : ∀ i, FramedLink (I i) (M i)) : FramedLink I' N :=
    ⟨⋃ i, j i '' (L i : Set (M i)), exists_bands_iUnion hj hinj ho hd L⟩
  liftFamily (fun L => SkeinModule.mk o' R A (union L))
    (isSkeinFunction_iUnion hj hinj ho hd (u := union) fun _ => rfl)

end Published2.SkeinUnion
