/-
Images of framed links, and the homomorphisms of skein modules induced by embeddings.
-/
import Canon.Skein.Module
import Canon.Skein.Cable
import Canon.Lemmas.Skein.ImageClass

/-!
# Homomorphisms of skein modules induced by embeddings

An orientation-preserving embedding `j : M → M'` of oriented 3-manifolds sends framed links of
`M` to framed links of `M'`, isotopic links to isotopic links and skein triples to skein triples,
so it induces a homomorphism of Kauffman bracket skein modules `[L] ↦ [j(L)]`.  More generally,
for a framed link `L'` of `M'` which does not meet the range of `j` there is the homomorphism
`[L] ↦ [j(L) ∪ L']`.

The induced homomorphism is the map of the quotients given by `L ↦ [j(L)]`; that this assignment
respects isotopy and the skein relations is proved in `Canon.Lemmas.Skein.ImageClass`.  The
definitions here are total: the induced homomorphism is zero for a map that is not a smooth
injective orientation-preserving map, and the homomorphism `[L] ↦ [j(L) ∪ L']` is characterised
by its values on the classes of framed links, with the value zero when no map has these values.

## Main definitions

* `Skein.FramedLink.map j L`: the image of the framed link `L` under `j`.
* `Skein.FramedLink.union L L'`: the union of two framed links.
* `Skein.SkeinModule.map o o' R A j`: the homomorphism `[L] ↦ [j(L)]`.
* `Skein.SkeinModule.unionRight o o' R A j L'`: the homomorphism `[L] ↦ [j(L) ∪ L']`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The image of a framed link `L` of `M` under a map `j : M → M'`: the framed link of `M'` whose
underlying subset is the image `j '' L`.  This image is again a union of disjoint embedded
annuli in the interior when `j` is a smooth injective map with injective differentials that sends
interior points to interior points, in particular when `j` is an embedding of manifolds of the
same dimension; for a map `j` such that `j '' L` is not of this kind, the value is the empty
link. -/
def FramedLink.map [T2Space M'] [IsManifold I' ∞ M'] (j : M → M') (L : FramedLink I M) : FramedLink
    I' M' :=
  FramedLink.ofSet I' (j '' (L : Set M))

/-- The union of two framed links `L` and `L'` of `M`: the framed link whose underlying subset is
`L ∪ L'`.  This is a framed link when `L` and `L'` are disjoint; if the union is not a union of
disjoint embedded annuli, the value is the empty link. -/
def FramedLink.union [T2Space M] [IsManifold I ∞ M] (L L' : FramedLink I M) : FramedLink I M :=
  FramedLink.ofSet I ((L : Set M) ∪ (L' : Set M))

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']

open Classical in
/-- The homomorphism of Kauffman bracket skein modules induced by an orientation-preserving
embedding `j : M → M'` of oriented manifolds: the linear map sending the class of every framed
link `L` of `M` to the class of its image `j(L)` in `M'`.  An orientation-preserving embedding
of manifolds of the same dimension is a smooth injective map that preserves the orientations
(`Manifold.Orientation.Preserves`, which includes that the differentials are invertible).  For
such a map `j` the image `j '' L` of a framed link is the underlying set of a framed link of
`M'`, isotopic framed links have isotopic images, and skein triples and unions with a trivial
framed knot go to skein triples and to such unions; so `L ↦ [j(L)]` respects the skein
relations, and the induced homomorphism is the map of the quotients that it defines.  For every
other map `j` the value is zero.

See more: przytycki-fundamentals-kbsm p.5
See more: bullock-przytycki-multiplicative p.2
Convention: defined for every map `j` of oriented manifolds of any dimension: for a smooth injective orientation-preserving map it is the map of the quotients given by sending each framed link to its image, which respects the skein relations; for every other map the value is zero. -/
def SkeinModule.map [T2Space M'] (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
    (R : Type*) [CommRing R] (A : Rˣ) (j : M → M') :
    SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
  if h : ContMDiff I I' ∞ j ∧ Function.Injective j ∧ o.Preserves o' j then
    SkeinModule.lift o R A
      (fun L => SkeinModule.mk o' R A
        ⟨j '' (L : Set M), FramedLink.exists_bands_image_of_preserves h.1 h.2.1 h.2.2 L⟩)
      (fun L L₁ hL => SkeinModule.mk_image_eq_of_isotopic h.1 h.2.1 h.2.2 L L₁ hL _ _ rfl rfl)
      (fun Lp L0 Li hL =>
        SkeinModule.mk_image_skeinTriple h.1 h.2.1 h.2.2 Lp L0 Li hL _ _ _ rfl rfl rfl)
      (fun L L₁ hL => SkeinModule.mk_image_trivialUnion h.1 h.2.1 h.2.2 L L₁ hL _ _ rfl rfl)
  else 0

open Classical in
/-- The homomorphism of Kauffman bracket skein modules given by an embedding `j : M → M'` of
oriented manifolds together with a fixed framed link `L'` of `M'` outside the range of `j`: the
linear map sending the class of every framed link `L` of `M` to the class of the framed link
`j(L) ∪ L'` of `M'`.  Such a linear map exists when `j` is an orientation-preserving embedding
whose range does not meet `L'`, and it is then unique.  When no such linear map exists, the value
is zero. -/
def SkeinModule.unionRight [T2Space M'] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I' M')
    (R : Type*) [CommRing R] (A : Rˣ) (j : M → M') (L' : FramedLink I' M') :
    SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
  if h : ∃ f : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ L : FramedLink I M,
        f (SkeinModule.mk o R A L) = SkeinModule.mk o' R A ((L.map j).union L')
  then h.choose else 0

end Skein
