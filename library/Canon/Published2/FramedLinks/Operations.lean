/-
Disjoint unions and images of framed links.
-/
import Canon.Lemmas.Links2.FramedLinks.Image

/-!
# Operations on framed links

A framed link in a manifold `M` is a finite union of disjoint embedded annuli
(`Skein.FramedLink`).  Skein modules are spanned by the isotopy classes of framed links; their
relations and products use disjoint unions, and an embedding of manifolds induces a homomorphism
because it carries framed links to framed links and isotopic ones to isotopic ones.

## Main definitions

* `Published2.FramedLinks.disjointUnion L₁ L₂ h`: the disjoint union of two framed links.
* `Published2.FramedLinks.pushforward L f`: the image of `L` under a map that embeds a
  neighbourhood of it.
* `Published2.FramedLinks.classMap f`: the map of isotopy classes induced by an embedding.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.FramedLinks

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The **disjoint union** `L₁ ⊔ L₂` of two framed links in `M` that have no point in common: the
framed link whose components are the components of `L₁` and those of `L₂`.

See more: bullock-przytycki-multiplicative p.2
See more: le-roots-of-unity p.1
Convention: framed links are subsets made of annuli, unoriented and with unnumbered components; they are disjoint when their annuli are, which disjoint core curves attain after narrowing the annuli. -/
def disjointUnion (L₁ L₂ : FramedLink I M) (h : Disjoint (L₁ : Set M) L₂) : FramedLink I M where
  isManifold := L₁.isManifold
  t2Space := L₁.t2Space
  carrier := L₁ ∪ L₂
  exists_bands := by
    obtain ⟨n₁, b₁, hb₁, h₁⟩ := L₁.exists_bands
    obtain ⟨n₂, b₂, hb₂, h₂⟩ := L₂.exists_bands
    change (L₁ : Set M) = _ at h₁
    change (L₂ : Set M) = _ at h₂
    rw [h₁, h₂] at h ⊢
    exact ⟨n₁ + n₂, Fin.append b₁ b₂, hb₁.append hb₂ h, (bandSet_append b₁ b₂).symm⟩

/-- The **image** `f(L)` of the framed link `L` in `M` under a map `f : M → M'` which embeds a
neighbourhood of `L` in the interior of `M'`: `f` is smooth near `L`, injective on `L`, its
differentials at the points of `L` are injective, and it sends these points to interior points.
An embedding of manifolds of the same dimension carries every framed link to one in this way.

See more: bullock-przytycki-multiplicative p.2
See more: przytycki-fundamentals-kbsm p.5
Convention: the image is that of the annuli, so the framing is carried by the differential of `f`; the map need be an embedding near the link only, and orientations play no part. -/
def pushforward [IsManifold I' ∞ M'] [T2Space M'] (L : FramedLink I M) (f : M → M')
    (hf : ∀ᶠ x in 𝓝ˢ (L : Set M), ContMDiffAt I I' ∞ f x) (hinj : InjOn f L)
    (hd : ∀ x ∈ L, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x ∈ L, I'.IsInteriorPoint (f x)) : FramedLink I' M' where
  carrier := f '' L
  exists_bands := exists_bands_image_of_eventually L hf hinj hd hint

/-- The **map of isotopy classes induced by an embedding** `f : M → M'`: it sends the class of a
framed link `L` of `M` to the class of its image `f(L)`.  The map `f` is smooth and injective, its
differentials are injective, and it sends interior points to interior points.

See more: bullock-przytycki-multiplicative p.2
See more: przytycki-fundamentals-kbsm p.5
Convention: defined for injective immersions of manifolds of any dimensions that send the interior to the interior, as embeddings of 3-manifolds do; orientations play no part for the classes. -/
def classMap [IsManifold I' ∞ M'] [T2Space M'] (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x, I.IsInteriorPoint x → I'.IsInteriorPoint (f x)) :
    LinkClass I M → LinkClass I' M' :=
  Quotient.map
    (fun L =>
      { carrier := f '' L
        exists_bands := exists_bands_image_of_eventually L (.of_forall hf) hinj.injOn
          (fun x _ => hd x) fun x hx => hint x (isInteriorPoint_of_mem hx) })
    fun _ _ h => isotopicB_image hf hinj hd hint h rfl rfl

end Published2.FramedLinks
