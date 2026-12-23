/-
The linear map of skein modules of a ribbon category that an embedding of manifolds induces.
-/
import Canon.Lemmas.Links2.RibbonSkein.Embedding
import Canon.Published2.RibbonSkein.Relations

/-!
# Functoriality of the skein module of a ribbon category

An orientation-preserving embedding `φ : M → M'` of oriented 3-manifolds carries ribbon graphs of
`M` to ribbon graphs of `M'`. It respects isotopy and the skein relations, so it induces a linear map
of skein modules.

## Main definitions

* `Published2.RibbonSkein.map`: the linear map `φ_*` of skein modules.
-/

universe v u

open CategoryTheory MonoidalCategory Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.RibbonSkein

variable (k : Type*) [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  [MonoidalLinear k V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The **linear map of skein modules** `φ_*` that an orientation-preserving embedding `φ : M → M'`
of oriented 3-manifolds induces: it sends the class of a ribbon graph `T` of `M`, coloured by the
ribbon category `V` with twist `θ`, to the class of its image `φ(T)`.

See more: przytycki-fundamentals-kbsm p.5
See more: cooke-excision-skein-categories p.5
Convention: an embedding is a smooth injective map that preserves the orientations; the first source treats the Kauffman bracket, the second thickened surfaces. -/
def map (θ : 𝟭 V ≅ 𝟭 V) {φ : M → M'} (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ)
    (ho : o.Preserves o' φ) : RibbonSkein.skeinModule k θ o →ₗ[k] RibbonSkein.skeinModule k θ o' :=
  RibbonSkein.skeinModule.lift k θ (fun T => graphClass k θ (graphImage T hφ hinj ho))
    (fun _ _ h => RibbonSkein.skeinModule.mk_eq_of_isotopic (isotopic_graphImage hφ hinj ho h))
    fun _ _ _ _ _ _ _ h =>
      RibbonSkein.skeinModule.sum_smul_mk_eq_zero (isRelationInstance_graphImage hφ hinj ho h)

end Published2.RibbonSkein

end
