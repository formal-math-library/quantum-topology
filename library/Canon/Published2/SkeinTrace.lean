/-
The trace form of a representation on the skein module at `A = -1`.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Skein.Homotopy.TraceMap
import Canon.Skein.Cores
import Canon.Skein.Module
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace form of a representation

Let `M` be a connected oriented 3-manifold and `ρ` a representation of its fundamental group in
`SL₂(B)`, for a commutative ring `B`.  A closed curve of `M` determines an element of the fundamental
group up to conjugation and inversion, and the trace of `ρ` does not see the difference.  The product
of these traces, with the sign `-1` for each component, over the components of a framed link depends
only on the class of the link in the Kauffman bracket skein module at `A = -1`, and defines a linear
map from this module to `B`.

## Main definition

* `Published2.SkeinTrace.traceForm o x R ρ`: the trace form of the representation `ρ`.

## Main statement

* `Published2.SkeinTrace.existsUnique_traceForm`: there is exactly one linear map with the values of
  the trace form.
-/

open scoped Manifold ContDiff
open Skein

namespace Published2.SkeinTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]

/-- For a representation `ρ` of the fundamental group of the connected oriented manifold `M` in
`SL₂(B)` there is exactly one linear map from the Kauffman bracket skein module of `M` at `A = -1` to
`B` which sends the class of every framed link to the product of the numbers `-tr ρ(γ)` over its
components, for every family of core curves and every choice of elements `γ` represented by them. -/
theorem existsUnique_traceForm (o : Manifold.Orientation I M) (x : M) (R : Type*) [CommRing R]
    {B : Type*} [CommRing B] [Algebra R B]
    (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) B) :
    ∃! T : SkeinModule o R (-1) →ₗ[R] B,
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          T (SkeinModule.mk o R (-1) L) =
            ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) B) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  let ι := Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := B)
  obtain ⟨T, hT⟩ := exists_linearMap_traceLike o R x
    (fun g => CharacterVariety.traceFun ι g ρ)
    ((CharacterVariety.traceFun_one_apply ι ρ).trans (by simp))
    (fun g h => congrFun (CharacterVariety.traceFun_conj ι g h) ρ)
    (fun g h => (congrFun (CharacterVariety.traceFun_mul_add_traceFun_mul_inv ι
      (fun g => g.det_coe) g h) ρ).symm)
  refine ⟨T, hT, fun T' hT' => SkeinModule.hom_ext o R (-1) fun L => ?_⟩
  obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
  exact (hT' n L c hc γ hγ).trans (hT n L c hc γ hγ).symm

/-- The *trace form* of a representation `ρ` of the fundamental group of the connected oriented
manifold `M` in `SL₂(B)`, for a commutative ring `B`.  It is the linear map from the Kauffman bracket
skein module of `M` at `A = -1` to `B` which sends the class of every framed link to the product over
its components of the numbers `-tr ρ(γ)`, where `γ` is an element of the fundamental group represented
by the core curve of the component, for every family of core curves and every choice of the elements.
There is exactly one such map (`Published2.SkeinTrace.existsUnique_traceForm`).

See more: bullock-characters p.4 ; przytycki-sikora p.29 ; przytycki-sikora p.7
Convention: Bullock's map has values in functions of the character of `ρ`; this is its value at one `ρ`. `R` is any commutative ring and `B` any commutative `R`-algebra, both `ℂ` in Bullock's paper; the manifold is connected and Hausdorff, `x` is any base point and the core curves are run in either direction. -/
noncomputable def traceForm (o : Manifold.Orientation I M) (x : M) (R : Type*) [CommRing R]
    {B : Type*} [CommRing B] [Algebra R B]
    (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) B) :
    SkeinModule o R (-1) →ₗ[R] B :=
  Classical.choose
    (p := fun T : SkeinModule o R (-1) →ₗ[R] B =>
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          T (SkeinModule.mk o R (-1) L) =
            ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) B))
    (existsUnique_traceForm o x R ρ).exists

end Published2.SkeinTrace
