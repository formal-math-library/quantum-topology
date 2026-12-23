/-
The trace homomorphisms from the skein algebras of a surface at `A = -1` and `A = 1` to the
coordinate ring of the character variety.
-/
import Canon.CharacterVariety.Character
import Canon.Skein.Cores
import Canon.Skein.CurveClass
import Canon.Surface.SpinStructure

/-!
# Trace homomorphisms of skein algebras

Let `F` be a connected oriented surface and `X(F)` the set of the `SL₂(ℂ)`-characters of its
fundamental group. At `A = -1` the Kauffman bracket skein algebra of `F` maps to the coordinate ring
of `X(F)`: a framed knot goes to minus the trace function of its homotopy class. At `A = 1` there is
such a homomorphism for every spin structure, which supplies the signs.

## Main definitions

* `Published2.CharacterTrace.IsTraceHom`: the trace homomorphism at `A = -1`.
* `Published2.CharacterTrace.IsSpinTraceHom`: the trace homomorphism at `A = 1` of a spin structure.
-/

open scoped Manifold ContDiff
open CharacterVariety Manifold Manifold.PuncturedTangentBundle Skein

namespace Published2.CharacterTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- The homomorphism of algebras `e`, from the Kauffman bracket skein algebra of the connected
oriented surface `F` over `ℂ` at `A = -1` to the coordinate ring of the `SL₂(ℂ)`-character variety
of its fundamental group, is the **trace homomorphism**: it sends the class of every framed knot `K`
of the thickened surface to the function `χ ↦ -χ(K)` of the characters `χ`. Here `χ(K)` is the value
of `χ` on the elements of the fundamental group represented by the projection of `K` to `F`.

See more: bullock-characters p.4
See more: fkl-unicity p.12
Convention: `x` is any base point; the closed curve of a framed knot is its core, run in either direction. -/
def IsTraceHom [ConnectedSpace F] (o : Manifold.Orientation I F) (x : F)
    (e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)) : Prop :=
  ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ)) (γ : FundamentalGroup F x),
    K.HasCores (fun _ : Fin 1 => c) →
    FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c) →
      (e (SkeinModule.mk _ ℂ (-1) K) : characterSet (FundamentalGroup F x) → ℂ) = -traceFunction γ

/-- The homomorphism of algebras `e`, from the Kauffman bracket skein algebra of the connected
oriented surface `F` over `ℂ` at `A = 1` to the coordinate ring of the `SL₂(ℂ)`-character variety of
its fundamental group, is the **trace homomorphism of the spin structure** `σ`: it sends the class
of every simple closed curve `K` of `F`, framed vertically, to the function `χ ↦ (-1) ^ σ(K) χ(K)`
of the characters `χ`. Here `(-1) ^ σ(K)` is the value of `σ` on the loop of the velocity vectors of
`K`.

See more: bonahon-wong-representations-I p.11
See more: fkl-unicity p.12
Convention: the condition is for simple closed curves with vertical framing, whose classes generate the algebra; `x` is any base point and `σ` is based at the tangent vector `v₀`. -/
def IsSpinTraceHom [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace F] (o : Manifold.Orientation I F)
    (x : F) {v₀ : PuncturedTangentBundle I F} (σ : Surface.SpinStructureB I F v₀)
    (e : SkeinAlgebra o ℂ 1 →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)) : Prop :=
  ∀ K : C(Circle, F), Function.Injective K →
    ∀ (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
      (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0),
      (∀ z, I.IsInteriorPoint (K z)) →
      ∀ (γ : FundamentalGroup F x) (h : FundamentalGroup (PuncturedTangentBundle I F) v₀),
        FundamentalGroup.RepresentsLoop γ K →
        FundamentalGroup.RepresentsLoop h (tangentLift K hK hreg) →
          (e (curveClass o ℂ 1 (Set.range K)) : characterSet (FundamentalGroup F x) → ℂ) =
            (((σ.toMonoidHom h : ℤˣ) : ℤ) : ℂ) • traceFunction γ

end Published2.CharacterTrace
