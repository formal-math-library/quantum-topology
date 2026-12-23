/-
The central Chebyshev–Frobenius embedding of the skein algebra at `1` into the skein algebra of a
surface of finite type at a root of unity of odd order.
-/
import Canon.CharacterVariety.Character
import Canon.FundamentalGroup.FreeLoop
import Canon.Skein.Algebra
import Canon.Skein.CurveClass
import Canon.Skein.Functoriality
import Canon.Surface.Basic
import Canon.Surface.SpinStructure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The central Chebyshev–Frobenius embedding

Let `S` be a connected oriented surface of finite type, `ℓ > 1` an odd number and `ζ` a complex
number of multiplicative order `ℓ`.  The skein algebra `K_c(S)` is the skein module of
`S × ℝ` over `ℂ` at the parameter `c`, with the stacking product, and `ℂ[X(S)]` is the ring of
regular functions on the `SL₂(ℂ)`-characters of the fundamental group of `S`.

## Main statements

* `Skein.SkeinAlgebra.exists_natural_central_chebyshevEmbedding`: an injective homomorphism
  `K_1(S) → K_ζ(S)` with central image, which threads `T_ℓ` on simple multicurves, is natural for
  embeddings of surfaces, and through every spin structure embeds `ℂ[X(S)]` centrally.
-/

open scoped Manifold ContDiff
open Polynomial

universe u

namespace Skein

/-- **The Chebyshev–Frobenius embedding of Bonahon and Wong at an odd root of unity**, as stated
by Ganev, Jordan and Safronov.  Let `S` be a connected oriented surface of finite type, `ℓ > 1`
odd and `ζ` a complex number of order `ℓ`.

* The algebra `K_1(S)` is commutative.
* There is an injective homomorphism of algebras `Fr : K_1(S) → K_ζ(S)` with image in the centre,
  which sends the class of a simple multicurve with components `γ_1, …, γ_k` to the product of the
  values `T_ℓ(γ_i)` computed in `K_ζ(S)`.
* `Fr` is natural: for every orientation-preserving embedding `j` of `S` into such a surface `S'`,
  it commutes with the maps that `j` induces, the map on `S'` being any homomorphism with these
  values on multicurves.
* Every spin structure `ξ` gives an isomorphism `ψ : K_1(S) ≃ ℂ[X(S)]`, which sends a simple
  closed curve to its trace function times the value of `ξ` on its tangent lift, and `Fr ∘ ψ⁻¹`
  is then an injective homomorphism into the centre of `K_ζ(S)`.

Catalogue: qt-thm-w-central-chebyshevfrobenius-embedding-into-the-sk
Convention: surfaces are smooth, without boundary, and thickened by `ℝ` in place of `[0, 1]`; a spin structure is a mod 2 class on the nonzero tangent vectors; multicurves may have null-homotopic components and may be empty, the product then being `1`.
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: invariants and miraculous cancellations [central homomorphism]; Frohman, Kania-Bartoszynska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra [injectivity stated, attributed to Bonahon, Wong]; Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties [character ring]. -/
theorem SkeinAlgebra.exists_natural_central_chebyshevEmbedding
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (o : Manifold.Orientation (𝓡 2) S) {g p : ℕ} (hS : Surface.IsOfType S g 0 p) (x₀ : S)
    {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ) (ζ : ℂˣ) (hζ : orderOf ζ = ℓ) :
    (∀ a b : SkeinModule (thickenedOrientation o) ℂ 1, a * b = b * a) ∧
    ∃ Fr : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      Function.Injective Fr ∧
      (∀ (k : ℕ) (K : Knot.Link (𝓡 2) S k),
        Fr (curveClass o ℂ 1 K.carrier) =
          (List.ofFn fun i : Fin k =>
            aeval (curveClass o ℂ ζ (Set.range (K i))) (Chebyshev.C ℂ ℓ)).prod) ∧
      Fr.range ≤ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) ∧
      (∀ (S' : Type u) [TopologicalSpace S'] [T2Space S'] [ConnectedSpace S']
        [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
        (o' : Manifold.Orientation (𝓡 2) S') (g' p' : ℕ), Surface.IsOfType S' g' 0 p' →
        ∀ j : S → S', ContMDiff (𝓡 2) (𝓡 2) ∞ j → Function.Injective j → o.Preserves o' j →
        ∀ Fr' : SkeinModule (thickenedOrientation o') ℂ 1 →ₐ[ℂ]
            SkeinModule (thickenedOrientation o') ℂ ζ,
          (∀ (k : ℕ) (K : Knot.Link (𝓡 2) S' k),
            Fr' (curveClass o' ℂ 1 K.carrier) =
              (List.ofFn fun i : Fin k =>
                aeval (curveClass o' ℂ ζ (Set.range (K i))) (Chebyshev.C ℂ ℓ)).prod) →
          ∀ x, SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') ℂ ζ
              (Prod.map j id) (Fr x) =
            Fr' (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') ℂ 1
              (Prod.map j id) x)) ∧
      ∀ (v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S)
        (ξ : Surface.SpinStructureB (𝓡 2) S v₀),
        ∃ ψ : SkeinModule (thickenedOrientation o) ℂ 1 ≃ₐ[ℂ]
            CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀),
          (∀ c : C(Circle, S), Function.Injective c →
            ∀ (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => c (Circle.exp t)))
              (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
              (γ : FundamentalGroup S x₀)
              (h : FundamentalGroup (Manifold.PuncturedTangentBundle (𝓡 2) S) v₀),
              FundamentalGroup.RepresentsLoop γ c →
              FundamentalGroup.RepresentsLoop h
                (Manifold.PuncturedTangentBundle.tangentLift c hc hreg) →
              (ψ (curveClass o ℂ 1 (Set.range c)) :
                  CharacterVariety.characterSet (FundamentalGroup S x₀) → ℂ) =
                ((ξ.toMonoidHom h : ℤˣ) : ℤ) • CharacterVariety.traceFunction γ) ∧
          Function.Injective (Fr.comp ψ.symm.toAlgHom) ∧
          (Fr.comp ψ.symm.toAlgHom).range ≤
            Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) :=
  sorry

end Skein
