/-
The Kauffman bracket skein algebra of a thickened surface quantises the character ring.
-/
import Canon.CharacterVariety.GoldmanBracket
import Canon.Hadic.Completion
import Canon.RingTheory.Poisson.Quantization
import Canon.Skein.Algebra
import Canon.Skein.Cores
import Canon.Skein.QuantumParameter

/-!
# Quantisation of the ring of characters

The skein algebra of `F × ℝ` at `A = -e^(h/4)`, completed `h`-adically, is a quantisation of the
ring of `SL₂(ℂ)` characters of `F` with Goldman's bracket.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- **The Kauffman bracket skein algebra quantises the Goldman bracket.**  Let `F` be a compact
connected oriented surface, possibly with boundary, and `K` the `h`-adic completion of its skein
algebra over `ℂ⟦h⟧` at `A = -e^(h/4)`.  There is exactly one Goldman bracket `P` for the trace form
`(X, Y) ↦ tr (X Y)` on the ring of invariant functions of `SL₂(ℂ)` representations of `π₁ F`,
and `K` is a quantisation of `P`: it is topologically free, commutative modulo `h`, its reduction is identified with that ring so
that a knot goes to minus the trace function of its curve, and its commutators divided by `h`
reduce to `P`.

Catalogue: qt-thm-w-kauffman-bracket-skein-algebra-of-a-thickened-su
Convention: `F` is connected, as its `π₁` presumes; the thickened surface is `F × ℝ`, the surface first and heights increasing upwards; in a product the first factor lies above.
First proved or stated (we believe): Bullock, Frohman, Kania-Bartoszynska (1999), Understanding the Kauffman bracket skein module; Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties (no nilpotents at A=-1); Charles, Marché (2012), Multicurves and regular functions on the representation variety of a surface in SU(2) (no nilpotents at A=-1). -/
theorem kauffmanSkeinAlgebra_quantization
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
    [ChartedSpace H F] [IsManifold J ∞ F] (o : Manifold.Orientation J F) (x : F) :
    ∃ P : PoissonAlgebra ℂ (CharacterVariety.invariantRing (FundamentalGroup F x)),
      CharacterVariety.IsGoldmanBracket o x 1 P ∧
      (∀ P', CharacterVariety.IsGoldmanBracket o x 1 P' → P' = P) ∧
      ∃ Q : PoissonAlgebra.Quantization P (Hadic.completion ℂ
          (SkeinModule (thickenedOrientation o) (PowerSeries ℂ) quantumParameter)),
        ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ)),
          L.HasCores (fun _ : Fin 1 => c) → ∀ γ : FundamentalGroup F x,
            FundamentalGroup.RepresentsLoop γ ((⟨Prod.fst, continuous_fst⟩ : C(F × ℝ, F)).comp c) →
            ∃ k : Hadic.completion ℂ
                (SkeinModule (thickenedOrientation o) (PowerSeries ℂ) quantumParameter),
              (∀ m, k.1 m = Ideal.Quotient.mk _
                (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) quantumParameter L)) ∧
              ∀ ρ, (Q.reduction k).1 ρ = -CharacterVariety.traceFun
                (Matrix.SpecialLinearGroup.coeMonoidHom :
                  Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ) γ ρ :=
  sorry

end Skein
