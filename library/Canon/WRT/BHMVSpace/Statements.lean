/-
The Witten–Reshetikhin–Turaev representation of the skein algebra of a surface.
-/
import Canon.WRT.BHMVSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Witten–Reshetikhin–Turaev representation of the skein algebra

A closed oriented surface has finitely many components, and each of them is the Heegaard surface
of a Heegaard splitting of the 3-sphere.  The Witten–Reshetikhin–Turaev space of the surface is
the tensor product of the spaces of the components, each taken in skein form from such a
splitting, and a framed link of the thickened surface acts by the tensor product of the operators
of its parts over the components.  This file states that the action is a homomorphism of algebras
from the skein algebra to the endomorphisms of the space, and that at a primitive root of unity
it is surjective.
-/

open scoped Manifold ContDiff TensorProduct

namespace WRT

/-- **The algebra morphism from the skein algebra to the endomorphisms of the
Witten–Reshetikhin–Turaev space** (Charles–Marché, Section 1.4, after Blanchet, Habegger, Masbaum
and Vogel).  Let `F` be a closed oriented surface, `k ≥ 2` and `ζ = -exp(iπ/(2k))`.

*Claim.*  The surface `F` is split into finitely many open pieces `U i`, its components, with a
Heegaard splitting `s i` of the 3-sphere along each of them.  For all such pieces and splittings,
the space of `F` being the tensor product of the spaces `BHMVSpace (s i) ℂ ζ` (the line `ℂ` for
the empty surface), some homomorphism of complex algebras from the skein algebra of `F` at
`A = ζ` to the endomorphisms of the space of `F` sends the class of a framed link `L` to the
tensor product of the operators `skeinOperator (s i) ℂ ζ` of the parts `Li i` of `L` over the
pieces.

Catalogue: qt-lem-algebra-morphism-from-the-skein-module-to-end-vk
First proved or stated (we believe): Blanchet–Habegger–Masbaum–Vogel (1995), Topological quantum field theories derived from the Kauffman bracket.
See more: korinman-stated-skein-survey p.39
Convention: the page defines `V_A` of a connected surface from a Heegaard splitting of the 3-sphere along it; splittings exist along components, and `V` of a disjoint union is the tensor product; the morphism is claimed for all choices of splittings; algebra over ℂ at `A = ζ`; thickened surface `F × ℝ`. -/
theorem exists_algHom_skeinOperator
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) (k : ℕ) (hk : 2 ≤ k) :
    (∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ p : F, ∃! i, p ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
    ∀ {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ p : F, ∃! i, p ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
      ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
      ∃ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ
            (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
              (neg_ne_zero.mpr (Complex.exp_ne_zero _))) →ₐ[ℂ]
          Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ
            (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
              (neg_ne_zero.mpr (Complex.exp_ne_zero _)))),
        ∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          ∃ Li : ∀ i, Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U i × ℝ),
            (∀ i, (Li i : Set (U i × ℝ)) = {q | ((q.1 : F), q.2) ∈ L}) ∧
            ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ _ L) =
              PiTensorProduct.map fun i => skeinOperator (s i) ℂ _
                (Skein.SkeinModule.mk (Skein.thickenedOrientation (oU i)) ℂ
                  (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
                    (neg_ne_zero.mpr (Complex.exp_ne_zero _))) (Li i)) :=
  sorry

/-- **The skein algebra surjects onto the endomorphisms of the Witten–Reshetikhin–Turaev space**
(Marché, Section 1, after Blanchet, Habegger, Masbaum and Vogel).  Let `F` be a closed oriented
surface, `p ≥ 3` and `A` a primitive `2p`-th root of unity in `ℂ`.

*Claim.*  The surface `F` is split into its components `U i` with a Heegaard splitting `s i` of
the 3-sphere along each, as in `WRT.exists_algHom_skeinOperator`.  For all such pieces and
splittings, the space of `F` being the tensor product of the `BHMVSpace (s i) ℂ A`, some
homomorphism of complex algebras from the skein algebra of `F` at `A` to the endomorphisms of the
space of `F` sends every framed link to the tensor product of the operators of its parts over
the pieces and is surjective; and the algebra of endomorphisms is isomorphic to the quotient of
the skein algebra by the kernel of this homomorphism.

Catalogue: qt-prop-witten-reshetikhin-turaev-tqft-skein-algebra-quotient
First proved or stated (we believe): Blanchet, Habegger, Masbaum, Vogel (1995), Topological quantum field theories derived from the Kauffman bracket; Roberts (1994), Skeins and mapping class groups; Gelca, Uribe (2010), Quantum mechanics and non-abelian theta functions for the gauge group SU(2).
See more: korinman-stated-skein-survey p.39
Convention: the cited page defines `V_A` of a connected surface from a Heegaard splitting of the 3-sphere along it; such splittings exist along the components, and `V` of a disjoint union is the tensor product, as in TQFTs; claimed for every choice of splittings; thickened surface `F × ℝ`; quotient by `ker ρ`. -/
theorem exists_surjective_algHom_skeinOperator
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i))) ∧
    ∀ {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ x : F, ∃! i, x ∈ U i) → (∀ i, (oU i).Preserves oF Subtype.val) →
      ∀ s : ∀ i, HeegaardSplitting (oU i) (g i),
      ∃ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ A →ₐ[ℂ]
          Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A),
        (∀ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          ∃ Li : ∀ i, Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U i × ℝ),
            (∀ i, (Li i : Set (U i × ℝ)) = {q | ((q.1 : F), q.2) ∈ L}) ∧
            ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A L) =
              PiTensorProduct.map fun i => skeinOperator (s i) ℂ A
                (Skein.SkeinModule.mk (Skein.thickenedOrientation (oU i)) ℂ A (Li i))) ∧
        Function.Surjective ρ ∧
        Nonempty ((Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ A ⧸
            RingHom.ker (ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ A →+*
              Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A))) ≃ₐ[ℂ]
          Module.End ℂ (⨂[ℂ] i, BHMVSpace (s i) ℂ A)) :=
  sorry

end WRT
