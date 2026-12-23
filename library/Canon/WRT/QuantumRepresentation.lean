/-
The projective quantum representation of the mapping class group on the skein-theoretic space of
a surface.
-/
import Canon.WRT.BHMVSpace
import Canon.Surface.MappingClassGroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The quantum representation on the space of a Heegaard splitting

The theory of Blanchet, Habegger, Masbaum and Vogel has an index `p` and a parameter `A`, a
primitive `2p`-th root of unity.  Two series of indices carry a projective representation of the
mapping class group of a closed oriented surface `F` on the space of `F`: odd `p = r ≥ 3`, the
theory of `SO(3)`, and `p = 2k` with `k ≥ 2`, the theory `V_k` of `SU(2)`.

On the space of a Heegaard splitting the value at the class of `f` is characterised by naturality:
every lift carries the operator of a framed link of `F × ℝ` to the operator of its image under
`f × id`.  For these indices the operators span all endomorphisms, and then one homomorphism only
has this property.

## Main definition

* `WRT.IsQuantumRepresentation s p A ρ`: the homomorphism `ρ` is this representation on
  `WRT.BHMVSpace s ℂ A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The homomorphism `ρ` from the mapping class group of `F` to the linear automorphisms of the
space of the Heegaard splitting `s` modulo their centre, the nonzero scalars, is the **quantum
representation** of the theory of index `p` at the primitive `2p`-th root of unity `A`: it is the
one homomorphism such that for every orientation-preserving diffeomorphism `f` of `F`, every
linear automorphism `T` with class `ρ [f]` and every framed link `L` of `F × ℝ`, the composite
`T ∘ op(L)` is `op((f × id) L) ∘ T`, where `op` is the operator of a link on the space.  The index
is an odd `p = r ≥ 3`, for the `SO(3)` theory of level `r`, or `p = 2k` with `k ≥ 2`, for the
`SU(2)` theory `V_k` of level `k - 2`.  This is the action by mapping cylinders on the vector space
of the theory, read on the space of the splitting:
`ComparisonTheorems.QuantumRepresentation.isQuantumRepresentation_iff_eq_theoryRepresentation`.

See more: standard textbooks
See more: detcherry-kalfagianni-gromov-norm p.10
See more: detcherry-kalfagianni-gromov-norm p.9
See more: freedman-walker-wang p.10
Convention: V(F) is the skein form `BHMVSpace`; p covers both theories cited, SU(2) V_k at p = 2k and SO(3) at odd p; ρ is the one hom with ρ(f) Op(L) ρ(f)⁻¹ = Op(f L), the law fixing the mapping cylinder's class as the Op(L) span End V for p ≥ 3, A of order 2p; false for other p, A, outside the theory. -/
def IsQuantumRepresentation (s : HeegaardSplitting oF g) (p : ℕ) (A : ℂˣ)
    (ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) : Prop :=
  3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧
    ∀ ρ' : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
        Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      (∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk T = ρ' (QuotientGroup.mk f) →
          ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
            (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
              T.toLinearMap ∘ₗ
                  skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
                skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
                  T.toLinearMap) ↔ ρ' = ρ

end WRT
