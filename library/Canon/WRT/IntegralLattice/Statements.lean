/-
Statements on the integral lattices of Gilmer and Masbaum.
-/
import Canon.WRT.IntegralLattice
import Canon.WRT.MappingClassOperator
import Canon.WRT.LollipopTree
import Canon.Skein.Functoriality
import Canon.Manifold3.Handlebody
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The integral lattices of the `SO(3)` theory

* `WRT.exists_basis_lattice`: the lattice `S_p` is free and full, with a basis that is a basis
  of `V_p`.
* `WRT.lattice_image_mappingClassOperator`: the extended mapping classes preserve it.
* `WRT.exists_lollipopBasis`: the graph-like basis of a lollipop tree.
* `WRT.exists_finiteFieldRepresentation`: the representations over finite fields obtained by
  reduction modulo primes.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

open PointStateSpace

/-- **Freeness of the Gilmer–Masbaum lattice.**  Let `p ≥ 5` be prime and `A` a primitive `2p`-th
root of unity; with `ζ = A²` this is `A = -ζ^((p+1)/2)`.  For a connected closed extended surface
with banded points coloured by even numbers up to `p - 3`, let `S_p` be the `O_p`-submodule of
`V_p` spanned by the vectors of the connected 3-manifolds with boundary the surface.  It is free of
rank the dimension of `V_p` and `S_p ⊗ K → V_p` is an isomorphism: some basis of the complex space
`V_p` spans `S_p` over `O_p` and `V_p` over `K`.

Catalogue: qt-thm-w-freeness-of-the-gilmermasbaum-integral-lattice-i
First proved or stated (we believe): Gilmer (2004), Integrality for TQFTs.
See more: gilmer-masbaum-integral-lattices-tqft p.9
Convention: banded points are oriented arcs (p. 2 of the source) and bands end in them nicely (p. 6): with their orientations, against one arc and along the other. With bands either way round, two fillings could glue to a Möbius band. The 3-manifolds are connected. -/
theorem exists_basis_lattice (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (PointStateSpace p A P)),
      Submodule.span (integralRing p A) (range b) = connectedLattice p A P ∧
        Submodule.span (coefficientField p A) (range b) = rationalForm p A P :=
  sorry

/-- **Invariance of the lattice under the extended mapping class group.**  Let `p` be an odd
prime and `A` a primitive `2p`-th root of unity.  For an orientation-preserving diffeomorphism
`f` of a closed extended surface that preserves the banded points, coloured by any integers from
`0` to `p - 2`, odd or even, and an integer `n`, the operator `ρ_p` of the extended mapping class
`(f, n)` exists and is unique, and it maps `S_p`, spanned by the vectors of the connected
3-manifolds with boundary the surface, onto itself.

Catalogue: qt-thm-w-extended-mapping-class-group-invariance-of-the-g
First proved or stated (we believe): Gilmer (2004), Integrality for TQFTs.
See more: gmw-integral-bases-tqft p.11
Convention: banded points are oriented arcs (p. 7 of the source) and bands end in them along their directions: with bands either way round, two fillings could glue to a Möbius band; the colours are the source's, `0, …, p - 2`; `ρ_p(f, n)` is the operator of the mapping cylinder of weight `n`; the lattice part of the proposition: the invariance of the Hermitian form is left out. -/
theorem lattice_image_mappingClassOperator (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface) (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsPreserved f)
    (n : ℤ) :
    (∃! T, IsMappingClassOperator p A P f hf n T) ∧
      ∀ T, IsMappingClassOperator p A P f hf n T →
        T '' (connectedLattice p A P : Set (PointStateSpace p A P)) = connectedLattice p A P :=
  sorry

/-- **The lollipop-tree basis of the lattice.**  Let `p ≥ 5` be prime, `A` a primitive `2p`-th
root of unity and `g ≥ 1`.  The handlebody `H` with boundary the surface `S` without banded
points is, off its boundary, the product of an open disc with `g` holes `F` and a line through
`ι`, and `Φ` sends a skein of `H` to its vector in `V_p(S)`.  For a lollipop tree in `F` without
univalent vertices the graph-like element of each small colouring exists and is unique, and the
vectors of these elements, placed in `H` by `ι`, form a basis over `O_p` of `S_p`, spanned by the
vectors of the connected 3-manifolds with boundary `S`.

Catalogue: qt-thm-w-lollipop-tree-bases-of-the-gilmermasbaum-integra
First proved or stated (we believe): Gilmer, Masbaum (2004), Integral Lattices in TQFT.
See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.8 -/
theorem exists_lollipopBasis (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ) (hg : 1 ≤ g)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsLollipopTree G loop)
    (hc : ∀ v, (Finset.univ.filter fun h : Fin nE × Bool => G.ends h.1 h.2 = v).card ≠ 1)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (ι : F × ℝ → H.toBordismB.carrier)
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι)
    (hι' : Function.Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (hιr : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ) :
    (∀ σ ∈ lollipopColourings G loop p, ∃! x, IsGraphLikeElement G loop o A σ x) ∧
      ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty S), IsSkeinVectorMap H Φ ∧
        ∀ x : lollipopColourings G loop p →
            Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A,
          (∀ σ : lollipopColourings G loop p, IsGraphLikeElement G loop o A σ (x σ)) →
          ∃ b : Module.Basis (lollipopColourings G loop p) (integralRing p A)
              (connectedLattice p A (BandedPoints.empty S)),
            ∀ σ : lollipopColourings G loop p,
              (b σ : PointStateSpace p A (BandedPoints.empty S)) =
                Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o)
                  H.toBordismB.orientation ℂ A ι (x σ)) :=
  sorry

/-- **Finite-field reductions of the `SO(3)` quantum representations.**  Let `p ≥ 5` be prime,
`A` a primitive `2p`-th root of unity and `S` a connected closed extended surface without banded
points.  The lattice `S_p` is free over `O_p` of rank the dimension of `V_p`; the extended mapping
class group acts linearly on `V_p` by mapping cylinders and carries `V_p` over `K` and `S_p`
onto themselves; and for
every nonzero ideal `𝔞` of `O_p`, for instance the powers of `(1 - ζ)`, the quotients `O_p / 𝔞`
and `S_p / 𝔞 S_p` are finite and the action descends to a homomorphism into the group of linear
automorphisms of `S_p / 𝔞 S_p`; when `𝔞` is prime, `O_p / 𝔞` is a field and `S_p / 𝔞 S_p` has
the same dimension over it.

Catalogue: qt-thm-w-finite-field-reductions-of-the-so-3-quantum-repr
First proved or stated (we believe): Gilmer (2004), Integrality for TQFTs; Gilmer, Masbaum (2004), Integral Lattices in TQFT; Masbaum, Reid (2011), All finite groups are involved in the Mapping Class Group.
See more: koberda-santharoubane-quotients-surface-groups-homology p.8 -/
theorem exists_finiteFieldRepresentation (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] :
    let V := PointStateSpace p A (BandedPoints.empty S)
    let Λ := lattice p A (BandedPoints.empty S)
    (∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ V),
      Submodule.span (integralRing p A) (range b) = Λ ∧
        Submodule.span (coefficientField p A) (range b) =
          rationalForm p A (BandedPoints.empty S)) ∧
    ∃ ρ : S.extendedMappingClassGroup →* (V ≃ₗ[ℂ] V), IsQuantumRepresentation p A S ρ ∧
      (∀ φ, ρ φ '' (Λ : Set V) = Λ ∧
        ρ φ '' (rationalForm p A (BandedPoints.empty S) : Set V) =
          rationalForm p A (BandedPoints.empty S)) ∧
      ∀ 𝔞 : Ideal (integralRing p A), 𝔞 ≠ ⊥ →
        Finite (integralRing p A ⧸ 𝔞) ∧
        Finite (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) ∧
        (𝔞.IsPrime → IsField (integralRing p A ⧸ 𝔞) ∧
          Module.finrank (integralRing p A ⧸ 𝔞) (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) =
            Module.finrank ℂ V) ∧
        ∃ ρ' : S.extendedMappingClassGroup →*
            ((Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) ≃ₗ[integralRing p A ⧸ 𝔞]
              (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ))),
          ∀ (φ : S.extendedMappingClassGroup) (x y : Λ), ρ φ (x : V) = (y : V) →
            ρ' φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  sorry

end WRT
