/-
The generic Azumaya property of the De Concini–Kac algebra at a root of unity: statement.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Canon.QuantumGroup.DeConciniKacSpecialization.Lattice
import Canon.QuantumGroup.DeConciniKacSpecialization.WeightLattice
import Canon.QuantumInvariant.WeightForm
import Canon.RingTheory.Azumaya.Basic

/-!
# The De Concini–Kac algebra is generically Azumaya: statement

Over a dense principal open subset of the spectrum of its centre the simply connected De Concini–Kac
algebra of a simple Lie algebra at a primitive `l`-th root of unity is an Azumaya algebra of degree
`l ^ N`, for `N` the number of positive roots.
-/

namespace QuantumGroup

namespace Uq

/-- **The De Concini–Kac algebra is generically Azumaya of degree `l ^ N`** (De Concini, Kac,
Procesi; see Tanisaki, Corollary on page 21).  Let `C` be the Cartan datum of a simple complex
Lie algebra, with coprime symmetrizers `d i`, let `P` be its weight lattice, let `N` be the number
of its positive roots, let `l > 1` be odd and prime to every `d i`, and let `ε : ℂ` be a primitive
`l`-th root of unity.  Let `U_ε` be the specialisation at `q = ε` of the De Concini–Kac form over
`ℂ[q, q⁻¹]` of the simply connected quantum group, which has a torus generator `K_λ` for every
`λ` in `P`, and let `Z` be its centre.  Then `Z` is a domain, and for some `z ≠ 0` in `Z`: the
localisation `U_ε[z⁻¹]` is an Azumaya algebra over `Z[z⁻¹]` of constant rank `l ^ (2 N)`; the
principal open set `D(z)` is dense in `Spec Z`; and `U_ε / 𝔪 U_ε` is the algebra of
`l ^ N × l ^ N` complex matrices for every maximal ideal `𝔪` of `Z` without `z`.

Catalogue: qt-thm-w-de-concinikacprocesi-generic-azumaya-property-of
First proved or stated (we believe): De Concini, Kac (1990), Representations of quantum groups at roots of 1 [degree ℓ^N, root-lattice form]; De Concini, Kac, Procesi (1993), Some remarkable degenerations of quantum groups [weight-lattice form, by elementary divisors]. -/
theorem deConciniKacSpecialization_genericallyAzumaya {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l) :
    IsDomain (Subring.center (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)) ∧
    ∃ z : Subring.center (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε), z ≠ 0 ∧
      IsAzumaya (Localization (Submonoid.powers z))
        (Ring.CentralLocalization (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)
          (Submonoid.powers z)) ∧
      (∀ p : PrimeSpectrum (Localization (Submonoid.powers z)),
        Module.rankAtStalk
          (Ring.CentralLocalization (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)
            (Submonoid.powers z)) p = l ^ (2 * C.positiveRoots.ncard)) ∧
      Dense (PrimeSpectrum.basicOpen z : Set (PrimeSpectrum (Subring.center
        (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)))) ∧
      ∀ m : Ideal (Subring.center (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)),
        m.IsMaximal → z ∉ m →
        Nonempty ((TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center
          (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε))))).ringCon.Quotient ≃ₐ[ℂ]
          Matrix (Fin (l ^ C.positiveRoots.ncard)) (Fin (l ^ C.positiveRoots.ncard)) ℂ) :=
  sorry

end Uq

end QuantumGroup
