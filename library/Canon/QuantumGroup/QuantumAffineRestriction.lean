/-
Restriction from a quantum affine algebra to the finite quantum group, and multiplicities.
-/
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.Verma
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.RingTheory.CompositionMultiplicity
import Mathlib.Analysis.Complex.Basic

/-!
# Restriction to the finite quantum group

## Main definitions

* `QuantumAffine.ofFinite C q`: the algebra map from the finite quantum group `U_q(𝔤)` to the
  quantum affine algebra with `E_i ↦ x^+_{i,0}`, `F_i ↦ x^-_{i,0}`, `K_i ↦ k_i`.
* `QuantumAffine.restrict C q V`: a finite-dimensional module as a representation of `U_q(𝔤)`.
* `Uq.multiplicity q R M wt`: the multiplicity of a simple highest weight module as a composition
  factor.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The homomorphism from the finite quantum group, on the root lattice, to the quantum affine
algebra: `E_i ↦ x^+_{i,0}`, `F_i ↦ x^-_{i,0}`, `K_i ↦ k_i`.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
See more: hernandez-kirillov-reshetikhin-conjecture p.7 -/
noncomputable def ofFinite : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] QuantumAffine C q :=
  Uq.lift (fun i => x C q 1 i 0) (fun i => x C q (-1) i 0)
    (fun μ => (kMonomial C q μ : QuantumAffine C q))
    (by simp)
    (fun μ ν => by rw [kMonomial_add, Units.val_mul])
    (fun μ i => by simpa using kMonomial_mul_x (C := C) (q := q) μ 1 i 0)
    (fun μ i => by simpa using kMonomial_mul_x (C := C) (q := q) μ (-1) i 0)
    (fun i => by
      have h : Finsupp.single i (-1 : ℤ) = -Finsupp.single i 1 := by simp
      have e : ((kMonomial C q (-Finsupp.single i 1) : (QuantumAffine C q)ˣ) : QuantumAffine C q) =
          k C q (-1) i := by
        rw [← h, kMonomial_single, zpow_neg_one]
        rfl
      simp only [RootDatum.rootLattice, LatticeDatum.root_mk, kMonomial_single, zpow_one, e]
      exact x_zero_commutator i)
    (fun _ _ hij => x_mul_x_of_ne hij 0 0)
    (fun _ _ hij => qSerre_x_zero 1 hij) (fun _ _ hij => qSerre_x_zero (-1) hij)

/-- The restriction of a finite-dimensional module over the quantum affine algebra to the finite
quantum group, through `ofFinite`, as a representation.

See more: hernandez-kirillov-reshetikhin-conjecture p.10 -/
noncomputable def restrict (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V] :
    Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)) where
  V := V
  ρ := (Algebra.lsmul ℂ ℂ V).comp (ofFinite C q)

end QuantumAffine

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (q : ℂˣ)
  (R : LatticeDatum C Λ)

/-- A representation has a composition series: it is finite-dimensional. -/
theorem exists_compositionSeries (M : Hopf.FDRep ℂ (Uq ℂ q R)) :
    ∃ s : CompositionSeries (Submodule (Uq ℂ q R) (RepModule M.ρ)), s.head = ⊥ ∧ s.last = ⊤ :=
  have : FiniteDimensional ℂ (RepModule M.ρ) := inferInstanceAs (FiniteDimensional ℂ M.V)
  have : IsNoetherian (Uq ℂ q R) (RepModule M.ρ) := isNoetherian_of_tower ℂ inferInstance
  have : IsArtinian (Uq ℂ q R) (RepModule M.ρ) := isArtinian_of_tower ℂ inferInstance
  exists_compositionSeries_of_isNoetherian_isArtinian _ _

/-- The multiplicity `[M : L(λ)]`: the number of factors isomorphic to `L(λ)` in a composition
series of `M` as a module over `U_q(𝔤)`.  By the Jordan–Hölder theorem every series gives the same
number.  For a semisimple `M` it is the number of summands isomorphic to `L(λ)` in a decomposition
into simple modules, equal to `dim Hom(L(λ), M)`.

See more: standard textbooks
Convention: taken for every `q`. Where `q` is not a root of unity and `M` is of type 1, `M` is semisimple and this is the number of summands, as in the sources; at a root of unity it remains the composition multiplicity, which can exceed `dim Hom(L(λ), M)`. -/
noncomputable def multiplicity (M : Hopf.FDRep ℂ (Uq ℂ q R)) (wt : Λ →+ ℤ) : ℕ :=
  CompositionMultiplicity.chainCount (SimpleModule q R wt) (exists_compositionSeries q R M).choose

end Uq

end QuantumGroup
