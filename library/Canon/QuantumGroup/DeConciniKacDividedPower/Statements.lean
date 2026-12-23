/-
The quantum coadjoint action of De Concini, Kac and Procesi: statement.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Canon.FurtherTheory.BiholomorphicMap
import Canon.QuantumGroup.DeConciniKacBracket
import Canon.QuantumGroup.DeConciniKacDividedPower
import Canon.QuantumGroup.DeConciniKacFormAlgebra
import Canon.QuantumGroup.DeConciniKacLCenter
import Canon.QuantumGroup.DualPoissonGroup
import Canon.QuantumGroup.RootLattice
import Canon.RingTheory.FibreAlgebra
import Canon.RingTheory.Poisson.SymplecticLeaf
import Canon.RootSystem.ReducedWord
import Canon.RootSystem.Semisimple

/-!
# The quantum coadjoint action: statement

The derivations by the divided powers `E_i^l / [l]_i!` and `F_i^l / [l]_i!` integrate to
automorphisms of the De Concini–Kac algebra extended to holomorphic functions on `Spec Z₀`; the
group they generate moves the points along symplectic leaves and carries fibres to fibres.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

/-- **The quantum coadjoint action permutes the fibres of `U_ε` along symplectic leaves** (De
Concini, Kac, Procesi).  Let `C` be the Cartan datum of a semisimple complex Lie algebra, let
`l > 1` be odd and prime to every symmetrizer `d i`, let `ε` be a primitive `l`-th root of unity,
let `U` be the De Concini–Kac form at `v = ε` and `Z ⊆ U` its `l`-centre for a reduced word `w`
of the longest element.  The form over `ℂ[v, v⁻¹]` is free, so the form over the local ring at
`v = ε`, its localisation, is free too and has the same reduction `U`; the `v_i - v_i⁻¹` and
`[m]_i`, `0 < m < l`, are units there and `[l]_i!` has a simple zero.  `Z` is central, `U` is
finite over it, and `Z` is polynomial in the `E_β^l`, `F_β^l` tensor Laurent in the `K_i^l`,
hence smooth; the bracket of the quantisation makes it a Poisson algebra, isomorphic up to a
nonzero multiple to the regular functions of the dual group `G*` with a standard structure, and
extends to the holomorphic functions on the points of `Z`.  The derivations `e_i`, `f_i` of `U` keep `Z`, extend to
`Ô(Z) ⊗[Z] U`, and their exponential series have as sums automorphisms of it.  Each element `σ`
of the group these generate maps `Ô(Z)` onto itself by composition with a biholomorphic map `σ*`
of the points; the orbits are the symplectic leaves; and `σ` induces an isomorphism of the fibre
algebras at `σ* χ` and `χ`, so the fibres over one leaf are isomorphic.

Catalogue: qt-thm-w-quantum-coadjoint-action-permutes-the-fibres-of
Convention: the symmetrizers are coprime on every simple factor; the text's coprime integers are unique only then.
First proved or stated (we believe): De Concini, Kac (1990), Representations of quantum groups at roots of 1 [introduction of the action]; De Concini, Kac, Procesi (1992), Quantum coadjoint action [identification of orbits with symplectic leaves]. -/
theorem deConciniKacSpecialization_quantumCoadjointAction {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSemisimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l)
    (w : List I) (hw : C.IsLongestWord w) :
    let U := deConciniKacSpecialization ℂ C ε
    deConciniKacSpecialization.lCenter ℂ C ε w l ≤ Subalgebra.center ℂ U ∧
    let Z := deConciniKacSpecialization.centralLCenter ℂ C ε w l hC.1 hl hodd hε (Or.inl hd)
    Module.Free (laurentSubalgebra ℂ ℂ) (DeConciniKacFormAlgebra ℂ (RootDatum.rootLattice C)) ∧
    (∀ i, ((ε ^ C.d i : ℂˣ) : ℂ) - ((ε ^ C.d i)⁻¹ : ℂˣ) ≠ 0 ∧
      (∀ m : ℕ, 0 < m → m < l → qInt (ε ^ C.d i) (m : ℤ) ≠ 0) ∧
      RatFunc.eval (RingHom.id ℂ) (ε : ℂ)
          (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero ^ C.d i) l) = 0 ∧
      RatFunc.eval (RingHom.id ℂ) (ε : ℂ)
          (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero ^ C.d i) l /
            (RatFunc.X - RatFunc.C (ε : ℂ))) ≠ 0) ∧
    Module.Finite Z U ∧
    w.length = C.positiveRoots.ncard ∧
    (∃ e : (MvPolynomial (Fin w.length ⊕ Fin w.length) ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (I →₀ ℤ))
        ≃ₐ[ℂ] Z,
      (∀ r, algebraMap Z U (e (MvPolynomial.X (Sum.inl r) ⊗ₜ 1)) =
          deConciniKacSpecialization.posRootVector ℂ C ε w r ^ l ∧
        algebraMap Z U (e (MvPolynomial.X (Sum.inr r) ⊗ₜ 1)) =
          deConciniKacSpecialization.negRootVector ℂ C ε w r ^ l) ∧
      ∀ μ, algebraMap Z U (e (1 ⊗ₜ AddMonoidAlgebra.single μ 1)) =
        deConciniKacSpecialization.K ℂ C ε ((l : ℤ) • μ)) ∧
    Algebra.Smooth ℂ Z ∧
    ∃ P : PoissonAlgebra ℂ Z,
      (∀ (a b : Z) (c : U), deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
          (algebraMap Z U a) (algebraMap Z U b) c ↔ c = algebraMap Z U (P.bracket a b)) ∧
      (∃ (θ : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ] Z)
          (Q : PoissonAlgebra ℂ (CartanMatrix.dualGroupFunctions C.cartan)) (t : ℂ),
        t ≠ 0 ∧ (∃ c, CartanMatrix.IsStandardDualPoisson C hC.1 c Q) ∧
          ∀ f g, P.bracket (θ f) (θ g) = t • θ (Q.bracket f g)) ∧
      (∃ P' : PoissonAlgebra ℂ (Algebra.holomorphicFunctions Z),
        ∀ a b : Z, P'.bracket (algebraMap Z (Algebra.holomorphicFunctions Z) a)
            (algebraMap Z (Algebra.holomorphicFunctions Z) b) =
          algebraMap Z (Algebra.holomorphicFunctions Z) (P.bracket a b)) ∧
      Function.Injective (fun f : Algebra.holomorphicFunctions Z => f ⊗ₜ[Z] (1 : U)) ∧
      ∃ exp : I ⊕ I → ℂ →
          (Algebra.HolomorphicExtension Z U ≃ₐ[ℂ] Algebra.HolomorphicExtension Z U),
        (∀ j, ∃ (D : U →ₗ[ℂ] U)
            (D' : Algebra.HolomorphicExtension Z U →ₗ[ℂ] Algebra.HolomorphicExtension Z U),
          (∀ x y, Sum.elim
              (fun i => deConciniKacSpecialization.IsDividedPowerCommutatorE ℂ
                C ε i l)
              (fun i => deConciniKacSpecialization.IsDividedPowerCommutatorF ℂ
                C ε i l) j x y ↔
            y = D x) ∧
          (∀ x y, D (x * y) = D x * y + x * D y) ∧
          (∀ a : Z, D (algebraMap Z U a) ∈ deConciniKacSpecialization.lCenter ℂ C ε w l) ∧
          (∀ x y, D' (x * y) = D' x * y + x * D' y) ∧
          (∀ u : U, D' (1 ⊗ₜ[Z] u) = 1 ⊗ₜ[Z] D u) ∧
          ∀ t x y, Algebra.HolomorphicExtension.SeriesSumsTo
              (fun n => (t ^ n / (n.factorial : ℂ)) • (⇑D')^[n] x) y ↔ y = exp j t x) ∧
        let G : Subgroup
            (Algebra.HolomorphicExtension Z U ≃ₐ[ℂ] Algebra.HolomorphicExtension Z U) :=
          Subgroup.closure (Set.range fun p : (I ⊕ I) × ℂ => exp p.1 p.2)
        ∃ star : G → ((Z →ₐ[ℂ] ℂ) ≃ (Z →ₐ[ℂ] ℂ)),
          (∀ σ : G,
            σ.1 '' Set.range (fun f : Algebra.holomorphicFunctions Z => f ⊗ₜ[Z] (1 : U)) =
                Set.range (fun f : Algebra.holomorphicFunctions Z => f ⊗ₜ[Z] (1 : U)) ∧
              FurtherTheory.IsBiholomorphic (star σ) ∧
              ∀ f g : Algebra.holomorphicFunctions Z, g.1 = f.1 ∘ star σ →
                σ.1 (f ⊗ₜ[Z] (1 : U)) = g ⊗ₜ[Z] (1 : U)) ∧
          (∀ χ χ', χ' ∈ P.symplecticLeaf χ ↔ ∃ σ, star σ χ = χ') ∧
          (∀ σ χ χ', star σ χ = χ' →
            ∃ e : Algebra.FibreAlgebra U χ' ≃ₐ[ℂ] Algebra.FibreAlgebra U χ,
            ∀ (u : U) (m : ℕ) (f : Fin m → Algebra.holomorphicFunctions Z) (v : Fin m → U),
              σ.1 (1 ⊗ₜ[Z] u) = ∑ j, f j ⊗ₜ[Z] v j →
              e (Algebra.FibreAlgebra.mk U χ' u) =
                ∑ j, (f j).1 χ • Algebra.FibreAlgebra.mk U χ (v j)) ∧
          ∀ χ χ', χ' ∈ P.symplecticLeaf χ →
            Nonempty (Algebra.FibreAlgebra U χ ≃ₐ[ℂ] Algebra.FibreAlgebra U χ') :=
  sorry

end Uq

end QuantumGroup
