/-
The quantum coadjoint action of De Concini, Kac and Procesi: proof.
-/
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow.Action
import Canon.Lemmas.AlgebraicGeometry.HolomorphicPoisson
import Canon.Lemmas.FurtherTheory.BiholomorphicMap
import Canon.Lemmas.QuantumGroup.DCK.CoadjointBasics
import Canon.Lemmas.QuantumGroup.DCK.CoadjointFlow
import Canon.Lemmas.QuantumGroup.DCK.FormFree
import Canon.QuantumGroup.DeConciniKacDividedPower.Proofs.Span
import Canon.QuantumGroup.DualPoissonGroup.Proofs.BracketComparison
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CoordinateEquiv
import Canon.QuantumGroup.DualPoissonGroup.Proofs.LCenterComul
import Canon.QuantumGroup.DeConciniKacDividedPower.Statements

/-!
# The quantum coadjoint action: proof

The derivations `e_i`, `f_i` have exponential flows on `Ô(Z₀) ⊗ U_ε` because they are triangular
on generators; the group of these automorphisms moves the points by the flows of the `E_i ^ l` and
`F_i ^ l`, whose orbits are the symplectic leaves, and induces the isomorphisms of the fibres.

## Main results

* `Uq.deConciniKacSpecialization_quantumCoadjointAction_proved`
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

/-- The `l`-centre with the bracket of the quantisation is the algebra of regular functions of
the dual group with a nonzero multiple of a standard Poisson structure. -/
theorem exists_algEquiv_centralLCenterPoisson {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (hC : C.IsFiniteType) {l : ℕ} (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) {ε : ℂˣ} (hε : IsPrimitiveRoot (ε : ℂ) l) {w : List I}
    (hw : C.IsLongestWord w) :
    ∃ (θ : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
        deConciniKacSpecialization.centralLCenter ℂ C ε w l
          hC hl hodd hε (Or.inl hd))
      (Q : PoissonAlgebra ℂ (CartanMatrix.dualGroupFunctions C.cartan)) (t : ℂ),
      t ≠ 0 ∧ (∃ c, CartanMatrix.IsStandardDualPoisson C hC c Q) ∧
        ∀ f g, (centralLCenterPoisson hC hl hodd hd hε hw).bracket (θ f) (θ g) =
          t • θ (Q.bracket f g) := by
  have h1 := contractRight_aug_lCenterComul hC hl hodd hd hε hw
  have h2 := contractLeft_aug_lCenterComul hC hl hodd hd hε hw
  have h3 := lCenterComul_bracket hC hl hodd hd hε hw
  obtain ⟨θ, hθ0, hθD⟩ := exists_coordinateEquiv h1 (lCenterComul_torus hC hl hodd hd hε hw)
    (lCenterComul_negMonomial_mem hC hl hodd hd hε hw)
    (lCenterComul_posMonomial_mem hC hl hodd hd hε hw) h2 h3
    (fun _ _ hr => lCenterComul_simple_pos hC hl hodd hd hε hw hr)
    (fun _ _ hr => lCenterComul_simple_neg hC hl hodd hd hε hw hr)
    (lCenterComul_assoc hC hl hodd hd hε hw)
  obtain ⟨Q, t, ht, hQ, hbr⟩ :=
    exists_standardDualPoisson hC hl hodd hd hε hw h1 h3 h2 θ hθ0 hθD
  refine ⟨(θ.trans (lCenterEquiv hC hl hodd hd hε hw)).trans
    (centralLCenterEquiv hC hl hodd hd hε), Q, t, ht, hQ, fun f g => ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  have h := coe_lCenterEquiv_bracket hC hl hodd hd hε hw (θ f) (θ g)
  rw [hbr, map_smul] at h
  exact Eq.trans (coe_centrePoisson_bracket _ _) h.symm

/-- **The quantum coadjoint action permutes the fibres of `U_ε` along symplectic leaves.**

Route: the argument of De Concini, Kac and Procesi. `Z₀` is central by `lCenter_le_center`, and
`U_ε` is free of finite rank over it by `exists_basis_centralLCenter`. The structure of `Z₀` is
`exists_algEquiv_centralLCenter`, its Poisson bracket `isBracket_iff_centralLCenterPoisson`; the
derivations `e_i`, `f_i`, which are multiples of Hamiltonian derivations on `Z₀`, are
`exists_coadjointDerivation`; the Hamiltonian vectors of their functions fill those of `Z₀`
(`exists_mem_apply_centralLCenterPoisson_eq`); the group of exponentials, its orbits and the
isomorphisms of fibres are `ExponentialFlow.exists_exponentialAction`. Departures: the exponential
series converge because the derivations are triangular on generators, with no explicit formulas for
the flows, and the identification of `Spec Z₀` with the dual Poisson group
(`exists_algEquiv_centralLCenterPoisson`) is not used by the rest of the argument. -/
theorem deConciniKacSpecialization_quantumCoadjointAction_proved {I : Type*} [Fintype I]
    [DecidableEq I]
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
            Nonempty (Algebra.FibreAlgebra U χ ≃ₐ[ℂ] Algebra.FibreAlgebra U χ') := by
  intro U
  have hfin := hC.1
  have hsmooth := smooth_centralLCenter hfin hl hodd hd hε hw
  have : Nontrivial U := (counitSpec ℂ C ε).toRingHom.domain_nontrivial
  refine ⟨lCenter_le_center hfin hl hodd hd hε w, free_deConciniKacFormAlgebra, fun i =>
      dividedPowerParameter_facts hfin hl hodd hd hε i,
    moduleFinite_centralLCenter hfin hl hodd hd hε hw,
    length_eq_ncard_positiveRoots hw, exists_algEquiv_centralLCenter hfin hl hodd hd hε hw,
    hsmooth, centralLCenterPoisson hfin hl hodd hd hε hw,
    isBracket_iff_centralLCenterPoisson hfin hl hodd hd hε hw,
    exists_algEquiv_centralLCenterPoisson hfin hl hodd hd hε hw, ?_,
    injective_tmul_one_centralLCenter hfin hl hodd hd hε hw, ?_⟩
  · exact PoissonAlgebra.exists_holomorphicFunctions_bracket_of_monomials
      ((lCenterEquiv hfin hl hodd hd hε hw).trans
        (centralLCenterEquiv hfin hl hodd hd hε)) _
  · have : @IsScalarTower ℂ (deConciniKacSpecialization.centralLCenter ℂ C ε w l
          hfin hl hodd hε (Or.inl hd))
        (deConciniKacSpecialization ℂ C ε)
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hbasis := exists_basis_centralLCenter hfin hl hodd hd hε hw
    choose c D δ hc hrel hD hDδ hbr hgen using
      fun j => exists_coadjointDerivation hfin hl hodd hd hε hw j
    simp only [FurtherTheory.isBiholomorphic_iff_comp_mem]
    exact ExponentialFlow.exists_exponentialAction hbasis.choose_spec.choose
      (injective_tmul_one_centralLCenter hfin hl hodd hd hε hw) _ _ _
      (fun j => centralPowerLift hfin hl hodd hd hε hw j) c hc
      (fun j => ⟨D j, δ j, hrel j, hD j, hDδ j,
        fun g => by rw [hDδ j g]; exact mem_centralLCenter.1 (δ j g).2,
        fun g => hbr j g _ ((isBracket_iff_centralLCenterPoisson hfin hl hodd hd hε hw
          (centralPowerLift hfin hl hodd hd hε hw j) g _).2 rfl), hgen j⟩)
      fun χ h T hx hT => exists_mem_apply_centralLCenterPoisson_eq hfin hl hodd hd hε hw χ h
        (fun i a ha => (show a = centralPowerLift hfin hl hodd hd hε hw (Sum.inl i) from
          Subtype.ext (Subtype.ext (ha.trans (by
            simp [centralPowerLift, powerLift, dckLocalMk_localE])))) ▸ hx (Sum.inl i))
        (fun i a ha => (show a = centralPowerLift hfin hl hodd hd hε hw (Sum.inr i) from
          Subtype.ext (Subtype.ext (ha.trans (by
            simp [centralPowerLift, powerLift, dckLocalMk_localF])))) ▸ hx (Sum.inr i)) hT

end Uq

end QuantumGroup

end
