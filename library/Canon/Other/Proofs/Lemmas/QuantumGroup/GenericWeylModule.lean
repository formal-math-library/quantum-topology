import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.ToGeneric
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Character
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Trace

/-!
# Weyl modules at a transcendental parameter

At a `ζ` that satisfies no polynomial over `ℚ` the specialised form receives the quantum group
`U_ζ` over the ground field surjectively. The Weyl module of a dominant weight then is the simple
module of that weight, so its character is Weyl's and the trace of `K_{2ρ}` on it is the value of
that character at `2ρ`.
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))

variable (n : I → ℕ)

include hζ in
/-- At a transcendental parameter the Weyl module is the simple module of the quantum group over
the field with the same highest weight, its highest weight vector that of the simple module. -/
theorem exists_equiv_dominantModule (hD : D.IsFiniteType) :
    ∃ e : QuantumGroup.DominantModule D ζ (fun i => (n i : ℤ)) ≃ₗ[k] WeylModule D ζ n,
      (∀ (x : QuantumGroup D.rootLattice ζ) v, e (x • v) = fieldHom D hζ x • e v) ∧
        e ((QuantumGroup.singularSubmodule D ζ fun i => (n i : ℤ)).mkQ
          (QuantumGroup.Verma.mk D ζ (fun i => (n i : ℤ)) 1)) = weylVector D ζ n := by
  classical
  let := quantumGroupModule D hζ (WeylModule D ζ n)
  have := isScalarTower_quantumGroupModule (D := D) hζ (WeylModule D ζ n)
  have hq : ∀ m : ℕ, 0 < m → ζ ^ m ≠ 1 := fun m hm e => by
    have := zpow_injective_of_evalLaurent hζ (a₁ := (m : ℤ)) (a₂ := 0) (by simpa using e)
    omega
  set l : I → ℤ := fun i => (n i : ℤ)
  set v := weylVector D ζ n
  have hl : D.weightLattice.IsDominant l := fun i => Int.natCast_nonneg _
  have hv : v ∈ QuantumGroup.weightSpace D ζ (WeylModule D ζ n) l :=
    QuantumGroup.mem_weightSpace.2 fun i => by
      change fieldHom D hζ (QuantumGroup.K (D.rootLattice.root i)) • v = _
      rw [fieldHom_K]
      rw [← genericAction_apply hζ, genericAction_K hζ]
      exact (mem_weightSpace.1 weylVector_mem_weightSpace).1 i
  have hE : ∀ i, (QuantumGroup.E i : QuantumGroup D.rootLattice ζ) • v = 0 := fun i => by
    change fieldHom D hζ (QuantumGroup.E i) • v = 0
    rw [fieldHom_E]
    rw [← genericAction_apply hζ, genericAction_E hζ]
    exact dividedE_smul_weylVector i one_ne_zero
  have hF : ∀ i, (QuantumGroup.F i : QuantumGroup D.rootLattice ζ) ^ (n i + 1) • v = 0 :=
      fun i => by
    change fieldHom D hζ (QuantumGroup.F i ^ (n i + 1)) • v = 0
    have e : (QuantumGroup.F i : GenericQuantumGroup D) ^ (n i + 1) =
        qFactorial (qVar ^ D.d i) (n i + 1) •
          ((lusztigForm.dividedF D i (n i + 1) : lusztigForm D) : GenericQuantumGroup D) := by
      change _ = _ • QuantumGroup.dividedF i (n i + 1)
      rw [QuantumGroup.dividedF, smul_smul,
        mul_inv_cancel₀ (QuantumGroup.qFactorial_ne_zero (QuantumGroup.parameterIsGeneric_qVar i)
          _), one_smul]
    rw [map_pow, fieldHom_F, ← map_pow, e, genericHom_smul_coe,
      smul_assoc, dividedF_smul_weylVector i (Nat.lt_succ_self _), smul_zero]
  have hker : QuantumGroup.singularSubmodule D ζ l ≤
      LinearMap.ker (QuantumGroup.Verma.desc hv hE) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, QuantumGroup.singularVector,
      QuantumGroup.Verma.desc_mk, QuantumGroup.negHom_theta_pow]
    simpa [l] using hF i)
  set φ := (QuantumGroup.singularSubmodule D ζ l).liftQ _ hker
  have hone : φ ((QuantumGroup.singularSubmodule D ζ l).mkQ
      (QuantumGroup.Verma.mk D ζ l 1)) = v := by
    simp [φ, QuantumGroup.Verma.desc_mk]
  have hsurj : Function.Surjective φ := fun w => by
    obtain ⟨u, rfl⟩ := WeylModule.mk_surjective (D := D) (ζ := ζ) (n := n) w
    obtain ⟨x, rfl⟩ := fieldHom_surjective hζ u
    refine ⟨x • (QuantumGroup.singularSubmodule D ζ l).mkQ (QuantumGroup.Verma.mk D ζ l 1), ?_⟩
    rw [map_smul, hone, WeylModule.mk_eq_smul]
    rfl
  have := QuantumGroup.isSimpleModule_dominantModule hl hq hD
  have hinj : Function.Injective φ := ((LinearMap.injective_or_eq_zero φ)).resolve_right fun h =>
    weylVector_ne_zero D ζ n (hone.symm.trans (by rw [h]; rfl))
  exact ⟨(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).restrictScalars k, fun x u => map_smul φ x u,
    hone⟩

include hζ in
/-- At a transcendental parameter the Weyl module is finite-dimensional and the trace of `K_{2ρ}`
on it is the value of Weyl's character at `2ρ`. -/
theorem exists_isWeylCharacter_trace_pivotalElement (hD : D.IsFiniteType) :
    FiniteDimensional k (WeylModule D ζ n) ∧
      ∃ χ, D.IsWeylCharacter (fun i => (n i : ℤ)) χ ∧
        LinearMap.trace k (WeylModule D ζ n)
            (DistribSMul.toLinearMap k (WeylModule D ζ n) (pivotalElement D ζ)) =
          χ.coeff.sum fun μ c => (c : k) * ((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k) := by
  classical
  let := quantumGroupModule D hζ (WeylModule D ζ n)
  have := isScalarTower_quantumGroupModule (D := D) hζ (WeylModule D ζ n)
  have hq : ∀ m : ℕ, 0 < m → ζ ^ m ≠ 1 := fun m hm e => by
    have := zpow_injective_of_evalLaurent hζ (a₁ := (m : ℤ)) (a₂ := 0) (by simpa using e)
    omega
  set l : I → ℤ := fun i => (n i : ℤ)
  have hl : D.weightLattice.IsDominant l := fun i => Int.natCast_nonneg _
  obtain ⟨e, he, -⟩ := exists_equiv_dominantModule hζ n hD
  have := QuantumGroup.finiteDimensional_dominantModule hl hq hD
  have hfd : FiniteDimensional k (WeylModule D ζ n) := Module.Finite.equiv e
  refine ⟨hfd, _, QuantumGroup.isWeylCharacter_dominantModule hD hq hl, ?_⟩
  set V := QuantumGroup.DominantModule D ζ l
  rw [← LinearMap.trace_conj' _ e.symm]
  set T := e.symm.conj
    (DistribSMul.toLinearMap k (WeylModule D ζ n) (pivotalElement D ζ)) with hT
  have hTK : ∀ x : V, T x = (QuantumGroup.K D.twoRho : QuantumGroup D.rootLattice ζ) • x := by
    intro x
    rw [hT, LinearEquiv.conj_apply_apply]
    simp only [LinearEquiv.symm_symm, DistribSMul.toLinearMap_apply]
    refine e.symm_apply_eq.2 ?_
    rw [he]
    rw [fieldHom_K]
    rw [← genericAction_apply hζ, genericAction_K hζ]
    rfl
  have hK : ∀ μ, ∀ x ∈ QuantumGroup.weightSpace D ζ V μ,
      T x = ((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k) • x := fun μ x hx => by
    rw [hTK, QuantumGroup.K_smul_of_mem_weightSpace hx]
  obtain ⟨hv', hE', hgen'⟩ := QuantumGroup.generator_spec (D := D) (q := ζ) (l := l)
  have hint : DirectSum.IsInternal fun μ => QuantumGroup.weightSpace D ζ V μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (QuantumGroup.iSupIndep_weightSpace hq) (QuantumGroup.isTypeOne_of_generated hv' hE' hgen')
  have hfin := QuantumGroup.finite_weights (D := D) (V := V) hq
  have hmaps : ∀ μ, Set.MapsTo T (QuantumGroup.weightSpace D ζ V μ)
      (QuantumGroup.weightSpace D ζ V μ) := fun μ x hx => by
    rw [SetLike.mem_coe, hK μ x hx]; exact Submodule.smul_mem _ _ hx
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps]
  have hs : (QuantumGroup.formalCharacter D ζ V).coeff.support ⊆ hfin.toFinset := fun μ hμ => by
    rw [Finsupp.mem_support_iff, QuantumGroup.formalCharacter_coeff μ hq] at hμ
    exact hfin.mem_toFinset.2 fun h => hμ (by rw [h, finrank_bot, Nat.cast_zero])
  rw [Finsupp.sum_of_support_subset _ hs _ fun μ _ => by simp]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show T.restrict (hmaps μ) =
      ((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k) • LinearMap.id from
    LinearMap.ext fun x => Subtype.ext (hK μ x x.2), map_smul, LinearMap.trace_id,
    QuantumGroup.formalCharacter_coeff μ hq, smul_eq_mul, Int.cast_natCast, mul_comm]

end Canon.LusztigSpecialisation

end
