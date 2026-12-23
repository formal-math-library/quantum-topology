import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointGenerators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreFunctional
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight

/-!
# Tables invariant under the adjoint action

A table gives a value at each rescaled monomial of the core subalgebra, and so a linear
functional on it. It is invariant when it gives zero at the adjoint action of the generators. A
rescaled monomial is a weight vector, so an invariant table vanishes off the weight zero and is
invariant under conjugation by the `K γ`.

## Main definitions

* `Canon.FormalQuantumGroup.IsAdjointInvariantTable`: invariant tables.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_tableFunctional`: the functional of a table.
* `Canon.FormalQuantumGroup.IsAdjointInvariantTable.exists_conj_K`: conjugation by `K γ`.
* `Canon.FormalQuantumGroup.IsStandardData.isAdjointInvariantTable_trace`: trace tables.
-/

open PowerSeries Finsupp

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The table `f` of values at the rescaled monomials gives zero at the adjoint action of `H i`,
`E i` and `F i` on a rescaled monomial, read in any expansion with coefficients tending to zero. -/
def IsAdjointInvariantTable (h : IsStandardData D d w) (f : PBWIndex w → PowerSeries k) : Prop :=
  ∀ u ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d),
    ∀ (J : PBWIndex w) (e : PBWIndex w → PowerSeries k), IsAdicNull (X : PowerSeries k) e →
      HasAdicSum (X : PowerSeries k) (fun K ↦ e K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K)
        (rootExtend (h.adjoint u) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J)) →
      HasAdicSum (X : PowerSeries k) (fun K ↦ e K * f K) 0

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- The linear functional of a table. -/
theorem exists_tableFunctional (g : PBWIndex w → PowerSeries k) :
    ∃ G : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k,
      ∀ (x : coreTensorPower D d w h 1) (c : PBWIndex w → PowerSeries k),
        IsAdicNull (X : PowerSeries k) c →
        HasAdicSum (X : PowerSeries k) (fun J ↦ c J • (h.coreMonomial J : RootPower D.a d 1))
          (x : RootPower D.a d 1) →
        HasAdicSum (X : PowerSeries k) (fun J ↦ c J * g J) (G x) := by
  choose c hc hx using h.exists_coreExpansion
  choose G hG using fun x ↦ exists_hasAdicSum_series (hc x) g
  have hu : ∀ (x : coreTensorPower D d w h 1) (c' : PBWIndex w → PowerSeries k),
      HasAdicSum (X : PowerSeries k) (fun J ↦ c' J • (h.coreMonomial J : RootPower D.a d 1))
        (x : RootPower D.a d 1) → c' = c x := fun x c' hc' ↦ funext fun J ↦ by
    have hext : ∀ b : PBWIndex w → PowerSeries k,
        HasAdicSum (X : PowerSeries k) (fun J ↦ b J • (h.coreMonomial J : RootPower D.a d 1))
          (x : RootPower D.a d 1) →
        HasAdicSum (X : PowerSeries k)
          (fun J : Fin 1 → PBWIndex w ↦ b (J 0) • coreTensorBasis D d w h J)
          (x : RootPower D.a d 1) := fun b hb ↦ by
      convert hb.comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)) using 2 with J
      simp [Function.comp, coreMonomial, Equiv.funUnique, show (fun _ ↦ J 0) = J from
        funext fun i ↦ congrArg J (Subsingleton.elim _ _)]
    exact congrFun (coreTensorBasis_coeff_unique h.isTopologicalBasis (hext c' hc')
      (hext _ (hx x))) fun _ ↦ J
  refine ⟨{ toFun := G, map_add' := fun x y ↦ ?_, map_smul' := fun r x ↦ ?_ },
    fun x c' _ hc' ↦ ?_⟩
  · refine (hG (x + y)).unique series_eq_zero ?_
    rw [← hu (x + y) (c x + c y)
      (by simpa [Pi.add_def, add_smul] using (hx x).add (hx y))]
    simpa [Pi.add_def, add_mul] using (hG x).add (hG y)
  · refine (hG (r • x)).unique series_eq_zero ?_
    rw [← hu (r • x) (r • c x) (by simpa [Pi.smul_def, mul_smul] using (hx x).smul r)]
    simpa [Pi.smul_def, mul_assoc] using (hG x).smul r
  · rw [hu x c' hc']
    exact hG x

omit [CharZero k] in
/-- A rescaled monomial is a weight vector. -/
theorem exists_isRootWeight_coreMonomial (J : PBWIndex w) :
    ∃ γ, IsRootWeight D d γ (coreTensorBasis D d w h fun _ : Fin 1 ↦ J) := by
  refine ⟨∑ r, J.2.2 r • D.wordRoot w r - ∑ r, J.1 r • D.wordRoot w r, ?_⟩
  rw [show coreTensorBasis D d w h (fun _ : Fin 1 ↦ J) = (h.coreMonomial J : RootPower D.a d 1)
    from rfl, h.coe_coreMonomial]
  refine IsRootWeight.smul (fun i ↦ ?_) _
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (FormalQuantumGroup.mk D.a d u) =
        FormalQuantumGroup.mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling h.isFiniteType (one_ne_zero (α := k))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) i
    exact ⟨T.restrictScalars k, hT⟩
  rw [← map_mul, ← map_mul, ← map_sub, H_mul_pbwMonomial_of_descent hT w J.1 J.2.2 J.2.1 i,
    map_smul]

omit [CharZero k] in
/-- **The tables of the quantum traces are invariant.** -/
theorem isAdjointInvariantTable_trace {n : ℕ} (φ : MatrixRep D.a d n) :
    IsAdjointInvariantTable h
      fun K ↦ φ.rootTrace w (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) :=
  fun _ hu _ _ _ hsum ↦ h.hasAdicSum_traceTable_adjoint φ hu hsum

end IsStandardData

variable {h : IsStandardData D d w} {f : PBWIndex w → PowerSeries k}

/-- Conjugation by `K γ` multiplies a rescaled monomial by a factor that an invariant table does
not see. -/
theorem IsAdjointInvariantTable.exists_conj_K (hf : IsAdjointInvariantTable h f) (γ : I →₀ ℤ)
    (J : PBWIndex w) :
    ∃ s : PowerSeries k, rootLeg D.a d 0 (K D.a d γ) * coreTensorBasis D d w h (fun _ : Fin 1 ↦ J) *
        rootLeg D.a d 0 (K D.a d (-γ)) = s • coreTensorBasis D d w h (fun _ : Fin 1 ↦ J) ∧
      s * f J = f J := by
  classical
  obtain ⟨δ, hδ⟩ := h.exists_isRootWeight_coreMonomial J
  refine ⟨_, by rw [hδ.K_mul h.coe_scaling, smul_mul_assoc, mul_assoc, rootLeg_K_mul_neg, mul_one],
    ?_⟩
  have h0 : ∀ i, ((D.rootLattice.coroot i δ : ℤ) : k) ≠ 0 → f J = 0 := fun i hi ↦ by
    set r : PowerSeries k := PowerSeries.C ((D.rootLattice.coroot i δ : ℤ) : k)
    have := hf _ (Or.inl (Or.inl ⟨i, rfl⟩)) J (fun K ↦ if K = J then r else 0)
      (fun N ↦ (Set.finite_singleton J).subset fun K hK ↦ by
        by_contra hne
        exact hK ⟨0, by simp [show K ≠ J from hne]⟩) (by
        rw [h.rootExtend_adjoint_H, hδ i]
        convert hasAdicSum_single (t := (X : PowerSeries k)) J
          (r • coreTensorBasis D d w h fun _ : Fin 1 ↦ J) using 1
        · funext K
          rcases eq_or_ne K J with rfl | hK
          · simp
          · simp [hK]
        · exact (algebraMap_smul (PowerSeries k) _ _).symm)
    have e : (0 : PowerSeries k) = r * f J := this.unique series_eq_zero (by
      convert hasAdicSum_single (t := (X : PowerSeries k)) J (r * f J) using 1
      funext K
      rcases eq_or_ne K J with rfl | hK
      · simp
      · simp [hK])
    exact (mul_eq_zero.1 e.symm).resolve_left fun e0 ↦ hi (PowerSeries.C_injective
      (e0.trans (map_zero _).symm))
  by_cases hz : ∀ i, ((D.rootLattice.coroot i δ : ℤ) : k) = 0
  · rw [show D.form γ δ = 0 by
      rw [IsRootWeight.form_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [Int.cast_eq_zero.1 (hz i), mul_zero, mul_zero],
      Int.cast_zero, zero_mul,
      show QuantumGroup.formalExp (0 : k) = 1 by
        simpa using QuantumGroup.formalExp_intCast_mul (0 : ℤ) (1 : k),
      Units.val_one, map_one, one_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    rw [h0 i hi, mul_zero]

end Canon.FormalQuantumGroup

end
