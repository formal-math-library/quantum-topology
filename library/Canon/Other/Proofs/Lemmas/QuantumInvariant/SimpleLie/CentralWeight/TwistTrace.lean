import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointGenerators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RibbonAnchors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreFunctional
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspLinearity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.InvariantTable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.TraceDivisibility
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistValues

/-!
# The twist forms as invariant functionals

A twist form is a linear functional on the core subalgebra. It is the pairing with a central
element, so it is invariant under the adjoint action, and with the pivot it is a trace on the
lattice of elements with divisible defects.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_twistFunctional`: the functional.
* `Canon.FormalQuantumGroup.IsStandardData.twistFormValue_adjoint_eq_zero`: its invariance.
* `Canon.FormalQuantumGroup.IsStandardData.isAdjointInvariantTable_twist`: the tables.
* `Canon.FormalQuantumGroup.IsStandardData.twistFunctional_trace`: the trace property.
-/

open PowerSeries Finsupp

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

/-- **A twist form as a linear functional** on the core subalgebra. -/
theorem exists_twistFunctional (ε : ℤˣ) :
    ∃ τ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k,
      ∀ x : coreTensorPower D d w h 1,
        IsTwistFormValue D d w ε (x : RootPower D.a d 1) (τ x) := by
  choose f hf _ using fun x : coreTensorPower D d w h 1 ↦
    h.existsUnique_isTwistFormValue ε x.2
  refine ⟨{ toFun := f, map_add' := fun x y ↦ ?_, map_smul' := fun r x ↦ ?_ }, hf⟩
  · obtain ⟨s, u, hs, hu, hv⟩ := hf x
    obtain ⟨s', u', hs', hu', hv'⟩ := hf y
    obtain rfl := hs.unique hs'
    obtain rfl : u = u' := by
      split_ifs at hu hu' with hε
      · rw [hu, hu']
      · exact left_inv_eq_right_inv hu.1 hu'.2
    exact (hf (x + y)).unique h.isTopologicalBasis h.isUnit_det
      ⟨s, u, hs, hu, hv.add_right hv'⟩
  · obtain ⟨s, u, hs, hu, hv⟩ := hf x
    exact (hf (r • x)).unique h.isTopologicalBasis h.isUnit_det
      ⟨s, u, hs, hu, hv.smul_right r⟩

include h in
/-- The element paired by a twist form is central. -/
theorem exists_twistElement (ε : ℤˣ) {y : RootPower D.a d 1} {z : PowerSeries k}
    (hy : IsTwistFormValue D d w ε y z) :
    ∃ x : RootPower D.a d 1, (∀ u, Commute x u) ∧ IsClaspValue D d w x y z ∧
      ∀ y' z', IsTwistFormValue D d w ε y' z' → IsClaspValue D d w x y' z' := by
  obtain ⟨r, x, hr, hx, hv⟩ := hy
  refine ⟨x, fun u ↦ ?_, hv, fun y' z' hy' ↦ ?_⟩
  · obtain rfl := hr.unique (isRibbonSum_ribbonUnit h)
    split_ifs at hx with hε
    · rw [hx]; exact h.ribbonUnit_commute u
    · rw [show x = ↑(ribbonUnit h)⁻¹ from Units.eq_inv_of_mul_eq_one_left hx.2]
      exact (h.ribbonUnit_commute u).units_inv_left
  · obtain ⟨r', x', hr', hx', hv'⟩ := hy'
    obtain rfl := hr.unique hr'
    split_ifs at hx hx' with hε
    · rwa [hx, ← hx']
    · rwa [left_inv_eq_right_inv hx.1 hx'.2]

include h

/-- The value of a twist form at the adjoint action of `S a`, for `a` acting on central elements
by the scalar `c`. -/
theorem twistFormValue_adjoint (ε : ℤˣ) (a : FormalQuantumGroup D.a d) (c : PowerSeries k)
    (ha : ∀ x : RootPower D.a d 1, (∀ u, Commute x u) → rootExtend (h.adjoint a) x = c • x)
    {y : RootPower D.a d 1} {z z' : PowerSeries k} (hy : IsTwistFormValue D d w ε y z)
    (hy' : IsTwistFormValue D d w ε (rootExtend (h.adjoint (h.antipode a).unop) y) z') :
    z' = c * z := by
  obtain ⟨x, hx, hv, hx'⟩ := h.exists_twistElement ε hy
  have e := IsClaspValue.adjoint h a (hv.mem_coreTensorPower h) (hx' _ _ hy')
  rw [ha x hx] at e
  exact e.unique h.isTopologicalBasis h.isUnit_det (hv.smul_left c)

/-- A twist form is invariant under conjugation by `K_i`. -/
theorem twistFormValue_conj_K (ε : ℤˣ) (i : I) {y : RootPower D.a d 1} {z z' : PowerSeries k}
    (hy : IsTwistFormValue D d w ε y z)
    (hy' : IsTwistFormValue D d w ε (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))) * y *
      rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ)))) z') : z' = z := by
  have hS : (h.antipode (K D.a d (-single i (1 : ℤ)))).unop = K D.a d (single i (1 : ℤ)) := by
    rw [← Finsupp.single_neg, K_single_neg_one, K_single_one, kSeries, kSeries, smul_neg,
      ← neg_smul]
    exact antipodeHom_mk_expSeries _ _ (by
      rw [map_smul, antipode_freeH_eq_C, smul_constant, ← MulOpposite.op_smul, smul_neg, neg_smul,
        neg_neg])
  refine (h.twistFormValue_adjoint ε _ 1 (fun x hx ↦ ?_) hy
    (by rwa [hS, (h.rootExtend_adjoint_K i y).1])).trans (one_mul z)
  rw [(h.rootExtend_adjoint_K i x).2, one_smul, ← (hx _).eq, mul_assoc, ← map_mul, K_mul_K,
    neg_add_cancel, K_zero_eq_one, map_one, mul_one]

/-- **Invariance.** A twist form vanishes on the adjoint action of the generators. -/
theorem twistFormValue_adjoint_eq_zero (ε : ℤˣ) {u : FormalQuantumGroup D.a d}
    (hu : u ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d))
    {y : RootPower D.a d 1} (hy : y ∈ coreTensorPower D d w h 1) {z : PowerSeries k}
    (hz : IsTwistFormValue D d w ε (rootExtend (h.adjoint u) y) z) : z = 0 := by
  obtain ⟨z₀, hz₀, -⟩ := h.existsUnique_isTwistFormValue ε hy
  have key : ∀ a : FormalQuantumGroup D.a d, (h.antipode a).unop = -u →
      (∀ x : RootPower D.a d 1, (∀ v, Commute x v) → rootExtend (h.adjoint a) x = 0) →
      z = 0 := fun a hS ha ↦ by
    obtain ⟨r, x, hr, hx, hv⟩ := hz
    have hneg : IsTwistFormValue D d w ε
        (rootExtend (h.adjoint (h.antipode a).unop) y) ((-1) * z) := ⟨r, x, hr, hx, by
      convert hv.smul_right (-1) using 1
      rw [hS, neg_one_smul]
      refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := -rootExtend (h.adjoint u))
        fun v ↦ ?_) y
      rw [LinearMap.neg_apply, rootExtend_rootLeg, rootExtend_rootLeg, map_neg,
        LinearMap.neg_apply, map_neg]⟩
    simpa using h.twistFormValue_adjoint ε a 0 (fun x hx ↦ by rw [ha x hx, zero_smul])
      hz₀ hneg
  rcases hu with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · refine key (H D.a d i) (antipodeHom_H _ _ i) fun x hx ↦ ?_
    rw [h.rootExtend_adjoint_H, (hx _).eq, sub_self]
  · refine key (E D.a d i * K D.a d (-single i (1 : ℤ))) ?_ fun x hx ↦ ?_
    · rw [map_mul, MulOpposite.unop_mul,
        show (h.antipode (E D.a d i)).unop = _ from antipodeHom_E _ _ i, ← Finsupp.single_neg,
        K_single_neg_one, kSeries, smul_neg, ← neg_smul,
        show (h.antipode (FormalQuantumGroup.mk D.a d
            (expSeries (k := k) ((-half d i) • freeH i)))).unop = _ from
          antipodeHom_mk_expSeries (y := half d i • freeH i) _ _ (by
            rw [map_smul, antipode_freeH_eq_C, smul_constant, ← MulOpposite.op_smul, smul_neg,
              neg_smul, neg_neg]),
        mul_neg, ← mul_assoc, ← map_mul, neg_smul, expSeries_mul_neg, map_one, one_mul]
    · have hc : ∀ v, rootLeg D.a d (0 : Fin 1) v * x = x * rootLeg D.a d 0 v :=
        fun v ↦ (hx _).eq.symm
      rw [h.rootExtend_adjoint_mul, (h.rootExtend_adjoint_K i x).2, hc, mul_assoc, ← map_mul,
        K_mul_K, neg_add_cancel, K_zero_eq_one, map_one, mul_one, h.rootExtend_adjoint_E, hc, hc,
        mul_assoc, ← map_mul, ← mul_assoc, K_mul_K, add_neg_cancel, K_zero_eq_one, one_mul,
        sub_self]
  · refine key (K D.a d (single i (1 : ℤ)) * F D.a d i) ?_ fun x hx ↦ ?_
    · rw [map_mul, MulOpposite.unop_mul,
        show (h.antipode (F D.a d i)).unop = _ from antipodeHom_F _ _ i, K_single_one, kSeries,
        show (h.antipode (FormalQuantumGroup.mk D.a d
            (expSeries (k := k) (half d i • freeH i)))).unop = _ from
          antipodeHom_mk_expSeries (y := -(half d i • freeH i)) _ _ (by
            rw [map_smul, antipode_freeH_eq_C, smul_constant, ← MulOpposite.op_smul, smul_neg]),
        neg_mul, mul_assoc, ← map_mul, expSeries_mul_neg, map_one, mul_one]
    · have hc : ∀ v, rootLeg D.a d (0 : Fin 1) v * x = x * rootLeg D.a d 0 v :=
        fun v ↦ (hx _).eq.symm
      rw [h.rootExtend_adjoint_mul, h.rootExtend_adjoint_F, hc, mul_assoc, ← map_mul, sub_self,
        map_zero]

/-- **The tables of the twist forms are invariant**: paired with the coefficients of the adjoint
action of a generator they give zero. -/
theorem hasAdicSum_twistTable_adjoint (ε : ℤˣ) {f : PBWIndex w → PowerSeries k}
    (hf : ∀ K, IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ ↦ K) (f K))
    {u : FormalQuantumGroup D.a d}
    (hu : u ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d))
    {y : RootPower D.a d 1} (hy : y ∈ coreTensorPower D d w h 1)
    {e : PBWIndex w → PowerSeries k} (he : IsAdicNull (PowerSeries.X : PowerSeries k) e)
    (hsum : HasAdicSum (PowerSeries.X : PowerSeries k)
      (fun K ↦ e K • coreTensorBasis D d w h fun _ ↦ K) (rootExtend (h.adjoint u) y)) :
    HasAdicSum (PowerSeries.X : PowerSeries k) (fun K ↦ e K * f K) 0 := by
  obtain ⟨τ, hτ⟩ := h.exists_twistFunctional ε
  have hx := h.hasAdicSum_apply τ he
    (x := ⟨_, h.rootExtend_adjoint_mem_coreTensorPower u hy⟩) hsum
  rw [h.twistFormValue_adjoint_eq_zero ε hu hy
    (hτ ⟨_, h.rootExtend_adjoint_mem_coreTensorPower u hy⟩)] at hx
  simpa [(hτ (h.coreMonomial _)).unique h.isTopologicalBasis h.isUnit_det (hf _)] using hx

/-- **The tables of the twist forms are invariant tables.** -/
theorem isAdjointInvariantTable_twist (ε : ℤˣ) {f : PBWIndex w → PowerSeries k}
    (hf : ∀ K, IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ ↦ K) (f K)) :
    IsAdjointInvariantTable h f :=
  fun _ hu _ _ he hsum ↦
    h.hasAdicSum_twistTable_adjoint ε hf hu (h.coreTensorBasis_mem_coreTensorPower _) he hsum

/-- **The twist forms with the pivot are traces** on the lattice. -/
theorem twistFunctional_trace (ε : ℤˣ)
    (τ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k)
    (hτ : ∀ x : coreTensorPower D d w h 1,
      IsTwistFormValue D d w ε (x : RootPower D.a d 1) (τ x))
    {a b : FormalQuantumGroup D.a d} (ha : a ∈ h.defectLattice) (hb : b ∈ h.defectLattice)
    (hab : rootLeg D.a d 0 (a * b * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))) ∈
      coreTensorPower D d w h 1)
    (hba : rootLeg D.a d 0 (b * a * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))) ∈
      coreTensorPower D d w h 1) :
    τ ⟨_, hab⟩ = τ ⟨_, hba⟩ := by
  set g : FormalQuantumGroup D.a d := FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))
  have hgK : g = K D.a d (∑ r, D.wordRoot w r) := by
    simp only [g, K_eq_mk, balancedSeries, cartanSymbol]
    refine congrArg (fun z : Free I k ↦ FormalQuantumGroup.mk D.a d (expSeries (k := k) z))
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 2
    simp [Finsupp.finsetSum_apply]
  have hgV : g ∈ h.defectLattice := hgK ▸ h.K_mem_defectLattice _
  have hmem : ∀ v ∈ h.defectLattice, rootLeg D.a d (0 : Fin 1) (v * g) ∈
      coreTensorPower D d w h 1 := fun v hv ↦
    h.rootLeg_mem_coreTensorPower (h.defectLattice_mul_mem hv hgV)
  let ψ : h.defectLattice.restrictScalars k →ₗ[k] PowerSeries k :=
    { toFun := fun v ↦ τ ⟨rootLeg D.a d 0 ((v : FormalQuantumGroup D.a d) * g), hmem _ v.2⟩
      map_add' := fun v v' ↦ by
        rw [← map_add τ]
        exact congrArg τ (Subtype.ext (by simp [add_mul]))
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower τ c]
        exact congrArg τ (Subtype.ext (by simp)) }
  obtain ⟨φ, hφ⟩ := ψ.exists_extend
  have hval : ∀ (v : FormalQuantumGroup D.a d) (hv : v ∈ h.defectLattice),
      φ v = τ ⟨rootLeg D.a d 0 (v * g), hmem v hv⟩ :=
    fun v hv ↦ LinearMap.congr_fun hφ ⟨v, hv⟩
  rw [← hval (a * b) (h.defectLattice_mul_mem ha hb), ← hval (b * a)
    (h.defectLattice_mul_mem hb ha)]
  have hsq : ∀ v ∈ h.defectLattice, φ ((X : PowerSeries k) • v) = X ^ 2 * φ v := fun v hv ↦ by
    rw [hval _ (h.defectLattice.smul_mem _ hv), hval v hv]
    refine (congrArg τ (Subtype.ext ?_)).trans (map_smul τ _ _)
    simp only [Submodule.coe_smul, smul_mul_assoc, rootLeg_smul]
    congr 1
    simpa using HAdic.squareParameter_X_pow (k := k) (A := k) 1
  refine h.apply_mul_comm_of_generators φ hsq (fun N v hv ↦ ?_) (fun s v hv ↦ ?_) ha hb
  · obtain ⟨hv', u, rfl⟩ := h.mem_defectLayer_iff.1 hv
    rw [hval _ hv']
    exact h.X_pow_dvd_apply_rootLeg τ (h.mem_defectLayer_iff.2
      ⟨h.defectLattice_mul_mem hv' hgV, u * g, smul_mul_assoc _ _ _⟩)
  have hX : FormalQuantumGroup.mk D.a d (PowerSeries.X * PowerSeries.C (FreeAlgebra.ι k s)) =
      (X : PowerSeries k) • FormalQuantumGroup.mk D.a d (PowerSeries.C (FreeAlgebra.ι k s)) := by
    simpa using mk_X_pow_mul (a := D.a) (d := d) 1 (PowerSeries.C (FreeAlgebra.ι k s))
  rw [hX, smul_mul_assoc, mul_smul_comm]
  set u : FormalQuantumGroup D.a d :=
    FormalQuantumGroup.mk D.a d (PowerSeries.C (FreeAlgebra.ι k s))
  have hsV : (X : PowerSeries k) • u ∈ h.defectLattice := by
    rw [← hX]; exact h.isRescaledSubring_defectSubring.symbol_mem s
  have hl : (X : PowerSeries k) • (u * v) ∈ h.defectLattice := by
    rw [← smul_mul_assoc]; exact h.defectLattice_mul_mem hsV hv
  have hr : (X : PowerSeries k) • (v * u) ∈ h.defectLattice := by
    rw [← mul_smul_comm]; exact h.defectLattice_mul_mem hv hsV
  have hinv : ∀ u' : FormalQuantumGroup D.a d,
      u' ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d) →
      ∀ y : coreTensorPower D d w h 1, τ ⟨rootExtend (h.adjoint u') y,
        h.rootExtend_adjoint_mem_coreTensorPower u' y.2⟩ = 0 := fun u' hu' y ↦
    h.twistFormValue_adjoint_eq_zero ε hu' y.2
      (hτ ⟨_, h.rootExtend_adjoint_mem_coreTensorPower u' y.2⟩)
  set t2 : PowerSeries k := HAdic.squareParameter (k := k) (X : PowerSeries k)
  have hdiff : ∀ u' : FormalQuantumGroup D.a d,
      u' ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d) →
      ∀ y p q : coreTensorPower D d w h 1,
        (p : RootPower D.a d 1) - q = t2 • rootExtend (h.adjoint u') y → τ p = τ q :=
    fun u' hu' y p q e ↦ by
      rw [← sub_eq_zero, ← map_sub, show p - q = t2 • (⟨rootExtend (h.adjoint u') y,
        h.rootExtend_adjoint_mem_coreTensorPower u' y.2⟩ : coreTensorPower D d w h 1) from
          Subtype.ext e, map_smul, hinv u' hu' y, smul_zero]
  rw [hval _ hl, hval _ hr]
  rcases s with i | i | i
  · refine hdiff (H D.a d i) (Or.inl (Or.inl ⟨i, rfl⟩)) ⟨_, hmem v hv⟩ _ _ ?_
    simp only [h.rootExtend_adjoint_H, smul_sub, ← map_mul, ← rootLeg_smul, smul_mul_assoc,
      mul_assoc, t2]
    rw [hgK, ← (commute_H_K (∑ r, D.wordRoot w r) i).eq]
    rfl
  · set K₁ := rootLeg D.a d (0 : Fin 1) (K D.a d (single i (1 : ℤ)))
    set K₂ := rootLeg D.a d (0 : Fin 1) (K D.a d (-single i (1 : ℤ)))
    have hc : K₁ * rootLeg D.a d 0 ((X : PowerSeries k) • (v * u) * g) * K₂ ∈
        coreTensorPower D d w h 1 := (h.rootExtend_adjoint_K i _).1 ▸
      h.rootExtend_adjoint_mem_coreTensorPower _ (hmem _ hr)
    rw [← h.twistFormValue_conj_K ε i (hτ ⟨_, hmem _ hr⟩) (hτ ⟨_, hc⟩)]
    refine hdiff (E D.a d i) (Or.inl (Or.inr ⟨i, rfl⟩)) ⟨_, hmem v hv⟩ _ _ ?_
    simp only [h.rootExtend_adjoint_E, smul_sub, K₁, K₂, ← map_mul, ← rootLeg_smul,
      smul_mul_assoc, mul_smul_comm, mul_assoc, t2]
    rw [← mul_assoc g (K D.a d (-single i (1 : ℤ))) (E D.a d i), hgK, K_mul_K,
      show ∑ r, D.wordRoot w r + -single i (1 : ℤ) =
        (-1 : ℤ) • (single i 1 - ∑ r, D.wordRoot w r) by module,
      (h.commute_K_generators i (-1)).1.eq]
    rfl
  · have hy : v * g * K D.a d (-single i (1 : ℤ)) ∈ h.defectLattice :=
      h.defectLattice_mul_mem (h.defectLattice_mul_mem hv hgV) (h.K_mem_defectLattice _)
    refine hdiff (F D.a d i) (Or.inr ⟨i, rfl⟩) ⟨_, h.rootLeg_mem_coreTensorPower hy⟩ _ _ ?_
    simp only [h.rootExtend_adjoint_F, smul_sub, ← map_mul, ← rootLeg_smul, smul_mul_assoc,
      mul_assoc, K_mul_K, neg_add_cancel, K_zero_eq_one, mul_one, t2]
    rw [← mul_assoc g (K D.a d (-single i (1 : ℤ))), hgK, K_mul_K,
      show ∑ r, D.wordRoot w r + -single i (1 : ℤ) =
        (-1 : ℤ) • (single i 1 - ∑ r, D.wordRoot w r) by module,
      ← mul_assoc (K D.a d _) (F D.a d i), (h.commute_K_generators i (-1)).2.eq, mul_assoc,
      K_mul_K,
      show (-1 : ℤ) • (single i 1 - ∑ r, D.wordRoot w r) + single i (1 : ℤ) =
        ∑ r, D.wordRoot w r by module]
    rfl

end Canon.FormalQuantumGroup.IsStandardData

end
