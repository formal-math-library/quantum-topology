import Canon.Other.Proofs.Lemmas.Algebra.Adic.DoubleSum
import Canon.Other.Proofs.Lemmas.Algebra.Adic.Reindex
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreFunctional
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core

/-!
# Adjoints for the clasp form

The adjoint action of `a` is adjoint to that of `S (a)` for the clasp form: if `z` is the value of
the form at `x` and `S (a) ▷ y`, it is its value at `a ▷ x` and `y`. The matrix of `S (a) ▷` in
the rescaled monomials is, by invariance of the clasp element, the transpose of that of `a ▷` in
the dual family.

## Main statements

* `Canon.FormalQuantumGroup.IsClaspValue.adjoint`: the adjointness.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

namespace IsStandardData

variable (h : IsStandardData D d w)

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- A linear functional of `U_√ℏ` extending one of `U_ℏ`. -/
theorem exists_extendFunctional (χ : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k) :
    ∃ Φ : RootPower D.a d 1 →ₗ[PowerSeries k] PowerSeries k,
      ∀ u, Φ (rootLeg D.a d 0 u) = HAdic.squareParameter (k := k) (χ u) := by
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate (a := D.a) (d := d) (n := 1) fun _ ↦ χ
  refine ⟨Φ, fun u ↦ ?_⟩
  have := hΦ fun _ ↦ u
  simpa [List.ofFn_succ] using this

include h in
/-- An element of `U_√ℏ` is determined by the values of the extended PBW coordinates. -/
theorem eq_of_forall_extendFunctional {x y : RootPower D.a d 1}
    (hxy : ∀ (χ : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k)
      (Φ : RootPower D.a d 1 →ₗ[PowerSeries k] PowerSeries k),
      (∀ u, Φ (rootLeg D.a d 0 u) = HAdic.squareParameter (k := k) (χ u)) → Φ x = Φ y) :
    x = y := by
  classical
  have hval : ∀ χ : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k,
      χ (evenValue D.a d x) = χ (evenValue D.a d y) ∧
        χ (oddValue D.a d x) = χ (oddValue D.a d y) := fun χ ↦ by
    obtain ⟨Φ, hΦ⟩ := exists_extendFunctional (D := D) (d := d) χ
    have hd : ∀ z : RootPower D.a d 1, Φ z = HAdic.squareParameter (k := k)
      (χ (evenValue D.a d z)) +
        X * HAdic.squareParameter (k := k) (χ (oddValue D.a d z)) := fun z ↦ by
      conv_lhs => rw [← rootLeg_evenValue_add z, map_add, map_smul, hΦ, hΦ, smul_eq_mul]
    have e := hxy χ Φ hΦ
    rw [hd, hd] at e
    have he := congrArg HAdic.evenPart e
    have ho := congrArg HAdic.oddPart e
    simp only [HAdic.evenPart_add, HAdic.oddPart_add, HAdic.evenPart_squareParameter,
      HAdic.oddPart_squareParameter, HAdic.evenPart_X_mul, HAdic.oddPart_X_mul, mul_zero,
      add_zero, zero_add] at he ho
    exact ⟨he, ho⟩
  have hsep : ∀ u v : FormalQuantumGroup D.a d,
      (∀ χ : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k, χ u = χ v) → u = v := by
    intro u v huv
    obtain ⟨c, hc, -⟩ := h.isTopologicalBasis.existsUnique (u - v)
    have hc0 : c = 0 := funext fun J ↦ by
      obtain ⟨χ, hχ⟩ := h.isTopologicalBasis.exists_coordinate J
      refine PowerSeries.ext fun m ↦ ?_
      obtain ⟨s, hs, y, hy⟩ := hc (m + 1)
      have e := congrArg χ hy
      simp only [map_sub, huv χ, sub_self, map_sum, map_smul, smul_eq_mul, hχ, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', zero_sub] at e
      rw [Pi.zero_apply, map_zero]
      split_ifs at e with hJ
      · rw [← neg_neg (c J), e, map_neg, coeff_X_pow_mul', if_neg (by omega), neg_zero]
      · exact (X_pow_dvd_iff.1 (hs J hJ)) m (by omega)
    subst hc0
    rw [← sub_eq_zero]
    refine h.isTopologicalBasis.isAdicComplete.toIsHausdorff.haus' _ fun N ↦ ?_
    obtain ⟨s, -, y, hy⟩ := hc N
    rw [SModEq.zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    refine ⟨y, Submodule.mem_top, ?_⟩
    simpa using hy.symm
  rw [← rootLeg_evenValue_add x, ← rootLeg_evenValue_add y,
    hsep _ _ fun χ ↦ (hval χ).1, hsep _ _ fun χ ↦ (hval χ).2]

omit [CharZero k] in
/-- The dual family tends to zero. -/
theorem isAdicNull_claspDual : IsAdicNull (X : PowerSeries k) (claspDual D d w h) := fun N ↦
  (finite_degree_lt_one N).subset fun J hJ ↦ by
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_lt] at hlt
    refine hJ ⟨(HAdic.squareParameter (k := k) (claspUnit D d w J) * X ^ (J.degree - N)) •
      rootLeg D.a d 0 (pbwMonomial D d w J.2.2 0 0 * fundamentalMonomial D d J.2.1 *
        pbwMonomial D d w 0 0 J.1), ?_⟩
    rw [claspDual, smul_smul, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hlt]

end IsStandardData

/-- The adjoint action is adjoint to that of the antipode for the clasp form.

This is Habiro–Lê, Lemma 2.19 (a), read on the clasp form. -/
theorem IsClaspValue.adjoint (h : IsStandardData D d w)
    (a : FormalQuantumGroup D.a d) {x y : RootPower D.a d 1} {z : PowerSeries k}
    (hy : y ∈ coreTensorPower D d w h 1)
    (hz : IsClaspValue D d w x (rootExtend (h.adjoint (h.antipode a).unop) y) z) :
    IsClaspValue D d w (rootExtend (h.adjoint a) x) y z := by
  classical
  obtain ⟨_, e, c', he, hc', hy', hzs⟩ := hz
  have hexp : HasAdicSum (X : PowerSeries k)
      (fun J : PBWIndex w ↦ (X ^ J.degree * claspUnit D d w J) •
        (tensorLeg D.a d (0 : Fin 2) (pbwMonomial D d w J.1 J.2.1 J.2.2) *
          tensorLeg D.a d 1 (pbwMonomial D d w J.2.2 0 0 * fundamentalMonomial D d J.2.1 *
            pbwMonomial D d w 0 0 J.1)))
      h.claspElement := by
    simpa only [mul_comm (claspUnit D d w _), IsStandardData.dualMonomial] using
      h.hasAdicSum_claspElement
  set G := rootExtend (h.adjoint a)
  set F := rootExtend (h.adjoint (h.antipode a).unop)
  set cm : PBWIndex w → RootPower D.a d 1 := fun J ↦ coreTensorBasis D d w h fun _ ↦ J
  set cd := claspDual D d w h
  -- the matrix of `S (a) ▷` in the rescaled monomials
  choose B hB hBs using fun J ↦ h.exists_coreExpansion
    ⟨F (cm J), h.rootExtend_adjoint_mem_coreTensorPower _ (h.coreTensorBasis_mem_coreTensorPower _)⟩
  change ∀ J, HasAdicSum (X : PowerSeries k) (fun K ↦ B J K • cm K) (F (cm J)) at hBs
  have hcm : ∀ J, cm J = (X : PowerSeries k) ^ J.degree •
      rootLeg D.a d 0 (pbwMonomial D d w J.1 J.2.1 J.2.2) := fun J ↦ h.coe_coreMonomial J
  -- its transpose is the matrix of `a ▷` in the dual family
  have hT : ∀ K, HasAdicSum (X : PowerSeries k) (fun J ↦ B J K • cd J) (G (cd K)) := fun K ↦ by
    obtain ⟨S, hS⟩ := exists_hasAdicSum (k := k) (a := D.a) (d := d) PBWIndex.degree
      (finite_degree_lt_one (w := w))
      fun J ↦ (B J K * HAdic.squareParameter (k := k) (claspUnit D d w J)) •
        rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w J.2.2 0 0 * fundamentalMonomial D d J.2.1 *
          pbwMonomial D d w 0 0 J.1)
    have hS' : HasAdicSum (X : PowerSeries k) (fun J ↦ B J K • cd J) S := by
      convert hS using 2 with J
      simp only [cd, claspDual, smul_smul]
      ring_nf
    suffices hSG : G (cd K) = S from hSG.symm ▸ hS'
    refine h.eq_of_forall_extendFunctional fun χ Φ hΦ ↦ ?_
    obtain ⟨ψ, hψ⟩ := h.isTopologicalBasis.exists_coordinate K
    obtain ⟨Ψ, hΨ⟩ := IsStandardData.exists_extendFunctional (D := D) (d := d) ψ
    have hΨcm : ∀ J, Ψ (cm J) = if J = K then X ^ K.degree else 0 := fun J ↦ by
      rw [hcm, map_smul, hΨ, hψ]
      split_ifs with e <;> simp [e]
    have hinv := h.claspElement_adjoint a ψ χ
    have h1 := hexp.map (squarePairing (ψ ∘ₗ h.adjoint (h.antipode a).unop) χ)
    have h2 := hexp.map (squarePairing ψ (χ ∘ₗ h.adjoint a))
    simp only [map_smul, squarePairing_legs, LinearMap.comp_apply, hψ, smul_eq_mul, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero] at h1 h2
    have h2' : squarePairing ψ (χ ∘ₗ h.adjoint a) h.claspElement =
        X ^ K.degree * claspUnit D d w K * χ (h.adjoint a (pbwMonomial D d w K.2.2 0 0 *
          fundamentalMonomial D d K.2.1 * pbwMonomial D d w 0 0 K.1)) := by
      refine h2.unique series_eq_zero ?_
      convert hasAdicSum_single (t := (X : PowerSeries k)) K _ using 2 with J
      rw [Pi.single_apply]
      split_ifs with e
      · subst e; rfl
      · rfl
    rw [hinv, h2'] at h1
    refine mul_left_cancel₀ (pow_ne_zero K.degree (X_ne_zero (R := k))) ?_
    have hGK : X ^ K.degree * Φ (G (cd K)) = HAdic.squareParameter (k := k)
        (X ^ K.degree * claspUnit D d w K * χ (h.adjoint a (pbwMonomial D d w K.2.2 0 0 *
          fundamentalMonomial D d K.2.1 * pbwMonomial D d w 0 0 K.1))) := by
      simp only [G, cd, claspDual, map_smul, rootExtend_rootLeg, hΦ, smul_eq_mul]
      simp only [map_mul, HAdic.squareParameter_X_pow]
      ring
    rw [hGK]
    refine (hasAdicSum_squareParameter h1).unique series_eq_zero ?_
    rw [← smul_eq_mul]
    convert (hS'.map Φ).smul ((X : PowerSeries k) ^ K.degree) using 2 with J
    have hBK : X ^ K.degree * B J K = X ^ J.degree *
        HAdic.squareParameter (k := k) (ψ (h.adjoint (h.antipode a).unop
          (pbwMonomial D d w J.1 J.2.1 J.2.2))) := by
      rw [mul_comm, ← (hBs J).apply_eq Ψ hΨcm, hcm, map_smul, map_smul, rootExtend_rootLeg, hΨ,
        smul_eq_mul]
    simp only [Pi.smul_apply, cd, claspDual, map_smul, hΦ, smul_eq_mul]
    simp only [map_mul, HAdic.squareParameter_X_pow]
    linear_combination (-(X ^ J.degree * HAdic.squareParameter (k := k) (claspUnit D d w J) *
      HAdic.squareParameter (k := k) (χ (pbwMonomial D d w J.2.2 0 0 *
        fundamentalMonomial D d J.2.1 * pbwMonomial D d w 0 0 J.1)))) * hBK
  -- the coordinates
  obtain ⟨c, hc, hys⟩ := h.exists_coreExpansion ⟨y, hy⟩
  change HasAdicSum (X : PowerSeries k) (fun J ↦ c J • cm J) y at hys
  choose e' he' using fun J ↦ exists_hasAdicSum_series (hB J) e
  have hFy : c' = combinedCoefficient hc B := by
    have hF : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • F (cm J)) (F y) := by
      simpa only [map_smul] using hys.map F
    have hu := hasAdicSum_combinedCoefficient hc hBs hF
    have ext1 : ∀ {u : PBWIndex w → PowerSeries k},
        HasAdicSum (X : PowerSeries k) (fun J ↦ u J • cm J) (F y) →
        HasAdicSum (X : PowerSeries k)
          (fun J : Fin 1 → PBWIndex w ↦ u (J 0) • coreTensorBasis D d w h J) (F y) :=
      fun {u} hu ↦ by
        convert hu.comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)) using 2 with J
        simp [cm, Equiv.funUnique, show (fun _ ↦ J 0) = J from
          funext fun i ↦ congrArg J (Subsingleton.elim _ _)]
    exact funext fun J ↦ congrFun
      (coreTensorBasis_coeff_unique h.isTopologicalBasis (ext1 hy') (ext1 hu)) fun _ ↦ J
  have hrow : ∀ K, HasAdicSum (X : PowerSeries k) (fun J ↦ B J K * c J) (c' K) := fun K N ↦ by
    refine ⟨(hc N).toFinset, fun s hs ↦ ?_⟩
    obtain ⟨v, hv⟩ := dvd_combinedCoefficient_sub (e := B) hc N s hs K
    exact ⟨v, by rw [hFy, smul_eq_mul, ← hv]; simp only [mul_comm]⟩
  have hGx : HasAdicSum (X : PowerSeries k) (fun K ↦ e K • G (cd K)) (G x) := by
    simpa only [map_smul] using he.map G
  have he'' : ∀ J, HasAdicSum (X : PowerSeries k) (fun K ↦ B J K * e K) (e' J) := fun J ↦ by
    simpa only [smul_eq_mul] using he' J
  refine ⟨h, e', c, ?_, hc, hys, ?_⟩
  · exact hasAdicSum_transpose h.isAdicNull_claspDual hT hGx he''
  · have hz' : HasAdicSum (X : PowerSeries k) (fun K ↦ e K • c' K) z := by
      simpa only [smul_eq_mul] using hzs
    simpa only [smul_eq_mul] using hasAdicSum_transpose hc hrow hz' he''

end Canon.FormalQuantumGroup

end
