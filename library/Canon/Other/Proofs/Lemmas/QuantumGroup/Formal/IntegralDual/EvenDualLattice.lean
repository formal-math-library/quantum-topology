import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspLinearity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenOrthogonality
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootExtend

/-!
# The even dual lattice

The lattice `V_ℤ^ev` of De Concini and Procesi: the span over `ℤ[v, v⁻¹]` of the even monomials
scaled by their factors `(q; q)_J`. By orthogonality it is the lattice dual to the simply connected
form for the clasp form. So a map is in its stabiliser when it preserves the span of the even
monomials and has an adjoint for the clasp form that preserves the span of the dual family.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 5.15 and Theorem 5.18.

## Main definitions

* `Canon.FormalQuantumGroup.evenDualLattice`: the lattice.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.map_mem_evenDualLattice`: stability under maps with
  adjoints.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open scoped LaurentPolynomial
open LaurentPolynomial (T)

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ) (w : List I)

/-- The even dual lattice: the span over `ℤ[v, v⁻¹]` of the `(q; q)_J F^(m) K_m Q^ev(κ) E^(n)`. -/
def evenDualLattice : Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  scaledSpan D d (evenMonomial D d w)

variable {D d w}

/-- The generators. -/
theorem scale_smul_evenMonomial_mem (J : PBWIndex w) :
    formalParameterHom (pbwScale D J) • evenMonomial D d w J ∈ evenDualLattice D d w :=
  Submodule.subset_span ⟨J, rfl⟩

/-- The clasp value of a scaled element with a combination of scaled monomials picks out a
coordinate. -/
theorem IsStandardData.isClaspValue_sum_right (h : IsStandardData D d w) (P J : PBWIndex w)
    (s : Finset (PBWIndex w)) (r : PBWIndex w → ℤ[T;T⁻¹])
    (hs : ∀ Q ∉ s, r Q = 0) :
    IsClaspValue D d w (parameterHom (pbwScale D P) • rootLeg D.a d 0 (evenDualMonomial D d w P))
      (∑ Q ∈ s, parameterHom (r Q) •
        (parameterHom (pbwScale D Q) • rootLeg D.a d 0 (evenMonomial D d w Q)))
      (parameterHom (r P * (T (evenPairingExponent D P) * pbwScale D P))) := by
  classical
  refine Eq.subst (motive := fun z ↦ IsClaspValue D d w _ _ z) ?_
    (IsClaspValue.sum_right _ (h.isClaspValue_evenMonomial J P)
      fun Q (_ : Q ∈ s) ↦ h.isClaspValue_evenMonomial Q P)
  rw [Finset.sum_eq_single P (fun Q _ hQ ↦ by rw [if_neg hQ, mul_zero])
    (fun hP ↦ by rw [hs P hP, map_zero, zero_mul]), if_pos rfl, ← map_mul]

/-- The clasp value of a combination of scaled elements with a scaled monomial picks out a
coordinate. -/
theorem IsStandardData.isClaspValue_sum_left (h : IsStandardData D d w) (J : PBWIndex w)
    (s : Finset (PBWIndex w)) (r : PBWIndex w → ℤ[T;T⁻¹])
    (hs : ∀ R ∉ s, r R = 0) :
    IsClaspValue D d w
      (∑ R ∈ s, parameterHom (r R) •
        (parameterHom (pbwScale D R) • rootLeg D.a d 0 (evenDualMonomial D d w R)))
      (parameterHom (pbwScale D J) • rootLeg D.a d 0 (evenMonomial D d w J))
      (parameterHom (r J * (T (evenPairingExponent D J) * pbwScale D J))) := by
  classical
  refine Eq.subst (motive := fun z ↦ IsClaspValue D d w _ _ z) ?_
    (IsClaspValue.sum_left _ (h.isClaspValue_evenMonomial J J)
      fun R (_ : R ∈ s) ↦ h.isClaspValue_evenMonomial J R)
  rw [Finset.sum_eq_single J (fun R _ hR ↦ by rw [if_neg (Ne.symm hR), mul_zero])
    (fun hJ ↦ by rw [hs J hJ, map_zero, zero_mul]), if_pos rfl, ← map_mul]

omit [DecidableEq I] in
/-- An element of a span over `ℤ[v, v⁻¹]` as a combination with Laurent coefficients. -/
theorem exists_sum_of_mem_integralSpan {e : PBWIndex w → FormalQuantumGroup D.a d}
    {x : FormalQuantumGroup D.a d} (hx : x ∈ integralSpan D d e) :
    ∃ (s : Finset (PBWIndex w)) (c : PBWIndex w → ℤ[T;T⁻¹]),
      (∀ Q ∉ s, c Q = 0) ∧ x = ∑ Q ∈ s, formalParameterHom (c Q) • e Q := by
  classical
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  choose c hc using fun Q ↦ (f Q).2
  refine ⟨f.support, fun Q ↦ if Q ∈ f.support then c Q else 0, fun Q hQ ↦ if_neg hQ, ?_⟩
  rw [← hf, Finsupp.sum]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  simp only [if_pos hQ, hc Q]
  rfl

/-- A map of `U_ℏ` preserves the even dual lattice when it preserves the span of the even
monomials and its clasp adjoint preserves the span of the dual family. -/
theorem IsStandardData.map_mem_evenDualLattice (h : IsStandardData D d w)
    (g g' : Module.End (PowerSeries ℂ) (FormalQuantumGroup D.a d))
    (h1 : ∀ J, g (evenMonomial D d w J) ∈ integralSpan D d (evenMonomial D d w))
    (h2 : ∀ K, g' (evenDualMonomial D d w K) ∈ integralSpan D d (evenDualMonomial D d w))
    (hadj : ∀ x, ∀ y ∈ coreTensorPower D d w h 1, ∀ z, IsClaspValue D d w x (rootExtend g y) z →
      IsClaspValue D d w (rootExtend g' x) y z)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ evenDualLattice D d w) :
    g x ∈ evenDualLattice D d w := by
  classical
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu =>
    rw [Subring.smul_def, map_smul, ← Subring.smul_def]
    exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨J, rfl⟩ := hu
    simp only
    obtain ⟨S, a, ha, hgJ⟩ := exists_sum_of_mem_integralSpan (h1 J)
    rw [map_smul, hgJ, Finset.smul_sum]
    refine Submodule.sum_mem _ fun P hP ↦ ?_
    obtain ⟨S', b, hb, hgP⟩ := exists_sum_of_mem_integralSpan (h2 P)
    set σ := fun Q : PBWIndex w ↦ pbwScale D Q with hσ
    set L := ∏ Q ∈ insert P S, σ Q with hL
    set L' := ∏ R ∈ insert J S', σ R with hL'
    set lP := ∏ Q ∈ (insert P S).erase P, σ Q with hlP
    set lJ := ∏ R ∈ (insert J S').erase J, σ R with hlJ
    have hLP : σ P * lP = L := Finset.mul_prod_erase _ _ (Finset.mem_insert_self P S)
    have hLJ : σ J * lJ = L' := Finset.mul_prod_erase _ _ (Finset.mem_insert_self J S')
    have hι : ∀ (c : ℤ[T;T⁻¹]) (u : FormalQuantumGroup D.a d),
        rootLeg D.a d (0 : Fin 1) (formalParameterHom c • u) =
          parameterHom c • rootLeg D.a d 0 u :=
      fun c u ↦ rootLeg_smul 0 _ u
    set r := fun Q ↦ σ J * a Q * ∏ R ∈ (insert P S).erase Q, σ R with hr
    set r' := fun R ↦ σ P * b R * ∏ Q ∈ (insert J S').erase R, σ Q with hr'
    have hy : rootExtend g
        (parameterHom L • (parameterHom (σ J) • rootLeg D.a d 0 (evenMonomial D d w J))) =
        ∑ Q ∈ S, parameterHom (r Q) •
          (parameterHom (σ Q) • rootLeg D.a d 0 (evenMonomial D d w Q)) := by
      rw [map_smul, map_smul, rootExtend_rootLeg, hgJ, map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have e : L * σ J * a Q = r Q * σ Q := by
        rw [hL, ← Finset.mul_prod_erase _ _ (Finset.mem_insert_of_mem hQ)]
        simp only [hr]
        ring
      simp only [hι, smul_smul, ← map_mul, ← mul_assoc, e]
    have hx : rootExtend g'
        (parameterHom L' • (parameterHom (σ P) • rootLeg D.a d 0 (evenDualMonomial D d w P))) =
        ∑ R ∈ S', parameterHom (r' R) •
          (parameterHom (σ R) • rootLeg D.a d 0 (evenDualMonomial D d w R)) := by
      rw [map_smul, map_smul, rootExtend_rootLeg, hgP, map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have e : L' * σ P * b R = r' R * σ R := by
        rw [hL', ← Finset.mul_prod_erase _ _ (Finset.mem_insert_of_mem hR)]
        simp only [hr']
        ring
      simp only [hι, smul_smul, ← map_mul, ← mul_assoc, e]
    have hv := (h.isClaspValue_sum_right P J S r fun Q hQ ↦ by simp [hr, ha Q hQ]).smul_left
      (parameterHom L')
    rw [← hy] at hv
    have hv' := hadj _ _
      (((h.isClaspValue_evenMonomial J J).smul_right _).mem_coreTensorPower h) _ hv
    rw [hx] at hv'
    have hw := (h.isClaspValue_sum_left J S' r' fun R hR ↦ by simp [hr', hb R hR]).smul_right
      (parameterHom L)
    have heq := parameterHom_injective (by
      simpa only [← map_mul] using hv'.unique h.isTopologicalBasis h.isUnit_det hw :
      parameterHom (L' * (r P * (T (evenPairingExponent D P) * pbwScale D P))) =
        parameterHom (L * (r' J * (T (evenPairingExponent D J) * pbwScale D J))))
    have key : σ J * a P * T (evenPairingExponent D P) =
        σ P * (b J * T (evenPairingExponent D J)) := by
      refine mul_left_cancel₀ (mul_ne_zero
        (Finset.prod_ne_zero_iff.2 fun Q _ ↦ pbwScale_ne_zero D Q : L ≠ 0)
        (Finset.prod_ne_zero_iff.2 fun Q _ ↦ pbwScale_ne_zero D Q : L' ≠ 0)) ?_
      simp only [hr, hr', ← hlP, ← hlJ] at heq
      linear_combination heq -
        (L' * σ J * a P * T (evenPairingExponent D P)) * hLP +
        (L * σ P * b J * T (evenPairingExponent D J)) * hLJ
    have : σ J * a P = σ P * (b J * T (evenPairingExponent D J - evenPairingExponent D P)) := by
      refine (LaurentPolynomial.isUnit_T (evenPairingExponent D P)).mul_left_inj.1 ?_
      rw [key, mul_assoc (σ P), mul_assoc (b J), ← LaurentPolynomial.T_add, sub_add_cancel]
    show formalParameterHom (σ J) • (formalParameterHom (a P) • evenMonomial D d w P) ∈ _
    rw [smul_smul, ← map_mul, this, mul_comm, map_mul, mul_smul]
    exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
      (scale_smul_evenMonomial_mem P)

end Canon.FormalQuantumGroup

end
