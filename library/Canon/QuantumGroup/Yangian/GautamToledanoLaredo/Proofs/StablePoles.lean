/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.RaisedEigenvector
import Canon.FurtherNotions.YangianSpectrum
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Proofs.DrinfeldPolynomials

/-!
# Sets stable under half the parameter of a Yangian

Let `S` be a set of complex numbers with `S ± ħ/2 ⊆ S`.  If the eigenvalues of the `ξ_i(u)` on a
finite-dimensional module have their poles in `S`, they have their zeros in `S` too: a zero outside
`S` gives one of an eigenvalue of a higher weight, and on a highest weight vector the eigenvalue is
`P (u + d ħ) / P u`, so that a zero outside `S` would give `P` infinitely many roots.

## Main results

* `QuantumGroup.Yangian.exists_isDrinfeldPolynomial`: Drinfeld polynomials of a highest vector of
  any finite-dimensional module.
* `QuantumGroup.Yangian.eigenvalueZerosPoles_subset`: the zeros and poles lie in `S`.
-/

noncomputable section

universe u

namespace QuantumGroup.Yangian

variable {I : Type} (C : CartanDatum I) {ħ : ℂ}

/-- In finite type the eigenvalues of a highest weight vector of a finite-dimensional simple module
at a parameter `ħ ≠ 0` have Drinfeld polynomials. -/
theorem exists_isDrinfeldPolynomial_of_isSimpleModule [Fintype I] (hC : C.IsFiniteType)
    (hħ : ħ ≠ 0) {V : Type u} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] [IsSimpleModule (Yangian C ħ) V]
    {c : I → ℕ → ℂ} {v : V} (hv : IsHighestWeightVector C ħ c v) (i : I) :
    ∃ P, IsDrinfeldPolynomial ħ (C.d i) (c i) P := by
  classical
  let : Module (Yangian C 1) V := Module.compHom V (unscale C hħ).toRingHom
  have hact : ∀ (a : Yangian C 1) (v : V), a • v = unscale C hħ a • v := fun _ _ => rfl
  have : IsScalarTower ℂ (Yangian C 1) V :=
    ⟨fun t a v => by rw [hact, hact, map_smul, smul_assoc]⟩
  have : IsSimpleModule (Yangian C 1) V := isSimpleModule_unscale C hħ V
  have hv1 : IsHighestWeightVector C 1 (fun i r => ħ⁻¹ ^ r * c i r) v :=
    ⟨hv.1, fun i r => by rw [hact, unscale_x, smul_assoc, hv.2.1, smul_zero],
      fun i r => by rw [hact, unscale_xi, smul_assoc, hv.2.2.1, smul_smul],
      IsSimpleModule.span_singleton_eq_top _ hv.1⟩
  obtain ⟨c', v', hv', hP⟩ := exists_highest_weight_vector C hC V
  obtain ⟨P, hP, -⟩ := hP i
  rw [(eq_smul_of_isHighestWeightVector C hC hv1 hv').2] at hP
  exact ⟨_, hP.scaleRoots hħ⟩

/-- In finite type the eigenvalues of a highest weight vector of a finite-dimensional module have
Drinfeld polynomials. -/
theorem IsHighestWeightVector.exists_isDrinfeldPolynomial [Fintype I] (hC : C.IsFiniteType)
    (hħ : ħ ≠ 0) {V : Type u} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] {c : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C ħ c v) (i : I) :
    ∃ P, IsDrinfeldPolynomial ħ (C.d i) (c i) P := by
  have : Module.Finite (Yangian C ħ) V := ⟨⟨{v}, by simpa using hv.2.2.2⟩⟩
  have : Nontrivial V := ⟨v, 0, hv.1⟩
  obtain ⟨Q, hQ⟩ := IsCoatomic.exists_coatom (Submodule (Yangian C ħ) V)
  have : IsSimpleModule (Yangian C ħ) (V ⧸ Q) := isSimpleModule_iff_isCoatom.2 hQ
  have : FiniteDimensional ℂ (V ⧸ Q) :=
    Module.Finite.of_surjective (Q.mkQ.restrictScalars ℂ) Q.mkQ_surjective
  have hv₀ : Q.mkQ v ≠ 0 := fun h => hQ.1 <| by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    rwa [eq_top_iff, ← hv.2.2.2, Submodule.span_singleton_le_iff_mem]
  refine exists_isDrinfeldPolynomial_of_isSimpleModule C hC hħ (V := V ⧸ Q) (v := Q.mkQ v)
    ⟨hv₀, fun i r => ?_, fun i r => ?_, IsSimpleModule.span_singleton_eq_top _ hv₀⟩ i
  · rw [← map_smul, hv.2.1, map_zero]
  · rw [← map_smul, hv.2.2.1]
    rfl

/-- In finite type the eigenvalues of a non-zero vector of a finite-dimensional module that every
`x^+_{i,r}` kills have Drinfeld polynomials. -/
theorem exists_isDrinfeldPolynomial [Fintype I] (hC : C.IsFiniteType) (hħ : ħ ≠ 0) {V : Type u}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]
    [FiniteDimensional ℂ V] {c : I → ℕ → ℂ} {v : V} (hv : v ≠ 0)
    (hx : ∀ i r, x C ħ true i r • v = 0) (hxi : ∀ i r, xi C ħ i r • v = c i r • v) (i : I) :
    ∃ P, IsDrinfeldPolynomial ħ (C.d i) (c i) P := by
  set N := Submodule.span (Yangian C ħ) {v}
  have : FiniteDimensional ℂ N := inferInstanceAs (FiniteDimensional ℂ (N.restrictScalars ℂ))
  refine IsHighestWeightVector.exists_isDrinfeldPolynomial C hC hħ (V := N)
    (v := ⟨v, Submodule.mem_span_singleton_self v⟩)
    ⟨fun h => hv (congrArg Subtype.val h), fun i r => Subtype.ext (hx i r),
      fun i r => Subtype.ext (hxi i r), ?_⟩ i
  rw [eq_top_iff]
  rintro ⟨w, hw⟩ -
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

open GTL Polynomial

variable {S : Set ℂ}

/-- Multiples of `ħ / 2` lead from a point outside a stable set to points outside it. -/
theorem add_intCast_mul_notMem (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) {z : ℂ} (hz : z ∉ S)
    (n : ℤ) : z + n * (ħ / 2) ∉ S := by
  induction n using Int.induction_on with
  | zero => simpa using hz
  | succ n ih =>
    refine fun h => ih ?_
    convert (hS _ h).2 using 1
    push_cast
    ring
  | pred n ih =>
    refine fun h => ih ?_
    convert (hS _ h).1 using 1
    push_cast
    ring

/-- A rational function `P (u + d ħ) / P u` without poles outside a stable set has no zeros there:
each zero would give `P` infinitely many roots. -/
theorem IsDrinfeldPolynomial.one_add_value_ne_zero (hħ : ħ ≠ 0)
    (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) {d : ℕ} (hd : 0 < d) {γ : ℕ → ℂ} {D : ℂ[X]}
    (hD : IsDrinfeldPolynomial ħ d γ D) {P : Finset ℂ} {K : ℕ} (hP : IsAdapted γ P K)
    (hPS : (P : Set ℂ) ⊆ S) {a : ℂ} (ha : a ∉ S) : 1 + ħ * RationalSeries.value γ a ≠ 0 := by
  intro h0
  have hnot : ∀ n : ℕ, a + n * (d * ħ) ∉ P := fun n hn => by
    refine add_intCast_mul_notMem hS ha (2 * n * d) ?_
    convert hPS (Finset.mem_coe.2 hn) using 1
    push_cast
    ring
  have hsucc : ∀ n : ℕ, a + (n + 1 : ℕ) * (d * ħ) = a + n * (d * ħ) + d * ħ := fun n => by
    push_cast
    ring
  have hroot : ∀ n : ℕ, D.eval (a + (n + 1 : ℕ) * (d * ħ)) = 0 := fun n => by
    rw [hsucc, ← one_add_value_mul_eval hD hP (hnot n)]
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [hsucc, ← one_add_value_mul_eval hD hP (hnot n), ih, mul_zero]
  refine hD.1.ne_zero (eq_zero_of_infinite_isRoot D (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun n : ℕ => a + (n + 1 : ℕ) * (d * ħ))
      fun m n hmn => ?_)))
  · rintro _ ⟨n, rfl⟩
    exact hroot n
  · simpa [hħ, hd.ne'] using hmn

/-- The exchange relation carries a zero outside a stable set, which contains the poles of both
series, to a zero outside it. -/
theorem exists_zero_of_exchange (hħ : ħ ≠ 0) (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S)
    {γ δ : ℕ → ℂ} {P Q : Finset ℂ} {K L : ℕ} (hγ : IsAdapted γ P K) (hδ : IsAdapted δ Q L)
    (hPS : (P : Set ℂ) ⊆ S) (hQS : (Q : Set ℂ) ⊆ S) {m : ℤ} {p : ℂ} (h0 : δ 0 = γ 0 + m)
    (h : ∀ r, δ (r + 1) - (p + ħ * m / 2) * δ r = γ (r + 1) - (p - ħ * m / 2) * γ r) {a : ℂ}
    (ha : a ∉ S) (hz : 1 + ħ * RationalSeries.value γ a = 0) :
    ∃ b ∉ S, 1 + ħ * RationalSeries.value δ b = 0 := by
  have hex : ∀ b ∉ S, (b - p - ħ * m / 2) * (1 + ħ * RationalSeries.value δ b) =
      (b - p + ħ * m / 2) * (1 + ħ * RationalSeries.value γ b) := fun b hb =>
    one_add_value_exchange hγ hδ (mul_div_cancel₀ _ two_ne_zero) h0 h (fun h => hb (hPS h))
      fun h => hb (hQS h)
  rcases eq_or_ne m 0 with rfl | hm
  · have he : δ = γ := funext fun r => by
      induction r with
      | zero => simpa using h0
      | succ r ih =>
        have := h r
        rw [ih] at this
        simpa using this
    exact ⟨a, ha, he ▸ hz⟩
  by_cases hap : a - p - ħ * m / 2 = 0
  · have hb : a + (-2 * m : ℤ) * (ħ / 2) ∉ S := add_intCast_mul_notMem hS ha _
    refine ⟨_, hb, ?_⟩
    have := hex _ hb
    rw [show a + (-2 * m : ℤ) * (ħ / 2) - p + ħ * m / 2 = a - p - ħ * m / 2 by push_cast; ring, hap,
      zero_mul, show a + (-2 * m : ℤ) * (ħ / 2) - p - ħ * m / 2 = -(ħ * m) by
        push_cast; linear_combination hap] at this
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (mul_ne_zero hħ (Int.cast_ne_zero.2 hm)))
  · refine ⟨a, ha, (mul_eq_zero.1 ((hex a ha).trans ?_)).resolve_left hap⟩
    rw [hz, mul_zero]

open ComparisonTheorems.YangianSpectrum in
/-- In finite type a set that is stable under `± ħ / 2` and contains the poles of the eigenvalues of
the `ξ_i(u)` on a finite-dimensional module contains their zeros too. -/
theorem eigenvalueZerosPoles_subset [Fintype I] (hC : C.IsFiniteType) (hħ : ħ ≠ 0) {V : Type u}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]
    [FiniteDimensional ℂ V] (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S)
    (h : eigenvaluePoles C ħ V ⊆ S) : eigenvalueZerosPoles C ħ V ⊆ S := by
  classical
  have hpoles : ∀ {i : I} {γ : ℕ → ℂ} {v : V}, v ≠ 0 → (∀ r, xiOp C ħ V i r v = γ r • v) →
      ∃ (P : Finset ℂ) (K : ℕ), IsAdapted γ P K ∧ (P : Set ℂ) ⊆ S := fun {i γ v} hv hγ => by
    obtain ⟨P, K, hP, he⟩ := exists_isAdapted_eigenvalue hv hγ
    refine ⟨P, K, hP, fun z hz => h ⟨i, γ, v, hv, hγ, ?_⟩⟩
    rwa [show (fun r => ħ * γ r) = fun r => ħ • γ r from rfl, RationalSeries.poles_const_smul hħ,
      ← he]
  obtain ⟨z, hz⟩ := exists_sum_mul_pairing_eq_one C hC
  -- some common eigenvector of level `l` has an eigenvalue that vanishes outside `S`
  let bad : ℂ → Prop := fun l => ∃ (δ : I → ℕ → ℂ) (w : V), w ≠ 0 ∧
    (∀ k r, xiOp C ħ V k r w = δ k r • w) ∧
      (∃ i, ∃ a ∉ S, 1 + ħ * RationalSeries.value (δ i) a = 0) ∧ ∑ k, z k * δ k 0 = l
  have hstep : ∀ l, bad l → bad (l + 1) := by
    rintro l ⟨δ, w, hw, hδ, ⟨i, a, ha, h0⟩, rfl⟩
    obtain ⟨P, K, hP, hPS⟩ := hpoles hw (hδ i)
    obtain ⟨j, r, hr⟩ : ∃ j r, xOp C ħ V true j r w ≠ 0 := by
      by_contra! hall
      obtain ⟨D, hD⟩ := exists_isDrinfeldPolynomial C hC hħ hw hall hδ i
      exact hD.one_add_value_ne_zero hħ hS (C.d_pos i) hP hPS ha h0
    obtain ⟨p, ε, w', hw', hε, hrel⟩ := exists_raised_eigenvector hδ hr
    obtain ⟨Q, L, hQ, hQS⟩ := hpoles hw' (hε i)
    refine ⟨ε, w', hw', hε, ⟨i, exists_zero_of_exchange hħ hS hP hQ hPS hQS (hrel i).1 (hrel i).2 ha
      h0⟩, ?_⟩
    simp only [(hrel _).1, mul_add, Finset.sum_add_distrib, ← two_mul_halfPairing, hz j]
  rintro a ⟨i, γ, v, hv, hγ, ha | ha⟩
  · exact h ⟨i, γ, v, hv, hγ, ha⟩
  by_contra haS
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  obtain ⟨w, hwγ, hw, hH⟩ := LinearMap.exists_mem_ne_zero_forall_apply_eq_smul
    (fun b : I × ℕ => xiOp C ħ V b.1 b.2) (⨅ r, (xiOp C ħ V i r).eigenspace (γ r))
    ((Submodule.ne_bot_iff _).2 ⟨v, by simpa [Submodule.mem_iInf] using hγ, hv⟩)
    (fun b b' v _ => LinearMap.congr_fun (xiSeq_commute ρ b.1 b'.1 b.2 b'.2).eq v)
    fun b v hv => by
      simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hv ⊢
      intro r
      rw [← map_smul, ← hv r]
      exact LinearMap.congr_fun (xiSeq_commute ρ i b.1 r b.2).eq v
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hwγ
  choose δ hδ using fun k r => hH (k, r)
  have hδi : δ i = γ := funext fun r =>
    smul_left_injective ℂ hw ((hδ i r).symm.trans (hwγ r))
  have hbad : ∀ n : ℕ, bad (∑ k, z k * δ k 0 + n) := fun n => by
    induction n with
    | zero => exact ⟨δ, w, hw, hδ, ⟨i, a, haS, hδi ▸ ha⟩, by simp⟩
    | succ n ih => simpa [add_assoc] using hstep _ ih
  set κ : Module.End ℂ V := ∑ k, z k • xiOp C ħ V k 0
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => ∑ k, z k * δ k 0 + (n : ℂ))
    fun m n hmn => by simpa using hmn) ((Module.End.finite_hasEigenvalue κ).subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨ε, w', hw', hε, -, hl⟩ := hbad n
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := w')
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hw'⟩
  simp only [κ, ← hl, LinearMap.sum_apply, LinearMap.smul_apply, hε, smul_smul, Finset.sum_smul]

end QuantumGroup.Yangian

end
