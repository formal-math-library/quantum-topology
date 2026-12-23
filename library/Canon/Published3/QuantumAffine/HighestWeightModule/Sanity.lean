import Canon.Published3.QuantumAffine.HighestWeightModule
import Canon.Lemmas.Links3.QuantumAffine.HighestWeight
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalVerma
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# Tests of the universal and the irreducible highest weight module

* `M(Φ)` maps to every module with a highest weight vector of weight `Φ`, in one way, and it is zero
  when `Φ` breaks one of the conditions on the eigenvalues;
* the radical is the largest proper submodule, `V(Φ)` is simple, and every simple module with a
  highest weight vector of weight `Φ` is isomorphic to `V(Φ)`;
* for `sl(2)` and the eigenvalues of a two-dimensional evaluation module, `V(Φ)` is this module and
  `M(Φ)` has infinite dimension.
-/

namespace Published3.QuantumAffineSanity

open QuantumGroup QuantumGroup.QuantumAffine Published3.QuantumAffine
open QuantumAffineExampleModules

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {Φ : ℤˣ → I → ℤ → ℂ}

/-- An element of the ideal kills the highest weight vector. -/
theorem smul_top_eq_zero {a : QuantumGroup.QuantumAffine C q} (ha : a ∈ vermaIdeal C q Φ) :
    a • (vermaIdeal C q Φ).mkQ 1 = 0 := by
  rw [← map_smul, smul_eq_mul, mul_one]
  exact (Submodule.Quotient.mk_eq_zero _).2 ha

/-- Property. The class of `1` generates `M(Φ)`. -/
theorem span_top :
    Submodule.span (QuantumGroup.QuantumAffine C q) {(vermaIdeal C q Φ).mkQ 1} = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨a, rfl⟩ := (vermaIdeal C q Φ).mkQ_surjective w
  exact Submodule.mem_span_singleton.2 ⟨a, by rw [← map_smul, smul_eq_mul, mul_one]⟩

/-- Property. If `M(Φ)` is not zero, the class of `1` is a highest weight vector of weight `Φ`. -/
theorem isHighestLWeightVectorOf_top [Nontrivial (VermaModule C q Φ)] :
    IsHighestLWeightVectorOf C q (VermaModule C q Φ) Φ ((vermaIdeal C q Φ).mkQ 1) := by
  refine ⟨fun h => ?_, ?_, fun i r => smul_top_eq_zero (Submodule.subset_span
    (.inl (.inl ⟨i, r, rfl⟩))), fun s i n => ?_⟩
  · have h1 := span_top (C := C) (q := q) (Φ := Φ)
    rw [h, Submodule.span_zero_singleton] at h1
    exact bot_ne_top h1
  · have h := smul_top_eq_zero (Φ := Φ) (Submodule.subset_span (.inr ⟨1, rfl⟩) :
      cHalf C q 1 - 1 ∈ vermaIdeal C q Φ)
    rwa [sub_smul, one_smul, sub_eq_zero] at h
  · have h := smul_top_eq_zero (Submodule.subset_span (.inl (.inr ⟨s, i, n, rfl⟩)) :
      phi C q s i n - algebraMap ℂ _ (Φ s i n) ∈ vermaIdeal C q Φ)
    rwa [sub_smul, algebraMap_smul, sub_eq_zero] at h

section Universal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumGroup.QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumGroup.QuantumAffine C q) V]

/-- Property. `M(Φ)` is universal: for every highest weight vector `v` of weight `Φ` in a module
there is exactly one homomorphism from `M(Φ)` that sends the class of `1` to `v`. -/
theorem existsUnique_hom {v : V} (hv : IsHighestLWeightVectorOf C q V Φ v) :
    ∃! f : VermaModule C q Φ →ₗ[QuantumGroup.QuantumAffine C q] V,
      f ((vermaIdeal C q Φ).mkQ 1) = v := by
  have hle : vermaIdeal C q Φ ≤ LinearMap.ker (LinearMap.toSpanSingleton _ V v) := by
    refine Submodule.span_le.2 ?_
    rintro a ((⟨i, r, rfl⟩ | ⟨s, i, r, rfl⟩) | ⟨s, rfl⟩)
    · exact hv.2.2.1 i r
    · show (phi C q s i r - algebraMap ℂ _ (Φ s i r)) • v = 0
      rw [sub_smul, algebraMap_smul, hv.2.2.2, sub_self]
    · show (cHalf C q s - 1) • v = 0
      rw [sub_smul, one_smul, sub_eq_zero]
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact hv.2.1
      · have h := mk_eq_of_rel (C := C) (q := q) (u := freeC (-1) * freeC (-(-1))) (v := 1)
          (.inl ⟨-1, rfl, rfl⟩)
        rw [map_mul, map_one, neg_neg] at h
        conv_lhs => rw [← hv.2.1]
        rw [← mul_smul]
        exact (congrArg (· • v) h).trans (one_smul _ v)
  refine ⟨(vermaIdeal C q Φ).liftQ _ hle, one_smul _ v, fun f hf => LinearMap.ext fun w => ?_⟩
  obtain ⟨a, rfl⟩ := (vermaIdeal C q Φ).mkQ_surjective w
  have ha : (vermaIdeal C q Φ).mkQ a = a • (vermaIdeal C q Φ).mkQ 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  exact (congrArg f ha).trans ((map_smul f a _).trans (congrArg (a • ·) hf))

/-- Property. `M(Φ)` is not zero as soon as some module has a highest weight vector of weight
`Φ`. -/
theorem nontrivial_of_isHighestLWeightVectorOf {v : V} (hv : IsHighestLWeightVectorOf C q V Φ v) :
    Nontrivial (VermaModule C q Φ) := by
  obtain ⟨f, hf, -⟩ := existsUnique_hom hv
  exact ⟨(vermaIdeal C q Φ).mkQ 1, 0, fun h => hv.1 (by rw [← hf, h, map_zero])⟩

end Universal

/-- Degenerate case. `M(Φ)` is zero when a number `Φ^s_{i,n}` with `s n < 0` is not zero. -/
theorem subsingleton_of_ne_zero {s : ℤˣ} {i : I} {n : ℤ} (hn : (s : ℤ) * n < 0)
    (h : Φ s i n ≠ 0) : Subsingleton (VermaModule C q Φ) := by
  refine not_nontrivial_iff_subsingleton.1 fun _ => ?_
  have hv := isHighestLWeightVectorOf_top (C := C) (q := q) (Φ := Φ)
  have h1 := hv.2.2.2 s i n
  rw [phi, freePhi, if_neg hn.not_ge, map_zero, zero_smul] at h1
  exact (smul_ne_zero h hv.1) h1.symm

/-- Degenerate case. `M(Φ)` is zero when `Φ^+_{i,0} Φ^-_{i,0}` is not `1`. -/
theorem subsingleton_of_mul_ne_one {i : I} (h : Φ 1 i 0 * Φ (-1) i 0 ≠ 1) :
    Subsingleton (VermaModule C q Φ) := by
  refine not_nontrivial_iff_subsingleton.1 fun _ => h ?_
  have hv := isHighestLWeightVectorOf_top (C := C) (q := q) (Φ := Φ)
  have h1 : (k C q 1 i * k C q (-1) i) • (vermaIdeal C q Φ).mkQ 1 =
      (Φ 1 i 0 * Φ (-1) i 0) • (vermaIdeal C q Φ).mkQ 1 := by
    rw [mul_smul, ← phi_zero, ← phi_zero, hv.2.2.2, smul_comm, hv.2.2.2, smul_smul, mul_comm]
  rw [k_mul_k_neg, one_smul] at h1
  exact (smul_left_injective ℂ hv.1 (by simpa using h1)).symm

section FiniteType

variable [Fintype I] (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)

include hC hq in
/-- Property. If `M(Φ)` is not zero, its radical does not contain the highest weight vector. -/
theorem top_notMem_radical [Nontrivial (VermaModule C q Φ)] :
    (vermaIdeal C q Φ).mkQ 1 ∉ radical C q Φ :=
  notMem_sSup_of_generates isHighestLWeightVectorOf_top span_top hC hq

include hC hq in
/-- Property. The radical is the largest proper submodule of `M(Φ)`: a submodule is proper exactly
when it lies in the radical. -/
theorem ne_top_iff_le_radical [Nontrivial (VermaModule C q Φ)]
    (N : Submodule (QuantumGroup.QuantumAffine C q) (VermaModule C q Φ)) :
    N ≠ ⊤ ↔ N ≤ radical C q Φ := by
  refine ⟨fun h => le_sSup h, fun h hN => top_notMem_radical (Φ := Φ) hC hq (h ?_)⟩
  exact hN ▸ Submodule.mem_top

include hC hq in
/-- Property. If `M(Φ)` is not zero, `V(Φ)` is a simple module. -/
theorem isSimpleModule [Nontrivial (VermaModule C q Φ)] :
    IsSimpleModule (QuantumGroup.QuantumAffine C q) (IrreducibleModule C q Φ) := by
  refine isSimpleModule_iff_isCoatom.2 ⟨(ne_top_iff_le_radical hC hq _).2 le_rfl, fun N hN => ?_⟩
  by_contra h
  exact hN.not_ge ((ne_top_iff_le_radical hC hq N).1 h)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumGroup.QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumGroup.QuantumAffine C q) V]

include hC hq in
/-- Property. Every simple module with a highest weight vector of weight `Φ` is isomorphic to
`V(Φ)`. -/
theorem nonempty_equiv [IsSimpleModule (QuantumGroup.QuantumAffine C q) V] {v : V}
    (hv : IsHighestLWeightVectorOf C q V Φ v) :
    Nonempty (IrreducibleModule C q Φ ≃ₗ[QuantumGroup.QuantumAffine C q] V) := by
  have := nontrivial_of_isHighestLWeightVectorOf hv
  have := isSimpleModule (Φ := Φ) hC hq
  obtain ⟨f, hf, -⟩ := existsUnique_hom hv
  have hle : radical C q Φ ≤ LinearMap.ker f := by
    have hsurj : Function.Surjective f := by
      refine f.surjective_or_eq_zero.resolve_right fun h => hv.1 ?_
      rw [← hf, h, LinearMap.zero_apply]
    have hco : IsCoatom (LinearMap.ker f) := isSimpleModule_iff_isCoatom.1
      (IsSimpleModule.congr (f.quotKerEquivOfSurjective hsurj))
    have h := (ne_top_iff_le_radical hC hq (LinearMap.ker f)).1 hco.1
    refine (h.eq_or_lt.resolve_right fun hlt => ?_).ge
    exact (ne_top_iff_le_radical hC hq _).2 le_rfl (hco.2 _ hlt)
  refine ⟨LinearEquiv.ofBijective
    (show IrreducibleModule C q Φ →ₗ[QuantumGroup.QuantumAffine C q] V from
      (radical C q Φ).liftQ f hle)
    (LinearMap.bijective_of_ne_zero fun h => hv.1 ?_)⟩
  rw [← hf]
  exact LinearMap.congr_fun h ((radical C q Φ).mkQ ((vermaIdeal C q Φ).mkQ 1))

end FiniteType

section SlTwo

variable (q a : ℂˣ) (hq : ¬ IsOfFinOrder q)

/-- The eigenvalues of `φ^s_n` on the highest weight vector of the evaluation module of `sl(2)`: the
zero mode is `q^s`, and the others are `s (q - q⁻¹) a ^ n`. -/
noncomputable def evalWeight (s : ℤˣ) (_ : Fin 1) (n : ℤ) : ℂ :=
  if (s : ℤ) * n < 0 then 0 else if n = 0 then ((q ^ (s : ℤ) : ℂˣ) : ℂ)
    else ((s : ℤ) : ℂ) * ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ((a ^ n : ℂˣ) : ℂ)

include hq in
/-- The number `q - q⁻¹` is not zero. -/
theorem slTwo_hv :
    (qPow (CartanDatum.typeA 1) q 0 : ℂ) - ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0 := by
  simpa [Units.val_inv_eq_inv_val] using qPow_sub_inv_ne_zero (C := CartanDatum.typeA 1) hq 0

variable (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
  ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The first basis vector of the evaluation module has the highest weight `evalWeight`. -/
theorem eval_isHighestLWeightVectorOf :
    IsHighestLWeightVectorOf (CartanDatum.typeA 1) q
      (RepModule (evalEnd (CartanDatum.typeA 1) q a hv)) (evalWeight q a)
      (RepModule.of (evalEnd (CartanDatum.typeA 1) q a hv) ![1, 0]) := by
  have h := eval_isHighestLWeightVector (CartanDatum.typeA 1) q a hv 0
  refine ⟨h.1, h.2.1, h.2.2.1, fun s i n => ?_⟩
  obtain rfl := Fin.eq_zero i
  rw [evalWeight]
  split_ifs with hn h0
  · rw [phi, freePhi, if_neg hn.not_ge, map_zero, zero_smul, zero_smul]
  · have := eval_phi (CartanDatum.typeA 1) q a hv s 0
    rw [if_pos rfl, qPow_A1] at this
    rw [h0]
    simpa using this
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    have hn' : n = (s : ℤ) * m := by
      rw [← hm, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    have hm0 : m ≠ 0 := fun h => h0 (by rw [hn', h]; simp)
    have := eval_phi (CartanDatum.typeA 1) q a hv s m
    rw [if_neg hm0, qPow_A1] at this
    rw [hn', this, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

include hq in
/-- Example. For `sl(2)` and the weight of an evaluation module, `V(Φ)` is isomorphic to this
module, so that it has dimension two. -/
theorem finrank_eval :
    Module.finrank ℂ (IrreducibleModule (CartanDatum.typeA 1) q (evalWeight q a)) = 2 := by
  have hv := slTwo_hv q hq
  have := eval_isSimpleModule (CartanDatum.typeA 1) q a hv
  obtain ⟨e⟩ := nonempty_equiv (CartanDatum.isFiniteType_typeA 1) hq
    (eval_isHighestLWeightVectorOf q a hv)
  rw [(e.restrictScalars ℂ).finrank_eq]
  exact Module.finrank_fin_fun ℂ

/-- The function with value one at `0` in the evaluation Verma module has the highest weight
`evalWeight` too. -/
theorem verma_isHighestLWeightVectorOf :
    IsHighestLWeightVectorOf (CartanDatum.typeA 1) q
      (RepModule (vermaRep (CartanDatum.typeA 1) q q a hv)) (evalWeight q a)
      (RepModule.of (vermaRep (CartanDatum.typeA 1) q q a hv) (Pi.single 0 1)) := by
  set f := vermaRep (CartanDatum.typeA 1) q q a hv
  have hv' := hv
  rw [qPow_A1] at hv'
  refine ⟨by simp, ?_, fun i r => ?_, fun s i n => ?_⟩
  · rw [RepModule.smul_of]
    simp [f, vermaRep, cHalf, freeC, vermaGen]
  · rw [RepModule.smul_of, LinearEquiv.map_eq_zero_iff]
    funext j
    simp [f, vermaRep, x, freeX, vermaGen, vermaRaise]
  · rw [RepModule.smul_of, ← map_smul]
    congr 1
    obtain rfl := Fin.eq_zero i
    funext j
    have h1 : vermaCoeff (CartanDatum.typeA 1) q q 0 = 1 := by
      rw [vermaCoeff, qPow_A1]
      simpa [qInt] using mul_inv_cancel₀ hv'
    have h2 : vermaCoeff (CartanDatum.typeA 1) q q (-1) = 0 := vermaCoeff_neg_one
    simp only [f, vermaRep, phi, lift_mk, verma_freePhi hv, evalWeight]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [vermaWeight, vermaPoint, h1, h2, qPow_A1]
    · simp [hj]

include hq in
/-- Value. With the weight of an evaluation module `M(Φ)` has infinite dimension, so that its
radical is not zero. -/
theorem not_finite_verma :
    ¬ Module.Finite ℂ (VermaModule (CartanDatum.typeA 1) q (evalWeight q a)) := by
  intro hfin
  have hv := slTwo_hv q hq
  obtain ⟨f, hf, -⟩ := existsUnique_hom (verma_isHighestLWeightVectorOf q a hv)
  have hpow : ∀ n : ℕ, f (x (CartanDatum.typeA 1) q (-1) 0 0 ^ n •
      (vermaIdeal (CartanDatum.typeA 1) q (evalWeight q a)).mkQ 1) =
      RepModule.of (vermaRep (CartanDatum.typeA 1) q q a hv) (Pi.single n 1) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul, hf]
    | succ n ih =>
      rw [pow_succ', mul_smul, map_smul, ih, RepModule.smul_of]
      congr 1
      funext j
      rcases j with - | j <;>
        simp [vermaRep, x, freeX, vermaGen, vermaLower, Pi.single_apply]
  have hli : LinearIndependent ℂ fun n : ℕ =>
      x (CartanDatum.typeA 1) q (-1) 0 0 ^ n •
        (vermaIdeal (CartanDatum.typeA 1) q (evalWeight q a)).mkQ 1 := by
    refine LinearIndependent.of_comp (f.restrictScalars ℂ) ?_
    have h : (f.restrictScalars ℂ ∘ fun n : ℕ =>
        x (CartanDatum.typeA 1) q (-1) 0 0 ^ n •
          (vermaIdeal (CartanDatum.typeA 1) q (evalWeight q a)).mkQ 1) =
        fun n => RepModule.of (vermaRep (CartanDatum.typeA 1) q q a hv) (Pi.single n 1) :=
      funext hpow
    rw [h]
    exact (Pi.linearIndependent_single_one ℕ ℂ).map' _ (LinearEquiv.ker _)
  exact not_finite_iff_infinite.2 inferInstance hli.finite

end SlTwo

end Published3.QuantumAffineSanity
