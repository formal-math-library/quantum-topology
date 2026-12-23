/-
Tests of the reductions modulo h onto enveloping algebras.
-/
import Canon.Lemmas.Hadic.Completion
import Canon.Published3.QuantumGroup.ClassicalReduction

/-!
# Reductions modulo `h` of truncations and of tensor powers, tested

* The reduction of a truncation is induced by that of `U_h(𝔤)`.  It is surjective, its kernel
  consists of the multiples of `h`, and it is an isomorphism on `U_h(𝔤) / h U_h(𝔤)`.
* The reduction of a completed tensor power on tensors and on multiples by power series.  It is
  surjective, its kernel consists of the multiples of `h`, and its values determine it.
-/

noncomputable section

namespace Published3.ClassicalReductionSanity

open PowerSeries QuantumGroup DrinfeldJimbo
open scoped TensorProduct

variable {k : Type*} [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I] {C : CartanDatum I}
  {t : k⟦X⟧}

private theorem surjective_toEnveloping : Function.Surjective (toEnveloping k C t) :=
  (modHEquiv k C t).surjective.comp UhB.toModH_surjective

private theorem toEnveloping_eq_zero_iff (x : UhB k C t) :
    toEnveloping k C t x = 0 ↔ ∃ y, (X : k⟦X⟧) • y = x := by
  have h : toEnveloping k C t x = modHEquiv k C t (UhB.toModH k C t x) := rfl
  rw [h, map_eq_zero_iff _ (modHEquiv k C t).injective, ← map_zero (UhB.toModH k C t),
    UhB.toModH_eq_iff]
  simp only [sub_zero, eq_comm]

/-! ### Truncations -/

section Truncation

variable {N : ℕ}

/-- Value: the class of `x` reduces to the reduction of `x`. -/
theorem truncationToEnveloping_truncate (x : UhB k C t) :
    truncationToEnveloping k C t N (truncate k C t (N + 1) x) = toEnveloping k C t x :=
  Ideal.Quotient.lift_mk _ _ _

/-- Property: a power series acts on the enveloping algebra through its constant coefficient. -/
theorem truncationToEnveloping_smul (r : k⟦X⟧) (x : Truncation k C t (N + 1)) :
    truncationToEnveloping k C t N (r • x) =
      constantCoeff r • truncationToEnveloping k C t N x := by
  obtain ⟨x, rfl⟩ := Hadic.Truncation.mk_surjective k (UhB k C t) (N + 1) x
  exact toEnveloping_series_smul k C t r x

/-- Property: the reduction of a truncation is surjective. -/
theorem surjective_truncationToEnveloping :
    Function.Surjective (truncationToEnveloping k C t N) := fun u => by
  obtain ⟨x, hx⟩ := surjective_toEnveloping (t := t) u
  exact ⟨_, (truncationToEnveloping_truncate x).trans hx⟩

/-- Property: the kernel of the reduction of a truncation consists of the multiples of `h`. -/
theorem truncationToEnveloping_eq_zero_iff (x : Truncation k C t (N + 1)) :
    truncationToEnveloping k C t N x = 0 ↔ ∃ y, (X : k⟦X⟧) • y = x := by
  obtain ⟨x, rfl⟩ := Hadic.Truncation.mk_surjective k (UhB k C t) (N + 1) x
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (toEnveloping_eq_zero_iff x).1
      ((truncationToEnveloping_truncate x).symm.trans h)
    exact ⟨truncate k C t (N + 1) y, (map_smul _ _ _).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Hadic.Truncation.mk_surjective k (UhB k C t) (N + 1) y
    rw [← hy, ← map_smul]
    exact (truncationToEnveloping_truncate _).trans ((toEnveloping_eq_zero_iff _).2 ⟨y, rfl⟩)

/-- Property: on `U_h(𝔤) / h U_h(𝔤)` the reduction is an isomorphism. -/
theorem bijective_truncationToEnveloping_zero :
    Function.Bijective (truncationToEnveloping k C t 0) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, surjective_truncationToEnveloping⟩
  obtain ⟨y, rfl⟩ := (truncationToEnveloping_eq_zero_iff x).1 hx
  simpa using Hadic.Truncation.pow_smul k (UhB k C t) 1 y

/-- Failure: on `U_h(𝔤) / h² U_h(𝔤)` the reduction is not injective. -/
theorem not_injective_truncationToEnveloping_one :
    ¬ Function.Injective (truncationToEnveloping k C t 1) := fun h => by
  have h1 : (X : k⟦X⟧) • (1 : Truncation k C t 2) = 0 :=
    h (((truncationToEnveloping_eq_zero_iff _).2 ⟨1, rfl⟩).trans (map_zero _).symm)
  rw [← map_one (Hadic.Truncation.mk k (UhB k C t) 2), ← map_smul,
    Hadic.Truncation.mk_eq_zero_iff] at h1
  obtain ⟨y, hy⟩ := h1
  have h2 := congrArg (coeff 1) (congrArg (UhB.counit k C t) hy)
  simp [coeff_X_pow_mul'] at h2

end Truncation

/-! ### Tensor powers -/

section Tensor

variable {n : ℕ}

/-- The reduction on the image of the tensor power. -/
private theorem tensorToEnveloping_toCompletion (x : ⨂[k⟦X⟧] _ : Fin n, UhB k C t) :
    tensorToEnveloping k C t n (Hadic.toCompletion k _ x) = tensorPowerToEnveloping k C t n x :=
  rfl

private theorem tensorPowerToEnveloping_tprod (x : Fin n → UhB k C t) :
    tensorPowerToEnveloping k C t n (PiTensorProduct.tprod k⟦X⟧ x) =
      PiTensorProduct.tprod k fun i => toEnveloping k C t (x i) := by
  let : Algebra k⟦X⟧
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :=
    Algebra.compHom _ constantCoeff
  rw [tensorPowerToEnveloping, AlgHom.coe_restrictScalars', PiTensorProduct.liftAlgHom_apply,
    PiTensorProduct.lift.tprod]
  rfl

/-- Value: a tensor reduces to the tensor of the reductions of its factors. -/
theorem tensorToEnveloping_tprod (x : Fin n → UhB k C t) :
    tensorToEnveloping k C t n (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      PiTensorProduct.tprod k fun i => toEnveloping k C t (x i) :=
  tensorPowerToEnveloping_tprod x

/-- Property: the reduction is linear over the power series, which act on the tensor power of the
enveloping algebra through their constant coefficient. -/
theorem tensorToEnveloping_smul (r : k⟦X⟧) (x : Hadic.completedPower k (UhB k C t) n) :
    tensorToEnveloping k C t n (r • x) = constantCoeff r • tensorToEnveloping k C t n x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 1)
  have h (z : Hadic.completedPower k (UhB k C t) n) (w : ⨂[k⟦X⟧] _ : Fin n, UhB k C t)
      (hz : Ideal.Quotient.mk _ w = z.1 1) :
      tensorToEnveloping k C t n z = tensorPowerToEnveloping k C t n w := by
    rw [tensorToEnveloping, AlgHom.comp_apply]
    exact (congrArg _ hz.symm).trans (Ideal.Quotient.lift_mk _ _ _)
  rw [h x y hy, h (r • x) (r • y) (congrArg (r • ·) hy), tensorPowerToEnveloping_smul]

/-- Property: the reduction of a completed tensor power is surjective. -/
theorem surjective_tensorToEnveloping : Function.Surjective (tensorToEnveloping k C t n) := by
  intro u
  induction u using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    choose x hx using fun i => surjective_toEnveloping (t := t) (u i)
    refine ⟨PowerSeries.C c • Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x), ?_⟩
    rw [tensorToEnveloping_smul, tensorToEnveloping_tprod, constantCoeff_C, funext hx]
  | add u v hu hv =>
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact ⟨x + y, map_add _ _ _⟩

omit [Algebra ℚ k] in
/-- Where `h` acts as zero, a power series acts through its constant coefficient. -/
private theorem smul_eq {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    (h : ∀ m : M, (X : k⟦X⟧) • m = 0) (r : k⟦X⟧) (m : M) :
    r • m = PowerSeries.C (constantCoeff r) • m := by
  obtain ⟨r', hr⟩ := X_dvd_iff.2
    (show constantCoeff (r - PowerSeries.C (constantCoeff r)) = 0 by simp)
  rw [← sub_eq_zero, ← sub_smul, hr, mul_smul, h]

/-- A multilinear map with values that `h` annihilates takes equal values at families that agree
modulo `h`. -/
private theorem multilinearMap_congr {Q : Type*} [AddCommGroup Q] [Module k⟦X⟧ Q]
    (hQ : ∀ q : Q, (X : k⟦X⟧) • q = 0) (f : MultilinearMap k⟦X⟧ (fun _ : Fin n => UhB k C t) Q)
    {x y : Fin n → UhB k C t} (h : ∀ i, toEnveloping k C t (x i) = toEnveloping k C t (y i)) :
    f x = f y := by
  suffices h1 : ∀ s : Finset (Fin n), f (s.piecewise x y) = f y by
    simpa using h1 Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨z, hz⟩ := (toEnveloping_eq_zero_iff (x i - y i)).1 (by rw [map_sub, h i, sub_self])
    rw [Finset.piecewise_insert, ← sub_add_cancel (x i) (y i), ← hz, f.map_update_add,
      f.map_update_smul, hQ, zero_add, ← ih, ← Finset.piecewise_eq_of_notMem s x y hi,
      Function.update_eq_self]

/-- The kernel of the reduction of the tensor power. -/
private theorem exists_X_smul_eq {s : ⨂[k⟦X⟧] _ : Fin n, UhB k C t}
    (hs : tensorPowerToEnveloping k C t n s = 0) : ∃ z, (X : k⟦X⟧) • z = s := by
  let π := Ideal.Quotient.mkₐ k⟦X⟧ (Hadic.powIdeal k (⨂[k⟦X⟧] _ : Fin n, UhB k C t) 1)
  have hπ (q : (⨂[k⟦X⟧] _ : Fin n, UhB k C t) ⧸ Hadic.powIdeal k (⨂[k⟦X⟧] _ : Fin n, UhB k C t) 1) :
      (X : k⟦X⟧) • q = 0 := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective k⟦X⟧ _ q
    rw [← map_smul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((Hadic.mem_powIdeal k _).2 ⟨q, by rw [pow_one]⟩)
  obtain ⟨σ, hσ⟩ := (toEnveloping k C t).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 surjective_toEnveloping)
  let f : MultilinearMap k
      (fun _ : Fin n => UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan))
      ((⨂[k⟦X⟧] _ : Fin n, UhB k C t) ⧸ Hadic.powIdeal k (⨂[k⟦X⟧] _ : Fin n, UhB k C t) 1) :=
    { toFun := fun u => π (PiTensorProduct.tprod k⟦X⟧ fun i => σ (u i))
      map_update_add' := fun u i a b => by
        simp only [Function.apply_update fun _ => σ, map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun u i c a => by
        simp only [Function.apply_update fun _ => σ, map_smul]
        rw [← algebraMap_smul k⟦X⟧ c, MultilinearMap.map_update_smul, map_smul, algebraMap_smul] }
  have h (s) : PiTensorProduct.lift f (tensorPowerToEnveloping k C t n s) = π s := by
    induction s using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [tensorPowerToEnveloping_smul, tensorPowerToEnveloping_tprod, map_smul,
        PiTensorProduct.lift.tprod, map_smul]
      have h1 : f (fun i => toEnveloping k C t (x i)) = π (PiTensorProduct.tprod k⟦X⟧ x) :=
        multilinearMap_congr hπ (π.toLinearMap.compMultilinearMap (PiTensorProduct.tprod k⟦X⟧))
          fun i => LinearMap.congr_fun hσ (toEnveloping k C t (x i))
      rw [h1, ← algebraMap_smul k⟦X⟧ (constantCoeff r)]
      exact (smul_eq hπ r _).symm
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have h1 := h s
  rw [hs, map_zero] at h1
  obtain ⟨z, hz⟩ := (Hadic.mem_powIdeal k _).1 (Ideal.Quotient.eq_zero_iff_mem.1 h1.symm)
  exact ⟨z, by rw [← hz, pow_one]⟩

/-- Property: the kernel of the reduction of a completed tensor power consists of the multiples of
`h`. -/
theorem tensorToEnveloping_eq_zero_iff (x : Hadic.completedPower k (UhB k C t) n) :
    tensorToEnveloping k C t n x = 0 ↔ ∃ y, (X : k⟦X⟧) • y = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨s, y, rfl⟩ := Hadic.exists_eq_toCompletion_add_smul k _ x 1
    rw [map_add, tensorToEnveloping_smul, pow_one, constantCoeff_X, zero_smul, add_zero,
      tensorToEnveloping_toCompletion] at h
    obtain ⟨z, rfl⟩ := exists_X_smul_eq h
    exact ⟨Hadic.toCompletion k _ z + y, by rw [smul_add, map_smul, pow_one]⟩
  · rintro ⟨y, rfl⟩
    rw [tensorToEnveloping_smul, constantCoeff_X, zero_smul]

/-- Property: a homomorphism of `k`-algebras that kills the multiples of `h` and reduces the factors
of tensors is the reduction. -/
theorem eq_tensorToEnveloping
    (φ : Hadic.completedPower k (UhB k C t) n →ₐ[k]
      ⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan))
    (h1 : ∀ x, φ ((X : k⟦X⟧) • x) = 0)
    (h2 : ∀ x : Fin n → UhB k C t,
      φ (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
        PiTensorProduct.tprod k fun i => toEnveloping k C t (x i)) :
    φ = tensorToEnveloping k C t n := by
  have h3 (r : k⟦X⟧) (x) : φ (r • x) = constantCoeff r • φ x := by
    nth_rw 1 [← sub_add_cancel r (PowerSeries.C (constantCoeff r))]
    obtain ⟨r', hr⟩ := X_dvd_iff.2
      (show constantCoeff (r - PowerSeries.C (constantCoeff r)) = 0 by simp)
    rw [hr, add_smul, mul_smul, map_add, h1, zero_add]
    exact (congrArg φ (algebraMap_smul k⟦X⟧ (constantCoeff r) x)).trans (map_smul φ _ x)
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, y, rfl⟩ := Hadic.exists_eq_toCompletion_add_smul k _ x 1
  rw [map_add, map_add, h3, tensorToEnveloping_smul, pow_one, constantCoeff_X, zero_smul, zero_smul]
  congr 1
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r z => rw [map_smul, h3, h2, tensorToEnveloping_smul, tensorToEnveloping_tprod]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

end Tensor

end Published3.ClassicalReductionSanity

end
