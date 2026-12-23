import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.FormStar
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# Contravariant forms at a parameter on the unit circle

A sesquilinear form on a module over the specialisation at `|ζ| = 1` is contravariant if the star
of an element is adjoint to it: divided powers of `E i` and of `F i` are then adjoint and weight
spaces of different weights are orthogonal. Every Weyl module has such a form with value one at
the highest weight vector; it is Hermitian, its values on integral vectors are values of Laurent
polynomials that do not depend on `ζ`, and it is nondegenerate if the module is simple.

## Main definitions

* `Canon.LusztigSpecialisation.IsContravariantForm`
* `Canon.LusztigSpecialisation.weylForm`: the form of a Weyl module.
-/

noncomputable section

open TensorProduct ComplexConjugate

namespace Canon.LusztigSpecialisation

open lusztigForm (vacuum)

variable {I : Type*} {D : CartanDatum I} {ζ : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower ℂ (LusztigSpecialisation D ζ) V]

variable (D ζ) in
/-- A sesquilinear form, antilinear in the first argument, for which the star of an element of
the integral form is adjoint to it. -/
def IsContravariantForm (G : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (u : lusztigForm D) (x y : V),
    G (ofForm D ζ u • x) y = G x (ofForm D ζ (lusztigForm.star D u) • y)

variable (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ))

include hζ in
lemma conj_zpow_unit (d : ℕ) (m : ℤ) :
    conj (((ζ ^ d) ^ m : ℂˣ) : ℂ) = (((ζ ^ d) ^ (-m) : ℂˣ) : ℂ) := by
  simp [map_zpow₀, hζ, zpow_neg, inv_pow]

include hζ in
lemma conj_qChoose (d : ℕ) (m : ℤ) (t : ℕ) :
    conj (qChoose (ζ ^ d) m t) = qChoose (ζ ^ d) m t := by
  have hinv : Units.map ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ) (ζ ^ d) = (ζ ^ d)⁻¹ := by
    ext; simp [hζ]
  rw [map_qChoose, hinv]
  unfold qChoose
  simp only [qBinom_inv]

section General

variable {G : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- Every element has its star as adjoint. -/
lemma IsContravariantForm.apply_smul (hG : IsContravariantForm D ζ G)
    (a : LusztigSpecialisation D ζ) (x y : V) : G (a • x) y = G x (star hζ a • y) := by
  have ha : a ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction ha using Submodule.span_induction generalizing x y with
  | mem a ha => obtain ⟨u, rfl⟩ := ha; rw [star_ofForm]; exact hG u x y
  | zero => simp
  | add a b _ _ ha hb => simp [add_smul, ha, hb]
  | smul c a _ ha =>
    rw [smul_assoc, star_smul, smul_assoc, map_smulₛₗ, LinearMap.smul_apply, ha,
      LinearMap.map_smul]

include hζ in
/-- An element moves from the second argument to the first as its star. -/
lemma IsContravariantForm.apply_star_smul (hG : IsContravariantForm D ζ G)
    (a : LusztigSpecialisation D ζ) (x y : V) : G (star hζ a • x) y = G x (a • y) := by
  rw [hG.apply_smul hζ, star_star]

include hζ in
/-- Weight spaces of different weights are orthogonal. -/
lemma IsContravariantForm.apply_eq_zero_of_ne (hG : IsContravariantForm D ζ G) {μ ν : I → ℤ}
    (h : μ ≠ ν) {x y : V} (hx : x ∈ weightSpace D ζ V μ) (hy : y ∈ weightSpace D ζ V ν) :
    G x y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rcases ne_or_eq ((ζ ^ D.d i) ^ μ i) ((ζ ^ D.d i) ^ ν i) with hne | he
  · have e := hG (lusztigForm.K D (Finsupp.single i 1)) x y
    have hneg : ofForm D ζ (lusztigForm.K D (-Finsupp.single i 1)) • y =
        (((ζ ^ D.d i) ^ (-ν i) : ℂˣ) : ℂ) • y := by
      rw [ofForm_K_smul_of_mem hy, map_neg, D.weightPairing_single, one_mul, ← zpow_natCast ζ,
        ← zpow_mul, mul_neg]
    rw [lusztigForm.star_K, (mem_weightSpace.1 hx).1 i, hneg, map_smulₛₗ, LinearMap.smul_apply,
      map_smul, conj_zpow_unit hζ, smul_eq_mul, smul_eq_mul] at e
    by_contra h0
    have e' := Units.ext (mul_right_cancel₀ h0 e)
    rw [zpow_neg, zpow_neg, inv_inj] at e'
    exact hne e'
  · obtain ⟨t, ht⟩ : ∃ t, qChoose (ζ ^ D.d i) (μ i) t ≠ qChoose (ζ ^ D.d i) (ν i) t := by
      by_contra hc
      push Not at hc
      exact hi (eq_of_qChoose_eq _ he hc)
    have e := hG (lusztigForm.kBinom D i 0 t) x y
    rw [lusztigForm.star_kBinom, (mem_weightSpace.1 hx).2 i t, (mem_weightSpace.1 hy).2 i t,
      map_smulₛₗ, LinearMap.smul_apply, map_smul, conj_qChoose hζ, smul_eq_mul, smul_eq_mul] at e
    by_contra h0
    exact ht (mul_right_cancel₀ h0 e)

include hζ in
/-- A non-zero contravariant form on a simple module is nondegenerate on the left. -/
lemma IsContravariantForm.eq_zero_of_apply_left [IsSimpleModule (LusztigSpecialisation D ζ) V]
    (hG : IsContravariantForm D ζ G) (h0 : G ≠ 0) {x : V} (hx : ∀ y, G x y = 0) : x = 0 := by
  let rad : Submodule (LusztigSpecialisation D ζ) V :=
    { carrier := {x | ∀ y, G x y = 0}
      zero_mem' := fun y => by simp
      add_mem' := fun {a b} ha hb y => by simp [ha y, hb y]
      smul_mem' := fun a z hz y => by rw [hG.apply_smul hζ]; exact hz _ }
  rcases eq_bot_or_eq_top rad with hb | ht
  · exact (Submodule.mem_bot (LusztigSpecialisation D ζ)).1 (hb ▸ (show x ∈ rad from hx))
  · exact absurd (LinearMap.ext fun z => LinearMap.ext fun y =>
      (show z ∈ rad from ht ▸ Submodule.mem_top) y) h0

end General

section Weyl

variable (n : I → ℕ)

/-- The Laurent polynomial giving the coefficient of the highest weight vector in `u v_λ`. -/
def vacuumLaurent (u : lusztigForm D) : LaurentPolynomial ℚ :=
  Classical.choose (lusztigForm.exists_laurent_counit n u)

lemma rationalLaurentHom_vacuumLaurent (u : lusztigForm D) :
    rationalLaurentHom (vacuumLaurent n u) = vacuum n (u : GenericQuantumGroup D) :=
  Classical.choose_spec (lusztigForm.exists_laurent_counit n u)

lemma vacuumLaurent_star (u : lusztigForm D) :
    vacuumLaurent n (lusztigForm.star D u) = LaurentPolynomial.invert (vacuumLaurent n u) :=
  rationalLaurentHom_injective <| by
    rw [rationalLaurentHom_vacuumLaurent, lusztigForm.coe_star, lusztigForm.vacuum_starHom,
      ← barQ_rationalLaurentHom, rationalLaurentHom_vacuumLaurent]

variable (D ζ) in
/-- The coefficient of the highest weight vector, as a functional on the specialisation. -/
def weylVacuum : LusztigSpecialisation D ζ →ₗ[ℂ] ℂ :=
  letI := (evalLaurent ζ).toAlgebra
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (lusztigForm D →ₗ[LaurentPolynomial ℚ] ℂ)
      { toFun := fun u => evalLaurent ζ (vacuumLaurent n u)
        map_add' := fun u v => by
          rw [← map_add]; congr 1; refine rationalLaurentHom_injective ?_
          simp [rationalLaurentHom_vacuumLaurent]
        map_smul' := fun c u => by
          show evalLaurent ζ (vacuumLaurent n (c • u)) =
            evalLaurent ζ c * evalLaurent ζ (vacuumLaurent n u)
          rw [← map_mul]
          congr 1; refine rationalLaurentHom_injective ?_
          simp [rationalLaurentHom_vacuumLaurent, QuantumGroup.laurent_smul_def, map_smul] })

@[simp] lemma weylVacuum_ofForm (u : lusztigForm D) :
    weylVacuum D ζ n (ofForm D ζ u) = evalLaurent ζ (vacuumLaurent n u) := by
  let := (evalLaurent ζ).toAlgebra
  change (TensorProduct.AlgebraTensorModule.lift _) ((1 : ℂ) ⊗ₜ[LaurentPolynomial ℚ] u) = _
  simp

lemma weylVacuum_mul_eq_zero {x : LusztigSpecialisation D ζ} (hx : x ∈ weylIdeal D ζ n)
    (a : LusztigSpecialisation D ζ) : weylVacuum D ζ n (a * x) = 0 := by
  induction hx using Submodule.span_induction generalizing a with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have ha : a ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by
      rw [span_range_ofForm]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, rfl⟩ := ha
      have hz : vacuumLaurent n (b * v) = 0 := rationalLaurentHom_injective (by
        rw [rationalLaurentHom_vacuumLaurent, map_zero]
        exact QuantumGroup.negativeHalfCounit_eq_zero
          (QuantumGroup.action_one_mem_dominantKernel (Ideal.mul_mem_left _ _ hv)))
      rw [← map_mul, weylVacuum_ofForm, hz, map_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx _

include hζ in
lemma weylVacuum_star (x : LusztigSpecialisation D ζ) :
    weylVacuum D ζ n (star hζ x) = conj (weylVacuum D ζ n x) := by
  have hx : x ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    rw [star_ofForm, weylVacuum_ofForm, weylVacuum_ofForm, vacuumLaurent_star,
      evalLaurent_invert hζ]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => rw [star_smul, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, map_mul]

/-- The value of the form on `a v_λ` as a functional of the second vector. -/
def weylFormAux (a : LusztigSpecialisation D ζ) : WeylModule D ζ n →ₗ[ℂ] ℂ where
  toFun := QuotientAddGroup.lift _
    ((weylVacuum D ζ n).toAddMonoidHom.comp (AddMonoidHom.mulLeft (star hζ a)))
    fun _ hb => weylVacuum_mul_eq_zero n hb _
  map_add' := map_add _
  map_smul' c y := by
    obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
    show weylVacuum D ζ n (star hζ a * (c • b)) = c • weylVacuum D ζ n (star hζ a * b)
    rw [mul_smul_comm, map_smul]

@[simp] lemma weylFormAux_mk (a b : LusztigSpecialisation D ζ) :
    weylFormAux hζ n a (WeylModule.mk D ζ n b) = weylVacuum D ζ n (star hζ a * b) := rfl

/-- The contravariant form of a Weyl module: `⟨a v_λ, b v_λ⟩` is the coefficient of `v_λ` in
`a* b v_λ`. -/
def weylForm : WeylModule D ζ n →ₗ⋆[ℂ] WeylModule D ζ n →ₗ[ℂ] ℂ where
  toFun := QuotientAddGroup.lift _
    { toFun := weylFormAux hζ n
      map_zero' := LinearMap.ext fun y => by
        obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y; simp
      map_add' := fun a a' => LinearMap.ext fun y => by
        obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y; simp [add_mul] }
    fun a ha => LinearMap.ext fun y => by
      obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
      show weylVacuum D ζ n (star hζ a * b) = 0
      rw [← Complex.conj_conj (weylVacuum D ζ n _), ← weylVacuum_star hζ, star_mul, star_star,
        weylVacuum_mul_eq_zero n ha, map_zero]
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
    refine LinearMap.ext fun y => ?_
    obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
    show weylVacuum D ζ n (star hζ (c • a) * b) = conj c • weylVacuum D ζ n (star hζ a * b)
    rw [star_smul, smul_mul_assoc, map_smul]

lemma weylForm_mk (a b : LusztigSpecialisation D ζ) :
    weylForm hζ n (WeylModule.mk D ζ n a) (WeylModule.mk D ζ n b) =
      weylVacuum D ζ n (star hζ a * b) := rfl

/-- On integral vectors the form takes the values of Laurent polynomials independent of `ζ`. -/
lemma weylForm_ofForm_smul (u v : lusztigForm D) :
    weylForm hζ n (ofForm D ζ u • weylVector D ζ n) (ofForm D ζ v • weylVector D ζ n) =
      evalLaurent ζ (vacuumLaurent n (lusztigForm.star D u * v)) := by
  rw [← WeylModule.mk_eq_smul, ← WeylModule.mk_eq_smul, weylForm_mk, star_ofForm, ← map_mul,
    weylVacuum_ofForm]

@[simp] lemma weylForm_weylVector :
    weylForm hζ n (weylVector D ζ n) (weylVector D ζ n) = 1 := by
  have h1 : vacuumLaurent n (1 : lusztigForm D) = 1 :=
    rationalLaurentHom_injective <| by
      rw [rationalLaurentHom_vacuumLaurent]
      simp [lusztigForm.vacuum_apply]
  have h := weylForm_ofForm_smul hζ n (1 : lusztigForm D) 1
  rwa [map_one, one_smul, lusztigForm.star_one, one_mul, h1, map_one] at h

theorem isContravariantForm_weylForm : IsContravariantForm D ζ (weylForm (D := D) hζ n) := by
  intro u x y
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
  obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
  rw [← map_smul, ← map_smul, weylForm_mk, weylForm_mk, smul_eq_mul, smul_eq_mul, star_mul,
    star_ofForm, mul_assoc]

/-- The form of a Weyl module is Hermitian. -/
theorem conj_weylForm (x y : WeylModule D ζ n) :
    conj (weylForm hζ n y x) = weylForm hζ n x y := by
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
  obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
  rw [weylForm_mk, weylForm_mk, ← weylVacuum_star hζ, star_mul, star_star]

/-- The form of a simple Weyl module is nondegenerate. -/
theorem eq_zero_of_weylForm [IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n)]
    {x : WeylModule D ζ n} (hx : ∀ y, weylForm hζ n x y = 0) : x = 0 :=
  (isContravariantForm_weylForm hζ n).eq_zero_of_apply_left hζ (fun h => by
    simpa [h] using weylForm_weylVector (D := D) hζ n) hx

end Weyl

end Canon.LusztigSpecialisation

end
