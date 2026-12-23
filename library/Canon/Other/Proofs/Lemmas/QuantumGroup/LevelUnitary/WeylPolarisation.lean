import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ContravariantForm
import Canon.Other.Proofs.QuantumGroup.ShapovalovForm

/-!
# The polarisation of a Weyl module at any complex parameter

The linear antiautomorphism for which `u` and its image are adjoint under the polarisation
preserves Lusztig's form, so the polarisation specialises to a bilinear form on every Weyl
module. It is invariant, symmetric on integral vectors and nondegenerate if the module is simple;
unlike the contravariant form it is also defined at real parameters, and at one the two agree.

## Main definitions

* `Canon.lusztigForm.contra`: the antiautomorphism of the integral form.
* `Canon.LusztigSpecialisation.weylPolarisation`: the specialised polarisation.
-/

noncomputable section

open TensorProduct MulOpposite ComplexConjugate

namespace Canon

open QuantumGroup

variable {I : Type*} {D : CartanDatum I}

namespace lusztigForm

lemma exists_pow_K_mul {γ : I →₀ ℤ} {y : GenericQuantumGroup D} (i : I) {a : ℤ}
    (h : (QuantumGroup.K γ : GenericQuantumGroup D) * y =
      (((qVar ^ D.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (y * QuantumGroup.K γ)) :
    ∀ r : ℕ, ∃ c : ℤ, ((QuantumGroup.K γ : GenericQuantumGroup D) * y) ^ r =
      (((qVar ^ D.d i) ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (y ^ r * QuantumGroup.K ((r : ℤ) • γ))
  | 0 => ⟨0, by simp⟩
  | r + 1 => by
    obtain ⟨c, hc⟩ := exists_pow_K_mul i h r
    have hcomm : ∀ m : ℕ, ∃ e : ℤ,
        (QuantumGroup.K γ : GenericQuantumGroup D) * y ^ m =
          (((qVar ^ D.d i) ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (y ^ m * QuantumGroup.K γ) := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨e, he⟩ := ih
        refine ⟨e + a, ?_⟩
        rw [pow_succ, ← mul_assoc, he, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
          ← Units.val_mul, ← zpow_add, mul_assoc]
    obtain ⟨e, he⟩ := hcomm (r + 1)
    refine ⟨c + (e + -((r : ℤ) * 0)), ?_⟩
    rw [pow_succ', hc, mul_smul_comm, ← mul_assoc, mul_assoc (QuantumGroup.K γ) y, ← pow_succ',
      he, smul_mul_assoc, smul_smul, mul_assoc, QuantumGroup.K_mul_K, ← Units.val_mul, ← zpow_add]
    congr 2
    · congr 1; ring
    · push_cast; congr 1; module

lemma qi_zpow_smul_eq (i : I) (c : ℤ) (x : GenericQuantumGroup D) :
    (((qVar ^ D.d i) ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x =
      (LaurentPolynomial.T ((D.d i : ℤ) * c) : LaurentPolynomial ℚ) • x :=
  (T_smul_coe i c x).symm

lemma exists_contravariantHom_dividedF (i : I) (r : ℕ) : ∃ c : ℤ,
    (contravariantHom D.rootLattice (QuantumGroup.dividedF i r)).unop =
      (((qVar ^ D.d i) ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((QuantumGroup.dividedE i r : GenericQuantumGroup D) *
          QuantumGroup.K ((r : ℤ) • D.rootLattice.root i)) := by
  have h : (QuantumGroup.Ki i : GenericQuantumGroup D) * QuantumGroup.E i =
      (((qVar ^ D.d i) ^ D.a i i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (QuantumGroup.E i * QuantumGroup.Ki i) := Ki_mul_E i i
  obtain ⟨c, hc⟩ := exists_pow_K_mul (γ := D.rootLattice.root i) i h r
  refine ⟨c - r, ?_⟩
  rw [QuantumGroup.dividedF, map_smul, unop_smul, map_pow, unop_pow, contravariantHom, lift_F,
    unop_op, smul_pow, ← Units.val_pow_eq_pow_val, Ki_eq, hc, smul_smul, smul_smul,
    QuantumGroup.dividedE, smul_mul_assoc, smul_smul]
  congr 1
  rw [mul_assoc, ← Units.val_mul, mul_comm, ← zpow_natCast _ r, inv_zpow', ← zpow_add]
  congr 3; ring

lemma exists_contravariantHom_dividedE (i : I) (r : ℕ) : ∃ c : ℤ,
    (contravariantHom D.rootLattice (QuantumGroup.dividedE i r)).unop =
      (((qVar ^ D.d i) ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((QuantumGroup.dividedF i r : GenericQuantumGroup D) *
          QuantumGroup.K ((r : ℤ) • -D.rootLattice.root i)) := by
  have h : (QuantumGroup.K (-D.rootLattice.root i) : GenericQuantumGroup D) * QuantumGroup.F i =
      (((qVar ^ D.d i) ^ D.a i i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (QuantumGroup.F i * QuantumGroup.K (-D.rootLattice.root i)) := by
    rw [QuantumGroup.K_mul_F, map_neg, D.rootLattice.coroot_root, mul_neg, neg_neg, zpow_mul,
      zpow_natCast]
  obtain ⟨c, hc⟩ := exists_pow_K_mul i h r
  refine ⟨c - r, ?_⟩
  rw [QuantumGroup.dividedE, map_smul, unop_smul, map_pow, unop_pow, contravariantHom, lift_E,
    unop_op, smul_pow, ← Units.val_pow_eq_pow_val, hc, smul_smul, smul_smul,
    QuantumGroup.dividedF, smul_mul_assoc, smul_smul]
  congr 1
  rw [mul_assoc, ← Units.val_mul, mul_comm, ← zpow_natCast _ r, inv_zpow', ← zpow_add]
  congr 3; ring

lemma unop_contravariantHom_mem {u : GenericQuantumGroup D} (hu : u ∈ lusztigForm D) :
    (contravariantHom D.rootLattice u).unop ∈ lusztigForm D := by
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
    · obtain ⟨c, hc⟩ := exists_contravariantHom_dividedE (D := D) i r
      rw [hc]
      exact zpow_smul_mem D i c (mul_mem (dividedF_mem D i r) (K_mem D _))
    · obtain ⟨c, hc⟩ := exists_contravariantHom_dividedF (D := D) i r
      rw [hc]
      exact zpow_smul_mem D i c (mul_mem (dividedE_mem D i r) (K_mem D _))
    · rw [contravariantHom, lift_K, unop_op]
      exact K_mem D _
  | algebraMap c =>
    rw [RingHom.algebraMap_toAlgebra', RingHom.comp_apply, AlgHom.commutes,
      MulOpposite.algebraMap_apply, unop_op]
    exact Subalgebra.algebraMap_mem (lusztigForm D) c
  | add a b _ _ ha hb => rw [map_add, unop_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul, unop_mul]; exact mul_mem hb ha

variable (D) in
/-- The antiautomorphism of the integral form that is adjoint for the polarisation. -/
def contra (u : lusztigForm D) : lusztigForm D :=
  ⟨(contravariantHom D.rootLattice (u : GenericQuantumGroup D)).unop,
    unop_contravariantHom_mem u.2⟩

lemma coe_contra (u : lusztigForm D) : (contra D u : GenericQuantumGroup D) =
    (contravariantHom D.rootLattice (u : GenericQuantumGroup D)).unop := rfl

lemma contra_mul (u v : lusztigForm D) : contra D (u * v) = contra D v * contra D u :=
  Subtype.ext <| by simp [coe_contra]

@[simp] lemma contra_one : contra D (1 : lusztigForm D) = 1 :=
  Subtype.ext <| by simp [coe_contra]

lemma contra_add (u v : lusztigForm D) : contra D (u + v) = contra D u + contra D v :=
  Subtype.ext <| by simp [coe_contra]

lemma contra_smul (c : LaurentPolynomial ℚ) (u : lusztigForm D) :
    contra D (c • u) = c • contra D u :=
  Subtype.ext <| by
    simp only [coe_contra, SetLike.val_smul, laurent_smul_def, map_smul, unop_smul]

lemma exists_contra_dividedF (i : I) (r : ℕ) : ∃ c : ℤ, contra D (dividedF D i r) =
    (LaurentPolynomial.T ((D.d i : ℤ) * c) : LaurentPolynomial ℚ) •
      (dividedE D i r * K D ((r : ℤ) • D.rootLattice.root i)) := by
  obtain ⟨c, hc⟩ := exists_contravariantHom_dividedF (D := D) i r
  refine ⟨c, Subtype.ext (hc.trans (qi_zpow_smul_eq i c _))⟩

variable (n : I → ℕ)

/-- The coefficient of the highest weight vector is the polarisation with it. -/
lemma vacuum_eq_polarisation (u : GenericQuantumGroup D) :
    vacuum n u = polarisation D n (highestWeightVector D n) (u • highestWeightVector D n) := by
  rw [← projHighestWeight_one, ← projHighestWeight_action, polarisation_proj,
    polarisationPullback_one_left, vacuum_apply]

/-- The polarisation of two vectors of the cyclic module. -/
lemma vacuum_contra_mul (u v : GenericQuantumGroup D) :
    vacuum n ((contravariantHom D.rootLattice u).unop * v) =
      polarisation D n (u • highestWeightVector D n) (v • highestWeightVector D n) := by
  rw [vacuum_eq_polarisation, mul_smul, ← polarisation_smul]

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm

variable {ζ : ℂˣ} (n : I → ℕ)

variable (D ζ) in
/-- The antiautomorphism of the specialisation that is adjoint for the polarisation. -/
def contra : LusztigSpecialisation D ζ →ₗ[ℂ] LusztigSpecialisation D ζ :=
  letI := (evalLaurent ζ).toAlgebra
  letI : Module (LaurentPolynomial ℚ) (LusztigSpecialisation D ζ) :=
    Module.compHom _ (evalLaurent ζ)
  haveI : IsScalarTower (LaurentPolynomial ℚ) ℂ (LusztigSpecialisation D ζ) :=
    ⟨fun c z x => by
      show (evalLaurent ζ c * z) • x = evalLaurent ζ c • z • x
      rw [mul_smul]⟩
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ
      (lusztigForm D →ₗ[LaurentPolynomial ℚ] LusztigSpecialisation D ζ)
      { toFun := fun u => ofForm D ζ (lusztigForm.contra D u)
        map_add' := fun u v => by rw [lusztigForm.contra_add, map_add]
        map_smul' := fun c u => by
          rw [lusztigForm.contra_smul, ofForm_smul, RingHom.id_apply]
          rfl })

@[simp] lemma contra_ofForm (u : lusztigForm D) :
    contra D ζ (ofForm D ζ u) = ofForm D ζ (lusztigForm.contra D u) := by
  show (1 : ℂ) • ofForm D ζ (lusztigForm.contra D u) = _
  rw [one_smul]

lemma contra_mul (x y : LusztigSpecialisation D ζ) :
    contra D ζ (x * y) = contra D ζ y * contra D ζ x := by
  have hx : x ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  have hy : y ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v, rfl⟩ := hb
      rw [← map_mul, contra_ofForm, lusztigForm.contra_mul, map_mul, contra_ofForm, contra_ofForm]
    | zero => simp
    | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb, add_mul]
    | smul c a _ ha => rw [mul_smul_comm, map_smul, ha, map_smul, smul_mul_assoc]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb, mul_add]
  | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, map_smul, mul_smul_comm]

/-- The value of the form on `a v_λ` as a functional of the second vector. -/
def weylPolarisationAux (a : LusztigSpecialisation D ζ) : WeylModule D ζ n →ₗ[ℂ] ℂ where
  toFun := QuotientAddGroup.lift _
    ((weylVacuum D ζ n).toAddMonoidHom.comp (AddMonoidHom.mulLeft (contra D ζ a)))
    fun _ hb => weylVacuum_mul_eq_zero n hb _
  map_add' := map_add _
  map_smul' c y := by
    obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
    show weylVacuum D ζ n (contra D ζ a * (c • b)) = c • weylVacuum D ζ n (contra D ζ a * b)
    rw [mul_smul_comm, map_smul]

@[simp] lemma weylPolarisationAux_mk (a b : LusztigSpecialisation D ζ) :
    weylPolarisationAux n a (WeylModule.mk D ζ n b) =
      weylVacuum D ζ n (contra D ζ a * b) := rfl

lemma weylVacuum_contra_mul_eq_zero {a : LusztigSpecialisation D ζ} (ha : a ∈ weylIdeal D ζ n)
    (b : LusztigSpecialisation D ζ) : weylVacuum D ζ n (contra D ζ a * b) = 0 := by
  induction ha using Submodule.span_induction generalizing b with
  | mem a ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    have hb : b ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v, rfl⟩ := hb
      have hu' : (u : GenericQuantumGroup D) • highestWeightVector D n = 0 := by
        rw [← HighestWeightModule.mk_eq_smul, HighestWeightModule.mk_eq_zero hu]
      have hz : vacuumLaurent n (lusztigForm.contra D u * v) = 0 :=
        rationalLaurentHom_injective <| by
          rw [rationalLaurentHom_vacuumLaurent, map_zero, MulMemClass.coe_mul,
            lusztigForm.coe_contra, lusztigForm.vacuum_contra_mul, hu', LinearMap.map_zero₂]
      rw [contra_ofForm, ← map_mul, weylVacuum_ofForm, hz, map_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, contra_mul, mul_assoc]; exact hx _

variable (D ζ) in
/-- The polarisation of a Weyl module: the bilinear form with the values of the polarisation of
`V(λ)` at `q = ζ` on integral vectors. -/
def weylPolarisation : WeylModule D ζ n →ₗ[ℂ] WeylModule D ζ n →ₗ[ℂ] ℂ where
  toFun := QuotientAddGroup.lift _
    { toFun := weylPolarisationAux n
      map_zero' := LinearMap.ext fun y => by
        obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y; simp
      map_add' := fun a a' => LinearMap.ext fun y => by
        obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y; simp [add_mul] }
    fun a ha => LinearMap.ext fun y => by
      obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
      exact weylVacuum_contra_mul_eq_zero n ha b
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := WeylModule.mk_surjective x
    refine LinearMap.ext fun y => ?_
    obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
    show weylVacuum D ζ n (contra D ζ (c • a) * b) = c • weylVacuum D ζ n (contra D ζ a * b)
    rw [map_smul, smul_mul_assoc, map_smul]

lemma weylPolarisation_mk (a b : LusztigSpecialisation D ζ) :
    weylPolarisation D ζ n (WeylModule.mk D ζ n a) (WeylModule.mk D ζ n b) =
      weylVacuum D ζ n (contra D ζ a * b) := rfl

/-- On integral vectors the values are those of the polarisation, evaluated. -/
lemma weylPolarisation_ofForm_smul (u v : lusztigForm D) :
    weylPolarisation D ζ n (ofForm D ζ u • weylVector D ζ n) (ofForm D ζ v • weylVector D ζ n) =
      evalLaurent ζ (vacuumLaurent n (lusztigForm.contra D u * v)) := by
  rw [← WeylModule.mk_eq_smul, ← WeylModule.mk_eq_smul, weylPolarisation_mk, contra_ofForm,
    ← map_mul, weylVacuum_ofForm]

/-- The polarisation of a simple Weyl module is nondegenerate. -/
theorem eq_zero_of_weylPolarisation
    [IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n)]
    {x : WeylModule D ζ n} (hx : ∀ y, weylPolarisation D ζ n x y = 0) : x = 0 := by
  let rad : Submodule (LusztigSpecialisation D ζ) (WeylModule D ζ n) :=
    { carrier := {x | ∀ y, weylPolarisation D ζ n x y = 0}
      zero_mem' := fun y => by simp
      add_mem' := fun {a b} ha hb y => by simp [ha y, hb y]
      smul_mem' := fun a z hz y => by
        obtain ⟨c, rfl⟩ := WeylModule.mk_surjective z
        obtain ⟨b, rfl⟩ := WeylModule.mk_surjective y
        have h := hz (WeylModule.mk D ζ n (contra D ζ a * b))
        rw [weylPolarisation_mk, ← mul_assoc, ← contra_mul] at h
        rw [← map_smul, smul_eq_mul, weylPolarisation_mk]
        exact h }
  rcases eq_bot_or_eq_top rad with hb | ht
  · exact (Submodule.mem_bot (LusztigSpecialisation D ζ)).1 (hb ▸ (show x ∈ rad from hx))
  · have hv : weylVector D ζ n ∈ rad := ht ▸ Submodule.mem_top
    have h := hv (weylVector D ζ n)
    have h1 := weylPolarisation_ofForm_smul (D := D) (ζ := ζ) n 1 1
    rw [map_one, one_smul, h, lusztigForm.contra_one, one_mul] at h1
    have hvac : vacuumLaurent (D := D) n 1 = 1 := rationalLaurentHom_injective <| by
      rw [rationalLaurentHom_vacuumLaurent]; simp [lusztigForm.vacuum_apply]
    rw [hvac, map_one] at h1
    exact absurd h1 zero_ne_one

end LusztigSpecialisation

end Canon

end
