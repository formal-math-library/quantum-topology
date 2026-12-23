import Canon.Other.Proofs.Lemmas.QuantumGroup.BinomialElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Bijective
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.QuantumGroup.Bar
import Mathlib.Data.Complex.Basic

/-!
# The star of Lusztig's form

The `q`-antilinear antiautomorphism that exchanges `E i` and `F i` and inverts `K γ` fixes the
binomial elements and preserves Lusztig's form. On the unit circle of the parameter it becomes an
antilinear antiautomorphism of the specialisation. The coefficient of the highest weight vector of
`u v_λ` is conjugated by it, which makes contravariant forms on Weyl modules Hermitian.

## Main definitions

* `Canon.lusztigForm.star`: the antiautomorphism of the integral form.
* `Canon.LusztigSpecialisation.star`: its extension to the specialisation at `|ζ| = 1`.
-/

noncomputable section

open TensorProduct MulOpposite ComplexConjugate

namespace Canon

open QuantumGroup

variable {I : Type*} {D : CartanDatum I}

namespace QuantumGroup

variable {X : Type*} [AddCommGroup X] {R : RootDatum D X}

variable (R) in
/-- The antiautomorphism over `barQ` with `E i ↦ F i`, `F i ↦ E i` and `K γ ↦ K (-γ)`. -/
def starHom : QuantumGroup R qVar →+* (QuantumGroup R qVar)ᵐᵒᵖ :=
  ((revHom R qVar).comp (flipHom R qVar)).toRingHom.comp bar

@[simp] lemma starHom_E (i : I) : starHom R (E i) = op (F i : QuantumGroup R qVar) := by
  simp [starHom, revHom]

@[simp] lemma starHom_F (i : I) : starHom R (F i) = op (E i : QuantumGroup R qVar) := by
  simp [starHom, revHom]

@[simp] lemma starHom_K (γ : X) : starHom R (K γ) = op (K (-γ) : QuantumGroup R qVar) := by
  simp [starHom, revHom]

lemma starHom_algebraMap (c : RatFunc ℚ) :
    starHom R (algebraMap (RatFunc ℚ) (QuantumGroup R qVar) c) = algebraMap _ _ (barQ c) := by
  simp [starHom]

lemma unop_starHom_smul (c : RatFunc ℚ) (u : QuantumGroup R qVar) :
    (starHom R (c • u)).unop = barQ c • (starHom R u).unop := by
  rw [Algebra.smul_def, map_mul, starHom_algebraMap, unop_mul, algebraMap_apply, unop_op,
    ← Algebra.commutes, ← Algebra.smul_def]

lemma barQ_qFactorial_qi (i : I) (r : ℕ) :
    barQ (qFactorial (qVar ^ D.d i) r) = qFactorial (qVar ^ D.d i) r := by
  rw [show barQ _ = (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl, map_qFactorial,
    ← qFactorial_inv (qVar ^ D.d i)]
  congr 1
  ext
  simp [← inv_pow]

lemma starHom_dividedE (i : I) (r : ℕ) :
    starHom R (dividedE i r) = op (dividedF i r : QuantumGroup R qVar) := by
  apply unop_injective
  rw [dividedE, unop_starHom_smul, map_pow, starHom_E, map_inv₀, barQ_qFactorial_qi]
  simp [dividedF]

lemma starHom_dividedF (i : I) (r : ℕ) :
    starHom R (dividedF i r) = op (dividedE i r : QuantumGroup R qVar) := by
  apply unop_injective
  rw [dividedF, unop_starHom_smul, map_pow, starHom_F, map_inv₀, barQ_qFactorial_qi]
  simp [dividedE]

lemma barQ_qi_zpow (i : I) (a : ℤ) :
    barQ (((qVar ^ D.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (((qVar ^ D.d i) ^ (-a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [← zpow_natCast qVar (D.d i), ← zpow_mul, barQ_qVar_zpow, ← zpow_mul, mul_neg]

lemma unop_starHom_kFactor (i : I) (a : ℤ) :
    (starHom R (kFactor i a)).unop = -(kFactor i a : QuantumGroup R qVar) := by
  rw [kFactor, map_sub, unop_sub, unop_starHom_smul, unop_starHom_smul, barQ_qi_zpow,
    barQ_qi_zpow]
  simp [Ki_eq]

lemma unop_starHom_kBinom (i : I) (c : ℤ) : ∀ t : ℕ,
    (starHom R (kBinom i c t)).unop = (kBinom i c t : QuantumGroup R qVar)
  | 0 => by simp [kBinom]
  | t + 1 => by
    rw [kBinom_succ', map_mul, unop_mul, unop_starHom_smul, unop_starHom_kFactor,
      unop_starHom_kBinom i c t, map_inv₀, map_sub, barQ_qi_zpow, barQ_qi_zpow, neg_neg,
      smul_neg, ← neg_smul, neg_inv, neg_sub, smul_mul_assoc, mul_smul_comm,
      (commute_kFactor_kBinom i _ _ t).eq]

lemma starHom_starHom (u : QuantumGroup R qVar) :
    starHom R (starHom R u).unop = op u := by
  induction u using induction_generators with
  | algebraMap r => simp [starHom_algebraMap, algebraMap_apply]
  | E i => simp
  | F i => simp
  | K γ => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end QuantumGroup

/-- `q ↦ q⁻¹` on rational functions restricts to `LaurentPolynomial.invert`. -/
lemma barQ_rationalLaurentHom (c : LaurentPolynomial ℚ) :
    barQ (rationalLaurentHom c) = rationalLaurentHom (LaurentPolynomial.invert c) := by
  induction c using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T m a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      barQ_qVar_zpow, rationalLaurentHom, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T]
    rw [show (RatFunc.C : ℚ →+* RatFunc ℚ) a = (a : RatFunc ℚ) from eq_ratCast RatFunc.C a,
      map_ratCast]

namespace lusztigForm

lemma unop_starHom_mem {u : GenericQuantumGroup D} (hu : u ∈ lusztigForm D) :
    (starHom D.rootLattice u).unop ∈ lusztigForm D := by
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
    · rw [starHom_dividedE, unop_op]; exact dividedF_mem D i r
    · rw [starHom_dividedF, unop_op]; exact dividedE_mem D i r
    · rw [starHom_K, unop_op]; exact K_mem D _
  | algebraMap c =>
    rw [RingHom.algebraMap_toAlgebra', RingHom.comp_apply, starHom_algebraMap,
      barQ_rationalLaurentHom, algebraMap_apply, unop_op]
    exact Subalgebra.algebraMap_mem (lusztigForm D) (LaurentPolynomial.invert c)
  | add a b _ _ ha hb => rw [map_add, unop_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul, unop_mul]; exact mul_mem hb ha

variable (D) in
/-- The star of the integral form. -/
def star (u : lusztigForm D) : lusztigForm D :=
  ⟨(starHom D.rootLattice (u : GenericQuantumGroup D)).unop, unop_starHom_mem u.2⟩

lemma coe_star (u : lusztigForm D) :
    (star D u : GenericQuantumGroup D) = (starHom D.rootLattice (u : GenericQuantumGroup D)).unop :=
  rfl

@[simp] lemma star_star (u : lusztigForm D) : star D (star D u) = u :=
  Subtype.ext <| by rw [coe_star, coe_star, starHom_starHom, unop_op]

lemma star_mul (u v : lusztigForm D) : star D (u * v) = star D v * star D u :=
  Subtype.ext <| by simp [coe_star]

@[simp] lemma star_one : star D (1 : lusztigForm D) = 1 := Subtype.ext <| by simp [coe_star]

lemma star_add (u v : lusztigForm D) : star D (u + v) = star D u + star D v :=
  Subtype.ext <| by simp [coe_star]

lemma star_smul (c : LaurentPolynomial ℚ) (u : lusztigForm D) :
    star D (c • u) = LaurentPolynomial.invert c • star D u :=
  Subtype.ext <| by
    rw [coe_star, SetLike.val_smul, laurent_smul_def, unop_starHom_smul, barQ_rationalLaurentHom,
      SetLike.val_smul, laurent_smul_def, coe_star]

@[simp] lemma star_dividedE (i : I) (r : ℕ) : star D (dividedE D i r) = dividedF D i r :=
  Subtype.ext <| congrArg unop (starHom_dividedE i r)

@[simp] lemma star_dividedF (i : I) (r : ℕ) : star D (dividedF D i r) = dividedE D i r :=
  Subtype.ext <| congrArg unop (starHom_dividedF i r)

@[simp] lemma star_K (γ : I →₀ ℤ) : star D (K D γ) = K D (-γ) :=
  Subtype.ext <| congrArg unop (starHom_K γ)

@[simp] lemma star_kBinom (i : I) (c : ℤ) (t : ℕ) : star D (kBinom D i c t) = kBinom D i c t :=
  Subtype.ext <| unop_starHom_kBinom i c t

variable (n : I → ℕ)

/-- The coefficient of the highest weight vector in `u v_λ`. -/
def vacuum : GenericQuantumGroup D →ₗ[RatFunc ℚ] RatFunc ℚ :=
  negativeHalfCounit.toLinearMap.comp ((LinearMap.applyₗ (1 : NegativeHalf D)).comp
    (VermaModule.action D (fun l => (n l : ℤ))).toLinearMap)

lemma vacuum_apply (u : GenericQuantumGroup D) :
    vacuum n u = negativeHalfCounit (VermaModule.action D (fun l => (n l : ℤ)) u 1) := rfl

lemma vacuum_F_mul (i : I) (u : GenericQuantumGroup D) : vacuum n (QuantumGroup.F i * u) = 0 := by
  simp [vacuum_apply, VermaModule.opF, negativeHalfCounit]

lemma vacuum_mul_E (u : GenericQuantumGroup D) (i : I) : vacuum n (u * QuantumGroup.E i) = 0 := by
  simp [vacuum_apply, VermaModule.opE_one]

lemma vacuum_negWord_mul : ∀ (w : List I) (_ : w ≠ []) (u : GenericQuantumGroup D),
    vacuum n ((negWord D.rootLattice qVar w : GenericQuantumGroup D) * u) = 0
  | [], h, _ => absurd rfl h
  | i :: w, _, u => by
    simp only [negWord_cons, MulMemClass.coe_mul, negGen, mul_assoc]
    exact vacuum_F_mul n i _

lemma vacuum_mul_posWord : ∀ (v : List I) (_ : v ≠ []) (u : GenericQuantumGroup D),
    vacuum n (u * (posWord D.rootLattice qVar v : GenericQuantumGroup D)) = 0
  | [], h, _ => absurd rfl h
  | [i], _, u => by simpa [posGen] using vacuum_mul_E n u i
  | i :: j :: v, _, u => by
    rw [posWord_cons, MulMemClass.coe_mul, ← mul_assoc]
    exact vacuum_mul_posWord (j :: v) (by simp) _

/-- The star conjugates the coefficient of the highest weight vector. -/
lemma vacuum_starHom (u : GenericQuantumGroup D) :
    vacuum n (starHom D.rootLattice u).unop = barQ (vacuum n u) := by
  have hu : u ∈ Submodule.span (RatFunc ℚ)
      {x | ∃ w γ v, x = monomial D.rootLattice qVar w γ v} :=
    image_le_span (LinearMap.mem_range.2 (triangularMultiplication_surjective u))
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, γ, v, rfl⟩ := hx
    have hneg : ∀ v : List I, (starHom D.rootLattice
        (posWord D.rootLattice qVar v : GenericQuantumGroup D)).unop =
          (negWord D.rootLattice qVar v.reverse : GenericQuantumGroup D) := by
      intro v
      induction v with
      | nil => simp
      | cons i v ih =>
        simp only [posWord_cons, posGen, MulMemClass.coe_mul, map_mul, unop_mul, ih, starHom_E,
          unop_op, List.reverse_cons]
        induction v.reverse with
        | nil => simp [negGen]
        | cons j l ih => simp [mul_assoc, ih]
    have hpos : ∀ v : List I, (starHom D.rootLattice
        (negWord D.rootLattice qVar v : GenericQuantumGroup D)).unop =
          (posWord D.rootLattice qVar v.reverse : GenericQuantumGroup D) := by
      intro v
      induction v with
      | nil => simp
      | cons i v ih =>
        simp only [negWord_cons, negGen, MulMemClass.coe_mul, map_mul, unop_mul, ih, starHom_F,
          unop_op, List.reverse_cons]
        induction v.reverse with
        | nil => simp [posGen]
        | cons j l ih => simp [mul_assoc, ih]
    rw [monomial_eq, map_mul, map_mul, unop_mul, unop_mul, hneg, hpos, starHom_K, unop_op]
    by_cases hw : w = []
    · subst hw
      by_cases hv : v = []
      · subst hv
        simp [vacuum_apply, VermaModule.opK_one]
      · rw [vacuum_mul_posWord n v hv, map_zero, vacuum_negWord_mul n _ (by simpa using hv)]
    · rw [← mul_assoc, vacuum_mul_posWord n _ (List.reverse_ne_nil_iff.2 hw), mul_assoc,
        vacuum_negWord_mul n w hw, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha =>
    rw [unop_starHom_smul, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, map_mul]

end lusztigForm

namespace LusztigSpecialisation

variable {ζ : ℂˣ}

/-- On the unit circle evaluation turns `q ↦ q⁻¹` into complex conjugation. -/
lemma evalLaurent_invert (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) (c : LaurentPolynomial ℚ) :
    evalLaurent ζ (LaurentPolynomial.invert c) = conj (evalLaurent ζ c) := by
  induction c using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T m a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, evalLaurent,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Rat.coe_castHom, map_ratCast,
      Units.val_zpow_eq_zpow_val, map_zpow₀, hζ, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]

/-- The star of the specialisation at a parameter on the unit circle: antilinear, and the star
of the integral form on its image. -/
def star (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) :
    LusztigSpecialisation D ζ →+ LusztigSpecialisation D ζ :=
  letI := (evalLaurent ζ).toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun z =>
        { toFun := fun u => conj z • ofForm D ζ (lusztigForm.star D u)
          map_zero' := by simp [show lusztigForm.star D (0 : lusztigForm D) = 0 from
            Subtype.ext (by simp [lusztigForm.coe_star])]
          map_add' := fun u v => by rw [lusztigForm.star_add, map_add, smul_add] }
      map_zero' := by ext; simp
      map_add' := fun z z' => by ext; simp [map_add, add_smul] }
    fun c z u => by
      show conj (evalLaurent ζ c * z) • ofForm D ζ (lusztigForm.star D u) =
        conj z • ofForm D ζ (lusztigForm.star D (c • u))
      rw [lusztigForm.star_smul, ofForm_smul, evalLaurent_invert hζ, map_mul, smul_smul, mul_comm]

variable (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ))

@[simp] lemma star_ofForm (u : lusztigForm D) :
    star hζ (ofForm D ζ u) = ofForm D ζ (lusztigForm.star D u) := by
  show conj (1 : ℂ) • ofForm D ζ (lusztigForm.star D u) = _
  rw [map_one, one_smul]

lemma star_smul (c : ℂ) (x : LusztigSpecialisation D ζ) :
    star hζ (c • x) = conj c • star hζ x := by
  let := (evalLaurent ζ).toAlgebra
  induction x using TensorProduct.induction_on generalizing c with
  | zero =>
    show star hζ (c • (0 : LusztigSpecialisation D ζ)) = conj c • star hζ 0
    rw [smul_zero, map_zero, smul_zero]
  | tmul z u =>
    show conj (c * z) • ofForm D ζ (lusztigForm.star D u) =
      conj c • (conj z • ofForm D ζ (lusztigForm.star D u))
    rw [map_mul, smul_smul]
  | add a b ha hb =>
    let a' : LusztigSpecialisation D ζ := a
    let b' : LusztigSpecialisation D ζ := b
    show star hζ (c • (a' + b')) = conj c • star hζ (a' + b')
    rw [smul_add, map_add, ha, hb, map_add, smul_add]

lemma star_mul (x y : LusztigSpecialisation D ζ) : star hζ (x * y) = star hζ y * star hζ x := by
  have hx : x ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  have hy : y ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v, rfl⟩ := hb
      rw [← map_mul, star_ofForm, lusztigForm.star_mul, map_mul, star_ofForm, star_ofForm]
    | zero => simp
    | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb, add_mul]
    | smul c a _ ha => rw [mul_smul_comm, star_smul, ha, star_smul, smul_mul_assoc]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb, mul_add]
  | smul c a _ ha => rw [smul_mul_assoc, star_smul, ha, star_smul, mul_smul_comm]

@[simp] lemma star_star (x : LusztigSpecialisation D ζ) : star hζ (star hζ x) = x := by
  have hx : x ∈ Submodule.span ℂ (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha => obtain ⟨u, rfl⟩ := ha; simp
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => rw [star_smul, star_smul, ha, Complex.conj_conj]

@[simp] lemma star_one : star (D := D) hζ (1 : LusztigSpecialisation D ζ) = 1 := by
  rw [← map_one (ofForm D ζ), star_ofForm, lusztigForm.star_one]

end LusztigSpecialisation

end Canon

end
