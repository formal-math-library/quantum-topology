import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.IntegralColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation

/-!
# The generic quantum group on extensions of integral representations

Sending the variable to `T^d` embeds `ℚ(q)` in the fractions of `ℤ[T, T⁻¹]`, and through it the
quantum group over `ℚ(q)` acts on the extension of an integral representation. Lusztig's form over
`ℤ[q, q⁻¹]` preserves the representation, and elements of a degree shift the weights by it.

## Main definitions

* `Canon.RepQFd.genericAction`: the action of the quantum group over `ℚ(q)`.

## Main statements

* `Canon.RepQFd.exists_genericAction_eq`: the integer form preserves an integral representation.
* `Canon.RepQFd.genericAction_posHom_mem`, `Canon.RepQFd.genericAction_negHom_mem`
-/

open scoped TensorProduct LaurentPolynomial

noncomputable section

namespace Canon

universe v w

variable {I : Type w} {D : CartanDatum I}

/-- Relations of a quantum group at a parameter give those at its image under a map of fields. -/
theorem RootDatum.QuantumGroupRel.mapScalars {X : Type v} [AddCommGroup X] {R : RootDatum D X}
    {k k' : Type*} [Field k] [Field k'] (f : k →+* k') {q : kˣ} {q' : k'ˣ}
    (hq : f (q : k) = (q' : k')) {M : Type*} [Ring M] [Algebra k M] [Algebra k' M]
    (hf : ∀ (c : k) (x : M), c • x = f c • x) {e g : I → M} {κ : X → M} {a b : M}
    (h : R.QuantumGroupRel q e g κ a b) : R.QuantumGroupRel q' e g κ a b := by
  have hu : Units.map (f : k →* k') q = q' := Units.ext hq
  have hz : ∀ n : ℤ, f ((q ^ n : kˣ) : k) = ((q' ^ n : k'ˣ) : k') := fun n => by
    rw [← hu, ← map_zpow]
    rfl
  have hn : ∀ n : ℕ, f ((q ^ n : kˣ) : k) = ((q' ^ n : k'ˣ) : k') := fun n => by
    simpa using hz n
  have hserre : ∀ (x : I → M) i j, D.quantumSerre q x i j = D.quantumSerre q' x i j := fun x i j =>
    Finset.sum_congr rfl fun s _ => by
      rw [hf, map_mul, map_pow, map_neg, map_one, map_qBinom, map_pow, hu]
  cases h with
  | K_zero => exact .K_zero
  | K_add γ δ => exact .K_add γ δ
  | K_mul_E γ i => rw [hf, hz]; exact .K_mul_E γ i
  | K_mul_F γ i => rw [hf, hz]; exact .K_mul_F γ i
  | E_mul_F_self i =>
    rw [hf, map_inv₀, map_sub, Units.val_inv_eq_inv_val (q ^ D.d i), map_inv₀, hn,
      ← Units.val_inv_eq_inv_val]
    exact .E_mul_F_self i
  | E_mul_F_ne i j h => exact .E_mul_F_ne i j h
  | serre_E i j h => rw [hserre]; exact .serre_E i j h
  | serre_F i j h => rw [hserre]; exact .serre_F i j h

namespace RepQFd

open WeightRepresentation
open RootDatum.TriangularModel RootDatum.TriangularModel.Pos
open NegativeHalf (qVar_pow_ne_one)

variable {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}

/-- The variable `T^d` in the field of fractions of `ℤ[T, T⁻¹]`. -/
abbrev extensionParameter (d : ℕ) : (FractionRing ℤ[T;T⁻¹])ˣ :=
  baseParameter (FractionRing ℤ[T;T⁻¹]) (rootVariable ^ d : ℤ[T;T⁻¹]ˣ)

/-- `T^d` satisfies no polynomial over `ℚ`. -/
theorem evalLaurent_extensionParameter_injective (hd : 0 < d) :
    Function.Injective (evalLaurent (extensionParameter d)) := by
  let g : ℤ[T;T⁻¹] →+* RatFunc ℚ := LaurentPolynomial.eval₂ (Int.castRingHom _) qVar
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨n, p, hp⟩ := f.exists_T_pow
    have h0 : g p.toLaurent = 0 := by rw [hp, map_mul, hf, zero_mul]
    have e : g.comp Polynomial.toLaurent = (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by
        simp [g, RatFunc.algebraMap_X])
    rw [← RingHom.comp_apply, e, RingHom.comp_apply, FaithfulSMul.algebraMap_eq_zero_iff,
      Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff Int.cast_injective] at h0
    rw [h0, map_zero] at hp
    exact ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero).1 hp.symm
  let G : FractionRing ℤ[T;T⁻¹] →+* RatFunc ℚ := IsFractionRing.lift hg
  have e : ∀ f, G (evalLaurent (extensionParameter d) f) = evalLaurent (qVar ^ d) f := fun f => by
    have hu : Units.map (G : FractionRing ℤ[T;T⁻¹] →* RatFunc ℚ) (extensionParameter d) =
        qVar ^ d := Units.ext (by
      change G (algebraMap ℤ[T;T⁻¹] _ ((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = _
      rw [IsFractionRing.lift_algebraMap, Units.val_pow_eq_pow_val, map_pow,
        Units.val_pow_eq_pow_val, rootVariable, IsUnit.unit_spec]
      simp [g])
    induction f using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T n a =>
      simp only [map_mul, evalLaurent, LaurentPolynomial.eval₂_C, Rat.coe_castHom, map_ratCast,
        LaurentPolynomial.eval₂_T, ← hu]
      congr 1
      exact congrArg Units.val (map_zpow (Units.map (G : FractionRing ℤ[T;T⁻¹] →* RatFunc ℚ))
        (extensionParameter d) n)
  exact Function.Injective.of_comp (f := G) (by
    rw [show G ∘ evalLaurent (extensionParameter d) = evalLaurent (qVar ^ d) from funext e]
    exact evalLaurent_qVar_pow_injective hd)

/-- The map of `ℚ(q)` to the fractions of `ℤ[T, T⁻¹]` with `q ↦ T^d`. -/
def genericRatHom (hd : 0 < d) : RatFunc ℚ →+* FractionRing ℤ[T;T⁻¹] :=
  ratHom (evalLaurent_extensionParameter_injective hd)

variable (hd : 0 < d) (V : RepQFd R d)

/-- The endomorphisms of an extension as an algebra over `ℚ(q)`. -/
@[reducible]
def genericAlgebra : Algebra (RatFunc ℚ) (Module.End (FractionRing ℤ[T;T⁻¹]) (extension V).space) :=
  ((algebraMap (FractionRing ℤ[T;T⁻¹]) _).comp (genericRatHom hd)).toAlgebra'
    fun _ x => Algebra.commutes _ x

/-- A scalar of `ℚ(q)` acts by its image. -/
theorem genericAlgebra_smul (c : RatFunc ℚ)
    (x : Module.End (FractionRing ℤ[T;T⁻¹]) (extension V).space) :
    letI := genericAlgebra hd V
    c • x = genericRatHom hd c • x :=
  letI := genericAlgebra hd V
  (Algebra.smul_def c x).trans (Algebra.smul_def (genericRatHom hd c) x).symm

/-- The action of the quantum group over `ℚ(q)` on the extension of a representation. -/
def genericAction :
    GenericQuantumGroup D →+* Module.End (FractionRing ℤ[T;T⁻¹]) (extension V).space :=
  letI := genericAlgebra hd V
  (QuantumGroup.lift (extension V).E (extension V).F (extension V).toWeightLattice.KOp
    fun _ _ h => (extension V).toWeightLattice.quantumGroupRel
      (extension_parameter_pow_ne_one hd)
      (h.mapScalars (genericRatHom hd) (ratHom_qVar _) (genericAlgebra_smul hd V))).toRingHom

/-- The action of `E i`. -/
theorem genericAction_E (i : I) :
    genericAction hd V (QuantumGroup.E i) = (extension V).E i :=
  letI := genericAlgebra hd V
  QuantumGroup.lift_E _ _ _ _ i

/-- The action of `F i`. -/
theorem genericAction_F (i : I) :
    genericAction hd V (QuantumGroup.F i) = (extension V).F i :=
  letI := genericAlgebra hd V
  QuantumGroup.lift_F _ _ _ _ i

/-- The action of `K γ`. -/
theorem genericAction_K (γ : I →₀ ℤ) :
    genericAction hd V (QuantumGroup.K γ) = (extension V).toWeightLattice.KOp γ :=
  letI := genericAlgebra hd V
  QuantumGroup.lift_K _ _ _ _ γ

/-- The action is semilinear. -/
theorem genericAction_smul (c : RatFunc ℚ) (x : GenericQuantumGroup D) :
    genericAction hd V (c • x) = genericRatHom hd c • genericAction hd V x := by
  let := genericAlgebra hd V
  rw [← genericAlgebra_smul]
  exact map_smul (QuantumGroup.lift _ _ _ _ : GenericQuantumGroup D →ₐ[RatFunc ℚ] _) c x

/-- The image of the quantum factorial. -/
theorem genericRatHom_qFactorial (e n : ℕ) :
    genericRatHom hd (qFactorial (qVar ^ e : (RatFunc ℚ)ˣ) n) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (qFactorial ((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ e) n) := by
  rw [genericRatHom, map_qFactorial_qVar, map_qFactorial _ (algebraMap ℤ[T;T⁻¹] _), map_pow]

/-- A divided power of an operator that has them acts on the representation. -/
theorem exists_genericAction_divided {u : GenericQuantumGroup D}
    {T : Module.End ℤ[T;T⁻¹] V.obj.space}
    (hu : genericAction hd V u = T.baseChange (FractionRing ℤ[T;T⁻¹])) (i : I) (n : ℕ)
    (hT : ∃ a, T ^ n = qFactorial ((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ D.d i) n • a) :
    ∃ a : Module.End ℤ[T;T⁻¹] V.obj.space, ∀ v,
      genericAction hd V ((qFactorial (qVar ^ D.d i : (RatFunc ℚ)ˣ) n)⁻¹ • u ^ n) (1 ⊗ₜ v) =
        1 ⊗ₜ a v := by
  obtain ⟨a, ha⟩ := hT
  refine ⟨a, fun v => ?_⟩
  rw [genericAction_smul, map_pow, hu, ← LinearMap.baseChange_pow, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, ha, LinearMap.smul_apply, map_inv₀, genericRatHom_qFactorial,
    TensorProduct.tmul_smul, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (qFactorial _ n),
    smul_smul, inv_mul_cancel₀, one_smul]
  rw [← genericRatHom_qFactorial hd, map_ne_zero]
  exact QuantumGroup.qFactorial_qi_ne_zero qVar_pow_ne_one i n

/-- The operator of `K γ` comes from the representation. -/
theorem exists_genericAction_K (γ : I →₀ ℤ) :
    ∃ a : Module.End ℤ[T;T⁻¹] V.obj.space, ∀ v,
      genericAction hd V (QuantumGroup.K γ) (1 ⊗ₜ v) = 1 ⊗ₜ a v := by
  refine ⟨V.obj.weightScalar fun μ => (((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^
    D.weightPairing (corootValues R μ) γ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]), fun v => ?_⟩
  rw [genericAction_K]
  refine LinearMap.congr_fun (f := ((extension V).toWeightLattice.KOp γ).restrictScalars
      ℤ[T;T⁻¹] ∘ₗ TensorProduct.mk ℤ[T;T⁻¹] _ V.obj.space 1)
    (g := TensorProduct.mk ℤ[T;T⁻¹] _ V.obj.space 1 ∘ₗ V.obj.weightScalar _)
    (V.obj.ext_weight fun μ u hu => ?_) v
  have h := (extension V).toWeightLattice.KOp_apply γ ((extension V).weightSpace_le_corootSpace μ
    (V.obj.tmul_mem_baseChangeWeightSpace _ 1 hu))
  rw [← map_zpow, Units.coe_map] at h
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, TensorProduct.mk_apply,
    V.obj.weightScalar_apply _ hu, TensorProduct.tmul_smul]
  exact h.trans (algebraMap_smul (FractionRing ℤ[T;T⁻¹]) _ _)

/-- The powers of the variable come from the representation. -/
theorem exists_genericAction_scalar (z : ℤ) :
    ∃ a : Module.End ℤ[T;T⁻¹] V.obj.space, ∀ v, genericAction hd V
      (((qVar ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (1 : GenericQuantumGroup D)) (1 ⊗ₜ v) =
        1 ⊗ₜ a v := by
  refine ⟨(((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • 1, fun v => ?_⟩
  rw [genericAction_smul, map_one, genericRatHom, map_qVar_zpow, ← map_zpow, Units.coe_map,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
    TensorProduct.tmul_smul]
  exact algebraMap_smul (FractionRing ℤ[T;T⁻¹]) _ _

/-- Lusztig's form over `ℤ[q, q⁻¹]` preserves an integral representation. -/
theorem exists_genericAction_eq {x : GenericQuantumGroup D} (hx : x ∈ integerForm D) :
    ∃ a : Module.End ℤ[T;T⁻¹] V.obj.space, ∀ v, genericAction hd V x (1 ⊗ₜ v) = 1 ⊗ₜ a v := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨z, rfl⟩
    · exact exists_genericAction_divided hd V (genericAction_E hd V i) i n ((V.property i).1 n)
    · exact exists_genericAction_divided hd V (genericAction_F hd V i) i n ((V.property i).2 n)
    · exact exists_genericAction_K hd V γ
    · exact exists_genericAction_scalar hd V z
  | zero => exact ⟨0, fun v => by simp⟩
  | one => exact ⟨1, fun v => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', fun v => by
      rw [map_add, LinearMap.add_apply, ha, hb, LinearMap.add_apply, TensorProduct.tmul_add]⟩
  | neg a _ ha =>
    obtain ⟨a', ha⟩ := ha
    exact ⟨-a', fun v => by
      rw [map_neg, LinearMap.neg_apply, ha, LinearMap.neg_apply, TensorProduct.tmul_neg]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' * b', fun v => by
      rw [map_mul, Module.End.mul_apply, hb, ha, Module.End.mul_apply]⟩

open QuantumGroup in
/-- A positive element of a degree raises the weights by it. -/
theorem genericAction_posHom_mem {β : I →₀ ℤ} {y : Pos D qVar}
    (hy : y ∈ Pos.degreePart D qVar β) {μ : X}
    {x : (extension V).space} (hx : x ∈ (extension V).weightSpace μ) :
    genericAction hd V (posHom D qVar y) x ∈ (extension V).weightSpace (μ + R.rootHom β) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    induction w with
    | nil => simpa using hx
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, posHom_theta, genericAction_E,
        Module.End.mul_apply, wordDegree_cons, map_add, RootDatum.rootHom_single, one_smul,
        add_left_comm, add_comm (R.root i)]
      exact (extension V).E_mem i _ _ ih
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul, genericAction_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ ha

open QuantumGroup in
/-- A negative element of a degree lowers the weights by it. -/
theorem genericAction_negHom_mem {β : I →₀ ℤ} {y : Pos D qVar}
    (hy : y ∈ Pos.degreePart D qVar β) {μ : X}
    {x : (extension V).space} (hx : x ∈ (extension V).weightSpace μ) :
    genericAction hd V (negHom D qVar y) x ∈ (extension V).weightSpace (μ - R.rootHom β) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    induction w with
    | nil => simpa using hx
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, negHom_theta, genericAction_F,
        Module.End.mul_apply, wordDegree_cons, map_add, RootDatum.rootHom_single, one_smul,
        sub_add_eq_sub_sub_swap]
      exact (extension V).F_mem i _ _ ih
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul, genericAction_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ ha

open QuantumGroup in
/-- A positive element of non-zero degree kills what every `E i` kills. -/
theorem genericAction_posHom_eq_zero {β : I →₀ ℤ} (hβ : β ≠ 0) {y : Pos D qVar}
    (hy : y ∈ Pos.degreePart D qVar β) {x : (extension V).space}
    (hx : ∀ i, (extension V).E i x = 0) : genericAction hd V (posHom D qVar y) x = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
    · exact absurd wordDegree_nil hβ
    · rw [List.concat_eq_append, List.map_append, List.prod_append, map_mul, map_mul,
        List.map_singleton, List.prod_singleton, posHom_theta, genericAction_E,
        Module.End.mul_apply, hx i, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, genericAction_smul, LinearMap.smul_apply, ha, smul_zero]

open QuantumGroup in
/-- A negative element of non-zero degree kills what every `F i` kills. -/
theorem genericAction_negHom_eq_zero {β : I →₀ ℤ} (hβ : β ≠ 0) {y : Pos D qVar}
    (hy : y ∈ Pos.degreePart D qVar β) {x : (extension V).space}
    (hx : ∀ i, (extension V).F i x = 0) : genericAction hd V (negHom D qVar y) x = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
    · exact absurd wordDegree_nil hβ
    · rw [List.concat_eq_append, List.map_append, List.prod_append, map_mul, map_mul,
        List.map_singleton, List.prod_singleton, negHom_theta, genericAction_F,
        Module.End.mul_apply, hx i, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, genericAction_smul, LinearMap.smul_apply, ha, smul_zero]

end RepQFd

end Canon

end
