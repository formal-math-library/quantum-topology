/-
Tests of the braiding of the Drinfeld category of a Lie bialgebra.
-/
import Canon.Published.LieBialgebra.Braiding
import Canon.Published.LieBialgebra.Constraints.Sanity
import Canon.Published.LieBialgebra.DrinfeldCategory.Sanity
import Canon.Published.LieBialgebra.TensorProduct.Sanity

/-!
# Tests of the braiding of the Drinfeld category

* The braiding is natural in both variables, and with the associativity constraint of a Drinfeld
  associator it satisfies the hexagon identity.
* For the lines over the affine Lie algebra the braiding applied twice is the multiplication by
  `exp(2 ℏ c d)`, so the category is not symmetric.
-/

noncomputable section

namespace Published.LieBialgebra.BraidingSanity

open CategoryTheory DrinfeldYetterModule FormalHom TensorProduct

universe v

section Intertwiners

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A linear map that commutes with two pairs of operators commutes with the values of a series in
two variables on these pairs. -/
theorem const_comp_eval (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) {p : V →ₗ[R] W}
    {a a' : Module.End R V} {b b' : Module.End R W} (h : p ∘ₗ a = b ∘ₗ p) (h' : p ∘ₗ a' = b' ∘ₗ p) :
    comp (const p) (ofSeries (Associator.eval Φ a a')) =
      comp (ofSeries (Associator.eval Φ b b')) (const p) := by
  have key (q : FreeAlgebra R (Fin 2)) :
      p ∘ₗ FreeAlgebra.lift R ![a, a'] q = FreeAlgebra.lift R ![b, b'] q ∘ₗ p := by
    induction q using FreeAlgebra.induction with
    | grade0 r =>
      ext v
      simp [Module.algebraMap_end_apply]
    | grade1 i => fin_cases i <;> simpa
    | mul x y hx hy =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
        hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
    | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  rw [const_comp, comp_const]
  exact funext fun n => by
    rw [ofSeries_apply, ofSeries_apply, Associator.coeff_eval, Associator.coeff_eval, key]

/-- A series of linear maps that commutes with two operators commutes with their exponentials. -/
theorem halfExp_comp [Algebra ℚ R] {f : ℕ → (V →ₗ[R] W)} {a : Module.End R V} {b : Module.End R W}
    (h : ∀ n, b ∘ₗ f n = f n ∘ₗ a) : comp (ofSeries (PowerSeries.halfExp R b)) f =
      comp f (ofSeries (PowerSeries.halfExp R a)) := by
  have key (n m : ℕ) : (b ^ n : Module.End R W) ∘ₗ f m = f m ∘ₗ (a ^ n : Module.End R V) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
  funext n
  rw [FormalHom.comp_apply, FormalHom.comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ofSeries_apply, ofSeries_apply, PowerSeries.coeff_halfExp, PowerSeries.coeff_halfExp,
    LinearMap.smul_comp, LinearMap.comp_smul]
  exact congrArg _ (key _ _)

/-- A linear map that commutes with two operators commutes with their exponentials. -/
theorem const_comp_halfExp [Algebra ℚ R] {p : V →ₗ[R] W} {a : Module.End R V} {b : Module.End R W}
    (h : p ∘ₗ a = b ∘ₗ p) : comp (const p) (ofSeries (PowerSeries.halfExp R a)) =
      comp (ofSeries (PowerSeries.halfExp R b)) (const p) :=
  (halfExp_comp fun n => by cases n <;> simp [h]).symm

variable (V) in
/-- The exponential of an operator on the second factor. -/
theorem lTensor_halfExp [Algebra ℚ R] (a : Module.End R W) :
    lTensor V (ofSeries (PowerSeries.halfExp R a)) =
      ofSeries (PowerSeries.halfExp R (a.lTensor V : Module.End R (V ⊗[R] W))) := by
  rw [lTensor_ofSeries, PowerSeries.mapAlgHom_apply]
  exact congrArg ofSeries (PowerSeries.map_halfExp R (Module.End.lTensorAlgHom R W V) a)

variable (W) in
/-- The exponential of an operator on the first factor. -/
theorem rTensor_halfExp [Algebra ℚ R] (a : Module.End R V) :
    rTensor W (ofSeries (PowerSeries.halfExp R a)) =
      ofSeries (PowerSeries.halfExp R (a.rTensor W : Module.End R (V ⊗[R] W))) := by
  rw [rTensor_ofSeries, PowerSeries.mapAlgHom_apply]
  exact congrArg ofSeries (PowerSeries.map_halfExp R (Module.End.rTensorAlgHom R V W) a)

end Intertwiners

section Hexagon

variable {R L U V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [LieRingModule L U] [LieModule R L U]
  [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] {B : LieBialgebra R L}
  (K : DrinfeldYetterModule B U) (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)

/-- The operator `Ω₁₃` on a tensor product `U ⊗ (V ⊗ W)`. -/
def casimirOneThree (V : Type*) [AddCommGroup V] [Module R V] : Module.End R (U ⊗[R] (V ⊗[R] W)) :=
  (LinearEquiv.lTensor U (TensorProduct.comm R W V)).conj (casimirOneTwo K N V)

omit [LieRingModule L V] [LieModule R L V] in
theorem casimirOneThree_tmul (u : U) (v : V) (w : W) : casimirOneThree K N V (u ⊗ₜ (v ⊗ₜ w)) =
    (TensorProduct.comm R W V).toLinearMap.lTensor U
      (TensorProduct.assoc R U W V (K.casimir N (u ⊗ₜ w) ⊗ₜ v)) :=
  rfl

theorem casimir_tensor :
    K.casimir (M.tensor N) = casimirOneTwo K M W + casimirOneThree K N V := by
  refine TensorProduct.ext_threefold' fun u v w => ?_
  have h₁ (s : L ⊗[R] U) : actSecond U (v ⊗ₜ w) s =
      TensorProduct.assoc R U V W (actSecond U v s ⊗ₜ w) +
        (TensorProduct.comm R W V).toLinearMap.lTensor U
          (TensorProduct.assoc R U W V (actSecond U w s ⊗ₜ v)) := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]; abel
    | tmul x u =>
      simp [actSecond_tmul, TensorProduct.LieModule.lie_tmul_right, tmul_add]
  have h₂ (s : L ⊗[R] V) : actFirst (V ⊗[R] W) u (TensorProduct.assoc R L V W (s ⊗ₜ w)) =
      TensorProduct.assoc R U V W (actFirst V u s ⊗ₜ w) := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
    | tmul x v => simp [actFirst_tmul]
  have h₃ (s : L ⊗[R] W) : actFirst (V ⊗[R] W) u (TensorProduct.leftComm R V L W (v ⊗ₜ s)) =
      (TensorProduct.comm R W V).toLinearMap.lTensor U
        (TensorProduct.assoc R U W V (actFirst W u s ⊗ₜ v)) := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, tmul_add, ha, hb]
    | tmul x w => simp [actFirst_tmul]
  rw [LinearMap.add_apply, ConstraintsSanity.casimirOneTwo_tmul, casimirOneThree_tmul, casimir_tmul,
    casimir_tmul, casimir_tmul, TensorSanity.tensor_coaction_tmul]
  simp only [map_add, add_tmul, h₁, h₂, h₃]
  abel

theorem casimir_tensor' : (TensorProduct.assoc R U V W).conj ((K.tensor M).casimir N) =
    casimirOneThree K N V + casimirTwoThree M N U := by
  refine TensorProduct.ext_threefold' fun u v w => ?_
  have h₁ (s : L ⊗[R] U) : TensorProduct.assoc R U V W
      (actSecond (U ⊗[R] V) w (TensorProduct.assoc R L U V (s ⊗ₜ v))) =
        (TensorProduct.comm R W V).toLinearMap.lTensor U
          (TensorProduct.assoc R U W V (actSecond U w s ⊗ₜ v)) := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
    | tmul x u => simp [actSecond_tmul]
  have h₂ (s : L ⊗[R] V) : TensorProduct.assoc R U V W
      (actSecond (U ⊗[R] V) w (TensorProduct.leftComm R U L V (u ⊗ₜ s))) =
        u ⊗ₜ actSecond V w s := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
    | tmul x v => simp [actSecond_tmul]
  have h₃ (s : L ⊗[R] W) : TensorProduct.assoc R U V W (actFirst W (u ⊗ₜ v) s) =
      (TensorProduct.comm R W V).toLinearMap.lTensor U
        (TensorProduct.assoc R U W V (actFirst W u s ⊗ₜ v)) + u ⊗ₜ actFirst W v s := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, tmul_add, ha, hb]; abel
    | tmul x w => simp [actFirst_tmul, TensorProduct.LieModule.lie_tmul_right, add_tmul]
  have h : (TensorProduct.assoc R U V W).conj ((K.tensor M).casimir N) (u ⊗ₜ (v ⊗ₜ w)) =
    TensorProduct.assoc R U V W ((K.tensor M).casimir N ((u ⊗ₜ v) ⊗ₜ w)) := rfl
  rw [h, LinearMap.add_apply, ConstraintsSanity.casimirTwoThree_tmul, casimirOneThree_tmul,
    casimir_tmul, casimir_tmul, casimir_tmul, TensorSanity.tensor_coaction_tmul]
  simp only [map_add, add_tmul, tmul_add, h₁, h₂, h₃]
  abel

theorem commute_twoThree : Commute (casimirTwoThree M N U) (K.casimir (M.tensor N)) :=
  LinearMap.ext fun t => Sanity.casimir_map (IsHom.id K) (isHom_casimir M N) t

theorem commute_oneTwo : Commute (casimirOneTwo K M W)
    ((TensorProduct.assoc R U V W).conj ((K.tensor M).casimir N)) := by
  have h : Commute ((K.casimir M).rTensor W : Module.End R ((U ⊗[R] V) ⊗[R] W))
      ((K.tensor M).casimir N) :=
    LinearMap.ext fun t => Sanity.casimir_map (isHom_casimir K M) (IsHom.id N) t
  exact h.map ((TensorProduct.assoc R U V W).conjAlgEquiv R)

section

variable {R : Type*} [Ring R] {a b c : R}

theorem commute_sum (h₁ : Commute b (a + c)) (h₂ : Commute a (c + b)) :
    Commute (a + b + c) a ∧ Commute (a + b + c) b ∧ Commute (a + b + c) c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_assoc, add_comm b c]
    exact ((Commute.refl a).add_right h₂).symm
  · rw [add_comm a b, add_assoc]
    exact ((Commute.refl b).add_right h₁).symm
  · have e₁ := h₁.eq
    have e₂ := h₂.eq
    change (a + b + c) * c = c * (a + b + c)
    linear_combination (norm := noncomm_ring) e₁ + e₂

end

/-- The cyclic permutation of three factors. -/
def cycle (U V W : Type*) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] : U ⊗[R] (V ⊗[R] W) →ₗ[R] V ⊗[R] (W ⊗[R] U) :=
  (TensorProduct.assoc R V W U).toLinearMap ∘ₗ (TensorProduct.comm R U (V ⊗[R] W)).toLinearMap

omit [LieRingModule L U] [LieModule R L U] in
theorem cycle_comp_twoThree :
    cycle U V W ∘ₗ casimirTwoThree M N U = casimirOneTwo M N U ∘ₗ cycle U V W :=
  TensorProduct.ext_threefold' fun _ _ _ => rfl

omit [LieRingModule L V] [LieModule R L V] in
theorem cycle_comp_oneThree :
    cycle U V W ∘ₗ casimirOneThree K N V = casimirTwoThree N K V ∘ₗ cycle U V W := by
  refine TensorProduct.ext_threefold' fun u v w => ?_
  have h (s : U ⊗[R] W) : cycle U V W ((TensorProduct.comm R W V).toLinearMap.lTensor U
      (TensorProduct.assoc R U W V (s ⊗ₜ v))) = v ⊗ₜ TensorProduct.comm R U W s := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, tmul_add, ha, hb]
    | tmul u w => simp [cycle]
  rw [LinearMap.comp_apply, casimirOneThree_tmul, h, Sanity.comm_casimir]
  rfl

omit [LieRingModule L V] [LieModule R L V] in
theorem leftComm_comp_oneThree : (TensorProduct.leftComm R U V W).toLinearMap ∘ₗ
    casimirOneThree K N V = casimirTwoThree K N V ∘ₗ
      (TensorProduct.leftComm R U V W).toLinearMap := by
  refine TensorProduct.ext_threefold' fun u v w => ?_
  have h (s : U ⊗[R] W) : TensorProduct.leftComm R U V W
      ((TensorProduct.comm R W V).toLinearMap.lTensor U
        (TensorProduct.assoc R U W V (s ⊗ₜ v))) = v ⊗ₜ s := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, tmul_add, ha, hb]
    | tmul u w => simp
  rw [LinearMap.comp_apply, casimirOneThree_tmul, LinearEquiv.coe_coe, h]
  simp [casimirTwoThree]

omit [LieRingModule L W] [LieModule R L W] in
theorem leftComm_comp_oneTwo : (TensorProduct.leftComm R U V W).toLinearMap ∘ₗ
    casimirOneTwo K M W = casimirOneTwo M K W ∘ₗ
      (TensorProduct.leftComm R U V W).toLinearMap := by
  refine TensorProduct.ext_threefold' fun u v w => ?_
  have h (s : U ⊗[R] V) : TensorProduct.leftComm R U V W (TensorProduct.assoc R U V W (s ⊗ₜ w)) =
      TensorProduct.assoc R V U W (TensorProduct.comm R U V s ⊗ₜ w) := by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
    | tmul u v => simp
  rw [LinearMap.comp_apply, ConstraintsSanity.casimirOneTwo_tmul, LinearEquiv.coe_coe, h,
    Sanity.comm_casimir, LinearMap.comp_apply, LinearEquiv.coe_coe, leftComm_tmul,
    ConstraintsSanity.casimirOneTwo_tmul, comm_tmul]

/-- The hexagon identity. -/
theorem hexagon [Algebra ℚ R] {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) :
    comp (assocHom Φ M N K) (comp (braidHom K (M.tensor N)) (assocHom Φ K M N)) =
      comp (lTensor V (braidHom K N)) (comp (assocHom Φ M K N) (rTensor W (braidHom K M))) := by
  obtain ⟨h₁, h₂, h₃⟩ := commute_sum (casimir_tensor K M N ▸ commute_twoThree K M N)
    (casimir_tensor' K M N ▸ commute_oneTwo K M N)
  have h := congrArg ofSeries (hΦ.eval_hexagon _ _ _ h₁ h₂ h₃)
  simp only [ofSeries_mul] at h
  have hl : comp (assocHom Φ M N K) (comp (braidHom K (M.tensor N)) (assocHom Φ K M N)) =
      comp (const (cycle U V W)) (comp (comp (comp (ofSeries (Associator.eval Φ
        (casimirTwoThree M N U) (casimirOneThree K N V))) (ofSeries (PowerSeries.halfExp R
          (casimirOneTwo K M W + casimirOneThree K N V)))) (ofSeries (Associator.eval Φ
            (casimirOneTwo K M W) (casimirTwoThree M N U))))
              (const (TensorProduct.assoc R U V W).toLinearMap)) := by
    simp only [← FormalHom.comp_assoc]
    rw [const_comp_eval Φ (cycle_comp_twoThree M N) (cycle_comp_oneThree K N), cycle,
      ← const_comp_const, ← casimir_tensor]
    simp only [assocHom, associatorSeries, braidHom, FormalHom.comp_assoc]
  have hr : comp (lTensor V (braidHom K N)) (comp (assocHom Φ M K N) (rTensor W (braidHom K M))) =
      comp (const (cycle U V W)) (comp (comp (comp (ofSeries (PowerSeries.halfExp R
        (casimirOneThree K N V))) (ofSeries (Associator.eval Φ (casimirOneTwo K M W)
          (casimirOneThree K N V)))) (ofSeries (PowerSeries.halfExp R (casimirOneTwo K M W))))
            (const (TensorProduct.assoc R U V W).toLinearMap)) := by
    have e : cycle U V W = (TensorProduct.comm R U W).toLinearMap.lTensor V ∘ₗ
        (TensorProduct.leftComm R U V W).toLinearMap :=
      TensorProduct.ext_threefold' fun u v w => by simp [cycle]
    have e' : (TensorProduct.leftComm R U V W).toLinearMap ∘ₗ
        (TensorProduct.assoc R U V W).toLinearMap = (TensorProduct.assoc R V U W).toLinearMap ∘ₗ
          (TensorProduct.comm R U V).toLinearMap.rTensor W :=
      TensorProduct.ext_threefold fun u v w => by simp
    have h₄ : (TensorProduct.assoc R U V W).toLinearMap ∘ₗ (K.casimir M).rTensor W =
        casimirOneTwo K M W ∘ₗ (TensorProduct.assoc R U V W).toLinearMap :=
      TensorProduct.ext_threefold fun u v w => rfl
    rw [e, ← const_comp_const]
    simp only [FormalHom.comp_assoc]
    let q : ℕ → (U ⊗[R] (V ⊗[R] W) →ₗ[R] V ⊗[R] (U ⊗[R] W)) :=
      const (TensorProduct.leftComm R U V W).toLinearMap
    rw [← const_comp_halfExp h₄, ← FormalHom.comp_assoc q (ofSeries _),
      const_comp_halfExp (leftComm_comp_oneThree K N), FormalHom.comp_assoc,
      ← FormalHom.comp_assoc q (ofSeries _),
      const_comp_eval Φ (leftComm_comp_oneTwo K M) (leftComm_comp_oneThree K N),
      FormalHom.comp_assoc, ← FormalHom.comp_assoc q (const _), const_comp_const, e',
      ← const_comp_const]
    simp only [assocHom, associatorSeries, braidHom, lTensor_comp, rTensor_comp, lTensor_const,
      rTensor_const, lTensor_halfExp, rTensor_halfExp, FormalHom.comp_assoc]
    rfl
  rw [hl, hr, h]

variable [Algebra ℚ R]

theorem braidHom_zero : braidHom M N 0 = (TensorProduct.comm R V W).toLinearMap := by
  rw [braidHom, const_comp]
  refine LinearMap.ext fun t => ?_
  rw [LinearMap.comp_apply, ofSeries_apply, PowerSeries.coeff_halfExp]
  simp

theorem braidHom_one (t : V ⊗[R] W) : braidHom M N 1 t =
    algebraMap ℚ R 2⁻¹ • TensorProduct.comm R V W (M.casimir N t) := by
  rw [braidHom, const_comp, LinearMap.comp_apply, ofSeries_apply, PowerSeries.coeff_halfExp]
  simp

theorem comp_braidHom_one : comp (braidHom N M) (braidHom M N) 1 = M.casimir N := by
  refine LinearMap.ext fun t => ?_
  rw [FormalHom.comp_apply, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    braidHom_zero, braidHom_zero]
  have h₁ (s : V ⊗[R] W) : TensorProduct.comm R W V (TensorProduct.comm R V W s) = s :=
    (TensorProduct.comm R V W).symm_apply_apply s
  have h₂ : (2⁻¹ + 2⁻¹ : ℚ) = 1 := by norm_num
  simp only [zero_add, braidHom_one, LinearEquiv.coe_coe, map_smul, Sanity.comm_casimir, h₁]
  rw [← add_smul, ← map_add, h₂, map_one, one_smul]

end Hexagon

section Tensor

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}

/-- The tensor product with a line on which the Lie algebra acts by zero and whose coaction is
zero. -/
theorem isHom_lid {U W : Type*} [AddCommGroup U] [Module R U] [LieRingModule L U] [LieModule R L U]
    [LieModule.IsTrivial L U] [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
    (e : U ≃ₗ[R] R) (N : DrinfeldYetterModule B W) :
    IsHom LieHom.id ((DrinfeldYetterModule.trivial B U).tensor N) N
      (TensorProduct.congr e (.refl R W) ≪≫ₗ TensorProduct.lid R W).toLinearMap := by
  refine (Sanity.isHom_id_iff _ _ _).2 ⟨fun x t => ?_, fun t => ?_⟩
  · induction t with
    | zero => simp
    | add s t hs ht => rw [lie_add, map_add, map_add, lie_add, hs, ht]
    | tmul u v => simp [(TensorSanity.tensor_trivial_left N x u v).1]
  · have h (u : U) (s : L ⊗[R] W) :
        (TensorProduct.congr e (.refl R W) ≪≫ₗ TensorProduct.lid R W).toLinearMap.lTensor L
          (TensorProduct.leftComm R U L W (u ⊗ₜ s)) = e u • s := by
      induction s with
      | zero => simp
      | add s t hs ht => simp only [tmul_add, map_add, hs, ht, smul_add]
      | tmul y w => simp
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
    | tmul u v => rw [(TensorSanity.tensor_trivial_left N 0 u v).2, h]; simp

/-- Property. A line on which the Lie algebra acts by zero and whose coaction is zero is a unit for
the tensor product. -/
theorem nonempty_unit_tensorObj_iso {U : Type v} [AddCommGroup U] [Module R U] [LieRingModule L U]
    [LieModule R L U] [LieModule.IsTrivial L U] (e : U ≃ₗ[R] R) (X : DrinfeldCategory.{v} B) :
    Nonempty (DrinfeldCategory.tensorObj ⟨U, DrinfeldYetterModule.trivial B U⟩ X ≅ X) :=
  CategorySanity.nonempty_iso_iff.2 ⟨_, isHom_lid e X.str⟩

end Tensor

section Braiding

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Algebra ℚ R]
  {B : LieBialgebra R L}

/-- Property. The braiding is natural in the first variable. -/
theorem braiding_naturality_left {X X' : DrinfeldCategory.{v} B} (f : X ⟶ X')
    (Y : DrinfeldCategory.{v} B) :
    comp (X'.braiding Y).hom.coeff (rTensor Y.carrier f.coeff) =
      comp (lTensor Y.carrier f.coeff) (X.braiding Y).hom.coeff := by
  have h (n : ℕ) : X'.str.casimir Y.str ∘ₗ rTensor Y.carrier f.coeff n =
      rTensor Y.carrier f.coeff n ∘ₗ X.str.casimir Y.str :=
    LinearMap.ext fun t => (Sanity.casimir_map (f.isHom n) (IsHom.id Y.str) t).symm
  change comp (braidHom X'.str Y.str) _ = comp _ (braidHom X.str Y.str)
  rw [braidHom, braidHom, FormalHom.comp_assoc, halfExp_comp h, ← FormalHom.comp_assoc,
    comm_rTensor, FormalHom.comp_assoc]

/-- Property. The braiding is natural in the second variable. -/
theorem braiding_naturality_right (X : DrinfeldCategory.{v} B) {Y Y' : DrinfeldCategory.{v} B}
    (f : Y ⟶ Y') :
    comp (X.braiding Y').hom.coeff (lTensor X.carrier f.coeff) =
      comp (rTensor X.carrier f.coeff) (X.braiding Y).hom.coeff := by
  have h (n : ℕ) : X.str.casimir Y'.str ∘ₗ lTensor X.carrier f.coeff n =
      lTensor X.carrier f.coeff n ∘ₗ X.str.casimir Y.str :=
    LinearMap.ext fun t => (Sanity.casimir_map (IsHom.id X.str) (f.isHom n) t).symm
  change comp (braidHom X.str Y'.str) _ = comp _ (braidHom X.str Y.str)
  rw [braidHom, braidHom, FormalHom.comp_assoc, halfExp_comp h, ← FormalHom.comp_assoc,
    comm_lTensor, FormalHom.comp_assoc]

/-- Property. With the associativity constraint of a Drinfeld associator, the braiding satisfies the
hexagon identity. -/
theorem braiding_hexagon {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) (X Y Z : DrinfeldCategory.{v} B) :
    comp (assocHom Φ Y.str Z.str X.str) (comp (X.braiding (Y.tensorObj Z)).hom.coeff
        (assocHom Φ X.str Y.str Z.str)) =
      comp (lTensor Y.carrier (X.braiding Z).hom.coeff) (comp (assocHom Φ Y.str X.str Z.str)
        (rTensor Z.carrier (X.braiding Y).hom.coeff)) :=
  hexagon X.str Y.str Z.str hΦ

/-- Property. The constant term of the braiding is the flip. -/
theorem coeff_zero_braiding (X Y : DrinfeldCategory.{v} B) :
    (X.braiding Y).hom.coeff 0 = (TensorProduct.comm R X.carrier Y.carrier).toLinearMap :=
  braidHom_zero X.str Y.str

/-- Property. The coefficient of `ℏ` in the braiding applied twice is the operator `Ω`. -/
theorem coeff_one_braiding_comp (X Y : DrinfeldCategory.{v} B) :
    ((X.braiding Y).hom ≫ (Y.braiding X).hom).coeff 1 = X.str.casimir Y.str :=
  comp_braidHom_one X.str Y.str

end Braiding

section Lines

open CategorySanity Sanity

/-- Value. For the lines over the affine Lie algebra on which `x` acts by `c` and by `d` the
braiding is the flip times `exp(ℏ c d)`. -/
theorem braiding_line (c d : ℚ) (n : ℕ) (v : Line c) (w : Line d) :
    ((line c).braiding (line d)).hom.coeff n (v ⊗ₜ w) =
      ((c * d) ^ n / n.factorial) • (w ⊗ₜ[ℚ] v) :=
  ConstraintsSanity.braidHom_line c d n v w

/-- Example. The braiding of a line with itself is not symmetric. -/
theorem braiding_comp_ne_id :
    ((line 1).braiding (line 1)).hom ≫ ((line 1).braiding (line 1)).hom ≠ 𝟙 _ := fun h => by
  have h₁ := coeff_one_braiding_comp (line 1) (line 1)
  rw [h] at h₁
  have h₂ : 0 = (2 * 1 * 1 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) :=
    (LinearMap.congr_fun h₁ (one 1 ⊗ₜ one 1)).trans (Line.casimir_dy 1 1 (one 1) (one 1))
  simpa using congrArg (TensorProduct.lid ℚ ℚ) h₂

end Lines

end Published.LieBialgebra.BraidingSanity

end
