import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Links.LieBialgebra.ConstraintTerms
import Canon.Published.LieBialgebra.FibreFunctor
import Canon.Published.LieBialgebra.Constraints.Sanity
import Canon.Published.LieBialgebra.DrinfeldYetter.Sanity
import Canon.Published.LieBialgebra.EnvelopingModule.Sanity
import Mathlib.Tactic

/-!
# Tests for the fibre functor on Drinfeld–Yetter modules

* The map `U(L) ⊗ V → V` identifies the coinvariants of `U(L) ⊗ V` with `V`.
* The exchange of the middle factors commutes with the action of `L`, so that it induces a map of the
  coinvariants. This map is the tensor structure of the fibre functor.
* The first two terms of the tensor structure, in general and for the lines over the affine Lie
  algebra.
-/

namespace Published.LieBialgebra.FibreFunctorSanity

open FormalHom TensorProduct DrinfeldYetterModule

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V] [AddCommGroup W] [Module R W] [LieRingModule L W]
  [LieModule R L W] {B : LieBialgebra R L}

/-! ### Coinvariants -/

/-- The value on a pure tensor. -/
theorem coinvariantMap_tmul (u : UniversalEnvelopingAlgebra R L) (v : V) :
    coinvariantMap R L V (u ⊗ₜ v) =
      UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V) (HopfAlgebra.antipode R u) v :=
  rfl

/-- The class of `1 ⊗ v` is `v`. -/
theorem coinvariantMap_one_tmul (v : V) : coinvariantMap R L V (1 ⊗ₜ v) = v := by
  rw [coinvariantMap_tmul, HopfAlgebra.antipode_one, map_one, Module.End.one_apply]

/-- The class of `x u ⊗ v` is the class of `u ⊗ S(x) v`. -/
theorem coinvariantMap_ι_mul_tmul (x : L) (u : UniversalEnvelopingAlgebra R L) (v : V) :
    coinvariantMap R L V ((UniversalEnvelopingAlgebra.ι R x * u) ⊗ₜ v) =
      - coinvariantMap R L V (u ⊗ₜ ⁅x, v⁆) := by
  have h : HopfAlgebra.antipode R (UniversalEnvelopingAlgebra.ι R x) =
      -UniversalEnvelopingAlgebra.ι R x := by
    change UniversalEnvelopingAlgebra.antipode R L _ = _
    simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]
  rw [coinvariantMap_tmul, coinvariantMap_tmul, HopfAlgebra.antipode_mul_antidistrib, h, mul_neg,
    map_neg, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The map is invariant. -/
theorem coinvariantMap_lie (x : L) (t : UniversalEnvelopingAlgebra R L ⊗[R] V) :
    coinvariantMap R L V ⁅x, t⁆ = 0 := by
  induction t with
  | zero => simp
  | add s t hs ht => rw [lie_add, map_add, hs, ht, add_zero]
  | tmul u v =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, EnvelopingModuleTest.lie_eq_mul, coinvariantMap_ι_mul_tmul,
      neg_add_cancel]

/-- A linear map that is invariant depends only on the value in `V`. So this value determines the
class of a tensor in the coinvariants. -/
theorem eq_apply_coinvariantMap {Z : Type*} [AddCommGroup Z] [Module R Z]
    (f : UniversalEnvelopingAlgebra R L ⊗[R] V →ₗ[R] Z) (hf : ∀ (x : L) t, f ⁅x, t⁆ = 0)
    (t : UniversalEnvelopingAlgebra R L ⊗[R] V) : f t = f (1 ⊗ₜ coinvariantMap R L V t) := by
  have h (a : UniversalEnvelopingAlgebra R L) : ∀ u v, f ((a * u) ⊗ₜ v) =
      f (u ⊗ₜ UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V)
        (HopfAlgebra.antipode R a) v) := by
    induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
    | hr r =>
      intro u v
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one, map_smul, map_one,
        LinearMap.smul_apply, Module.End.one_apply, smul_mul_assoc, one_mul, tmul_smul, smul_tmul']
    | hι x =>
      intro u v
      have h := hf x (u ⊗ₜ v)
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, EnvelopingModuleTest.lie_eq_mul,
        add_eq_zero_iff_eq_neg, ← map_neg, ← tmul_neg] at h
      rw [h]
      congr 2
      have := coinvariantMap_ι_mul_tmul (R := R) x 1 v
      rw [mul_one, coinvariantMap_tmul, coinvariantMap_one_tmul] at this
      exact this.symm
    | hmul a b ha hb =>
      intro u v
      rw [mul_assoc, ha, hb, HopfAlgebra.antipode_mul_antidistrib, map_mul, Module.End.mul_apply]
    | hadd a b ha hb =>
      intro u v
      rw [add_mul, add_tmul, map_add, ha, hb, map_add, map_add, LinearMap.add_apply, tmul_add,
        map_add]
  induction t with
  | zero => simp
  | add s t hs ht => rw [map_add, hs, ht, map_add, tmul_add, map_add]
  | tmul u v => rw [← mul_one u, h, mul_one, coinvariantMap_tmul]

/-! ### The morphisms of the Drinfeld category -/

/-- All terms of a series commute with the action of the Lie algebra. -/
def IsEquivariant (f : ℕ → (V →ₗ[R] W)) : Prop :=
  ∀ n (x : L) v, f n ⁅x, v⁆ = ⁅x, f n v⁆

section Equivariant

variable {X : Type*} [AddCommGroup X] [Module R X] [LieRingModule L X] [LieModule R L X]

omit [LieAlgebra R L] [LieModule R L V] [LieModule R L W] [LieModule R L X] in
theorem IsEquivariant.comp {g : ℕ → (W →ₗ[R] X)} {f : ℕ → (V →ₗ[R] W)}
    (hg : IsEquivariant (L := L) g) (hf : IsEquivariant (L := L) f) :
    IsEquivariant (L := L) (comp g f) := fun n x v => by
  simp only [comp_apply, LinearMap.sum_apply, LinearMap.comp_apply, hf _ x v, hg _ x, lie_sum]

omit [LieAlgebra R L] [LieModule R L V] [LieModule R L W] in
theorem isEquivariant_const {f : V →ₗ[R] W} (hf : ∀ (x : L) v, f ⁅x, v⁆ = ⁅x, f v⁆) :
    IsEquivariant (L := L) (const f) := fun n x v => by
  rcases n with _ | n
  · exact hf x v
  · simp

theorem IsEquivariant.lTensor {f : ℕ → (V →ₗ[R] W)} (hf : IsEquivariant (L := L) f) :
    IsEquivariant (L := L) (lTensor X f) := fun n x t => by
  induction t with
  | zero => simp
  | add s t hs ht => rw [lie_add, map_add, hs, ht, map_add, lie_add]
  | tmul u v =>
    simp [FormalHom.lTensor, TensorProduct.LieModule.lie_tmul_right, hf n x v]

theorem IsEquivariant.rTensor {f : ℕ → (V →ₗ[R] W)} (hf : IsEquivariant (L := L) f) :
    IsEquivariant (L := L) (rTensor X f) := fun n x t => by
  induction t with
  | zero => simp
  | add s t hs ht => rw [lie_add, map_add, hs, ht, map_add, lie_add]
  | tmul u v =>
    simp [FormalHom.rTensor, TensorProduct.LieModule.lie_tmul_right, hf n x u]

/-- The operators that commute with the action form a subalgebra. -/
theorem mem_centralizer_iff (c : Module.End R V) :
    c ∈ Subalgebra.centralizer R (Set.range (LieModule.toEnd R L V)) ↔
      ∀ (x : L) v, c ⁅x, v⁆ = ⁅x, c v⁆ := by
  rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun x => LinearMap.ext_iff.trans (forall_congr' fun v => eq_comm)

/-- The values of a series in two variables at two operators that commute with the action. -/
theorem isEquivariant_eval (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    {a b : Module.End R V} (ha : ∀ (x : L) v, a ⁅x, v⁆ = ⁅x, a v⁆)
    (hb : ∀ (x : L) v, b ⁅x, v⁆ = ⁅x, b v⁆) :
    IsEquivariant (L := L) (ofSeries (Associator.eval Φ a b)) := fun n =>
  (mem_centralizer_iff _).1 (Associator.coeff_eval_mem Φ _ ((mem_centralizer_iff a).2 ha)
    ((mem_centralizer_iff b).2 hb) n)

end Equivariant

section Constraints

variable {X Y : Type*} [AddCommGroup X] [Module R X] [LieRingModule L X] [LieModule R L X]
  [AddCommGroup Y] [Module R Y] [LieRingModule L Y] [LieModule R L Y]
  (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
  (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (P : DrinfeldYetterModule B X)
  (Q : DrinfeldYetterModule B Y)

/-- The reassociation of tensors commutes with the action. -/
theorem assoc_lie (x : L) (t : (V ⊗[R] W) ⊗[R] X) :
    TensorProduct.assoc R V W X ⁅x, t⁆ = ⁅x, TensorProduct.assoc R V W X t⁆ := by
  induction t with
  | zero => simp
  | add s t hs ht => rw [lie_add, map_add, hs, ht, map_add, lie_add]
  | tmul s w =>
    induction s with
    | zero => simp
    | add s t hs ht => rw [add_tmul, lie_add, map_add, hs, ht, map_add, lie_add]
    | tmul u v => simp [TensorProduct.LieModule.lie_tmul_right, add_tmul, tmul_add, add_assoc]

/-- The reassociation of tensors commutes with the action. -/
theorem assoc_symm_lie (x : L) (t : V ⊗[R] (W ⊗[R] X)) :
    (TensorProduct.assoc R V W X).symm ⁅x, t⁆ = ⁅x, (TensorProduct.assoc R V W X).symm t⁆ := by
  rw [LinearEquiv.symm_apply_eq, assoc_lie, LinearEquiv.apply_symm_apply]

/-- The flip commutes with the action. -/
theorem comm_lie (x : L) (t : V ⊗[R] W) :
    TensorProduct.comm R V W ⁅x, t⁆ = ⁅x, TensorProduct.comm R V W t⁆ := by
  induction t with
  | zero => simp
  | add s t hs ht => rw [lie_add, map_add, hs, ht, map_add, lie_add]
  | tmul v w => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]

theorem casimirTwoThree_lie (x : L) (t : V ⊗[R] (W ⊗[R] X)) :
    casimirTwoThree N P V ⁅x, t⁆ = ⁅x, casimirTwoThree N P V t⁆ :=
  (isEquivariant_const (L := L) (Sanity.casimir_lie N P)).lTensor (X := V) 0 x t

theorem casimirOneTwo_lie (x : L) (t : V ⊗[R] (W ⊗[R] X)) :
    casimirOneTwo M N X ⁅x, t⁆ = ⁅x, casimirOneTwo M N X t⁆ := by
  have h := (isEquivariant_const (L := L) (Sanity.casimir_lie M N)).rTensor (X := X) 0 x
    ((TensorProduct.assoc R V W X).symm t)
  change TensorProduct.assoc R V W X ((M.casimir N).rTensor X
    ((TensorProduct.assoc R V W X).symm ⁅x, t⁆)) = _
  rw [assoc_symm_lie]
  exact (congrArg _ h).trans (assoc_lie x _)

theorem isEquivariant_assocHom : IsEquivariant (L := L) (assocHom Φ M N P) :=
  (isEquivariant_eval Φ (casimirOneTwo_lie M N) (casimirTwoThree_lie N P)).comp
    (isEquivariant_const assoc_lie)

theorem isEquivariant_assocInv : IsEquivariant (L := L) (assocInv Φ M N P) :=
  (isEquivariant_const assoc_symm_lie).comp
    (isEquivariant_eval Φ (casimirTwoThree_lie N P) (casimirOneTwo_lie M N))

theorem isEquivariant_braidInv [Algebra ℚ R] : IsEquivariant (L := L) (braidInv M N) := by
  refine IsEquivariant.comp (fun n => ?_) (isEquivariant_const comm_lie)
  rw [← mem_centralizer_iff, ofSeries_apply, PowerSeries.coeff_halfExp]
  exact Subalgebra.smul_mem _ (pow_mem (neg_mem ((mem_centralizer_iff _).2
    (Sanity.casimir_lie M N))) n) _

/-- The exchange of the middle factors commutes with the action. -/
theorem isEquivariant_interchange [Algebra ℚ R] :
    IsEquivariant (L := L) (interchange Φ M N P Q) :=
  (isEquivariant_assocInv Φ M P (N.tensor Q)).comp
    (((isEquivariant_assocHom Φ P N Q).comp ((isEquivariant_braidInv P N).rTensor.comp
      (isEquivariant_assocInv Φ N P Q))).lTensor.comp (isEquivariant_assocHom Φ M N (P.tensor Q)))

end Constraints

/-! ### The tensor structure -/

section Tensor

variable [Algebra ℚ R] (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
  (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)

omit [Algebra ℚ R] in
/-- The comultiplication of the enveloping algebra commutes with the action. -/
theorem comul_lie (x : L) (u : UniversalEnvelopingAlgebra R L) :
    Coalgebra.comul (R := R) ⁅x, u⁆ = ⁅x, Coalgebra.comul (R := R) u⁆ := by
  have h (t : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :
      ⁅x, t⁆ = (UniversalEnvelopingAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ UniversalEnvelopingAlgebra.ι R x) *
        t := by
    induction t with
    | zero => simp
    | add s t hs ht => rw [lie_add, hs, ht, mul_add]
    | tmul u v =>
      rw [TensorProduct.LieModule.lie_tmul_right, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
      rfl
  rw [h, EnvelopingModuleTest.lie_eq_mul, Bialgebra.comul_mul]
  congr 1
  exact UniversalEnvelopingAlgebra.lift_ι_apply R
    (UniversalEnvelopingAlgebra.primitiveLieHom R L) x

omit [Algebra ℚ R] in
/-- The map to the coinvariants of both factors is invariant. -/
theorem map_coinvariantMap_lie (x : L)
    (t : (UniversalEnvelopingAlgebra R L ⊗[R] V) ⊗[R] (UniversalEnvelopingAlgebra R L ⊗[R] W)) :
    TensorProduct.map (coinvariantMap R L V) (coinvariantMap R L W) ⁅x, t⁆ = 0 := by
  induction t with
  | zero => simp
  | add s t hs ht => rw [lie_add, map_add, hs, ht, add_zero]
  | tmul s t => simp [TensorProduct.LieModule.lie_tmul_right, coinvariantMap_lie]

/-- **The tensor structure is well defined**: it is induced on the coinvariants by the morphism
`U(L) ⊗ (V ⊗ W) → (U(L) ⊗ V) ⊗ (U(L) ⊗ W)`. -/
theorem fibreTensor_coinvariantMap (n : ℕ)
    (t : UniversalEnvelopingAlgebra R L ⊗[R] (V ⊗[R] W)) :
    fibreTensor Φ M N n (coinvariantMap R L (V ⊗[R] W) t) =
      TensorProduct.map (coinvariantMap R L V) (coinvariantMap R L W)
        (interchange Φ (envelopingModule B) (envelopingModule B) M N n
          ((Coalgebra.comul (R := R)).rTensor (V ⊗[R] W) t)) := by
  have hΔ := (isEquivariant_const (L := L) (comul_lie (R := R))).rTensor (X := V ⊗[R] W) 0
  have h := eq_apply_coinvariantMap (TensorProduct.map (coinvariantMap R L V)
    (coinvariantMap R L W) ∘ₗ interchange Φ (envelopingModule B) (envelopingModule B) M N n ∘ₗ
      (Coalgebra.comul (R := R)).rTensor (V ⊗[R] W)) (fun x t => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        refine (congrArg _ ((congrArg _ (hΔ x t)).trans (isEquivariant_interchange Φ _ _ M N n x _))).trans ?_
        exact map_coinvariantMap_lie x _) t
  refine Eq.trans ?_ h.symm
  rw [fibreTensor, const_comp, comp_const]
  simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]

section First

variable {Φ} {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)

include hΦ

/-- The terms of index `0` and `1` of the exchange of the middle factors. -/
theorem interchange_zero_and_one {X Y : Type*} [AddCommGroup X] [Module R X] [LieRingModule L X]
    [LieModule R L X] [AddCommGroup Y] [Module R Y] [LieRingModule L Y] [LieModule R L Y]
    (P : DrinfeldYetterModule B X) (Q : DrinfeldYetterModule B Y) (v : V) (w : W) (x : X) (y : Y) :
    interchange Φ M N P Q 0 ((v ⊗ₜ w) ⊗ₜ (x ⊗ₜ y)) = (v ⊗ₜ x) ⊗ₜ (w ⊗ₜ y) ∧
      interchange Φ M N P Q 1 ((v ⊗ₜ w) ⊗ₜ (x ⊗ₜ y)) =
        -(algebraMap ℚ R 2⁻¹ • (TensorProduct.assoc R V X (W ⊗[R] Y)).symm
          (v ⊗ₜ TensorProduct.assoc R X W Y (P.casimir N (x ⊗ₜ w) ⊗ₜ y))) := by
  simp only [interchange, comp_term_zero, comp_term_one, FormalHom.lTensor, FormalHom.rTensor,
    assocHom_zero hΦ, assocHom_one hΦ, assocInv_zero hΦ, assocInv_one hΦ, braidInv_zero,
    braidInv_one]
  constructor
  · simp
  · simp

/-- **The first terms of the tensor structure**: with the coaction `v ↦ ∑ v₁ ⊗ v₀` it is
`v ⊗ w ↦ v ⊗ w + (ħ / 2) ∑ v₀ ⊗ v₁ · w + ⋯`. -/
theorem fibreTensor_zero_and_one (v : V) (w : W) :
    fibreTensor Φ M N 0 (v ⊗ₜ w) = v ⊗ₜ w ∧
      fibreTensor Φ M N 1 (v ⊗ₜ w) = algebraMap ℚ R 2⁻¹ • (actionMap R L W).lTensor V
        (TensorProduct.leftComm R L V W (TensorProduct.assoc R L V W (M.coaction v ⊗ₜ w))) := by
  have hI := interchange_zero_and_one (envelopingModule B) (envelopingModule B) hΦ M N 1 1 v w
  simp only [fibreTensor, const_comp, comp_const, LinearMap.comp_apply, mk_apply, hI]
  constructor
  · simp [coinvariantMap_one_tmul]
  · have key (t : L ⊗[R] V) : TensorProduct.map (coinvariantMap R L V) (coinvariantMap R L W)
        ((TensorProduct.assoc R _ V (UniversalEnvelopingAlgebra R L ⊗[R] W)).symm
          (1 ⊗ₜ TensorProduct.assoc R V _ W
            (TensorProduct.comm R _ V (Sanity.actFirst 1 V t) ⊗ₜ w))) =
        -(actionMap R L W).lTensor V
          (TensorProduct.leftComm R L V W (TensorProduct.assoc R L V W (t ⊗ₜ w))) := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, add_tmul, tmul_add, neg_add, hs, ht]
      | tmul x v =>
        have h := coinvariantMap_ι_mul_tmul (R := R) x 1 w
        rw [mul_one, coinvariantMap_one_tmul] at h
        simp [Sanity.actFirst_tmul, EnvelopingModuleTest.lie_eq_mul, coinvariantMap_one_tmul, h,
          actionMap, -UniversalEnvelopingAlgebra.ι_apply]
        exact tmul_neg v _
    rw [Sanity.casimir_tmul, EnvelopingModuleTest.coaction_one, map_zero, add_zero, map_neg,
      map_smul, key, smul_neg, neg_neg]

end First

end Tensor

/-- **The tensor structure is not trivial.** Over the rational numbers, for a vector `v` with the
coaction `x ⊗ v` it is `v ⊗ w ↦ v ⊗ w + (ħ / 2) v ⊗ x · w + ⋯`. -/
theorem fibreTensor_one_rat {L V W : Type} [LieRing L] [LieAlgebra ℚ L] [AddCommGroup V]
    [Module ℚ V] [LieRingModule L V] [LieModule ℚ L V] [AddCommGroup W] [Module ℚ W]
    [LieRingModule L W] [LieModule ℚ L W] {B : LieBialgebra ℚ L} (M : DrinfeldYetterModule B V)
    (N : DrinfeldYetterModule B W) {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (x : L) (v : V) (w : W)
    (hv : M.coaction v = x ⊗ₜ v) :
    fibreTensor Φ M N 1 (v ⊗ₜ w) = (1 / 2 : ℚ) • v ⊗ₜ ⁅x, w⁆ := by
  rw [(fibreTensor_zero_and_one M N hΦ v w).2, hv]
  simp [actionMap]

/-- For the lines on which `x` acts by `c` and by `d` the tensor structure begins with
`1 + ħ c d / 2`. -/
theorem fibreTensor_line {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (c d : ℚ) (v : Sanity.Line c)
    (w : Sanity.Line d) :
    fibreTensor Φ (Sanity.Line.dy c) (Sanity.Line.dy d) 1 (v ⊗ₜ w) = (c * d / 2) • (v ⊗ₜ w) := by
  rw [fibreTensor_one_rat _ _ hΦ (c • AffineDerivationExample.AffineLie.x) v w rfl,
    Sanity.Line.lie_def, tmul_smul, smul_smul]
  congr 1
  simp
  ring

end Published.LieBialgebra.FibreFunctorSanity
