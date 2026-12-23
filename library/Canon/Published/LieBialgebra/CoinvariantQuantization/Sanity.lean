import Canon.Lemmas.Algebra.Lie.Bialgebra.CanonicalDerivation
import Canon.Lemmas.Links.LieBialgebra.CoinvariantMap
import Canon.Lemmas.Links.LieBialgebra.Transport
import Canon.Lemmas.Links.LieBialgebra.ZeroCobracket
import Canon.Published.LieBialgebra.CoinvariantQuantization
import Canon.Published.LieBialgebra.FibreFunctor.Sanity

/-!
# Tests for the quantization of a Lie bialgebra by coinvariants

* The conditions determine the multiplication and the comultiplication.
* The quantization of a Lie bialgebra quantizes its cobracket, and its multiplication has no term of
  index `1`.
* The zero cobracket has a quantization. It is the enveloping algebra without deformation.
-/

namespace Published.LieBialgebra.CoinvariantQuantizationSanity

open FormalHom TensorProduct DrinfeldYetterModule FibreFunctorSanity

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Algebra ℚ R]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))} {μ : R}
  (hΦ : Associator.IsDrinfeldAssociator μ Φ) (B : LieBialgebra R L)

include hΦ

/-! ### The multiplication -/

/-- The first term of the isomorphism that determines the multiplication is
`u ⊗ v ↦ ∑ u₁ ⊗ S(u₂) v`. -/
theorem coinvariantSplit_zero (u v : UniversalEnvelopingAlgebra R L) :
    coinvariantSplit Φ B 0 (u ⊗ₜ v) = (coinvariantMap R L _).lTensor _
      (TensorProduct.assoc R _ _ _ (Coalgebra.comul (R := R) u ⊗ₜ v)) := by
  simp only [coinvariantSplit, comp_const, comp_term_zero, FormalHom.lTensor, assocHom_zero hΦ,
    assocInv_zero hΦ, const_zero, LinearMap.comp_apply, LinearMap.rTensor_tmul, mk_apply,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  generalize Coalgebra.comul (R := R) u = t
  induction t with
  | zero => simp
  | add s t hs ht => simp only [add_tmul, tmul_add, map_add, hs, ht]
  | tmul a b => simp [coinvariantMap_one_tmul]

/-- This isomorphism has no term of index `1`. -/
theorem coinvariantSplit_one : coinvariantSplit Φ B 1 = 0 := by
  simp [coinvariantSplit, comp_const, comp_term_one, FormalHom.lTensor, assocHom_one hΦ,
    assocInv_one hΦ]

/-- **Modulo `ħ` the multiplication is that of `U(L)`.** The multiplication of `U(L)` sends the
image of `u ⊗ v` under the first term of the isomorphism to `ε(u) v`. -/
theorem mul_coinvariantSplit_zero (u v : UniversalEnvelopingAlgebra R L) :
    LinearMap.mul' R _ (coinvariantSplit Φ B 0 (u ⊗ₜ v)) = Coalgebra.counit (R := R) u • v := by
  rw [coinvariantSplit_zero hΦ, mul_coinvariantMap_comul]

/-- The first term of the isomorphism is surjective. -/
theorem coinvariantSplit_zero_surjective : Function.Surjective (coinvariantSplit Φ B 0) := by
  have h : coinvariantSplit Φ B 0 = (coinvariantMap R L _).lTensor _ ∘ₗ
      (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ Coalgebra.comul.rTensor _ :=
    TensorProduct.ext' (coinvariantSplit_zero hΦ B)
  have hp : coinvariantMap R L (UniversalEnvelopingAlgebra R L) ∘ₗ Coalgebra.comul =
      Algebra.linearMap R _ ∘ₗ Coalgebra.counit := by
    have hp : coinvariantMap R L (UniversalEnvelopingAlgebra R L) =
        LinearMap.mul' R _ ∘ₗ (HopfAlgebra.antipode R).rTensor _ :=
      TensorProduct.ext' fun u v => by simp [coinvariantMap_tmul_eq_mul]
    rw [hp, LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul]
  have h₁ (u : UniversalEnvelopingAlgebra R L) :
      coinvariantSplit Φ B 0 (Coalgebra.comul (R := R) u) = u ⊗ₜ 1 := by
    rw [h, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.coassoc_apply,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hp, LinearMap.lTensor_comp,
      LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
    simp
  have h₂ (t : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L)
      (v : UniversalEnvelopingAlgebra R L) :
      coinvariantSplit Φ B 0 (t * (1 ⊗ₜ v)) = coinvariantSplit Φ B 0 t * (1 ⊗ₜ v) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [add_mul, map_add, hs, ht]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, coinvariantSplit_zero hΦ,
        coinvariantSplit_zero hΦ]
      generalize Coalgebra.comul (R := R) a = t
      induction t with
      | zero => simp
      | add s t hs ht => simp only [add_tmul, map_add, hs, ht, add_mul]
      | tmul c d => simp [coinvariantMap_tmul_eq_mul, mul_assoc]
  intro t
  induction t with
  | zero => exact ⟨0, map_zero _⟩
  | add s t hs ht =>
    obtain ⟨s, rfl⟩ := hs
    obtain ⟨t, rfl⟩ := ht
    exact ⟨s + t, map_add _ _ _⟩
  | tmul u v => exact ⟨Coalgebra.comul (R := R) u * (1 ⊗ₜ v), by rw [h₂, h₁]; simp⟩

omit [Algebra ℚ R] hΦ in
/-- A series of linear maps whose first term is surjective can be cancelled on the right. -/
theorem eq_of_comp_eq {V W X : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup X] [Module R X] {f : ℕ → (V →ₗ[R] W)} (hf : Function.Surjective (f 0))
    {g g' : ℕ → (W →ₗ[R] X)} (h : comp g f = comp g' f) : g = g' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congrFun h n
    have hm : (n, 0) ∈ Finset.antidiagonal n := by simp
    rw [comp_apply, comp_apply, ← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm,
      Finset.sum_congr rfl fun p hp => ?_, add_left_inj] at hn
    · exact (LinearMap.cancel_right hf).1 hn
    · rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      rw [ih p.1 (lt_of_le_of_ne (by lia) fun h => hp.1 (Prod.ext h (by lia)))]

/-- The conditions determine the multiplication and the comultiplication. -/
theorem mul_and_comul_unique {A A' : QUEAlgebra R L} (h : IsCoinvariantQuantization Φ B A)
    (h' : IsCoinvariantQuantization Φ B A') : A.mul = A'.mul ∧ A.comul = A'.comul :=
  ⟨eq_of_comp_eq (coinvariantSplit_zero_surjective hΦ B) (h.mul.trans h'.mul.symm),
    h.comul.trans h'.comul.symm⟩

/-- The multiplication has no term of index `1`. -/
theorem mul_one_eq_zero {A : QUEAlgebra R L} (h : IsCoinvariantQuantization Φ B A) :
    A.mul 1 = 0 := by
  have h₁ := congrFun h.mul 1
  rw [comp_term_one, coinvariantSplit_one hΦ, LinearMap.comp_zero, zero_add, const_succ] at h₁
  exact (LinearMap.cancel_right (coinvariantSplit_zero_surjective hΦ B)).1
    (h₁.trans (LinearMap.zero_comp _).symm)

/-! ### The comultiplication -/

/-- The comultiplication begins with that of `U(L)`. -/
theorem coinvariantComul_zero : coinvariantComul Φ B 0 = Coalgebra.comul := by
  refine LinearMap.ext fun u => ?_
  rw [coinvariantComul, comp_const, LinearMap.comp_apply]
  generalize Coalgebra.comul (R := R) u = t
  induction t with
  | zero => simp
  | add s t hs ht => rw [map_add, hs, ht]
  | tmul u v => exact (fibreTensor_zero_and_one _ _ hΦ u v).1

/-- **The cobracket is half of the term of index `1` on `L`.** -/
theorem coinvariantComul_one_ι (x : L) :
    coinvariantComul Φ B 1 (UniversalEnvelopingAlgebra.ι R x) = algebraMap ℚ R 2⁻¹ •
      TensorProduct.map (UniversalEnvelopingAlgebra.ι R).toLinearMap
        (UniversalEnvelopingAlgebra.ι R).toLinearMap (B.cobracket x) := by
  have hx : Coalgebra.comul (R := R) (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ UniversalEnvelopingAlgebra.ι R x :=
    UniversalEnvelopingAlgebra.lift_ι_apply R (UniversalEnvelopingAlgebra.primitiveLieHom R L) x
  rw [coinvariantComul, comp_const, LinearMap.comp_apply, hx, map_add,
    (fibreTensor_zero_and_one _ _ hΦ _ _).2, (fibreTensor_zero_and_one _ _ hΦ _ _).2,
    EnvelopingModuleTest.coaction_one, EnvelopingModuleTest.coaction_ι]
  have key (t : L ⊗[R] L) : (actionMap R L _).lTensor _ (TensorProduct.leftComm R L _ _
      (TensorProduct.assoc R L _ _
        ((UniversalEnvelopingAlgebra.ι R).toLinearMap.lTensor L t ⊗ₜ 1))) =
      TensorProduct.map (UniversalEnvelopingAlgebra.ι R).toLinearMap
        (UniversalEnvelopingAlgebra.ι R).toLinearMap (TensorProduct.comm R L L t) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    | tmul a b =>
      simp [actionMap, EnvelopingModuleTest.lie_eq_mul, -UniversalEnvelopingAlgebra.ι_apply]
  rw [neg_tmul, map_neg, map_neg, map_neg, key, LieBialgebra.comm_cobracket_eq_neg, map_neg,
    neg_neg, zero_tmul, map_zero, map_zero, map_zero, smul_zero, add_zero]

/-- **The quantization of a Lie bialgebra quantizes its cobracket.** -/
theorem isQuantization {A : QUEAlgebra R L} (h : IsCoinvariantQuantization Φ B A) :
    A.IsQuantization B.cobracket := by
  refine LinearMap.ext fun x => ?_
  have hx := coinvariantComul_one_ι hΦ B x
  have hc : TensorProduct.comm R _ _ (TensorProduct.map
      (UniversalEnvelopingAlgebra.ι R).toLinearMap (UniversalEnvelopingAlgebra.ι R).toLinearMap
        (B.cobracket x)) =
      -TensorProduct.map (UniversalEnvelopingAlgebra.ι R).toLinearMap
        (UniversalEnvelopingAlgebra.ι R).toLinearMap (B.cobracket x) := by
    rw [← TensorProduct.map_comm, LieBialgebra.comm_cobracket_eq_neg, map_neg]
  change A.comul 1 (UniversalEnvelopingAlgebra.ι R x) -
    TensorProduct.comm R _ _ (A.comul 1 (UniversalEnvelopingAlgebra.ι R x)) = _
  rw [h.comul, hx, map_smul, hc, smul_neg, sub_neg_eq_add, ← add_smul, ← map_add]
  norm_num

/-! ### The zero cobracket -/

/-- **The quantization of the zero cobracket is not deformed.** -/
theorem iff_of_cobracket_eq_zero (hB : B.cobracket = 0) {A : QUEAlgebra R L} :
    IsCoinvariantQuantization Φ B A ↔
      A.mul = const (LinearMap.mul' R _) ∧ A.comul = const Coalgebra.comul := by
  have h := coaction_envelopingModule_eq_zero hB
  have hc : coinvariantComul Φ B = const Coalgebra.comul := by
    rw [coinvariantComul, fibreTensor_eq_const hΦ hB h h, const_id_comp]
  have hs : comp (const (LinearMap.mul' R _)) (coinvariantSplit Φ B) =
      const ((TensorProduct.lid R _).toLinearMap ∘ₗ Coalgebra.counit.rTensor _) := by
    rw [coinvariantSplit, comp_comul_eq_const hΦ hB, const_comp_const]
    refine congrArg const (TensorProduct.ext' fun u v => ?_)
    exact (mul_coinvariantMap_comul u v).trans (by simp)
  refine ⟨fun hA => ⟨?_, hA.comul.trans hc⟩, fun hA => ⟨hA.1 ▸ hs, hA.2.trans hc.symm⟩⟩
  exact eq_of_comp_eq (coinvariantSplit_zero_surjective hΦ B) (hA.mul.trans hs.symm)

/-- The zero cobracket has a quantization. -/
theorem exists_isCoinvariantQuantization (hB : B.cobracket = 0) :
    ∃ A : QUEAlgebra R L, IsCoinvariantQuantization Φ B A := by
  obtain ⟨A, hA⟩ := QUEAlgebra.exists_undeformed (k := R) (g := L)
  exact ⟨A, (iff_of_cobracket_eq_zero hΦ B hB).2 hA⟩

omit hΦ

/-! ### Over the rational numbers -/

/-- Modulo `ħ` the multiplication is that of `U(L)`. -/
theorem mul_coinvariantSplit_rat {L : Type} [LieRing L] [LieAlgebra ℚ L] (B : LieBialgebra ℚ L)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (u v : UniversalEnvelopingAlgebra ℚ L) :
    LinearMap.mul' ℚ _ (coinvariantSplit Φ B 0 (u ⊗ₜ v)) = Coalgebra.counit (R := ℚ) u • v :=
  mul_coinvariantSplit_zero hΦ B u v

/-- The comultiplication begins with `x ↦ x ⊗ 1 + 1 ⊗ x + (ħ / 2) δ x` on `L`. -/
theorem coinvariantComul_one_rat {L : Type} [LieRing L] [LieAlgebra ℚ L] (B : LieBialgebra ℚ L)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (x : L) :
    coinvariantComul Φ B 1 (UniversalEnvelopingAlgebra.ι ℚ x) = (1 / 2 : ℚ) •
      TensorProduct.map (UniversalEnvelopingAlgebra.ι ℚ).toLinearMap
        (UniversalEnvelopingAlgebra.ι ℚ).toLinearMap (B.cobracket x) := by
  rw [coinvariantComul_one_ι hΦ]
  norm_num

/-- For the zero cobracket the structure maps have no term of index `1`. -/
theorem mul_and_comul_one_rat {L : Type} [LieRing L] [LieAlgebra ℚ L] (B : LieBialgebra ℚ L)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) (hB : B.cobracket = 0) {A : QUEAlgebra ℚ L}
    (hA : IsCoinvariantQuantization Φ B A) : A.mul 1 = 0 ∧ A.comul 1 = 0 := by
  obtain ⟨hm, hc⟩ := (iff_of_cobracket_eq_zero hΦ B hB).1 hA
  simp [hm, hc]

end Published.LieBialgebra.CoinvariantQuantizationSanity
