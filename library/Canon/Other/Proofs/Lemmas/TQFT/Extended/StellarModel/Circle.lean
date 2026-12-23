import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Elbows

/-!
# Circle and saddle cells of an algebra with a Morita context to its opposite

A symmetric trace gives the death of a circle; an element of the algebra gives a birth; a bicentral
tensor gives the two saddles.
-/

universe u

set_option backward.isDefEq.respectTransparency false

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- The ground ring acts on a bimodule by scalar multiplication. -/
lemma lact_unitAlg (M : A ⟶ unitAlg k) (c : k) (x : space M) : lact M c x = c • x := by
  conv_lhs => rw [show (c : unitAlg k) = c • (1 : unitAlg k) from (mul_one c).symm, map_smul]
  rw [LinearMap.smul_apply, lact_one]

/-- The ground ring acts on a bimodule by scalar multiplication, on the right. -/
lemma ract_unitAlg (M : unitAlg k ⟶ B) (x : space M) (c : k) : ract M x c = c • x := by
  conv_lhs => rw [show (c : unitAlg k) = c • (1 : unitAlg k) from (mul_one c).symm, map_smul]
  rw [ract_one]

variable (s : A ≌ opp A)

/-- Pairing the elbows of a circle and applying a symmetric trace. -/
noncomputable def capMap {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) :
    space (coevMor s ≫ evMor s) →ₗ[k] k :=
  cdesc (f := coevMor s) (g := evMor s)
    (((unitPairing s).flip.compr₂ l).compl₁₂ (evElt s).symm.toLinearMap
      (coevElt s).symm.toLinearMap)
    fun m z n => by
      obtain ⟨m, rfl⟩ := (evElt s).surjective m
      obtain ⟨n, rfl⟩ := (coevElt s).surjective n
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
      | tmul a b =>
        rw [ract_evElt, lact_coevElt]
        show l (unitPairing s n (lact s.hom (opLin A b) (ract s.hom m a))) =
          l (unitPairing s (lact s.inv a (ract s.inv n (opLin A b))) m)
        rw [← unitPairing_balance, unitPairing_ract, unitPairing_lact, hl]

/-- The death of a circle. -/
noncomputable def capHom {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) :
    coevMor s ≫ evMor s ⟶ 𝟙 (unit : Alg2 k) :=
  homMk (N := 𝟙 (unitAlg k)) (capMap s hl)
    (fun c x => by
      rw [lact_unitAlg, map_smul]
      exact (lact_id (A := unitAlg k) c _).symm)
    (fun x c => by
      rw [ract_unitAlg, map_smul]
      exact (mul_comm c (capMap s hl x)).trans (ract_id (A := unitAlg k) _ c).symm)

lemma app_capHom {l : A →ₗ[k] k} (hl : IsSymmetricTrace l) (m : space s.hom) (n : space s.inv) :
    app (capHom s hl) (cmk (coevMor s) (evMor s) (evElt s m) (coevElt s n)) =
      l (unitPairing s n m) := by
  show capMap s hl _ = _
  exact cdesc_cmk _ _ _ _ _ _

/-- Two elements of the bimodules of the context as the two elbows of a circle. -/
noncomputable def circleMap : space (s.inv ≫ s.hom) →ₗ[k] space (coevMor s ≫ evMor s) :=
  cdesc (f := s.inv) (g := s.hom)
    ((cmk (coevMor s) (evMor s)).compl₁₂ (evElt s).toLinearMap (coevElt s).toLinearMap)
    fun m a n => by
      have h := cmk_ract (f := coevMor s) (g := evMor s) (evElt s m) (a ⊗ₜ[k] (1 : A))
        (coevElt s n)
      rw [ract_evElt, lact_coevElt] at h
      have h₁ : lact s.hom (opLin A (1 : A)) (ract s.hom m a) = ract s.hom m a := lact_one s.hom _
      have h₂ : lact s.inv a (ract s.inv n (opLin A (1 : A))) = lact s.inv a n :=
        congrArg (lact s.inv a) (ract_one s.inv n)
      rw [h₁, h₂] at h
      exact h

lemma circleMap_cmk (m : space s.hom) (n : space s.inv) :
    circleMap s (cmk s.inv s.hom m n) = cmk (coevMor s) (evMor s) (evElt s m) (coevElt s n) :=
  cdesc_cmk _ _ _ _ _ _

/-- The circle with a given value of its exchanged pairing in the algebra. -/
noncomputable def circleElt (z : A) : space (coevMor s ≫ evMor s) :=
  circleMap s (app s.counit.inv (opLin A z))

/-- The birth of a circle. -/
noncomputable def cupHom (z : A) : 𝟙 (unit : Alg2 k) ⟶ coevMor s ≫ evMor s :=
  homMk (M := 𝟙 (unitAlg k)) (LinearMap.toSpanSingleton k _ (circleElt s z))
    (fun c x => by
      show (lact (𝟙 (unitAlg k)) c x : unitAlg k) • circleElt s z = _
      rw [lact_id, lact_unitAlg]
      exact mul_smul c (x : k) _)
    (fun x c => by
      show (ract (𝟙 (unitAlg k)) x c : unitAlg k) • circleElt s z = _
      rw [ract_id, ract_unitAlg]
      exact (congrArg (fun d : k => d • circleElt s z) (mul_comm (show k from x) c)).trans
        (mul_smul c (show k from x) _))

lemma app_cupHom (z : A) : app (cupHom s z) (1 : k) = circleElt s z := one_smul k _

section Saddle

variable (e : A ⊗[k] A)

/-- The map of the first factor in a saddle. -/
noncomputable def saddleFactor (n : space s.inv) (m : space s.hom) : A →ₗ[k] A :=
  (unitPairing s n).comp (((lact s.hom).flip m).comp (opLin A).toLinearMap)

lemma saddleFactor_apply (n : space s.inv) (m : space s.hom) (x : A) :
    saddleFactor s n m x = unitPairing s n (lact s.hom (opLin A x) m) := rfl

/-- The value of a saddle on a pair of elbows. -/
noncomputable def saddleForm : space s.inv →ₗ[k] space s.hom →ₗ[k] A ⊗[k] A :=
  LinearMap.mk₂ k (fun n m => TensorProduct.map (saddleFactor s n m) LinearMap.id e)
    (fun n n' m => by
      rw [show saddleFactor s (n + n') m = saddleFactor s n m + saddleFactor s n' m from
        LinearMap.ext fun x => by simp [saddleFactor_apply], TensorProduct.map_add_left,
        LinearMap.add_apply])
    (fun c n m => by
      rw [show saddleFactor s (c • n) m = c • saddleFactor s n m from
        LinearMap.ext fun x => by simp [saddleFactor_apply], TensorProduct.map_smul_left,
        LinearMap.smul_apply])
    (fun n m m' => by
      rw [show saddleFactor s n (m + m') = saddleFactor s n m + saddleFactor s n m' from
        LinearMap.ext fun x => by simp [saddleFactor_apply], TensorProduct.map_add_left,
        LinearMap.add_apply])
    (fun c n m => by
      rw [show saddleFactor s n (c • m) = c • saddleFactor s n m from
        LinearMap.ext fun x => by simp [saddleFactor_apply], TensorProduct.map_smul_left,
        LinearMap.smul_apply])

/-- The saddle on the bimodules. -/
noncomputable def saddleMap : space (evMor s ≫ coevMor s) →ₗ[k] A ⊗[k] A :=
  cdesc (f := evMor s) (g := coevMor s)
    ((saddleForm s e).compl₁₂ (coevElt s).symm.toLinearMap (evElt s).symm.toLinearMap)
    fun n c m => by
      erw [ract_unitAlg, lact_unitAlg]
      simp

lemma saddleMap_cmk (n : space s.inv) (m : space s.hom) :
    saddleMap s e (cmk (evMor s) (coevMor s) (coevElt s n) (evElt s m)) =
      TensorProduct.map (saddleFactor s n m) LinearMap.id e :=
  cdesc_cmk _ _ _ _ _ _

variable {e} (he : IsBicentralTensor k e)
include he

/-- The saddle commutes with the left action. -/
lemma saddleMap_lact (p : A ⊗[k] A) (x : space (evMor s ≫ coevMor s)) :
    saddleMap s e (lact (evMor s ≫ coevMor s) p x) = p * saddleMap s e x := by
  induction x using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (coevElt s).surjective n
    obtain ⟨m, rfl⟩ := (evElt s).surjective m
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, hp, hq]
    | tmul a b =>
      rw [lact_cmk, lact_coevElt]
      rw [saddleMap_cmk, saddleMap_cmk]
      have h := he 1 b
      rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at h
      have h₁ : saddleFactor s (lact s.inv a (ract s.inv n (opLin A b))) m =
          (LinearMap.mulLeft k a).comp ((saddleFactor s n m).comp (LinearMap.mulRight k b)) :=
        LinearMap.ext fun x => by
          simp only [saddleFactor_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply]
          rw [unitPairing_lact, unitPairing_balance, ← lact_mul, opLin_mul]
      rw [h₁]
      have hb : ∀ p : A ⊗[k] A,
          TensorProduct.map ((LinearMap.mulLeft k a).comp
            ((saddleFactor s n m).comp (LinearMap.mulRight k b))) LinearMap.id p =
          (a ⊗ₜ[k] 1) * TensorProduct.map (saddleFactor s n m) LinearMap.id (p * (b ⊗ₜ[k] 1)) :=
        fun p => by
          induction p using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp
          | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
      rw [hb, h]
      clear hb h h₁ he
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]

/-- The saddle commutes with the right action. -/
lemma saddleMap_ract (x : space (evMor s ≫ coevMor s)) (p : A ⊗[k] A) :
    saddleMap s e (ract (evMor s ≫ coevMor s) x p) = saddleMap s e x * p := by
  induction x using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (coevElt s).surjective n
    obtain ⟨m, rfl⟩ := (evElt s).surjective m
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul a b =>
      rw [ract_cmk, ract_evElt]
      rw [saddleMap_cmk, saddleMap_cmk]
      have h := he b 1
      rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at h
      have h₁ : saddleFactor s n (lact s.hom (opLin A b) (ract s.hom m a)) =
          (LinearMap.mulRight k a).comp ((saddleFactor s n m).comp (LinearMap.mulLeft k b)) :=
        LinearMap.ext fun x => by
          simp only [saddleFactor_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply]
          rw [← lact_mul, ← opLin_mul, ← ract_lact, unitPairing_ract]
      rw [h₁]
      have hb : ∀ p : A ⊗[k] A,
          TensorProduct.map ((LinearMap.mulRight k a).comp
            ((saddleFactor s n m).comp (LinearMap.mulLeft k b))) LinearMap.id p =
          TensorProduct.map (saddleFactor s n m) LinearMap.id ((b ⊗ₜ[k] 1) * p) * (a ⊗ₜ[k] 1) :=
        fun p => by
          induction p using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp
          | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
      rw [hb, h]
      clear hb h h₁ he
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

/-- A saddle separates two elbows. -/
noncomputable def saddleHom : evMor s ≫ coevMor s ⟶ 𝟙 (tensorObj A A) :=
  homMk (N := 𝟙 (tensorAlg A A)) (saddleMap s e)
    (fun p x => (saddleMap_lact s he p x).trans (lact_id (A := tensorAlg A A) p _).symm)
    fun x p => (saddleMap_ract s he x p).trans (ract_id (A := tensorAlg A A) _ p).symm

omit he

/-- The elbows made by a saddle from two elements. -/
noncomputable def elbowForm (e : A ⊗[k] A) :
    space s.inv →ₗ[k] space s.hom →ₗ[k] space (evMor s ≫ coevMor s) :=
  LinearMap.mk₂ k
    (fun n m => TensorProduct.lift ((cmk (evMor s) (coevMor s)).compl₁₂
      ((coevElt s).toLinearMap.comp ((ract s.inv n).comp (opLin A).toLinearMap))
      ((evElt s).toLinearMap.comp (((lact s.hom).flip m).comp (opLin A).toLinearMap))) e)
    (fun n n' m => by
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]; abel)
    (fun c n m => by
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq, smul_add])
    (fun n m m' => by
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]; abel)
    (fun c n m => by
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq, smul_add])

lemma elbowForm_tmul (x y : A) (n : space s.inv) (m : space s.hom) :
    elbowForm s (x ⊗ₜ[k] y) n m = cmk (evMor s) (coevMor s)
      (coevElt s (ract s.inv n (opLin A x))) (evElt s (lact s.hom (opLin A y) m)) := rfl

lemma elbowForm_add (p q : A ⊗[k] A) (n : space s.inv) (m : space s.hom) :
    elbowForm s (p + q) n m = elbowForm s p n m + elbowForm s q n m := by
  simp [elbowForm]

@[simp] lemma elbowForm_zero (n : space s.inv) (m : space s.hom) :
    elbowForm s (0 : A ⊗[k] A) n m = 0 := by
  simp [elbowForm]

/-- Moving a product from the first factor of the tensor onto the element of the inverse. -/
lemma elbowForm_ract (a : A) (p : A ⊗[k] A) (n : space s.inv) (m : space s.hom) :
    elbowForm s p (ract s.inv n (opLin A a)) m = elbowForm s (p * (a ⊗ₜ[k] 1)) n m := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, elbowForm_tmul, elbowForm_tmul, opLin_mul,
      ract_mul]
  | add p q hp hq => rw [add_mul, elbowForm_add, elbowForm_add, hp, hq]

/-- Moving a product from the second factor of the tensor onto the element of the context. -/
lemma elbowForm_lact (a : A) (p : A ⊗[k] A) (n : space s.inv) (m : space s.hom) :
    elbowForm s p n (lact s.hom (opLin A a) m) = elbowForm s ((1 ⊗ₜ[k] a) * p) n m := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, elbowForm_tmul, elbowForm_tmul, opLin_mul,
      lact_mul]
  | add p q hp hq => rw [mul_add, elbowForm_add, elbowForm_add, hp, hq]

include he

/-- The elbows made by a saddle from an element of the algebra. -/
noncomputable def elbowMap : space (s.hom ≫ s.inv) →ₗ[k] space (evMor s ≫ coevMor s) :=
  cdesc (f := s.hom) (g := s.inv) (elbowForm s e) fun n b m => by
    obtain ⟨a, rfl⟩ := (opLin A).surjective b
    have h := he 1 a
    rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at h
    rw [elbowForm_ract, elbowForm_lact, h]

lemma elbowMap_cmk (n : space s.inv) (m : space s.hom) :
    elbowMap s he (cmk s.hom s.inv n m) = elbowForm s e n m :=
  cdesc_cmk _ _ _ _ _ _

/-- The pair of elbows made by a saddle. -/
noncomputable def elbowElt : space (evMor s ≫ coevMor s) :=
  elbowMap s he (app s.unit.hom (1 : A))

/-- The two actions agree on the pair of elbows made by a saddle, for the first factor. -/
lemma lact_elbowMap (a : A) (x : space (s.hom ≫ s.inv)) :
    lact (evMor s ≫ coevMor s) (a ⊗ₜ[k] (1 : A)) (elbowMap s he x) =
      elbowMap s he (lact (s.hom ≫ s.inv) a x) ∧
    ract (evMor s ≫ coevMor s) (elbowMap s he x) (a ⊗ₜ[k] (1 : A)) =
      elbowMap s he (ract (s.hom ≫ s.inv) x a) := by
  induction x using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx.1, hy.1, hx.2, hy.2, and_self]
  | tmul n m =>
    rw [lact_cmk, ract_cmk, elbowMap_cmk, elbowMap_cmk, elbowMap_cmk]
    generalize e = p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq =>
      rw [elbowForm_add, elbowForm_add, elbowForm_add, map_add, map_add, hp.1, hq.1,
        LinearMap.add_apply, hp.2, hq.2]
      exact ⟨rfl, rfl⟩
    | tmul x y =>
      rw [elbowForm_tmul, elbowForm_tmul, elbowForm_tmul]
      constructor
      · rw [lact_cmk, lact_coevElt]
        exact congrArg (fun z => cmk (evMor s) (coevMor s) (coevElt s z) _)
          ((congrArg (lact s.inv a) (ract_one s.inv _)).trans
            (ract_lact s.inv a n (opLin A x)).symm)
      · rw [ract_cmk, ract_evElt]
        exact congrArg (fun z => cmk (evMor s) (coevMor s) _ (evElt s z))
          ((lact_one s.hom _).trans (ract_lact s.hom (opLin A y) m a))

/-- The two actions agree on the pair of elbows made by a saddle, for the second factor. -/
lemma lact_elbowMap_snd (b : A) (x : space (s.hom ≫ s.inv)) :
    lact (evMor s ≫ coevMor s) ((1 : A) ⊗ₜ[k] b) (elbowMap s he x) =
      ract (evMor s ≫ coevMor s) (elbowMap s he x) ((1 : A) ⊗ₜ[k] b) := by
  induction x using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul n m =>
    rw [elbowMap_cmk]
    have h := he b 1
    rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at h
    have h₁ : ∀ p : A ⊗[k] A, lact (evMor s ≫ coevMor s) ((1 : A) ⊗ₜ[k] b) (elbowForm s p n m) =
        elbowForm s ((b ⊗ₜ[k] 1) * p) n m := fun p => by
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => rw [mul_add, elbowForm_add, elbowForm_add, map_add, hp, hq]
      | tmul x y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, elbowForm_tmul, elbowForm_tmul]
        rw [lact_cmk, lact_coevElt]
        exact congrArg (fun z => cmk (evMor s) (coevMor s) (coevElt s z) _)
          ((lact_one s.inv _).trans (by rw [← ract_mul, ← opLin_mul]))
    have h₂ : ∀ p : A ⊗[k] A, ract (evMor s ≫ coevMor s) (elbowForm s p n m) ((1 : A) ⊗ₜ[k] b) =
        elbowForm s (p * (1 ⊗ₜ[k] b)) n m := fun p => by
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        rw [add_mul, elbowForm_add, elbowForm_add, map_add, LinearMap.add_apply, hp, hq]
      | tmul x y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, elbowForm_tmul, elbowForm_tmul]
        rw [ract_cmk, ract_evElt]
        exact congrArg (fun z => cmk (evMor s) (coevMor s) _ (evElt s z))
          ((congrArg (lact s.hom (opLin A b)) (ract_one s.hom _)).trans
            (by rw [← lact_mul, ← opLin_mul]))
    rw [h₁, h₂, h]

/-- The two actions agree on the pair of elbows made by a saddle. -/
lemma lact_elbowElt (p : A ⊗[k] A) :
    lact (evMor s ≫ coevMor s) p (elbowElt s he) = ract (evMor s ≫ coevMor s)
        (elbowElt s he) p := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul a b =>
    have hab : (a ⊗ₜ[k] b : tensorAlg A A) =
        (a ⊗ₜ[k] (1 : A) : tensorAlg A A) * ((1 : A) ⊗ₜ[k] b : tensorAlg A A) := by simp
    have hba : (a ⊗ₜ[k] b : tensorAlg A A) =
        ((1 : A) ⊗ₜ[k] b : tensorAlg A A) * (a ⊗ₜ[k] (1 : A) : tensorAlg A A) := by simp
    have ha : lact (evMor s ≫ coevMor s) (a ⊗ₜ[k] (1 : A)) (elbowElt s he) =
        ract (evMor s ≫ coevMor s) (elbowElt s he) (a ⊗ₜ[k] (1 : A)) := by
      refine (lact_elbowMap s he a _).1.trans (Eq.trans ?_ (lact_elbowMap s he a _).2.symm)
      refine congrArg (elbowMap s he) ?_
      exact (app_lact s.unit.hom a (1 : A)).symm.trans ((congrArg (app s.unit.hom)
        ((mul_one a).trans (one_mul a).symm)).trans (app_ract s.unit.hom (1 : A) a))
    refine (congrArg (fun z => lact (evMor s ≫ coevMor s) z (elbowElt s he)) hab).trans ?_
    refine (lact_mul (evMor s ≫ coevMor s) _ _ _).trans ?_
    refine (congrArg (lact (evMor s ≫ coevMor s) (a ⊗ₜ[k] (1 : A)))
      (lact_elbowMap_snd s he b _)).trans ?_
    refine ((ract_lact (evMor s ≫ coevMor s) _ _ _).symm).trans ?_
    refine (congrArg (fun z => ract (evMor s ≫ coevMor s) z ((1 : A) ⊗ₜ[k] b)) ha).trans ?_
    exact ((ract_mul (evMor s ≫ coevMor s) _ _ _).symm).trans
      (congrArg (ract (evMor s ≫ coevMor s) (elbowElt s he)) hab.symm)

/-- A saddle makes two elbows. -/
noncomputable def saddleInv : 𝟙 (tensorObj A A) ⟶ evMor s ≫ coevMor s :=
  homMk (M := 𝟙 (tensorAlg A A)) ((lact (evMor s ≫ coevMor s)).flip (elbowElt s he))
    (fun p q => (congrArg (fun z => lact (evMor s ≫ coevMor s) z (elbowElt s he))
      (lact_id (A := tensorAlg A A) p q)).trans (lact_mul (evMor s ≫ coevMor s) _ _ _))
    (fun q p => by
      refine (congrArg (fun z => lact (evMor s ≫ coevMor s) z (elbowElt s he))
        (ract_id (A := tensorAlg A A) q p)).trans ((lact_mul (evMor s ≫ coevMor s) _ _ _).trans ?_)
      refine (congrArg (lact (evMor s ≫ coevMor s) (q : tensorAlg A A))
        (lact_elbowElt s he p)).trans ?_
      exact (ract_lact (evMor s ≫ coevMor s) _ _ _).symm)

end Saddle

end Canon.Alg2
