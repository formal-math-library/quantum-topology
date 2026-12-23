import Canon.RepresentationTheory.QuantumGroup.RMatrix


namespace TuraevBraid

open TensorProduct TensorPower

local notation "tp" => PiTensorProduct.tprod

section Tuples

variable {α : Type*}

theorem append_apply_dite {a b : ℕ} (u : Fin a → α) (v : Fin b → α) (k : Fin (a + b)) :
    Fin.append u v k = if h : (k : ℕ) < a then u ⟨k, h⟩ else v ⟨k - a, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

end Tuples

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

theorem mulEquiv_tmul_tprod {a b : ℕ} (f : Fin a → W) (g : Fin b → W) :
    (mulEquiv (R := F) (M := W) (tp F f ⊗ₜ tp F g)) = tp F (Fin.append f g) :=
  (gMul_def _ _).symm.trans (tprod_mul_tprod F f g)

theorem mulEquiv_symm_tprod {a b : ℕ} (f : Fin (a + b) → W) :
    (mulEquiv (R := F) (M := W)).symm (tp F f) =
      tp F (fun k => f (Fin.castAdd b k)) ⊗ₜ tp F (fun k => f (Fin.natAdd a k)) := by
  rw [LinearEquiv.symm_apply_eq, mulEquiv_tmul_tprod, Fin.append_castAdd_natAdd]

theorem tensorSquareEquiv_tmul (x y : W) :
    (tensorSquareEquiv (F := F) (W := W)) (x ⊗ₜ y) = tp F ![x, y] := by
  simp only [tensorSquareEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply']
  refine (mulEquiv_tmul_tprod _ _).trans ?_
  congr 1
  funext k
  fin_cases k <;> rfl

theorem tensorSquareEquiv_symm_tprod (f : Fin 2 → W) :
    (tensorSquareEquiv (F := F) (W := W)).symm (tp F f) = f 0 ⊗ₜ f 1 := by
  rw [LinearEquiv.symm_apply_eq, tensorSquareEquiv_tmul]
  congr 1
  funext k
  fin_cases k <;> rfl

def lo {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by have := i.isLt; omega⟩

def hi {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i + 1, by have := i.isLt; omega⟩

theorem lo_ne_hi {m : ℕ} (i : Fin (m - 1)) : lo i ≠ hi i := by
  simp [lo, hi, Fin.ext_iff]

noncomputable def updateTwo {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (f : Fin m → W) :
    W →ₗ[F] W →ₗ[F] ⨂[F]^m W :=
  LinearMap.mk₂ F (fun x y => tp F (Function.update (Function.update f p x) q y))
    (fun x x' y => by
      simp only [Function.update_comm (β := fun _ => W) hpq _ y]
      exact (tp F).map_update_add _ _ _ _)
    (fun r x y => by
      simp only [Function.update_comm (β := fun _ => W) hpq _ y]
      exact (tp F).map_update_smul _ _ _ _)
    (fun x y y' => (tp F).map_update_add _ _ _ _)
    (fun r x y => (tp F).map_update_smul _ _ _ _)

noncomputable def insertPair (m : ℕ) (i : Fin (m - 1)) (f : Fin m → W) :
    W ⊗[F] W →ₗ[F] ⨂[F]^m W :=
  TensorProduct.lift (updateTwo (lo i) (hi i) (lo_ne_hi i) f)

theorem insertPair_tmul (m : ℕ) (i : Fin (m - 1)) (f : Fin m → W) (x y : W) :
    insertPair (F := F) m i f (x ⊗ₜ y) =
      tp F (Function.update (Function.update f (lo i) x) (hi i) y) := by
  simp [insertPair, updateTwo]

theorem braidGeneratorAction_tprod (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ) (i : Fin (m - 1))
    (f : Fin m → W) :
    QuantumGroup.braidGeneratorAction c m i (tp F f) =
      insertPair m i f (c (f (lo i) ⊗ₜ f (hi i))) := by
  have hi' := i.isLt
  simp only [QuantumGroup.braidGeneratorAction, pairCongr, LinearEquiv.trans_apply, cast_tprod,
    mulEquiv_symm_tprod, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    tensorSquareEquiv_symm_tprod]
  have hx : ∀ t : W ⊗[F] W,
      TensorPower.cast F W (show (i : ℕ) + 2 + (m - 2 - i) = m by omega)
        (mulEquiv (mulEquiv (tp F (fun k : Fin i => f (Fin.cast (by omega)
          (Fin.castAdd (m - 2 - i) (Fin.castAdd 2 k)))) ⊗ₜ[F] tensorSquareEquiv t) ⊗ₜ[F]
          tp F (fun k : Fin (m - 2 - i) => f (Fin.cast (by omega) (Fin.natAdd (i + 2) k))))) =
        insertPair m i f t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hs, ht]
    | tmul x y =>
      rw [tensorSquareEquiv_tmul, mulEquiv_tmul_tprod, mulEquiv_tmul_tprod, cast_tprod,
        insertPair_tmul]
      congr 1
      funext k
      simp only [Function.comp_apply, append_apply_dite, Fin.val_cast, Function.update_apply,
        lo, hi, Fin.ext_iff]
      split_ifs <;> first
        | rfl
        | omega
        | (congr 1; ext; simp; omega)
        | simp_all
  convert hx (c (f (lo i) ⊗ₜ f (hi i))) using 9 <;> rfl

end TuraevBraid


namespace TuraevBraid

open TensorProduct TensorPower

local notation "tp" => PiTensorProduct.tprod

section Tuples

variable {W : Type*}

def upd2 {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) (x y : W) : Fin m → W :=
  Function.update (Function.update f (lo i) x) (hi i) y

def FarApart {m : ℕ} (i j : Fin (m - 1)) : Prop := (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i

theorem FarApart.symm {m : ℕ} {i j : Fin (m - 1)} (h : FarApart i j) : FarApart j i :=
  Or.symm h

theorem upd2_upd2 {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) (x y x' y' : W) :
    upd2 i (upd2 i f x y) x' y' = upd2 i f x' y' := by
  funext k
  simp only [upd2, Function.update_apply, lo, hi, Fin.ext_iff]
  split_ifs <;> rfl

theorem upd2_self {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) :
    upd2 i f (f (lo i)) (f (hi i)) = f := by
  simp [upd2, Function.update_eq_self]

theorem upd2_comm {m : ℕ} {i j : Fin (m - 1)} (h : FarApart i j) (f : Fin m → W)
    (x y z w : W) : upd2 j (upd2 i f x y) z w = upd2 i (upd2 j f z w) x y := by
  unfold FarApart at h
  funext k
  simp only [upd2, Function.update_apply, lo, hi, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

end Tuples

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

theorem insertPair_tmul' {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) (x y : W) :
    insertPair (F := F) m i f (x ⊗ₜ y) = tp F (upd2 i f x y) :=
  insertPair_tmul m i f x y

theorem insertPair_upd2 {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) (x y : W) :
    insertPair (F := F) m i (upd2 i f x y) = insertPair m i f := by
  refine TensorProduct.ext' fun z w => ?_
  rw [insertPair_tmul', insertPair_tmul', upd2_upd2]

theorem braidGeneratorAction_insertPair (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    (i : Fin (m - 1)) (f : Fin m → W) (v : W ⊗[F] W) :
    QuantumGroup.braidGeneratorAction c m i (insertPair m i f v) = insertPair m i f (c v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z w =>
    rw [insertPair_tmul', braidGeneratorAction_tprod, insertPair_upd2]
    congr 3
    · simp [upd2, lo_ne_hi]
    · simp [upd2]

noncomputable def insertTwoPairs {m : ℕ} {i j : Fin (m - 1)} (h : FarApart i j)
    (f : Fin m → W) : W ⊗[F] W →ₗ[F] W ⊗[F] W →ₗ[F] ⨂[F]^m W :=
  TensorProduct.lift <| LinearMap.mk₂ F (fun x y => insertPair m j (upd2 i f x y))
    (fun x x' y => TensorProduct.ext' fun z w => by
      simp only [LinearMap.add_apply, insertPair_tmul', upd2_comm h]
      simp only [upd2]
      rw [Function.update_comm (β := fun _ => W) (lo_ne_hi i) (x + x'),
        Function.update_comm (β := fun _ => W) (lo_ne_hi i) x,
        Function.update_comm (β := fun _ => W) (lo_ne_hi i) x']
      exact (tp F).map_update_add _ _ _ _)
    (fun r x y => TensorProduct.ext' fun z w => by
      simp only [LinearMap.smul_apply, insertPair_tmul', upd2_comm h]
      simp only [upd2]
      rw [Function.update_comm (β := fun _ => W) (lo_ne_hi i) (r • x),
        Function.update_comm (β := fun _ => W) (lo_ne_hi i) x]
      exact (tp F).map_update_smul _ _ _ _)
    (fun x y y' => TensorProduct.ext' fun z w => by
      simp only [LinearMap.add_apply, insertPair_tmul', upd2_comm h]
      simp only [upd2]
      exact (tp F).map_update_add _ _ _ _)
    (fun r x y => TensorProduct.ext' fun z w => by
      simp only [LinearMap.smul_apply, insertPair_tmul', upd2_comm h]
      simp only [upd2]
      exact (tp F).map_update_smul _ _ _ _)

theorem insertTwoPairs_tmul_left {m : ℕ} {i j : Fin (m - 1)} (h : FarApart i j)
    (f : Fin m → W) (x y : W) :
    insertTwoPairs (F := F) h f (x ⊗ₜ y) = insertPair m j (upd2 i f x y) := by
  simp [insertTwoPairs]

theorem insertTwoPairs_tmul_right {m : ℕ} {i j : Fin (m - 1)} (h : FarApart i j)
    (f : Fin m → W) (z w : W) (u : W ⊗[F] W) :
    insertTwoPairs (F := F) h f u (z ⊗ₜ w) = insertPair m i (upd2 j f z w) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul x y =>
    rw [insertTwoPairs_tmul_left, insertPair_tmul', insertPair_tmul', upd2_comm h]

theorem braidGeneratorAction_insertTwoPairs_right (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (h : FarApart i j) (f : Fin m → W) (u v : W ⊗[F] W) :
    QuantumGroup.braidGeneratorAction c m j (insertTwoPairs h f u v) =
      insertTwoPairs h f u (c v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul x y => rw [insertTwoPairs_tmul_left, braidGeneratorAction_insertPair]

theorem braidGeneratorAction_insertTwoPairs_left (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (h : FarApart i j) (f : Fin m → W) (u v : W ⊗[F] W) :
    QuantumGroup.braidGeneratorAction c m i (insertTwoPairs h f u v) =
      insertTwoPairs h f (c u) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z w =>
    rw [insertTwoPairs_tmul_right, insertTwoPairs_tmul_right, braidGeneratorAction_insertPair]

theorem tprod_eq_insertTwoPairs {m : ℕ} {i j : Fin (m - 1)} (h : FarApart i j)
    (f : Fin m → W) :
    tp F f = insertTwoPairs h f (f (lo i) ⊗ₜ f (hi i)) (f (lo j) ⊗ₜ f (hi j)) := by
  rw [insertTwoPairs_tmul_left, insertPair_tmul', upd2_self, upd2_self]

theorem braidGeneratorAction_comm_of_farApart (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (h : FarApart i j) :
    QuantumGroup.braidGeneratorAction c m i * QuantumGroup.braidGeneratorAction c m j =
      QuantumGroup.braidGeneratorAction c m j * QuantumGroup.braidGeneratorAction c m i := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.mul_apply]
  rw [tprod_eq_insertTwoPairs h f, braidGeneratorAction_insertTwoPairs_right,
    braidGeneratorAction_insertTwoPairs_left, braidGeneratorAction_insertTwoPairs_left,
    braidGeneratorAction_insertTwoPairs_right]

end TuraevBraid
