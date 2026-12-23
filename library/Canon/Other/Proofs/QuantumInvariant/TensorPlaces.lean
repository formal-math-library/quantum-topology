import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Endomorphisms on two places of a tensor power

An endomorphism of `M ⊗ M` acts on two distinct places of a tensor power `⨂ i, M`, leaving the
other factors alone.
-/

open TensorProduct Function

namespace Canon

variable {k M ι : Type*} [CommRing k] [AddCommGroup M] [Module k M] [decEq : DecidableEq ι]

/-- The linear map that puts the two factors of `M ⊗ M` in the places `i` and `j` of the pure
tensor `v`. -/
def insertPair {i j : ι} (h : i ≠ j) (v : ι → M) : M ⊗[k] M →ₗ[k] ⨂[k] _ : ι, M :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun x y => PiTensorProduct.tprod k (update (update v i x) j y))
    (fun x x' y => by simp [update_comm h, MultilinearMap.map_update_add])
    (fun c x y => by simp [update_comm h, MultilinearMap.map_update_smul])
    (fun x y y' => by simp [MultilinearMap.map_update_add])
    (fun c x y => by simp [MultilinearMap.map_update_smul])

@[simp]
theorem insertPair_tmul {i j : ι} (h : i ≠ j) (v : ι → M) (x y : M) :
    insertPair (k := k) h v (x ⊗ₜ y) = PiTensorProduct.tprod k (update (update v i x) j y) :=
  rfl

theorem insertPair_self {i j : ι} (h : i ≠ j) (v : ι → M) :
    insertPair (k := k) h v (v i ⊗ₜ v j) = PiTensorProduct.tprod k v := by
  simp [update_eq_self]

theorem insertPair_update_left {i j : ι} (h : i ≠ j) (v : ι → M) (z : M) :
    insertPair (k := k) h (update v i z) = insertPair h v :=
  TensorProduct.ext' fun x y => by simp

theorem insertPair_update_right {i j : ι} (h : i ≠ j) (v : ι → M) (z : M) :
    insertPair (k := k) h (update v j z) = insertPair h v :=
  TensorProduct.ext' fun x y => by simp [update_comm h]

theorem insertPair_update_add {i j : ι} (h : i ≠ j) {l : ι} (hi : l ≠ i) (hj : l ≠ j) (v : ι → M)
    (x y : M) :
    insertPair (k := k) h (update v l (x + y)) =
      insertPair h (update v l x) + insertPair h (update v l y) :=
  TensorProduct.ext' fun a b => by
    simp [update_comm hi, update_comm hj, MultilinearMap.map_update_add]

theorem insertPair_update_smul {i j : ι} (h : i ≠ j) {l : ι} (hi : l ≠ i) (hj : l ≠ j) (v : ι → M)
    (c : k) (x : M) :
    insertPair (k := k) h (update v l (c • x)) = c • insertPair h (update v l x) :=
  TensorProduct.ext' fun a b => by
    simp [update_comm hi, update_comm hj, MultilinearMap.map_update_smul]

/-- The endomorphism of a tensor power that applies `T` to the factors in the two distinct places
`i` and `j`, in this order, and fixes all other factors.

-/
def pairMap (T : Module.End k (M ⊗[k] M)) {i j : ι} (h : i ≠ j) :
    Module.End k (⨂[k] _ : ι, M) :=
  PiTensorProduct.lift
    { toFun := fun v => insertPair h v (T (v i ⊗ₜ v j))
      map_update_add' := fun {inst} v l x y => by
        obtain rfl := Subsingleton.elim inst decEq
        rcases eq_or_ne l i with rfl | hi
        · simp [update_of_ne h.symm, insertPair_update_left, add_tmul]
        rcases eq_or_ne l j with rfl | hj
        · simp [update_of_ne h, insertPair_update_right, tmul_add]
        simp [update_of_ne hi.symm, update_of_ne hj.symm, insertPair_update_add h hi hj]
      map_update_smul' := fun {inst} v l c x => by
        obtain rfl := Subsingleton.elim inst decEq
        rcases eq_or_ne l i with rfl | hi
        · simp [update_of_ne h.symm, insertPair_update_left, ← smul_tmul']
        rcases eq_or_ne l j with rfl | hj
        · simp [update_of_ne h, insertPair_update_right]
        simp [update_of_ne hi.symm, update_of_ne hj.symm, insertPair_update_smul h hi hj] }

@[simp]
theorem pairMap_tprod (T : Module.End k (M ⊗[k] M)) {i j : ι} (h : i ≠ j) (v : ι → M) :
    pairMap T h (PiTensorProduct.tprod k v) = insertPair h v (T (v i ⊗ₜ v j)) :=
  PiTensorProduct.lift.tprod v

theorem pairMap_insertPair (T : Module.End k (M ⊗[k] M)) {i j : ι} (h : i ≠ j) (v : ι → M)
    (z : M ⊗[k] M) : pairMap T h (insertPair h v z) = insertPair h v (T z) := by
  induction z with
  | zero => simp
  | tmul x y =>
    simp [update_of_ne h, insertPair_update_left, insertPair_update_right]
  | add x y hx hy => simp [hx, hy]

theorem pairMap_mul (T S : Module.End k (M ⊗[k] M)) {i j : ι} (h : i ≠ j) :
    pairMap (T * S) h = pairMap T h * pairMap S h := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp [pairMap_insertPair]

theorem pairMap_one {i j : ι} (h : i ≠ j) :
    pairMap (1 : Module.End k (M ⊗[k] M)) h = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp

/-- `pairMap` at fixed places, as a monoid homomorphism. -/
def pairHom {i j : ι} (h : i ≠ j) :
    Module.End k (M ⊗[k] M) →* Module.End k (⨂[k] _ : ι, M) where
  toFun T := pairMap T h
  map_one' := pairMap_one h
  map_mul' T S := pairMap_mul T S h

@[simp]
theorem pairHom_apply {i j : ι} (h : i ≠ j) (T : Module.End k (M ⊗[k] M)) :
    pairHom h T = pairMap T h :=
  rfl

/-- Endomorphisms on disjoint pairs of places commute. -/
theorem pairMap_comm (T S : Module.End k (M ⊗[k] M)) {i j p q : ι} (h : i ≠ j) (h' : p ≠ q)
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    Commute (pairMap T h) (pairMap S h') := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  let F : M ⊗[k] M →ₗ[k] M ⊗[k] M →ₗ[k] ⨂[k] _ : ι, M := TensorProduct.lift <| LinearMap.mk₂ k
    (fun x y => insertPair h (update (update v p x) q y))
    (fun x x' y => by simp [update_comm h', insertPair_update_add h hip.symm hjp.symm])
    (fun c x y => by simp [update_comm h', insertPair_update_smul h hip.symm hjp.symm])
    (fun x y y' => by simp [insertPair_update_add h hiq.symm hjq.symm])
    (fun c x y => by simp [insertPair_update_smul h hiq.symm hjq.symm])
  have left : ∀ b, pairMap T h (insertPair h' v b) = F b (T (v i ⊗ₜ v j)) := fun b => by
    induction b with
    | zero => simp
    | tmul x y => simp [F, update_of_ne hip, update_of_ne hiq, update_of_ne hjp, update_of_ne hjq]
    | add x y hx hy => simp [hx, hy]
  have right : ∀ a, pairMap S h' (insertPair h v a) = F (S (v p ⊗ₜ v q)) a := fun a => by
    induction a with
    | zero => simp
    | tmul c d =>
      simp only [insertPair_tmul, pairMap_tprod, update_of_ne hip.symm, update_of_ne hjp.symm,
        update_of_ne hiq.symm, update_of_ne hjq.symm]
      generalize S (v p ⊗ₜ[k] v q) = b
      induction b with
      | zero => simp
      | tmul x y =>
        simp [F, update_comm hip.symm, update_comm hiq.symm, update_comm hjp.symm,
          update_comm hjq.symm]
      | add x y hx hy => simp [hx, hy]
    | add x y hx hy => simp [hx, hy]
  simp [left, right]

/-- The linear map that puts the three factors of `(M ⊗ M) ⊗ M` in the places `i`, `j` and `l` of
the pure tensor `v`. -/
def insertTriple {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : ι → M) :
    (M ⊗[k] M) ⊗[k] M →ₗ[k] ⨂[k] _ : ι, M :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun z => insertPair hij (update v l z) a
          map_add' := fun z z' => by simp [insertPair_update_add hij hil.symm hjl.symm]
          map_smul' := fun c z => by simp [insertPair_update_smul hij hil.symm hjl.symm] }
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }

@[simp]
theorem insertTriple_tmul {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : ι → M)
    (a : M ⊗[k] M) (z : M) :
    insertTriple hij hil hjl v (a ⊗ₜ z) = insertPair hij (update v l z) a :=
  rfl

theorem pairMap_insertTriple_left (T : Module.End k (M ⊗[k] M)) {i j l : ι} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (v : ι → M) :
    pairMap T hij ∘ₗ insertTriple hij hil hjl v = insertTriple hij hil hjl v ∘ₗ T.rTensor M :=
  TensorProduct.ext' fun a z => by simp [pairMap_insertPair]

theorem pairMap_insertTriple_right (T : Module.End k (M ⊗[k] M)) {i j l : ι} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (v : ι → M) :
    pairMap T hjl ∘ₗ insertTriple hij hil hjl v =
      insertTriple hij hil hjl v ∘ₗ (TensorProduct.assoc k M M M).symm.conj (T.lTensor M) := by
  refine TensorProduct.ext' fun a z => ?_
  induction a with
  | zero => simp
  | tmul x y =>
    simp only [LinearMap.comp_apply, insertTriple_tmul, insertPair_tmul, pairMap_tprod,
      update_of_ne hjl.symm, update_of_ne hil.symm, update_self, LinearEquiv.conj_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_symm, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul]
    generalize T (y ⊗ₜ[k] z) = b
    induction b with
    | zero => simp
    | tmul b c =>
      simp [update_comm hij, update_comm hjl, update_comm hil]
    | add b c hb hc => simp [tmul_add, hb, hc]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

theorem insertTriple_self {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : ι → M) :
    insertTriple (k := k) hij hil hjl v ((v i ⊗ₜ v j) ⊗ₜ v l) = PiTensorProduct.tprod k v := by
  simp [update_eq_self]

/-- A solution of the Yang-Baxter equation on `(M ⊗ M) ⊗ M` satisfies the braid relation on any
three places of a tensor power. -/
theorem pairMap_braid (T : Module.End k (M ⊗[k] M))
    (hT : T.rTensor M * (TensorProduct.assoc k M M M).symm.conj (T.lTensor M) * T.rTensor M =
      (TensorProduct.assoc k M M M).symm.conj (T.lTensor M) * T.rTensor M *
        (TensorProduct.assoc k M M M).symm.conj (T.lTensor M))
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    pairMap T hij * pairMap T hjl * pairMap T hij =
      pairMap T hjl * pairMap T hij * pairMap T hjl := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have hl : ∀ a, pairMap T hij (insertTriple hij hil hjl v a) = _ :=
    LinearMap.congr_fun (pairMap_insertTriple_left T hij hil hjl v)
  have hr : ∀ a, pairMap T hjl (insertTriple hij hil hjl v a) = _ :=
    LinearMap.congr_fun (pairMap_insertTriple_right T hij hil hjl v)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
  rw [← insertTriple_self hij hil hjl v]
  simp only [hl, hr, LinearMap.comp_apply]
  exact congrArg _ (LinearMap.congr_fun hT _)

end Canon
