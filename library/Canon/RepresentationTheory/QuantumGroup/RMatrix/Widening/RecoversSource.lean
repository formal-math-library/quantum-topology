import Canon.RepresentationTheory.QuantumGroup.RMatrix.Sanity

open TensorProduct PiTensorProduct QuantumGroup
namespace QuantumGroup.RMatrixSanity

section ArtinRelations

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- Evaluation of `Fin.append u v` at an index of `Fin (a + b)`, by comparing it with `a`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem finAppend_apply_dite {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α)
    (k : Fin (a + b)) :
    Fin.append u v k = if h : (k : ℕ) < a then u ⟨k, h⟩ else v ⟨k - a, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- `mulEquiv` sends `tprod f ⊗ tprod g` to the pure tensor of the concatenated tuple, over any
field.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem tensorPowerMul_tmul_tprod {a b : ℕ} (f : Fin a → W) (g : Fin b → W) :
    (TensorPower.mulEquiv (R := F) (M := W) (tprod F f ⊗ₜ tprod F g)) =
      tprod F (Fin.append f g) :=
  TensorPower.tprod_mul_tprod F f g

/-- The inverse of `mulEquiv` splits a pure tensor into its first `a` and last `b` factors.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem tensorPowerMul_symm_tprod {a b : ℕ} (f : Fin (a + b) → W) :
    (TensorPower.mulEquiv (R := F) (M := W)).symm (tprod F f) =
      tprod F (fun k => f (Fin.castAdd b k)) ⊗ₜ tprod F (fun k => f (Fin.natAdd a k)) := by
  rw [LinearEquiv.symm_apply_eq, tensorPowerMul_tmul_tprod, Fin.append_castAdd_natAdd]

/-- `tensorSquareEquiv (x ⊗ y) = x ⊗ y` in `W^{⊗2}`, over any field.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem tensorSquare_tmul (x y : W) :
    (TensorPower.tensorSquareEquiv (F := F) (W := W)) (x ⊗ₜ y) = tprod F ![x, y] := by
  simp only [TensorPower.tensorSquareEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply']
  refine (tensorPowerMul_tmul_tprod _ _).trans ?_
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The inverse of `tensorSquareEquiv` on a pure tensor of `W^{⊗2}`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem tensorSquare_symm_tprod (f : Fin 2 → W) :
    (TensorPower.tensorSquareEquiv (F := F) (W := W)).symm (tprod F f) = f 0 ⊗ₜ f 1 := by
  rw [LinearEquiv.symm_apply_eq, tensorSquare_tmul]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The lower of the two factors `i, i + 1` on which the generator `σ_{i+1}` acts.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
def slotLo {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by have := i.isLt; omega⟩

/-- The upper of the two factors `i, i + 1` on which the generator `σ_{i+1}` acts.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
def slotHi {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i + 1, by have := i.isLt; omega⟩

/-- The two factors of a generator are distinct.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem slotLo_ne_slotHi {m : ℕ} (i : Fin (m - 1)) : slotLo i ≠ slotHi i := by
  simp [slotLo, slotHi, Fin.ext_iff]

/-- The tuple `f` with `x` written in place `i` and `y` in place `i + 1`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
def writePair {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) (x y : W) : Fin m → W :=
  Function.update (Function.update f (slotLo i) x) (slotHi i) y

/-- The insertion map `W ⊗ W → W^{⊗m}`, `x ⊗ y ↦ ⨂ f` with `x` put in place `i` and `y` in
place `i + 1`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
noncomputable def insertAt (m : ℕ) (i : Fin (m - 1)) (f : Fin m → W) :
    W ⊗[F] W →ₗ[F] ⨂[F]^m W :=
  TensorProduct.lift <| LinearMap.mk₂ F (fun x y => tprod F (writePair i f x y))
    (fun x x' y => by
      simp only [writePair,
        Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) _ y]
      exact (PiTensorProduct.tprod F).map_update_add _ _ _ _)
    (fun r x y => by
      simp only [writePair,
        Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) _ y]
      exact (PiTensorProduct.tprod F).map_update_smul _ _ _ _)
    (fun x y y' => (PiTensorProduct.tprod F).map_update_add _ _ _ _)
    (fun r x y => (PiTensorProduct.tprod F).map_update_smul _ _ _ _)

/-- The insertion map on a pure tensor `x ⊗ y`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem insertAt_tmul (m : ℕ) (i : Fin (m - 1)) (f : Fin m → W) (x y : W) :
    insertAt (F := F) m i f (x ⊗ₜ y) = tprod F (writePair i f x y) := by
  simp only [insertAt, TensorProduct.lift.tmul]
  rfl

/-- The generator `σ_{i+1}` acts on a pure tensor `⨂ f` by applying `c` to `f i ⊗ f (i + 1)` and
putting the result back in the factors `i, i + 1`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidGeneratorAction_tprod_eq_insertAt (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (m : ℕ)
    (i : Fin (m - 1)) (f : Fin m → W) :
    braidGeneratorAction c m i (tprod F f) =
      insertAt m i f (c (f (slotLo i) ⊗ₜ f (slotHi i))) := by
  have hi' := i.isLt
  simp only [braidGeneratorAction, TensorPower.pairCongr, LinearEquiv.trans_apply,
    TensorPower.cast_tprod, tensorPowerMul_symm_tprod, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, tensorSquare_symm_tprod]
  have hx : ∀ t : W ⊗[F] W,
      TensorPower.cast F W (show (i : ℕ) + 2 + (m - 2 - i) = m by omega)
        (TensorPower.mulEquiv (TensorPower.mulEquiv
          (tprod F (fun k : Fin i => f (Fin.cast (by omega)
          (Fin.castAdd (m - 2 - i) (Fin.castAdd 2 k)))) ⊗ₜ[F]
            TensorPower.tensorSquareEquiv t) ⊗ₜ[F]
          tprod F (fun k : Fin (m - 2 - i) => f (Fin.cast (by omega) (Fin.natAdd (i + 2) k))))) =
        insertAt m i f t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hs, ht]
    | tmul x y =>
      rw [tensorSquare_tmul, tensorPowerMul_tmul_tprod, tensorPowerMul_tmul_tprod,
        TensorPower.cast_tprod, insertAt_tmul]
      congr 1
      funext k
      simp only [Function.comp_apply, finAppend_apply_dite, Fin.val_cast, writePair,
        Function.update_apply, slotLo, slotHi, Fin.ext_iff]
      split_ifs <;> first
        | rfl
        | omega
        | (congr 1; ext; simp; omega)
        | simp_all
  convert hx (c (f (slotLo i) ⊗ₜ f (slotHi i))) using 9 <;> rfl

/-- The insertion map at `i` does not see what stood in the factors `i, i + 1`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem insertAt_writePair {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W) (x y : W) :
    insertAt (F := F) m i (writePair i f x y) = insertAt m i f := by
  refine TensorProduct.ext' fun z w => ?_
  rw [insertAt_tmul, insertAt_tmul]
  congr 1
  funext k
  simp only [writePair, Function.update_apply, slotLo, slotHi, Fin.ext_iff]
  split_ifs <;> rfl

/-- The generator `σ_{i+1}` acts on an element inserted in the factors `i, i + 1` by `c`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidGeneratorAction_insertAt (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    (i : Fin (m - 1)) (f : Fin m → W) (v : W ⊗[F] W) :
    braidGeneratorAction c m i (insertAt m i f v) = insertAt m i f (c v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z w =>
    rw [insertAt_tmul, braidGeneratorAction_tprod_eq_insertAt, insertAt_writePair]
    congr 3
    · simp [writePair, slotLo_ne_slotHi]
    · simp [writePair]

omit [AddCommGroup W] in
/-- Writes into disjoint pairs of factors commute.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem writePair_comm {m : ℕ} {i j : Fin (m - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (f : Fin m → W) (x y z w : W) :
    writePair j (writePair i f x y) z w = writePair i (writePair j f z w) x y := by
  funext k
  simp only [writePair, Function.update_apply, slotLo, slotHi, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The insertion of two elements of `W ⊗ W`, the first in the factors `i, i + 1` and the second
in the factors `j, j + 1`, into `⨂ f`; bilinear when the two pairs are disjoint.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
noncomputable def insertTwoAt {m : ℕ} {i j : Fin (m - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (f : Fin m → W) :
    W ⊗[F] W →ₗ[F] W ⊗[F] W →ₗ[F] ⨂[F]^m W :=
  TensorProduct.lift <| LinearMap.mk₂ F (fun x y => insertAt m j (writePair i f x y))
    (fun x x' y => TensorProduct.ext' fun z w => by
      simp only [LinearMap.add_apply, insertAt_tmul, writePair_comm h]
      simp only [writePair]
      rw [Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) (x + x'),
        Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) x,
        Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) x']
      exact (PiTensorProduct.tprod F).map_update_add _ _ _ _)
    (fun r x y => TensorProduct.ext' fun z w => by
      simp only [LinearMap.smul_apply, insertAt_tmul, writePair_comm h]
      simp only [writePair]
      rw [Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) (r • x),
        Function.update_comm (β := fun _ => W) (slotLo_ne_slotHi i) x]
      exact (PiTensorProduct.tprod F).map_update_smul _ _ _ _)
    (fun x y y' => TensorProduct.ext' fun z w => by
      simp only [LinearMap.add_apply, insertAt_tmul, writePair_comm h]
      simp only [writePair]
      exact (PiTensorProduct.tprod F).map_update_add _ _ _ _)
    (fun r x y => TensorProduct.ext' fun z w => by
      simp only [LinearMap.smul_apply, insertAt_tmul, writePair_comm h]
      simp only [writePair]
      exact (PiTensorProduct.tprod F).map_update_smul _ _ _ _)

/-- `insertTwoAt` with its second argument a pure tensor is an insertion at `i`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem insertTwoAt_tmul_right {m : ℕ} {i j : Fin (m - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (f : Fin m → W) (z w : W) (u : W ⊗[F] W) :
    insertTwoAt (F := F) h f u (z ⊗ₜ w) = insertAt m i (writePair j f z w) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul x y =>
    simp only [insertTwoAt, TensorProduct.lift.tmul, LinearMap.mk₂_apply, insertAt_tmul,
      writePair_comm h]

/-- Far commutation: for `|i - j| ≥ 2` the generators `σ_{i+1}` and `σ_{j+1}` commute on
`W^{⊗m}`, for every automorphism `c` of `W ⊗ W`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidGeneratorAction_comm_of_apart (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    braidGeneratorAction c m i * braidGeneratorAction c m j =
      braidGeneratorAction c m j * braidGeneratorAction c m i := by
  have hR : ∀ (f : Fin m → W) (u v : W ⊗[F] W),
      braidGeneratorAction c m j (insertTwoAt h f u v) = insertTwoAt h f u (c v) := by
    intro f u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul x y =>
      simp only [insertTwoAt, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        braidGeneratorAction_insertAt]
  have hL : ∀ (f : Fin m → W) (u v : W ⊗[F] W),
      braidGeneratorAction c m i (insertTwoAt h f u v) = insertTwoAt h f (c u) v := by
    intro f u v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul z w =>
      rw [insertTwoAt_tmul_right, insertTwoAt_tmul_right, braidGeneratorAction_insertAt]
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.mul_apply]
  have hf : tprod F f =
      insertTwoAt h f (f (slotLo i) ⊗ₜ f (slotHi i)) (f (slotLo j) ⊗ₜ f (slotHi j)) := by
    have hself : ∀ l : Fin (m - 1), writePair l f (f (slotLo l)) (f (slotHi l)) = f := fun l => by
      simp [writePair, Function.update_eq_self]
    simp only [insertTwoAt, TensorProduct.lift.tmul, LinearMap.mk₂_apply, insertAt_tmul,
      hself]
  rw [hf, hR, hL, hL, hR]

/-- For neighbouring generators `j = i + 1`, the insertion of an element of `W ⊗ (W ⊗ W)` into the
factors `i, i + 1, i + 2` of `⨂ f`: `x ⊗ v ↦` the insertion of `v` at `j` into `f` with `x`
written in place `i`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
noncomputable def insertThreeAt {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (f : Fin m → W) : W ⊗[F] (W ⊗[F] W) →ₗ[F] ⨂[F]^m W :=
  have hcomm : ∀ (x y z : W), writePair j (Function.update f (slotLo i) x) y z =
      Function.update (writePair j f y z) (slotLo i) x := fun x y z => by
    funext k
    simp only [writePair, Function.update_apply, slotLo, slotHi, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  TensorProduct.lift
    { toFun := fun x => insertAt m j (Function.update f (slotLo i) x)
      map_add' := fun x x' => TensorProduct.ext' fun y z => by
        simp only [LinearMap.add_apply, insertAt_tmul, hcomm]
        exact (PiTensorProduct.tprod F).map_update_add _ _ _ _
      map_smul' := fun r x => TensorProduct.ext' fun y z => by
        simp only [LinearMap.smul_apply, RingHom.id_apply, insertAt_tmul, hcomm]
        exact (PiTensorProduct.tprod F).map_update_smul _ _ _ _ }

/-- `insertThreeAt` on `x ⊗ v` is the insertion of `v` at `j` with `x` written in place `i`.

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem insertThreeAt_tmul {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (f : Fin m → W) (x : W) (v : W ⊗[F] W) :
    insertThreeAt hij f (x ⊗ₜ v) = insertAt m j (Function.update f (slotLo i) x) v := by
  simp only [insertThreeAt, TensorProduct.lift.tmul]
  rfl

/-- `insertThreeAt` after the associator, on `s ⊗ z`, is the insertion of `s` at `i` with `z`
written in place `i + 2`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem insertThreeAt_assoc_tmul {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (f : Fin m → W) (s : W ⊗[F] W) (z : W) :
    insertThreeAt hij f (TensorProduct.assoc F W W W (s ⊗ₜ z)) =
      insertAt m i (Function.update f (slotHi j) z) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x y =>
    rw [TensorProduct.assoc_tmul, insertThreeAt_tmul, insertAt_tmul, insertAt_tmul]
    congr 1
    funext k
    simp only [writePair, Function.update_apply, slotLo, slotHi, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

/-- For `j = i + 1`, the generators act on an element inserted by `insertThreeAt` as `id ⊗ c`
(the generator at `j`) and as `c ⊗ id` transported along the associator (the generator at `i`).

See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidGeneratorAction_insertThreeAt (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) (f : Fin m → W) (u : W ⊗[F] (W ⊗[F] W)) :
    braidGeneratorAction c m j (insertThreeAt hij f u) =
        insertThreeAt hij f (c.toLinearMap.lTensor W u) ∧
      braidGeneratorAction c m i (insertThreeAt hij f u) =
        insertThreeAt hij f ((TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) u) := by
  constructor
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x v =>
      rw [insertThreeAt_tmul, braidGeneratorAction_insertAt, LinearMap.lTensor_tmul,
        insertThreeAt_tmul]
      rfl
  · obtain ⟨s', rfl⟩ := (TensorProduct.assoc F W W W).surjective u
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul s z =>
      rw [insertThreeAt_assoc_tmul, braidGeneratorAction_insertAt, LinearMap.rTensor_tmul,
        insertThreeAt_assoc_tmul]
      rfl

/-- The Yang–Baxter equation for `c` in the form `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `W^{⊗3}`, with
`B₁₂ = pairCongr c 0 1` and `B₂₃ = pairCongr c 1 0`, gives it on `W ⊗ (W ⊗ W)`, with `c ⊗ id`
transported along the associator and `id ⊗ c`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem yangBaxter_assoc_of_pairCongr (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (hc : TensorPower.pairCongr c 0 1 * TensorPower.pairCongr c 1 0 *
        TensorPower.pairCongr c 0 1 =
      TensorPower.pairCongr c 1 0 * TensorPower.pairCongr c 0 1 *
        TensorPower.pairCongr c 1 0) :
    (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) * c.toLinearMap.lTensor W *
        (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) =
      c.toLinearMap.lTensor W * (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) *
        c.toLinearMap.lTensor W := by
  have castSelf : ∀ {n : ℕ} (h : n = n) (w : ⨂[F]^n W), TensorPower.cast F W h w = w :=
    fun h w => by rw [TensorPower.cast_refl]; rfl
  have hij : ((⟨1, by decide⟩ : Fin (3 - 1)) : ℕ) = (⟨0, by decide⟩ : Fin (3 - 1)) + 1 := rfl
  have e0 : ∀ w, braidGeneratorAction c 3 ⟨0, by decide⟩ w = TensorPower.pairCongr c 0 1 w :=
    fun w => (castSelf _ _).trans (congrArg (TensorPower.pairCongr c 0 1) (castSelf _ w))
  have e1 : ∀ w, braidGeneratorAction c 3 ⟨1, by decide⟩ w = TensorPower.pairCongr c 1 0 w :=
    fun w => (castSelf _ _).trans (congrArg (TensorPower.pairCongr c 1 0) (castSelf _ w))
  let T := insertThreeAt (F := F) hij (fun _ => (0 : W))
  let E : W ⊗[F] (W ⊗[F] W) ≃ₗ[F] ⨂[F]^(1 + 2) W :=
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0).symm
      TensorPower.tensorSquareEquiv).trans TensorPower.mulEquiv
  have hTE : ∀ u, T u = E u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      | tmul y z =>
        simp only [T, E, insertThreeAt_tmul, insertAt_tmul, LinearEquiv.trans_apply,
          TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_symm_apply',
          tensorSquare_tmul, tensorPowerMul_tmul_tprod]
        congr 1
        funext k
        fin_cases k <;> rfl
  refine LinearMap.ext fun u => E.injective ?_
  have hT := braidGeneratorAction_insertThreeAt c hij (fun _ => (0 : W))
  rw [← hTE, ← hTE]
  simp only [Module.End.mul_apply]
  rw [← (hT _).2, ← (hT _).1, ← (hT _).2, ← (hT _).1, ← (hT _).2, ← (hT _).1, e0, e1, e0, e1,
    e0, e1]
  exact LinearEquiv.congr_fun hc (T u)

/-- Under the hypothesis that the braiding `c` satisfies the Yang–Baxter equation
(`B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `W^{⊗3}`, `B₁₂ = pairCongr c 0 1`, `B₂₃ = pairCongr c 1 0`),
every relator of `(CoxeterMatrix.A (m - 1)).braidRelationsSet` acts trivially under
`braidWordHom c m` for every `m`, so the side condition of `braidGroupRepresentation`
holds and `braidGroupRepresentation c m` is defined, `τ : B_m → Aut(W^{⊗m})`,
`τ(σ_i) = id^{⊗(i-1)} ⊗ c ⊗ id^{⊗(m-i-1)}`. It holds over any field and any module `W`, with `c` a
linear automorphism; the source's `τ` is the case `W = M(λ)`, `c = B`; the Yang–Baxter equation in
this form is the one hypothesis.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidWordHom_braidRelationsSet_of_yangBaxter
    (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (hc : TensorPower.pairCongr c 0 1 * TensorPower.pairCongr c 1 0 *
        TensorPower.pairCongr c 0 1 =
      TensorPower.pairCongr c 1 0 * TensorPower.pairCongr c 0 1 *
        TensorPower.pairCongr c 1 0)
    (m : ℕ) :
    ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1 := by
  have hY := yangBaxter_assoc_of_pairCongr c hc
  have hsucc : ∀ {i j : Fin (m - 1)}, (j : ℕ) = i + 1 →
      braidGeneratorAction c m i * braidGeneratorAction c m j * braidGeneratorAction c m i =
        braidGeneratorAction c m j * braidGeneratorAction c m i * braidGeneratorAction c m j := by
    intro i j hij
    refine LinearEquiv.toLinearMap_injective
      (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.mul_apply]
    have hf : tprod F f = insertThreeAt hij f (f (slotLo i) ⊗ₜ (f (slotLo j) ⊗ₜ f (slotHi j))) := by
      rw [insertThreeAt_tmul, insertAt_tmul]
      congr 1
      funext k
      simp only [writePair, Function.update_apply, slotLo, slotHi, Fin.ext_iff]
      split_ifs with h1 h2 h3 <;> first
        | (congr 1; ext; omega)
        | rfl
    rw [hf]
    simp only [(braidGeneratorAction_insertThreeAt c hij f _).1,
      (braidGeneratorAction_insertThreeAt c hij f _).2]
    congr 1
    exact LinearMap.congr_fun hY _
  rintro _ ⟨⟨i, i'⟩, rfl⟩
  rw [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    mul_inv_eq_one, map_list_prod, map_list_prod, List.map_map, List.map_map]
  unfold CoxeterSystem.braidWord
  by_cases h0 : i = i'
  · subst h0
    rfl
  by_cases h1 : (i' : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i'
  · have hM : (CoxeterMatrix.A (m - 1)) i i' = 3 := by
      simp [CoxeterMatrix.A, h0, h1]
    have hM' : (CoxeterMatrix.A (m - 1)) i' i = 3 := by
      simp [CoxeterMatrix.A, Ne.symm h0, h1.symm]
    rw [hM, hM']
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Function.comp_apply, braidWordHom, FreeGroup.lift_apply_of, mul_one]
    rw [← mul_assoc, ← mul_assoc]
    rcases h1 with h1 | h1
    · exact hsucc h1.symm
    · exact (hsucc h1.symm).symm
  · have hM : (CoxeterMatrix.A (m - 1)) i i' = 2 := by
      simp [CoxeterMatrix.A, h0, h1]
    have hM' : (CoxeterMatrix.A (m - 1)) i' i = 2 := by
      simp [CoxeterMatrix.A, Ne.symm h0, h1, or_comm]
    rw [hM, hM']
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Function.comp_apply, braidWordHom, FreeGroup.lift_apply_of, mul_one]
    have h0' : (i : ℕ) ≠ i' := fun h => h0 (Fin.ext h)
    exact braidGeneratorAction_comm_of_apart c (by omega)

end ArtinRelations

section ArtinRelationsTwiceFlip

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The braiding `c = 2 · flip` satisfies the Yang–Baxter equation in the form that
`braidWordHom_braidRelationsSet_of_yangBaxter` takes (`B₁₂ = pairCongr c 0 1`,
`B₂₃ = pairCongr c 1 0` on `W^{⊗3}`): the hypothesis of that statement is met by an explicit braiding.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem twiceFlip_pairCongr_yangBaxter :
    TensorPower.pairCongr (twiceFlip (W := W)) 0 1 * TensorPower.pairCongr twiceFlip 1 0 *
        TensorPower.pairCongr twiceFlip 0 1 =
      TensorPower.pairCongr twiceFlip 1 0 * TensorPower.pairCongr twiceFlip 0 1 *
        TensorPower.pairCongr twiceFlip 1 0 := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, LinearEquiv.mul_apply]
  rw [hx]
  simp only [pairCongr_twiceFlip, map_smul, smul_smul]

/-- For `c = 2 · flip` on `W^{⊗4}`, the representation of `B_4` that
`braidWordHom_braidRelationsSet_of_yangBaxter` makes available sends `σ_2` to `c` on
the middle factors: `τ(σ_2)(w ⊗ x ⊗ y ⊗ z) = 2 · w ⊗ y ⊗ x ⊗ z` (not the identity, not `c` on
another pair of factors).
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §7.3.3, unnumbered.
Catalogue: qt-con-braid-group-representation-from-a-braiding-r-matrix-acting-o. -/
theorem braidGroupRepresentation_four_twiceFlip (w x y z : W) :
    braidGroupRepresentation twiceFlip 4
        (braidWordHom_braidRelationsSet_of_yangBaxter twiceFlip
          twiceFlip_pairCongr_yangBaxter 4)
        (BraidGroup.sigma ⟨1, by decide⟩) (tprod ℚ ![w, x, y, z]) =
      (2 : ℚ) • tprod ℚ ![w, y, x, z] := by
  change braidGeneratorAction twiceFlip 4 ⟨1, by decide⟩ (tprod ℚ ![w, x, y, z]) = _
  rw [braidGeneratorAction_tprod_eq_insertAt, twiceFlip_tmul, map_smul, insertAt_tmul]
  congr 2
  funext k
  fin_cases k <;> rfl

end ArtinRelationsTwiceFlip

end QuantumGroup.RMatrixSanity
