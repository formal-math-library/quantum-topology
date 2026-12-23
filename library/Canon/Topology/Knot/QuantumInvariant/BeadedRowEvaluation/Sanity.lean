import Canon.Topology.Knot.QuantumInvariant.BeadedRowEvaluation
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the row-by-row evaluation of beaded diagrams

The evaluation is computed for the circle, a circle with a bead on either strand, the two curls,
a curl with a bead, two circles side by side, two beads on one strand, a single maximum and the
zigzag, for arbitrary evaluation data; it is shown to compose under stacking and to take its
stated default exactly on the lists of rows that are not diagrams from `a` to `d` strands. The
data of the Kauffman bracket over any commutative ring with a unit `A` give the loop value
`-A² - A⁻²`, the factors `-A^{∓3}` of the two curls and the identity for the zigzag; two sets of
data over `ℤ` give numbers.

The file `SanityAgreement` compares the evaluation with `QuantumLink.BeadedTangleData.value`, the
evaluation of closed diagrams whose rows list all their pieces, on the unknot and its curls.
-/

noncomputable section

open TensorProduct

namespace BeadedDiagram.RowEvaluationSanity

section Evaluation

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {B : Type*}

/-- On a pure tensor, the inverse of `W^{⊗2} ≃ W ⊗ W` is the product of the two one-fold
tensors. -/
theorem powerTwoEquiv_symm_tmul (x y : W) :
    (powerTwoEquiv k W).symm (x ⊗ₜ y) =
      TensorPower.mulEquiv ((powerOneEquiv k W).symm x ⊗ₜ (powerOneEquiv k W).symm y) := by
  simp only [powerTwoEquiv, LinearEquiv.symm_trans_apply, TensorProduct.congr_symm_tmul,
    LinearEquiv.symm_symm]

/-- Multiplying a tensor by the unit `1` of `W^{⊗0}` on the right gives it back. -/
theorem mulEquiv_tmul_one {n : ℕ} (x : ⨂[k]^n W) :
    (TensorPower.mulEquiv (x ⊗ₜ[k] TensorPower.algebraMap₀ (M := W) (1 : k)) :
      ⨂[k]^(n + 0) W) = x := by
  have h1 := TensorPower.mul_one (R := k) (M := W) x
  rw [TensorPower.gMul_def, ← TensorPower.algebraMap₀_one] at h1
  exact (DFunLike.congr_fun (TensorPower.cast_refl (R := k) (M := W) (i := n) (add_zero n))
    _).symm.trans h1

/-- Multiplying a tensor by the unit `1` of `W^{⊗0}` on the left gives it back. -/
theorem cast_mulEquiv_one_tmul {n : ℕ} (x : ⨂[k]^n W) :
    TensorPower.cast k W (zero_add n)
      (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k] x)) = x := by
  have h1 := TensorPower.one_mul (R := k) (M := W) x
  rwa [TensorPower.gMul_def, ← TensorPower.algebraMap₀_one] at h1

variable (Xp Xm : Module.End k (W ⊗[k] W)) (c : W ⊗[k] W) (e : W ⊗[k] W →ₗ[k] k)
  (β : B → Module.End k W)

/-- The map of a row on a product `u ⊗ x ⊗ y`: the piece acts on the middle factor. -/
theorem rowMap_apply (l : ℕ) (p : Piece B) (r : ℕ) (u : ⨂[k]^l W) (x : ⨂[k]^p.numAbove W)
    (y : ⨂[k]^r W) :
    rowMap Xp Xm c e β l p r (TensorPower.mulEquiv (u ⊗ₜ TensorPower.mulEquiv (x ⊗ₜ y))) =
      TensorPower.mulEquiv (u ⊗ₜ TensorPower.mulEquiv (pieceMap Xp Xm c e β p x ⊗ₜ y)) := by
  simp only [rowMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]

/-- The empty diagram on `a` strands evaluates to the identity. -/
theorem rowEvaluation_nil (a : ℕ) : rowEvaluation Xp Xm c e β [] a a = LinearMap.id := by
  rw [rowEvaluation, dif_pos rfl, TensorPower.cast_refl]
  rfl

/-- The stated default: the empty diagram has no evaluation from `a` strands to `d ≠ a`
strands, and `rowEvaluation` is `0` there. -/
theorem rowEvaluation_nil_of_ne {a d : ℕ} (h : a ≠ d) : rowEvaluation Xp Xm c e β [] a d = 0 := by
  rw [rowEvaluation, dif_neg h]

/-- The stated default: if the first row needs more strands than enter the diagram, there
is no evaluation, and `rowEvaluation` is `0`. -/
theorem rowEvaluation_cons_of_lt {l : ℕ} {p : Piece B} (D : List (ℕ × Piece B)) {a : ℕ} (d : ℕ)
    (h : a < l + p.numAbove) : rowEvaluation Xp Xm c e β ((l, p) :: D) a d = 0 := by
  rw [rowEvaluation, dif_neg (by omega)]

/-- The evaluation of a diagram whose first row holds `p` with `l` strands on its left and
`r` on its right: the map `id^{⊗l} ⊗ φ ⊗ id^{⊗r}` of that row, followed by the evaluation of the
other rows. -/
theorem rowEvaluation_cons (l : ℕ) (p : Piece B) (D : List (ℕ × Piece B)) (r d : ℕ) :
    rowEvaluation Xp Xm c e β ((l, p) :: D) (l + (p.numAbove + r)) d =
      rowEvaluation Xp Xm c e β D (l + (p.numBelow + r)) d ∘ₗ rowMap Xp Xm c e β l p r := by
  have key (r' : ℕ) (hr : r' = r) (h : l + (p.numAbove + r) = l + (p.numAbove + r')) :
      rowEvaluation Xp Xm c e β D (l + (p.numBelow + r')) d ∘ₗ rowMap Xp Xm c e β l p r' ∘ₗ
        (TensorPower.cast k W h).toLinearMap =
      rowEvaluation Xp Xm c e β D (l + (p.numBelow + r)) d ∘ₗ rowMap Xp Xm c e β l p r := by
    subst hr
    rw [TensorPower.cast_refl]
    rfl
  rw [rowEvaluation, dif_pos (by omega)]
  exact key _ (by omega) _


/-- The value of a closed diagram: the image of `1` under its evaluation, read in `k`. -/
abbrev closedValue (D : List (ℕ × Piece B)) : k :=
  TensorPower.algebraMap₀.symm (rowEvaluation Xp Xm c e β D 0 0 (TensorPower.algebraMap₀ 1))

/-- In degree `0`, the units on both sides of a tensor may be dropped. -/
theorem one_tmul_tmul_one_zero (x : ⨂[k]^0 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k]
      (TensorPower.mulEquiv (x ⊗ₜ[k] TensorPower.algebraMap₀ (M := W) (1 : k)) : ⨂[k]^0 W)) :
        ⨂[k]^0 W) = x := by
  rw [mulEquiv_tmul_one]
  have h := cast_mulEquiv_one_tmul x
  rwa [TensorPower.cast_refl] at h

/-- In degree `1`, the units on both sides of a tensor may be dropped. -/
theorem one_tmul_tmul_one_one (x : ⨂[k]^1 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k]
      (TensorPower.mulEquiv (x ⊗ₜ[k] TensorPower.algebraMap₀ (M := W) (1 : k)) : ⨂[k]^1 W)) :
        ⨂[k]^1 W) = x := by
  rw [mulEquiv_tmul_one]
  have h := cast_mulEquiv_one_tmul x
  rwa [TensorPower.cast_refl] at h

/-- In degree `2`, the units on both sides of a tensor may be dropped. -/
theorem one_tmul_tmul_one_two (x : ⨂[k]^2 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k]
      (TensorPower.mulEquiv (x ⊗ₜ[k] TensorPower.algebraMap₀ (M := W) (1 : k)) : ⨂[k]^2 W)) :
        ⨂[k]^2 W) = x := by
  rw [mulEquiv_tmul_one]
  have h := cast_mulEquiv_one_tmul x
  rwa [TensorPower.cast_refl] at h


/-- A row that holds only a maximum sends `1` to `c`. -/
theorem rowMap_max (x : ⨂[k]^0 W) :
    (rowMap Xp Xm c e β 0 (.max : Piece B) 0 x : ⨂[k]^2 W) =
      TensorPower.algebraMap₀.symm x • (powerTwoEquiv k W).symm c := by
  have h := rowMap_apply Xp Xm c e β 0 (.max : Piece B) 0 (TensorPower.algebraMap₀ 1) x
    (TensorPower.algebraMap₀ 1)
  have h1 := one_tmul_tmul_one_zero x
  have h2 := one_tmul_tmul_one_two (k := k) (W := W)
    (TensorPower.algebraMap₀.symm x • (powerTwoEquiv k W).symm c)
  exact (congrArg (rowMap Xp Xm c e β 0 (.max : Piece B) 0) h1).symm.trans (h.trans h2)

/-- A row that holds only a minimum applies `e`. -/
theorem rowMap_min (z : W ⊗[k] W) :
    (rowMap Xp Xm c e β 0 (.min : Piece B) 0 ((powerTwoEquiv k W).symm z) : ⨂[k]^0 W) =
      TensorPower.algebraMap₀ (e z) := by
  have h := rowMap_apply Xp Xm c e β 0 (.min : Piece B) 0 (TensorPower.algebraMap₀ 1)
    ((powerTwoEquiv k W).symm z) (TensorPower.algebraMap₀ 1)
  have h1 := one_tmul_tmul_one_two ((powerTwoEquiv k W).symm z)
  have h2 := one_tmul_tmul_one_zero (k := k) (W := W)
    (TensorPower.algebraMap₀ (e ((powerTwoEquiv k W) ((powerTwoEquiv k W).symm z))))
  refine ((congrArg (rowMap Xp Xm c e β 0 (.min : Piece B) 0) h1).symm.trans (h.trans h2)).trans ?_
  rw [LinearEquiv.apply_symm_apply]


/-- A row that holds only a bead applies the endomorphism of its label. -/
theorem rowMap_bead (b : B) (w : W) :
    (rowMap Xp Xm c e β 0 (.bead b : Piece B) 0 ((powerOneEquiv k W).symm w) : ⨂[k]^1 W) =
      (powerOneEquiv k W).symm (β b w) := by
  have h := rowMap_apply Xp Xm c e β 0 (.bead b : Piece B) 0 (TensorPower.algebraMap₀ 1)
    ((powerOneEquiv k W).symm w) (TensorPower.algebraMap₀ 1)
  have h1 := one_tmul_tmul_one_one ((powerOneEquiv k W).symm w)
  have h2 := one_tmul_tmul_one_one (k := k) (W := W)
    ((powerOneEquiv k W).symm (β b ((powerOneEquiv k W) ((powerOneEquiv k W).symm w))))
  refine ((congrArg (rowMap Xp Xm c e β 0 (.bead b : Piece B) 0) h1).symm.trans
    (h.trans h2)).trans ?_
  rw [LinearEquiv.apply_symm_apply]


/-- A row that holds only a crossing applies `Xp` if its upper left strand passes over and
`Xm` if it passes under. -/
theorem rowMap_crossing (s : Bool) (z : W ⊗[k] W) :
    (rowMap Xp Xm c e β 0 (.crossing s : Piece B) 0 ((powerTwoEquiv k W).symm z) : ⨂[k]^2 W) =
      (powerTwoEquiv k W).symm (cond s Xp Xm z) := by
  have h1 := one_tmul_tmul_one_two ((powerTwoEquiv k W).symm z)
  cases s
  · have h := rowMap_apply Xp Xm c e β 0 (.crossing false : Piece B) 0 (TensorPower.algebraMap₀ 1)
      ((powerTwoEquiv k W).symm z) (TensorPower.algebraMap₀ 1)
    have h2 := one_tmul_tmul_one_two (k := k) (W := W)
      ((powerTwoEquiv k W).symm (Xm ((powerTwoEquiv k W) ((powerTwoEquiv k W).symm z))))
    refine ((congrArg (rowMap Xp Xm c e β 0 (.crossing false : Piece B) 0) h1).symm.trans
      (h.trans h2)).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · have h := rowMap_apply Xp Xm c e β 0 (.crossing true : Piece B) 0 (TensorPower.algebraMap₀ 1)
      ((powerTwoEquiv k W).symm z) (TensorPower.algebraMap₀ 1)
    have h2 := one_tmul_tmul_one_two (k := k) (W := W)
      ((powerTwoEquiv k W).symm (Xp ((powerTwoEquiv k W) ((powerTwoEquiv k W).symm z))))
    refine ((congrArg (rowMap Xp Xm c e β 0 (.crossing true : Piece B) 0) h1).symm.trans
      (h.trans h2)).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl

/-- In degree `2`, the unit on the left of a tensor may be dropped. -/
theorem one_tmul_two (t : ⨂[k]^2 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k] t) : ⨂[k]^2 W) = t := by
  have h := cast_mulEquiv_one_tmul t
  rwa [TensorPower.cast_refl] at h

/-- A bead on the first of two strands acts on the first factor. -/
theorem rowMap_bead_left (b : B) (z : W ⊗[k] W) :
    (rowMap Xp Xm c e β 0 (.bead b : Piece B) 1 ((powerTwoEquiv k W).symm z) : ⨂[k]^2 W) =
      (powerTwoEquiv k W).symm (TensorProduct.map (β b) LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero (TensorProduct.map _ _), map_zero (powerTwoEquiv k W).symm]
    exact (rowMap Xp Xm c e β 0 (.bead b : Piece B) 1).map_zero
  | tmul x y =>
    have h := rowMap_apply Xp Xm c e β 0 (.bead b : Piece B) 1 (TensorPower.algebraMap₀ 1)
      ((powerOneEquiv k W).symm x) ((powerOneEquiv k W).symm y)
    have h1 := one_tmul_two (k := k) (W := W)
      (TensorPower.mulEquiv ((powerOneEquiv k W).symm x ⊗ₜ (powerOneEquiv k W).symm y))
    have h2 := one_tmul_two (k := k) (W := W) (TensorPower.mulEquiv ((powerOneEquiv k W).symm
      (β b ((powerOneEquiv k W) ((powerOneEquiv k W).symm x))) ⊗ₜ (powerOneEquiv k W).symm y))
    rw [powerTwoEquiv_symm_tmul, TensorProduct.map_tmul, powerTwoEquiv_symm_tmul,
      LinearMap.id_apply]
    refine ((congrArg (rowMap Xp Xm c e β 0 (.bead b : Piece B) 1) h1).symm.trans
      (h.trans h2)).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  | add x y hx hy =>
    rw [map_add (powerTwoEquiv k W).symm, map_add (TensorProduct.map _ _),
      map_add (powerTwoEquiv k W).symm, ← hx, ← hy]
    exact (rowMap Xp Xm c e β 0 (.bead b : Piece B) 1).map_add _ _

/-- A bead on the second of two strands acts on the second factor. -/
theorem rowMap_bead_right (b : B) (z : W ⊗[k] W) :
    (rowMap Xp Xm c e β 1 (.bead b : Piece B) 0 ((powerTwoEquiv k W).symm z) : ⨂[k]^2 W) =
      (powerTwoEquiv k W).symm (TensorProduct.map LinearMap.id (β b) z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero (TensorProduct.map _ _), map_zero (powerTwoEquiv k W).symm]
    exact (rowMap Xp Xm c e β 1 (.bead b : Piece B) 0).map_zero
  | tmul x y =>
    have h := rowMap_apply Xp Xm c e β 1 (.bead b : Piece B) 0 ((powerOneEquiv k W).symm x)
      ((powerOneEquiv k W).symm y) (TensorPower.algebraMap₀ 1)
    have h1 := mulEquiv_tmul_one (k := k) (W := W) ((powerOneEquiv k W).symm y)
    have h2 := mulEquiv_tmul_one (k := k) (W := W) ((powerOneEquiv k W).symm
      (β b ((powerOneEquiv k W) ((powerOneEquiv k W).symm y))))
    rw [powerTwoEquiv_symm_tmul, TensorProduct.map_tmul, powerTwoEquiv_symm_tmul,
      LinearMap.id_apply]
    refine ((congrArg (fun t => rowMap Xp Xm c e β 1 (.bead b : Piece B) 0
      (TensorPower.mulEquiv ((powerOneEquiv k W).symm x ⊗ₜ t))) h1).symm.trans
      (h.trans (congrArg (fun t => TensorPower.mulEquiv ((powerOneEquiv k W).symm x ⊗ₜ t))
        h2))).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  | add x y hx hy =>
    rw [map_add (powerTwoEquiv k W).symm, map_add (TensorProduct.map _ _),
      map_add (powerTwoEquiv k W).symm, ← hx, ← hy]
    exact (rowMap Xp Xm c e β 1 (.bead b : Piece B) 0).map_add _ _


/-- A maximum to the right of two strands puts `c` after them. -/
theorem rowMap_max_right (x : ⨂[k]^2 W) :
    (rowMap Xp Xm c e β 2 (.max : Piece B) 0 x : ⨂[k]^4 W) =
      TensorPower.mulEquiv (x ⊗ₜ (powerTwoEquiv k W).symm c) := by
  have h := rowMap_apply Xp Xm c e β 2 (.max : Piece B) 0 x (TensorPower.algebraMap₀ 1)
    (TensorPower.algebraMap₀ 1)
  have h0 := mulEquiv_tmul_one (k := k) (W := W) (TensorPower.algebraMap₀ (M := W) (1 : k))
  have h1 := mulEquiv_tmul_one (k := k) (W := W) x
  have h2 := mulEquiv_tmul_one (k := k) (W := W)
    ((TensorPower.algebraMap₀.symm (TensorPower.algebraMap₀ (M := W) (1 : k))) •
      (powerTwoEquiv k W).symm c)
  refine ((congrArg (rowMap Xp Xm c e β 2 (.max : Piece B) 0)
    ((congrArg (fun t => TensorPower.mulEquiv (x ⊗ₜ[k] t)) h0).trans h1)).symm.trans
    (h.trans (congrArg (fun t => TensorPower.mulEquiv (x ⊗ₜ[k] t)) h2))).trans ?_
  rw [LinearEquiv.symm_apply_apply, one_smul]
  rfl

/-- A minimum that closes the last two of four strands applies `e` to the last two factors. -/
theorem rowMap_min_right (x : ⨂[k]^2 W) (z : W ⊗[k] W) :
    (rowMap Xp Xm c e β 2 (.min : Piece B) 0
      (TensorPower.mulEquiv (x ⊗ₜ (powerTwoEquiv k W).symm z) : ⨂[k]^4 W) : ⨂[k]^2 W) =
      e z • x := by
  have h := rowMap_apply Xp Xm c e β 2 (.min : Piece B) 0 x ((powerTwoEquiv k W).symm z)
    (TensorPower.algebraMap₀ 1)
  have h1 := mulEquiv_tmul_one (k := k) (W := W) ((powerTwoEquiv k W).symm z)
  have h2 := mulEquiv_tmul_one (k := k) (W := W)
    (TensorPower.algebraMap₀ (M := W) (e ((powerTwoEquiv k W) ((powerTwoEquiv k W).symm z))))
  refine ((congrArg (fun t => rowMap Xp Xm c e β 2 (.min : Piece B) 0
    (TensorPower.mulEquiv (x ⊗ₜ[k] t))) h1).symm.trans
    (h.trans (congrArg (fun t => TensorPower.mulEquiv (x ⊗ₜ[k] t)) h2))).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  have h3 : (TensorPower.algebraMap₀ (M := W) (e z) : ⨂[k]^0 W) =
      e z • TensorPower.algebraMap₀ (M := W) (1 : k) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have h4 : (TensorPower.mulEquiv (x ⊗ₜ[k] (e z • TensorPower.algebraMap₀ (M := W) (1 : k))) :
      ⨂[k]^(2 + 0) W) = e z • x := by
    rw [TensorProduct.tmul_smul, map_smul, mulEquiv_tmul_one]
  exact (congrArg (fun t => TensorPower.mulEquiv (x ⊗ₜ[k] t)) h3).trans h4


/-- The empty diagram evaluates to the identity, on elements. -/
theorem eval_nil {a : ℕ} (x : ⨂[k]^a W) : rowEvaluation Xp Xm c e β [] a a x = x :=
  LinearMap.congr_fun (rowEvaluation_nil Xp Xm c e β a) x

/-- A first row that holds a maximum and no strand, on elements. -/
theorem eval_max (D : List (ℕ × Piece B)) (d : ℕ) (x : ⨂[k]^0 W) :
    rowEvaluation Xp Xm c e β ((0, .max) :: D) 0 d x =
      rowEvaluation Xp Xm c e β D 2 d
        (TensorPower.algebraMap₀.symm x • (powerTwoEquiv k W).symm c) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 0 (.max : Piece B) D 0 d) x).trans
    (congrArg (rowEvaluation Xp Xm c e β D 2 d) (rowMap_max Xp Xm c e β x))

/-- A first row that holds a minimum closing both strands, on elements. -/
theorem eval_min (D : List (ℕ × Piece B)) (d : ℕ) (z : W ⊗[k] W) :
    rowEvaluation Xp Xm c e β ((0, .min) :: D) 2 d ((powerTwoEquiv k W).symm z) =
      rowEvaluation Xp Xm c e β D 0 d (TensorPower.algebraMap₀ (e z)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 0 (.min : Piece B) D 0 d) _).trans
    (congrArg (rowEvaluation Xp Xm c e β D 0 d) (rowMap_min Xp Xm c e β z))

/-- A first row that holds a crossing of both strands, on elements. -/
theorem eval_crossing (s : Bool) (D : List (ℕ × Piece B)) (d : ℕ) (z : W ⊗[k] W) :
    rowEvaluation Xp Xm c e β ((0, .crossing s) :: D) 2 d ((powerTwoEquiv k W).symm z) =
      rowEvaluation Xp Xm c e β D 2 d ((powerTwoEquiv k W).symm (cond s Xp Xm z)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 0 (.crossing s : Piece B) D 0 d) _).trans
    (congrArg (rowEvaluation Xp Xm c e β D 2 d) (rowMap_crossing Xp Xm c e β s z))

/-- A first row that holds a bead on the only strand, on elements. -/
theorem eval_bead (b : B) (D : List (ℕ × Piece B)) (d : ℕ) (w : W) :
    rowEvaluation Xp Xm c e β ((0, .bead b) :: D) 1 d ((powerOneEquiv k W).symm w) =
      rowEvaluation Xp Xm c e β D 1 d ((powerOneEquiv k W).symm (β b w)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 0 (.bead b : Piece B) D 0 d) _).trans
    (congrArg (rowEvaluation Xp Xm c e β D 1 d) (rowMap_bead Xp Xm c e β b w))

/-- A first row that holds a bead on the first of two strands, on elements. -/
theorem eval_bead_left (b : B) (D : List (ℕ × Piece B)) (d : ℕ) (z : W ⊗[k] W) :
    rowEvaluation Xp Xm c e β ((0, .bead b) :: D) 2 d ((powerTwoEquiv k W).symm z) =
      rowEvaluation Xp Xm c e β D 2 d
        ((powerTwoEquiv k W).symm (TensorProduct.map (β b) LinearMap.id z)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 0 (.bead b : Piece B) D 1 d) _).trans
    (congrArg (rowEvaluation Xp Xm c e β D 2 d) (rowMap_bead_left Xp Xm c e β b z))

/-- A first row that holds a bead on the second of two strands, on elements. -/
theorem eval_bead_right (b : B) (D : List (ℕ × Piece B)) (d : ℕ) (z : W ⊗[k] W) :
    rowEvaluation Xp Xm c e β ((1, .bead b) :: D) 2 d ((powerTwoEquiv k W).symm z) =
      rowEvaluation Xp Xm c e β D 2 d
        ((powerTwoEquiv k W).symm (TensorProduct.map LinearMap.id (β b) z)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 1 (.bead b : Piece B) D 0 d) _).trans
    (congrArg (rowEvaluation Xp Xm c e β D 2 d) (rowMap_bead_right Xp Xm c e β b z))

/-- A first row that holds a maximum to the right of two strands, on elements. -/
theorem eval_max_right (D : List (ℕ × Piece B)) (d : ℕ) (x : ⨂[k]^2 W) :
    rowEvaluation Xp Xm c e β ((2, .max) :: D) 2 d x =
      rowEvaluation Xp Xm c e β D 4 d (TensorPower.mulEquiv (x ⊗ₜ (powerTwoEquiv k W).symm c)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 2 (.max : Piece B) D 0 d) x).trans
    (congrArg (rowEvaluation Xp Xm c e β D 4 d) (rowMap_max_right Xp Xm c e β x))

/-- A first row that holds a minimum closing the last two of four strands, on elements. -/
theorem eval_min_right (D : List (ℕ × Piece B)) (d : ℕ) (x : ⨂[k]^2 W) (z : W ⊗[k] W) :
    rowEvaluation Xp Xm c e β ((2, .min) :: D) 4 d
        (TensorPower.mulEquiv (x ⊗ₜ (powerTwoEquiv k W).symm z)) =
      rowEvaluation Xp Xm c e β D 2 d (e z • x) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 2 (.min : Piece B) D 0 d) _).trans
    (congrArg (rowEvaluation Xp Xm c e β D 2 d) (rowMap_min_right Xp Xm c e β x z))

/-- Value: a circle, a maximum closed by a minimum, evaluates to `e c`. -/
theorem closedValue_circle : closedValue Xp Xm c e β [(0, .max), (0, .min)] = e c := by
  rw [closedValue, eval_max, LinearEquiv.symm_apply_apply, one_smul, eval_min, eval_nil,
    LinearEquiv.symm_apply_apply]

/-- Value: a circle with a bead on its left strand evaluates to `e ((β b ⊗ id) c)`. -/
theorem closedValue_bead_left (b : B) :
    closedValue Xp Xm c e β [(0, .max), (0, .bead b), (0, .min)] =
      e (TensorProduct.map (β b) LinearMap.id c) := by
  rw [closedValue, eval_max, LinearEquiv.symm_apply_apply, one_smul, eval_bead_left, eval_min,
    eval_nil, LinearEquiv.symm_apply_apply]

/-- Value: a circle with a bead on its right strand evaluates to `e ((id ⊗ β b) c)`. The
position of the piece in its row decides on which factor it acts. -/
theorem closedValue_bead_right (b : B) :
    closedValue Xp Xm c e β [(0, .max), (1, .bead b), (0, .min)] =
      e (TensorProduct.map LinearMap.id (β b) c) := by
  rw [closedValue, eval_max, LinearEquiv.symm_apply_apply, one_smul, eval_bead_right, eval_min,
    eval_nil, LinearEquiv.symm_apply_apply]

/-- Value: a curl, a maximum whose two feet cross before a minimum closes them, evaluates
to `e (Xp c)` or `e (Xm c)` according to the kind of the crossing. -/
theorem closedValue_kink (s : Bool) :
    closedValue Xp Xm c e β [(0, .max), (0, .crossing s), (0, .min)] = e (cond s Xp Xm c) := by
  rw [closedValue, eval_max, LinearEquiv.symm_apply_apply, one_smul, eval_crossing, eval_min,
    eval_nil, LinearEquiv.symm_apply_apply]

/-- Value: a curl with a bead above its crossing evaluates to `e (X ((β b ⊗ id) c))`, where `X`
is `Xp` or `Xm`: the maximum acts first, then the bead, then the crossing, then the minimum. -/
theorem closedValue_bead_kink (b : B) (s : Bool) :
    closedValue Xp Xm c e β [(0, .max), (0, .bead b), (0, .crossing s), (0, .min)] =
      e (cond s Xp Xm (TensorProduct.map (β b) LinearMap.id c)) := by
  rw [closedValue, eval_max, LinearEquiv.symm_apply_apply, one_smul, eval_bead_left, eval_crossing,
    eval_min, eval_nil, LinearEquiv.symm_apply_apply]

/-- Value: two circles side by side evaluate to the product `e c * e c`. The second
circle is drawn in the third and fourth positions, with two strands on its left. -/
theorem closedValue_two_circles :
    closedValue Xp Xm c e β [(0, .max), (2, .max), (2, .min), (0, .min)] = e c * e c := by
  rw [closedValue, eval_max, LinearEquiv.symm_apply_apply, one_smul, eval_max_right,
    eval_min_right, map_smul, eval_min, eval_nil, map_smul, LinearEquiv.symm_apply_apply,
    smul_eq_mul]

/-- The top row acts first: two beads on one strand, `b₁` above `b₂`, evaluate to
`β b₂ ∘ β b₁`. -/
theorem rowEvaluation_bead_bead (b₁ b₂ : B) (w : W) :
    rowEvaluation Xp Xm c e β [(0, .bead b₁), (0, .bead b₂)] 1 1 ((powerOneEquiv k W).symm w) =
      (powerOneEquiv k W).symm (β b₂ (β b₁ w)) := by
  rw [eval_bead, eval_bead, eval_nil]

/-- A diagram that is not closed: a single maximum, from no end point to two, evaluates
to the map `1 ↦ c`. -/
theorem rowEvaluation_max :
    rowEvaluation Xp Xm c e β [((0, .max) : ℕ × Piece B)] 0 2 (TensorPower.algebraMap₀ 1) =
      (powerTwoEquiv k W).symm c := by
  rw [eval_max, eval_nil, LinearEquiv.symm_apply_apply, one_smul]


/-- In degree `1`, the unit on the left of a tensor may be dropped. -/
theorem one_tmul_one (t : ⨂[k]^1 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k] t) : ⨂[k]^1 W) = t := by
  have h := cast_mulEquiv_one_tmul t
  rwa [TensorPower.cast_refl] at h

/-- In degree `3`, the unit on the left of a tensor may be dropped. -/
theorem one_tmul_three (t : ⨂[k]^3 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) (1 : k) ⊗ₜ[k] t) : ⨂[k]^3 W) = t := by
  have h := cast_mulEquiv_one_tmul t
  rwa [TensorPower.cast_refl] at h

/-- Multiplying a one-fold tensor by a scalar of `W^{⊗0}` on the left is scalar
multiplication. -/
theorem algebraMap₀_tmul_one (r : k) (t : ⨂[k]^1 W) :
    (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W) r ⊗ₜ[k] t) : ⨂[k]^1 W) = r • t := by
  have h := TensorPower.algebraMap₀_mul (R := k) (M := W) r t
  rw [TensorPower.gMul_def, TensorPower.cast_refl] at h
  exact h

/-- The product of three one-fold tensors does not depend on the bracketing. -/
theorem mulEquiv_assoc_one (x y z : ⨂[k]^1 W) :
    (TensorPower.mulEquiv (x ⊗ₜ[k] (TensorPower.mulEquiv (y ⊗ₜ[k] z) : ⨂[k]^2 W)) : ⨂[k]^3 W) =
      TensorPower.mulEquiv ((TensorPower.mulEquiv (x ⊗ₜ[k] y) : ⨂[k]^2 W) ⊗ₜ[k] z) := by
  have h := TensorPower.mul_assoc (R := k) (M := W) x y z
  rw [TensorPower.gMul_def, TensorPower.gMul_def, TensorPower.gMul_def, TensorPower.gMul_def,
    TensorPower.cast_refl] at h
  exact h.symm

/-- A maximum to the right of one strand puts `c` after it. -/
theorem rowMap_max_one (x : ⨂[k]^1 W) :
    (rowMap Xp Xm c e β 1 (.max : Piece B) 0 x : ⨂[k]^3 W) =
      TensorPower.mulEquiv (x ⊗ₜ (powerTwoEquiv k W).symm c) := by
  have h := rowMap_apply Xp Xm c e β 1 (.max : Piece B) 0 x (TensorPower.algebraMap₀ 1)
    (TensorPower.algebraMap₀ 1)
  have h0 := mulEquiv_tmul_one (k := k) (W := W) (TensorPower.algebraMap₀ (M := W) (1 : k))
  have h1 := mulEquiv_tmul_one (k := k) (W := W) x
  have h2 := mulEquiv_tmul_one (k := k) (W := W)
    ((TensorPower.algebraMap₀.symm (TensorPower.algebraMap₀ (M := W) (1 : k))) •
      (powerTwoEquiv k W).symm c)
  refine ((congrArg (rowMap Xp Xm c e β 1 (.max : Piece B) 0)
    ((congrArg (fun t => TensorPower.mulEquiv (x ⊗ₜ[k] t)) h0).trans h1)).symm.trans
    (h.trans (congrArg (fun t => TensorPower.mulEquiv (x ⊗ₜ[k] t)) h2))).trans ?_
  rw [LinearEquiv.symm_apply_apply, one_smul]
  rfl

/-- A minimum that closes the first two of three strands applies `e` to the first two
factors. -/
theorem rowMap_min_left (z : W ⊗[k] W) (y : ⨂[k]^1 W) :
    (rowMap Xp Xm c e β 0 (.min : Piece B) 1
      (TensorPower.mulEquiv ((powerTwoEquiv k W).symm z ⊗ₜ y) : ⨂[k]^3 W) : ⨂[k]^1 W) =
      e z • y := by
  have h := rowMap_apply Xp Xm c e β 0 (.min : Piece B) 1 (TensorPower.algebraMap₀ 1)
    ((powerTwoEquiv k W).symm z) y
  have h1 := one_tmul_three (k := k) (W := W)
    (TensorPower.mulEquiv ((powerTwoEquiv k W).symm z ⊗ₜ y))
  have h2 := one_tmul_one (k := k) (W := W) (TensorPower.mulEquiv (TensorPower.algebraMap₀ (M := W)
    (e ((powerTwoEquiv k W) ((powerTwoEquiv k W).symm z))) ⊗ₜ y))
  refine ((congrArg (rowMap Xp Xm c e β 0 (.min : Piece B) 1) h1).symm.trans
    (h.trans h2)).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact algebraMap₀_tmul_one (e z) y

/-- A first row that holds a maximum to the right of one strand, on elements. -/
theorem eval_max_one (D : List (ℕ × Piece B)) (d : ℕ) (x : ⨂[k]^1 W) :
    rowEvaluation Xp Xm c e β ((1, .max) :: D) 1 d x =
      rowEvaluation Xp Xm c e β D 3 d (TensorPower.mulEquiv (x ⊗ₜ (powerTwoEquiv k W).symm c)) :=
  (LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 1 (.max : Piece B) D 0 d) x).trans
    (congrArg (rowEvaluation Xp Xm c e β D 3 d) (rowMap_max_one Xp Xm c e β x))

/-- A first row that holds a minimum closing the first two of three strands, on elements. -/
theorem eval_min_left (D : List (ℕ × Piece B)) (d : ℕ) (x : W) (t : W ⊗[k] W) :
    rowEvaluation Xp Xm c e β ((0, .min) :: D) 3 d
        (TensorPower.mulEquiv ((powerOneEquiv k W).symm x ⊗ₜ (powerTwoEquiv k W).symm t)) =
      rowEvaluation Xp Xm c e β D 1 d ((powerOneEquiv k W).symm (TensorProduct.lid k W
        (TensorProduct.map e LinearMap.id ((TensorProduct.assoc k W W W).symm (x ⊗ₜ t))))) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, TensorProduct.tmul_zero]
  | tmul u v =>
    have h := LinearMap.congr_fun (rowEvaluation_cons Xp Xm c e β 0 (.min : Piece B) D 1 d)
      (TensorPower.mulEquiv (n := 2) (m := 1)
        ((powerTwoEquiv k W).symm (x ⊗ₜ u) ⊗ₜ (powerOneEquiv k W).symm v))
    rw [powerTwoEquiv_symm_tmul, mulEquiv_assoc_one, ← powerTwoEquiv_symm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lid_tmul, map_smul]
    exact h.trans (congrArg (rowEvaluation Xp Xm c e β D 1 d)
      (rowMap_min_left Xp Xm c e β (x ⊗ₜ u) ((powerOneEquiv k W).symm v)))
  | add s t hs ht =>
    simp only [map_add, TensorProduct.tmul_add, hs, ht]

/-- Value: the zigzag, a strand that turns back at a maximum on its right and then at a
minimum on its left, evaluates to `(e ⊗ id) ∘ (id ⊗ c)`. -/
theorem rowEvaluation_zigzag (x : W) :
    rowEvaluation Xp Xm c e β [(1, .max), (0, .min)] 1 1 ((powerOneEquiv k W).symm x) =
      (powerOneEquiv k W).symm (TensorProduct.lid k W
        (TensorProduct.map e LinearMap.id ((TensorProduct.assoc k W W W).symm (x ⊗ₜ c)))) := by
  rw [eval_max_one, eval_min_left, eval_nil]

end Evaluation


section Stacking

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {B : Type*}
  (Xp Xm : Module.End k (W ⊗[k] W)) (c : W ⊗[k] W) (e : W ⊗[k] W →ₗ[k] k)
  (β : B → Module.End k W)

/-- The number of strands that leave a diagram at the bottom when `a` strands enter it at the
top, if every row fits the strands that reach it. -/
def strandsBelow : List (ℕ × Piece B) → ℕ → Option ℕ
  | [], a => some a
  | (l, p) :: D, a =>
    if l + p.numAbove ≤ a then strandsBelow D (l + (p.numBelow + (a - (l + p.numAbove))))
    else none

/-- The stated default, in general: unless every row fits the strands that reach it and
the last row leaves `d` strands, `rowEvaluation` is `0`. -/
theorem rowEvaluation_eq_zero_of_strandsBelow_ne (D : List (ℕ × Piece B)) (a d : ℕ)
    (h : strandsBelow D a ≠ some d) : rowEvaluation Xp Xm c e β D a d = 0 := by
  induction D generalizing a with
  | nil =>
    refine rowEvaluation_nil_of_ne Xp Xm c e β fun had => h ?_
    rw [strandsBelow, had]
  | cons x D ih =>
    obtain ⟨l, p⟩ := x
    by_cases hfit : l + p.numAbove ≤ a
    · rw [strandsBelow, if_pos hfit] at h
      rw [rowEvaluation, dif_pos hfit, ih _ h, LinearMap.zero_comp]
    · rw [rowEvaluation, dif_neg hfit]

/-- Stacking: if the diagram `D` takes `a` strands to `n` strands, the evaluation of `D`
stacked on `D'` is the evaluation of `D` followed by that of `D'`. -/
theorem rowEvaluation_append (D D' : List (ℕ × Piece B)) (a n d : ℕ)
    (h : strandsBelow D a = some n) :
    rowEvaluation Xp Xm c e β (D ++ D') a d =
      rowEvaluation Xp Xm c e β D' n d ∘ₗ rowEvaluation Xp Xm c e β D a n := by
  induction D generalizing a with
  | nil =>
    rw [strandsBelow, Option.some.injEq] at h
    subst h
    rw [List.nil_append, rowEvaluation_nil, LinearMap.comp_id]
  | cons x D ih =>
    obtain ⟨l, p⟩ := x
    by_cases hfit : l + p.numAbove ≤ a
    · rw [strandsBelow, if_pos hfit] at h
      rw [List.cons_append, rowEvaluation, dif_pos hfit, ih _ h, rowEvaluation.eq_2 (D := D),
        dif_pos hfit, LinearMap.comp_assoc]
    · rw [strandsBelow, if_neg hfit] at h
      exact absurd h (by simp)

end Stacking

section Kauffman

variable {k : Type*} [CommRing k] (A : kˣ)

/-- The maximum of the Kauffman bracket data on `k²`: `A e₀ ⊗ e₁ - A⁻¹ e₁ ⊗ e₀`. -/
def cup : (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  (A : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) -
    ((A⁻¹ : kˣ) : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)

/-- The minimum of the Kauffman bracket data on `k²`: `x ⊗ y ↦ -A x₀ y₁ + A⁻¹ x₁ y₀`. -/
def cap : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] k :=
  (-(A : k)) • (LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1)) +
    ((A⁻¹ : kˣ) : k) •
      (LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0))

/-- The crossings of the Kauffman bracket data: `a • id + b • (cup ∘ cap)`, with `(a, b)` equal to
`(A, A⁻¹)` for the positive crossing and to `(A⁻¹, A)` for the negative one. -/
def smoothing (a b : k) : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  a • LinearMap.id + b • (cap A).smulRight (cup A)

/-- The minimum of the Kauffman bracket data on a pure tensor. -/
theorem cap_tmul (x y : Fin 2 → k) :
    cap A (x ⊗ₜ y) = -(A : k) * (x 0 * y 1) + ((A⁻¹ : kˣ) : k) * (x 1 * y 0) := by
  simp only [cap, Fin.isValue, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, map_tmul, LinearMap.coe_proj, Function.eval, LinearMap.mul'_apply,
    smul_eq_mul, neg_mul]

/-- The loop value of the Kauffman bracket data: `e c = -A² - A⁻²`. -/
theorem cap_cup : cap A (cup A) = -((A : k) ^ 2 + (((A⁻¹ : kˣ) : k)) ^ 2) := by
  simp only [cup, map_sub, map_smul, cap_tmul, Pi.single_apply, smul_eq_mul]
  simp only [↓reduceIte, mul_one, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    Fin.zero_eq_one_iff, mul_zero, add_zero, mul_neg, zero_add, neg_add_rev]
  ring

/-- The value of a closed diagram under the Kauffman bracket data at `A`, with the diagonal
endomorphism `w ↦ b * w` of `k²` for the bead `b`. -/
abbrev kauffmanValue (D : List (ℕ × Piece (Fin 2 → k))) : k :=
  TensorPower.algebraMap₀.symm (rowEvaluation (smoothing A A ((A⁻¹ : kˣ) : k))
    (smoothing A ((A⁻¹ : kˣ) : k) A) (cup A) (cap A) (LinearMap.mulLeft k) D 0 0
    (TensorPower.algebraMap₀ 1))

/-- Example (Kauffman bracket): a circle has value `δ = -A² - A⁻²`. -/
theorem kauffmanValue_circle :
    kauffmanValue A [(0, .max), (0, .min)] = -((A : k) ^ 2 + (((A⁻¹ : kˣ) : k)) ^ 2) :=
  (closedValue_circle _ _ _ _ _).trans (cap_cup A)

/-- Example (Kauffman bracket): two circles side by side have value `δ²`. -/
theorem kauffmanValue_two_circles :
    kauffmanValue A [(0, .max), (2, .max), (2, .min), (0, .min)] =
      ((A : k) ^ 2 + (((A⁻¹ : kˣ) : k)) ^ 2) ^ 2 := by
  refine (closedValue_two_circles _ _ _ _ _).trans ?_
  rw [cap_cup]
  ring

/-- Closing off a crossing `a • id + b • (cup ∘ cap)` applied to a maximum. -/
theorem cap_smoothing_cup (a b : k) :
    cap A (smoothing A a b (cup A)) = a * cap A (cup A) + b * (cap A (cup A) * cap A (cup A)) := by
  simp only [smoothing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]

/-- Example (Kauffman bracket): a curl whose crossing is of the first kind has value
`-A⁻³ δ = A⁻³ (A² + A⁻²)`. The evaluation depends on the blackboard framing. -/
theorem kauffmanValue_kink_true :
    kauffmanValue A [(0, .max), (0, .crossing true), (0, .min)] =
      (((A⁻¹ : kˣ) : k)) ^ 3 * ((A : k) ^ 2 + (((A⁻¹ : kˣ) : k)) ^ 2) := by
  refine (closedValue_kink _ _ _ _ _ true).trans ?_
  rw [cond_true, cap_smoothing_cup, cap_cup]
  linear_combination ((A : k) ^ 3 + (A : k) * (((A⁻¹ : kˣ) : k)) ^ 2) * A.mul_inv

/-- Example (Kauffman bracket): a curl whose crossing is of the second kind has value
`-A³ δ = A³ (A² + A⁻²)`. -/
theorem kauffmanValue_kink_false :
    kauffmanValue A [(0, .max), (0, .crossing false), (0, .min)] =
      (A : k) ^ 3 * ((A : k) ^ 2 + (((A⁻¹ : kˣ) : k)) ^ 2) := by
  refine (closedValue_kink _ _ _ _ _ false).trans ?_
  rw [cond_false, cap_smoothing_cup, cap_cup]
  linear_combination ((((A⁻¹ : kˣ) : k)) ^ 3 + (((A⁻¹ : kˣ) : k)) * (A : k) ^ 2) * A.mul_inv

/-- Example (Kauffman bracket): a circle with the bead `b` on its left strand has value
`-(A² b₀ + A⁻² b₁)`. -/
theorem kauffmanValue_bead_left (b : Fin 2 → k) :
    kauffmanValue A [(0, .max), (0, .bead b), (0, .min)] =
      -((A : k) ^ 2 * b 0 + (((A⁻¹ : kˣ) : k)) ^ 2 * b 1) := by
  refine (closedValue_bead_left _ _ _ _ _ b).trans ?_
  simp only [cup, map_sub, map_smul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    LinearMap.id_apply, cap_tmul, Pi.mul_apply, Pi.single_apply, smul_eq_mul]
  simp only [Fin.isValue, ↓reduceIte, mul_one, neg_mul, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    mul_zero, Fin.zero_eq_one_iff, add_zero, mul_neg, zero_add, neg_add_rev]
  ring

/-- Example (Kauffman bracket): a circle with the bead `b` on its right strand has value
`-(A² b₁ + A⁻² b₀)`, which differs from the value with the bead on the left strand. -/
theorem kauffmanValue_bead_right (b : Fin 2 → k) :
    kauffmanValue A [(0, .max), (1, .bead b), (0, .min)] =
      -((A : k) ^ 2 * b 1 + (((A⁻¹ : kˣ) : k)) ^ 2 * b 0) := by
  refine (closedValue_bead_right _ _ _ _ _ b).trans ?_
  simp only [cup, map_sub, map_smul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    LinearMap.id_apply, cap_tmul, Pi.mul_apply, Pi.single_apply, smul_eq_mul]
  simp only [↓reduceIte, Fin.isValue, mul_one, one_mul, neg_mul, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, Fin.zero_eq_one_iff, mul_zero, add_zero, mul_neg, zero_add, neg_add_rev]
  ring

/-- The zigzag identity of the Kauffman bracket data: `(cap ⊗ id) ∘ (id ⊗ cup) = id`. -/
theorem lid_cap_cup (x : Fin 2 → k) :
    TensorProduct.lid k (Fin 2 → k) (TensorProduct.map (cap A) LinearMap.id
      ((TensorProduct.assoc k (Fin 2 → k) (Fin 2 → k) (Fin 2 → k)).symm (x ⊗ₜ cup A))) = x := by
  simp only [cup, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_smul,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul, cap_tmul]
  funext i
  fin_cases i
  · simp only [Fin.isValue, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, Pi.single_eq_same, mul_one, zero_add, neg_mul,
      Fin.zero_eq_one_iff, add_zero, neg_smul, smul_neg, Fin.zero_eta, Pi.sub_apply,
      Pi.smul_apply, Nat.reduceAdd, smul_eq_mul, Pi.neg_apply, Units.inv_mul_cancel_left,
      sub_neg_eq_add]
  · simp only [Fin.isValue, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, Pi.single_eq_same, mul_one, zero_add, neg_mul,
      Fin.zero_eq_one_iff, add_zero, neg_smul, smul_neg, Fin.mk_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Units.mul_inv_cancel_left, Pi.neg_apply, neg_zero, sub_zero]

/-- Example (Kauffman bracket): the zigzag evaluates to the identity of `k²`, as a
vertical strand does. -/
theorem kauffman_zigzag (x : Fin 2 → k) :
    rowEvaluation (smoothing A A ((A⁻¹ : kˣ) : k)) (smoothing A ((A⁻¹ : kˣ) : k) A) (cup A)
      (cap A) (LinearMap.mulLeft k) [(1, .max), (0, .min)] 1 1
      ((powerOneEquiv k (Fin 2 → k)).symm x) = (powerOneEquiv k (Fin 2 → k)).symm x := by
  rw [rowEvaluation_zigzag, lid_cap_cup]

end Kauffman

section Integers

/-- The value of a closed diagram under the rank one data over `ℤ` with `W = ℤ`: the crossings
act by `2` and by `3`, a maximum is `5 (1 ⊗ 1)`, a minimum is `7` times the multiplication, and
the bead `b` acts by `b`. -/
abbrev intValue (D : List (ℕ × Piece ℤ)) : ℤ :=
  TensorPower.algebraMap₀.symm (rowEvaluation (k := ℤ) (W := ℤ) ((2 : ℤ) • LinearMap.id)
    ((3 : ℤ) • LinearMap.id) ((5 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) ((7 : ℤ) • LinearMap.mul' ℤ ℤ)
    (fun b : ℤ => b • LinearMap.id) D 0 0 (TensorPower.algebraMap₀ 1))

/-- Value over `ℤ`: a circle evaluates to `7 * 5 = 35`. -/
theorem intValue_circle : intValue [(0, .max), (0, .min)] = 35 := by
  refine (closedValue_circle _ _ _ _ _).trans ?_
  simp

/-- Values over `ℤ`: the two curls evaluate to `2 * 35 = 70` and to `3 * 35 = 105`, so the
two kinds of crossing are told apart. -/
theorem intValue_kink :
    intValue [(0, .max), (0, .crossing true), (0, .min)] = 70 ∧
      intValue [(0, .max), (0, .crossing false), (0, .min)] = 105 := by
  refine ⟨(closedValue_kink _ _ _ _ _ true).trans ?_, (closedValue_kink _ _ _ _ _ false).trans ?_⟩
  · simp
  · simp

/-- Values over `ℤ`: a circle with the bead `11` on either strand evaluates to `11 * 35`. -/
theorem intValue_bead :
    intValue [(0, .max), (0, .bead 11), (0, .min)] = 385 ∧
      intValue [(0, .max), (1, .bead 11), (0, .min)] = 385 := by
  refine ⟨(closedValue_bead_left _ _ _ _ _ 11).trans ?_,
    (closedValue_bead_right _ _ _ _ _ 11).trans ?_⟩
  · simp
  · simp

/-- Value over `ℤ`: two circles side by side evaluate to `35 * 35 = 1225`. -/
theorem intValue_two_circles : intValue [(0, .max), (2, .max), (2, .min), (0, .min)] = 1225 := by
  refine (closedValue_two_circles _ _ _ _ _).trans ?_
  simp

/-- Non-example over `ℤ`: for these data the zigzag multiplies by `35`, so it is not the
identity; the evaluation is not an isotopy invariant for arbitrary data. -/
theorem rowEvaluation_int_zigzag :
    rowEvaluation (k := ℤ) (W := ℤ) ((2 : ℤ) • LinearMap.id) ((3 : ℤ) • LinearMap.id)
      ((5 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) ((7 : ℤ) • LinearMap.mul' ℤ ℤ)
      (fun b : ℤ => b • LinearMap.id) [(1, .max), (0, .min)] 1 1 ((powerOneEquiv ℤ ℤ).symm 1) =
        (powerOneEquiv ℤ ℤ).symm 35 := by
  rw [rowEvaluation_zigzag]
  simp

/-- The value of a closed diagram under data over `ℤ` with `W = ℤ²` that tell the two feet of an
arc apart: a maximum is `e₀ ⊗ e₁`, a minimum is `x ⊗ y ↦ x₀ y₁`, both crossings are the
identity, and the bead `b` multiplies the coordinates by those of `b`. -/
abbrev pairValue (D : List (ℕ × Piece (Fin 2 → ℤ))) : ℤ :=
  TensorPower.algebraMap₀.symm (rowEvaluation (k := ℤ) (W := Fin 2 → ℤ) LinearMap.id LinearMap.id
    (Pi.single 0 1 ⊗ₜ[ℤ] Pi.single 1 1)
    (LinearMap.mul' ℤ ℤ ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1))
    (LinearMap.mulLeft ℤ) D 0 0 (TensorPower.algebraMap₀ 1))

/-- Values over `ℤ`: the bead `(2, 3)` on the left strand of a circle gives `2` and on the
right strand gives `3`. -/
theorem pairValue_bead :
    pairValue [(0, .max), (0, .bead ![2, 3]), (0, .min)] = 2 ∧
      pairValue [(0, .max), (1, .bead ![2, 3]), (0, .min)] = 3 := by
  refine ⟨(closedValue_bead_left _ _ _ _ _ _).trans ?_,
    (closedValue_bead_right _ _ _ _ _ _).trans ?_⟩
  · simp
  · simp

end Integers

end BeadedDiagram.RowEvaluationSanity

end
