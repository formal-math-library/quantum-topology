import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Basis.Cardinality
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open TensorProduct

namespace TensorPower

variable {k : Type*} [CommSemiring k] {A : Type*} [AddCommMonoid A] [Module k A]

/-- Juxtaposition puts `φ` on the first `m` tensor factors and `ψ` on the last `p`.
Catalogue: qt-not-string-diagram-notation-for-linear-maps. -/
theorem juxtapose_tprod_append {m n p q : ℕ} (φ : ⨂[k]^m A →ₗ[k] ⨂[k]^n A)
    (ψ : ⨂[k]^p A →ₗ[k] ⨂[k]^q A) (f : Fin m → A) (g : Fin p → A) :
    juxtapose φ ψ (PiTensorProduct.tprod k (Fin.append f g)) =
      mulEquiv (φ (PiTensorProduct.tprod k f) ⊗ₜ ψ (PiTensorProduct.tprod k g)) := by
  rw [← tprod_mul_tprod k f g, gMul_def]
  simp [juxtapose]

/-- The interchange law of string diagrams: juxtaposition commutes with composition.
Catalogue: qt-not-string-diagram-notation-for-linear-maps. -/
theorem juxtapose_comp {m n r p q s : ℕ} (φ : ⨂[k]^m A →ₗ[k] ⨂[k]^n A)
    (φ' : ⨂[k]^n A →ₗ[k] ⨂[k]^r A) (ψ : ⨂[k]^p A →ₗ[k] ⨂[k]^q A)
    (ψ' : ⨂[k]^q A →ₗ[k] ⨂[k]^s A) :
    juxtapose (φ' ∘ₗ φ) (ψ' ∘ₗ ψ) = juxtapose φ' ψ' ∘ₗ juxtapose φ ψ := by
  apply LinearMap.ext
  intro x
  simp [juxtapose, TensorProduct.map_comp]

/-- Juxtaposing two identity boxes gives the identity.
Catalogue: qt-not-string-diagram-notation-for-linear-maps. -/
theorem juxtapose_id {m p : ℕ} :
    juxtapose (LinearMap.id : ⨂[k]^m A →ₗ[k] ⨂[k]^m A) (LinearMap.id : ⨂[k]^p A →ₗ[k] _) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [juxtapose]

end TensorPower

/-- The ground field with its multiplication as `µ` and the identity as `η` is a `k`-algebra, and
its `µ`, read as a pairing `k ⊗ k → k` (`TensorProduct.curry`), is tested against this module's
definitions: it is an associative pairing for the right and left regular actions (the
associativity law of `µ`, `(x a) y = x (a y)`); its left snake against the copairing
`1 ↦ c ⊗ d` is `a ↦ a c d` and its right snake is `a ↦ d a c` (neither the identity nor zero
unless `c d = 1`, resp. `c d = 0`); so against the copairing `1 ↦ η 1 ⊗ η 1` built from the
unit both snakes are the identity, and `µ` is a nondegenerate pairing: the ground field is a
Frobenius algebra over itself.
Catalogue: qt-def-associative-unital-algebra. -/
theorem Algebra.self_mul'_linearMap (k : Type*) [Field k] :
    (∀ a b : k, LinearMap.mul' k k (a ⊗ₜ b) = a * b) ∧ Algebra.linearMap k k = LinearMap.id ∧
      LinearMap.IsAssociativePairing k (TensorProduct.curry (LinearMap.mul' k k)) ∧
      (∀ c d a : k, LinearMap.leftSnake (TensorProduct.curry (LinearMap.mul' k k))
        (LinearMap.toSpanSingleton k (k ⊗[k] k) (c ⊗ₜ d)) a = a * c * d) ∧
      (∀ c d a : k, LinearMap.rightSnake (TensorProduct.curry (LinearMap.mul' k k))
        (LinearMap.toSpanSingleton k (k ⊗[k] k) (c ⊗ₜ d)) a = d * a * c) ∧
      LinearMap.leftSnake (TensorProduct.curry (LinearMap.mul' k k))
        (LinearMap.toSpanSingleton k (k ⊗[k] k)
          (Algebra.linearMap k k 1 ⊗ₜ Algebra.linearMap k k 1)) = LinearMap.id ∧
      LinearMap.rightSnake (TensorProduct.curry (LinearMap.mul' k k))
        (LinearMap.toSpanSingleton k (k ⊗[k] k)
          (Algebra.linearMap k k 1 ⊗ₜ Algebra.linearMap k k 1)) = LinearMap.id ∧
      LinearMap.IsNondegenerate (TensorProduct.curry (LinearMap.mul' k k)) := by
  have hl : ∀ c d a : k, LinearMap.leftSnake (TensorProduct.curry (LinearMap.mul' k k))
      (LinearMap.toSpanSingleton k (k ⊗[k] k) (c ⊗ₜ d)) a = a * c * d := fun c d a => by
    simp [LinearMap.leftSnake]
  have hr : ∀ c d a : k, LinearMap.rightSnake (TensorProduct.curry (LinearMap.mul' k k))
      (LinearMap.toSpanSingleton k (k ⊗[k] k) (c ⊗ₜ d)) a = d * a * c := fun c d a => by
    simp [LinearMap.rightSnake]
  have hl1 : LinearMap.leftSnake (TensorProduct.curry (LinearMap.mul' k k))
      (LinearMap.toSpanSingleton k (k ⊗[k] k)
        (Algebra.linearMap k k 1 ⊗ₜ Algebra.linearMap k k 1)) = LinearMap.id :=
    LinearMap.ext fun a => by rw [hl]; simp
  have hr1 : LinearMap.rightSnake (TensorProduct.curry (LinearMap.mul' k k))
      (LinearMap.toSpanSingleton k (k ⊗[k] k)
        (Algebra.linearMap k k 1 ⊗ₜ Algebra.linearMap k k 1)) = LinearMap.id :=
    LinearMap.ext fun a => by rw [hr]; simp
  refine ⟨fun _ _ => LinearMap.mul'_apply, LinearMap.ext fun _ => rfl, fun x a y => ?_,
    hl, hr, hl1, hr1, ⟨_, hl1⟩, ⟨_, hr1⟩⟩
  simp [mul_assoc]

namespace LinearMap

variable {k : Type*} [CommSemiring k]
variable {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W] [Module k W]

/-- The left snake kills a vector that the pairing kills. -/
theorem leftSnake_apply_eq_zero (β : V →ₗ[k] W →ₗ[k] k) (γ : k →ₗ[k] W ⊗[k] V) (v : V)
    (hv : ∀ w, β v w = 0) : leftSnake β γ v = 0 := by
  simp only [leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction γ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hv]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, add_zero]

/-- The right snake kills a vector that the pairing kills. -/
theorem rightSnake_apply_eq_zero (β : V →ₗ[k] W →ₗ[k] k) (γ : k →ₗ[k] W ⊗[k] V) (w : W)
    (hw : ∀ v, β v w = 0) : rightSnake β γ w = 0 := by
  simp only [rightSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction γ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hw]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_zero]

/-- The pairing `ℚ ⊗ (ℚ × ℚ) → ℚ`, `v ⊗ (a, b) ↦ v a`. -/
noncomputable def fstPairing : ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)

/-- The multiplication pairing `ℚ ⊗ ℚ → ℚ` is nondegenerate, with copairing `1 ↦ 1 ⊗ 1`.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem isNondegenerate_mul : IsNondegenerate (LinearMap.mul ℚ ℚ) := by
  refine ⟨⟨LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1), ?_⟩,
    ⟨LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1), ?_⟩⟩
  · apply LinearMap.ext
    intro x
    simp [leftSnake]
  · apply LinearMap.ext
    intro x
    simp [rightSnake]

/-- On the zero space the zero pairing is nondegenerate (dimension zero is allowed).
Catalogue: qt-def-nondegenerate-pairing. -/
theorem isNondegenerate_zero_punit : IsNondegenerate (0 : PUnit →ₗ[ℚ] PUnit →ₗ[ℚ] ℚ) :=
  ⟨⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩,
    ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- The zero pairing on `ℚ` is not nondegenerate in the first variable.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem not_isNondegenerateLeft_zero : ¬ IsNondegenerateLeft (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨γ, h⟩
  have h1 := LinearMap.congr_fun h 1
  rw [leftSnake_apply_eq_zero _ γ 1 (fun _ => rfl)] at h1
  exact zero_ne_one h1

/-- `v ⊗ (a, b) ↦ v a` is nondegenerate in the variable `ℚ`, with copairing `1 ↦ (1, 0) ⊗ 1`.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem isNondegenerateLeft_fstPairing : IsNondegenerateLeft fstPairing := by
  refine ⟨LinearMap.toSpanSingleton ℚ _ ((1, 0) ⊗ₜ 1), ?_⟩
  apply LinearMap.ext
  intro x
  simp [leftSnake, fstPairing]

/-- `v ⊗ (a, b) ↦ v a` is not nondegenerate in the variable `ℚ × ℚ`.
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem not_isNondegenerateRight_fstPairing : ¬ IsNondegenerateRight fstPairing := by
  rintro ⟨γ, h⟩
  have h1 := LinearMap.congr_fun h (0, 1)
  rw [rightSnake_apply_eq_zero _ γ (0, 1) (fun v => by simp [fstPairing])] at h1
  simpa using congrArg Prod.snd h1

/-- Nondegeneracy in the first variable alone does not make a pairing nondegenerate.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem not_isNondegenerate_fstPairing : ¬ IsNondegenerate fstPairing :=
  fun h => not_isNondegenerateRight_fstPairing h.2

/-- The pairing `x ⊗ y ↦ (x y)₀₀` on `M₂(ℚ)`. -/
noncomputable def entryPairing :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => (x * y) 0 0) (by simp [Matrix.add_mul])
    (by simp [Matrix.smul_mul]) (by simp [Matrix.mul_add]) (by simp [Matrix.mul_smul])

/-- `x ⊗ y ↦ (x y)₀₀` on `M₂(ℚ)` is associative for the right and left regular actions
(although `(·)₀₀` is not a trace).
Catalogue: qt-def-associative-pairing-of-bimodules. -/
theorem isAssociativePairing_entryPairing :
    IsAssociativePairing (Matrix (Fin 2) (Fin 2) ℚ) entryPairing := by
  intro x a y
  simp [entryPairing, smul_eq_mul, Matrix.mul_assoc]

/-- `x ⊗ y ↦ x₁ y₂` on `ℚ × ℚ` is not associative.
Catalogue: qt-def-associative-pairing-of-bimodules. -/
theorem not_isAssociativePairing_fstSnd :
    ¬ IsAssociativePairing (ℚ × ℚ)
      ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) := by
  intro h
  have h1 := h 1 (1, 0) 1
  simp at h1

end LinearMap

namespace LinearMap

/-- Mathlib's `Algebra k A`, with `µ = LinearMap.mul' k A` and `η = Algebra.linearMap k A`, is the
source's `k`-algebra: `µ` is associative and `η` is a two-sided unit for it, as equations of
linear maps out of tensor products.
Catalogue: qt-def-associative-unital-algebra. -/
theorem algebra_mulUnit_agreement (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] :
    LinearMap.mul' k A ∘ₗ TensorProduct.map (LinearMap.mul' k A) LinearMap.id =
        LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
          (TensorProduct.assoc k A A A).toLinearMap ∧
      LinearMap.mul' k A ∘ₗ TensorProduct.map (Algebra.linearMap k A) LinearMap.id =
        (TensorProduct.lid k A).toLinearMap ∧
      LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (Algebra.linearMap k A) =
        (TensorProduct.rid k A).toLinearMap := by
  refine ⟨TensorProduct.ext_threefold fun x y z => ?_, TensorProduct.ext' fun r a => ?_,
    TensorProduct.ext' fun a r => ?_⟩
  · simp [mul_assoc]
  · simp [Algebra.smul_def]
  · simp [Algebra.smul_def]
    exact (Algebra.commutes r a).symm

variable {k : Type*} [CommSemiring k]
variable {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W] [Module k W]

/-- A pairing in the source's sense, a linear map `V ⊗ W → k`, is the same as a Mathlib bilinear
map `β`: `TensorProduct.lift β` is the unique linear map `V ⊗ W → k` with `v ⊗ w ↦ β v w`, and
`TensorProduct.lift` is a bijection from bilinear maps to linear maps out of `V ⊗ W`.
Catalogue: qt-def-bilinear-pairing. -/
theorem bilinearPairing_agreement (β : LinearMap (RingHom.id k) V (W →ₗ[k] k)) :
    (∀ v w, TensorProduct.lift β (v ⊗ₜ w) = β v w) ∧
      (∀ β' : V ⊗[k] W →ₗ[k] k, (∀ v w, β' (v ⊗ₜ w) = β v w) → β' = TensorProduct.lift β) ∧
      Function.Bijective (TensorProduct.lift : (V →ₗ[k] W →ₗ[k] k) → V ⊗[k] W →ₗ[k] k) :=
  ⟨fun _ _ => TensorProduct.lift.tmul _ _, fun β' h => TensorProduct.ext' fun v w => by simp [h],
    (TensorProduct.lift.equiv (RingHom.id k) V W k).bijective⟩

/-- The source's nullspace `Null(Λ) = {x ∈ A | xΛ = 0}` of a linear functional `Λ` is Mathlib's
kernel `LinearMap.ker Λ`.
Catalogue: qt-def-kernel-of-a-linear-functional. -/
theorem ker_functional_agreement {A : Type*} [AddCommMonoid A] [Module k A] (Λ : A →ₗ[k] k) :
    (LinearMap.ker Λ : Set A) = {x | Λ x = 0} := by
  ext x
  simp

/-- The nullspace of the nonzero functional `Λ = ⟨1 | ·⟩ : x ↦ x₀₀` of the pairing
`x ⊗ y ↦ (x y)₀₀` on `M₂(ℚ)` (`entryPairing`, which is `⟨x | y⟩ = Λ(x y)`), tested against this
module's right snake. `Null(Λ)` contains the nonzero left ideal `M₂(ℚ) E₀₁` (the matrices whose
first column is zero) and does not contain `1`, so `Λ` is not zero and `Null(Λ)` is not all of
`M₂(ℚ)`. The right snake of the pairing against the copairing `1 ↦ 1 ⊗ 1` is `w ↦ Λ(w) · 1`: it
sends `(2, 3; 5, 7)` to `(2, 0; 0, 2)` (not the identity's `(2, 3; 5, 7)` and not `0`), and its
kernel is exactly `Null(Λ)`. Every right snake of the pairing, against any copairing, kills the
left ideal `M₂(ℚ) E₀₁` that `Null(Λ)` contains, so no right snake is the identity: the pairing
is not nondegenerate in the variable `W`. This is the failing case of the source's §2.2, where a
Frobenius form is a functional whose nullspace contains no nontrivial left ideal; the trace, whose
pairing is nondegenerate (`isNondegenerate_trace_mul_matrix`), is the passing case.
Catalogue: qt-def-kernel-of-a-linear-functional. -/
theorem ker_entryPairing_one :
    (∀ a : Matrix (Fin 2) (Fin 2) ℚ,
        a * Matrix.single 0 1 (1 : ℚ) ∈ LinearMap.ker (entryPairing 1)) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉ LinearMap.ker (entryPairing 1) ∧
      rightSnake entryPairing (LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1)) !![2, 3; 5, 7] =
        !![2, 0; 0, 2] ∧
      LinearMap.ker (rightSnake entryPairing (LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1))) =
        LinearMap.ker (entryPairing 1) ∧
      (∀ (γ : ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
        (a : Matrix (Fin 2) (Fin 2) ℚ),
        a * Matrix.single 0 1 (1 : ℚ) ∈ LinearMap.ker (rightSnake entryPairing γ)) ∧
      ¬ IsNondegenerateRight entryPairing := by
  have hE : ∀ v a : Matrix (Fin 2) (Fin 2) ℚ,
      entryPairing v (a * Matrix.single 0 1 (1 : ℚ)) = 0 := fun v a => by
    have h := Matrix.mul_single_apply_of_ne (1 : ℚ) 0 1 0 0 (by decide : (0 : Fin 2) ≠ 1) (v * a)
    rw [Matrix.mul_assoc] at h
    exact h
  have hΛ : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, entryPairing 1 w = w 0 0 := fun w => by
    simp [entryPairing]
  have hval : ∀ w : Matrix (Fin 2) (Fin 2) ℚ,
      rightSnake entryPairing (LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1)) w =
        entryPairing 1 w • (1 : Matrix (Fin 2) (Fin 2) ℚ) := fun w => by
    simp [rightSnake]
  have hsnake : ∀ (γ : ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
      (a : Matrix (Fin 2) (Fin 2) ℚ),
      rightSnake entryPairing γ (a * Matrix.single 0 1 (1 : ℚ)) = 0 := fun γ a =>
    rightSnake_apply_eq_zero entryPairing γ _ fun v => hE v a
  refine ⟨fun a => LinearMap.mem_ker.2 (hE 1 a), ?_, ?_, ?_,
    fun γ a => LinearMap.mem_ker.2 (hsnake γ a), ?_⟩
  · rw [LinearMap.mem_ker, hΛ]
    simp
  · rw [hval, hΛ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hval]
    simp
  · rintro ⟨γ, h⟩
    have h1 := LinearMap.congr_fun h (1 * Matrix.single 0 1 (1 : ℚ))
    rw [hsnake γ 1] at h1
    have h2 := congrFun (congrFun h1 0) 1
    simp at h2

/-- The nullspace of the nonzero functional `(a, b) ↦ a` on `ℚ × ℚ` contains `(0, 1)` and does
not contain `(1, 0)`; it is exactly the line spanned by `(0, 1)`, and its dimension is `1`, one
less than the dimension `2` of `ℚ × ℚ`: a nullspace that is a hyperplane in the source's sense,
neither zero nor all of `ℚ × ℚ`. The value `1` is not `Module.finrank`'s value `0` on a module
that is not finite and free, and not the value `2` that the whole space would give.
The functional is `Λ = ⟨1 | ·⟩` of the pairing `v ⊗ (a, b) ↦ v a` (`fstPairing`), and its
nullspace is tested against this module's right snake: the right snake of that pairing against
the copairing `1 ↦ (2, 5) ⊗ 3` is `w ↦ (6 w₁, 15 w₁)`, its kernel is exactly `Null(Λ)`, and the
dimension of that kernel is `1`: not the `0` of the identity's kernel, which a pairing
nondegenerate in `W` would give, and not the `2` of the zero map's. Every right snake of the
pairing, against any copairing, kills `Null(Λ)`: the nullspace is what keeps the pairing from
being nondegenerate in the variable `W`.
Catalogue: qt-def-kernel-of-a-linear-functional. -/
theorem ker_fst_rat_mem_and_notMem :
    ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) ∧
      ((1 : ℚ), (0 : ℚ)) ∉ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) ∧
      LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) = Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} ∧
      Module.finrank ℚ (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) = 1 ∧
      LinearMap.fst ℚ ℚ ℚ = fstPairing 1 ∧
      LinearMap.ker (rightSnake fstPairing
          (LinearMap.toSpanSingleton ℚ _ (((2 : ℚ), (5 : ℚ)) ⊗ₜ (3 : ℚ)))) =
        LinearMap.ker (fstPairing 1) ∧
      Module.finrank ℚ (LinearMap.ker (rightSnake fstPairing
          (LinearMap.toSpanSingleton ℚ _ (((2 : ℚ), (5 : ℚ)) ⊗ₜ (3 : ℚ))))) = 1 ∧
      ∀ γ : ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] ℚ,
        LinearMap.ker (fstPairing 1) ≤ LinearMap.ker (rightSnake fstPairing γ) := by
  have hker : LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) =
      Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} := by
    ext ⟨a, b⟩
    rw [LinearMap.mem_ker, LinearMap.fst_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have ha : a = 0 := h
      subst ha
      exact ⟨b, by simp⟩
    · rintro ⟨c, hc⟩
      have h1 : (c • ((0 : ℚ), (1 : ℚ))).1 = a := congrArg Prod.fst hc
      show a = 0
      rw [← h1]
      simp
  have hfin : Module.finrank ℚ (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) = 1 := by
    rw [hker]
    exact finrank_span_singleton (by simp)
  have hβ : ∀ (v : ℚ) (w : ℚ × ℚ), fstPairing v w = v * w.1 := fun v w => by
    simp [fstPairing]
  have hΛ : LinearMap.fst ℚ ℚ ℚ = fstPairing 1 := LinearMap.ext fun w => by
    rw [hβ, one_mul, LinearMap.fst_apply]
  have hval : ∀ w : ℚ × ℚ,
      rightSnake fstPairing (LinearMap.toSpanSingleton ℚ _ (((2 : ℚ), (5 : ℚ)) ⊗ₜ (3 : ℚ))) w =
        fstPairing 3 w • ((2 : ℚ), (5 : ℚ)) := fun w => by
    simp [rightSnake]
  have hkerR : LinearMap.ker (rightSnake fstPairing
        (LinearMap.toSpanSingleton ℚ _ (((2 : ℚ), (5 : ℚ)) ⊗ₜ (3 : ℚ)))) =
      LinearMap.ker (fstPairing 1) := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hval, hβ, hβ, one_mul]
    constructor
    · intro h
      have h1 : (3 * w.1) * 2 = 0 := by
        simpa using congrArg Prod.fst h
      have h2 : w.1 = (3 * w.1 * 2) / 6 := by ring
      rw [h2, h1, zero_div]
    · intro h
      rw [h, mul_zero, zero_smul]
  refine ⟨by simp, by simp, hker, hfin, hΛ, hkerR, ?_, fun γ w hw => ?_⟩
  · rw [hkerR, ← hΛ]
    exact hfin
  · rw [LinearMap.mem_ker, hβ, one_mul] at hw
    rw [LinearMap.mem_ker]
    exact rightSnake_apply_eq_zero fstPairing γ w fun v => by rw [hβ, hw, mul_zero]

/-- Mathlib's `TensorProduct.comm k A A` is the source's twist map: it sends `v ⊗ w` to `w ⊗ v`,
and it is the only linear map `A ⊗ A → A ⊗ A` doing so.
Catalogue: qt-not-flip-map-tensor-swap. -/
theorem tensorProduct_comm_agreement {A : Type*} [AddCommMonoid A] [Module k A] :
    (∀ v w : A, TensorProduct.comm k A A (v ⊗ₜ w) = w ⊗ₜ v) ∧
      ∀ τ : A ⊗[k] A →ₗ[k] A ⊗[k] A, (∀ v w : A, τ (v ⊗ₜ w) = w ⊗ₜ v) →
        τ = (TensorProduct.comm k A A).toLinearMap :=
  ⟨fun v w => TensorProduct.comm_tmul k A A v w,
    fun τ h => TensorProduct.ext' fun v w => by simp [h]⟩

end LinearMap

namespace LinearMap

/-- The Frobenius pairing `x ⊗ y ↦ x₁ y₁ + x₂ y₂` of the algebra `𝔽₂ × 𝔽₂` with itself. -/
def prodDotPairing : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

instance : Decidable (IsAssociativePairing (ZMod 2 × ZMod 2) prodDotPairing) := by
  unfold IsAssociativePairing; infer_instance

/-- The Frobenius pairing of `𝔽₂ × 𝔽₂` is associative for the right and left regular actions.
It is not invariant: `⟨x a | a y⟩ ≠ ⟨x | y⟩` for `a = 0`, `x = y = (1, 0)`, so this fails if
associativity is read as the invariance law `⟨x a | a y⟩ = ⟨x | y⟩`.
Catalogue: qt-def-associative-pairing-of-bimodules. -/
theorem isAssociativePairing_prodDotPairing :
    IsAssociativePairing (ZMod 2 × ZMod 2) prodDotPairing := by
  decide

/-- `v ⊗ (a, b) ↦ v a` is nondegenerate in the variable `ℚ` (copairing `1 ↦ (1, 0) ⊗ 1`), but
not in the variable `ℚ × ℚ`: this fails if nondegeneracy in `V` is tested with the right snake.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem isNondegenerateLeft_mul_fst :
    IsNondegenerateLeft ((LinearMap.mul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)) :=
  isNondegenerateLeft_fstPairing

/-- `v ⊗ (a, b) ↦ v a` is not nondegenerate in the variable `ℚ × ℚ` (it kills `(0, 1)`), but it
is in the variable `ℚ`: this fails if nondegeneracy in `W` is tested with the left snake.
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem not_isNondegenerateRight_mul_fst :
    ¬ IsNondegenerateRight ((LinearMap.mul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)) :=
  not_isNondegenerateRight_fstPairing

/-- The flipped pairing `(a, b) ⊗ w ↦ a w` is nondegenerate in the variable `ℚ`, with copairing
`1 ↦ 1 ⊗ (1, 0)`.
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem isNondegenerateRight_lsmul_fst_flip :
    IsNondegenerateRight ((LinearMap.lsmul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)).flip := by
  refine ⟨LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ (1, 0)), ?_⟩
  apply LinearMap.ext
  intro x
  simp [rightSnake]

/-- The flipped pairing `(a, b) ⊗ w ↦ a w` is not nondegenerate in the variable `ℚ × ℚ`: it
kills `(0, 1)`.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem not_isNondegenerateLeft_lsmul_fst_flip :
    ¬ IsNondegenerateLeft ((LinearMap.lsmul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)).flip := by
  rintro ⟨γ, h⟩
  have h1 := LinearMap.congr_fun h (0, 1)
  rw [leftSnake_apply_eq_zero _ γ (0, 1) (fun w => by simp)] at h1
  simpa using congrArg Prod.snd h1

/-- The flipped pairing `(a, b) ⊗ w ↦ a w` is nondegenerate in the second variable but not in
the first, so it is not nondegenerate: this fails if unqualified nondegeneracy is read as
nondegeneracy in the second variable alone.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem not_isNondegenerate_lsmul_fst_flip :
    ¬ IsNondegenerate ((LinearMap.lsmul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)).flip :=
  fun h => not_isNondegenerateLeft_lsmul_fst_flip h.1

end LinearMap

namespace TensorPower

/-- Juxtaposition acts with `φ` on the first tensor factor and `ψ` on the second: for `φ = id`
and `ψ = (a, b) ↦ (a, 0)` on `(ℚ × ℚ)^⊗1`, the functional `v ↦ (v₀)₂ (v₁)₁` takes the value `1`
on `juxtapose φ ψ ((0, 1) ⊗ (1, 1)) = (0, 1) ⊗ (1, 0)`. It is `0` under the opposite stacking
convention (`ψ` on the first factor, `φ` drawn on top).
Catalogue: qt-not-string-diagram-notation-for-linear-maps. -/
theorem juxtapose_id_proj_fin_append :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
        ![LinearMap.snd ℚ ℚ ℚ, LinearMap.fst ℚ ℚ ℚ])
      (juxtapose (LinearMap.id : ⨂[ℚ]^1 (ℚ × ℚ) →ₗ[ℚ] ⨂[ℚ]^1 (ℚ × ℚ))
        (PiTensorProduct.map fun _ => LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
        (PiTensorProduct.tprod ℚ (Fin.append ![((0 : ℚ), (1 : ℚ))] ![((1 : ℚ), (1 : ℚ))]))) =
      1 := by
  rw [← tprod_mul_tprod, gMul_def]
  simp only [juxtapose, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, PiTensorProduct.map_tprod]
  rw [← gMul_def, tprod_mul_tprod]
  simp only [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
  show ((0 : ℚ), (1 : ℚ)).2 * ((1 : ℚ), (0 : ℚ)).1 = 1
  norm_num

end TensorPower

namespace LinearMap

/-- The multiplication pairing `x ⊗ y ↦ x y` of `ℚ` with itself is associative for the right and
left regular actions, `(x a) y = x (a y)`. It fails if associativity is read as the invariance law
`⟨x a | a y⟩ = ⟨x | y⟩`: at `a = 0`, `x = y = 1` that reads `0 = 1`.
Catalogue: qt-def-associative-pairing-of-bimodules. -/
theorem isAssociativePairing_mul_rat : IsAssociativePairing ℚ (LinearMap.mul ℚ ℚ) := by
  intro x a y
  simp [mul_assoc]

end LinearMap

namespace LinearMap

variable {k : Type*} [CommSemiring k]
variable {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W] [Module k W]

/-- A copairing that makes the left snake the identity and one that makes the right snake the
identity are equal: `γ' = (id ⊗ leftSnake β γ) ∘ γ' = (rightSnake β γ' ⊗ id) ∘ γ = γ`.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem copairing_eq_of_leftSnake_of_rightSnake (β : V →ₗ[k] W →ₗ[k] k)
    (γ γ' : k →ₗ[k] W ⊗[k] V) (hl : leftSnake β γ = LinearMap.id)
    (hr : rightSnake β γ' = LinearMap.id) : γ = γ' := by
  have key : ∀ s t : W ⊗[k] V,
      TensorProduct.map LinearMap.id
          ((TensorProduct.lid k V).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.lift β) LinearMap.id ∘ₗ
              (TensorProduct.assoc k V W V).symm.toLinearMap ∘ₗ
                (TensorProduct.mk k V (W ⊗[k] V)).flip t) s =
        TensorProduct.map
          ((TensorProduct.rid k W).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.lift β) ∘ₗ
              (TensorProduct.assoc k W V W).toLinearMap ∘ₗ TensorProduct.mk k (W ⊗[k] V) W s)
          LinearMap.id t := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s₁ s₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      simp only [map_add, LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_apply]
    | tmul w' v' =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t₁ t₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          TensorProduct.tmul_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | tmul w v =>
        simp [TensorProduct.smul_tmul]
  apply LinearMap.ext_ring
  have e1 : γ' 1 = TensorProduct.map LinearMap.id (leftSnake β γ) (γ' 1) := by
    rw [hl, TensorProduct.map_id, LinearMap.id_apply]
  have e2 : γ 1 = TensorProduct.map (rightSnake β γ') LinearMap.id (γ 1) := by
    rw [hr, TensorProduct.map_id, LinearMap.id_apply]
  rw [e1, e2]
  exact (key (γ' 1) (γ 1)).symm

/-- A nondegenerate pairing has exactly one copairing making both snakes the identity (Kock,
p. 21); over any commutative semiring and any modules. Existence comes from nondegeneracy, and
any two copairings satisfying the left and right snake identities respectively coincide.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem IsNondegenerate.existsUnique_copairing {β : V →ₗ[k] W →ₗ[k] k}
    (h : IsNondegenerate β) :
    ∃! γ : k →ₗ[k] W ⊗[k] V, leftSnake β γ = LinearMap.id ∧ rightSnake β γ = LinearMap.id := by
  obtain ⟨⟨γ, hl⟩, ⟨γ', hr⟩⟩ := h
  have e := copairing_eq_of_leftSnake_of_rightSnake β γ γ' hl hr
  subst e
  exact ⟨γ, ⟨hl, hr⟩, fun δ hδ => (copairing_eq_of_leftSnake_of_rightSnake β γ δ hl hδ.2).symm⟩

/-- In one variable the copairing is not unique: for `v ⊗ (a, b) ↦ v a` both `1 ↦ (1, 0) ⊗ 1`
and `1 ↦ (1, 1) ⊗ 1` make the left snake the identity. The uniqueness clause needs both snakes.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem exists_two_copairings_leftSnake_fstPairing :
    ∃ γ γ' : ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] ℚ, γ ≠ γ' ∧ leftSnake fstPairing γ = LinearMap.id ∧
      leftSnake fstPairing γ' = LinearMap.id := by
  refine ⟨LinearMap.toSpanSingleton ℚ _ ((1, 0) ⊗ₜ 1),
    LinearMap.toSpanSingleton ℚ _ ((1, 1) ⊗ₜ 1), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun f : ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] ℚ =>
      TensorProduct.lid ℚ ℚ (TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) LinearMap.id (f 1))) h
    simp at h1
  · apply LinearMap.ext
    intro x
    simp [leftSnake, fstPairing]
  · apply LinearMap.ext
    intro x
    simp [leftSnake, fstPairing]

/-- The dot pairing `x ⊗ y ↦ x₁ y₁ + x₂ y₂` on `ℚ × ℚ`. -/
noncomputable def dotPairing : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

/-- The dot pairing on `ℚ × ℚ` is nondegenerate, with the copairing
`1 ↦ (1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)` on both sides: a two-dimensional case beside the
zero-dimensional one.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem isNondegenerate_dotPairing : IsNondegenerate dotPairing := by
  refine ⟨⟨LinearMap.toSpanSingleton ℚ _ ((1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)), ?_⟩,
    ⟨LinearMap.toSpanSingleton ℚ _ ((1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)), ?_⟩⟩
  · apply LinearMap.ext
    intro x
    ext <;> simp [leftSnake, dotPairing, TensorProduct.tmul_add]
  · apply LinearMap.ext
    intro x
    ext <;> simp [rightSnake, dotPairing, TensorProduct.add_tmul]

/-- The scalar multiplication pairing `x ⊗ y ↦ x y` of `ℚ` with itself is associative for the
right and left regular actions, `(x a) y = x (a y)`. It fails if associativity is read as the
invariance law `⟨x a | a y⟩ = ⟨x | y⟩`: at `a = 0`, `x = y = 1` that reads `0 = 1`.
Catalogue: qt-def-associative-pairing-of-bimodules. -/
theorem isAssociativePairing_lsmul_rat : IsAssociativePairing ℚ (LinearMap.lsmul ℚ ℚ) := by
  intro x a y
  simp [mul_assoc]

/-- `v ⊗ (a, b) ↦ v a`, written with the scalar multiplication pairing, is nondegenerate in the
variable `ℚ` (copairing `1 ↦ (1, 0) ⊗ 1`): this fails if nondegeneracy in `V` is tested with the
right snake, which kills `(0, 1)`.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem isNondegenerateLeft_lsmul_fst :
    IsNondegenerateLeft ((LinearMap.lsmul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)) := by
  refine ⟨LinearMap.toSpanSingleton ℚ _ ((1, 0) ⊗ₜ 1), ?_⟩
  apply LinearMap.ext
  intro x
  simp [leftSnake]

/-- `v ⊗ (a, b) ↦ v a`, written with the scalar multiplication pairing, is not nondegenerate in
the variable `ℚ × ℚ` (it kills `(0, 1)`): this fails if nondegeneracy in `W` is tested with the
left snake, which is the identity for the copairing `1 ↦ (1, 0) ⊗ 1`.
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem not_isNondegenerateRight_lsmul_fst :
    ¬ IsNondegenerateRight ((LinearMap.lsmul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)) := by
  rintro ⟨γ, h⟩
  have h1 := LinearMap.congr_fun h (0, 1)
  rw [rightSnake_apply_eq_zero _ γ (0, 1) (fun v => by simp)] at h1
  simpa using congrArg Prod.snd h1

/-- `v ⊗ (a, b) ↦ v a`, written with the scalar multiplication pairing, is not nondegenerate
without qualification, although it is nondegenerate in the variable `ℚ`: this fails if
unqualified nondegeneracy is read as nondegeneracy in one of the two variables.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem not_isNondegenerate_lsmul_fst :
    ¬ IsNondegenerate ((LinearMap.lsmul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)) :=
  fun h => not_isNondegenerateRight_lsmul_fst h.2

end LinearMap


namespace LinearMap

/-- The Frobenius pairing `x ⊗ y ↦ x₁ y₁ + x₂ y₂` of `𝔽₂ × 𝔽₂` is nondegenerate, with the
copairing `1 ↦ (1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)` on both sides: a two-dimensional case over a
field of characteristic two, beside the zero-dimensional one. The pairing is associative too
(`isAssociativePairing_prodDotPairing`), so it makes `𝔽₂ × 𝔽₂` a Frobenius algebra. It fails if
the copairing is asked to be one pure tensor `1 ↦ w ⊗ v`: its left snake then has rank at most one.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem isNondegenerate_prodDotPairing : IsNondegenerate prodDotPairing := by
  refine ⟨⟨LinearMap.toSpanSingleton (ZMod 2) _ ((1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)), ?_⟩,
    ⟨LinearMap.toSpanSingleton (ZMod 2) _ ((1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)), ?_⟩⟩
  · apply LinearMap.ext
    intro x
    ext <;> simp [leftSnake, prodDotPairing, TensorProduct.tmul_add]
  · apply LinearMap.ext
    intro x
    ext <;> simp [rightSnake, prodDotPairing, TensorProduct.add_tmul]

/-- The trace pairing `x ⊗ y ↦ tr (x y)` of the matrix algebra `M₂(ℚ)`, a noncommutative
Frobenius algebra, is nondegenerate, with the copairing `1 ↦ ∑ E_ij ⊗ E_ji` on both sides (the
left snake sends `x` to `∑ tr (x E_ij) E_ji = ∑ x_ji E_ji`). The order of the copairing's factors
matters: with `1 ↦ ∑ E_ij ⊗ E_ij` the left snake is the transpose, not the identity.
Catalogue: qt-def-nondegenerate-bilinear-pairing. -/
theorem isNondegenerate_trace_mul_matrix :
    IsNondegenerate ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ)) := by
  refine ⟨⟨LinearMap.toSpanSingleton ℚ _
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ Matrix.single j i (1 : ℚ)), ?_⟩,
    ⟨LinearMap.toSpanSingleton ℚ _
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ Matrix.single j i (1 : ℚ)), ?_⟩⟩
  · apply LinearMap.ext
    intro x
    simp only [leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, TensorProduct.lid_tmul,
      LinearMap.compr₂_apply, LinearMap.mul_apply', Matrix.traceLinearMap_apply,
      Matrix.trace_mul_single, Matrix.smul_single]
    rw [Finset.sum_comm]
    simp only [MulOpposite.op_one, one_smul, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single x).symm
  · apply LinearMap.ext
    intro x
    simp only [rightSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, TensorProduct.lift.tmul, TensorProduct.rid_tmul,
      LinearMap.compr₂_apply, LinearMap.mul_apply', Matrix.traceLinearMap_apply,
      Matrix.trace_single_mul, Matrix.smul_single]
    simp only [smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single x).symm

end LinearMap


namespace LinearMap

/-- The evaluation pairing `v ⊗ f ↦ f v` of the space `ℚ^(ℕ)` of finitely supported sequences
with its dual is injective in the variable `ℚ^(ℕ)` (a nonzero `v` has a coordinate functional not
vanishing on it), but it is not nondegenerate in that variable: every left snake takes its values
in the span of the finitely many right-hand factors of `γ 1`, and `ℚ^(ℕ)` is not finitely
generated. It fails if nondegeneracy in `V` is read as injectivity of `V → W*` (Mathlib's
`LinearMap.SeparatingLeft`).
Catalogue: qt-def-nondegenerate-pairing. -/
theorem not_isNondegenerateLeft_dual_eval_finsupp :
    ¬ IsNondegenerateLeft (Module.Dual.eval ℚ (ℕ →₀ ℚ)) := by
  rintro ⟨γ, h⟩
  have key : ∀ t : Module.Dual ℚ (ℕ →₀ ℚ) ⊗[ℚ] (ℕ →₀ ℚ), ∃ s : Set (ℕ →₀ ℚ), s.Finite ∧
      ∀ v : ℕ →₀ ℚ, TensorProduct.lid ℚ (ℕ →₀ ℚ)
        (TensorProduct.map (TensorProduct.lift (Module.Dual.eval ℚ (ℕ →₀ ℚ))) LinearMap.id
          ((TensorProduct.assoc ℚ (ℕ →₀ ℚ) (Module.Dual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ)).symm
            (v ⊗ₜ t))) ∈ Submodule.span ℚ s := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, Set.finite_empty, fun v => by simp⟩
    | tmul f w =>
      refine ⟨{w}, Set.finite_singleton w, fun v => ?_⟩
      simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        LinearMap.id_apply, TensorProduct.lid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    | add x y hx hy =>
      obtain ⟨s, hs, hsx⟩ := hx
      obtain ⟨s', hs', hsy⟩ := hy
      refine ⟨s ∪ s', hs.union hs', fun v => ?_⟩
      rw [TensorProduct.tmul_add, map_add, map_add, map_add]
      exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (hsx v))
        (Submodule.span_mono Set.subset_union_right (hsy v))
  obtain ⟨s, hs, hsv⟩ := key (γ 1)
  have htop : Submodule.span ℚ s = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have e := LinearMap.congr_fun h v
    simp only [leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply] at e
    rw [← e]
    exact hsv v
  have := basis_finite_of_finite_spans hs htop
    (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/-- The flipped evaluation pairing `f ⊗ v ↦ f v` of the dual of `ℚ^(ℕ)` with the space `ℚ^(ℕ)` of
finitely supported sequences is injective in the variable `ℚ^(ℕ)` (a nonzero `v` has a
coordinate functional not vanishing on it), but it is not nondegenerate in that variable: every
right snake takes its values in the span of the finitely many left-hand factors of `γ 1`, and
`ℚ^(ℕ)` is not finitely generated. The injectivity is not part of this statement. It fails if
nondegeneracy in `W` is read as zero kernel of `W → V*` (Mathlib's `LinearMap.SeparatingRight`;
injectivity over rings).
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem not_isNondegenerateRight_dual_eval_finsupp_flip :
    ¬ IsNondegenerateRight (Module.Dual.eval ℚ (ℕ →₀ ℚ)).flip := by
  rintro ⟨γ, h⟩
  have key : ∀ t : (ℕ →₀ ℚ) ⊗[ℚ] Module.Dual ℚ (ℕ →₀ ℚ), ∃ s : Set (ℕ →₀ ℚ), s.Finite ∧
      ∀ w : ℕ →₀ ℚ, TensorProduct.rid ℚ (ℕ →₀ ℚ)
        (TensorProduct.map LinearMap.id (TensorProduct.lift (Module.Dual.eval ℚ (ℕ →₀ ℚ)).flip)
          ((TensorProduct.assoc ℚ (ℕ →₀ ℚ) (Module.Dual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ))
            (t ⊗ₜ w))) ∈ Submodule.span ℚ s := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, Set.finite_empty, fun w => by simp⟩
    | tmul w' f =>
      refine ⟨{w'}, Set.finite_singleton w', fun w => ?_⟩
      simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        LinearMap.id_apply, TensorProduct.rid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    | add x y hx hy =>
      obtain ⟨s, hs, hsx⟩ := hx
      obtain ⟨s', hs', hsy⟩ := hy
      refine ⟨s ∪ s', hs.union hs', fun w => ?_⟩
      rw [TensorProduct.add_tmul, map_add, map_add, map_add]
      exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (hsx w))
        (Submodule.span_mono Set.subset_union_right (hsy w))
  obtain ⟨s, hs, hsw⟩ := key (γ 1)
  have htop : Submodule.span ℚ s = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have e := LinearMap.congr_fun h w
    simp only [rightSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply] at e
    rw [← e]
    exact hsw w
  have := basis_finite_of_finite_spans hs htop
    (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

end LinearMap


namespace LinearMap

variable {k : Type*} [CommSemiring k]
variable {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W] [Module k W]

/-- For a copairing with `γ(1) = w ⊗ v'` the left snake is `v ↦ β(v, w) v'`: the formula
`v ↦ ∑ β(v, wᵢ) vᵢ` with one term. Its last step, `TensorProduct.lid : k ⊗ V ≅ V`, turns
`β(v, w) ⊗ v'` into the scalar multiple; the left snake is that step after three others.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem leftSnake_toSpanSingleton_tmul (β : V →ₗ[k] W →ₗ[k] k) (w : W) (v' v : V) :
    leftSnake β (LinearMap.toSpanSingleton k _ (w ⊗ₜ v')) v = β v w • v' := by
  simp [leftSnake]

/-- For a copairing with `γ(1) = w' ⊗ v` the right snake is `w ↦ β(v, w) w'`: the formula
`w ↦ ∑ β(vᵢ, w) wᵢ` with one term. Its last step, `TensorProduct.rid : W ⊗ k ≅ W`, turns
`w' ⊗ β(v, w)` into the scalar multiple; the right snake is that step after three others.
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem rightSnake_toSpanSingleton_tmul (β : V →ₗ[k] W →ₗ[k] k) (w' : W) (v : V) (w : W) :
    rightSnake β (LinearMap.toSpanSingleton k _ (w' ⊗ₜ v)) w = β v w • w' := by
  simp [rightSnake]

/-- The left snake of `v ⊗ (a, b) ↦ v a` and the copairing `1 ↦ (2, 5) ⊗ 3` sends `1` to `6`, the
value `1 · 2 · 3`: not the identity's `1`, not `0`, and not the `15` of a snake that paired `v`
with the second coordinate `5`.
Catalogue: qt-def-nondegenerate-pairing. -/
theorem leftSnake_mul_fst_apply_one :
    leftSnake ((LinearMap.mul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ))
      (LinearMap.toSpanSingleton ℚ _ (((2 : ℚ), (5 : ℚ)) ⊗ₜ (3 : ℚ))) 1 = 6 := by
  rw [leftSnake_toSpanSingleton_tmul]
  norm_num

/-- The right snake of `v ⊗ (a, b) ↦ v a` and the copairing `1 ↦ (2, 5) ⊗ 3` sends `(1, 7)` to
`(6, 15)`, the vector `(3 · 1) (2, 5)`: not the identity's `(1, 7)` and not `0`.
Catalogue: qt-def-pairing-nondegenerate-in-the-variable-w. -/
theorem rightSnake_mul_fst_apply_one_seven :
    rightSnake ((LinearMap.mul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ))
      (LinearMap.toSpanSingleton ℚ _ (((2 : ℚ), (5 : ℚ)) ⊗ₜ (3 : ℚ))) ((1 : ℚ), (7 : ℚ)) =
        ((6 : ℚ), (15 : ℚ)) := by
  rw [rightSnake_toSpanSingleton_tmul]
  norm_num

/-- Over `ℤ` the pairing `x ⊗ y ↦ 2xy` kills no nonzero vector on either side, but it is not
nondegenerate: every left snake is multiplication by an even integer. A zero kernel on both sides
is therefore not enough. -/
theorem not_isNondegenerate_two_smul_mul_int :
    ¬ IsNondegenerate ((2 : ℤ) • LinearMap.mul ℤ ℤ) := by
  rintro ⟨⟨γ, h⟩, -⟩
  have key : ∀ t : ℤ ⊗[ℤ] ℤ, ∃ c : ℤ, TensorProduct.lid ℤ ℤ
      (TensorProduct.map (TensorProduct.lift ((2 : ℤ) • LinearMap.mul ℤ ℤ)) LinearMap.id
        ((TensorProduct.assoc ℤ ℤ ℤ ℤ).symm ((1 : ℤ) ⊗ₜ t))) = 2 * c := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b => exact ⟨a * b, by simp [mul_assoc]⟩
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [TensorProduct.tmul_add, map_add, map_add, map_add, hc, hd, mul_add]⟩
  obtain ⟨c, hc⟩ := key (γ 1)
  have e := LinearMap.congr_fun h 1
  simp only [leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_apply] at e
  omega

/-- An infinite-dimensional space with its dual, paired by evaluation, fails nondegeneracy
already in the variable of the space, and so is not nondegenerate. -/
theorem not_isNondegenerate_dual_eval_finsupp :
    ¬ IsNondegenerateLeft (Module.Dual.eval ℚ (ℕ →₀ ℚ)) ∧
      ¬ IsNondegenerate (Module.Dual.eval ℚ (ℕ →₀ ℚ)) :=
  ⟨not_isNondegenerateLeft_dual_eval_finsupp,
    fun h => not_isNondegenerateLeft_dual_eval_finsupp h.1⟩

end LinearMap
