import Canon.Subfactor.Bimodule
import Canon.Lemmas.Subfactor.TensorPower
import Canon.Lemmas.Subfactor.TrivialInclusion
import Canon.Lemmas.Subfactor.ScalarInclusion
import Canon.Lemmas.Subfactor.TensorPowerBasis
import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Index.Sanity
import Mathlib.Tactic.FinCases

/-!
# Tests for tensor powers over a subalgebra

The tests check `Subfactor.TensorPower` against what `M_k = M ⊗_N ⋯ ⊗_N M`, with `k` factors, is:
the relation between neighbouring factors, the two actions, the universal property, the cases of
one factor, of `N = M` and of `N = ℂ`, the number of factors, and explicit computations in
`ℂ × ℂ`. Further tests take a subalgebra that is neither the scalars nor everything:

* the multiplication map on each tensor power, by which `M` embeds in it, so that the tensor
  powers of an algebra of infinite dimension have infinite dimension;
* the tensor power with two factors when `M` has a basis as a left module over `N`, with the
  diagonal matrices in the matrices of size two as an example: dimension `8`, against `16` over
  the scalars and `4` over all matrices, where the order of the factors counts: `E₁₁ ⊗ E₁₂` is
  not zero and `E₁₂ ⊗ E₁₁` is;
* the crossed product by the group with two elements, `M = N + N u`: the decomposition of `M` as
  an `N`-`N` bimodule, with summands `N` and `N` with the right action twisted by the conjugation
  with `u`, and the form `x ⊗ 1 + y ⊗ u` of the elements of `M ⊗_N M`, also for a subfactor of
  index two of a factor of type II₁;
* the central vectors, those `t` with `n t = t n` for all `n` in `N`: over the scalars they are
  all vectors, over `M` itself they form a space of dimension `1` when the centre of `M` is the
  scalars, and for the crossed product above the dimensions are `1` with one factor and `2` with
  two factors. These are the numbers of walks of length `2 k` from the base vertex to itself on
  the principal graphs, which the tests of the principal graphs compare.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-! ### The relation and the actions -/

/-- An element of `N` moves from the right of one factor to the left of the next one. -/
theorem TensorPower.tprod_mul_right_eq_mul_left (k : ℕ+) (m : Fin k → M) (i j : Fin k)
    (h : (i : ℕ) + 1 = j) (n : N) :
    TensorPower.tprod N k (Function.update m i (m i * n)) =
      TensorPower.tprod N k (Function.update m j (n * m j)) :=
  TensorPower.tprod_update_mul N k m i j h n

/-- In `M ⊗_N M` the tensors `x n ⊗ y` and `x ⊗ n y` agree for `n` in `N`. -/
theorem TensorPower.tprod_pair_mul (x y : M) (n : N) :
    TensorPower.tprod N 2 ![x * n, y] = TensorPower.tprod N 2 ![x, n * y] := by
  have h := TensorPower.tprod_update_mul N 2 ![x, y] 0 1 rfl n
  have h1 : Function.update ![x, y] (0 : Fin 2) (![x, y] (0 : Fin 2) * n) = ![x * n, y] := by
    funext j
    fin_cases j <;> simp
  have h2 : Function.update ![x, y] (1 : Fin 2) (n * ![x, y] (1 : Fin 2)) = ![x, n * y] := by
    funext j
    fin_cases j <;> simp
  rw [← h1, ← h2]
  exact h

/-- On `x ⊗ y` in `M ⊗_N M`, the element `a ⊗ₜ op b` multiplies `x` by `a` on the left and `y`
by `b` on the right. -/
theorem TensorPower.tmul_smul_tprod_pair (a b x y : M) :
    (a ⊗ₜ[ℂ] op b) • TensorPower.tprod N 2 ![x, y] = TensorPower.tprod N 2 ![a * x, y * b] := by
  change (a ⊗ₜ[ℂ] op b) • TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![x, y]) =
    TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![a * x, y * b])
  rw [TensorPowerSucc.tmul_smul_mk_tprod]
  congr 2
  funext j
  fin_cases j <;> simp

/-- On `x ⊗ y ⊗ z`, the element `a ⊗ₜ op b` multiplies `x` by `a` on the left and `z` by `b` on
the right; the middle factor stays. -/
theorem TensorPower.tmul_smul_tprod_triple (a b x y z : M) :
    (a ⊗ₜ[ℂ] op b) • TensorPower.tprod N 3 ![x, y, z] =
      TensorPower.tprod N 3 ![a * x, y, z * b] := by
  change (a ⊗ₜ[ℂ] op b) • TensorPowerSucc.mk N 2 (FreePower.tprod 2 ![x, y, z]) =
    TensorPowerSucc.mk N 2 (FreePower.tprod 2 ![a * x, y, z * b])
  rw [TensorPowerSucc.tmul_smul_mk_tprod]
  congr 2
  funext j
  fin_cases j <;> simp [Fin.last]

/-- The action of a pair of subalgebras is the restriction of the action of `M` on both sides. -/
theorem TensorPower.subalgebra_smul_eq (P Q : Subalgebra ℂ M) (k : ℕ+) (p : P) (q : Q)
    (x : TensorPower N k) :
    (p ⊗ₜ[ℂ] op q : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x = ((p : M) ⊗ₜ[ℂ] op (q : M)) • x :=
  rfl

/-- The classes of the pure tensors span the tensor power. -/
theorem TensorPower.span_range_tprod (k : ℕ+) :
    Submodule.span ℂ (Set.range (TensorPower.tprod N k)) = ⊤ := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  refine eq_top_iff.2 fun x _ => ?_
  clear * - x
  induction x using TensorPowerSucc.induction_on with
  | tprod m => exact Submodule.subset_span ⟨m, rfl⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- A larger subalgebra gives more relations: for `N ≤ N'` the tensor power over `N'` is a
quotient of the tensor power over `N`, by a map of `M`-`M` bimodules that sends the class of a
pure tensor to its class. -/
theorem TensorPower.exists_linearMap_of_le {N N' : Subalgebra ℂ M} (h : N ≤ N') (k : ℕ+) :
    ∃ f : TensorPower N k →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPower N' k,
      Function.Surjective f ∧ ∀ m, f (TensorPower.tprod N k m) = TensorPower.tprod N' k m := by
  have hle : balancing N k.natPred ≤ (balancing N' k.natPred).comap LinearMap.id := by
    rw [Submodule.comap_id]
    refine Submodule.span_mono ?_
    rintro _ ⟨m, i, n, rfl⟩
    exact ⟨m, i, ⟨n, h n.2⟩, rfl⟩
  refine ⟨Submodule.mapQ _ _ LinearMap.id hle, fun y => ?_, fun m => rfl⟩
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective (balancing N' k.natPred) y
  exact ⟨Submodule.mkQ (balancing N k.natPred) t, rfl⟩

/-! ### The universal property -/

/-- The universal property: a `ℂ`-multilinear map on `k` elements of `M` that takes the same
value on `(⋯, x n, y, ⋯)` and `(⋯, x, n y, ⋯)` for `n` in `N` factors through the tensor power
over `N` in exactly one way. -/
theorem TensorPower.existsUnique_linearMap {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ+)
    (f : MultilinearMap ℂ (fun _ : Fin k => M) X)
    (hf : ∀ (m : Fin k → M) (i j : Fin k), (i : ℕ) + 1 = j → ∀ n : N,
      f (Function.update m i (m i * n)) = f (Function.update m j (n * m j))) :
    ∃! g : TensorPower N k →ₗ[ℂ] X, ∀ m, g (TensorPower.tprod N k m) = f m := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  have hf' : ∀ (m : Fin (k + 1) → M) (i : Fin k) (n : N),
      f (Function.update m i.castSucc (m i.castSucc * n)) =
        f (Function.update m i.succ (n * m i.succ)) :=
    fun m i n => hf m i.castSucc i.succ rfl n
  refine ⟨TensorPowerSucc.lift N k f hf', TensorPowerSucc.lift_mk_tprod N k f hf', fun g hg => ?_⟩
  ext x
  induction x using TensorPowerSucc.induction_on with
  | tprod m => exact (hg m).trans (TensorPowerSucc.lift_mk_tprod N k f hf' m).symm
  | add x y hx hy =>
    exact (map_add g x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-! ### One factor, `N = M`, `N = ℂ` -/

/-- With one factor the tensor power is `M` with its two multiplications. -/
theorem TensorPower.exists_linearEquiv_one :
    ∃ e : TensorPower N 1 ≃ₗ[ℂ] M,
      (∀ m, e (TensorPower.tprod N 1 m) = m 0) ∧
        ∀ (a b : M) (x : TensorPower N 1), e ((a ⊗ₜ[ℂ] op b) • x) = a * e x * b :=
  ⟨TensorPowerSucc.zeroEquiv N, TensorPowerSucc.zeroEquiv_mk_tprod N,
    TensorPowerSucc.zeroEquiv_tmul_smul N⟩

/-- Over `M` itself every tensor power is `M` with its two multiplications: the class of
`m 0 ⊗ ⋯ ⊗ m (k - 1)` corresponds to the product `m 0 * ⋯ * m (k - 1)`. -/
theorem TensorPower.exists_linearEquiv_top (k : ℕ+) :
    ∃ e : TensorPower (⊤ : Subalgebra ℂ M) k ≃ₗ[ℂ] M,
      (∀ m, e (TensorPower.tprod ⊤ k m) = (List.ofFn m).prod) ∧
        ∀ (a b : M) (x : TensorPower (⊤ : Subalgebra ℂ M) k),
          e ((a ⊗ₜ[ℂ] op b) • x) = a * e x * b := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact ⟨TensorPowerSucc.topEquiv k, TensorPowerSucc.topEquiv_mk_tprod k,
    TensorPowerSucc.topEquiv_tmul_smul k⟩

/-- Over the scalars nothing is divided out: the tensor power is Mathlib's tensor product over
`ℂ` of the family of `k` copies of `M`, with the same pure tensors. -/
theorem TensorPower.exists_linearEquiv_bot (k : ℕ+) :
    ∃ e : TensorPower (⊥ : Subalgebra ℂ M) k ≃ₗ[ℂ] ⨂[ℂ] _ : Fin k, M,
      ∀ m, e (TensorPower.tprod ⊥ k m) = PiTensorProduct.tprod ℂ m := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact ⟨(TensorPowerSucc.botEquiv k).symm,
    fun m => (TensorPowerSucc.botEquiv k).symm_apply_apply _⟩

/-- The number of factors: the tensor power over the scalars of an algebra of finite dimension
`d`, with `k` factors, has dimension `d ^ k`. -/
theorem TensorPower.finrank_bot_eq_pow [Module.Finite ℂ M] (k : ℕ+) :
    Module.finrank ℂ (TensorPower (⊥ : Subalgebra ℂ M) k) = Module.finrank ℂ M ^ (k : ℕ) := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact TensorPowerSucc.finrank_bot k

/-- The dimension of the tensor power of an algebra over itself is the dimension of the
algebra. -/
theorem TensorPower.finrank_top_eq (k : ℕ+) :
    Module.finrank ℂ (TensorPower (⊤ : Subalgebra ℂ M) k) = Module.finrank ℂ M :=
  (TensorPowerSucc.topEquiv k.natPred).finrank_eq

/-! ### Computations in `ℂ × ℂ` -/

/-- In `(ℂ × ℂ) ⊗_ℂ (ℂ × ℂ)` the tensor `(1, 0) ⊗ (0, 1)` is not zero. -/
theorem TensorPower.tprod_bot_prod_ne_zero :
    TensorPower.tprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![(1, 0), (0, 1)] ≠ 0 := by
  intro h
  have h1 : FreePower.tprod 1 ![((1, 0) : ℂ × ℂ), (0, 1)] = 0 :=
    TensorPowerSucc.mk_bot_injective 1 (h.trans (map_zero _).symm)
  have h2 := congrArg FreePower.fstMulSnd h1
  rw [FreePower.fstMulSnd_tprod] at h2
  simp at h2

/-- Over `ℂ × ℂ` itself the tensor `(1, 0) ⊗ (0, 1)` vanishes. -/
theorem TensorPower.tprod_top_prod_eq_zero :
    TensorPower.tprod (⊤ : Subalgebra ℂ (ℂ × ℂ)) 2 ![(1, 0), (0, 1)] = 0 := by
  have h := TensorPower.tprod_pair_mul (⊤ : Subalgebra ℂ (ℂ × ℂ)) (1, 0) (0, 1)
    ⟨(1, 0), Algebra.mem_top⟩
  have h1 : ((1, 0) : ℂ × ℂ) * ((1, 0) : ℂ × ℂ) = (1, 0) := by simp
  have h2 : FreePower.tprod 1 ![((1, 0) : ℂ × ℂ), ((1, 0) : ℂ × ℂ) * ((0, 1) : ℂ × ℂ)] = 0 := by
    refine FreePower.tprod_eq_zero 1 _ 1 ?_
    simp
  have h3 : TensorPower.tprod (⊤ : Subalgebra ℂ (ℂ × ℂ)) 2
      ![((1, 0) : ℂ × ℂ), ((1, 0) : ℂ × ℂ) * ((0, 1) : ℂ × ℂ)] = 0 :=
    (congrArg (TensorPowerSucc.mk (⊤ : Subalgebra ℂ (ℂ × ℂ)) 1) h2).trans (map_zero _)
  rw [h1] at h
  exact h.trans h3

/-- Right multiplication does not act on the first factor: in `(ℂ × ℂ) ⊗_ℂ (ℂ × ℂ)` the tensor
`(1 ⊗ 1) (1, 0)` is not `(1, 0) ⊗ 1`. -/
theorem TensorPower.op_smul_tprod_bot_prod_ne :
    ((1 : ℂ × ℂ) ⊗ₜ[ℂ] op ((1, 0) : ℂ × ℂ)) •
        TensorPower.tprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![1, 1] ≠
      TensorPower.tprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![(1, 0), 1] := by
  intro h
  rw [TensorPower.tmul_smul_tprod_pair] at h
  have h1 : FreePower.tprod 1 ![(1 : ℂ × ℂ) * 1, 1 * (1, 0)] =
      FreePower.tprod 1 ![((1, 0) : ℂ × ℂ), 1] := TensorPowerSucc.mk_bot_injective 1 h
  have h2 := congrArg FreePower.fstMulSnd h1
  rw [FreePower.fstMulSnd_tprod, FreePower.fstMulSnd_tprod] at h2
  simp at h2

/-- Left multiplication does not act on the last factor: in `(ℂ × ℂ) ⊗_ℂ (ℂ × ℂ)` the tensor
`(1, 0) (1 ⊗ 1)` is not `1 ⊗ (1, 0)`. -/
theorem TensorPower.tmul_smul_tprod_bot_prod_ne :
    (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] op (1 : ℂ × ℂ)) •
        TensorPower.tprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![1, 1] ≠
      TensorPower.tprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![1, (1, 0)] := by
  intro h
  rw [TensorPower.tmul_smul_tprod_pair] at h
  have h1 : FreePower.tprod 1 ![((1, 0) : ℂ × ℂ) * 1, 1 * 1] =
      FreePower.tprod 1 ![(1 : ℂ × ℂ), (1, 0)] := TensorPowerSucc.mk_bot_injective 1 h
  have h2 := congrArg FreePower.fstMulSnd h1
  rw [FreePower.fstMulSnd_tprod, FreePower.fstMulSnd_tprod] at h2
  simp at h2

/-- The tensor product `(ℂ × ℂ) ⊗_ℂ (ℂ × ℂ)`, with two factors, has dimension `4`. -/
theorem TensorPower.finrank_bot_prod :
    Module.finrank ℂ (TensorPower (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2) = 4 := by
  rw [TensorPower.finrank_bot_eq_pow, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- With three factors, `(ℂ × ℂ) ⊗_ℂ (ℂ × ℂ) ⊗_ℂ (ℂ × ℂ)` has dimension `8`. -/
theorem TensorPower.finrank_bot_prod_three :
    Module.finrank ℂ (TensorPower (⊥ : Subalgebra ℂ (ℂ × ℂ)) 3) = 8 := by
  rw [TensorPower.finrank_bot_eq_pow, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- The tensor product of `ℂ × ℂ` with itself over `ℂ × ℂ` has dimension `2`. -/
theorem TensorPower.finrank_top_prod :
    Module.finrank ℂ (TensorPower (⊤ : Subalgebra ℂ (ℂ × ℂ)) 2) = 2 := by
  rw [TensorPower.finrank_top_eq, Module.finrank_prod, Module.finrank_self]

/-! ### The multiplication map -/

/-- The multiplication `m 0 ⊗ ⋯ ⊗ m (k - 1) ↦ m 0 * ⋯ * m (k - 1)` is well defined on the tensor
power over every subalgebra. -/
theorem TensorPower.exists_linearMap_prod (k : ℕ+) :
    ∃ μ : TensorPower N k →ₗ[ℂ] M, ∀ m, μ (TensorPower.tprod N k m) = (List.ofFn m).prod := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact ⟨TensorPowerSucc.mulMapOf N k, TensorPowerSucc.mulMapOf_mk_tprod N k⟩

/-- The algebra `M` embeds in each of its tensor powers, by `x ↦ x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem TensorPower.tprod_mulSingle_injective (k : ℕ+) :
    Function.Injective fun x : M => TensorPower.tprod N k (Pi.mulSingle ⟨0, k.pos⟩ x) := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact TensorPowerSucc.incl_injective N k

/-- Each tensor power of an algebra of infinite dimension has infinite dimension. -/
theorem TensorPower.not_finite (k : ℕ+) (h : ¬ Module.Finite ℂ M) :
    ¬ Module.Finite ℂ (TensorPower N k) := fun _ =>
  h (Module.Finite.of_injective (TensorPowerSucc.incl N k.natPred)
    (TensorPowerSucc.incl_injective N k.natPred))

/-! ### A subalgebra over which the algebra has a basis -/

/-- Let every element of `M` be in exactly one way a combination `∑ n i * b i` of the finite
family `b` with coefficients `n i` in `N`. Then `M ⊗_N M` is the module of families of elements
of `M` indexed like `b`: the tensor `x ⊗ ∑ n i * b i` corresponds to the family `(x * n i)_i`,
and the correspondence respects the left multiplication by `M`. -/
theorem TensorPower.exists_linearEquiv_two_of_basis {ι : Type*} [Fintype ι] (b : ι → M)
    (h : ∀ y : M, ∃! n : ι → N, y = ∑ i, (n i : M) * b i) :
    ∃ e : TensorPower N 2 ≃ₗ[ℂ] (ι → M),
      (∀ (x : M) (n : ι → N),
        e (TensorPower.tprod N 2 ![x, ∑ i, (n i : M) * b i]) = fun i => x * n i) ∧
      ∀ (a : M) (t : TensorPower N 2), e ((a ⊗ₜ[ℂ] op (1 : M)) • t) = fun i => a * e t i := by
  classical
  obtain ⟨e, h1, -, h3⟩ := TensorPowerSucc.exists_linearEquiv_pi_of_existsUnique N b h
  exact ⟨e, h1, h3⟩

/-- With such a basis of `m` elements, and `M` of finite dimension `d`, the tensor power with two
factors has dimension `m * d`. -/
theorem TensorPower.finrank_two_of_basis [Module.Finite ℂ M] {ι : Type*} [Fintype ι] (b : ι → M)
    (h : ∀ y : M, ∃! n : ι → N, y = ∑ i, (n i : M) * b i) :
    Module.finrank ℂ (TensorPower N 2) = Fintype.card ι * Module.finrank ℂ M :=
  TensorPowerSucc.finrank_of_existsUnique N b h

/-- The matrices of size two over the diagonal matrices, a subalgebra that is neither the scalars
nor everything: the tensor power with two factors has dimension `8`. The identity and the matrix
that exchanges the two basis vectors form a basis over the diagonal matrices. -/
theorem TensorPower.finrank_diagonal_matrix :
    Module.finrank ℂ (TensorPower
      (Matrix.diagonalAlgHom ℂ : (Fin 2 → ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ).range 2) = 8 :=
  TensorPowerSucc.finrank_diagonal_two

/-- Over the scalars the tensor power with two factors of the matrices of size two has dimension
`16`. -/
theorem TensorPower.finrank_bot_matrix :
    Module.finrank ℂ (TensorPower (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2) = 16 := by
  rw [TensorPower.finrank_bot_eq_pow, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self]
  norm_num

/-- Over all matrices of size two it has dimension `4`. -/
theorem TensorPower.finrank_top_matrix :
    Module.finrank ℂ (TensorPower (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2) = 4 := by
  rw [TensorPower.finrank_top_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- The order of the factors counts: over all matrices of size two the tensor `E₁₁ ⊗ E₁₂` is not
zero, since its product is `E₁₂`. -/
theorem TensorPower.tprod_top_matrix_ne_zero :
    TensorPower.tprod (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2
      ![!![1, 0; 0, 0], !![0, 1; 0, 0]] ≠ 0 := by
  obtain ⟨μ, hμ⟩ :=
    TensorPower.exists_linearMap_prod (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2
  intro h
  have h1 : (List.ofFn (![!![1, 0; 0, 0], !![0, 1; 0, 0]] :
      Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)).prod = 0 :=
    (hμ _).symm.trans ((congrArg μ h).trans (map_zero μ))
  have h2 := congrFun (congrFun h1 0) 1
  simp [List.ofFn_succ, Matrix.mul_apply, Fin.sum_univ_two] at h2

/-- In the other order the tensor vanishes: `E₁₂ ⊗ E₁₁ = 1 ⊗ E₁₂ E₁₁ = 0` over all matrices of
size two. -/
theorem TensorPower.tprod_top_matrix_eq_zero :
    TensorPower.tprod (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2
      ![!![0, 1; 0, 0], !![1, 0; 0, 0]] = 0 := by
  have h := TensorPower.tprod_pair_mul (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1
    !![1, 0; 0, 0] ⟨!![0, 1; 0, 0], Algebra.mem_top⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = !![0, 1; 0, 0] := one_mul _
  have h2 : FreePower.tprod 1 ![(1 : Matrix (Fin 2) (Fin 2) ℂ),
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0]] = 0 := by
    refine FreePower.tprod_eq_zero 1 _ 1 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h3 : TensorPower.tprod (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 2
      ![(1 : Matrix (Fin 2) (Fin 2) ℂ),
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0]] = 0 :=
    (congrArg (TensorPowerSucc.mk (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1) h2).trans
      (map_zero _)
  rw [h1] at h
  exact h.trans h3

/-! ### A crossed product by the group with two elements -/

/-- Let `N` be a simple ring and `u` a unit of `M` outside `N` that normalises `N`, with
`M = N + N u`, as for the crossed product of `N` by an automorphism of order two. Then the tensor
power with one factor, which is `M`, is the direct sum of the `N`-`N` bimodules generated by `1`
and by `u`. -/
theorem TensorPower.isCompl_span_tprod_one_span_tprod_unit (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N) :
    IsCompl (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPower.tprod N 1 ![1]})
      (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPower.tprod N 1 ![(u : M)]}) := by
  have h := isCompl_span_mk_one_span_incl_unit hN u hu hu' hdec hnot
  have e1 : TensorPower.tprod N 1 ![1] = TensorPowerSucc.mk N 0 1 := by
    rw [← TensorPowerSucc.incl_one, TensorPowerSucc.incl_apply, FreePower.single_apply]
    show TensorPowerSucc.mk N 0 (FreePower.tprod 0 ![1]) = _
    congr 2
    funext i
    fin_cases i
    simp
  have e2 : TensorPower.tprod N 1 ![(u : M)] = TensorPowerSucc.incl N 0 (u : M) := by
    rw [TensorPowerSucc.incl_apply, FreePower.single_apply]
    show TensorPowerSucc.mk N 0 (FreePower.tprod 0 ![(u : M)]) = _
    congr 2
    funext i
    fin_cases i
    simp
  rw [e1, e2]
  exact h

/-- The second summand is `N` with the right action twisted by the conjugation with `u`. For a
unit `u` of `M` with `u N u⁻¹ ⊆ N`, the map `n ↦ n u` from `N` to `M`, the tensor power with one
factor, is injective, its image is the `N`-`N` bimodule generated by `u`, and it turns
`a n (u b u⁻¹)` into the action of `a ⊗ₜ op b`. -/
theorem TensorPower.exists_linearMap_span_tprod_unit (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) :
    ∃ φ : ↥N →ₗ[ℂ] TensorPower N 1, Function.Injective φ ∧
      (∀ n : N, φ n = TensorPower.tprod N 1 ![(n : M) * u]) ∧
      Set.range φ =
        (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPower.tprod N 1 ![(u : M)]} : Set _) ∧
      ∀ a b n : N, (a ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • φ n =
        φ (a * n * ⟨↑u * b * ↑u⁻¹, hu b b.2⟩) := by
  have key : ∀ x : M, TensorPower.tprod N 1 ![x] = TensorPowerSucc.incl N 0 x := by
    intro x
    rw [TensorPowerSucc.incl_apply, FreePower.single_apply]
    show TensorPowerSucc.mk N 0 (FreePower.tprod 0 ![x]) = _
    congr 2
    funext i
    fin_cases i
    simp
  obtain ⟨φ, h1, h2, h3, h4⟩ := TensorPowerSucc.exists_linearMap_span_incl_unit N u hu
  refine ⟨φ, h1, fun n => ?_, ?_, h4⟩
  · rw [key]
    exact h2 n
  · rw [key]
    exact h3

/-- The first summand is `N` with its two multiplications: the inclusion of `N` in `M`, the
tensor power with one factor, is injective, its image is the `N`-`N` bimodule generated by `1`,
and it turns `a n b` into the action of `a ⊗ₜ op b`. -/
theorem TensorPower.exists_linearMap_span_tprod_one :
    ∃ φ : ↥N →ₗ[ℂ] TensorPower N 1, Function.Injective φ ∧
      (∀ n : N, φ n = TensorPower.tprod N 1 ![(n : M)]) ∧
      Set.range φ =
        (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPower.tprod N 1 ![(1 : M)]} : Set _) ∧
      ∀ a b n : N, (a ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • φ n = φ (a * n * b) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := TensorPower.exists_linearMap_span_tprod_unit N 1
    (fun n hn => by simpa using hn)
  refine ⟨φ, h1, fun n => ?_, ?_, fun a b n => ?_⟩
  · rw [h2, Units.val_one, mul_one]
  · rw [h3, Units.val_one]
  · rw [h4]
    congr 2
    ext
    simp

/-- In the same situation every element of `M ⊗_N M` is `x ⊗ 1 + y ⊗ u` for exactly one pair of
elements `x`, `y` of `M`. -/
theorem TensorPower.existsUnique_tprod_add_tprod_unit (hN : IsSimpleRing N) (u : Mˣ)
    (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (t : TensorPower N 2) :
    ∃! p : M × M, t = TensorPower.tprod N 2 ![p.1, 1] + TensorPower.tprod N 2 ![p.2, ↑u] :=
  TensorPowerSucc.existsUnique_pair_add_pair_unit N hN u hu' hdec hnot t

/-! ### Central vectors -/

/-- Over the scalars every vector is central, so the central vectors of the tensor power with `k`
factors form a space of dimension `(dim M) ^ k`. -/
theorem TensorPower.finrank_central_bot [Module.Finite ℂ M] (k : ℕ+) :
    Set.finrank ℂ {t : TensorPower (⊥ : Subalgebra ℂ M) k | ∀ n : (⊥ : Subalgebra ℂ M),
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} =
      Module.finrank ℂ M ^ (k : ℕ) := by
  rw [← TensorPower.finrank_bot_eq_pow k]
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  refine (TensorPowerSucc.setFinrank_central ⊥ k).trans ?_
  rw [TensorPowerSucc.central_bot]
  exact finrank_top ℂ _

/-- Over `M` itself, when the centre of `M` is the scalars, the central vectors of every tensor
power form a space of dimension `1`. -/
theorem TensorPower.finrank_central_top [Algebra.IsCentral ℂ M] [Nontrivial M] (k : ℕ+) :
    Set.finrank ℂ {t : TensorPower (⊤ : Subalgebra ℂ M) k | ∀ n : (⊤ : Subalgebra ℂ M),
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} = 1 := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact (TensorPowerSucc.setFinrank_central ⊤ k).trans (TensorPowerSucc.finrank_central_top k)

/-- With one factor the central vectors are the centraliser of `N` in `M`: when that is the
scalars, they form a space of dimension `1`. -/
theorem TensorPower.finrank_central_one [Nontrivial M]
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    Set.finrank ℂ {t : TensorPower N 1 | ∀ n : N,
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} = 1 :=
  (TensorPowerSucc.setFinrank_central N 0).trans (TensorPowerSucc.finrank_central_zero N hcent)

/-- The central vectors of `M ⊗_N M` for a crossed product by the group with two elements. Let
`N` be a simple ring with trivial centraliser in `M`, and `u` a unit of `M` outside `N` that
normalises `N`, with `M = N + N u`. A vector `t` of `M ⊗_N M` satisfies `n t = t n` for all `n`
in `N` exactly when it is a combination of `1 ⊗ 1` and `u⁻¹ ⊗ u`. -/
theorem TensorPower.central_two_iff_of_unit (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (t : TensorPower N 2) :
    (∀ n : N, ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t) ↔
      ∃ c d : ℂ, t = c • TensorPower.tprod N 2 ![1, 1] +
        d • TensorPower.tprod N 2 ![(↑u⁻¹ : M), ↑u] :=
  TensorPowerSucc.mem_central_one_iff_of_unit N hN u hu hu' hdec hnot hcent

/-- In the same situation the central vectors of `M ⊗_N M` form a space of dimension `2`. -/
theorem TensorPower.finrank_central_two_of_unit (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    Set.finrank ℂ {t : TensorPower N 2 | ∀ n : N,
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} = 2 :=
  (TensorPowerSucc.setFinrank_central N 1).trans
    (TensorPowerSucc.finrank_central_one_of_unit N hN u hu hu' hdec hnot hcent)

/-! ### A subfactor of index two -/

/-- What the tests above give for a crossed product by the group with two elements, as one
statement about a subalgebra `N` of `M` and a unit `u` of `M`: `u N u⁻¹ ⊆ N`; the tensor power
with one factor is the direct sum of the `N`-`N` bimodules generated by `1` and by `u`; every
element of `M ⊗_N M` is `x ⊗ 1 + y ⊗ u` for exactly one pair `x`, `y`; and the central vectors
of the tensor powers with one and with two factors form spaces of dimensions `1` and `2`. -/
def TensorPower.IsSplitByUnit (N : Subalgebra ℂ M) (u : Mˣ) : Prop :=
  (∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) ∧
    IsCompl (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPower.tprod N 1 ![1]})
      (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPower.tprod N 1 ![(u : M)]}) ∧
    (∀ t : TensorPower N 2, ∃! p : M × M,
      t = TensorPower.tprod N 2 ![p.1, 1] + TensorPower.tprod N 2 ![p.2, ↑u]) ∧
    Set.finrank ℂ {t : TensorPower N 1 | ∀ n : N,
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} = 1 ∧
    Set.finrank ℂ {t : TensorPower N 2 | ∀ n : N,
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} = 2

/-- A simple ring `N` with trivial centraliser in `M = N + N u`, for a unit `u` of `M` outside
`N` that normalises `N`, is split by `u` in this sense. -/
theorem TensorPower.isSplitByUnit_of_unit (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    TensorPower.IsSplitByUnit N u :=
  have : Nontrivial M := nontrivial_of_ne (↑u) 0 fun h => hnot (h ▸ N.zero_mem)
  ⟨hu, TensorPower.isCompl_span_tprod_one_span_tprod_unit N hN u hu hu' hdec hnot,
    fun t => TensorPower.existsUnique_tprod_add_tprod_unit N hN u hu' hdec hnot t,
    TensorPower.finrank_central_one N hcent,
    TensorPower.finrank_central_two_of_unit N hN u hu hu' hdec hnot hcent⟩

/-- A subfactor of index two. In the von Neumann algebra `M` of the affine group of the rational
line, let `N` be the fixed points of the automorphism of order two that changes the sign of the
translations by the maps `x ↦ a x + b` with `a < 0`. Both are factors of type II₁, the index
`[M : N]` is `2`, every tensor power has infinite dimension, and some unit `u` of `M` splits `N`
in the sense above: `M` is the direct sum of the `N`-`N` bimodules generated by `1` and by `u`,
every element of `M ⊗_N M` is `x ⊗ 1 + y ⊗ u` for exactly one pair `x`, `y`, and the central
vectors of `M` and of `M ⊗_N M` form spaces of dimensions `1` and `2`. -/
theorem TensorPower.exists_isIIOneFactor_isSplitByUnit :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        (∀ k : ℕ+, ¬ Module.Finite ℂ
          (TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k)) ∧
        ∃ u : (↥M.toSubalgebra)ˣ,
          TensorPower.IsSplitByUnit (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) u := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  have hN := GroupVonNeumann.isSimpleRing_comap_fixedVN_posAffine
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤,
    GroupVonNeumann.isIIOneFactor_fixedVN_posAffine, GroupVonNeumann.isIIOneFactor_groupVN_affine,
    GroupVonNeumann.fixedVN_le _,
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine.2.2,
    fun k => TensorPower.not_finite _ k GroupVonNeumann.isIIOneFactor_groupVN_affine.2.1,
    u, TensorPower.isSplitByUnit_of_unit _ hN u h1 h2 h3 h4 h5⟩

end Subfactor
