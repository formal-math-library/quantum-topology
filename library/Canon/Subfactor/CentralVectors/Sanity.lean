import Canon.Subfactor.CentralVectors
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.Bimodule.Sanity
import Canon.Subfactor.PrincipalGraph.Sanity
import Canon.Subfactor.Extremal.Sanity
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Lemmas.VonNeumann.SimpleFactor

/-!
# Tests for the central vectors of the tensor powers of a subfactor

The tests check `Subfactor.centralVectors N M hN hM hNM hfin k` against what the space `V_k` of
central vectors of `M ⊗_N ⋯ ⊗_N M`, with `k` factors, is for a subfactor `N ≤ M` of finite index,
and `Subfactor.TensorPower.centralVectors N k`, through which it is defined, for subalgebras.

* Subfactors of finite index: `V_k` is the space of central vectors of the tensor power over `N`
  seen as a subalgebra of `M`; `1 ⊗ ⋯ ⊗ 1` is central; `V_1` is the relative commutant `N' ∩ M`,
  `Subfactor.relativeCommutant`, and never the whole of `M`. For a factor in itself every `V_k`
  has dimension `1`. For the subfactor of index `2` of the von Neumann algebra of the affine
  group of the rational line `V_1` and `V_2` have dimensions `1` and `2`, inside tensor powers of
  infinite dimension. For a factor inside the matrices of size two over it, a subfactor of index
  `4`, `V_1` contains vectors that are not multiples of `1`.
* General facts for a subalgebra `N` of a complex algebra `M`: `1 ⊗ ⋯ ⊗ 1` is central; a central
  vector is fixed by the conjugation with a unit of `N`; an element of `M` that commutes with `N`
  multiplies central vectors to central vectors on both sides.
* One factor: the central vectors are the centraliser of `N` in `M`.
* The scalars in `M`: every vector is central, so the dimension is `(dim M) ^ k`.
* `N = M` with centre the scalars: the dimension is `1`.
* A crossed product by the group with two elements, `M = N + N u`: the central vectors with two
  factors are spanned by `1 ⊗ 1` and `u⁻¹ ⊗ u`, and `u ⊗ 1` is not central.
* The dimensions are the numbers of walks of length `2 k` from the base vertex to itself on the
  principal graph, as for the relative commutants `N' ∩ M_{k-1}` of the Jones tower.
* Vectors that are not central, in the matrices of size two.
-/

namespace Subfactor

namespace CentralVectorsSanity

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-! ### General facts -/

/-- The space of central vectors is the one that the lemmas on tensor powers compute. -/
theorem centralVectors_eq_central (k : ℕ+) :
    TensorPower.centralVectors N k = TensorPowerSucc.central N k.natPred :=
  rfl

/-- The dimension of `V_k` is the dimension of the span of the set of central vectors. -/
theorem finrank_centralVectors_eq_setFinrank (k : ℕ+) :
    Module.finrank ℂ (TensorPower.centralVectors N k) =
      Set.finrank ℂ {t : TensorPower N k | ∀ n : N,
        ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} :=
  (TensorPowerSucc.setFinrank_central N k.natPred).symm

/-- The class of `x` in the first factor and `1` elsewhere is the class of `x` in any other
factor and `1` elsewhere, for `x` in `N`. -/
theorem mk_single_eq (k : ℕ) (n : N) (j : Fin (k + 1)) :
    TensorPowerSucc.mk N k (FreePower.single k 0 (n : M)) =
      TensorPowerSucc.mk N k (FreePower.single k j (n : M)) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < k := by omega
    have h := TensorPowerSucc.mk_mul_single N k 1 ⟨j, hj'⟩ n
    rw [one_mul, mul_one] at h
    exact (ih (by omega)).trans h

/-- The class of `1` is central in the tensor power with `k + 1` factors. -/
theorem mk_one_mem_central (k : ℕ) :
    TensorPowerSucc.mk N k 1 ∈ TensorPowerSucc.central N k := by
  intro n
  have h2 : ((n : M) ⊗ₜ[ℂ] op (1 : M)) • (1 : FreePower M k) = FreePower.single k 0 (n : M) := by
    rw [FreePower.tmul_smul, map_one (FreePower.single k (Fin.last k)), mul_one, mul_one]
  have h3 : ((1 : M) ⊗ₜ[ℂ] op (n : M)) • (1 : FreePower M k) =
      FreePower.single k (Fin.last k) (n : M) := by
    rw [FreePower.tmul_smul, map_one (FreePower.single k 0), one_mul, one_mul]
  rw [← map_smul, ← map_smul, h2, h3]
  exact mk_single_eq N k n (Fin.last k)

/-- The vector `1 ⊗ ⋯ ⊗ 1` is central. -/
theorem tprod_one_mem_centralVectors (k : ℕ+) :
    TensorPower.tprod N k (fun _ => 1) ∈ TensorPower.centralVectors N k := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  have h1 : TensorPower.tprod N k.succPNat (fun _ => (1 : M)) = TensorPowerSucc.mk N k 1 :=
    congrArg (TensorPowerSucc.mk N k) (PiTensorProduct.one_def (R := ℂ)).symm
  exact h1 ▸ mk_one_mem_central N k

/-- A central vector is fixed by the conjugation with a unit of `N`: `a t b = t` for `a`, `b` in
`N` with `a b = 1`. -/
theorem tmul_smul_eq_of_mem_centralVectors {k : ℕ+} {t : TensorPower N k}
    (ht : t ∈ TensorPower.centralVectors N k) (a b : N) (hab : (a : M) * b = 1) :
    ((a : M) ⊗ₜ[ℂ] op (b : M)) • t = t := by
  have h : (a : M) ⊗ₜ[ℂ] op (b : M) =
      ((a : M) ⊗ₜ[ℂ] op (1 : M)) * ((1 : M) ⊗ₜ[ℂ] op (b : M)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← op_mul, mul_one]
  rw [h, mul_smul, ← ht b, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, hab, ← op_mul, mul_one,
    op_one, ← Algebra.TensorProduct.one_def]
  exact one_smul (M ⊗[ℂ] Mᵐᵒᵖ) t

/-- An element `z` of `M` that commutes with `N` multiplies central vectors to central vectors,
on the left and on the right: `V_k` is a bimodule over the relative commutant `N' ∩ M`. -/
theorem smul_mem_centralVectors {k : ℕ+} {t : TensorPower N k}
    (ht : t ∈ TensorPower.centralVectors N k)
    {z w : M} (hz : ∀ n ∈ N, n * z = z * n) (hw : ∀ n ∈ N, n * w = w * n) :
    (z ⊗ₜ[ℂ] op w) • t ∈ TensorPower.centralVectors N k := by
  intro n
  have h1 : ((n : M) ⊗ₜ[ℂ] op (1 : M)) * (z ⊗ₜ[ℂ] op w) =
      (z ⊗ₜ[ℂ] op w) * ((n : M) ⊗ₜ[ℂ] op (1 : M)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hz n n.2,
      ← op_mul, ← op_mul, mul_one, one_mul]
  have h2 : ((1 : M) ⊗ₜ[ℂ] op (n : M)) * (z ⊗ₜ[ℂ] op w) =
      (z ⊗ₜ[ℂ] op w) * ((1 : M) ⊗ₜ[ℂ] op (n : M)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, ← op_mul, ← op_mul, hw n n.2]
  rw [← mul_smul, h1, mul_smul, ht n, ← mul_smul, ← h2, mul_smul]

/-! ### One factor: the relative commutant -/

/-- With one factor, where the tensor power is `M`, a vector is central exactly when it commutes
with every element of `N`. -/
theorem mem_centralVectors_one_iff {t : TensorPower N 1} :
    t ∈ TensorPower.centralVectors N 1 ↔
      ∀ n ∈ N, n * TensorPowerSucc.zeroEquiv N t = TensorPowerSucc.zeroEquiv N t * n :=
  TensorPowerSucc.mem_central_zero_iff N

/-- With one factor the central vectors are the centraliser of `N` in `M`: the class of `x` is
central exactly when `x` commutes with every element of `N`. -/
theorem tprod_mem_centralVectors_one_iff (x : M) :
    TensorPower.tprod N 1 ![x] ∈ TensorPower.centralVectors N 1 ↔
      x ∈ Subalgebra.centralizer ℂ (N : Set M) := by
  have hx : TensorPowerSucc.zeroEquiv N (TensorPower.tprod N 1 ![x]) = x :=
    TensorPowerSucc.zeroEquiv_mk_tprod N _
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h n hn
    have h1 := (mem_centralVectors_one_iff N).1 h n hn
    rwa [hx] at h1
  · intro h
    refine (mem_centralVectors_one_iff N).2 fun n hn => ?_
    rw [hx]
    exact h n hn

/-- With one factor, when only the scalars of `M` commute with `N`, the space of central vectors
has dimension `1`. -/
theorem finrank_centralVectors_one [Nontrivial M]
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    Module.finrank ℂ (TensorPower.centralVectors N 1) = 1 :=
  TensorPowerSucc.finrank_central_zero N hcent

/-! ### The scalars and the whole algebra -/

/-- Over the scalars every vector is central. -/
theorem centralVectors_bot (k : ℕ+) : TensorPower.centralVectors (⊥ : Subalgebra ℂ M) k = ⊤ :=
  TensorPowerSucc.central_bot k.natPred

/-- Over the scalars in an algebra of finite dimension `d` the space `V_k` has dimension `d ^ k`:
the dimension of the relative commutant `ℂ' ∩ M_{k-1}`, which is all of `M_{k-1}`. -/
theorem finrank_centralVectors_bot [Module.Finite ℂ M] (k : ℕ+) :
    Module.finrank ℂ (TensorPower.centralVectors (⊥ : Subalgebra ℂ M) k) =
      Module.finrank ℂ M ^ (k : ℕ) := by
  rw [centralVectors_bot, finrank_top]
  exact TensorPower.finrank_bot_eq_pow k

/-- Over `M` itself, where the tensor power is `M` by multiplying the factors, a vector is central
exactly when the product of its factors is in the centre of `M`. -/
theorem mem_centralVectors_top_iff {k : ℕ+} {t : TensorPower (⊤ : Subalgebra ℂ M) k} :
    t ∈ TensorPower.centralVectors (⊤ : Subalgebra ℂ M) k ↔
      ∀ x : M,
        x * TensorPowerSucc.topEquiv k.natPred t = TensorPowerSucc.topEquiv k.natPred t * x :=
  TensorPowerSucc.mem_central_top_iff

/-- Over `M` itself, when the centre of `M` is the scalars, `V_k` is the line spanned by
`1 ⊗ ⋯ ⊗ 1`, for every `k`. -/
theorem centralVectors_top [Algebra.IsCentral ℂ M] (k : ℕ+) :
    TensorPower.centralVectors (⊤ : Subalgebra ℂ M) k =
      Submodule.span ℂ {TensorPower.tprod (⊤ : Subalgebra ℂ M) k fun _ => 1} := by
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  have h1 : TensorPower.tprod (⊤ : Subalgebra ℂ M) k.succPNat (fun _ => (1 : M)) =
      TensorPowerSucc.incl ⊤ k 1 :=
    (congrArg (TensorPowerSucc.mk ⊤ k) (PiTensorProduct.one_def (R := ℂ)).symm).trans
      (TensorPowerSucc.incl_one ⊤ k).symm
  rw [h1]
  exact TensorPowerSucc.central_top k

/-- Over `M` itself, when the centre of `M` is the scalars, `V_k` has dimension `1`. -/
theorem finrank_centralVectors_top [Algebra.IsCentral ℂ M] [Nontrivial M] (k : ℕ+) :
    Module.finrank ℂ (TensorPower.centralVectors (⊤ : Subalgebra ℂ M) k) = 1 :=
  TensorPowerSucc.finrank_central_top k.natPred

/-! ### A crossed product by the group with two elements -/

section Unit

variable (hN : IsSimpleRing N) (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N)
  (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
  (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
  (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))

include hN hu hu' hdec hnot hcent in
/-- Let `N` be a simple ring with trivial centraliser in `M`, and `u` a unit of `M` outside `N`
that normalises `N`, with `M = N + N u`. Then `V_2` consists of the combinations of `1 ⊗ 1` and
`u⁻¹ ⊗ u`. -/
theorem mem_centralVectors_two_iff_of_unit (t : TensorPower N 2) :
    t ∈ TensorPower.centralVectors N 2 ↔ ∃ c d : ℂ, t = c • TensorPower.tprod N 2 ![1, 1] +
      d • TensorPower.tprod N 2 ![(↑u⁻¹ : M), ↑u] :=
  TensorPowerSucc.mem_central_one_iff_of_unit N hN u hu hu' hdec hnot hcent

include hN hu hu' hdec hnot hcent in
/-- In the same situation `V_1` has dimension `1` and `V_2` has dimension `2`, the dimensions of
the relative commutants `N' ∩ M` and `N' ∩ M_1` of a subfactor of index `2`. -/
theorem finrank_centralVectors_of_unit :
    Module.finrank ℂ (TensorPower.centralVectors N 1) = 1 ∧
      Module.finrank ℂ (TensorPower.centralVectors N 2) = 2 :=
  have : Nontrivial M := nontrivial_of_ne (↑u) 0 fun h => hnot (h ▸ N.zero_mem)
  ⟨finrank_centralVectors_one N hcent,
    TensorPowerSucc.finrank_central_one_of_unit N hN u hu hu' hdec hnot hcent⟩

include hN hu hu' hdec hnot hcent in
/-- In the same situation the vector `u ⊗ 1` is not central. -/
theorem tprod_unit_one_notMem_centralVectors :
    TensorPower.tprod N 2 ![(↑u : M), 1] ∉ TensorPower.centralVectors N 2 := by
  intro h
  obtain ⟨c, d, hcd⟩ := (mem_centralVectors_two_iff_of_unit N hN u hu hu' hdec hnot hcent _).1 h
  have h1 : (TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![(↑u : M), 1]) : TensorPowerSucc N 1) =
      TensorPowerSucc.pair N (↑u : M) 1 + TensorPowerSucc.pair N (0 : M) ↑u := by
    rw [map_zero, LinearMap.zero_apply, add_zero, TensorPowerSucc.pair_apply]
  have h2 : (TensorPowerSucc.mk N 1 (FreePower.tprod 1 ![(↑u : M), 1]) : TensorPowerSucc N 1) =
      TensorPowerSucc.pair N (c • (1 : M)) 1 + TensorPowerSucc.pair N (d • (↑u⁻¹ : M)) ↑u := by
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      TensorPowerSucc.pair_apply, TensorPowerSucc.pair_apply]
    exact hcd
  have h3 := (TensorPowerSucc.existsUnique_pair_add_pair_unit N hN u hu' hdec hnot _).unique
    (y₁ := ((↑u : M), (0 : M))) (y₂ := (c • (1 : M), d • (↑u⁻¹ : M))) h1 h2
  have h4 : (↑u : M) = c • (1 : M) := congrArg Prod.fst h3
  exact hnot (h4 ▸ N.smul_mem N.one_mem c)

include hN hu hu' hdec hnot hcent in
/-- In the same situation the dimension of `V_k`, for `k = 1` and `k = 2`, is the number of walks
of length `2 k` from the base vertex to itself on the principal graph, in any presentation on
finitely many vertices; the entries of the powers of the adjacency matrix count the walks. This
is how the dimension of the relative commutant `N' ∩ M_{k-1}` is read off the principal graph. -/
theorem finrank_centralVectors_eq_walks_of_unit {V : Type v} [Fintype V] [DecidableEq V]
    {Γ : PointedGraph V} (h : IsPrincipalGraph N Γ) (k : ℕ+) (hk : k ≤ 2) :
    Module.finrank ℂ (TensorPower.centralVectors N k) =
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base :=
  (finrank_centralVectors_eq_setFinrank N k).trans
    (finrank_central_eq_walks_of_normalizing_unit N hN u hu hu' hdec hnot hcent (Or.inl h) k hk).1

end Unit

/-- Over a simple ring `M` with centre `ℂ` in itself, the dimension of `V_k` is the number of
walks of length `2 k` from the base vertex to itself on the principal graph. -/
theorem finrank_centralVectors_top_eq_walks [IsSimpleRing M] [Algebra.IsCentral ℂ M]
    {V : Type v} [Fintype V] [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph (⊤ : Subalgebra ℂ M) Γ) (k : ℕ+) :
    Module.finrank ℂ (TensorPower.centralVectors (⊤ : Subalgebra ℂ M) k) =
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base :=
  (finrank_centralVectors_eq_setFinrank ⊤ k).trans (finrank_central_top_eq_walks (Or.inl h) k).1

/-- For the scalars in the matrices of size `n + 1`, the dimension `(n + 1) ^ (2 k)` of `V_k` is
the number of walks of length `2 k` from the base vertex to itself on the principal graph. -/
theorem finrank_centralVectors_bot_matrix_eq_walks (n : ℕ) {V : Type v} [Fintype V]
    [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) Γ) (k : ℕ+) :
    Module.finrank ℂ
        (TensorPower.centralVectors (⊥ : Subalgebra ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) k) =
        (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base ∧
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = (n + 1) ^ (2 * (k : ℕ)) :=
  have h1 := finrank_central_bot_matrix_eq_walks n ⊥ rfl (Or.inl h) k
  ⟨(finrank_centralVectors_eq_setFinrank ⊥ k).trans h1.1, h1.2⟩

/-! ### Matrices of size two -/

/-- In the matrices of size two over themselves the matrix unit `E₀₁` is not central. -/
theorem tprod_single_notMem_centralVectors_top :
    TensorPower.tprod (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 ![Matrix.single 0 1 1] ∉
      TensorPower.centralVectors (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
  rw [tprod_mem_centralVectors_one_iff, Subalgebra.mem_centralizer_iff]
  intro h
  have h1 := h (Matrix.single 0 0 1) Algebra.mem_top
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

/-- Over the scalars the matrix unit `E₀₁` is central. -/
theorem tprod_single_mem_centralVectors_bot :
    TensorPower.tprod (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 ![Matrix.single 0 1 1] ∈
      TensorPower.centralVectors (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
  rw [centralVectors_bot]
  exact Submodule.mem_top

/-- Over the diagonal matrices, a subalgebra that is neither the scalars nor everything, the
matrix unit `E_ij` is central exactly when `i = j`: the diagonal matrices are their own relative
commutant. -/
theorem tprod_single_mem_centralVectors_diagonal_iff (i j : Fin 2) :
    TensorPower.tprod
        (Matrix.diagonalAlgHom ℂ : (Fin 2 → ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ).range 1
        ![Matrix.single i j 1] ∈
      TensorPower.centralVectors
        (Matrix.diagonalAlgHom ℂ : (Fin 2 → ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ).range 1 ↔
      i = j := by
  rw [tprod_mem_centralVectors_one_iff, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    by_contra hij
    have h1 := h (Matrix.diagonal fun l => if l = i then 1 else 0) ⟨_, rfl⟩
    have h2 := congrFun (congrFun h1 i) j
    simp [Ne.symm hij] at h2
  · rintro rfl d ⟨d, rfl⟩
    have hd : (Matrix.diagonalAlgHom ℂ : (Fin 2 → ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ).toRingHom d =
        Matrix.diagonal d := rfl
    rw [hd]
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    by_cases ha : i = a
    · by_cases hb : i = b
      · subst ha
        subst hb
        simp [mul_comm]
      · simp [hb]
    · simp [ha]

/-- For the scalars in the matrices of size two, `V_k` has dimension `4 ^ k`; over the matrices
themselves it has dimension `1`. -/
theorem finrank_centralVectors_matrix (k : ℕ+) :
    Module.finrank ℂ (TensorPower.centralVectors (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) k) =
        4 ^ (k : ℕ) ∧
      Module.finrank ℂ
        (TensorPower.centralVectors (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) k) = 1 := by
  refine ⟨?_, finrank_centralVectors_top k⟩
  rw [finrank_centralVectors_bot, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-! ### Subfactors of finite index -/

section Subfactor

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
  (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)

/-- For a subfactor of finite index, `V_k` is the space of central vectors of the tensor power
over `N` seen as a subalgebra of `M`, whatever the proofs of the hypotheses. -/
theorem centralVectors_eq (k : ℕ+) :
    centralVectors N M hN hM hNM hfin k =
      TensorPower.centralVectors (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k :=
  rfl

/-- A vector of the tensor power lies in `V_k` exactly when `n t = t n` for every operator `n`
of `N`. -/
theorem mem_centralVectors_iff {k : ℕ+}
    (t : TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    t ∈ centralVectors N M hN hM hNM hfin k ↔
      ∀ n : ↥M.toSubalgebra, (n : H →L[ℂ] H) ∈ N →
        (n ⊗ₜ[ℂ] op (1 : ↥M.toSubalgebra)) • t = ((1 : ↥M.toSubalgebra) ⊗ₜ[ℂ] op n) • t :=
  ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩

/-- The vector `1 ⊗ ⋯ ⊗ 1` lies in `V_k`. -/
theorem tprod_one_mem (k : ℕ+) :
    TensorPower.tprod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k (fun _ => 1) ∈
      centralVectors N M hN hM hNM hfin k :=
  tprod_one_mem_centralVectors _ k

/-- The space `V_1` is the relative commutant `N' ∩ M`: a vector of the tensor power with one
factor lies in `V_1` exactly when the operator of `M` that it corresponds to lies in
`Subfactor.relativeCommutant`. -/
theorem mem_centralVectors_one_iff_mem_relativeCommutant
    (t : TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) 1) :
    t ∈ centralVectors N M hN hM hNM hfin 1 ↔
      ((TensorPowerSucc.zeroEquiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) t :
          ↥M.toSubalgebra) : H →L[ℂ] H) ∈
        relativeCommutant N.toStarSubalgebra M.toStarSubalgebra := by
  rw [centralVectors_eq, mem_centralVectors_one_iff]
  generalize TensorPowerSucc.zeroEquiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) t = z
  have hmem : (z : H →L[ℂ] H) ∈ relativeCommutant N.toStarSubalgebra M.toStarSubalgebra ↔
      (z : H →L[ℂ] H) ∈ StarSubalgebra.centralizer ℂ (N.toStarSubalgebra : Set (H →L[ℂ] H)) :=
    ⟨fun h => (StarSubalgebra.mem_inf.1 h).1, fun h => StarSubalgebra.mem_inf.2 ⟨h, z.2⟩⟩
  rw [hmem, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g hg
    have hg' : star g ∈ N := star_mem hg
    exact ⟨congrArg Subtype.val (h ⟨g, hNM hg⟩ hg), congrArg Subtype.val (h ⟨star g, hNM hg'⟩ hg')⟩
  · intro h n hn
    exact Subtype.ext (h n hn).1

/-- The space `V_1` is never the whole tensor power: a factor of type II₁ is not commutative, so
some operator of `N` is not central. -/
theorem centralVectors_one_ne_top : centralVectors N M hN hM hNM hfin 1 ≠ ⊤ := by
  intro htop
  have hcomm : ∀ x : ↥M.toSubalgebra, ∀ n : ↥M.toSubalgebra, (n : H →L[ℂ] H) ∈ N →
      n * x = x * n := by
    intro x n hn
    obtain ⟨t, ht⟩ : ∃ t : TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) 1,
        TensorPowerSucc.zeroEquiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) t = x :=
      (TensorPowerSucc.zeroEquiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).surjective x
    have hx : t ∈ centralVectors N M hN hM hNM hfin 1 := htop ▸ Submodule.mem_top
    have h := (mem_centralVectors_one_iff _).1 hx n hn
    rwa [ht] at h
  have hcen := hM.isCentral
  have hscalar : ∀ n ∈ N, ∃ c : ℂ, n = c • (1 : H →L[ℂ] H) := by
    intro n hn
    have hmem : (⟨n, hNM hn⟩ : ↥M.toSubalgebra) ∈ Subalgebra.center ℂ ↥M.toSubalgebra :=
      Subalgebra.mem_center_iff.2 fun x => (hcomm x ⟨n, hNM hn⟩ hn).symm
    obtain ⟨c, hc⟩ := Algebra.IsCentral.out hmem
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm⟩
  refine hN.2.1 (Module.Finite.of_surjective
    (LinearMap.toSpanSingleton ℂ ↥N.toStarSubalgebra 1) fun y => ?_)
  obtain ⟨c, hc⟩ := hscalar y y.2
  exact ⟨c, Subtype.ext hc.symm⟩

/-- A factor of type II₁ in itself, the subfactor of index `1`: every `V_k` has dimension `1`,
and every tensor power has infinite dimension. -/
theorem finrank_centralVectors_self (hfin' : VonNeumannAlgebra.jonesIndex M M ≠ ⊤) (k : ℕ+) :
    VonNeumannAlgebra.jonesIndex M M = 1 ∧
      Module.finrank ℂ (centralVectors M M hM hM le_rfl hfin' k) = 1 ∧
      ¬ Module.Finite ℂ (TensorPower (Subalgebra.comap M.toSubalgebra.val M.toSubalgebra) k) := by
  have h1 := hM.isCentral
  have h2 := hM.isSimpleRing
  have key : ∀ S : Subalgebra ℂ ↥M.toSubalgebra, S = ⊤ →
      Module.finrank ℂ (TensorPower.centralVectors S k) = 1 ∧
        ¬ Module.Finite ℂ (TensorPower S k) := by
    rintro S rfl
    exact ⟨finrank_centralVectors_top k, TensorPower.not_finite _ k hM.2.1⟩
  exact ⟨jonesIndex_self hM.2.2, key _ (eq_top_iff.2 fun x _ => x.2)⟩

/-- A subfactor of index two. In the von Neumann algebra `M` of the affine group of the rational
line, let `N` be the fixed points of the automorphism of order two that changes the sign of the
translations by the maps `x ↦ a x + b` with `a < 0`. Both are factors of type II₁ and the index
`[M : N]` is `2`. Every tensor power `M ⊗_N ⋯ ⊗_N M` has infinite dimension, while `V_1` and `V_2`
have dimensions `1` and `2`. -/
theorem exists_isIIOneFactor_finrank_centralVectors :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤),
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        (∀ k : ℕ+, ¬ Module.Finite ℂ
          (TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k)) ∧
        Module.finrank ℂ (centralVectors N M hN hM hNM hfin 1) = 1 ∧
        Module.finrank ℂ (centralVectors N M hN hM hNM hfin 2) = 2 := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  have hN := GroupVonNeumann.isSimpleRing_comap_fixedVN_posAffine
  have hdim := finrank_centralVectors_of_unit _ hN u h1 h2 h3 h4 h5
  have hidx := VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine.2.2
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤,
    GroupVonNeumann.isIIOneFactor_fixedVN_posAffine, GroupVonNeumann.isIIOneFactor_groupVN_affine,
    GroupVonNeumann.fixedVN_le _, by rw [hidx]; exact ENNReal.ofNat_ne_top, hidx,
    fun k => TensorPower.not_finite _ k GroupVonNeumann.isIIOneFactor_groupVN_affine.2.1,
    hdim.1, hdim.2⟩

/-- A subfactor of index four that is not irreducible: a factor of type II₁ inside the matrices
of size two over it. Here `V_1` contains a vector that is not a multiple of `1`, the class of an
operator of `N' ∩ M` that is not a scalar. -/
theorem exists_isIIOneFactor_nonscalar_mem_centralVectors :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (x : ↥M.toSubalgebra),
        VonNeumannAlgebra.jonesIndex N M = 4 ∧
        TensorPower.tprod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) 1 ![x] ∈
          centralVectors N M hN hM hNM hfin 1 ∧
        ∀ c : ℂ, x ≠ c • (1 : ↥M.toSubalgebra) := by
  obtain ⟨N, M, hN, hM, h4, hext, hirr⟩ := exists_isIIOneFactor_isExtremal_not_isIrreducible
  have hNM : N ≤ M := hext.2.2.1
  have hex : ∃ x ∈ M, x ∈ N.commutant ∧ ∀ c : ℂ, x ≠ c • (1 : _ →L[ℂ] _) := by
    by_contra hcon
    refine hirr ⟨hNM, fun x hx hx' => ?_⟩
    by_contra hc
    exact hcon ⟨x, hx, hx', fun c hxc => hc ⟨c, hxc⟩⟩
  obtain ⟨x, hx, hx', hxc⟩ := hex
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, hN, hM, hNM, hext.2.2.2.1,
    ⟨x, hx⟩, h4, ?_, fun c hc => hxc c ?_⟩
  · rw [centralVectors_eq, tprod_mem_centralVectors_one_iff, Subalgebra.mem_centralizer_iff]
    intro n hn
    exact Subtype.ext ((VonNeumannAlgebra.mem_commutant_iff.1 hx' n hn))
  · exact congrArg Subtype.val hc

end Subfactor

end CentralVectorsSanity

end Subfactor
