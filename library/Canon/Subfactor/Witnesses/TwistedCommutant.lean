import Canon.Subfactor.Witnesses.TwistedTower
import Canon.Subfactor.RelativeCommutant
import Canon.Lemmas.TensorTower.Torus
import Canon.Lemmas.Subfactor.TowerWords
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The higher relative commutants of the twisted tower

For a star-subalgebra `A` of `C` with trivial centre and a unitary `U` of `C` that normalises `A`
and no nontrivial power of which acts on `A` as an inner automorphism, the higher relative
commutants of the twisted tower `twistedLevel A U` are the torus-invariant parts of the algebras
of intervals of sites: `(T i)' ∩ T j = {m ⊗ 1 : m ∈ torus i j}`.

## Method

The matrices over `C` indexed by the configurations `s` of the sites below `K` embed in
`TensorTower 2 ⊗ C` by `X ↦ ∑ e_{st} ⊗ X s t`. Write `w s` for the charge of `s`: the number of
even sites with value `1` minus the number of odd ones. The product of the diagonal unitaries of
the sites below `K` is the diagonal matrix of the `U ^ w s`, and the charge of the tower of matrix
algebras is the diagonal matrix of the `w s`. So the twisted level `K` consists of the matrices
`(U ^ w s * b s t * (U ^ w t)⋆)` with all `b s t` in `A`, and the statement is verified entry by
entry.
-/

open scoped TensorProduct
open TensorTower

namespace Subfactor

namespace TwistedTower

variable {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-! ### Matrices over `C` indexed by configurations -/

/-- The embedding of the matrices over `C` indexed by the configurations of the sites below `K`
in the amplified tensor power: the matrix `X` goes to the sum of the `e_{st} ⊗ X s t`. -/
private noncomputable def matEmb (K : ℕ) :
    Matrix (Config 2 (Finset.range K)) (Config 2 (Finset.range K)) C →ₐ[ℂ]
      TensorTower 2 ⊗[ℂ] C :=
  ((Algebra.TensorProduct.map (of (n := 2) (Finset.range K)).toAlgHom (AlgHom.id ℂ C)).comp
    (Algebra.TensorProduct.comm ℂ C (Loc 2 (Finset.range K))).toAlgHom).comp
      (matrixEquivTensor (Config 2 (Finset.range K)) ℂ C).toAlgHom

omit [StarRing C] [StarModule ℂ C] in
/-- The embedding of the matrices over `C` as a sum over the matrix units. -/
private theorem matEmb_apply (K : ℕ)
    (X : Matrix (Config 2 (Finset.range K)) (Config 2 (Finset.range K)) C) :
    matEmb K X = ∑ p : Config 2 (Finset.range K) × Config 2 (Finset.range K),
      of (Finset.range K) (Matrix.single p.1 p.2 (1 : ℂ)) ⊗ₜ[ℂ] X p.1 p.2 := by
  change (Algebra.TensorProduct.map (of (n := 2) (Finset.range K)).toAlgHom (AlgHom.id ℂ C))
    ((Algebra.TensorProduct.comm ℂ C (Loc 2 (Finset.range K)))
      (matrixEquivTensor (Config 2 (Finset.range K)) ℂ C X)) = _
  rw [matrixEquivTensor_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul]
  rfl

omit [StarRing C] [StarModule ℂ C] in
/-- The embedding of a matrix unit with coefficient `c` is `e_{st} ⊗ c`. -/
private theorem matEmb_single (K : ℕ) (s t : Config 2 (Finset.range K)) (c : C) :
    matEmb K (Matrix.single s t c) = of (Finset.range K) (Matrix.single s t (1 : ℂ)) ⊗ₜ[ℂ] c := by
  change (Algebra.TensorProduct.map (of (n := 2) (Finset.range K)).toAlgHom (AlgHom.id ℂ C))
    ((Algebra.TensorProduct.comm ℂ C (Loc 2 (Finset.range K)))
      (matrixEquivTensor (Config 2 (Finset.range K)) ℂ C (Matrix.single s t c))) = _
  rw [matrixEquivTensor_apply_single, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.map_tmul]
  rfl

omit [StarRing C] [StarModule ℂ C] in
/-- The embedding of the matrix `M` with all entries multiplied by `c` is `M ⊗ c`. -/
private theorem matEmb_map_smul (K : ℕ) (M : Loc 2 (Finset.range K)) (c : C) :
    matEmb K (M.map fun z => z • c) = of (Finset.range K) M ⊗ₜ[ℂ] c := by
  rw [matEmb_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  rw [Fintype.sum_prod_type, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, TensorProduct.smul_tmul, Matrix.map_apply]

/-- The embedding of the matrices over `C` preserves adjoints. -/
private theorem matEmb_star (K : ℕ)
    (X : Matrix (Config 2 (Finset.range K)) (Config 2 (Finset.range K)) C) :
    star (matEmb K X) = matEmb K (star X) := by
  rw [matEmb_apply, matEmb_apply, star_sum, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [TensorProduct.star_tmul, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single, star_one, Matrix.star_apply]

/-- For a faithful positive functional on `C`, the embedding of the matrices over `C` is
injective. -/
private theorem matEmb_injective {φ : C →ₗ[ℂ] ℂ}
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (K : ℕ) :
    Function.Injective (matEmb (C := C) K) := by
  intro X Y h
  have hcard : (0 : ℝ) < (Fintype.card (Config 2 (Finset.range K)) : ℝ)⁻¹ := by
    have : Nonempty (Config 2 (Finset.range K)) := ⟨fun _ => 0⟩
    exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have h0 : matEmb K (X - Y) = 0 := by rw [map_sub, h, sub_self]
  rw [matEmb_apply] at h0
  ext s t
  exact sub_eq_zero.1 (JonesAmplification.eq_zero_of_sum_tmul_eq_zero hcard
    (JonesAmplification.tr_star_of_single_mul_of_single (Finset.range K)) hφpos
    (fun p : Config 2 (Finset.range K) × Config 2 (Finset.range K) => (X - Y) p.1 p.2) h0 (s, t))

/-- An element of the amplification of the level `K` by `A` is the embedding of a matrix with
entries in `A`. -/
private theorem exists_eq_matEmb_of_mem_ampSub (A : StarSubalgebra ℂ C) (K : ℕ)
    {z : TensorTower 2 ⊗[ℂ] C} (hz : z ∈ ampSub (level 2 K) A) :
    ∃ X : Matrix (Config 2 (Finset.range K)) (Config 2 (Finset.range K)) C,
      (∀ s t, X s t ∈ A) ∧ z = matEmb K X := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, a, ha, rfl⟩ := hz
    obtain ⟨M, rfl⟩ := mem_loc.1 ht
    exact ⟨M.map fun c => c • a, fun s t => A.smul_mem ha (M s t), (matEmb_map_smul K M a).symm⟩
  | zero => exact ⟨0, fun s t => zero_mem A, (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨X, hX, rfl⟩ := hx
    obtain ⟨Y, hY, rfl⟩ := hy
    exact ⟨X + Y, fun s t => add_mem (hX s t) (hY s t), (map_add _ X Y).symm⟩
  | smul c x _ hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    exact ⟨c • X, fun s t => A.smul_mem (hX s t) c, (map_smul _ c X).symm⟩

/-- The embedding of a matrix with entries in `A` lies in the amplification of the level `K` by
`A`. -/
private theorem matEmb_mem_ampSub (A : StarSubalgebra ℂ C) (K : ℕ)
    {X : Matrix (Config 2 (Finset.range K)) (Config 2 (Finset.range K)) C}
    (hX : ∀ s t, X s t ∈ A) : matEmb K X ∈ ampSub (level 2 K) A := by
  rw [matEmb_apply]
  exact sum_mem fun p _ => Submodule.subset_span ⟨_, of_mem_loc _, _, hX p.1 p.2, rfl⟩

omit [StarRing C] [StarModule ℂ C] in
/-- The element `1 ⊗ b` is the embedding of the constant diagonal matrix `b`. -/
private theorem one_tmul_eq_matEmb (K : ℕ) (b : C) :
    (1 : TensorTower 2) ⊗ₜ[ℂ] b = matEmb K (Matrix.diagonal fun _ => b) := by
  rw [← map_one (of (n := 2) (Finset.range K)), ← matEmb_map_smul]
  congr 1
  ext s t
  rw [Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

omit [StarRing C] [StarModule ℂ C] in
/-- The map `m ↦ m ⊗ 1` is injective when `C` has a normalised functional. -/
private theorem tmul_one_inj {φ : C →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1) :
    Function.Injective fun m : TensorTower 2 => m ⊗ₜ[ℂ] (1 : C) := by
  intro m m' h
  have h1 := congrArg (fun z => TensorProduct.rid ℂ (TensorTower 2)
    (TensorProduct.map LinearMap.id φ z)) h
  simpa [hφ1] using h1

/-! ### Powers of the unitary -/

/-- Conjugation by every power of a unitary that normalises `A` maps `A` to `A`. -/
private theorem zpow_mul_mul_star_mem (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) (n : ℤ) :
    ∀ a ∈ A, ((U ^ n : unitary C) : C) * a * star ((U ^ n : unitary C) : C) ∈ A := by
  induction n using Int.induction_on with
  | zero =>
    intro a ha
    rw [zpow_zero, OneMemClass.coe_one, one_mul, star_one, mul_one]
    exact ha
  | succ n ih =>
    intro a ha
    have h := ih _ (hUA a ha)
    rw [zpow_add_one, Submonoid.coe_mul, star_mul]
    simpa only [mul_assoc] using h
  | pred n ih =>
    intro a ha
    have h := ih _ (hUA' a ha)
    rw [zpow_sub_one, Submonoid.coe_mul, star_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      star_star]
    simpa only [mul_assoc] using h

/-- Conjugation by the adjoint of every power of a unitary that normalises `A` maps `A` to
`A`. -/
private theorem star_zpow_mul_mul_mem (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) (n : ℤ) {a : C} (ha : a ∈ A) :
    star ((U ^ n : unitary C) : C) * a * ((U ^ n : unitary C) : C) ∈ A := by
  have h := zpow_mul_mul_star_mem A U hUA hUA' (-n) a ha
  rwa [zpow_neg, ← Unitary.star_eq_inv, Unitary.coe_star, star_star] at h

omit [Algebra ℂ C] [StarModule ℂ C] in
/-- If `p * b * q⋆` commutes with `x`, for unitaries `p` and `q`, then `y = p * b * p⋆` satisfies
`x * y = y * (r * x * r⋆)` with `r = p * q⁻¹`. -/
private theorem mul_conj_eq_of_commute (p q : unitary C) (b x : C)
    (h : x * ((p : C) * b * star (q : C)) = (p : C) * b * star (q : C) * x) :
    x * ((p : C) * b * star (p : C)) = (p : C) * b * star (p : C) *
      (((p * q⁻¹ : unitary C) : C) * x * star ((p * q⁻¹ : unitary C) : C)) := by
  have hp : star (p : C) * p = 1 := Unitary.coe_star_mul_self p
  have hq : star (q : C) * q = 1 := Unitary.coe_star_mul_self q
  have e1 : ((p * q⁻¹ : unitary C) : C) = p * star (q : C) := by
    rw [← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star]
  rw [e1, star_mul, star_star]
  calc x * ((p : C) * b * star (p : C))
      = x * ((p : C) * b * star (q : C)) * ((q : C) * star (p : C)) := by
        simp only [mul_assoc]
        rw [← mul_assoc (star (q : C)) q, hq, one_mul]
    _ = (p : C) * b * star (q : C) * x * ((q : C) * star (p : C)) := by rw [h]
    _ = _ := by
        simp only [mul_assoc]
        rw [← mul_assoc (star (p : C)) p, hp, one_mul]

/-! ### The charge of a configuration -/

/-- The charge of the sites below `k` of a configuration `s` of the sites below `K`: the number
of even sites `a < k` with `s a = 1` minus the number of odd ones. -/
private def chg (K : ℕ) : ℕ → Config 2 (Finset.range K) → ℤ
  | 0, _ => 0
  | k + 1, s => chg K k s +
      if h : k < K then (-1) ^ k * ((s ⟨k, Finset.mem_range.2 h⟩ : ℕ) : ℤ) else 0

/-- The site `k < K` adds `(-1) ^ k * s k` to the charge of the configuration `s`. -/
private theorem chg_succ {K k : ℕ} (hk : k < K) (s : Config 2 (Finset.range K)) :
    chg K (k + 1) s = chg K k s + (-1) ^ k * ((s ⟨k, Finset.mem_range.2 hk⟩ : ℕ) : ℤ) := by
  change chg K k s + (if h : k < K then
    (-1) ^ k * ((s ⟨k, Finset.mem_range.2 h⟩ : ℕ) : ℤ) else 0) = _
  rw [dif_pos hk]

/-- The diagonal matrix unit `e_{pp}` of a site `k < K` is the diagonal matrix of the
configurations with value `p` at `k`. -/
private theorem siteUnit_eq_of_diagonal {K k : ℕ} (hk : k < K) (p : Fin 2) :
    siteUnit k p p = of (Finset.range K) (Matrix.diagonal fun s =>
      if s ⟨k, Finset.mem_range.2 hk⟩ = p then (1 : ℂ) else 0) := by
  have hkK : k ∈ Finset.range K := Finset.mem_range.2 hk
  unfold siteUnit
  rw [← of_incl (Finset.singleton_subset_iff.2 hkK)]
  congr 1
  ext u v
  rw [incl_apply, inclFun_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    rw [if_pos (show AgreeOff {k} u u from fun _ _ => rfl), if_pos rfl]
    simp only [cstEquiv_eq_res_iff hkK, and_self]
    by_cases hp : u ⟨k, hkK⟩ = p
    · rw [if_pos hp, if_pos hp.symm]
    · rw [if_neg hp, if_neg (fun h => hp h.symm)]
  · rw [if_neg huv]
    by_cases h1 : AgreeOff {k} u v
    · rw [if_pos h1, if_neg]
      rintro ⟨h2, h3⟩
      exact huv ((eq_iff_agreeOff_and_res (Finset.singleton_subset_iff.2 hkK) u v).2
        ⟨h1, h2.symm.trans h3⟩)
    · rw [if_neg h1]

omit [StarModule ℂ C] in
/-- The diagonal unitary of a site `k < K` is the embedding of the diagonal matrix with entry
`U` (for even `k`) or `U⋆` (for odd `k`) at the configurations with value `1` at `k`, and entry
`1` at the others. -/
private theorem siteTwistElem_eq_matEmb (U : C) {K k : ℕ} (hk : k < K) :
    siteTwistElem U k = matEmb K (Matrix.diagonal fun s =>
      if s ⟨k, Finset.mem_range.2 hk⟩ = 0 then 1 else (if Even k then U else star U)) := by
  unfold siteTwistElem
  rw [siteUnit_eq_of_diagonal hk 0, siteUnit_eq_of_diagonal hk 1, ← matEmb_map_smul,
    ← matEmb_map_smul, ← map_add]
  congr 1
  ext u v
  rw [Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · rw [if_pos huv, if_pos huv, if_pos huv]
    by_cases h0 : u ⟨k, Finset.mem_range.2 hk⟩ = 0
    · rw [if_pos h0, if_pos h0, if_neg (by rw [h0]; exact zero_ne_one), zero_smul, add_zero,
        one_smul]
    · rw [if_neg h0, if_neg h0, if_pos (Fin.eq_one_of_ne_zero _ h0), zero_smul, zero_add,
        one_smul]
  · rw [if_neg huv, if_neg huv, if_neg huv, zero_smul, zero_smul, add_zero]

/-- The product of the diagonal unitaries of the sites below `k ≤ K` is the embedding of the
diagonal matrix of the powers of `U` given by the charges of the configurations. -/
private theorem twistUnitary_eq_matEmb (U : unitary C) (K : ℕ) : ∀ k, k ≤ K →
    (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) =
      matEmb K (Matrix.diagonal fun s => ((U ^ chg K k s : unitary C) : C)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : (Matrix.diagonal fun s : Config 2 (Finset.range K) =>
        ((U ^ chg K 0 s : unitary C) : C)) = 1 := by
      rw [← Matrix.diagonal_one]
      rfl
    rw [h1, map_one]
    rfl
  | succ k ih =>
    intro hk
    have hk' : k < K := hk
    change (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * siteTwistElem (U : C) k = _
    rw [ih hk'.le, siteTwistElem_eq_matEmb (U : C) hk', ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext s
    rw [chg_succ hk']
    by_cases h0 : s ⟨k, Finset.mem_range.2 hk'⟩ = 0
    · rw [if_pos h0, h0, mul_one]
      change _ = ((U ^ (chg K k s + (-1) ^ k * 0) : unitary C) : C)
      rw [mul_zero, add_zero]
    · rw [if_neg h0, Fin.eq_one_of_ne_zero _ h0]
      by_cases he : Even k
      · rw [if_pos he, he.neg_one_pow]
        change _ = ((U ^ (chg K k s + 1) : unitary C) : C)
        rw [zpow_add_one, Submonoid.coe_mul]
      · rw [if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow]
        change _ = ((U ^ (chg K k s + -1) : unitary C) : C)
        rw [zpow_add, zpow_neg_one, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- The charge of the sites below `k ≤ K` is the diagonal matrix of the charges of the
configurations. -/
private theorem charge_eq_of_diagonal (K : ℕ) : ∀ k, k ≤ K →
    charge k = of (Finset.range K) (Matrix.diagonal fun s => ((chg K k s : ℤ) : ℂ)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : (Matrix.diagonal fun s : Config 2 (Finset.range K) =>
        ((chg K 0 s : ℤ) : ℂ)) = 0 := by
      rw [← Matrix.diagonal_zero]
      congr 1
      funext s
      change ((0 : ℤ) : ℂ) = 0
      rw [Int.cast_zero]
    rw [h1, map_zero]
    unfold charge
    rw [Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    intro hk
    have hk' : k < K := hk
    have h1 : charge (k + 1) = charge k + ((-1 : ℂ) ^ k) • siteUnit k 1 1 := by
      unfold charge
      rw [Finset.sum_range_succ]
    rw [h1, ih hk'.le, siteUnit_eq_of_diagonal hk' 1, ← map_smul, ← map_add,
      ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 2
    funext s
    rw [chg_succ hk']
    by_cases h0 : s ⟨k, Finset.mem_range.2 hk'⟩ = 0
    · simp [h0]
    · simp [Fin.eq_one_of_ne_zero _ h0]

/-- A matrix of the sites below `K` commutes with the charge exactly when its entries vanish
between configurations of different charges. -/
private theorem charge_mul_of_eq_iff (K : ℕ) (M : Loc 2 (Finset.range K)) :
    charge K * of (Finset.range K) M = of (Finset.range K) M * charge K ↔
      ∀ s t, M s t ≠ 0 → chg K K s = chg K K t := by
  rw [charge_eq_of_diagonal K K le_rfl, ← map_mul, ← map_mul, (of_injective _).eq_iff,
    ← Matrix.ext_iff]
  refine forall_congr' fun s => forall_congr' fun t => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  constructor
  · intro h hst
    rw [mul_comm] at h
    exact Int.cast_injective (mul_left_cancel₀ hst h)
  · intro h
    by_cases hst : M s t = 0
    · rw [hst, mul_zero, zero_mul]
    · rw [h hst, mul_comm]

/-! ### Elements of the twisted levels -/

/-- The elements `1 ⊗ b`, `b` in `A`, lie in every twisted level. -/
private theorem one_tmul_mem_twistedLevel (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) (i : ℕ) {b : C} (hb : b ∈ A) :
    (1 : TensorTower 2) ⊗ₜ[ℂ] b ∈ twistedLevel A U i := by
  rw [mem_twistedLevel]
  refine ⟨matEmb i (Matrix.diagonal fun s => star ((U ^ chg i i s : unitary C) : C) * b *
    ((U ^ chg i i s : unitary C) : C)), matEmb_mem_ampSub A i fun s t => ?_, ?_⟩
  · rw [Matrix.diagonal_apply]
    split_ifs
    · exact star_zpow_mul_mul_mem A U hUA hUA' _ hb
    · exact zero_mem A
  · rw [twistUnitary_eq_matEmb U i i le_rfl, matEmb_star, ← map_mul, ← map_mul,
      one_tmul_eq_matEmb i b, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    funext s
    rw [Pi.star_apply, ← mul_assoc, ← mul_assoc,
      Unitary.mul_star_self_of_mem (U ^ chg i i s).2, one_mul, mul_assoc,
      Unitary.mul_star_self_of_mem (U ^ chg i i s).2, mul_one]

/-- If `μ ⊗ 1` commutes with the twisted level `i`, then `μ` commutes with the matrix units of
the level `i` of the tower of matrix algebras. -/
private theorem of_single_mul_eq_of_commute (A : StarSubalgebra ℂ C) (U : unitary C)
    {φ : C →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1) (i : ℕ) (μ : TensorTower 2)
    (hc : ∀ y ∈ twistedLevel A U i, y * (μ ⊗ₜ[ℂ] (1 : C)) = μ ⊗ₜ[ℂ] (1 : C) * y)
    (s t : Config 2 (Finset.range i)) :
    of (Finset.range i) (Matrix.single s t (1 : ℂ)) * μ =
      μ * of (Finset.range i) (Matrix.single s t (1 : ℂ)) := by
  have hmem : of (Finset.range i) (Matrix.single s t (1 : ℂ)) ⊗ₜ[ℂ]
      (((U ^ chg i i s : unitary C) : C) * star ((U ^ chg i i t : unitary C) : C)) ∈
        twistedLevel A U i := by
    rw [mem_twistedLevel]
    refine ⟨of (Finset.range i) (Matrix.single s t (1 : ℂ)) ⊗ₜ[ℂ] (1 : C),
      Submodule.subset_span ⟨_, of_mem_loc _, 1, one_mem A, rfl⟩, ?_⟩
    rw [twistUnitary_eq_matEmb U i i le_rfl, matEmb_star, ← matEmb_single, ← matEmb_single,
      ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply,
      Pi.star_apply]
    split_ifs with h
    · rw [← h.1, ← h.2, mul_one]
    · rw [mul_zero, zero_mul]
  have h1 := hc _ hmem
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul] at h1
  have h2 := congrArg (fun z => z * ((1 : TensorTower 2) ⊗ₜ[ℂ]
    (((U ^ chg i i t : unitary C) : C) * star ((U ^ chg i i s : unitary C) : C)))) h1
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h2
  have h3 : ((U ^ chg i i s : unitary C) : C) * star ((U ^ chg i i t : unitary C) : C) *
      (((U ^ chg i i t : unitary C) : C) * star ((U ^ chg i i s : unitary C) : C)) = 1 := by
    rw [mul_assoc, ← mul_assoc (star ((U ^ chg i i t : unitary C) : C)),
      Unitary.star_mul_self_of_mem (U ^ chg i i t).2, one_mul,
      Unitary.mul_star_self_of_mem (U ^ chg i i s).2]
  rw [h3] at h2
  exact tmul_one_inj hφ1 h2

/-! ### The relative commutants -/

/-- **The higher relative commutants of the twisted tower.** Let `A` have trivial centre, let `U`
normalise `A`, and let no power `U ^ m`, `m ≠ 0`, act on `A` as an inner automorphism: the only
`y` in `A` with `x * y = y * (U ^ m * x * (U ^ m)⋆)` for all `x` in `A` is `0`. If `C` has a
faithful positive normalised functional, then `(T i)' ∩ T j` consists of the elements `m ⊗ 1`
with `m` in the torus-invariant part of the algebra of the sites `i, …, j - 1`. -/
theorem mem_relativeCommutant_twistedLevel_iff (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A)
    {φ : C →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1)
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r)
    (hA : ∀ a ∈ A, (∀ b ∈ A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : C))
    (hout : ∀ m : ℤ, m ≠ 0 → ∀ y ∈ A,
      (∀ x ∈ A, x * y = y * (((U ^ m : unitary C) : C) * x * star ((U ^ m : unitary C) : C))) →
        y = 0)
    (i j : ℕ) (x : TensorTower 2 ⊗[ℂ] C) :
    x ∈ relativeCommutant (twistedLevel A U i) (twistedLevel A U j) ↔
      ∃ m ∈ torus i j, x = m ⊗ₜ[ℂ] (1 : C) := by
  rw [Tower.mem_relativeCommutant_iff]
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨z, hz, rfl⟩ := mem_twistedLevel.1 hx
    obtain ⟨X, hX, rfl⟩ := exists_eq_matEmb_of_mem_ampSub A j hz
    -- the element is the matrix with entries `U ^ w s * X s t * (U ^ w t)⋆`
    have hconj : (twistUnitary U j : TensorTower 2 ⊗[ℂ] C) * matEmb j X *
        star (twistUnitary U j : TensorTower 2 ⊗[ℂ] C) =
          matEmb j (Matrix.of fun s t => ((U ^ chg j j s : unitary C) : C) * X s t *
            star ((U ^ chg j j t : unitary C) : C)) := by
      rw [twistUnitary_eq_matEmb U j j le_rfl, matEmb_star, ← map_mul, ← map_mul,
        Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      ext s t
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Pi.star_apply]
    rw [hconj] at hc ⊢
    -- each entry is a scalar, and vanishes between configurations of different charges
    have key : ∀ s t, ∃ c : ℂ, ((U ^ chg j j s : unitary C) : C) * X s t *
        star ((U ^ chg j j t : unitary C) : C) = c • (1 : C) ∧
          (c ≠ 0 → chg j j s = chg j j t) := by
      intro s t
      have hcomm : ∀ b ∈ A, b * (((U ^ chg j j s : unitary C) : C) * X s t *
          star ((U ^ chg j j t : unitary C) : C)) = ((U ^ chg j j s : unitary C) : C) * X s t *
            star ((U ^ chg j j t : unitary C) : C) * b := by
        intro b hb
        have h1 := hc _ (one_tmul_mem_twistedLevel A U hUA hUA' i hb)
        rw [one_tmul_eq_matEmb j b, ← map_mul, ← map_mul] at h1
        have h2 := congrFun (congrFun (matEmb_injective hφpos j h1) s) t
        rwa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply] at h2
      by_cases hst : chg j j s = chg j j t
      · have hmem : ((U ^ chg j j s : unitary C) : C) * X s t *
            star ((U ^ chg j j t : unitary C) : C) ∈ A := by
          rw [← hst]
          exact zpow_mul_mul_star_mem A U hUA hUA' _ _ (hX s t)
        obtain ⟨c, hc'⟩ := hA _ hmem hcomm
        exact ⟨c, hc', fun _ => hst⟩
      · refine ⟨0, ?_, fun h => absurd rfl h⟩
        rw [zero_smul]
        have hy : ((U ^ chg j j s : unitary C) : C) * X s t *
            star ((U ^ chg j j s : unitary C) : C) = 0 := by
          refine hout (chg j j s - chg j j t) (sub_ne_zero.2 hst) _
            (zpow_mul_mul_star_mem A U hUA hUA' _ _ (hX s t)) fun b hb => ?_
          rw [zpow_sub]
          exact mul_conj_eq_of_commute _ _ _ _ (hcomm b hb)
        calc ((U ^ chg j j s : unitary C) : C) * X s t * star ((U ^ chg j j t : unitary C) : C)
            = ((U ^ chg j j s : unitary C) : C) * X s t * star ((U ^ chg j j s : unitary C) : C) *
              (((U ^ chg j j s : unitary C) : C) * star ((U ^ chg j j t : unitary C) : C)) := by
              simp only [mul_assoc]
              rw [← mul_assoc (star ((U ^ chg j j s : unitary C) : C)),
                Unitary.star_mul_self_of_mem (U ^ chg j j s).2, one_mul]
          _ = 0 := by rw [hy, zero_mul]
    choose Λ hΛ hΛw using key
    have hxΛ : matEmb j (Matrix.of fun s t => ((U ^ chg j j s : unitary C) : C) * X s t *
        star ((U ^ chg j j t : unitary C) : C)) =
          of (Finset.range j) (Matrix.of Λ) ⊗ₜ[ℂ] (1 : C) := by
      rw [← matEmb_map_smul]
      congr 1
      ext s t
      exact hΛ s t
    rw [hxΛ] at hc ⊢
    refine ⟨of (Finset.range j) (Matrix.of Λ), ?_, rfl⟩
    rw [mem_torus, mem_interval_iff]
    refine ⟨⟨of_mem_loc _, fun y hy => ?_⟩, ?_⟩
    · -- the matrix of scalars commutes with the matrix units of the level `i`
      obtain ⟨M, rfl⟩ := mem_loc.1 hy
      rw [Matrix.matrix_eq_sum_single M, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : Matrix.single s t (M s t) = M s t • Matrix.single s t (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_mul_assoc, mul_smul_comm,
        of_single_mul_eq_of_commute A U hφ1 i _ hc s t]
    · exact (charge_mul_of_eq_iff j (Matrix.of Λ)).2 fun s t h => hΛw s t h
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hmint, hmch⟩ := mem_torus.1 hm
    obtain ⟨hmj, hmi⟩ := mem_interval_iff.1 hmint
    obtain ⟨M, rfl⟩ := mem_loc.1 hmj
    have hw := (charge_mul_of_eq_iff j M).1 hmch
    refine ⟨mem_twistedLevel.2 ⟨of (Finset.range j) M ⊗ₜ[ℂ] (1 : C),
      Submodule.subset_span ⟨_, hmj, 1, one_mem A, rfl⟩, ?_⟩, fun y hy => ?_⟩
    · -- conjugation by the product of the diagonal unitaries fixes `m ⊗ 1`
      rw [twistUnitary_eq_matEmb U j j le_rfl, matEmb_star, ← matEmb_map_smul, ← map_mul,
        ← map_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      ext s t
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Pi.star_apply]
      by_cases h0 : M s t = 0
      · rw [h0, zero_smul, mul_zero, zero_mul]
      · rw [hw s t h0, mul_smul_comm, mul_one, smul_mul_assoc,
          Unitary.mul_star_self_of_mem (U ^ chg j j t).2]
    · -- `m ⊗ 1` commutes with the amplification of the level `i` by `C`
      have hall : ∀ y ∈ Submodule.span ℂ
          {z : TensorTower 2 ⊗[ℂ] C | ∃ t ∈ level 2 i, ∃ a : C, z = t ⊗ₜ[ℂ] a},
          y * of (Finset.range j) M ⊗ₜ[ℂ] (1 : C) = of (Finset.range j) M ⊗ₜ[ℂ] (1 : C) * y := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨t, ht, a, rfl⟩ := hy
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            hmi t ht, mul_one, one_mul]
        | zero => rw [zero_mul, mul_zero]
        | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
        | smul c y _ hy => rw [smul_mul_assoc, mul_smul_comm, hy]
      exact hall y (JonesAmplification.mem_ampLevel.1 (twistedLevel_le A U i hy))

end TwistedTower

end Subfactor
