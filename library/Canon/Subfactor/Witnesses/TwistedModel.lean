import Canon.Subfactor.Witnesses.TwistedTower
import Canon.Subfactor.Witnesses.TwistedDiagonal
import Canon.Lemmas.Subfactor.JonesProjection

/-!
# The Jones tower of a twisted diagonal subfactor of index four

Let `M₀ ≤ P` be von Neumann algebras on `H`, `M₀` a factor of type II₁ and `P` with a trace, and
let `U` be a unitary of `P` that normalises `M₀`. On the sum of two copies of `H` let `N` be the
diagonal copy of `M₀` and `M` the `2 × 2` matrices over `M₀` in the coordinates twisted by `1`
and `U⋆`: the operators with entries `[[a, b U⋆], [U c, U d U⋆]]`, `a b c d ∈ M₀`. Then the
twisted tower `Subfactor.TwistedTower.twistedLevel` over the elements of `P`, with the Jones
projections of the tower of matrix algebras, is the Jones tower of `N ⊆ M`.

The identification of `M` with the level `1` of the twisted tower is `x ↦ ∑ i j, E_{ij} ⊗ x_{ij}`,
where the `x_{ij}` are the entries of `x` in the untwisted coordinates, operators of `P`, and the
`E_{ij}` are the matrix units of the first tensor factor. It carries `N` onto the level `0` and
the trace of `M` to the product trace.
-/

open scoped TensorProduct
open TensorTower MatrixAmplification

namespace Subfactor

namespace TwistedTower

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The elements of the von Neumann algebra `M₀`, as a star-subalgebra of the star-algebra of the
elements of `P`. -/
noncomputable def coeffAlg (P M₀ : VonNeumannAlgebra H) : StarSubalgebra ℂ P.toStarSubalgebra :=
  M₀.toStarSubalgebra.comap P.toStarSubalgebra.subtype

/-- Membership in `coeffAlg P M₀` is membership of the operator in `M₀`. -/
theorem mem_coeffAlg {P M₀ : VonNeumannAlgebra H} {a : P.toStarSubalgebra} :
    a ∈ coeffAlg P M₀ ↔ (a : H →L[ℂ] H) ∈ M₀ := Iff.rfl

/-- A unitary operator of `P`, as a unitary element of the star-algebra of the elements of
`P`. -/
noncomputable def coeffUnitary (P : VonNeumannAlgebra H) {U : H →L[ℂ] H} (hUP : U ∈ P)
    (hU : star U * U = 1) (hU' : U * star U = 1) : unitary P.toStarSubalgebra :=
  ⟨⟨U, hUP⟩, Subtype.ext hU, Subtype.ext hU'⟩

/-! ### Coordinates in the first twisted levels -/

section Coordinates

variable {n : ℕ} {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- An element of the local algebra of a site is a combination of the matrix units at the
site. -/
private theorem exists_eq_sum_smul_siteUnit {a : ℕ} {x : TensorTower n} (hx : x ∈ loc n {a}) :
    ∃ c : Fin n → Fin n → ℂ, x = ∑ k, ∑ l, c k l • siteUnit a k l := by
  obtain ⟨X, rfl⟩ := mem_loc.1 hx
  refine ⟨fun k l => X (cstEquiv n a k) (cstEquiv n a l), ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [map_sum, ← Equiv.sum_comp (cstEquiv n a)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, ← Equiv.sum_comp (cstEquiv n a)]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold siteUnit
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- An element of the amplification by `A` of the local algebra of the site `0` is a combination
of the matrix units at the site `0` with coefficients in `A`. -/
private theorem exists_eq_sum_siteUnit_tmul {A : StarSubalgebra ℂ C} {z : TensorTower n ⊗[ℂ] C}
    (hz : z ∈ ampSub (loc n {0}) A) :
    ∃ b : Fin n → Fin n → C, (∀ p q, b p q ∈ A) ∧
      z = ∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ] b p q := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, a, ha, rfl⟩ := hz
    obtain ⟨c, rfl⟩ := exists_eq_sum_smul_siteUnit ht
    refine ⟨fun p q => c p q • a, fun p q => A.smul_mem ha (c p q), ?_⟩
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun q _ => TensorProduct.smul_tmul _ _ _
  | zero => exact ⟨0, fun _ _ => zero_mem A, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨b', hb', rfl⟩ := hy
    exact ⟨b + b', fun p q => add_mem (hb p q) (hb' p q), by
      simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨c • b, fun p q => A.smul_mem (hb p q) c, by
      simp [Finset.smul_sum, TensorProduct.tmul_smul]⟩

/-- A combination of the matrix units at the site `0` with coefficients in `A` lies in the
amplification by `A` of the local algebra of the site `0`. -/
private theorem sum_siteUnit_tmul_mem_ampSub {A : StarSubalgebra ℂ C} {b : Fin n → Fin n → C}
    (hb : ∀ p q, b p q ∈ A) :
    ∑ p, ∑ q, siteUnit (n := n) 0 p q ⊗ₜ[ℂ] b p q ∈ ampSub (loc n {0}) A :=
  sum_mem fun p _ => sum_mem fun q _ =>
    Submodule.subset_span ⟨_, siteUnit_mem_loc 0 p q, _, hb p q, rfl⟩

/-- The amplification of the scalars by `A` consists of the elements `1 ⊗ a` with `a` in `A`. -/
private theorem exists_eq_one_tmul_of_mem_ampSub_bot {A : StarSubalgebra ℂ C}
    {z : TensorTower n ⊗[ℂ] C} (hz : z ∈ ampSub (⊥ : StarSubalgebra ℂ (TensorTower n)) A) :
    ∃ a ∈ A, z = (1 : TensorTower n) ⊗ₜ[ℂ] a := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, a, ha, rfl⟩ := hz
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 ht
    exact ⟨c • a, A.smul_mem ha c, by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
  | zero => exact ⟨0, zero_mem A, by rw [TensorProduct.tmul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [TensorProduct.tmul_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, A.smul_mem ha c, by rw [TensorProduct.tmul_smul]⟩

omit [StarRing C] [StarModule ℂ C] in
/-- Multiplying a matrix unit of the site `0` with a coefficient on the left by a diagonal
element: the coefficient is multiplied by the diagonal entry of the row. -/
private theorem sum_diag_tmul_mul_tmul (W : Fin n → C) (p q : Fin n) (b : C) :
    (∑ r, siteUnit (n := n) 0 r r ⊗ₜ[ℂ] W r) * siteUnit 0 p q ⊗ₜ[ℂ] b =
      siteUnit 0 p q ⊗ₜ[ℂ] (W p * b) := by
  rw [Finset.sum_mul, Finset.sum_eq_single p]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same]
  · intro r _ hr
    rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 hr,
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ p) h

omit [StarRing C] [StarModule ℂ C] in
/-- Multiplying a matrix unit of the site `0` with a coefficient on the right by a diagonal
element: the coefficient is multiplied by the diagonal entry of the column. -/
private theorem tmul_mul_sum_diag_tmul (W : Fin n → C) (p q : Fin n) (b : C) :
    siteUnit 0 p q ⊗ₜ[ℂ] b * (∑ r, siteUnit (n := n) 0 r r ⊗ₜ[ℂ] W r) =
      siteUnit 0 p q ⊗ₜ[ℂ] (b * W q) := by
  rw [Finset.mul_sum, Finset.sum_eq_single q]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same]
  · intro r _ hr
    rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hr),
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- Conjugating a combination of the matrix units of the site `0` by a diagonal element with
the entries `W r`: the coefficient `(p, q)` becomes `W p * b p q * star (W q)`. -/
private theorem sum_diag_tmul_conj (W : Fin n → C) (b : Fin n → Fin n → C) :
    (∑ r, siteUnit (n := n) 0 r r ⊗ₜ[ℂ] W r) * (∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ] b p q) *
        star (∑ r, siteUnit (n := n) 0 r r ⊗ₜ[ℂ] W r) =
      ∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ] (W p * b p q * star (W q)) := by
  have hstar : star (∑ r, siteUnit (n := n) 0 r r ⊗ₜ[ℂ] W r) =
      ∑ r, siteUnit (n := n) 0 r r ⊗ₜ[ℂ] star (W r) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [TensorProduct.star_tmul, star_siteUnit]
  have hsum : ∀ (D D' : TensorTower n ⊗[ℂ] C) (z : Fin n → Fin n → TensorTower n ⊗[ℂ] C),
      D * (∑ p, ∑ q, z p q) * D' = ∑ p, ∑ q, D * z p q * D' := by
    intro D D' z
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hstar, hsum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [sum_diag_tmul_mul_tmul, tmul_mul_sum_diag_tmul]

/-- The diagonal unitary of the site `0` has the diagonal entries `1` and `U`. -/
private theorem coe_twistUnitary_one (U : unitary C) :
    (twistUnitary U 1 : TensorTower 2 ⊗[ℂ] C) =
      ∑ r : Fin 2, siteUnit 0 r r ⊗ₜ[ℂ] ((U : C) ^ (r : ℕ)) := by
  show (1 : TensorTower 2 ⊗[ℂ] C) * siteTwistElem (U : C) 0 = _
  unfold siteTwistElem
  rw [one_mul, Fin.sum_univ_two, if_pos ⟨0, rfl⟩]
  simp

/-- The level `1` of the twisted tower in coordinates: the combinations of the matrix units of
the site `0` with the coefficients `U ^ p * b p q * star (U ^ q)`, where the `b p q` lie in
`A`. -/
private theorem mem_twistedLevel_one {A : StarSubalgebra ℂ C} {U : unitary C}
    {y : TensorTower 2 ⊗[ℂ] C} :
    y ∈ twistedLevel A U 1 ↔ ∃ b : Fin 2 → Fin 2 → C, (∀ p q, b p q ∈ A) ∧
      y = ∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ]
        ((U : C) ^ (p : ℕ) * b p q * star ((U : C) ^ (q : ℕ))) := by
  have hlev : level 2 1 = loc 2 {0} := by
    unfold level
    rw [Finset.range_one]
  rw [mem_twistedLevel, hlev, coe_twistUnitary_one]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨b, hb, rfl⟩ := exists_eq_sum_siteUnit_tmul hz
    exact ⟨b, hb, sum_diag_tmul_conj (fun r : Fin 2 => (U : C) ^ (r : ℕ)) b⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, sum_siteUnit_tmul_mem_ampSub hb,
      (sum_diag_tmul_conj (fun r : Fin 2 => (U : C) ^ (r : ℕ)) b).symm⟩

/-- The level `0` of the twisted tower consists of the elements `1 ⊗ a` with `a` in `A`. -/
private theorem mem_twistedLevel_zero {A : StarSubalgebra ℂ C} {U : unitary C}
    {y : TensorTower 2 ⊗[ℂ] C} :
    y ∈ twistedLevel A U 0 ↔ ∃ a ∈ A, y = (1 : TensorTower 2) ⊗ₜ[ℂ] a := by
  have h1 : (twistUnitary U 0 : TensorTower 2 ⊗[ℂ] C) = 1 := rfl
  rw [mem_twistedLevel, level_zero, h1]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, rfl⟩ := exists_eq_one_tmul_of_mem_ampSub_bot hz
    exact ⟨a, ha, by rw [one_mul, star_one, mul_one]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨1, one_mem _, a, ha, rfl⟩, by
      rw [one_mul, star_one, mul_one]⟩

end Coordinates

/-! ### Matrices over `P` as a tensor product -/

section Entry

variable {n : ℕ} {v : Fin n → H →L[ℂ] K} {P : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The `(i, j)` entry of an element of the matrices over `P`, as an element of `P`. -/
private noncomputable def entryElem (hv : IsIsometryFamily v) (i j : Fin n)
    (x : (matrices v P).toStarSubalgebra) : P.toStarSubalgebra :=
  ⟨entry v i j x, (mem_matrices_iff hv).1 x.2 i j⟩

/-- The entries of the unit. -/
private theorem entryElem_one (hv : IsIsometryFamily v) (i j : Fin n) :
    entryElem (P := P) hv i j 1 = if i = j then 1 else 0 := by
  refine Subtype.ext ?_
  show entry v i j (1 : K →L[ℂ] K) = _
  rw [entry_one hv]
  split_ifs <;> rfl

/-- Entries are additive. -/
private theorem entryElem_add (hv : IsIsometryFamily v) (i j : Fin n)
    (x y : (matrices v P).toStarSubalgebra) :
    entryElem hv i j (x + y) = entryElem hv i j x + entryElem hv i j y :=
  Subtype.ext (entry_add i j (x : K →L[ℂ] K) y)

/-- Entries are homogeneous. -/
private theorem entryElem_smul (hv : IsIsometryFamily v) (i j : Fin n) (c : ℂ)
    (x : (matrices v P).toStarSubalgebra) : entryElem hv i j (c • x) = c • entryElem hv i j x :=
  Subtype.ext (entry_smul i j c (x : K →L[ℂ] K))

/-- The entries of a product are given by the matrix product. -/
private theorem entryElem_mul (hv : IsIsometryFamily v) (i l : Fin n)
    (x y : (matrices v P).toStarSubalgebra) :
    entryElem hv i l (x * y) = ∑ j, entryElem hv i j x * entryElem hv j l y := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact entry_mul hv i l (x : K →L[ℂ] K) y

/-- The entries of the adjoint. -/
private theorem entryElem_star (hv : IsIsometryFamily v) (i j : Fin n)
    (x : (matrices v P).toStarSubalgebra) :
    entryElem hv i j (star x) = star (entryElem hv j i x) :=
  Subtype.ext (entry_star i j (x : K →L[ℂ] K))

/-- The function underlying the identification of the matrices over `P` with `M_n ⊗ P`:
`x ↦ ∑ i j, E_{ij} ⊗ x_{ij}`, where `E_{ij}` are the matrix units of the first tensor factor of
the infinite tensor power of `M_n(ℂ)` and `x_{ij}` are the entries of `x`. -/
private noncomputable def entryFun (hv : IsIsometryFamily v)
    (x : (matrices v P).toStarSubalgebra) : TensorTower n ⊗[ℂ] P.toStarSubalgebra :=
  ∑ i, ∑ j, siteUnit 0 i j ⊗ₜ[ℂ] entryElem hv i j x

/-- The map `entryFun` is unital. -/
private theorem entryFun_one (hv : IsIsometryFamily v) : entryFun (P := P) hv 1 = 1 := by
  unfold entryFun
  have h1 : ∀ i : Fin n, ∑ j, siteUnit (n := n) 0 i j ⊗ₜ[ℂ] entryElem (P := P) hv i j 1 =
      siteUnit 0 i i ⊗ₜ[ℂ] (1 : P.toStarSubalgebra) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [entryElem_one, if_pos rfl]
    · intro j _ hj
      rw [entryElem_one, if_neg (Ne.symm hj), TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← TensorProduct.sum_tmul, sum_siteUnit_diag,
    Algebra.TensorProduct.one_def]

/-- The map `entryFun` is additive. -/
private theorem entryFun_add (hv : IsIsometryFamily v) (x y : (matrices v P).toStarSubalgebra) :
    entryFun hv (x + y) = entryFun hv x + entryFun hv y := by
  unfold entryFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [entryElem_add, TensorProduct.tmul_add]

/-- The map `entryFun` is homogeneous. -/
private theorem entryFun_smul (hv : IsIsometryFamily v) (c : ℂ)
    (x : (matrices v P).toStarSubalgebra) : entryFun hv (c • x) = c • entryFun hv x := by
  unfold entryFun
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [entryElem_smul, TensorProduct.tmul_smul]

/-- The map `entryFun` is multiplicative. -/
private theorem entryFun_mul (hv : IsIsometryFamily v) (x y : (matrices v P).toStarSubalgebra) :
    entryFun hv (x * y) = entryFun hv x * entryFun hv y := by
  unfold entryFun
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  have h1 : ∀ j : Fin n, siteUnit (n := n) 0 i j ⊗ₜ[ℂ] entryElem hv i j x *
      ∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ] entryElem hv k l y =
      ∑ l, siteUnit 0 i l ⊗ₜ[ℂ] (entryElem hv i j x * entryElem hv j l y) := by
    intro j
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same]
    · intro k _ hk
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hk),
          TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [entryElem_mul, TensorProduct.tmul_sum]

/-- The map `entryFun` preserves adjoints. -/
private theorem entryFun_star (hv : IsIsometryFamily v) (x : (matrices v P).toStarSubalgebra) :
    entryFun hv (star x) = star (entryFun hv x) := by
  unfold entryFun
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [TensorProduct.star_tmul, star_siteUnit, entryElem_star]

/-- **Matrices as a tensor product.** For an isometry family `v` indexed by `Fin n`, the map
`x ↦ ∑ i j, E_{ij} ⊗ x_{ij}` is a star-homomorphism from the matrices over `P` to the tensor
product of the infinite tensor power of `M_n(ℂ)` with the star-algebra of the elements of `P`. -/
private noncomputable def entryHom (hv : IsIsometryFamily v) (P : VonNeumannAlgebra H) :
    (matrices v P).toStarSubalgebra →⋆ₐ[ℂ] TensorTower n ⊗[ℂ] P.toStarSubalgebra where
  toFun := entryFun hv
  map_one' := entryFun_one hv
  map_mul' := entryFun_mul hv
  map_zero' := by
    have h := entryFun_smul hv 0 (0 : (matrices v P).toStarSubalgebra)
    rwa [zero_smul, zero_smul] at h
  map_add' := entryFun_add hv
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, entryFun_smul,
      entryFun_one]
  map_star' := entryFun_star hv

/-- The value of the identification of the matrices over `P` with `M_n ⊗ P`. -/
private theorem entryHom_apply (hv : IsIsometryFamily v) (x : (matrices v P).toStarSubalgebra) :
    entryHom hv P x = ∑ i, ∑ j, siteUnit 0 i j ⊗ₜ[ℂ] entryElem hv i j x := rfl

/-- The identification sends the diagonal operator with the entry `a` to `1 ⊗ a`. -/
private theorem entryHom_diag (hv : IsIsometryFamily v) {a : H →L[ℂ] H} (ha : a ∈ P) :
    entryHom hv P ⟨diag v a, diag_mem_matrices hv ha⟩ =
      (1 : TensorTower n) ⊗ₜ[ℂ] (⟨a, ha⟩ : P.toStarSubalgebra) := by
  rw [entryHom_apply]
  have h2 : ∀ i j : Fin n, entryElem hv i j ⟨diag v a, diag_mem_matrices hv ha⟩ =
      if i = j then (⟨a, ha⟩ : P.toStarSubalgebra) else 0 := by
    intro i j
    refine Subtype.ext ?_
    show entry v i j (diag v a) = _
    rw [entry_diag hv]
    split_ifs <;> rfl
  have h1 : ∀ i : Fin n,
      ∑ j, siteUnit (n := n) 0 i j ⊗ₜ[ℂ] entryElem hv i j ⟨diag v a, diag_mem_matrices hv ha⟩ =
        siteUnit 0 i i ⊗ₜ[ℂ] (⟨a, ha⟩ : P.toStarSubalgebra) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [h2, if_pos rfl]
    · intro j _ hj
      rw [h2, if_neg (Ne.symm hj), TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← TensorProduct.sum_tmul, sum_siteUnit_diag]

/-- The identification sends a matrix unit of the isometry family to the corresponding matrix
unit of the first tensor factor. -/
private theorem entryHom_unit (hv : IsIsometryFamily v) (i j : Fin n) :
    entryHom hv P ⟨unit v i j, unit_mem_matrices hv P i j⟩ =
      siteUnit 0 i j ⊗ₜ[ℂ] (1 : P.toStarSubalgebra) := by
  rw [entryHom_apply]
  have h2 : ∀ k l : Fin n, entryElem hv k l ⟨unit v i j, unit_mem_matrices hv P i j⟩ =
      if k = i ∧ j = l then (1 : P.toStarSubalgebra) else 0 := by
    intro k l
    refine Subtype.ext ?_
    show entry v k l (unit v i j) = _
    rw [entry_unit hv]
    split_ifs <;> rfl
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [h2, if_pos ⟨rfl, rfl⟩]
  · intro l _ hl
    rw [h2, if_neg fun h => hl h.2.symm, TensorProduct.tmul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by
      rw [h2, if_neg fun h => hk h.1, TensorProduct.tmul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Every combination of the matrix units of the first tensor factor with coefficients in `P` is
a value of the identification of the matrices over `P` with `M_n ⊗ P`. -/
private theorem exists_entryHom_eq (hv : IsIsometryFamily v)
    (c : Fin n → Fin n → P.toStarSubalgebra) :
    ∃ x, entryHom hv P x = ∑ i, ∑ j, siteUnit 0 i j ⊗ₜ[ℂ] c i j := by
  refine ⟨∑ i, ∑ j, (⟨unit v i j, unit_mem_matrices hv P i j⟩ : (matrices v P).toStarSubalgebra) *
    ⟨diag v (c i j), diag_mem_matrices hv (c i j).2⟩, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, entryHom_unit, entryHom_diag hv (c i j).2, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

variable [NeZero n]

/-- The coefficients in `P` of a combination of the matrix units of the first tensor factor are
determined by the combination, when `P` has a trace. -/
private theorem coeff_eq_of_sum_siteUnit_tmul_eq (hτ : P.IsTrace τ)
    {b b' : Fin n → Fin n → P.toStarSubalgebra}
    (h : ∑ p, ∑ q, siteUnit (n := n) 0 p q ⊗ₜ[ℂ] b p q =
      ∑ p, ∑ q, siteUnit (n := n) 0 p q ⊗ₜ[ℂ] b' p q) (p q : Fin n) : b p q = b' p q := by
  have h0 : ∑ j : Fin n × Fin n, siteUnit (n := n) 0 j.1 j.2 ⊗ₜ[ℂ] (b j.1 j.2 - b' j.1 j.2) =
      0 := by
    rw [Fintype.sum_prod_type]
    simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (JonesAmplification.eq_zero_of_sum_tmul_eq_zero
    (φ := JonesAmplification.traceFunctional hτ)
    (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))))
    JonesAmplification.tr_star_siteUnit_mul_siteUnit
    (JonesAmplification.exists_pos_traceFunctional hτ)
    (fun j : Fin n × Fin n => b j.1 j.2 - b' j.1 j.2) h0 (p, q))

/-- The identification of the matrices over `P` with `M_n ⊗ P` is injective, when `P` has a
trace. -/
private theorem entryHom_injective (hv : IsIsometryFamily v) (hτ : P.IsTrace τ) :
    Function.Injective (entryHom hv P) := by
  intro x y hxy
  rw [entryHom_apply, entryHom_apply] at hxy
  have h1 : ∀ i j, entry v i j (x : K →L[ℂ] K) = entry v i j (y : K →L[ℂ] K) := fun i j =>
    congrArg Subtype.val (coeff_eq_of_sum_siteUnit_tmul_eq hτ hxy i j)
  refine Subtype.ext (hv.ext fun j ξ => ?_)
  rw [hv.apply_eq_sum_entry (x : K →L[ℂ] K) j ξ, hv.apply_eq_sum_entry (y : K →L[ℂ] K) j ξ]
  exact Finset.sum_congr rfl fun i _ => by rw [h1 i j]

/-- The identification of the matrices over `P` with `M_n ⊗ P` carries the product trace to the
normalised sum of the traces of the diagonal entries. -/
private theorem ampTr_entryHom (hv : IsIsometryFamily v) (hτ : P.IsTrace τ)
    (x : (matrices v P).toStarSubalgebra) :
    JonesAmplification.ampTr TensorTower.tr (JonesAmplification.traceFunctional hτ)
        (entryHom hv P x) = (n : ℂ)⁻¹ * ∑ i, τ (entry v i i x) := by
  rw [entryHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [JonesAmplification.ampTr_tmul, JonesAmplification.tr_siteUnit_zero, if_pos rfl]
    rfl
  · intro j _ hj
    rw [JonesAmplification.ampTr_tmul, JonesAmplification.tr_siteUnit_zero, if_neg (Ne.symm hj),
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Entry

/-! ### The twisted matrices inside the matrices over `P` -/

section Twisted

variable {v : Fin 2 → H →L[ℂ] K} {P M₀ : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
  {U : H →L[ℂ] H}

/-- The diagonal entry `i₀` of the coefficient `(i, i)` of an operator with respect to the matrix
units of an isometry family is the diagonal entry `i` of the operator. -/
private theorem entry_coeff_unit_self (hv : IsIsometryFamily v) (i₀ i : Fin 2) (T : K →L[ℂ] K) :
    entry v i₀ i₀ (coeff (unit v) i i T) = entry v i i T := by
  ext ξ
  unfold coeff
  rw [entry_apply, sum_apply, map_sum, Finset.sum_eq_single i₀]
  · show ContinuousLinearMap.adjoint (v i₀) (unit v i₀ i (T (unit v i i₀ (v i₀ ξ)))) = _
    rw [unit_apply hv, if_pos rfl]
    show ContinuousLinearMap.adjoint (v i₀)
      (v i₀ (ContinuousLinearMap.adjoint (v i) (T (v i ξ)))) = _
    rw [hv.adjoint_apply, if_pos rfl]
    rfl
  · intro l _ hl
    show ContinuousLinearMap.adjoint (v i₀) (unit v l i (T (unit v i l (v i₀ ξ)))) = 0
    rw [unit_apply hv, if_neg hl, map_zero, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- The entries with respect to the family twisted by the powers of the adjoint of a unitary `U`
are the entries with respect to the original family, conjugated by the powers of `U`. -/
private theorem entry_twist_star (m : Fin 2 → ℕ) (i j : Fin 2) (T : K →L[ℂ] K) :
    entry (twist v (star U) m) i j T = star (U ^ m i) * entry v i j T * U ^ m j := by
  rw [entry_twist, ← star_pow, ← star_pow, star_star]

/-- The entries with respect to an isometry family are the entries with respect to the family
twisted by the powers of the adjoint of a unitary `U`, conjugated by the powers of `U`. -/
private theorem entry_eq_pow_mul_entry_twist (hU : star U * U = 1) (hU' : U * star U = 1)
    (m : Fin 2 → ℕ) (i j : Fin 2) (T : K →L[ℂ] K) :
    entry v i j T = U ^ m i * entry (twist v (star U) m) i j T * star (U ^ m j) := by
  have hp := star_pow_mul_pow hU hU'
  have h : U ^ m i * (star (U ^ m i) * entry v i j T * U ^ m j) * star (U ^ m j) =
      U ^ m i * star (U ^ m i) * entry v i j T * (U ^ m j * star (U ^ m j)) := by
    simp only [mul_assoc]
  rw [entry_twist_star, h, (hp (m i)).2, (hp (m j)).2, one_mul, mul_one]

/-- The matrices over `M₀` in the coordinates twisted by the powers of the adjoint of a unitary
`U` of `P` are matrices over `P` in the original coordinates. -/
private theorem matrices_twist_le (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P) (hUP : U ∈ P)
    (hU : star U * U = 1) (hU' : U * star U = 1) (m : Fin 2 → ℕ) :
    matrices (twist v (star U) m) M₀ ≤ matrices v P := by
  have hw : IsIsometryFamily (twist v (star U) m) :=
    isIsometryFamily_twist hv (by rw [star_star]; exact hU') (by rw [star_star]; exact hU) m
  intro T hT
  rw [mem_matrices_iff hv]
  intro i j
  rw [entry_eq_pow_mul_entry_twist hU hU' m i j T]
  exact mul_mem (mul_mem (pow_mem hUP _) (hM₀P ((mem_matrices_iff hw).1 hT i j)))
    (star_mem (pow_mem hUP _))

/-- The identification of the matrices over `P` with `M_2 ⊗ P` carries the matrices over `M₀` in
the coordinates twisted by `1` and `U⋆` onto the part of the level `1` of the twisted tower in
its image. -/
private theorem entryHom_mem_twistedLevel_one_iff (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P)
    (hτ : P.IsTrace τ) (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1)
    (x : (matrices v P).toStarSubalgebra) :
    entryHom hv P x ∈ twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU') 1 ↔
      (x : K →L[ℂ] K) ∈ matrices (twist v (star U) fun i => (i : ℕ)) M₀ := by
  have hw : IsIsometryFamily (twist v (star U) fun i => (i : ℕ)) :=
    isIsometryFamily_twist hv (by rw [star_star]; exact hU') (by rw [star_star]; exact hU) _
  have hp := star_pow_mul_pow hU hU'
  rw [mem_twistedLevel_one, mem_matrices_iff hw]
  constructor
  · rintro ⟨b, hb, hy⟩ i j
    rw [entryHom_apply] at hy
    have h1 : entry v i j (x : K →L[ℂ] K) =
        U ^ (i : ℕ) * (b i j : H →L[ℂ] H) * star (U ^ (j : ℕ)) :=
      congrArg Subtype.val (coeff_eq_of_sum_siteUnit_tmul_eq hτ hy i j)
    have h2 : star (U ^ (i : ℕ)) * (U ^ (i : ℕ) * (b i j : H →L[ℂ] H) * star (U ^ (j : ℕ))) *
        U ^ (j : ℕ) = star (U ^ (i : ℕ)) * U ^ (i : ℕ) * (b i j : H →L[ℂ] H) *
          (star (U ^ (j : ℕ)) * U ^ (j : ℕ)) := by
      simp only [mul_assoc]
    rw [entry_twist_star, h1, h2, (hp i).1, (hp j).1, one_mul, mul_one]
    exact mem_coeffAlg.1 (hb i j)
  · intro h
    refine ⟨fun i j => ⟨entry (twist v (star U) fun i => (i : ℕ)) i j x, hM₀P (h i j)⟩,
      fun i j => h i j, ?_⟩
    rw [entryHom_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Subtype.ext (entry_eq_pow_mul_entry_twist hU hU' _ i j (x : K →L[ℂ] K))

/-- The identification of the matrices over `P` with `M_2 ⊗ P` carries the diagonal copy of `M₀`
onto the part of the level `0` of the twisted tower in its image. -/
private theorem entryHom_mem_twistedLevel_zero_iff (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P)
    (hτ : P.IsTrace τ) (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1)
    (x : (matrices v P).toStarSubalgebra) :
    entryHom hv P x ∈ twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU') 0 ↔
      (x : K →L[ℂ] K) ∈ diagonal v M₀ := by
  rw [mem_twistedLevel_zero, mem_diagonal_iff hv]
  constructor
  · rintro ⟨a, ha, hy⟩
    have h1 : x = ⟨diag v (a : H →L[ℂ] H), diag_mem_matrices hv a.2⟩ :=
      entryHom_injective hv hτ (hy.trans (entryHom_diag hv a.2).symm)
    exact ⟨a, mem_coeffAlg.1 ha, congrArg Subtype.val h1⟩
  · rintro ⟨a, ha, hx⟩
    have h1 : x = ⟨diag v a, diag_mem_matrices hv (hM₀P ha)⟩ := Subtype.ext hx
    exact ⟨⟨a, hM₀P ha⟩, ha, by rw [h1, entryHom_diag hv (hM₀P ha)]⟩

/-- The map `x ↦ ∑ i j, E_{ij} ⊗ x_{ij}` on the matrices over `M₀` in the coordinates twisted by
`1` and `U⋆`, with values in `M_2 ⊗ P`. -/
private noncomputable def twistedHom (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P) (hUP : U ∈ P)
    (hU : star U * U = 1) (hU' : U * star U = 1) :
    (matrices (twist v (star U) fun i => (i : ℕ)) M₀).toStarSubalgebra →⋆ₐ[ℂ]
      TensorTower 2 ⊗[ℂ] P.toStarSubalgebra :=
  (entryHom hv P).comp (StarSubalgebra.inclusion
    (S₁ := (matrices (twist v (star U) fun i => (i : ℕ)) M₀).toStarSubalgebra)
    (S₂ := (matrices v P).toStarSubalgebra)
    fun _ hT => matrices_twist_le hv hM₀P hUP hU hU' _ hT)

/-- The value of the map on the twisted matrices. -/
private theorem twistedHom_apply (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P) (hUP : U ∈ P)
    (hU : star U * U = 1) (hU' : U * star U = 1)
    (x : (matrices (twist v (star U) fun i => (i : ℕ)) M₀).toStarSubalgebra) :
    twistedHom hv hM₀P hUP hU hU' x =
      entryHom hv P ⟨x, matrices_twist_le hv hM₀P hUP hU hU' _ x.2⟩ := rfl

/-- The map on the twisted matrices takes its values in the level `1` of the twisted tower. -/
private theorem twistedHom_mem (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P) (hτ : P.IsTrace τ)
    (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1)
    (x : (matrices (twist v (star U) fun i => (i : ℕ)) M₀).toStarSubalgebra) :
    twistedHom hv hM₀P hUP hU hU' x ∈
      twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU') 1 := by
  rw [twistedHom_apply]
  exact (entryHom_mem_twistedLevel_one_iff hv hM₀P hτ hUP hU hU' _).2 x.2

/-- The map on the twisted matrices is injective. -/
private theorem twistedHom_injective (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P)
    (hτ : P.IsTrace τ) (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1) :
    Function.Injective (twistedHom (M₀ := M₀) hv hM₀P hUP hU hU') := by
  intro x y hxy
  rw [twistedHom_apply, twistedHom_apply] at hxy
  exact Subtype.ext (congrArg (fun z : (matrices v P).toStarSubalgebra => (z : K →L[ℂ] K))
    (entryHom_injective hv hτ hxy))

/-- The map on the twisted matrices is onto the level `1` of the twisted tower. -/
private theorem twistedHom_surjective (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P)
    (hτ : P.IsTrace τ) (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1)
    {y : TensorTower 2 ⊗[ℂ] P.toStarSubalgebra}
    (hy : y ∈ twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU') 1) :
    ∃ x, twistedHom (M₀ := M₀) hv hM₀P hUP hU hU' x = y := by
  obtain ⟨b, -, hb⟩ := mem_twistedLevel_one.1 hy
  obtain ⟨x, hx⟩ := exists_entryHom_eq hv fun i j : Fin 2 =>
    ((coeffUnitary P hUP hU hU' : P.toStarSubalgebra) ^ (i : ℕ) * b i j *
      star ((coeffUnitary P hUP hU hU' : P.toStarSubalgebra) ^ (j : ℕ)))
  rw [← hb] at hx
  have h2 := (entryHom_mem_twistedLevel_one_iff hv hM₀P hτ hUP hU hU' x).1 (hx ▸ hy)
  exact ⟨⟨x, h2⟩, hx⟩

/-- **The twisted matrices as the level `1` of the twisted tower.** The map
`x ↦ ∑ i j, E_{ij} ⊗ x_{ij}` identifies the matrices over `M₀` in the coordinates twisted by `1`
and `U⋆` with the level `1` of the twisted tower over the elements of `P`. -/
private noncomputable def twistedEquiv (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P)
    (hτ : P.IsTrace τ) (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1) :
    (matrices (twist v (star U) fun i => (i : ℕ)) M₀).toStarSubalgebra ≃⋆ₐ[ℂ]
      twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU') 1 :=
  StarAlgEquiv.ofBijective
    ((twistedHom hv hM₀P hUP hU hU').codRestrict _ (twistedHom_mem hv hM₀P hτ hUP hU hU'))
    ⟨fun _ _ hxy => twistedHom_injective hv hM₀P hτ hUP hU hU' (congrArg Subtype.val hxy),
      fun y => by
        obtain ⟨x, hx⟩ := twistedHom_surjective hv hM₀P hτ hUP hU hU' y.2
        exact ⟨x, Subtype.ext hx⟩⟩

/-- The values of the identification of the twisted matrices with the level `1` of the twisted
tower. -/
private theorem coe_twistedEquiv (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P) (hτ : P.IsTrace τ)
    (hUP : U ∈ P) (hU : star U * U = 1) (hU' : U * star U = 1)
    (x : (matrices (twist v (star U) fun i => (i : ℕ)) M₀).toStarSubalgebra) :
    (twistedEquiv hv hM₀P hτ hUP hU hU' x : TensorTower 2 ⊗[ℂ] P.toStarSubalgebra) =
      entryHom hv P ⟨x, matrices_twist_le hv hM₀P hUP hU hU' _ x.2⟩ := rfl

end Twisted

/-- **The Jones tower of a twisted diagonal subfactor.** For a factor `M₀ ≤ P` of type II₁, a
trace `τ` of `P` and a unitary `U` of `P` that normalises `M₀`, the twisted tower over the
elements of `P` is the Jones tower of the diagonal copy of `M₀` in the `2 × 2` matrices over `M₀`
with respect to the coordinates twisted by `1` and `U⋆`. -/
theorem isJonesTower_twisted {v : Fin 2 → H →L[ℂ] K} (hv : IsIsometryFamily v)
    {P M₀ : VonNeumannAlgebra H} (hM₀P : M₀ ≤ P) (hM₀ : M₀.IsIIOneFactor)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : P.IsTrace τ) {U : H →L[ℂ] H} (hUP : U ∈ P)
    (hU : star U * U = 1) (hU' : U * star U = 1) (hUM : ∀ x ∈ M₀, U * x * star U ∈ M₀)
    (hUM' : ∀ x ∈ M₀, star U * x * U ∈ M₀) :
    IsJonesTower (diagonal v M₀) (matrices (twist v (star U) (fun i => (i : ℕ))) M₀)
      (twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU'))
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : P.toStarSubalgebra))
      (JonesAmplification.ampTr TensorTower.tr (JonesAmplification.traceFunctional hτ)) := by
  have hU₁ : star (star U) * star U = 1 := by rw [star_star]; exact hU'
  have hU₂ : star U * star (star U) = 1 := by rw [star_star]; exact hU
  have hUM₁ : ∀ x ∈ M₀, star U * x * star (star U) ∈ M₀ := fun x hx => by
    rw [star_star]
    exact hUM' x hx
  have hUM₂ : ∀ x ∈ M₀, star (star U) * x * star U ∈ M₀ := fun x hx => by
    rw [star_star]
    exact hUM x hx
  have hw : IsIsometryFamily (twist v (star U) fun i => (i : ℕ)) :=
    isIsometryFamily_twist hv hU₁ hU₂ _
  have hτM₀ : M₀.IsTrace τ := by
    obtain ⟨⟨ξ, hξ, hval⟩, h1, hc, hf⟩ := hτ
    exact ⟨⟨ξ, hξ, fun x hx => hval x (hM₀P hx)⟩, h1,
      fun x hx y hy => hc x (hM₀P hx) y (hM₀P hy), fun x hx h => hf x (hM₀P hx) h⟩
  refine isJonesTower_of_isAlgebraicJonesTower (isIIOneFactor_diagonal hv hM₀)
    (isIIOneFactor_matrices hw hM₀) (diagonal_le_matrices_twist hv hU₁ hU₂ hUM₁ _) ?_
    (isAlgebraicJonesTower_twistedLevel (coeffAlg P M₀) (coeffUnitary P hUP hU hU')
      (fun a ha => hUM _ (mem_coeffAlg.1 ha)) (fun a ha => hUM' _ (mem_coeffAlg.1 ha))
      (JonesAmplification.traceFunctional_one hτ) (JonesAmplification.traceFunctional_mul_comm hτ)
      (JonesAmplification.exists_pos_traceFunctional hτ))
    ⟨twistedEquiv hv hM₀P hτ hUP hU hU', fun x => ?_, fun τ' hτ' x => ?_⟩
  · rw [jonesIndex_diagonal_matrices_twist hv hU₁ hU₂ hUM₁ hUM₂ _ ⟨τ, hτM₀⟩]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · rw [coe_twistedEquiv]
    exact entryHom_mem_twistedLevel_zero_iff hv hM₀P hτ hUP hU hU' _
  · rw [coe_twistedEquiv, ampTr_entryHom hv hτ, VonNeumannAlgebra.IsTrace.eq_of_isFactor
      (isIIOneFactor_matrices hw hM₀).1 (isTrace_ampTrace (isMatrixUnits_unit hw)
        (unit_mem_matrices hw M₀) (isTrace_diagonal hw 0 hτM₀)) hτ' x.2]
    unfold ampTrace
    rw [Fintype.card_fin]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have he : entry (twist v (star U) fun i => (i : ℕ)) i i (x : K →L[ℂ] K) ∈ P :=
      hM₀P ((mem_matrices_iff hw).1 x.2 i i)
    show τ (entry v i i (x : K →L[ℂ] K)) = τ (entry (twist v (star U) fun i => (i : ℕ)) 0 0
      (coeff (unit (twist v (star U) fun i => (i : ℕ))) i i (x : K →L[ℂ] K)))
    rw [entry_coeff_unit_self hw,
      entry_eq_pow_mul_entry_twist hU hU' (fun i : Fin 2 => (i : ℕ)) i i (x : K →L[ℂ] K),
      hτ.mul_comm (mul_mem (pow_mem hUP _) he) (star_mem (pow_mem hUP _)), ← mul_assoc,
      (star_pow_mul_pow hU hU' _).1, one_mul]

end TwistedTower

end Subfactor
