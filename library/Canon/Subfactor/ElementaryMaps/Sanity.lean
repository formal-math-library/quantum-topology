import Canon.Subfactor.ElementaryMaps
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.Witnesses.AlgebraicData
import Canon.Lemmas.Subfactor.ElementaryMaps
import Canon.Lemmas.Subfactor.TensorPowerProd
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Tests for the elementary maps between the tensor powers of a subfactor

The tests check Jones's five families of maps `a_j`, `μ_j`, `η_j`, `κ_j`, `α_{j,c}`
(`Subfactor.elementaryMaps`) and the maps on the tensor powers of a subalgebra through which
they are defined (`Subfactor.elementaryMaps.expectAt`, `mulAt`, `unitBefore`, `scaledBasisAfter`,
`insertAt`).

* Pure tensors: each map has the value that Jones's formula gives, at every place of a tensor
  power with any number of factors; two, three and four factors are written out. A linear map
  with these values is the map.
* `α_{j,c}` inserts the central vector `c`: `α_{1,c}(x) = c ⊗ x`, `α_{k+1,c}(x) = x ⊗ c`, a pure
  tensor `c` is inserted factor by factor, and `α_{j,1} = η_j`.
* The place matters: multiplying the first two or the last two of three factors gives different
  maps whenever `N` is not all of `M`, and in the tensor powers of `ℂ × ℂ` over the scalars;
  there the multiplication of two factors is not injective.
* Relations: `μ_j η_j = id` on both sides of a factor, `a_j η_j = δ`, `a_(j+1) κ_j = id`,
  `μ_(j+1) κ_j = δ` (the sum `∑ b b⋆` is the index `δ²`) and `κ_j = μ_(j+1) α_{j+1,id}`.
* The data: the notion asks that `tr` be the trace of `M`, and the maps then depend only on the
  subfactor: the trace of a factor is unique, `a_j` and `κ_j` do not depend on the function that
  extends the conditional expectation for the trace, and `κ_j` does not depend on the basis.
  Under these hypotheses `δ` is positive.
* Each map commutes with the multiplications by `N` on the two sides, and the second component
  of each pair is the restriction of the map to the central vectors `V_k`.
* Every subfactor of finite index of type II₁ has a trace, an expectation and a basis, so the
  five families of maps exist; for the subfactor of index `2` of the von Neumann algebra of the
  affine group of the rational line, `δ = √2`, and `a_1 η_1` is not the identity.
-/

namespace Subfactor

namespace ElementaryMapsSanity

open scoped TensorProduct
open MulOpposite TensorPowerSucc elementaryMaps

universe u

/-! ### The maps on the tensor powers of a subalgebra -/

section Algebra

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

section Expect

variable (E : M →ₗ[ℂ] M) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (δ : ℂ)

/-- At the first place, `E` is applied to the first factor and the result is multiplied into the
second one: `x_0 ⊗ x_1 ⊗ ⋯ ↦ δ • E(x_0) x_1 ⊗ ⋯`. -/
theorem expectAt_zero_mkTprod (k : ℕ) (m : Fin (k + 2) → M) :
    (expectAt N E hEl hEr δ k 0).1 (mkTprod N (k + 1) m) =
      δ • mkTprod N k (Function.update (Fin.tail m) 0 (E (m 0) * m 1)) :=
  elementaryMaps.expectAt_zero_mkTprod N E hEl hEr δ k m

/-- At a later place, `E` is applied to the factor of index `j + 1`, the result is multiplied
into the factor of index `j` from the right, and the factor of index `j + 1` is removed. -/
theorem expectAt_succ_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2) → M) :
    (expectAt N E hEl hEr δ k j.succ).1 (mkTprod N (k + 1) m) =
      δ • mkTprod N k
        (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * E (m j.succ)))) := by
  rw [expectAt_succ, expectNext_mkTprod]

/-- Two factors, first place: `x ⊗ y ↦ δ • E(x) y`. -/
theorem expectAt_zero_pair (x y : M) :
    zeroEquiv N ((expectAt N E hEl hEr δ 0 0).1 (mkTprod N 1 ![x, y])) = δ • (E x * y) := by
  rw [expectAt_zero_mkTprod, map_smul, mkTprod_apply, zeroEquiv_mk_tprod]
  simp

/-- Two factors, second place: `x ⊗ y ↦ δ • x E(y)`. -/
theorem expectAt_one_pair (x y : M) :
    zeroEquiv N ((expectAt N E hEl hEr δ 0 1).1 (mkTprod N 1 ![x, y])) = δ • (x * E y) := by
  have h := expectAt_succ_mkTprod N E hEl hEr δ 0 0 ![x, y]
  rw [Fin.succ_zero_eq_one] at h
  rw [h, map_smul, mkTprod_apply, zeroEquiv_mk_tprod]
  simp [Fin.removeNth]

/-- Three factors: `x ⊗ y ⊗ z` goes to `δ • E(x) y ⊗ z`, `δ • x E(y) ⊗ z` and `δ • x ⊗ y E(z)`
at the three places. -/
theorem expectAt_triple (x y z : M) :
    (expectAt N E hEl hEr δ 1 0).1 (mkTprod N 2 ![x, y, z]) = δ • mkTprod N 1 ![E x * y, z] ∧
      (expectAt N E hEl hEr δ 1 1).1 (mkTprod N 2 ![x, y, z]) =
        δ • mkTprod N 1 ![x * E y, z] ∧
      (expectAt N E hEl hEr δ 1 2).1 (mkTprod N 2 ![x, y, z]) =
        δ • mkTprod N 1 ![x, y * E z] := by
  have h1 := expectAt_succ_mkTprod N E hEl hEr δ 1 0 ![x, y, z]
  have h2 := expectAt_succ_mkTprod N E hEl hEr δ 1 1 ![x, y, z]
  refine ⟨?_, ?_, ?_⟩
  · rw [expectAt_zero_mkTprod]
    congr 2
    ext i
    fin_cases i <;> simp
  · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, h1]
    congr 2
    ext i
    fin_cases i <;> simp [Fin.removeNth, Fin.succAbove]
  · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, h2]
    congr 2
    ext i
    fin_cases i <;> simp [Fin.removeNth, Fin.succAbove]

/-- Four factors, a place in the middle: `w ⊗ x ⊗ y ⊗ z ↦ δ • w ⊗ x E(y) ⊗ z`. -/
theorem expectAt_two_quadruple (w x y z : M) :
    (expectAt N E hEl hEr δ 2 2).1 (mkTprod N 3 ![w, x, y, z]) =
      δ • mkTprod N 2 ![w, x * E y, z] := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, expectAt_succ_mkTprod]
  congr 2
  ext i
  fin_cases i <;> simp [Fin.removeNth, Fin.succAbove]

/-- A linear map with the values of Jones's formula for `a_(j + 1)`, `j ≥ 1`, on the pure
tensors is `expectAt` at that place. -/
theorem eq_expectAt_succ (k : ℕ) (j : Fin (k + 1))
    (f : TensorPowerSucc N (k + 1) →ₗ[ℂ] TensorPowerSucc N k)
    (hf : ∀ m : Fin (k + 2) → M, f (mkTprod N (k + 1) m) = δ • mkTprod N k
      (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * E (m j.succ))))) :
    f = (expectAt N E hEl hEr δ k j.succ).1 :=
  linearMap_ext_mkTprod N fun m => by rw [hf, expectAt_succ_mkTprod]

/-- For a unital `E`, inserting the unit and applying `E` to it multiplies by `δ`. -/
theorem expectAt_unitBefore (hE1 : E 1 = 1) (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc N k) :
    (expectAt N E hEl hEr δ k j.castSucc).1 ((unitBefore N k j).1 t) = δ • t :=
  elementaryMaps.expectAt_unitBefore N E hEl hEr hE1 δ k j t

end Expect

/-- The factors of indices `j` and `j + 1` are multiplied. -/
theorem mulAt_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2) → M) :
    (mulAt N k j).1 (mkTprod N (k + 1) m) = mkTprod N k
      (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * m j.succ))) :=
  elementaryMaps.mulAt_mkTprod N k j m

/-- Two factors: `x ⊗ y ↦ x y`. -/
theorem mulAt_pair (x y : M) :
    zeroEquiv N ((mulAt N 0 0).1 (mkTprod N 1 ![x, y])) = x * y := by
  have h := mulAt_mkTprod N 0 0 ![x, y]
  rw [h, mkTprod_apply, zeroEquiv_mk_tprod]
  simp [Fin.removeNth]

/-- Three factors: `x ⊗ y ⊗ z` goes to `x y ⊗ z` at the first place and to `x ⊗ y z` at the
second. -/
theorem mulAt_triple (x y z : M) :
    (mulAt N 1 0).1 (mkTprod N 2 ![x, y, z]) = mkTprod N 1 ![x * y, z] ∧
      (mulAt N 1 1).1 (mkTprod N 2 ![x, y, z]) = mkTprod N 1 ![x, y * z] := by
  refine ⟨?_, ?_⟩
  · rw [mulAt_mkTprod]
    congr 1
    ext i
    fin_cases i <;> simp [Fin.removeNth, Fin.succAbove]
  · rw [mulAt_mkTprod]
    congr 1
    ext i
    fin_cases i <;> simp [Fin.removeNth, Fin.succAbove]

/-- A linear map with the values of Jones's formula for `μ_(j + 2)` on the pure tensors is
`mulAt` at that place. -/
theorem eq_mulAt (k : ℕ) (j : Fin (k + 1))
    (f : TensorPowerSucc N (k + 1) →ₗ[ℂ] TensorPowerSucc N k)
    (hf : ∀ m : Fin (k + 2) → M, f (mkTprod N (k + 1) m) = mkTprod N k
      (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * m j.succ)))) :
    f = (mulAt N k j).1 :=
  linearMap_ext_mkTprod N fun m => by rw [hf, mulAt_mkTprod]

/-- The unit is inserted before the factor of index `j`. -/
theorem unitBefore_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 1) → M) :
    (unitBefore N k j).1 (mkTprod N k m) = mkTprod N (k + 1) (Fin.insertNth j.castSucc 1 m) :=
  elementaryMaps.unitBefore_mkTprod N k j m

/-- One factor: `x ↦ 1 ⊗ x`. -/
theorem unitBefore_single (x : M) :
    (unitBefore N 0 0).1 (mkTprod N 0 ![x]) = mkTprod N 1 ![1, x] := by
  rw [unitBefore_mkTprod]
  congr 1
  ext i
  fin_cases i <;> simp [Fin.insertNth]

/-- Two factors: `x ⊗ y` goes to `1 ⊗ x ⊗ y` at the first place and to `x ⊗ 1 ⊗ y` at the
second. -/
theorem unitBefore_pair (x y : M) :
    (unitBefore N 1 0).1 (mkTprod N 1 ![x, y]) = mkTprod N 2 ![1, x, y] ∧
      (unitBefore N 1 1).1 (mkTprod N 1 ![x, y]) = mkTprod N 2 ![x, 1, y] := by
  refine ⟨?_, ?_⟩
  · rw [unitBefore_mkTprod]
    congr 1
    ext i
    fin_cases i <;> simp [Fin.insertNth]
  · rw [unitBefore_mkTprod]
    congr 1
    ext i
    fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]

/-- The unit law on the left: inserting the unit before a factor and multiplying it with that
factor changes nothing. -/
theorem mulAt_unitBefore (k : ℕ) (j : Fin (k + 1)) (t : TensorPowerSucc N k) :
    (mulAt N k j).1 ((unitBefore N k j).1 t) = t :=
  elementaryMaps.mulAt_unitBefore N k j t

/-- The unit law on the right: inserting the unit after a factor and multiplying that factor
with it changes nothing. -/
theorem mulAt_castSucc_unitBefore_succ (k : ℕ) (i : Fin k) (t : TensorPowerSucc N k) :
    (mulAt N k i.castSucc).1 ((unitBefore N k i.succ).1 t) = t :=
  elementaryMaps.mulAt_castSucc_unitBefore_succ N k i t

section Basis

variable (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M) (hEN : ∀ x, E x ∈ N)
  (hb : ∀ x, ∑ i, b i * E (bs i * x) = x) (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x) (δ : ℂ)

/-- The factor of index `j` is multiplied by the elements `b i` and the elements `bs i` are
inserted after it. -/
theorem scaledBasisAfter_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 1) → M) :
    (scaledBasisAfter N E b bs hEN hb hbs δ k j).1 (mkTprod N k m) = δ⁻¹ •
      ∑ i, mkTprod N (k + 1) (Fin.insertNth j.succ (bs i) (Function.update m j (m j * b i))) := by
  rw [scaledBasisAfter_apply, basisAfter_mkTprod]

/-- One factor: `x ↦ δ⁻¹ • ∑ i, x (b i) ⊗ bs i`. -/
theorem scaledBasisAfter_single (x : M) :
    (scaledBasisAfter N E b bs hEN hb hbs δ 0 0).1 (mkTprod N 0 ![x]) =
      δ⁻¹ • ∑ i, mkTprod N 1 ![x * b i, bs i] := by
  rw [scaledBasisAfter_mkTprod]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ext i
  fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]

/-- Two factors: `x ⊗ y` goes to `δ⁻¹ • ∑ i, x (b i) ⊗ bs i ⊗ y` at the first place and to
`δ⁻¹ • ∑ i, x ⊗ y (b i) ⊗ bs i` at the second. -/
theorem scaledBasisAfter_pair (x y : M) :
    (scaledBasisAfter N E b bs hEN hb hbs δ 1 0).1 (mkTprod N 1 ![x, y]) =
        δ⁻¹ • ∑ i, mkTprod N 2 ![x * b i, bs i, y] ∧
      (scaledBasisAfter N E b bs hEN hb hbs δ 1 1).1 (mkTprod N 1 ![x, y]) =
        δ⁻¹ • ∑ i, mkTprod N 2 ![x, y * b i, bs i] := by
  refine ⟨?_, ?_⟩
  · rw [scaledBasisAfter_mkTprod]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ext i
    fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]
  · rw [scaledBasisAfter_mkTprod]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ext i
    fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]

/-- Inserting the basis and applying `E` to the inserted factor gives back the tensor. -/
theorem expectAt_succ_scaledBasisAfter (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
    (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (hδ : δ ≠ 0) (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc N k) :
    (expectAt N E hEl hEr δ k j.succ).1 ((scaledBasisAfter N E b bs hEN hb hbs δ k j).1 t) = t :=
  elementaryMaps.expectAt_succ_scaledBasisAfter N E b bs hEN hb hbs hEl hEr hδ k j t

/-- Inserting the basis and multiplying the two new neighbours multiplies by `δ`, when the sum
of the products `b i * bs i` is `δ²`. -/
theorem mulAt_scaledBasisAfter (hδ : δ ≠ 0) (hr : ∑ i, b i * bs i = (δ ^ 2) • (1 : M)) (k : ℕ)
    (j : Fin (k + 1)) (t : TensorPowerSucc N k) :
    (mulAt N k j).1 ((scaledBasisAfter N E b bs hEN hb hbs δ k j).1 t) = δ • t := by
  rw [elementaryMaps.mulAt_scaledBasisAfter N E b bs hEN hb hbs hr, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hδ, one_mul]

/-- The map does not depend on the pair of dual families. -/
theorem scaledBasisAfter_eq {ι' : Type*} [Fintype ι'] (b' bs' : ι' → M)
    (hb' : ∀ x, ∑ i, b' i * E (bs' i * x) = x) (hbs' : ∀ x, ∑ i, E (x * b' i) * bs' i = x)
    (k : ℕ) (j : Fin (k + 1)) :
    scaledBasisAfter N E b bs hEN hb hbs δ k j = scaledBasisAfter N E b' bs' hEN hb' hbs' δ k j :=
  elementaryMaps.scaledBasisAfter_eq N E b bs hEN hb hbs b' bs' hb' hbs' δ k j

end Basis

section Central

variable {n : ℕ} (c : TensorPowerSucc N n) (hc : ∀ a ∈ N, lmul N n a c = rmul N n a c)

/-- One factor: `x ↦ c ⊗ x` at the first place and `x ↦ x ⊗ c` at the second. -/
theorem insertAt_single (x : M) :
    (insertAt N c hc 0 0).1 (mkTprod N 0 ![x]) = snoc N n c x ∧
      (insertAt N c hc 0 1).1 (mkTprod N 0 ![x]) = cons N n x c := by
  have hx : zeroEquiv N (mkTprod N 0 ![x]) = x := by
    rw [mkTprod_apply, zeroEquiv_mk_tprod]
    rfl
  exact ⟨by rw [insertAt_zero, prepend_zero, hx], by rw [insertAt_zero_one, hx]⟩

/-- Two factors: `x ⊗ y` goes to `c ⊗ x ⊗ y`, `x ⊗ c ⊗ y` and `x ⊗ y ⊗ c` at the three
places. -/
theorem insertAt_pair (x y : M) :
    (insertAt N c hc 1 0).1 (mkTprod N 1 ![x, y]) = snoc N (n + 1) (snoc N n c x) y ∧
      (insertAt N c hc 1 1).1 (mkTprod N 1 ![x, y]) = cons N (n + 1) x (snoc N n c y) ∧
      (insertAt N c hc 1 2).1 (mkTprod N 1 ![x, y]) = cons N (n + 1) x (cons N n y c) := by
  have hs : mkTprod N 1 ![x, y] = snoc N 0 (mkTprod N 0 ![x]) y := by
    rw [mkTprod_eq_snoc]
    congr 3
    funext i
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl
  have hk : mkTprod N 1 ![x, y] = cons N 0 x (mkTprod N 0 ![y]) := by
    rw [mkTprod_eq_cons]
    congr 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, insertAt_zero, prepend_succ_snoc, ← insertAt_zero, (insertAt_single N c hc x).1]
  · rw [hk, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, insertAt_succ_cons,
      (insertAt_single N c hc y).1]
  · rw [hk, show (2 : Fin 3) = (1 : Fin 2).succ from rfl, insertAt_succ_cons,
      (insertAt_single N c hc y).2]

/-- With any number of factors: at the first place the map is `t ↦ c ⊗ t`, which acts on the
factors before the last one; at a later place it acts on the factors after the first one; so at
the last place it is `t ↦ t ⊗ c`. -/
theorem insertAt_snoc_cons (k : ℕ) (i : Fin (k + 2)) (x : M) (y t : TensorPowerSucc N k) :
    (insertAt N c hc (k + 1) 0).1 (snoc N k y x) =
        snoc N (n + k + 1) ((insertAt N c hc k 0).1 y) x ∧
      (insertAt N c hc (k + 1) i.succ).1 (cons N k x t) =
        cons N (n + k + 1) x ((insertAt N c hc k i).1 t) ∧
      (insertAt N c hc (k + 1) (Fin.last (k + 2))).1 (cons N k x t) =
        cons N (n + k + 1) x ((insertAt N c hc k (Fin.last (k + 1))).1 t) :=
  ⟨by rw [insertAt_zero, insertAt_zero, prepend_succ_snoc],
    insertAt_succ_cons N c hc k i x t, by rw [← Fin.succ_last, insertAt_succ_cons]⟩

end Central

/-- A central vector that is a pure tensor `p ⊗ q` is inserted factor by factor: `x ⊗ y` goes to
`p ⊗ q ⊗ x ⊗ y`, `x ⊗ p ⊗ q ⊗ y` and `x ⊗ y ⊗ p ⊗ q` at the three places. -/
theorem insertAt_mkTprod_pair (p q x y : M)
    (hc : ∀ a ∈ N, lmul N 1 a (mkTprod N 1 ![p, q]) = rmul N 1 a (mkTprod N 1 ![p, q])) :
    (insertAt N (mkTprod N 1 ![p, q]) hc 1 0).1 (mkTprod N 1 ![x, y]) =
        mkTprod N 3 ![p, q, x, y] ∧
      (insertAt N (mkTprod N 1 ![p, q]) hc 1 1).1 (mkTprod N 1 ![x, y]) =
        mkTprod N 3 ![x, p, q, y] ∧
      (insertAt N (mkTprod N 1 ![p, q]) hc 1 2).1 (mkTprod N 1 ![x, y]) =
        mkTprod N 3 ![x, y, p, q] := by
  obtain ⟨h0, h1, h2⟩ := insertAt_pair N (mkTprod N 1 ![p, q]) hc x y
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩
  · rw [mkTprod_apply, snoc_mk_tprod, snoc_mk_tprod, mkTprod_apply]
    congr 2
    funext i
    fin_cases i <;> rfl
  · rw [mkTprod_apply, snoc_mk_tprod, cons_mk_tprod, mkTprod_apply]
    congr 2
    funext i
    fin_cases i <;> rfl
  · rw [mkTprod_apply, cons_mk_tprod, cons_mk_tprod, mkTprod_apply]
    rfl

/-- A map of bimodules into the tensor power with `a + 1` factors, as a map into the tensor
power with `b + 1` factors when `a = b`. -/
def castTarget {k a b : ℕ} (h : a = b) (φ : bimodHom N k a) : bimodHom N k b :=
  h ▸ φ

/-- Inserting the unit of `M`, a central vector of the tensor power with one factor, is
inserting the unit: `α_{j,1} = η_j`, for the places `j` before a factor. -/
theorem insertAt_one (k : ℕ) (j : Fin (k + 1)) :
    castTarget N (Nat.zero_add (k + 1))
      (insertAt N (mkTprod N 0 ![1]) (fun a _ => lmul_mkTprod_one N a) k j.castSucc) =
      unitBefore N k j := by
  have hs : ∀ {k a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (φ : bimodHom N k a),
      castTarget N h' (snocMap φ) = snocMap (castTarget N h φ) := by
    intro k a b h h' φ
    subst h
    rfl
  have hk : ∀ {k a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (φ : bimodHom N k a),
      castTarget N h' (consMap φ) = consMap (castTarget N h φ) := by
    intro k a b h h' φ
    subst h
    rfl
  induction k with
  | zero =>
    obtain rfl : j = 0 := Fin.eq_zero j
    refine Subtype.ext (linearMap_ext_mkTprod N fun m => ?_)
    have hm : m = ![m 0] := by
      funext i
      obtain rfl : i = 0 := Fin.eq_zero i
      rfl
    rw [hm]
    exact ((insertAt_single N _ _ (m 0)).1.trans (by
      rw [mkTprod_apply, snoc_mk_tprod, ← mkTprod_apply]
      congr 1
      funext i
      fin_cases i <;> rfl)).trans (unitBefore_single N (m 0)).symm
  | succ k ih =>
    induction j using Fin.cases with
    | zero =>
      have e : insertAt N (mkTprod N 0 ![1]) (fun a _ => lmul_mkTprod_one N a) (k + 1) 0 =
          snocMap (insertAt N (mkTprod N 0 ![1]) (fun a _ => lmul_mkTprod_one N a) k 0) := by
        rw [insertAt_zero, insertAt_zero]
        rfl
      rw [Fin.castSucc_zero, e, hs (Nat.zero_add (k + 1)) (Nat.zero_add (k + 1 + 1))]
      have h0 := ih 0
      rw [Fin.castSucc_zero] at h0
      rw [h0]
      refine Subtype.ext (LinearMap.ext fun t => ?_)
      induction t using snoc_induction with
      | snoc y x => rw [snocMap_snoc, unitBefore_zero, unitBefore_zero, cons_snoc]
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    | succ i =>
      have e : insertAt N (mkTprod N 0 ![1]) (fun a _ => lmul_mkTprod_one N a) (k + 1)
          i.succ.castSucc =
          consMap (insertAt N (mkTprod N 0 ![1]) (fun a _ => lmul_mkTprod_one N a) k
            i.castSucc) := by
        rw [← Fin.succ_castSucc, insertAt_succ_eq, Fin.cases_succ]
      rw [e, hk (Nat.zero_add (k + 1)) (Nat.zero_add (k + 1 + 1)), ih i, unitBefore_succ_eq,
        Fin.cases_succ]

section Basis

variable (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M) (hEN : ∀ x, E x ∈ N)
  (hb : ∀ x, ∑ i, b i * E (bs i * x) = x) (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x) (δ : ℂ)

/-- **A formula without the basis**, on one factor. Let `c` be the value of the map at the unit
of `M`, which is `δ⁻¹ • ∑ i, b i ⊗ bs i`, a central vector. Inserting `c` after the factor and
multiplying the factor with the first factor of `c` is the map: `κ_1 = μ_2 α_{2,c}`. -/
theorem scaledBasisAfter_eq_mulAt_insertAt (c : TensorPowerSucc N 1)
    (hc : ∀ a ∈ N, lmul N 1 a c = rmul N 1 a c)
    (hcv : c = (scaledBasisAfter N E b bs hEN hb hbs δ 0 0).1 (mkTprod N 0 ![1])) (x : M) :
    (scaledBasisAfter N E b bs hEN hb hbs δ 0 0).1 (mkTprod N 0 ![x]) =
      (mulAt N 1 0).1 ((insertAt N c hc 0 1).1 (mkTprod N 0 ![x])) := by
  subst hcv
  rw [(insertAt_single N _ hc x).2, scaledBasisAfter_single, scaledBasisAfter_single, map_smul,
    map_sum, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : cons N 1 x (mkTprod N 1 ![1 * b i, bs i]) = mkTprod N 2 ![x, 1 * b i, bs i] := by
    rw [mkTprod_apply, cons_mk_tprod, ← mkTprod_apply]
    rfl
  rw [h, (mulAt_triple N x (1 * b i) (bs i)).1, one_mul]

end Basis

end Algebra

/-! ### The place matters -/

/-- In the tensor powers of `ℂ × ℂ` over the scalars, multiplying the first two of three factors
and multiplying the last two are different maps: they differ on `1 ⊗ (1, 0) ⊗ 1`. -/
theorem mulAt_zero_ne_mulAt_one :
    (mulAt (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 0).1 ≠ (mulAt (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 1).1 := by
  intro h
  have h1 := mulAt_triple (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 ((1 : ℂ), (0 : ℂ)) 1
  rw [h, h1.2, one_mul, mul_one] at h1
  exact mkTprod_prod_ne h1.1.symm

/-- The multiplication of two factors is not injective: in the tensor square of `ℂ × ℂ` over the
scalars, `(1, 0) ⊗ 1` and `1 ⊗ (1, 0)` are different and have the same product. -/
theorem not_injective_mulAt :
    ¬ Function.Injective (mulAt (⊥ : Subalgebra ℂ (ℂ × ℂ)) 0 0).1 := by
  intro h
  refine mkTprod_prod_ne (h ((zeroEquiv _).injective ?_))
  rw [mulAt_pair, mulAt_pair, one_mul, mul_one]

/-- Three factors in `ℂ × ℂ` over the scalars, first place: `1 ⊗ (1, 0) ⊗ 1 ↦ (1, 0) ⊗ 1`. -/
theorem mulAt_zero_prod :
    (mulAt (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 0).1 (mkTprod ⊥ 2 ![1, ((1 : ℂ), (0 : ℂ)), 1]) =
      mkTprod ⊥ 1 ![((1 : ℂ), (0 : ℂ)), 1] := by
  rw [(mulAt_triple (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 ((1 : ℂ), (0 : ℂ)) 1).1, one_mul]

/-- Two factors in `ℂ × ℂ` over the scalars, second place: `(1, 0) ⊗ 1 ↦ (1, 0) ⊗ 1 ⊗ 1`, with
the unit in the middle. -/
theorem unitBefore_one_prod :
    (unitBefore (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 1).1 (mkTprod ⊥ 1 ![((1 : ℂ), (0 : ℂ)), 1]) =
      mkTprod ⊥ 2 ![((1 : ℂ), (0 : ℂ)), 1, 1] :=
  (unitBefore_pair (⊥ : Subalgebra ℂ (ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) 1).2

/-- One factor in `ℂ × ℂ` over the scalars, where every vector is central: at the first place
the vector `(1, 0)` is inserted before the factor, `1 ↦ (1, 0) ⊗ 1`. -/
theorem insertAt_zero_prod :
    (insertAt (⊥ : Subalgebra ℂ (ℂ × ℂ)) (mkTprod ⊥ 0 ![((1 : ℂ), (0 : ℂ))])
      (fun _ ha => lmul_eq_rmul_of_mem_bot ⊥ ha 0 _) 0 0).1 (mkTprod ⊥ 0 ![1]) =
      mkTprod ⊥ 1 ![((1 : ℂ), (0 : ℂ)), 1] := by
  rw [(insertAt_single (⊥ : Subalgebra ℂ (ℂ × ℂ)) _ _ 1).1, mkTprod_apply, snoc_mk_tprod,
    ← mkTprod_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Two factors in `ℂ × ℂ` over the scalars: at the last place the vector `(1, 0)` is inserted
after both factors, `1 ⊗ 1 ↦ 1 ⊗ 1 ⊗ (1, 0)`. -/
theorem insertAt_last_prod :
    (insertAt (⊥ : Subalgebra ℂ (ℂ × ℂ)) (mkTprod ⊥ 0 ![((1 : ℂ), (0 : ℂ))])
      (fun _ ha => lmul_eq_rmul_of_mem_bot ⊥ ha 0 _) 1 2).1 (mkTprod ⊥ 1 ![1, 1]) =
      mkTprod ⊥ 2 ![1, 1, ((1 : ℂ), (0 : ℂ))] := by
  rw [(insertAt_pair (⊥ : Subalgebra ℂ (ℂ × ℂ)) _ _ 1 1).2.2, mkTprod_apply, cons_mk_tprod,
    cons_mk_tprod, ← mkTprod_apply]
  rfl

/-! ### Values over the complex numbers -/

/-- On `ℂ` over itself, with `E = 3 • id` and `δ = 2`, the first place of two factors:
`1 ⊗ 1 ↦ 2 * (3 * 1) * 1 = 6`. -/
theorem expectAt_zero_complex :
    zeroEquiv (⊤ : Subalgebra ℂ ℂ) ((expectAt ⊤ ((3 : ℂ) • LinearMap.id)
      (fun n _ x => (mul_smul_comm (3 : ℂ) n x).symm)
      (fun n _ x => (smul_mul_assoc (3 : ℂ) x n).symm) 2 0 0).1 (mkTprod ⊤ 1 ![1, 1])) = 6 := by
  rw [expectAt_zero_pair]
  simp
  norm_num

/-- On `ℂ` over itself, with `E = 3 • id` and `δ = 2`, the second place of two factors:
`1 ⊗ 1 ↦ 2 * 1 * (3 * 1) = 6`. -/
theorem expectAt_one_complex :
    zeroEquiv (⊤ : Subalgebra ℂ ℂ) ((expectAt ⊤ ((3 : ℂ) • LinearMap.id)
      (fun n _ x => (mul_smul_comm (3 : ℂ) n x).symm)
      (fun n _ x => (smul_mul_assoc (3 : ℂ) x n).symm) 2 0 1).1 (mkTprod ⊤ 1 ![1, 1])) = 6 := by
  rw [expectAt_one_pair]
  simp
  norm_num

/-- On `ℂ` over itself, with `E = id`, the basis `1` and `δ = 2`: inserting the basis after the
factor `1` and multiplying gives `2⁻¹`. -/
theorem mulAt_scaledBasisAfter_complex :
    zeroEquiv (⊤ : Subalgebra ℂ ℂ) ((mulAt ⊤ 0 0).1 ((scaledBasisAfter ⊤ LinearMap.id
      (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) (fun _ => Algebra.mem_top)
      (fun x => (Fin.sum_univ_one _).trans ((one_mul _).trans (one_mul x)))
      (fun x => (Fin.sum_univ_one _).trans ((mul_one _).trans (mul_one x))) 2 0 0).1
      (mkTprod ⊤ 0 ![1]))) = 2⁻¹ := by
  rw [scaledBasisAfter_single, map_smul, map_smul, Fin.sum_univ_one, mulAt_pair]
  simp

/-- On `ℂ` over the scalars every vector is central, and the restriction of the multiplication
of two factors to the central vectors takes the value of the multiplication: `1 ⊗ 1 ↦ 1`. -/
theorem withRestriction_mulAt_complex :
    zeroEquiv (⊥ : Subalgebra ℂ ℂ) ((withRestriction ⊥ (mulAt ⊥ 0 0)).2
      ⟨mkTprod ⊥ 1 ![1, 1], fun a => lmul_eq_rmul_of_mem_bot ⊥ a.2 1 _⟩).1 = 1 := by
  rw [coe_withRestriction_snd, mulAt_pair, one_mul]

/-! ### Jones's maps for a subfactor -/

/-- For factors of type II₁ and the trace `tr` of `M`, a Pimsner–Popa basis has
`∑ b b⋆ = δ² = [M : N]`, and `δ` is positive. -/
theorem sum_mul_star_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (htr : M.IsTrace tr) {n : ℕ} {b : Fin n → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M tr E b) :
    0 < jonesDelta N M ∧
      ∑ i, b i * star (b i) = ((jonesDelta N M : ℂ) ^ 2) • (1 : H →L[ℂ] H) := by
  have hH : Nontrivial H := nontrivial_of_isTrace htr
  obtain ⟨r, hr⟩ := hb.isQuasiBasis.exists_sum_eq_smul_one hM.1 hb.isExpectation
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hb.isExpectation htr
    hb.isConditionalExpectation.2.2
    hb.isQuasiBasis hr'
  have hr0 : 0 < (r : ℝ) := by
    rcases eq_or_lt_of_le r.coe_nonneg with h0 | h0
    · exfalso
      rw [← h0] at hr'
      simp only [Complex.ofReal_zero, zero_smul] at hr'
      have hb0 : ∀ i, b i = 0 := fun i =>
        (CStarRing.mul_star_self_eq_zero_iff (b i)).mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_star_self_nonneg (b i))).mp hr' i
            (Finset.mem_univ i))
      have h2 := hb.isQuasiBasis.2 1 (one_mem M)
      simp only [hb0, zero_mul, Finset.sum_const_zero] at h2
      exact zero_ne_one h2
    · exact h0
  have hδ : jonesDelta N M = Real.sqrt r := by
    rw [jonesDelta, hidx, ENNReal.toReal_ofReal hr0.le]
  refine ⟨by rw [hδ]; exact Real.sqrt_pos.2 hr0, ?_⟩
  rw [hr', hδ, ← Complex.ofReal_pow, Real.sq_sqrt hr0.le]

section VonNeumann

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
  (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (htr : M.IsTrace tr) {ι : Type*} [Fintype ι]
  {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M tr E b)

/-- Jones's `a_j` between the tensor powers: the first family of `Subfactor.elementaryMaps`,
without the restrictions. -/
noncomputable def aMap (k : ℕ) (j : Fin (k + 2)) :
    TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1) →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k :=
  ((elementaryMaps hN hM hNM hfin htr hb).1 k j).1

/-- Jones's `μ_j` between the tensor powers: the second family of `Subfactor.elementaryMaps`,
without the restrictions. -/
noncomputable def muMap (k : ℕ) (j : Fin (k + 1)) :
    TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1) →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k :=
  ((elementaryMaps hN hM hNM hfin htr hb).2.1 k j).1

/-- Jones's `η_j` between the tensor powers: the third family of `Subfactor.elementaryMaps`,
without the restrictions. -/
noncomputable def etaMap (k : ℕ) (j : Fin (k + 1)) :
    TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1) :=
  ((elementaryMaps hN hM hNM hfin htr hb).2.2.1 k j).1

/-- Jones's `κ_j` between the tensor powers: the fourth family of `Subfactor.elementaryMaps`,
without the restrictions. -/
noncomputable def kappaMap (k : ℕ) (j : Fin (k + 1)) :
    TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1) :=
  ((elementaryMaps hN hM hNM hfin htr hb).2.2.2.1 k j).1

/-- Jones's `α_{j,c}` between the tensor powers: the fifth family of `Subfactor.elementaryMaps`,
without the restrictions. -/
noncomputable def alphaMap (n k : ℕ) (j : Fin (k + 2))
    (c : centralVectors N M hN hM hNM hfin n.succPNat) :
    TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (n + k + 1) :=
  ((elementaryMaps hN hM hNM hfin htr hb).2.2.2.2 n k j c).1

/-- The unit of `M`, a central vector of the tensor power with one factor. -/
noncomputable def unitVector : centralVectors N M hN hM hNM hfin (0 : ℕ).succPNat :=
  ⟨mkTprod _ 0 ![1], fun a => lmul_mkTprod_one _ (a : ↥M.toSubalgebra)⟩

/-- The vector `id` of `V_2`: the value at the unit of `M` of the restriction of `κ_1` to the
central vectors. -/
noncomputable def idVector : centralVectors N M hN hM hNM hfin (1 : ℕ).succPNat :=
  ((elementaryMaps hN hM hNM hfin htr hb).2.2.2.1 0 0).2 (unitVector hN hM hNM hfin)

/-- `a_j` is the map `expectAt` of the tensor powers of the algebra `M` over `N`, for the
conditional expectation as a linear map of `M` and `δ`. -/
theorem aMap_eq_expectAt (k : ℕ) (j : Fin (k + 2)) :
    aMap hN hM hNM hfin htr hb k j =
      (expectAt (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        hb.isExpectation.toLinearMap hb.isExpectation.toLinearMap_mul_left
        hb.isExpectation.toLinearMap_mul_right (jonesDelta N M : ℂ) k j).1 :=
  rfl

/-- `μ_j` is the map `mulAt` of the tensor powers of the algebra `M` over `N`. -/
theorem muMap_eq_mulAt (k : ℕ) (j : Fin (k + 1)) :
    muMap hN hM hNM hfin htr hb k j =
      (mulAt (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k j).1 :=
  rfl

/-- `η_j` is the map `unitBefore` of the tensor powers of the algebra `M` over `N`. -/
theorem etaMap_eq_unitBefore (k : ℕ) (j : Fin (k + 1)) :
    etaMap hN hM hNM hfin htr hb k j =
      (unitBefore (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k j).1 :=
  rfl

/-- `κ_j` is the map `scaledBasisAfter` of the tensor powers of the algebra `M` over `N`, for
the conditional expectation, the basis and its adjoints as elements of `M`, and `δ`. -/
theorem kappaMap_eq_scaledBasisAfter (k : ℕ) (j : Fin (k + 1)) :
    kappaMap hN hM hNM hfin htr hb k j =
      (scaledBasisAfter (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        hb.isExpectation.toLinearMap hb.isQuasiBasis.elem hb.isQuasiBasis.starElem
        hb.isExpectation.toLinearMap_mem (hb.isQuasiBasis.sum_elem_mul hb.isExpectation)
        (hb.isQuasiBasis.sum_mul_starElem hb.isExpectation) (jonesDelta N M : ℂ) k j).1 :=
  rfl

/-- `α_{j,c}` is the map `insertAt` of the tensor powers of the algebra `M` over `N`. -/
theorem alphaMap_eq_insertAt (n k : ℕ) (j : Fin (k + 2))
    (c : centralVectors N M hN hM hNM hfin n.succPNat) :
    alphaMap hN hM hNM hfin htr hb n k j c =
      (insertAt (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) c.1
        (fun a ha => c.2 ⟨a, ha⟩) k j).1 :=
  rfl

/-- Jones's `a_1`: `x_0 ⊗ x_1 ⊗ ⋯ ↦ δ • E(x_0) x_1 ⊗ ⋯`, where `e` is the operator `E(x_0)` as
an element of `M`. -/
theorem aMap_zero_mkTprod (k : ℕ) (m : Fin (k + 2) → ↥M.toSubalgebra) (e : ↥M.toSubalgebra)
    (he : (e : H →L[ℂ] H) = E (m 0)) :
    aMap hN hM hNM hfin htr hb k 0 (mkTprod _ (k + 1) m) =
      (jonesDelta N M : ℂ) • mkTprod _ k (Function.update (Fin.tail m) 0 (e * m 1)) := by
  obtain rfl : e = hb.isExpectation.toLinearMap (m 0) := Subtype.ext he
  rw [aMap_eq_expectAt]
  exact expectAt_zero_mkTprod _ _ _ _ _ k m

/-- Jones's `a_j` for `j ≥ 2`: `⋯ ⊗ x_j ⊗ x_(j + 1) ⊗ ⋯ ↦ δ • ⋯ ⊗ x_j E(x_(j + 1)) ⊗ ⋯`, where
`e` is the operator `E(x_(j + 1))` as an element of `M`. -/
theorem aMap_succ_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2) → ↥M.toSubalgebra)
    (e : ↥M.toSubalgebra) (he : (e : H →L[ℂ] H) = E (m j.succ)) :
    aMap hN hM hNM hfin htr hb k j.succ (mkTprod _ (k + 1) m) =
      (jonesDelta N M : ℂ) • mkTprod _ k
        (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * e))) := by
  obtain rfl : e = hb.isExpectation.toLinearMap (m j.succ) := Subtype.ext he
  rw [aMap_eq_expectAt]
  exact expectAt_succ_mkTprod _ _ _ _ _ k j m

/-- Jones's `μ_j`: the factors of indices `j` and `j + 1` are multiplied. -/
theorem muMap_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2) → ↥M.toSubalgebra) :
    muMap hN hM hNM hfin htr hb k j (mkTprod _ (k + 1) m) = mkTprod _ k
      (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * m j.succ))) := by
  rw [muMap_eq_mulAt]
  exact mulAt_mkTprod _ k j m

/-- Jones's `η_j`: the unit is inserted before the factor of index `j`. -/
theorem etaMap_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 1) → ↥M.toSubalgebra) :
    etaMap hN hM hNM hfin htr hb k j (mkTprod _ k m) =
      mkTprod _ (k + 1) (Fin.insertNth j.castSucc 1 m) := by
  rw [etaMap_eq_unitBefore]
  exact unitBefore_mkTprod _ k j m

/-- Jones's `κ_j`: the factor of index `j` is multiplied by the elements of the basis and their
adjoints are inserted after it, with the factor `δ⁻¹`. -/
theorem kappaMap_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 1) → ↥M.toSubalgebra) :
    kappaMap hN hM hNM hfin htr hb k j (mkTprod _ k m) = (jonesDelta N M : ℂ)⁻¹ •
      ∑ i, mkTprod _ (k + 1)
        (Fin.insertNth j.succ (⟨star (b i), (star_mem (hb.isQuasiBasis.1 i) : star (b i) ∈ M)⟩ :
            ↥M.toSubalgebra)
          (Function.update m j (m j * ⟨b i, hb.isQuasiBasis.1 i⟩))) := by
  rw [kappaMap_eq_scaledBasisAfter]
  exact scaledBasisAfter_mkTprod _ _ _ _ _ _ _ _ k j m

/-- Two factors: `a_1 (x ⊗ y) = δ • E(x) y` and `a_2 (x ⊗ y) = δ • x E(y)`, as elements of `M`,
where `e` and `f` are the operators `E(x)` and `E(y)`. -/
theorem aMap_pair (x y e f : ↥M.toSubalgebra) (he : (e : H →L[ℂ] H) = E x)
    (hf : (f : H →L[ℂ] H) = E y) :
    zeroEquiv _ (aMap hN hM hNM hfin htr hb 0 0 (mkTprod _ 1 ![x, y])) =
        (jonesDelta N M : ℂ) • (e * y) ∧
      zeroEquiv _ (aMap hN hM hNM hfin htr hb 0 1 (mkTprod _ 1 ![x, y])) =
        (jonesDelta N M : ℂ) • (x * f) := by
  obtain rfl : e = hb.isExpectation.toLinearMap x := Subtype.ext he
  obtain rfl : f = hb.isExpectation.toLinearMap y := Subtype.ext hf
  simp only [aMap_eq_expectAt]
  exact ⟨expectAt_zero_pair _ _ _ _ _ x y, expectAt_one_pair _ _ _ _ _ x y⟩

/-- Three factors: `a_1`, `a_2` and `a_3` send `x ⊗ y ⊗ z` to `δ • E(x) y ⊗ z`,
`δ • x E(y) ⊗ z` and `δ • x ⊗ y E(z)`, where `e`, `f` and `g` are the operators `E(x)`, `E(y)`
and `E(z)`. -/
theorem aMap_triple (x y z e f g : ↥M.toSubalgebra) (he : (e : H →L[ℂ] H) = E x)
    (hf : (f : H →L[ℂ] H) = E y) (hg : (g : H →L[ℂ] H) = E z) :
    aMap hN hM hNM hfin htr hb 1 0 (mkTprod _ 2 ![x, y, z]) =
        (jonesDelta N M : ℂ) • mkTprod _ 1 ![e * y, z] ∧
      aMap hN hM hNM hfin htr hb 1 1 (mkTprod _ 2 ![x, y, z]) =
        (jonesDelta N M : ℂ) • mkTprod _ 1 ![x * f, z] ∧
      aMap hN hM hNM hfin htr hb 1 2 (mkTprod _ 2 ![x, y, z]) =
        (jonesDelta N M : ℂ) • mkTprod _ 1 ![x, y * g] := by
  obtain rfl : e = hb.isExpectation.toLinearMap x := Subtype.ext he
  obtain rfl : f = hb.isExpectation.toLinearMap y := Subtype.ext hf
  obtain rfl : g = hb.isExpectation.toLinearMap z := Subtype.ext hg
  have h := expectAt_triple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    hb.isExpectation.toLinearMap hb.isExpectation.toLinearMap_mul_left
    hb.isExpectation.toLinearMap_mul_right (jonesDelta N M : ℂ) x y z
  simp only [aMap_eq_expectAt]
  exact h

/-- Two factors: `μ_2 (x ⊗ y) = x y`; three factors: `μ_2 (x ⊗ y ⊗ z) = x y ⊗ z` and
`μ_3 (x ⊗ y ⊗ z) = x ⊗ y z`. -/
theorem muMap_pair_triple (x y z : ↥M.toSubalgebra) :
    zeroEquiv _ (muMap hN hM hNM hfin htr hb 0 0 (mkTprod _ 1 ![x, y])) = x * y ∧
      muMap hN hM hNM hfin htr hb 1 0 (mkTprod _ 2 ![x, y, z]) = mkTprod _ 1 ![x * y, z] ∧
      muMap hN hM hNM hfin htr hb 1 1 (mkTprod _ 2 ![x, y, z]) = mkTprod _ 1 ![x, y * z] := by
  simp only [muMap_eq_mulAt]
  exact ⟨mulAt_pair _ x y, mulAt_triple _ x y z⟩

/-- One factor: `η_1 (x) = 1 ⊗ x`; two factors: `η_1 (x ⊗ y) = 1 ⊗ x ⊗ y` and
`η_2 (x ⊗ y) = x ⊗ 1 ⊗ y`. -/
theorem etaMap_single_pair (x y : ↥M.toSubalgebra) :
    etaMap hN hM hNM hfin htr hb 0 0 (mkTprod _ 0 ![x]) = mkTprod _ 1 ![1, x] ∧
      etaMap hN hM hNM hfin htr hb 1 0 (mkTprod _ 1 ![x, y]) = mkTprod _ 2 ![1, x, y] ∧
      etaMap hN hM hNM hfin htr hb 1 1 (mkTprod _ 1 ![x, y]) = mkTprod _ 2 ![x, 1, y] := by
  simp only [etaMap_eq_unitBefore]
  exact ⟨unitBefore_single _ x, unitBefore_pair _ x y⟩

/-- One factor: `κ_1 (x) = δ⁻¹ • ∑ x b ⊗ b⋆`; two factors:
`κ_1 (x ⊗ y) = δ⁻¹ • ∑ x b ⊗ b⋆ ⊗ y` and `κ_2 (x ⊗ y) = δ⁻¹ • ∑ x ⊗ y b ⊗ b⋆`. -/
theorem kappaMap_single_pair (x y : ↥M.toSubalgebra) :
    kappaMap hN hM hNM hfin htr hb 0 0 (mkTprod _ 0 ![x]) = (jonesDelta N M : ℂ)⁻¹ •
        ∑ i, mkTprod _ 1 ![x * ⟨b i, hb.isQuasiBasis.1 i⟩,
          (⟨star (b i), (star_mem (hb.isQuasiBasis.1 i) : star (b i) ∈ M)⟩ : ↥M.toSubalgebra)] ∧
      kappaMap hN hM hNM hfin htr hb 1 0 (mkTprod _ 1 ![x, y]) = (jonesDelta N M : ℂ)⁻¹ •
        ∑ i, mkTprod _ 2 ![x * ⟨b i, hb.isQuasiBasis.1 i⟩,
          (⟨star (b i), (star_mem (hb.isQuasiBasis.1 i) : star (b i) ∈ M)⟩ : ↥M.toSubalgebra), y] ∧
      kappaMap hN hM hNM hfin htr hb 1 1 (mkTprod _ 1 ![x, y]) = (jonesDelta N M : ℂ)⁻¹ •
        ∑ i, mkTprod _ 2 ![x, y * ⟨b i, hb.isQuasiBasis.1 i⟩,
          (⟨star (b i), (star_mem (hb.isQuasiBasis.1 i) : star (b i) ∈ M)⟩ : ↥M.toSubalgebra)] := by
  have h1 := scaledBasisAfter_single (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    hb.isExpectation.toLinearMap hb.isQuasiBasis.elem hb.isQuasiBasis.starElem
    hb.isExpectation.toLinearMap_mem (hb.isQuasiBasis.sum_elem_mul hb.isExpectation)
    (hb.isQuasiBasis.sum_mul_starElem hb.isExpectation)
    (jonesDelta N M : ℂ) x
  have h2 := scaledBasisAfter_pair (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    hb.isExpectation.toLinearMap hb.isQuasiBasis.elem hb.isQuasiBasis.starElem
    hb.isExpectation.toLinearMap_mem (hb.isQuasiBasis.sum_elem_mul hb.isExpectation)
    (hb.isQuasiBasis.sum_mul_starElem hb.isExpectation)
    (jonesDelta N M : ℂ) x y
  simp only [kappaMap_eq_scaledBasisAfter]
  exact ⟨h1, h2⟩

/-- The formula determines `μ_j`: a linear map with its values on the pure tensors is the
map. -/
theorem eq_muMap (k : ℕ) (j : Fin (k + 1))
    (f : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1) →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k)
    (hf : ∀ m : Fin (k + 2) → ↥M.toSubalgebra, f (mkTprod _ (k + 1) m) = mkTprod _ k
      (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * m j.succ)))) :
    f = muMap hN hM hNM hfin htr hb k j := by
  rw [muMap_eq_mulAt]
  exact eq_mulAt _ k j f hf

/-- The formula determines `η_j`: a linear map with its values on the pure tensors is the
map. -/
theorem eq_etaMap (k : ℕ) (j : Fin (k + 1))
    (f : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1))
    (hf : ∀ m : Fin (k + 1) → ↥M.toSubalgebra,
      f (mkTprod _ k m) = mkTprod _ (k + 1) (Fin.insertNth j.castSucc 1 m)) :
    f = etaMap hN hM hNM hfin htr hb k j :=
  linearMap_ext_mkTprod _ fun m => by rw [hf, etaMap_mkTprod]

/-- The formula determines `a_j` for `j ≥ 2`: a linear map with its values on the pure tensors
is the map. -/
theorem eq_aMap_succ (k : ℕ) (j : Fin (k + 1))
    (f : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1) →ₗ[ℂ]
      TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k)
    (hf : ∀ (m : Fin (k + 2) → ↥M.toSubalgebra) (e : ↥M.toSubalgebra),
      (e : H →L[ℂ] H) = E (m j.succ) → f (mkTprod _ (k + 1) m) = (jonesDelta N M : ℂ) •
        mkTprod _ k (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * e)))) :
    f = aMap hN hM hNM hfin htr hb k j.succ :=
  linearMap_ext_mkTprod _ fun m => by
    rw [hf m (hb.isExpectation.toLinearMap (m j.succ)) rfl,
      aMap_succ_mkTprod hN hM hNM hfin htr hb k j m (hb.isExpectation.toLinearMap (m j.succ)) rfl]

/-- `μ_j η_j = id`: the unit law on the left of a factor. -/
theorem muMap_etaMap (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    muMap hN hM hNM hfin htr hb k j (etaMap hN hM hNM hfin htr hb k j t) = t := by
  rw [muMap_eq_mulAt, etaMap_eq_unitBefore]
  exact mulAt_unitBefore _ k j t

/-- `η_j` is injective and `μ_j` is surjective, as `μ_j η_j = id`. -/
theorem injective_etaMap_surjective_muMap (k : ℕ) (j : Fin (k + 1)) :
    Function.Injective (etaMap hN hM hNM hfin htr hb k j) ∧
      Function.Surjective (muMap hN hM hNM hfin htr hb k j) :=
  ⟨Function.LeftInverse.injective (muMap_etaMap hN hM hNM hfin htr hb k j),
    Function.RightInverse.surjective (muMap_etaMap hN hM hNM hfin htr hb k j)⟩

/-- The unit law on the right of a factor. -/
theorem muMap_castSucc_etaMap_succ (k : ℕ) (i : Fin k)
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    muMap hN hM hNM hfin htr hb k i.castSucc (etaMap hN hM hNM hfin htr hb k i.succ t) = t := by
  rw [muMap_eq_mulAt, etaMap_eq_unitBefore]
  exact mulAt_castSucc_unitBefore_succ _ k i t

/-- `a_j η_j = δ`: the expectation of the inserted unit. -/
theorem aMap_etaMap (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    aMap hN hM hNM hfin htr hb k j.castSucc (etaMap hN hM hNM hfin htr hb k j t) =
      (jonesDelta N M : ℂ) • t := by
  rw [aMap_eq_expectAt, etaMap_eq_unitBefore]
  exact expectAt_unitBefore _ _ _ _ _ (Subtype.ext hb.isExpectation.map_one) k j t

/-- `μ_(j + 1) κ_j = δ`: inserting the basis and multiplying the two new neighbours multiplies
by `δ`. -/
theorem muMap_kappaMap {n : ℕ} {b : Fin n → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M tr E b)
    (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    muMap hN hM hNM hfin htr hb k j (kappaMap hN hM hNM hfin htr hb k j t) =
      (jonesDelta N M : ℂ) • t := by
  obtain ⟨h0, h1⟩ := sum_mul_star_eq hN hM htr hb
  rw [muMap_eq_mulAt, kappaMap_eq_scaledBasisAfter]
  refine mulAt_scaledBasisAfter _ _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.2 h0.ne') ?_ k j t
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact h1

/-- `a_(j + 1) κ_j = id`: inserting the basis and applying the expectation to the inserted
factor gives back the tensor. -/
theorem aMap_succ_kappaMap {n : ℕ} {b : Fin n → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M tr E b)
    (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    aMap hN hM hNM hfin htr hb k j.succ (kappaMap hN hM hNM hfin htr hb k j t) = t := by
  rw [aMap_eq_expectAt, kappaMap_eq_scaledBasisAfter]
  exact expectAt_succ_scaledBasisAfter _ _ _ _ _ _ _ _ _ _
    (Complex.ofReal_ne_zero.2 (sum_mul_star_eq hN hM htr hb).1.ne') k j t

/-- Under the hypotheses of the notion `δ` is positive, so that the factor `δ⁻¹` of `κ_j` is its
inverse: `δ • κ_j` multiplies the factor of index `j` by the elements of the basis and inserts
their adjoints after it. -/
theorem jonesDelta_pos_and_smul_kappaMap {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M tr E b) (k : ℕ) (j : Fin (k + 1))
    (m : Fin (k + 1) → ↥M.toSubalgebra) :
    0 < jonesDelta N M ∧
      (jonesDelta N M : ℂ) • kappaMap hN hM hNM hfin htr hb k j (mkTprod _ k m) =
        ∑ i, mkTprod _ (k + 1)
          (Fin.insertNth j.succ (⟨star (b i), (star_mem (hb.isQuasiBasis.1 i) : star (b i) ∈ M)⟩ :
              ↥M.toSubalgebra)
            (Function.update m j (m j * ⟨b i, hb.isQuasiBasis.1 i⟩))) := by
  have h0 := (sum_mul_star_eq hN hM htr hb).1
  refine ⟨h0, ?_⟩
  rw [kappaMap_mkTprod, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne'), one_smul]

/-- `κ_j` does not depend on the basis, nor on the function on all operators that extends the
conditional expectation: two Pimsner–Popa bases for the same trace give the same map. -/
theorem kappaMap_eq {ι' : Type*} [Fintype ι'] {b' : ι' → H →L[ℂ] H}
    {E' : (H →L[ℂ] H) → (H →L[ℂ] H)} (hb' : IsPimsnerPopaBasis N M tr E' b') (k : ℕ)
    (j : Fin (k + 1)) :
    kappaMap hN hM hNM hfin htr hb k j = kappaMap hN hM hNM hfin htr hb' k j := by
  have hL : hb.isExpectation.toLinearMap = hb'.isExpectation.toLinearMap :=
    LinearMap.ext fun x => Subtype.ext
      (hb.isConditionalExpectation.eq_of_mem hb'.isConditionalExpectation x.2)
  have key : ∀ (L L' : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra), L = L' →
      ∀ (h1 : ∀ x, L x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (h2 : ∀ x, ∑ i, hb.isQuasiBasis.elem i * L (hb.isQuasiBasis.starElem i * x) = x)
        (h3 : ∀ x, ∑ i, L (x * hb.isQuasiBasis.elem i) * hb.isQuasiBasis.starElem i = x)
        (h1' : ∀ x, L' x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (h2' : ∀ x, ∑ i, hb'.isQuasiBasis.elem i * L' (hb'.isQuasiBasis.starElem i * x) = x)
        (h3' : ∀ x, ∑ i, L' (x * hb'.isQuasiBasis.elem i) * hb'.isQuasiBasis.starElem i = x),
        scaledBasisAfter _ L hb.isQuasiBasis.elem hb.isQuasiBasis.starElem h1 h2 h3
            (jonesDelta N M : ℂ) k j =
          scaledBasisAfter _ L' hb'.isQuasiBasis.elem hb'.isQuasiBasis.starElem h1' h2' h3'
            (jonesDelta N M : ℂ) k j := by
    rintro L _ rfl h1 h2 h3 h1' h2' h3'
    exact scaledBasisAfter_eq _ _ _ _ _ _ _ _ _ _ h2' h3' k j
  rw [kappaMap_eq_scaledBasisAfter, kappaMap_eq_scaledBasisAfter]
  exact congrArg Subtype.val (key _ _ hL _ _ _ _ _ _)

/-- `a_j` depends only on `N`, `M` and the trace of `M`: the conditional expectation that
preserves the trace is determined on `M`, so two such expectations, with any bases, give the
same map. With `Subfactor.ElementaryMapsSanity.kappaMap_eq`, the five families do not depend on
the expectation or on the basis. -/
theorem aMap_eq {ι' : Type*} [Fintype ι'] {b' : ι' → H →L[ℂ] H}
    {E' : (H →L[ℂ] H) → (H →L[ℂ] H)} (hb' : IsPimsnerPopaBasis N M tr E' b') (k : ℕ)
    (j : Fin (k + 2)) :
    aMap hN hM hNM hfin htr hb k j = aMap hN hM hNM hfin htr hb' k j := by
  have hL : hb.isExpectation.toLinearMap = hb'.isExpectation.toLinearMap :=
    LinearMap.ext fun x => Subtype.ext
      (hb.isConditionalExpectation.eq_of_mem hb'.isConditionalExpectation x.2)
  have key : ∀ (L L' : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra), L = L' →
      ∀ (h1 : ∀ n ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, L (n * x) = n * L x)
        (h2 : ∀ n ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, L (x * n) = L x * n)
        (h1' : ∀ n ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x,
          L' (n * x) = n * L' x)
        (h2' : ∀ n ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x,
          L' (x * n) = L' x * n),
        expectAt _ L h1 h2 (jonesDelta N M : ℂ) k j =
          expectAt _ L' h1' h2' (jonesDelta N M : ℂ) k j := by
    rintro L _ rfl h1 h2 h1' h2'
    rfl
  rw [aMap_eq_expectAt, aMap_eq_expectAt]
  exact congrArg Subtype.val (key _ _ hL _ _ _ _)

/-- **The maps depend only on the subfactor.** The trace of the factor `M` is unique, the
conditional expectation that preserves it is determined on `M`, and `κ_j` does not depend on the
basis: two choices of the trace, of the expectation and of the basis give the same maps `a_j`
and `κ_j`. The maps `μ_j`, `η_j` and `α_{j,c}` do not involve these choices. -/
theorem aMap_eq_kappaMap_eq_of_isTrace {tr' : (H →L[ℂ] H) → ℂ} (htr' : M.IsTrace tr')
    {ι' : Type*} [Fintype ι'] {b' : ι' → H →L[ℂ] H} {E' : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hb' : IsPimsnerPopaBasis N M tr' E' b') :
    (∀ (k : ℕ) (j : Fin (k + 2)),
      aMap hN hM hNM hfin htr hb k j = aMap hN hM hNM hfin htr' hb' k j) ∧
    ∀ (k : ℕ) (j : Fin (k + 1)),
      kappaMap hN hM hNM hfin htr hb k j = kappaMap hN hM hNM hfin htr' hb' k j := by
  have hb'' : IsPimsnerPopaBasis N M tr E' b' :=
    hb'.isQuasiBasis.isPimsnerPopaBasis hN hM hfin
      ⟨hb.isConditionalExpectation.1, hb'.isExpectation, fun x hx => by
        rw [htr'.eq_of_isFactor hM.1 htr (hNM (hb'.isExpectation.map_mem hx)),
          htr'.eq_of_isFactor hM.1 htr hx]
        exact hb'.isConditionalExpectation.2.2 x hx⟩
  exact ⟨fun k j => aMap_eq hN hM hNM hfin htr hb hb'' k j,
    fun k j => kappaMap_eq hN hM hNM hfin htr hb hb'' k j⟩

/-- `a_j` is a map of bimodules over `N`: it commutes with the multiplications by the elements
of `N` on the two sides. -/
theorem aMap_lmul_rmul (k : ℕ) (j : Fin (k + 2)) (n : ↥M.toSubalgebra)
    (hn : (n : H →L[ℂ] H) ∈ N)
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1)) :
    aMap hN hM hNM hfin htr hb k j (lmul _ (k + 1) n t) =
        lmul _ k n (aMap hN hM hNM hfin htr hb k j t) ∧
      aMap hN hM hNM hfin htr hb k j (rmul _ (k + 1) n t) =
        rmul _ k n (aMap hN hM hNM hfin htr hb k j t) := by
  rw [aMap_eq_expectAt]
  exact (expectAt _ _ _ _ _ k j).2 n hn t

/-- `μ_j` and `η_j` are maps of bimodules over `N`. -/
theorem muMap_etaMap_lmul_rmul (k : ℕ) (j : Fin (k + 1)) (n : ↥M.toSubalgebra)
    (hn : (n : H →L[ℂ] H) ∈ N)
    (s : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k + 1))
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    (muMap hN hM hNM hfin htr hb k j (lmul _ (k + 1) n s) =
        lmul _ k n (muMap hN hM hNM hfin htr hb k j s) ∧
      muMap hN hM hNM hfin htr hb k j (rmul _ (k + 1) n s) =
        rmul _ k n (muMap hN hM hNM hfin htr hb k j s)) ∧
      etaMap hN hM hNM hfin htr hb k j (lmul _ k n t) =
        lmul _ (k + 1) n (etaMap hN hM hNM hfin htr hb k j t) ∧
      etaMap hN hM hNM hfin htr hb k j (rmul _ k n t) =
        rmul _ (k + 1) n (etaMap hN hM hNM hfin htr hb k j t) := by
  rw [muMap_eq_mulAt, etaMap_eq_unitBefore]
  exact ⟨(mulAt _ k j).2 n hn s, (unitBefore _ k j).2 n hn t⟩

/-- `κ_j` and `α_{j,c}` are maps of bimodules over `N`. -/
theorem kappaMap_alphaMap_lmul_rmul (m k : ℕ) (j : Fin (k + 1)) (i : Fin (k + 2))
    (c : centralVectors N M hN hM hNM hfin m.succPNat) (n : ↥M.toSubalgebra)
    (hn : (n : H →L[ℂ] H) ∈ N)
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    (kappaMap hN hM hNM hfin htr hb k j (lmul _ k n t) =
        lmul _ (k + 1) n (kappaMap hN hM hNM hfin htr hb k j t) ∧
      kappaMap hN hM hNM hfin htr hb k j (rmul _ k n t) =
        rmul _ (k + 1) n (kappaMap hN hM hNM hfin htr hb k j t)) ∧
      alphaMap hN hM hNM hfin htr hb m k i c (lmul _ k n t) =
        lmul _ (m + k + 1) n (alphaMap hN hM hNM hfin htr hb m k i c t) ∧
      alphaMap hN hM hNM hfin htr hb m k i c (rmul _ k n t) =
        rmul _ (m + k + 1) n (alphaMap hN hM hNM hfin htr hb m k i c t) := by
  rw [kappaMap_eq_scaledBasisAfter, alphaMap_eq_insertAt]
  exact ⟨(scaledBasisAfter _ _ _ _ _ _ _ _ k j).2 n hn t, (insertAt _ _ _ k i).2 n hn t⟩

/-- `α_{j,c}` on one factor: `α_{1,c}(x) = c ⊗ x` and `α_{2,c}(x) = x ⊗ c`. -/
theorem alphaMap_single (n : ℕ) (c : centralVectors N M hN hM hNM hfin n.succPNat)
    (x : ↥M.toSubalgebra) :
    alphaMap hN hM hNM hfin htr hb n 0 0 c (mkTprod _ 0 ![x]) = snoc _ n c.1 x ∧
      alphaMap hN hM hNM hfin htr hb n 0 1 c (mkTprod _ 0 ![x]) = cons _ n x c.1 := by
  simp only [alphaMap_eq_insertAt]
  exact insertAt_single _ _ _ x

/-- `α_{j,c}` on two factors: `x ⊗ y` goes to `c ⊗ x ⊗ y`, `x ⊗ c ⊗ y` and `x ⊗ y ⊗ c`. -/
theorem alphaMap_pair (n : ℕ) (c : centralVectors N M hN hM hNM hfin n.succPNat)
    (x y : ↥M.toSubalgebra) :
    alphaMap hN hM hNM hfin htr hb n 1 0 c (mkTprod _ 1 ![x, y]) =
        snoc _ (n + 1) (snoc _ n c.1 x) y ∧
      alphaMap hN hM hNM hfin htr hb n 1 1 c (mkTprod _ 1 ![x, y]) =
        cons _ (n + 1) x (snoc _ n c.1 y) ∧
      alphaMap hN hM hNM hfin htr hb n 1 2 c (mkTprod _ 1 ![x, y]) =
        cons _ (n + 1) x (cons _ n y c.1) := by
  simp only [alphaMap_eq_insertAt]
  exact insertAt_pair _ _ _ x y

/-- `α_{j,c}` with any number of factors: `α_{1,c}` is `t ↦ c ⊗ t`, which acts on the factors
before the last one; at a later place the map acts on the factors after the first one; so at
the last place it is `t ↦ t ⊗ c`. -/
theorem alphaMap_snoc_cons (n : ℕ) (c : centralVectors N M hN hM hNM hfin n.succPNat) (k : ℕ)
    (i : Fin (k + 2)) (x : ↥M.toSubalgebra)
    (y t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    alphaMap hN hM hNM hfin htr hb n (k + 1) 0 c (snoc _ k y x) =
        snoc _ (n + k + 1) (alphaMap hN hM hNM hfin htr hb n k 0 c y) x ∧
      alphaMap hN hM hNM hfin htr hb n (k + 1) i.succ c (cons _ k x t) =
        cons _ (n + k + 1) x (alphaMap hN hM hNM hfin htr hb n k i c t) ∧
      alphaMap hN hM hNM hfin htr hb n (k + 1) (Fin.last (k + 2)) c (cons _ k x t) =
        cons _ (n + k + 1) x (alphaMap hN hM hNM hfin htr hb n k (Fin.last (k + 1)) c t) := by
  simp only [alphaMap_eq_insertAt]
  exact insertAt_snoc_cons _ _ _ k i x y t

/-- `α_{j,1} = η_j` on one and on two factors. -/
theorem alphaMap_unitVector :
    alphaMap hN hM hNM hfin htr hb 0 0 0 (unitVector hN hM hNM hfin) =
        etaMap hN hM hNM hfin htr hb 0 0 ∧
      alphaMap hN hM hNM hfin htr hb 0 1 0 (unitVector hN hM hNM hfin) =
        etaMap hN hM hNM hfin htr hb 1 0 ∧
      alphaMap hN hM hNM hfin htr hb 0 1 1 (unitVector hN hM hNM hfin) =
        etaMap hN hM hNM hfin htr hb 1 1 := by
  simp only [alphaMap_eq_insertAt, etaMap_eq_unitBefore]
  exact ⟨congrArg Subtype.val (insertAt_one _ 0 0), congrArg Subtype.val (insertAt_one _ 1 0),
    congrArg Subtype.val (insertAt_one _ 1 1)⟩

/-- `α_{j,1} = η_j` with any number of factors, for the places `j` before a factor. The two
values lie in the tensor powers with `0 + k + 2` and with `k + 2` factors, which are the same
space. -/
theorem alphaMap_unitVector_heq (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) :
    HEq (alphaMap hN hM hNM hfin htr hb 0 k j.castSucc (unitVector hN hM hNM hfin) t)
      (etaMap hN hM hNM hfin htr hb k j t) := by
  have key : ∀ {a c : ℕ} (h : a = c)
      (φ : bimodHom (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k a)
      (ψ : bimodHom (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k c),
      castTarget _ h φ = ψ → HEq (φ.1 t) (ψ.1 t) := by
    intro a c h φ ψ hφ
    subst h
    subst hφ
    rfl
  rw [alphaMap_eq_insertAt, etaMap_eq_unitBefore]
  exact key _ _ _ (insertAt_one _ k j)

/-- **The restrictions.** The second component of each pair is the restriction of the map to
the central vectors: it takes the values of the map. -/
theorem coe_restriction :
    (∀ (k : ℕ) (j : Fin (k + 2)) (v : centralVectors N M hN hM hNM hfin (k + 1).succPNat),
      (((elementaryMaps hN hM hNM hfin htr hb).1 k j).2 v).1 = aMap hN hM hNM hfin htr hb k j v.1) ∧
    (∀ (k : ℕ) (j : Fin (k + 1)) (v : centralVectors N M hN hM hNM hfin (k + 1).succPNat),
      (((elementaryMaps hN hM hNM hfin htr hb).2.1 k j).2 v).1 =
        muMap hN hM hNM hfin htr hb k j v.1) ∧
    (∀ (k : ℕ) (j : Fin (k + 1)) (v : centralVectors N M hN hM hNM hfin k.succPNat),
      (((elementaryMaps hN hM hNM hfin htr hb).2.2.1 k j).2 v).1 =
        etaMap hN hM hNM hfin htr hb k j v.1) ∧
    (∀ (k : ℕ) (j : Fin (k + 1)) (v : centralVectors N M hN hM hNM hfin k.succPNat),
      (((elementaryMaps hN hM hNM hfin htr hb).2.2.2.1 k j).2 v).1 =
        kappaMap hN hM hNM hfin htr hb k j v.1) ∧
    ∀ (n k : ℕ) (j : Fin (k + 2)) (c : centralVectors N M hN hM hNM hfin n.succPNat)
      (v : centralVectors N M hN hM hNM hfin k.succPNat),
      (((elementaryMaps hN hM hNM hfin htr hb).2.2.2.2 n k j c).2 v).1 =
        alphaMap hN hM hNM hfin htr hb n k j c v.1 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩

/-- The vector `id` is `δ⁻¹ • ∑ b ⊗ b⋆`. -/
theorem coe_idVector :
    (idVector hN hM hNM hfin htr hb).1 = (jonesDelta N M : ℂ)⁻¹ •
      ∑ i, mkTprod _ 1 ![(⟨b i, hb.isQuasiBasis.1 i⟩ : ↥M.toSubalgebra),
        (⟨star (b i), (star_mem (hb.isQuasiBasis.1 i) : star (b i) ∈ M)⟩ : ↥M.toSubalgebra)] := by
  refine (scaledBasisAfter_single _ _ _ _ _ _ _ _ 1).trans ?_
  simp only [one_mul]
  rfl

/-- **The formula without the basis**, on one factor: `κ_1 = μ_2 α_{2,id}`. -/
theorem kappaMap_eq_muMap_alphaMap (x : ↥M.toSubalgebra) :
    kappaMap hN hM hNM hfin htr hb 0 0 (mkTprod _ 0 ![x]) =
      muMap hN hM hNM hfin htr hb 1 0
        (alphaMap hN hM hNM hfin htr hb 1 0 1 (idVector hN hM hNM hfin htr hb)
          (mkTprod _ 0 ![x])) := by
  have hid : (idVector hN hM hNM hfin htr hb).1 =
      kappaMap hN hM hNM hfin htr hb 0 0 (mkTprod _ 0 ![1]) :=
    (coe_restriction hN hM hNM hfin htr hb).2.2.2.1 0 0 (unitVector hN hM hNM hfin)
  rw [kappaMap_eq_scaledBasisAfter] at hid
  rw [kappaMap_eq_scaledBasisAfter, muMap_eq_mulAt, alphaMap_eq_insertAt]
  exact scaledBasisAfter_eq_mulAt_insertAt (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    hb.isExpectation.toLinearMap hb.isQuasiBasis.elem hb.isQuasiBasis.starElem
    hb.isExpectation.toLinearMap_mem (hb.isQuasiBasis.sum_elem_mul hb.isExpectation)
    (hb.isQuasiBasis.sum_mul_starElem hb.isExpectation)
    (jonesDelta N M : ℂ) _ _ hid x

/-- On the central vectors, the restriction of `μ_j` after the restriction of `η_j` is the
identity. -/
theorem restriction_muMap_etaMap (k : ℕ) (j : Fin (k + 1))
    (v : centralVectors N M hN hM hNM hfin k.succPNat) :
    ((elementaryMaps hN hM hNM hfin htr hb).2.1 k j).2
      (((elementaryMaps hN hM hNM hfin htr hb).2.2.1 k j).2 v) = v :=
  Subtype.ext (elementaryMaps.mulAt_unitBefore _ k j v.1)

/-- The place matters: when `N` is not all of `M`, multiplying the first two of three factors
and multiplying the last two are different maps. For an operator `u` of `M` outside `N` they
send `1 ⊗ u ⊗ 1` to `u ⊗ 1` and to `1 ⊗ u`, and `a_1` sends these to `δ • E(u)` and to
`δ • u`. -/
theorem muMap_zero_ne_one (hδ : jonesDelta N M ≠ 0) {u : H →L[ℂ] H} (hu : u ∈ M) (huN : u ∉ N) :
    muMap hN hM hNM hfin htr hb 1 0 ≠ muMap hN hM hNM hfin htr hb 1 1 := by
  intro h
  have h1 := (muMap_pair_triple hN hM hNM hfin htr hb 1 ⟨u, hu⟩ 1).2
  rw [h, h1.2, one_mul, mul_one] at h1
  have e1 := (aMap_pair hN hM hNM hfin htr hb 1 ⟨u, hu⟩ 1 (hb.isExpectation.toLinearMap ⟨u, hu⟩)
    hb.isExpectation.map_one.symm rfl).1
  have e2 := (aMap_pair hN hM hNM hfin htr hb ⟨u, hu⟩ 1
    (hb.isExpectation.toLinearMap ⟨u, hu⟩) 1 rfl hb.isExpectation.map_one.symm).1
  rw [h1.1, e2, mul_one, one_mul] at e1
  have h3 : E u = u :=
    congrArg Subtype.val (smul_right_injective _ (Complex.ofReal_ne_zero.2 hδ) e1)
  exact huN (h3 ▸ hb.isExpectation.map_mem hu)

end VonNeumann

/-! ### Existence, and a subfactor of index two -/

section Example

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every subfactor of finite index of type II₁ has the data of the five families of maps: the
trace of `M`, the conditional expectation onto `N` and a Pimsner–Popa basis. -/
theorem exists_isPimsnerPopaBasis {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (tr : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (n : ℕ) (b : Fin n → H →L[ℂ] H),
      M.IsTrace tr ∧ IsPimsnerPopaBasis N M tr E b := by
  obtain ⟨tr, E, n, b, -, htr, hb, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  exact ⟨tr, E, n, b, htr, hb⟩

/-- A subfactor of type II₁ of index `2` has a trace, an expectation and a basis, `δ = √2`, and
at every place `a_j η_j = √2`, `μ_(j + 1) κ_j = √2` and `a_(j + 1) κ_j = id`; in particular
`a_1 η_1` is not the identity of `M`, and the two multiplications of three factors differ. -/
theorem exists_basis_of_jonesIndex_eq_two {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hidx : VonNeumannAlgebra.jonesIndex N M = 2) :
    ∃ (tr : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (n : ℕ) (b : Fin n → H →L[ℂ] H)
      (htr : M.IsTrace tr) (hb : IsPimsnerPopaBasis N M tr E b),
      jonesDelta N M = Real.sqrt 2 ∧
        (∀ (k : ℕ) (j : Fin (k + 1))
          (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k),
          aMap hN hM hNM hfin htr hb k j.castSucc (etaMap hN hM hNM hfin htr hb k j t) =
            ((Real.sqrt 2 : ℝ) : ℂ) • t ∧
          muMap hN hM hNM hfin htr hb k j (kappaMap hN hM hNM hfin htr hb k j t) =
            ((Real.sqrt 2 : ℝ) : ℂ) • t ∧
          aMap hN hM hNM hfin htr hb k j.succ (kappaMap hN hM hNM hfin htr hb k j t) = t) ∧
        (∃ t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) 0,
          aMap hN hM hNM hfin htr hb 0 0 (etaMap hN hM hNM hfin htr hb 0 0 t) ≠ t) ∧
        muMap hN hM hNM hfin htr hb 1 0 ≠ muMap hN hM hNM hfin htr hb 1 1 := by
  obtain ⟨tr, E, n, b, htr, hb⟩ := exists_isPimsnerPopaBasis hN hM hNM hfin
  have hδ : jonesDelta N M = Real.sqrt 2 := by
    rw [jonesDelta, hidx]
    simp
  have hu : ∃ u ∈ M, u ∉ N := by
    by_contra hcon
    have hMN : M ≤ N := fun u hu => by_contra fun huN => hcon ⟨u, hu, huN⟩
    obtain rfl : N = M := le_antisymm hNM hMN
    rw [jonesIndex_self hN.2.2] at hidx
    norm_num at hidx
  obtain ⟨u, huM, huN⟩ := hu
  have hδ0 : jonesDelta N M ≠ 0 := by
    rw [hδ]
    exact (Real.sqrt_pos.2 two_pos).ne'
  refine ⟨tr, E, n, b, htr, hb, hδ,
    fun k j t => ⟨?_, ?_, aMap_succ_kappaMap hN hM hNM hfin htr hb k j t⟩, ?_,
    muMap_zero_ne_one hN hM hNM hfin htr hb hδ0 huM huN⟩
  · rw [aMap_etaMap, hδ]
  · rw [muMap_kappaMap hN hM hNM hfin htr hb, hδ]
  · have hH := nontrivial_of_isTrace htr
    refine ⟨(zeroEquiv _).symm 1, fun h => ?_⟩
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, aMap_etaMap, hδ] at h
    have h1 := congrArg (zeroEquiv _) h
    rw [map_smul, LinearEquiv.apply_symm_apply] at h1
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) = 1 := congrArg Subtype.val h1
    have h3 : (((Real.sqrt 2 : ℝ) : ℂ) - 1) • (1 : H →L[ℂ] H) = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.2 h2
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have h5 : Real.sqrt 2 = 1 := by
        have := sub_eq_zero.1 h4
        exact_mod_cast this
      rw [Real.sqrt_eq_one] at h5
      norm_num at h5
    · exact one_ne_zero h4

end Example

/-- In the von Neumann algebra `M` of the affine group of the rational line, let `N` be the
fixed points of the automorphism of order two that changes the sign of the translations by the
maps `x ↦ a x + b` with `a < 0`: a subfactor of type II₁ of index `2`. It has a trace, an
expectation and a basis, `δ = √2`, and at every place `a_j η_j = √2`, `μ_(j + 1) κ_j = √2` and
`a_(j + 1) κ_j = id`; in particular `a_1 η_1` is not the identity of `M`, and the two
multiplications of three factors differ. -/
theorem exists_index_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (tr : (H →L[ℂ] H) → ℂ)
      (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (n : ℕ) (b : Fin n → H →L[ℂ] H)
      (htr : M.IsTrace tr) (hb : IsPimsnerPopaBasis N M tr E b),
      VonNeumannAlgebra.jonesIndex N M = 2 ∧ jonesDelta N M = Real.sqrt 2 ∧
        (∀ (k : ℕ) (j : Fin (k + 1))
          (t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k),
          aMap hN hM hNM hfin htr hb k j.castSucc (etaMap hN hM hNM hfin htr hb k j t) =
            ((Real.sqrt 2 : ℝ) : ℂ) • t ∧
          muMap hN hM hNM hfin htr hb k j (kappaMap hN hM hNM hfin htr hb k j t) =
            ((Real.sqrt 2 : ℝ) : ℂ) • t ∧
          aMap hN hM hNM hfin htr hb k j.succ (kappaMap hN hM hNM hfin htr hb k j t) = t) ∧
        (∃ t : TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) 0,
          aMap hN hM hNM hfin htr hb 0 0 (etaMap hN hM hNM hfin htr hb 0 0 t) ≠ t) ∧
        muMap hN hM hNM hfin htr hb 1 0 ≠ muMap hN hM hNM hfin htr hb 1 1 := by
  obtain ⟨hN, hM, hidx⟩ := VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine
  have hfin : VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN ⊤) ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  obtain ⟨tr, E, n, b, htr, hb, h⟩ :=
    exists_basis_of_jonesIndex_eq_two hN hM (GroupVonNeumann.fixedVN_le _) hfin hidx
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤, hN, hM,
    GroupVonNeumann.fixedVN_le _, hfin, tr, E, n, b, htr, hb, hidx, h⟩

end ElementaryMapsSanity

end Subfactor
