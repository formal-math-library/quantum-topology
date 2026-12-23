import Canon.Other.Proofs.Lemmas.Algebra.PolynomialLevel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.LinearCombination

/-!
# Finiteness from rows and a twist recursion

Let a module over a local ring be spanned over the polynomials in `y` by three elements, the
column `e` having the shift `s e`, so that `y ^ a` in it has level `a + s e`. If three residual
rows have invertible top coefficients and all their multiples by powers of `y` lift to relations
of the same level, the module is finitely generated. A family of relations in an integer `m` that
changes by twist recursions in `m`, both under multiplication by `y` and in its argument, has such
lifts as soon as three consecutive members have levels `d + 1`, `d`, `d + 1`.

## Main results

* `Canon.PretzelTwoThree.finite_of_rows`
* `Canon.PretzelTwoThree.twistRecursion_top`
* `Canon.PretzelTwoThree.finite_of_twist_recursion`
-/

noncomputable section

open Polynomial
open Canon.Polynomial

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R]

/-- The triples of polynomials all of whose monomials have level at most `m`. -/
def columnLevel (s : Fin 3 → ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (Fin 3 → R[X]) where
  carrier := {q | ∀ e a, m < a + s e → (q e).coeff a = 0}
  add_mem' hf hg e a h := by simp [hf e a h, hg e a h]
  zero_mem' _ _ _ := by simp
  smul_mem' r f hf e a h := by simp [hf e a h]

variable {s : Fin 3 → ℕ}

theorem columnLevel_mono {m k : ℕ} (h : m ≤ k) : columnLevel s R m ≤ columnLevel s R k :=
  fun _ hq e a ha => hq e a (h.trans_lt ha)

/-- Multiplication of the columns by the variable. -/
def mulX (R : Type*) [CommRing R] : (Fin 3 → R[X]) →ₗ[R] (Fin 3 → R[X]) :=
  LinearMap.pi fun e => (LinearMap.mulLeft R (X : R[X])).comp (LinearMap.proj e)

theorem mulX_apply (q : Fin 3 → R[X]) (e : Fin 3) : mulX R q e = X * q e := rfl

theorem mulX_mem {m : ℕ} {q : Fin 3 → R[X]} (h : q ∈ columnLevel s R m) :
    mulX R q ∈ columnLevel s R (m + 1) := fun e a ha => by
  rcases a with - | a
  · simp [mulX_apply]
  · rw [mulX_apply, coeff_X_mul]
    exact h e a (by omega)

/-- The first three coefficients in the outer variable. -/
def toColumns (R : Type*) [CommRing R] : R[X][X] →ₗ[R] (Fin 3 → R[X]) :=
  LinearMap.pi fun e => (lcoeff R[X] (e : ℕ)).restrictScalars R

/-- The polynomial with three given coefficients in the outer variable. -/
def ofColumns (q : Fin 3 → R[X]) : R[X][X] := ∑ e, C (q e) * X ^ (e : ℕ)

theorem toColumns_ofColumns (q : Fin 3 → R[X]) : toColumns R (ofColumns q) = q := by
  funext e
  fin_cases e <;> simp [toColumns, ofColumns, Fin.sum_univ_three, coeff_C]

/-- The level of a monomial in the outer variable continued beyond the three columns. -/
def columnWeight (s : Fin 3 → ℕ) (a b : ℕ) : ℕ := a + if h : b < 3 then s ⟨b, h⟩ else b

theorem columnWeight_val (a : ℕ) (e : Fin 3) : columnWeight s a e = a + s e := by
  simp [columnWeight, e.isLt]

theorem finite_columnWeight_le (m : ℕ) :
    {e : ℕ × ℕ | columnWeight s e.1 e.2 ≤ m}.Finite :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 3))).finite_toSet.subset fun e he => by
    simp only [columnWeight, Set.mem_ofPred_eq] at he
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    split_ifs at he <;> omega

theorem coeff_ofColumns (q : Fin 3 → R[X]) (b : ℕ) :
    (ofColumns q).coeff b = if h : b < 3 then q ⟨b, h⟩ else 0 := by
  split_ifs with h
  · exact congrFun (toColumns_ofColumns q) ⟨b, h⟩
  · simp only [ofColumns, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun e _ => if_neg (by omega)

/-- Residual rows with invertible top coefficients, whose multiples by powers of `y` lift to
relations of the same level, leave finitely many generators. -/
theorem finite_of_rows [IsLocalRing R] {F : Type*} [Field F] [Algebra R F]
    (hF : Function.Surjective (algebraMap R F)) {M : Type*} [AddCommGroup M] [Module R M]
    (θ : (Fin 3 → R[X]) →ₗ[R] M) (hθ : Function.Surjective θ) (s : Fin 3 → ℕ) (d : Fin 3 → ℕ)
    (row : Fin 3 → Fin 3 → F[X])
    (hdet : (Matrix.of fun i e => if s e ≤ d i then (row i e).coeff (d i - s e) else 0).det ≠ 0)
    (hlift : ∀ i j, ∃ q ∈ columnLevel s R (d i + j), θ q = 0 ∧
      ∀ e, (q e).map (algebraMap R F) = X ^ j * row i e) :
    Module.Finite R M := by
  classical
  set T := Matrix.of fun i e => if s e ≤ d i then (row i e).coeff (d i - s e) else 0 with hT
  have hrow : ∀ i e a, d i < a + s e → (row i e).coeff a = 0 := fun i e a ha => by
    obtain ⟨q, hq, -, hqe⟩ := hlift i 0
    rw [← one_mul (row i e), ← pow_zero (X : F[X]), ← hqe e, coeff_map,
      hq e a (by omega), map_zero]
  have hsurj : Function.Surjective (θ.comp (toColumns R)) := fun x => by
    obtain ⟨q, rfl⟩ := hθ x
    exact ⟨ofColumns q, by rw [LinearMap.comp_apply, toColumns_ofColumns]⟩
  refine Canon.Polynomial.finite_of_level_reduction (w := columnWeight s) hF
    finite_columnWeight_le (θ.comp (toColumns R)) hsurj (∑ i, d i + ∑ e, s e) fun m hm => ?_
  set S := Submodule.span F (mapRingHom (mapRingHom (algebraMap R F)) ''
    {t | t ∈ levelSubmodule (columnWeight s) R (m + 1) ∧ θ.comp (toColumns R) t = 0})
  refine levelSubmodule_le_span.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  rcases Nat.lt_or_eq_of_le (show columnWeight s a b ≤ m + 1 from hab) with h | h
  · exact Submodule.mem_sup_left (monomialPair_mem (Nat.lt_succ_iff.1 h))
  refine (?_ : monomialPair F a b ∈ levelSubmodule (columnWeight s) F m ⊔ S)
  by_cases hb : b < 3
  swap
  · refine Submodule.mem_sup_right (Submodule.subset_span ⟨monomialPair R a b,
      ⟨monomialPair_mem hab, ?_⟩, by simp [monomialPair]⟩)
    have : toColumns R (monomialPair R a b) = 0 := by
      funext e
      show (monomialPair R a b).coeff (e : ℕ) = 0
      rw [monomialPair, coeff_C_mul_X_pow, if_neg (by omega)]
    rw [LinearMap.comp_apply, this, map_zero]
  set e₀ : Fin 3 := ⟨b, hb⟩
  have ha : a + s e₀ = m + 1 := by simpa [columnWeight, hb, e₀] using h
  set c : Fin 3 → F := fun i => T⁻¹ e₀ i
  have hc : ∀ e, ∑ i, c i * T i e = if e₀ = e then 1 else 0 := fun e => by
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hdet)]
    rfl
  have hdi : ∀ i, d i ≤ m + 1 := fun i => by
    have := Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  choose q hq hq0 hqe using fun i => hlift i (m + 1 - d i)
  have hqS : ∀ i, mapRingHom (mapRingHom (algebraMap R F)) (ofColumns (q i)) ∈ S := fun i => by
    refine Submodule.subset_span ⟨ofColumns (q i), ⟨?_, ?_⟩, rfl⟩
    · intro u v huv
      rw [coeff_ofColumns]
      split_ifs with hv
      · refine hq i _ _ ?_
        simp only [columnWeight, dif_pos hv] at huv
        have := hdi i
        omega
      · simp
    · rw [LinearMap.comp_apply, toColumns_ofColumns, hq0]
  rw [← sub_add_cancel (monomialPair F a b)
    (∑ i, c i • mapRingHom (mapRingHom (algebraMap R F)) (ofColumns (q i)))]
  refine add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (sum_mem fun i _ => Submodule.smul_mem _ _ (hqS i)))
  intro u v huv
  have hv' : ∀ i, ((mapRingHom (mapRingHom (algebraMap R F)) (ofColumns (q i))).coeff v).coeff u =
      if hv : v < 3 then (if m + 1 - d i ≤ u then (row i ⟨v, hv⟩).coeff (u - (m + 1 - d i)) else 0)
      else 0 := fun i => by
    simp only [coe_mapRingHom, coeff_map, coeff_ofColumns]
    split_ifs with hv hu
    · rw [← coeff_map, hqe, coeff_X_pow_mul', if_pos hu]
    · rw [← coeff_map, hqe, coeff_X_pow_mul', if_neg hu]
    · simp
  simp only [coeff_sub, finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_monomialPair, hv']
  by_cases hv : v < 3
  swap
  · simp [hv, show v ≠ b by omega]
  obtain ⟨e, rfl⟩ : ∃ e : Fin 3, (e : ℕ) = v := ⟨⟨v, hv⟩, rfl⟩
  simp only [dif_pos hv, Fin.eta]
  rw [columnWeight_val] at huv
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt huv) with hgt | heq
  · rw [if_neg fun hh => by
      obtain rfl : e = e₀ := Fin.ext hh.2
      omega, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hdi i
    split_ifs with hu
    · rw [hrow i e _ (by omega), mul_zero]
    · rw [mul_zero]
  · have hT' : ∀ i, (if m + 1 - d i ≤ u then (row i e).coeff (u - (m + 1 - d i)) else 0) =
        T i e := fun i => by
      have := hdi i
      simp only [hT, Matrix.of_apply]
      by_cases hu : m + 1 - d i ≤ u
      · rw [if_pos hu, if_pos (by omega)]; congr 1; omega
      · rw [if_neg hu, if_neg (by omega)]
    simp only [hT', hc]
    by_cases he : e₀ = e
    · subst he
      rw [if_pos ⟨by omega, rfl⟩, if_pos rfl, sub_self]
    · rw [if_neg (fun hh => he (Fin.ext hh.2.symm)), if_neg he, sub_self]

/-- Relations `rel m` in an integer `m` that satisfy the twist recursions have, from three
consecutive members of levels `d + 1`, `d`, `d + 1`, level at most `d` plus the distance. -/
theorem twistRecursion_mem {W : Type*} [AddCommGroup W] [Module R W] (t : Rˣ)
    (rel : ℤ → W →ₗ[R] (Fin 3 → R[X]))
    (hout : ∀ m f, mulX R (rel m f) = (t : R) • rel (m - 1) f + (↑t⁻¹ : R) • rel (m + 1) f)
    {f : W} {b : ℤ} {d : ℕ} (h0 : rel b f ∈ columnLevel s R d)
    (h1 : rel (b + 1) f ∈ columnLevel s R (d + 1)) (m : ℤ) :
    rel m f ∈ columnLevel s R (d + (m - b).natAbs) := by
  have hnext : ∀ m, rel (m + 1) f = (t : R) • mulX R (rel m f) -
      ((t : R) * t) • rel (m - 1) f := fun m => by
    rw [hout]; simp [smul_add, smul_smul]
  have hprev : ∀ m, rel (m - 1) f = (↑t⁻¹ : R) • mulX R (rel m f) -
      ((↑t⁻¹ : R) * ↑t⁻¹) • rel (m + 1) f := fun m => by
    rw [hout]; simp [smul_add, smul_smul]
  have hup : ∀ k : ℕ, rel (b + k) f ∈ columnLevel s R (d + k) ∧
      rel (b + k + 1) f ∈ columnLevel s R (d + (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨by push_cast; rw [← add_assoc b]; exact ih.2, ?_⟩
      push_cast
      rw [hnext (b + (k + 1)), show b + ((k : ℤ) + 1) - 1 = b + k by ring, ← add_assoc b]
      exact sub_mem (Submodule.smul_mem _ _ (mulX_mem ih.2))
        (Submodule.smul_mem _ _ (columnLevel_mono (by omega) ih.1))
  have hdown : ∀ k : ℕ, rel (b - k) f ∈ columnLevel s R (d + k) ∧
      rel (b - k - 1) f ∈ columnLevel s R (d + (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using h0, ?_⟩
      rw [Nat.cast_zero, sub_zero, hprev]
      exact sub_mem (Submodule.smul_mem _ _ (mulX_mem h0)) (Submodule.smul_mem _ _ h1)
    | succ k ih =>
      refine ⟨by push_cast; rw [show b - ((k : ℤ) + 1) = b - k - 1 by ring]; exact ih.2, ?_⟩
      push_cast
      rw [hprev (b - (k + 1)), show b - ((k : ℤ) + 1) + 1 = b - k by ring,
        show b - ((k : ℤ) + 1) = b - k - 1 by ring]
      exact sub_mem (Submodule.smul_mem _ _ (mulX_mem ih.2))
        (Submodule.smul_mem _ _ (columnLevel_mono (by omega) ih.1))
  rcases Int.natAbs_eq (m - b) with h | h
  · have := (hup (m - b).natAbs).1
    rwa [← h, add_sub_cancel] at this
  · have := (hdown (m - b).natAbs).1
    rwa [show b - ((m - b).natAbs : ℤ) = m by omega] at this

/-- Below two consecutive members of level `d`, the residue of the top coefficient of a family
with the twist recursion changes its sign at each step. -/
theorem twistRecursion_top {W : Type*} [AddCommGroup W] [Module R W] {F : Type*} [CommRing F]
    (π : R →+* F) (t : Rˣ) (ht : π t = -1) (rel : ℤ → W →ₗ[R] (Fin 3 → R[X]))
    (hout : ∀ m f, mulX R (rel m f) = (t : R) • rel (m - 1) f + (↑t⁻¹ : R) • rel (m + 1) f)
    {f : W} {b : ℤ} {d : ℕ} (h0 : rel b f ∈ columnLevel s R d)
    (h1 : rel (b + 1) f ∈ columnLevel s R d) (e : Fin 3) (he : s e ≤ d) (k : ℕ) :
    π ((rel (b - k) f e).coeff (d + k - s e)) = (-1) ^ k * π ((rel b f e).coeff (d - s e)) := by
  have ht' : π (↑t⁻¹ : R) = -1 := by
    have h := congrArg π t.mul_inv
    rw [map_mul, ht, map_one, neg_one_mul] at h
    exact neg_eq_iff_eq_neg.1 h
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : (rel (b - k + 1) f e).coeff (d + k - s e + 1) = 0 := by
      rcases k with - | k
      · rw [Nat.cast_zero, sub_zero]
        exact h1 e _ (by omega)
      · have hm := twistRecursion_mem t rel hout h0 (columnLevel_mono (by omega) h1)
          (b - (k + 1 : ℕ) + 1)
        exact hm e _ (by omega)
    have h := congrArg π (congrArg (Polynomial.coeff · (d + k - s e + 1))
      (congrFun (hout (b - k) f) e))
    simp only [mulX_apply, coeff_X_mul, Pi.add_apply, Pi.smul_apply, coeff_add, coeff_smul,
      smul_eq_mul, hz, mul_zero, add_zero, map_mul, ht, ih] at h
    rw [show b - ((k + 1 : ℕ) : ℤ) = b - k - 1 by push_cast; ring,
      show d + (k + 1) - s e = d + k - s e + 1 by omega, pow_succ]
    linear_combination h

/-- Relations that satisfy the twist recursions under multiplication by `y` and in their argument
leave finitely many generators at `n` if, for each of three arguments, three consecutive members
have levels `d + 1`, `d`, `d + 1` and the residues at `n` have invertible coefficients at the
levels `d` plus the distances. -/
theorem finite_of_twist_recursion [IsLocalRing R] {F : Type*} [Field F] [Algebra R F]
    (hF : Function.Surjective (algebraMap R F)) {M : Type*} [AddCommGroup M] [Module R M]
    (θ : (Fin 3 → R[X]) →ₗ[R] M) (hθ : Function.Surjective θ) {W : Type*} [AddCommGroup W]
    [Module R W] (t : Rˣ) (ht : algebraMap R F t = -1) (Y : Module.End R W)
    (rel : ℤ → W →ₗ[R] (Fin 3 → R[X]))
    (hout : ∀ m f, mulX R (rel m f) = (t : R) • rel (m - 1) f + (↑t⁻¹ : R) • rel (m + 1) f)
    (hin : ∀ m f, rel m (Y f) = (t : R) • rel (m + 1) f + (↑t⁻¹ : R) • rel (m - 1) f)
    (n : ℤ) (hrel : ∀ f, θ (rel n f) = 0) (f : Fin 3 → W) (s : Fin 3 → ℕ) (b : Fin 3 → ℤ)
    (d : Fin 3 → ℕ) (h0 : ∀ i, rel (b i) (f i) ∈ columnLevel s R (d i))
    (h1 : ∀ i, rel (b i + 1) (f i) ∈ columnLevel s R (d i + 1))
    (hdet : (Matrix.of fun i e => if s e ≤ d i + (n - b i).natAbs then
      algebraMap R F ((rel n (f i) e).coeff (d i + (n - b i).natAbs - s e)) else 0).det ≠ 0) :
    Module.Finite R M := by
  have hlev : ∀ i (j : ℕ) (m : ℤ), rel m ((Y ^ j) (f i)) ∈
      columnLevel s R (d i + (m - b i).natAbs + j) := by
    intro i j
    induction j with
    | zero => intro m; simpa using twistRecursion_mem t rel hout (h0 i) (h1 i) m
    | succ j ih =>
      intro m
      rw [pow_succ', Module.End.mul_apply, hin]
      exact add_mem (Submodule.smul_mem _ _ (columnLevel_mono (by omega) (ih (m + 1))))
        (Submodule.smul_mem _ _ (columnLevel_mono (by omega) (ih (m - 1))))
  have ht' : algebraMap R F (↑t⁻¹ : R) = -1 := by
    have h := congrArg (algebraMap R F) t.mul_inv
    rw [map_mul, ht, map_one, neg_one_mul] at h
    exact neg_eq_iff_eq_neg.1 h
  have hres : ∀ i (j : ℕ) (m : ℤ) e, (rel m ((Y ^ j) (f i)) e).map (algebraMap R F) =
      X ^ j * (rel m (f i) e).map (algebraMap R F) := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih =>
      intro m e
      have ho := congrArg (Polynomial.map (algebraMap R F))
        (congrFun (hout m ((Y ^ j) (f i))) e)
      simp only [mulX_apply, Polynomial.map_mul, Polynomial.map_X, Pi.add_apply, Pi.smul_apply,
        Polynomial.map_add, smul_eq_C_mul, Polynomial.map_C, ht, ht', map_neg, map_one, neg_one_mul]
        at ho
      rw [pow_succ', Module.End.mul_apply, hin]
      simp only [Pi.add_apply, Pi.smul_apply, Polynomial.map_add, smul_eq_C_mul, Polynomial.map_mul,
        Polynomial.map_C, ht, ht', map_neg, map_one, neg_one_mul]
      rw [add_comm, ← ho, ih m e]
      ring
  refine finite_of_rows hF θ hθ s (fun i => d i + (n - b i).natAbs)
    (fun i e => (rel n (f i) e).map (algebraMap R F)) ?_
    fun i j => ⟨rel n ((Y ^ j) (f i)), hlev i j n, hrel _, hres i j n⟩
  simpa only [coeff_map] using hdet

end Canon.PretzelTwoThree

end
