/-
Tests for the Poincaré series of reduced triply graded homology.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.FurtherTheory.ReducedHomology.FigureEight
import Canon.Lemmas.FurtherTheory.Soergel.MarkovShift
import Canon.Lemmas.FurtherTheory.Soergel.PoincareSeries
import Canon.Lemmas.FurtherTheory.Soergel.UnlinkRanks
import Canon.Lemmas.Khovanov.PoincareSeries
import Canon.Lemmas.Soergel.Yified.ReducedEuler
import Canon.Soergel.ReducedPoincare

/-!
# Tests for the Poincaré series of reduced homology

Values, with crossings of both signs:

* the unknot has the series `1`, also with a positive or a negative crossing on two strands;
* the right-handed trefoil has the series `a² q⁻² + a² q² t² + a⁴ t³`;
* the left-handed trefoil has the series `a⁻² q² + a⁻² q⁻² t⁻² + a⁻⁴ t⁻³`;
* the figure-eight knot has the series `a⁻² t⁻² + q⁻² t⁻¹ + 1 + q² t + a² t²`;
* the unlink of `n + 1` components has the series `((a t + a⁻¹) / (q⁻¹ - q)) ^ n`.

Properties, for every braid word and base point:

* the coefficient of `a^i q^j t^l` is the rank of reduced homology in degree `(i, j, l)`;
* the series of unreduced homology is `(a t + a⁻¹) / (q⁻¹ - q)` times that of reduced homology;
* `t = s⁻¹` and `a² = a² s` give the homological grading of Khovanov and Rozansky;
* `t = -1` gives the HOMFLY-PT invariant;
* braid words with equivalent closures have the same series, so that the values above hold for
  every braid word presenting the link.
-/

namespace ReducedPoincareSanity

noncomputable section

open LaurentPolynomial (T C)
open Soergel
open scoped Manifold

variable {n : ℕ}

/-! ### Coefficients and values -/

/-- **No default value is taken**, over any field: the parts of reduced homology are
finite-dimensional, and the coefficient of `a^i q^j t^l` is the rank of the part of degree
`(i, j, l)`. -/
theorem coeff_eq_finrank {k : Type} [Field k] (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (i j l : ℤ) : Module.Finite k (reducedPiece k n w r i j l) ∧
      (((reducedPoincareSeries k n w r).coeff j).coeff l).coeff i =
        Module.finrank k (reducedPiece k n w r i j l) :=
  ⟨FurtherTheory.moduleFinite_reducedPiece w r i j l,
    FurtherTheory.coeff_reducedPoincareSeries w r i j l⟩

/-- The unknot, the empty word on one strand, has the series `1`. -/
theorem reducedPoincareSeries_unknot : reducedPoincareSeries ℚ 1 [] 0 = 1 :=
  FurtherTheory.reducedPoincareSeries_unknot

/-- The right-handed trefoil has the series `a² q⁻² + a² q² t² + a⁴ t³`. -/
theorem reducedPoincareSeries_trefoil :
    reducedPoincareSeries ℚ 2 (List.replicate 3 (0, true)) 0 =
      HahnSeries.single (-2) (C (T 2)) + HahnSeries.single 2 (C (T 2) * T 2) +
        HahnSeries.single 0 (C (T 4) * T 3) :=
  FurtherTheory.reducedPoincareSeries_trefoil

/-- The left-handed trefoil has the series `a⁻² q² + a⁻² q⁻² t⁻² + a⁻⁴ t⁻³`. -/
theorem reducedPoincareSeries_leftTrefoil :
    reducedPoincareSeries ℚ 2 (List.replicate 3 (0, false)) 0 =
      HahnSeries.single 2 (C (T (-2))) + HahnSeries.single (-2) (C (T (-2)) * T (-2)) +
        HahnSeries.single 0 (C (T (-4)) * T (-3)) := by
  rw [FurtherTheory.reducedPoincareSeries_eq_sum {(-2, 2, 0), (-2, -2, -2), (-4, 0, -3)}
    fun a q t => by rw [FurtherTheory.finrank_reducedPiece_leftTrefoil]; simp]
  simp [add_assoc]

/-- The figure-eight knot has the series `a⁻² t⁻² + q⁻² t⁻¹ + 1 + q² t + a² t²`, at any base
point. -/
theorem reducedPoincareSeries_figureEight (r : Fin 3) :
    reducedPoincareSeries ℚ 3 [(0, true), (1, false), (0, true), (1, false)] r =
      HahnSeries.single 0 (C (T (-2)) * T (-2)) + HahnSeries.single (-2) (T (-1)) + 1 +
        HahnSeries.single 2 (T 1) + HahnSeries.single 0 (C (T 2) * T 2) := by
  rw [FurtherTheory.reducedPoincareSeries_eq_sum
    {(-2, 0, -2), (0, -2, -1), (0, 0, 0), (0, 2, 1), (2, 0, 2)}
    fun a q t => by rw [FurtherTheory.finrank_reducedPiece_figureEight]; simp]
  simp [add_assoc]

/-- One crossing on two strands, positive or negative, closes to the unknot. -/
theorem reducedPoincareSeries_crossing (b : Bool) : reducedPoincareSeries ℚ 2 [(0, b)] 0 = 1 :=
  (FurtherTheory.reducedPoincareSeries_crossing b).trans reducedPoincareSeries_unknot

/-- The product of two monomials in `a` and `t`. -/
theorem monomial_mul (i l i' l' : ℤ) :
    (C (T i) * T l * (C (T i') * T l') : LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (T (i + i')) * T (l + l') := by
  rw [LaurentPolynomial.T_add, LaurentPolynomial.T_add, map_mul, mul_mul_mul_comm]

/-- The powers of `a t + a⁻¹`. -/
theorem factor_pow (n : ℕ) :
    (C (T 1) * T 1 + C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n =
      ∑ m ∈ Finset.range (n + 1), n.choose m • (C (T (2 * m - n)) * T m) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := monomial_mul m m ((n - m : ℕ) * -1) 0
  rw [LaurentPolynomial.T_zero, mul_one, add_zero, show (m + (n - m : ℕ) * -1 : ℤ) = 2 * m - n by
    push_cast [Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]; ring] at h
  rw [mul_pow, ← map_pow, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow, mul_one, h, nsmul_eq_mul, mul_comm]

/-- The closure of the empty word on `n + 1` strands, the unlink of `n + 1` components, has the
series `((a t + a⁻¹) / (q⁻¹ - q)) ^ n`. -/
theorem reducedPoincareSeries_unlink (n : ℕ) (r : Fin (n + 1)) (q : ℤ) :
    (reducedPoincareSeries ℚ (n + 1) [] r).coeff q =
      if 0 ≤ q - n ∧ Even (q - n) then
        Nat.multichoose n ((q - n) / 2).toNat • (C (T 1) * T 1 + C (T (-1))) ^ n else 0 := by
  let g : ℕ → ℤ × ℤ := fun m => (2 * m - n, m)
  have hg : Function.Injective g := fun m m' h => by
    simp only [g, Prod.mk.injEq] at h
    omega
  rw [reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow,
    finsum_eq_finsetSum_of_support_subset _ (s := (Finset.range (n + 1)).map ⟨g, hg⟩)
      fun x hx => ?_, Finset.sum_map]
  · simp only [Function.Embedding.coeFn_mk, g, FurtherTheory.finrank_reducedPiece_unlink,
      Int.toNat_natCast, Nat.cast_nonneg, true_and]
    split_ifs
    · rw [factor_pow, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_comm, mul_smul]
    · simp
  · have hx' : Module.finrank ℚ ↥(reducedPiece ℚ (n + 1) [] r x.1 q x.2) ≠ 0 :=
      left_ne_zero_of_smul hx
    rw [FurtherTheory.finrank_reducedPiece_unlink] at hx'
    obtain ⟨⟨h0, h1, -⟩, h2⟩ := ite_ne_right_iff.1 hx'
    have := Nat.choose_eq_zero_iff.not.1 (left_ne_zero_of_mul h2)
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Function.Embedding.coeFn_mk, g]
    exact ⟨x.2.toNat, by omega, Prod.ext (by simp; omega) (by simp; omega)⟩

/-! ### Unreduced homology -/

/-- The exponent sum of a word. -/
def exponentSum (w : List (Fin (n - 1) × Bool)) : ℤ :=
  Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))

/-- The unreduced homology in one power of `q`, by Hochschild and homological degree. -/
def unreducedTerm (w : List (Fin (n - 1) × Bool)) (q : ℤ) (y : ℤ × ℤ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  Module.finrank ℚ (HHH (rouquierEH ℚ n w) (q - 2 * y.1 - n) y.1 y.2) •
    (C (T (2 * y.1 - n + exponentSum w)) * T (y.1 - y.2 + exponentSum w))

/-- A term that is not zero comes from a part of the homology that is not zero. -/
theorem nontrivial_of_unreducedTerm_ne_zero {w : List (Fin (n - 1) × Bool)} {q : ℤ} {y : ℤ × ℤ}
    (h : unreducedTerm w q y ≠ 0) :
    Nontrivial (tripleHomology (rouquierEH ℚ n w) ((n : ℤ) - y.1) (q - n) y.2) := by
  have e := HHH.equivTripleHomology (rouquierEH ℚ n w) (q - 2 * y.1 - n) y.1 y.2
  rw [show q - 2 * y.1 - n + 2 * y.1 = q - n by ring] at e
  refine not_subsingleton_iff_nontrivial.1 fun hs => h ?_
  rw [unreducedTerm, e.finrank_eq, Module.finrank_zero_of_subsingleton, zero_smul]

/-- In each power of `q` only finitely many terms of unreduced homology are not zero. -/
theorem finite_support_unreducedTerm (w : List (Fin (n - 1) × Bool)) (q : ℤ) :
    (Function.support (unreducedTerm w q)).Finite :=
  (((finite_tripleHomology_rouquierEH (K := ℚ) w).2.1 (q - n)).image fun x =>
    ((n : ℤ) - x.1, x.2)).subset fun y hy =>
      ⟨((n : ℤ) - y.1, y.2), nontrivial_of_unreducedTerm_ne_zero hy, by simp⟩

/-- The Poincaré series of the unreduced triply graded homology of a braid word, in which the part
of internal degree `a'`, Hochschild degree `j` and homological degree `b` of a word with exponent
sum `e` has degree `(2 j - n + e, a' + 2 j + n, j - b + e)`. -/
def unreducedPoincareSeries (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  HahnSeries.ofSuppBddBelow (fun q => ∑ᶠ y, unreducedTerm w q y) (by
    obtain ⟨c, hc⟩ := (finite_tripleHomology_rouquierEH (K := ℚ) w).2.2
    refine ⟨c + n, fun q hq => ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, unreducedTerm w q y ≠ 0 := by
      by_contra! h
      exact hq (finsum_eq_zero_of_forall_eq_zero h)
    have := hc ⟨_, _, nontrivial_of_unreducedTerm_ne_zero hy⟩
    omega)

/-- The reduced homology in one power of `q`, by Hochschild and homological degree. -/
def reducedTerm (w : List (Fin (n - 1) × Bool)) (r : Fin n) (q : ℤ) (y : ℤ × ℤ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  Module.finrank ℚ ↥((rouquierEH ℚ n w).basepointPiece (Finset.univ.erase r) r
    (q - 2 * y.1 - n + 1) y.1 y.2) •
      (C (T (2 * y.1 - n + exponentSum w + 1)) * T (y.1 - y.2 + exponentSum w))

/-- The reduced series by Hochschild and homological degree. -/
theorem coeff_eq_finsum (w : List (Fin (n - 1) × Bool)) (r : Fin n) (q : ℤ) :
    (reducedPoincareSeries ℚ n w r).coeff q = ∑ᶠ y, reducedTerm w r q y := by
  let g : ℤ × ℤ → ℤ × ℤ := fun y =>
    (2 * y.1 - n + exponentSum w + 1, y.1 - y.2 + exponentSum w)
  have hg : Function.Injective g := fun y y' h => by
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hsupp : (Function.support fun x : ℤ × ℤ =>
      Module.finrank ℚ ↥(reducedPiece ℚ n w r x.1 q x.2) •
        (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ))) ⊆ Set.range g := by
    refine fun x hx => by_contra fun hc => hx ?_
    dsimp only
    rw [show reducedPiece ℚ n w r x.1 q x.2 = ⊥ from eq_bot_iff.2 (iSup_le fun a' =>
      iSup_le fun j => iSup_le fun b => iSup_le fun h1 => iSup_le fun h2 => iSup_le fun h3 =>
        absurd ⟨(j, b), Prod.ext h1 h3⟩ hc), finrank_bot, zero_smul]
  rw [reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ Set.univ (Set.range g)
      (fun x hx => iff_of_true (Set.mem_univ x) (hsupp hx)), finsum_mem_range hg]
  refine finsum_congr fun y => ?_
  dsimp only [g, reducedTerm]
  rw [reducedPiece_eq_basepointPiece r (e := exponentSum w) rfl (a' := q - 2 * y.1 - n + 1)
    (j := y.1) (b := y.2) rfl (by ring) rfl]

/-- In each power of `q` two terms of reduced homology are a difference of unreduced ones. -/
theorem unreducedTerm_sub (w : List (Fin (n - 1) × Bool)) (r : Fin n) (q : ℤ) (y : ℤ × ℤ) :
    unreducedTerm w (q + 1) y - unreducedTerm w (q - 1) y =
      C (T (-1)) * reducedTerm w r q y + C (T 1) * T 1 * reducedTerm w r q (y.1 - 1, y.2) := by
  have h := finrank_basepointPiece_sub_eq (k := ℚ) w r (q - 2 * y.1 - n + 1) y.1 y.2
  rw [← (HHH.equivTripleHomology _ (q - 2 * y.1 - n + 1) y.1 y.2).finrank_eq,
    show q - 2 * y.1 - (n : ℤ) + 1 + 2 * y.1 - 2 = q - 2 * y.1 - n - 1 + 2 * y.1 by ring,
    ← (HHH.equivTripleHomology _ (q - 2 * y.1 - n - 1) y.1 y.2).finrank_eq] at h
  have e := monomial_mul (-1) 0
  simp only [LaurentPolynomial.T_zero, mul_one, zero_add] at e
  simp only [unreducedTerm, reducedTerm, mul_smul_comm, monomial_mul, e]
  rw [show q + 1 - 2 * y.1 - (n : ℤ) = q - 2 * y.1 - n + 1 by ring,
    show q - 1 - 2 * y.1 - (n : ℤ) = q - 2 * y.1 - n - 1 by ring,
    show -1 + (2 * y.1 - (n : ℤ) + exponentSum w + 1) = 2 * y.1 - n + exponentSum w by ring,
    show 1 + (2 * (y.1 - 1) - (n : ℤ) + exponentSum w + 1) = 2 * y.1 - n + exponentSum w by ring,
    show 1 + (y.1 - 1 - y.2 + exponentSum w) = y.1 - y.2 + exponentSum w by ring,
    show q - 2 * (y.1 - 1) - (n : ℤ) + 1 = q - 2 * y.1 - n + 1 + 2 by ring]
  simp only [← natCast_zsmul, ← sub_smul, ← add_smul]
  rw [h]

/-- In each power of `q` only finitely many terms of reduced homology are not zero. -/
theorem finite_support_reducedTerm (w : List (Fin (n - 1) × Bool)) (r : Fin n) (q : ℤ) :
    (Function.support (reducedTerm w r q)).Finite := by
  refine (((finite_tripleHomology_rouquierEH (K := ℚ) w).2.1 (q - n + 1)).image fun x =>
    ((n : ℤ) - x.1, x.2)).subset fun y hy => ⟨((n : ℤ) - y.1, y.2), ?_, by simp⟩
  have hn := nontrivial_tripleHomology_of_basepointPiece_ne_bot (k := ℚ) w r
    (a := q - 2 * y.1 - n + 1) (j := y.1) (b := y.2) fun h0 =>
      hy (by rw [reducedTerm, h0, finrank_bot, zero_smul])
  rwa [show q - 2 * y.1 - (n : ℤ) + 1 + 2 * y.1 = q - n + 1 by ring] at hn

/-- **The unreduced series is `(a t + a⁻¹) / (q⁻¹ - q)` times the reduced one**, at any base point.
The source writes `q - q⁻¹`; in powers of `q` the ranks are the coefficients for `q⁻¹ - q`. -/
theorem unreducedPoincareSeries_eq (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) * unreducedPoincareSeries n w =
      HahnSeries.C (C (T 1) * T 1 + C (T (-1))) * reducedPoincareSeries ℚ n w r := by
  refine HahnSeries.ext (funext fun q => ?_)
  have hU := finite_support_unreducedTerm w
  have hR := finite_support_reducedTerm w r q
  let σ : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)
  have hσ : (Function.support fun y => C (T 1) * T 1 * reducedTerm w r q (σ y)).Finite :=
    (hR.preimage σ.injective.injOn).subset fun y hy => right_ne_zero_of_mul hy
  have h1 : (Function.support fun y => C (T (-1)) * reducedTerm w r q y).Finite :=
    hR.subset fun y hy => right_ne_zero_of_mul hy
  rw [sub_mul (HahnSeries.single (-1) 1 : LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ))),
    HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    one_mul, one_mul, sub_neg_eq_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, add_mul,
    coeff_eq_finsum, unreducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow]
  rw [← finsum_sub_distrib (hU _) (hU _), mul_finsum _ (C (T 1) * T 1),
    mul_finsum _ (C (T (-1))),
    ← finsum_comp_equiv σ (f := fun y => C (T 1) * T 1 * reducedTerm w r q y),
    ← finsum_add_distrib hσ h1]
  exact finsum_congr fun y => (unreducedTerm_sub w r q y).trans (add_comm _ _)

/-! ### The grading of Khovanov and Rozansky -/

/-- The monomial `a^i t^l` at `(i, l)`. -/
def monomialHom : Multiplicative (ℤ × ℤ) →* LaurentPolynomial (LaurentPolynomial ℤ) where
  toFun x := C (T x.toAdd.1) * T x.toAdd.2
  map_one' := by simp
  map_mul' x y := (monomial_mul _ _ _ _).symm

/-- The substitution `a ↦ a σ`, `t ↦ σ⁻²`; for `s = σ²` it is `a² ↦ a² s`, `t ↦ s⁻¹`. -/
def toKhovanovRozansky : LaurentPolynomial (LaurentPolynomial ℤ) →+*
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom _)
    (monomialHom.toHomUnits (.ofAdd (1, 1)))) (monomialHom.toHomUnits (.ofAdd (0, -2)))

/-- The substitution takes `a^i t^l` to `a^i σ^(i - 2 l)`. -/
theorem toKhovanovRozansky_monomial (i l : ℤ) :
    toKhovanovRozansky (C (T i) * T l) = C (T i) * T (i - 2 * l) := by
  rw [toKhovanovRozansky, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_T, ← Units.val_mul, ← map_zpow monomialHom.toHomUnits,
    ← map_zpow monomialHom.toHomUnits, ← map_mul monomialHom.toHomUnits,
    MonoidHom.coe_toHomUnits, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add,
    show i • ((1, 1) : ℤ × ℤ) + l • (0, -2) = (i, i - 2 * l) from
      Prod.ext (by simp) (by simp [mul_comm, sub_eq_add_neg])]
  rfl

/-- **The grading of Khovanov and Rozansky**: after `t = s⁻¹`, `a² = a² s` the unreduced homology in
homological degree `b` of the Rouquier complex has `s`-degree `b - (n + e) / 2`, whatever its other
degrees. -/
theorem coeff_unreducedPoincareSeries_khovanovRozansky (w : List (Fin (n - 1) × Bool)) (q : ℤ) :
    toKhovanovRozansky ((unreducedPoincareSeries n w).coeff q) = ∑ᶠ y : ℤ × ℤ,
      Module.finrank ℚ (HHH (rouquierEH ℚ n w) (q - 2 * y.1 - n) y.1 y.2) •
        (C (T (2 * y.1 - n + exponentSum w)) * T (2 * y.2 - (n + exponentSum w))) := by
  rw [unreducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow,
    map_finsum _ (finite_support_unreducedTerm w q)]
  refine finsum_congr fun y => ?_
  rw [unreducedTerm, map_nsmul, toKhovanovRozansky_monomial]
  congr 3
  ring

/-! ### The HOMFLY-PT invariant -/

/-- The value at `t = -1` of a polynomial in `t`. -/
def atNegOne : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id _) (-1)

/-- **At `t = -1` the series is the HOMFLY-PT invariant** of the closure, at any base point. -/
theorem map_atNegOne_reducedPoincareSeries {m : ℕ} (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m.succ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hL : K.toSphere.Equivalent L) :
    (reducedPoincareSeries ℚ n w r).map atNegOne = Homfly.reducedSeries L := by
  refine HahnSeries.ext (funext fun j => ?_)
  rw [HahnSeries.map_coeff, reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow,
    ← finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries w r h hL j,
    map_finsum _ (FurtherTheory.finite_support_reducedPoincareSeries w r j)]
  refine finsum_congr fun x => ?_
  rw [map_nsmul, atNegOne, PoincareSeries.eval₂_neg_one_monomial, mul_comm, mul_smul,
    Nat.cast_smul_eq_nsmul]

/-! ### Invariance -/

/-- The factor `a t + a⁻¹` is not zero. -/
theorem factor_ne_zero : (HahnSeries.C (C (T 1) * T 1 + C (T (-1))) :
    LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ))) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : LaurentPolynomial (LaurentPolynomial ℤ) => (p.coeff 1).coeff 1)
    (HahnSeries.C_injective (h.trans (map_zero _).symm))
  simp [← LaurentPolynomial.single_eq_C_mul_T] at h1

/-- The unreduced series depends only on the closure. -/
theorem unreducedPoincareSeries_eq_of_equivalent {n n' m : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool)) (hn : 0 < n) (hn' : 0 < n')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') : unreducedPoincareSeries n w = unreducedPoincareSeries n' w' := by
  obtain ⟨c, hc, hf⟩ :=
    FurtherTheory.exists_tripleHomology_equiv_of_equivalent ℚ w w' hn hn' hK hK' h
  refine HahnSeries.ext (funext fun q => ?_)
  rw [unreducedPoincareSeries, unreducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow,
    HahnSeries.coeff_ofSuppBddBelow]
  refine finsum_eq_of_bijective (fun y => (y.1 + (n' - n - c), y.2 + c))
    ((Equiv.addRight (n' - n - c : ℤ)).prodCongr (Equiv.addRight c)).bijective fun y => ?_
  obtain ⟨f⟩ := hf (n - y.1) (q - n) y.2
  have f₁ := HHH.equivTripleHomology (rouquierEH ℚ n w) (q - 2 * y.1 - n) y.1 y.2
  have f₂ := HHH.equivTripleHomology (rouquierEH ℚ n' w')
    (q - 2 * (y.1 + (n' - n - c)) - n') (y.1 + (n' - n - c)) (y.2 + c)
  rw [show q - 2 * y.1 - n + 2 * y.1 = q - n by ring] at f₁
  rw [show q - 2 * (y.1 + (n' - n - c)) - n' + 2 * (y.1 + (n' - n - c)) = q - n + n - n' by ring,
    show (n' : ℤ) - (y.1 + (n' - n - c)) = n - y.1 + c by ring] at f₂
  have hc' : exponentSum w' = n + exponentSum w + 2 * c - n' := eq_sub_of_add_eq' hc
  rw [unreducedTerm, unreducedTerm, ((f₁.trans f).trans f₂.symm).finrank_eq, hc',
    show 2 * (y.1 + (n' - n - c)) - n' + (n + exponentSum w + 2 * c - n') =
      2 * y.1 - n + exponentSum w by ring,
    show y.1 + (n' - n - c) - (y.2 + c) + (n + exponentSum w + 2 * c - n') =
      y.1 - y.2 + exponentSum w by ring]

/-- **The series is an invariant of links**: two braid words with equivalent closures have the same
series, at any base points. -/
theorem reducedPoincareSeries_eq_of_equivalent {n n' m : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool)) (r : Fin n) (r' : Fin n')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') :
    reducedPoincareSeries ℚ n w r = reducedPoincareSeries ℚ n' w' r' := by
  refine mul_left_cancel₀ factor_ne_zero ?_
  rw [← unreducedPoincareSeries_eq, ← unreducedPoincareSeries_eq,
    unreducedPoincareSeries_eq_of_equivalent w w' r.pos r'.pos hK hK' h]

/-- Every braid word presenting the unknot has the series `1`. -/
theorem eq_of_isClosure_unknot (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.unknot) :
    reducedPoincareSeries ℚ n w r = 1 :=
  (reducedPoincareSeries_eq_of_equivalent w [] r 0 h Braid.ClosedBraid.isClosure_one_unknot
    (Knot.Link.Equivalent.refl _)).trans reducedPoincareSeries_unknot

/-- Every braid word presenting the right-handed trefoil has its series. -/
theorem eq_of_isClosure_rightTrefoil (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.rightTrefoil) :
    reducedPoincareSeries ℚ n w r =
      HahnSeries.single (-2) (C (T 2)) + HahnSeries.single 2 (C (T 2) * T 2) +
        HahnSeries.single 0 (C (T 4) * T 3) :=
  (reducedPoincareSeries_eq_of_equivalent w (List.replicate 3 (0, true)) r 0 h
    Braid.ClosedBraid.isClosure_rightTrefoil (Knot.Link.Equivalent.refl _)).trans
      reducedPoincareSeries_trefoil

end

end ReducedPoincareSanity
