import Canon.Other.Proofs.Lemmas.Subfactor.BasisExistence
import Canon.Other.Proofs.Lemmas.Subfactor.CommutantRow

/-!
# Finite bases in a Jones tower and averaging over them

The basic construction is a II₁ factor, so finitely many translates `b e b⋆` of the Jones
projection add up to `1`. If `y` lives in the corner of `e` and commutes with the small algebra,
then `∑ b y b⋆` commutes with the big one and cuts down to `y` at `e`.

## Main results

* `Canon.Subfactor.JonesTower.exists_fin_basis`
* `Canon.Subfactor.Averaging.average_commute`, `average_mul`, `average_mul_proj`
-/

open scoped ComplexOrder ENNReal

universe u

namespace Canon.FiniteVonNeumannAlgebra

variable {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]

omit [IIOneFactor P] in
/-- A non-zero projection has positive trace. -/
theorem re_tr_pos_of_isStarProjection {p : P} (hp : IsStarProjection p) (h0 : p ≠ 0) :
    0 < (tr p).re := by
  have h := (Complex.lt_def.1 (tr_star_mul_self_pos p h0)).1
  simpa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] using h

/-- The unit is a finite sum of projections equivalent to parts of a non-zero projection. -/
theorem exists_partition_one {e : P} (he : IsStarProjection e) (he0 : e ≠ 0) :
    ∃ (m : ℕ) (v : Fin m → P), (∀ i, v i * e = v i) ∧ ∑ i, v i * star (v i) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((tr (1 : P)).re / (tr e).re)
  obtain ⟨S, hS, hsum⟩ := exists_sum_mul_star_eq_of_tr_le he n (.one P)
    ((div_le_iff₀ (re_tr_pos_of_isStarProjection he he0)).1 hn)
  refine ⟨S.card, fun i => (S.equivFin.symm i : P), fun i => (hS _ (S.equivFin.symm i).2).1, ?_⟩
  rw [S.equivFin.symm.sum_comp fun v : S => (v : P) * star (v : P)]
  exact (Finset.sum_coe_sort S fun v => v * star v).trans hsum

end Canon.FiniteVonNeumannAlgebra

namespace Canon.Subfactor.Averaging

variable {A R : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring R] [StarRing R] [Algebra ℂ R]
  {S : Set A} {j : A →⋆ₐ[ℂ] R} {e : R} {κ : Type*} [Fintype κ] {b : κ → A}

/-- The sum `∑ b y b⋆` over a basis. -/
def average (j : A →⋆ₐ[ℂ] R) (b : κ → A) (y : R) : R :=
  ∑ i, j (b i) * y * j (star (b i))

/-- Averaging respects scalars. -/
theorem average_smul (c : ℂ) (y : R) : average j b (c • y) = c • average j b y := by
  simp [average, Finset.smul_sum]

/-- Averaging commutes with the adjoint. -/
theorem star_average (y : R) : star (average j b y) = average j b (star y) := by
  simp [average, star_sum, ← map_star, mul_assoc]

variable (hE : ∀ x : A, ∃ a ∈ S, e * j x * e = j a * e)
  (hinj : ∀ x y : A, j x * e = j y * e → x = y)
  (hsum : ∑ i, j (b i) * e * j (star (b i)) = 1)

include hE hinj hsum

/-- The average of an element with right support under `e` that commutes with the small algebra
commutes with the big one. -/
theorem average_commute (hSe : ∀ a ∈ S, e * j a = j a * e) {y : R} (hye : y * e = y)
    (hy : ∀ a ∈ S, j a * y = y * j a) (x : A) :
    j x * average j b y = average j b y * j x := by
  choose E hES hE using hE
  have h1 : ∀ i, x * b i = ∑ l, b l * E (star (b l) * (x * b i)) := by
    refine fun i => hinj _ _ ?_
    conv_lhs => rw [← one_mul (j (x * b i)), ← hsum, Finset.sum_mul, Finset.sum_mul]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul j (b l), mul_assoc _ (j (E _)), ← hE, map_mul j (star (b l))]
    simp only [mul_assoc]
  have h2 : ∀ l, ∑ i, e * j (E (star (b l) * (x * b i))) * j (star (b i)) =
      e * j (star (b l) * x) := by
    intro l
    conv_rhs => rw [← mul_one (e * j (star (b l) * x)), ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSe _ (hES _), ← hE, ← mul_assoc (star (b l)), map_mul j (star (b l) * x)]
    simp only [mul_assoc]
  calc j x * average j b y
      = ∑ i, ∑ l, j (b l) * j (E (star (b l) * (x * b i))) * y * j (star (b i)) := by
        rw [average, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← map_mul, congrArg j (h1 i), map_sum, Finset.sum_mul,
          Finset.sum_mul]
        simp only [map_mul]
    _ = ∑ l, j (b l) * y * ∑ i, e * j (E (star (b l) * (x * b i))) * j (star (b i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (j (b l)) (j (E _)) y, hy _ (hES _)]
        conv_lhs => rw [← hye]
        simp only [mul_assoc]
    _ = average j b y * j x := by
        simp only [h2, average, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_assoc (j (b l) * y), mul_assoc (j (b l)) y e, hye, map_mul]
        simp only [mul_assoc]

/-- On elements supported under `e` that commute with the small algebra, averaging is
multiplicative. -/
theorem average_mul {y z : R} (hye : y * e = y) (hez : e * z = z)
    (hy : ∀ a ∈ S, j a * y = y * j a) :
    average j b y * average j b z = average j b (y * z) := by
  choose E hES hE using hE
  have h1 : ∀ l, ∑ i, b i * E (star (b i) * b l) = b l := by
    refine fun l => hinj _ _ ?_
    conv_rhs => rw [← one_mul (j (b l) * e), ← hsum, Finset.sum_mul]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul j (b i), mul_assoc (j (b i)) (j (E _)), ← hE, map_mul j (star (b i))]
    simp only [mul_assoc]
  calc average j b y * average j b z
      = ∑ l, ∑ i, j (b i) * y * j (star (b i)) * (j (b l) * z * j (star (b l))) := by
        rw [average, average, Finset.sum_mul_sum, Finset.sum_comm]
    _ = ∑ l, ∑ i, j (b i * E (star (b i) * b l)) * (y * z) * j (star (b l)) := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
        calc j (b i) * y * j (star (b i)) * (j (b l) * z * j (star (b l)))
            = j (b i) * (y * (e * j (star (b i) * b l) * e) * z) * j (star (b l)) := by
              conv_lhs => rw [← hye, ← hez]
              simp only [map_mul, mul_assoc]
          _ = j (b i) * (y * j (E (star (b i) * b l)) * (e * z)) * j (star (b l)) := by
              rw [hE]
              simp only [mul_assoc]
          _ = j (b i) * (j (E (star (b i) * b l)) * y * z) * j (star (b l)) := by
              rw [hez, ← hy _ (hES _)]
          _ = _ := by simp only [map_mul, mul_assoc]
    _ = average j b (y * z) := by
        simp only [← Finset.sum_mul, ← map_sum, h1, average]

/-- Cut down at the Jones projection, the average is the element itself. -/
theorem average_mul_proj {y : R} (hye : y * e = y) (hy : ∀ a ∈ S, j a * y = y * j a) :
    average j b y * e = y := by
  choose E hES hE using hE
  have h1 : ∑ i, b i * E (star (b i)) = 1 := by
    refine hinj _ _ ?_
    conv_rhs => rw [map_one, ← hsum, Finset.sum_mul]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc (j (b i)), ← hE]
    simp only [mul_assoc]
  calc average j b y * e = ∑ i, j (b i) * (y * (e * j (star (b i)) * e)) := by
        rw [average, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← hye]
        simp only [mul_assoc]
    _ = ∑ i, j (b i * E (star (b i))) * y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hE, ← mul_assoc y, ← hy _ (hES _), mul_assoc (j (E _)) y e, hye, map_mul, mul_assoc]
    _ = y := by rw [← Finset.sum_mul, ← map_sum, h1, map_one, one_mul]

end Canon.Subfactor.Averaging

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- A Jones projection is not zero. -/
theorem proj_ne_zero (n : ℕ) : T.proj n ≠ 0 := fun h => by
  have h1 := T.tr_incl_mul_proj n 1
  rw [h, mul_zero, map_zero, tr_one, mul_one] at h1
  exact Complex.ofReal_ne_zero.2 T.inv_index_pos.ne' h1.symm

/-- Each step of a tower has a finite basis. -/
theorem exists_fin_basis (n : ℕ) :
    ∃ (m : ℕ) (b : Fin m → T.obj (n + 1)),
      ∑ i, T.incl (n + 1) (b i) * T.proj n * T.incl (n + 1) (star (b i)) = 1 := by
  have hP := T.isBasicConstruction n
  have he : IsStarProjection (T.proj n) := ⟨hP.proj_mul_self, hP.proj_star⟩
  obtain ⟨m, v, hv, hsum⟩ := exists_partition_one he (T.proj_ne_zero n)
  choose b hb using fun i =>
    hP.exists_mul_proj_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub n) (v i)
  refine ⟨m, b, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [show v i = T.incl (n + 1) (b i) * T.proj n from (hv i).symm.trans (hb i)]
  rw [star_mul, hP.proj_star, ← map_star, mul_assoc _ (T.proj n) (T.proj n * _),
    ← mul_assoc (T.proj n) (T.proj n), hP.proj_mul_self, mul_assoc]

/-- The corner of a Jones projection in the algebra below comes from two levels below. -/
theorem exists_proj_mul_incl_mul_proj (n : ℕ) (x : T.obj (n + 1)) :
    ∃ a ∈ Set.range (T.incl n),
      T.proj n * T.incl (n + 1) x * T.proj n = T.incl (n + 1) a * T.proj n := by
  refine ⟨(T.sub n).condExp x, T.coe_sub n ▸ ((T.sub n).condExp x).2, ?_⟩
  exact (T.isBasicConstruction n).proj_mul_ι_mul_proj x

end Canon.Subfactor.JonesTower
