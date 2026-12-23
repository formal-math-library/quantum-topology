import Canon.Soergel.TriplyGraded
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.FullTwistTwo
import Canon.Topology.Knot.TriplyGraded.PoincareSeries

/-!
# Tests for the triply graded homology as a triply graded module

The family is the triply graded homology `Soergel.HHH` with its three degrees in the order
`Q`, `A`, `T`. The tests compute it for the ground ring (no strands), for the polynomial ring in
one variable (the unknot, with Poincaré series `(1 + a) / (1 - q)`), for the polynomial ring in
`n` variables (the unlink), for the Rouquier complexes of the two crossings on two strands and for
the full twist on two strands, whose closure is the Hopf link. Further tests: the part of
Hochschild degree zero is the homology of the complex of invariant elements; a contractible
complex has no homology although its terms have Hochschild cohomology; homotopy equivalent
complexes have isomorphic homology; grading shifts move the index; there is nothing in negative
Hochschild degrees nor above the number of variables; and the family of the unknot, put into the
Poincaré series of `Canon.Topology.Knot.TriplyGraded.PoincareSeries`, gives the coefficients of
`(1 + a) / (1 - q)`.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### The link with `Soergel.HHH` -/

/-- The member of the family at the triple `(i, j, l)` is the triply graded homology `Soergel.HHH`
in internal degree `i`, Hochschild degree `j` and homological degree `l`. -/
theorem triplyGradedHomology_eq_HHH (C : BimoduleComplex k n) (i j l : ℤ) :
    triplyGradedHomology C (i, j, l) = HHH C i j l :=
  rfl

/-! ### The polynomial rings: no strands, the unknot, the unlink -/

/-- The ranks for the polynomial ring in `n` variables, the identity braid on `n` strands, whose
closure is the unlink of `n` components: the homology is concentrated in homological degree zero,
and in the tridegree `Q^i A^j` its rank is `C(n, j)` times the number of monomials of degree
`(i + 2 j) / 2` in `n` variables; it vanishes when `i` is odd. This is the expansion of
`((1 + a) / (1 - q)) ^ n` in the variables `q = Q²`, `a = A Q⁻²`. -/
theorem finrank_triplyGradedHomology_regular (k : Type) [CommRing k] [Nontrivial k] (n : ℕ)
    (i j l : ℤ) :
    Module.finrank k (triplyGradedHomology (regular k n) (i, j, l)) =
      if l = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i then
        n.choose j.toNat * Nat.multichoose n ((i + 2 * j) / 2).toNat
      else 0 :=
  HHH.finrank_regular_eq k n i j l

/-- No strands: the polynomial ring in no variables is the ring of coefficients, and its triply
graded homology is that ring in the tridegree `(0, 0, 0)` and zero elsewhere. -/
theorem finrank_triplyGradedHomology_regular_zero (k : Type) [CommRing k] [Nontrivial k]
    (i j l : ℤ) :
    Module.finrank k (triplyGradedHomology (regular k 0) (i, j, l)) =
      if i = 0 ∧ j = 0 ∧ l = 0 then 1 else 0 := by
  rw [finrank_triplyGradedHomology_regular]
  by_cases h : l = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i
  · obtain ⟨hl, hj, hi, c, hc⟩ := h
    rw [if_pos ⟨hl, hj, hi, c, hc⟩]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_pos ⟨rfl, rfl, hl⟩]
        norm_num [Nat.multichoose]
      · rw [if_neg (fun h => hi0 h.1)]
        have hpos : 0 < ((i + 2 * 0) / 2).toNat := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.multichoose_zero_succ, mul_zero]
    · rw [if_neg (fun h => hj0 h.2.1)]
      have hpos : 0 < j.toNat := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm, Nat.choose_zero_succ, zero_mul]
  · rw [if_neg h, if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    exact h ⟨rfl, le_refl _, le_refl _, 0, rfl⟩

/-- One strand, the unknot: rank one in the tridegrees `Q^(2 d)` and `Q^(2 d - 2) A` for
`d ≥ 0`, and zero in every other tridegree; the Poincaré series is `(1 + a) / (1 - q)`. In
particular the class of Hochschild degree one of lowest degree sits in `Q`-degree `-2`, and there
is nothing in odd `Q`-degree nor outside `T`-degree zero. -/
theorem finrank_triplyGradedHomology_regular_one (k : Type) [CommRing k] [Nontrivial k]
    (i j l : ℤ) :
    Module.finrank k (triplyGradedHomology (regular k 1) (i, j, l)) =
      if l = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 * j ∧ Even i then 1 else 0 := by
  rw [finrank_triplyGradedHomology_regular]
  by_cases h : l = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i
  · obtain ⟨hl, hj, hi, hev⟩ := h
    rw [if_pos ⟨hl, hj, hi, hev⟩, Nat.multichoose_one, mul_one]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos ⟨hl, Or.inl rfl, hi, hev⟩]
      rfl
    · by_cases hj1 : j = 1
      · subst hj1
        rw [if_pos ⟨hl, Or.inr rfl, hi, hev⟩]
        rfl
      · rw [if_neg (fun h => h.2.1.elim hj0 hj1)]
        exact Nat.choose_eq_zero_of_lt (by omega)
  · rw [if_neg h, if_neg]
    rintro ⟨hl, hj, hi, hev⟩
    exact h ⟨hl, by omega, hi, hev⟩

/-- Values for the unknot over the rationals: the classes `1`, `Q²`, `Q⁻² A` and `A`, and the
tridegrees `Q`, `A²`, `Q⁻² T` and `Q² A⁻¹`, which are empty. -/
theorem finrank_triplyGradedHomology_unknot_values :
    Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (0, 0, 0)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (2, 0, 0)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (-2, 1, 0)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (0, 1, 0)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (1, 0, 0)) = 0 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (0, 2, 0)) = 0 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (-2, 0, 1)) = 0 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (2, -1, 0)) = 0 := by
  simp only [finrank_triplyGradedHomology_regular_one]
  decide

/-- Values for the unlink of two components over the rationals: the coefficients `2` of `q`, `2`
of `a`, `1` of `a²` and `4` of `a q` in `((1 + a) / (1 - q))²`. -/
theorem finrank_triplyGradedHomology_unlink_two_values :
    Module.finrank ℚ (triplyGradedHomology (regular ℚ 2) (2, 0, 0)) = 2 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 2) (-2, 1, 0)) = 2 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 2) (-4, 2, 0)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology (regular ℚ 2) (0, 1, 0)) = 4 := by
  simp only [finrank_triplyGradedHomology_regular]
  norm_num [Nat.multichoose, Int.even_iff, Int.toNat]

/-! ### Hochschild degree zero, the differential, homotopy equivalences and shifts -/

/-- In Hochschild degree zero the homology consists of the bimodule maps from the polynomial ring
into the complex, that is of the elements on which the left and the right action of each variable
agree: the member at `(i, 0, l)` is the homology at position `l` of the complex of these invariant
elements of internal degree `i`. -/
theorem triplyGradedHomology_zero_equiv_homology_invariants (C : BimoduleComplex k n)
    (i l : ℤ) :
    Nonempty (triplyGradedHomology C (i, 0, l) ≃ₗ[k]
      (↥((C.piece i l ⊓ ⨅ v, LinearMap.ker (C.xl v - C.xr v)) ⊓ LinearMap.ker C.d) ⧸
        ((C.piece i (l - 1) ⊓ ⨅ v, LinearMap.ker (C.xl v - C.xr v)).map C.d).submoduleOf
          ((C.piece i l ⊓ ⨅ v, LinearMap.ker (C.xl v - C.xr v)) ⊓ LinearMap.ker C.d))) :=
  ⟨HHH.zeroEquiv C i l⟩

/-- The complex `R → R` given by the identity of the polynomial ring is contractible, and its
triply graded homology vanishes in every tridegree. -/
theorem triplyGradedHomology_identityCone_subsingleton (k : Type) [CommRing k] (n : ℕ)
    (d : ℤ × ℤ × ℤ) : Subsingleton (triplyGradedHomology (identityCone k n) d) :=
  HHH.subsingleton_of_contraction (identityConeHomotopy k n) (isHom_identityConeHomotopy k n)
    (identityCone_d_comp_homotopy k n) d.1 d.2.1 d.2.2

/-- Homotopy equivalent complexes have isomorphic triply graded homology in every tridegree, so
the family is defined on the objects of the homotopy category. -/
theorem triplyGradedHomology_linearEquiv_of_homotopyEquivalent (C C' : BimoduleComplex k n)
    (h : C.HomotopyEquivalent C') (d : ℤ × ℤ × ℤ) :
    Nonempty (triplyGradedHomology C d ≃ₗ[k] triplyGradedHomology C' d) :=
  h.nonempty_linearEquiv_HHH d.1 d.2.1 d.2.2

/-- The shifted complex `Q^a T^b C` has in the tridegree `(i, j, l)` the homology of `C` in the
tridegree `(i - a, j, l - b)`. -/
theorem triplyGradedHomology_shift_linearEquiv (C : BimoduleComplex k n) (a b i j l : ℤ) :
    Nonempty (triplyGradedHomology (C.shift a b) (i, j, l) ≃ₗ[k]
      triplyGradedHomology C (i - a, j, l - b)) :=
  Crossing.HHH_shift_nonempty_linearEquiv C a b i j l

/-- The polynomial ring in one variable placed in homological degree one: its class `1` sits in
the tridegree `T`, and the tridegrees `1` and `A` are empty. -/
theorem finrank_triplyGradedHomology_shift_unknot :
    Module.finrank ℚ (triplyGradedHomology ((regular ℚ 1).shift 0 1) (0, 0, 1)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology ((regular ℚ 1).shift 0 1) (0, 0, 0)) = 0 ∧
      Module.finrank ℚ (triplyGradedHomology ((regular ℚ 1).shift 0 1) (0, 1, 0)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e⟩ := triplyGradedHomology_shift_linearEquiv (regular ℚ 1) 0 1 0 0 1
    rw [e.finrank_eq, finrank_triplyGradedHomology_regular_one]
    decide
  · obtain ⟨e⟩ := triplyGradedHomology_shift_linearEquiv (regular ℚ 1) 0 1 0 0 0
    rw [e.finrank_eq, finrank_triplyGradedHomology_regular_one]
    decide
  · obtain ⟨e⟩ := triplyGradedHomology_shift_linearEquiv (regular ℚ 1) 0 1 0 1 0
    rw [e.finrank_eq, finrank_triplyGradedHomology_regular_one]
    decide

/-- There is no homology in negative Hochschild degree, nor in Hochschild degree larger than the
number of variables. -/
theorem triplyGradedHomology_subsingleton_of_hochschild (C : BimoduleComplex k n) (i l : ℤ)
    {j : ℤ} (hj : j < 0 ∨ (n : ℤ) < j) : Subsingleton (triplyGradedHomology C (i, j, l)) := by
  refine Crossing.HHH_subsingleton_of_cochain C ?_
  rcases hj with hj | hj
  · exact C.hochschildCochain_eq_bot_of_neg i hj l
  · exact C.hochschildCochain_eq_bot_of_gt i hj l

/-! ### Crossings and the full twist on two strands -/

/-- The Rouquier complex `B → R(1)` of the positive crossing on two strands, in the normalisation
of Elias and Hogancamp: its homology is that of the unknot shifted by `Q⁻¹ T`, of rank one in
homological degree one, Hochschild degrees zero and one and the odd internal degrees
`i ≥ -1 - 2 j`, and zero elsewhere. -/
theorem finrank_triplyGradedHomology_rouquierEH_crossing (k : Type) [CommRing k] [Nontrivial k]
    (i j l : ℤ) :
    Module.finrank k (triplyGradedHomology (rouquierEH k 2 [(0, true)]) (i, j, l)) =
      if l = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ i + 1 + 2 * j ∧ Odd i then 1 else 0 :=
  Crossing.finrank_HHH_rouquierEH_crossing k i j l

/-- The Rouquier complex `R(-1) → B` of the negative crossing on two strands: its homology is
that of the unknot shifted by `Q⁻³ A`, of rank one in homological degree zero, Hochschild degrees
one and two and the odd internal degrees `i ≥ -1 - 2 j`, and zero elsewhere. -/
theorem finrank_triplyGradedHomology_rouquierEH_inverse_crossing (k : Type) [CommRing k]
    [Nontrivial k] (i j l : ℤ) :
    Module.finrank k (triplyGradedHomology (rouquierEH k 2 [(0, false)]) (i, j, l)) =
      if l = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ i + 1 + 2 * j ∧ Odd i then 1 else 0 :=
  Crossing.finrank_HHH_rouquierEH_inverse_crossing k i j l

/-- The full twist on two strands, whose closure is the Hopf link: for every braid word `w` of
`σ_1²` the homology over the rationals sits in the homological degrees `0` and `2`. In degree `2`
it has the ranks of `t (1 + a) / (1 - q)` and in degree `0` those of
`q (1 + a)² / (1 - q)² + a (1 + a) / (1 - q)`, in the variables `q = Q²`, `a = A Q⁻²`,
`t = T² Q⁻²`. -/
theorem finrank_triplyGradedHomology_fullTwist_two (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.garside 2 ^ 2) (i j l : ℤ) :
    Module.finrank ℚ (triplyGradedHomology (rouquierEH ℚ 2 w) (i, j, l)) =
      if l = 2 then
        if (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 + 2 * j ∧ Even i then 1 else 0
      else if l = 0 then
        (if 0 ≤ j ∧ 0 ≤ i - 2 + 2 * j ∧ Even i then
          Nat.choose 2 j.toNat * Nat.multichoose 2 ((i - 2 + 2 * j) / 2).toNat else 0) +
          if (j = 1 ∨ j = 2) ∧ 0 ≤ i + 2 * j ∧ Even i then 1 else 0
      else 0 := by
  change Module.finrank ℚ (HHH (rouquierEH ℚ 2 w) i j l) = _
  rw [FullTwistTwo.finrank_HHH_rouquierEH ℚ w hw, Crossing.finrank_HHH_positiveHM,
    Crossing.finrank_HHH_negativeHM, HHH.finrank_regular_eq]
  simp only [true_and, Int.even_add, Int.even_sub]
  have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
  simp only [h2, iff_true]
  by_cases hl2 : l = 2
  · rw [if_pos hl2, if_pos hl2]
  · rw [if_neg hl2, if_neg hl2]
    by_cases hl0 : l = 0
    · rw [if_pos hl0, if_pos hl0]
      simp only [show i - 2 + 2 * j + 2 = i + 2 * j by ring]
    · rw [if_neg hl0, if_neg hl0]

/-- Values for the word `σ_1 σ_1` of the full twist on two strands: the class `T²` of lowest
degree in homological degree two, the class `Q²` of the unlink summand, the two classes in `A`
(one from each summand of homological degree zero), and nothing in odd homological degree. -/
theorem finrank_triplyGradedHomology_hopf_values :
    Module.finrank ℚ (triplyGradedHomology
        (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true)]) (-2, 0, 2)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology
        (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true)]) (2, 0, 0)) = 1 ∧
      Module.finrank ℚ (triplyGradedHomology
        (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true)]) (0, 1, 0)) = 3 ∧
      Module.finrank ℚ (triplyGradedHomology
        (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), (0, true)]) (0, 0, 1)) = 0 := by
  have hw : Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]) =
        Braid.garside 2 ^ 2 := rfl
  simp only [finrank_triplyGradedHomology_fullTwist_two _ hw]
  norm_num [Nat.multichoose, Int.even_iff, Int.toNat]

/-! ### The Poincaré series of the unknot -/

/-- The homology of the unknot is finitely generated in every tridegree. -/
theorem finite_triplyGradedHomology_unknot (d : ℤ × ℤ × ℤ) :
    Module.Finite ℚ (triplyGradedHomology (regular ℚ 1) d) := by
  obtain ⟨i, j, l⟩ := d
  by_cases hl : l = 0
  · subst hl
    have := finite_polyPiece ℚ 1
    exact Module.Finite.equiv (HHH.regularEquiv ℚ 1 i j).symm
  · have : Subsingleton (triplyGradedHomology (regular ℚ 1) (i, j, l)) :=
      HHH.regular_subsingleton ℚ 1 i j hl
    infer_instance

/-- The exponents `(i + 2 j + l, j, l)` of the nonzero members `(i, j, l)` of the homology of the
unknot are bounded below by `(0, 0, 0)`. -/
theorem exists_lowerBound_triplyGradedHomology_unknot :
    ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (triplyGradedHomology (regular ℚ 1) d) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) := by
  refine ⟨(0, 0, 0), ?_⟩
  rintro ⟨i, j, l⟩ hd
  have hfin := finite_triplyGradedHomology_unknot (i, j, l)
  have hpos : 0 < Module.finrank ℚ (triplyGradedHomology (regular ℚ 1) (i, j, l)) :=
    Module.finrank_pos
  rw [finrank_triplyGradedHomology_regular_one] at hpos
  have h : l = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 * j ∧ Even i := by
    by_contra hne
    rw [if_neg hne] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨hl, hj, hi, -⟩ := h
  exact Prod.mk_le_mk.mpr ⟨by dsimp only; omega, Prod.mk_le_mk.mpr ⟨by dsimp only; omega,
    by dsimp only; omega⟩⟩

/-- The family of the unknot, put into the Poincaré series with exponents
`Q^i A^j T^l ↦ q^((i + 2 j + l) / 2) a^j t^(l / 2)`, gives `(1 + a) / (1 - q)`: the coefficients of
`q^e` and of `a q^e` are one, and those of `q^(e + 1/2)`, of `q^e t` and of `a² q^e` vanish. The
index of a coefficient is the triple of the exponents of `q^(1/2)`, `a` and `t^(1/2)`. -/
theorem coeff_poincareSeries_triplyGradedHomology_unknot (e : ℕ) :
    (@TriplyGraded.poincareSeries ℚ _ (triplyGradedHomology (regular ℚ 1)) _ _
        finite_triplyGradedHomology_unknot exists_lowerBound_triplyGradedHomology_unknot).coeff
          (2 * (e : ℤ), 0, 0) = 1 ∧
      (@TriplyGraded.poincareSeries ℚ _ (triplyGradedHomology (regular ℚ 1)) _ _
        finite_triplyGradedHomology_unknot exists_lowerBound_triplyGradedHomology_unknot).coeff
          (2 * (e : ℤ), 1, 0) = 1 ∧
      (@TriplyGraded.poincareSeries ℚ _ (triplyGradedHomology (regular ℚ 1)) _ _
        finite_triplyGradedHomology_unknot exists_lowerBound_triplyGradedHomology_unknot).coeff
          (2 * (e : ℤ) + 1, 0, 0) = 0 ∧
      (@TriplyGraded.poincareSeries ℚ _ (triplyGradedHomology (regular ℚ 1)) _ _
        finite_triplyGradedHomology_unknot exists_lowerBound_triplyGradedHomology_unknot).coeff
          (2 * (e : ℤ), 0, 2) = 0 ∧
      (@TriplyGraded.poincareSeries ℚ _ (triplyGradedHomology (regular ℚ 1)) _ _
        finite_triplyGradedHomology_unknot exists_lowerBound_triplyGradedHomology_unknot).coeff
          (2 * (e : ℤ), 2, 0) = 0 := by
  simp only [TriplyGraded.poincareSeries, finrank_triplyGradedHomology_regular_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos ⟨trivial, Or.inl trivial, by omega, ⟨e, by ring⟩⟩, Nat.cast_one]
  · rw [if_pos ⟨trivial, Or.inr trivial, by omega, ⟨e - 1, by ring⟩⟩, Nat.cast_one]
  · rw [if_neg, Nat.cast_zero]
    rintro ⟨-, -, -, c, hc⟩
    omega
  · rw [if_neg, Nat.cast_zero]
    rintro ⟨h, -⟩
    omega
  · rw [if_neg, Nat.cast_zero]
    rintro ⟨-, h, -⟩
    omega

end Soergel
