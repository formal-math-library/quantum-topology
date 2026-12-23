/-
Tests of the ratio of the square lengths of the long and the short roots.
-/
import Canon.RootSystem.LacingNumber
import Canon.Lemmas.RootSystem.RootLengthRatio
import Canon.RootSystem.Highest.Sanity

/-!
# Tests of `Canon.RootSystem.LacingNumber`

The ratio of the root lengths is `1`, `1`, `2`, `3` for the Cartan data `typeA 1`, `typeA 2`,
`typeB2` and `typeG2` of `Canon.Lemmas.QuantumGroup.CartanExamples`, and `2` for `B₃` and `C₃`.
It is tested against the Cartan matrices of Mathlib: every Cartan datum on `CartanMatrix.A n`,
`D n`, `E₆`, `E₇`, `E₈` has the ratio `1`, on `B n`, `C n`, `F₄` it is `2` and on `G₂` it is `3`,
whatever the symmetrizers.

In general the ratio of an indecomposable datum is the quotient of its greatest by its least
symmetrizer, it is the same for two data with the same Cartan matrix, and it is the greatest `m`
with `m (γ, γ) ≤ (β, β)` for two roots `β`, `γ`.  When the least symmetrizer is `1`, the short
roots have square length `2` and the long ones twice the ratio; the roots of a datum with
symmetric Cartan matrix have one length, and those of a datum on `B n`, `C n`, `F₄`, `G₂` have
exactly two, the greater being the ratio times the smaller.

A decomposable datum has the value `0`: the data `Witness.typeA1A1` and
`Witness.typeA1A1Unequal` have the same Cartan matrix, and the quotients of their extreme square
lengths are `1` and `2`.  Outside finite type the value is that of the real roots: `1` for the
affine type `A₁⁽¹⁾`, `4` for the twisted affine type `A₂⁽²⁾`, and `1`, the quotient `3 / 2`
rounded down, for a hyperbolic datum of rank two.
-/

namespace QuantumGroup

namespace CartanDatum

/-! ### Values -/

/-- The ratio of the root lengths of type `A₁` is `1`. -/
theorem rootLengthRatio_typeA1 : (typeA 1).rootLengthRatio = 1 :=
  typeA1_rootLengthRatio

/-- The ratio of the root lengths of type `A₂` is `1`. -/
theorem rootLengthRatio_typeA2 : (typeA 2).rootLengthRatio = 1 :=
  typeA2_rootLengthRatio

/-- The ratio of the root lengths of type `B₂` is `2`. -/
theorem rootLengthRatio_typeB2 : typeB2.rootLengthRatio = 2 :=
  typeB2_rootLengthRatio

/-- The ratio of the root lengths of type `G₂` is `3`. -/
theorem rootLengthRatio_typeG2 : typeG2.rootLengthRatio = 3 :=
  typeG2_rootLengthRatio

/-- Type `B₂`: the square length of the highest root is the ratio times that of the highest
short root, and the symmetrizers are `1` and the ratio. -/
theorem rootNorm_highestRoot_typeB2_eq_rootLengthRatio_mul :
    typeB2.rootNorm typeB2.highestRoot =
        typeB2.rootLengthRatio * typeB2.rootNorm typeB2.highestShortRoot ∧
      typeB2.d 0 = 1 ∧ typeB2.d 1 = typeB2.rootLengthRatio := by
  rw [typeB2_highestRoot, typeB2_highestShortRoot, typeB2_rootLengthRatio]
  decide

/-- Type `G₂`: the square length of the highest root is the ratio times that of the highest
short root, and the symmetrizers are `1` and the ratio. -/
theorem rootNorm_highestRoot_typeG2_eq_rootLengthRatio_mul :
    typeG2.rootNorm typeG2.highestRoot =
        typeG2.rootLengthRatio * typeG2.rootNorm typeG2.highestShortRoot ∧
      typeG2.d 0 = 1 ∧ typeG2.d 1 = typeG2.rootLengthRatio := by
  rw [typeG2_highestRoot, typeG2_highestShortRoot, typeG2_rootLengthRatio]
  decide

/-- The ratio of the root lengths of the types `B₃` and `C₃` is `2`, and so is that of type `B₂`
with the other numbering of the simple roots. -/
theorem rootLengthRatio_typeB3_typeC3 :
    Witness.typeB3.rootLengthRatio = 2 ∧ Witness.typeC3.rootLengthRatio = 2 ∧
      Witness.typeB2.rootLengthRatio = 2 :=
  ⟨rootLengthRatio_of_cartan_eq_C (n := 1) (by decide),
    rootLengthRatio_of_cartan_eq_B (n := 1) (by decide),
    rootLengthRatio_of_cartan_eq_C (n := 0) (by decide)⟩

/-! ### The ratio in general -/

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The ratio of the root lengths of an indecomposable Cartan datum is the quotient, rounded down,
of its greatest symmetrizer by its least one: the square lengths of the roots are the numbers `2 * d
i`. -/
theorem rootLengthRatio_eq_div_of_isIndecomposable (hC : C.IsIndecomposable) {i₀ j₀ : I}
    (hmax : ∀ i, C.d i ≤ C.d i₀) (hmin : ∀ i, C.d j₀ ≤ C.d i) :
    C.rootLengthRatio = C.d i₀ / C.d j₀ :=
  hC.rootLengthRatio_eq_div hmax hmin

/-- A Cartan datum that is not indecomposable has the ratio `0`. -/
theorem rootLengthRatio_eq_zero_of_not_isIndecomposable (hC : ¬ C.IsIndecomposable) :
    C.rootLengthRatio = 0 :=
  rootLengthRatio_of_not_isIndecomposable hC

/-- The ratio of the root lengths of an indecomposable datum is at least `1`. -/
theorem one_le_rootLengthRatio_of_isIndecomposable (hC : C.IsIndecomposable) :
    1 ≤ C.rootLengthRatio :=
  hC.rootLengthRatio_pos

/-- The ratio of the root lengths depends on the Cartan matrix alone: two Cartan data with the same
Cartan matrix have the same ratio, whatever their symmetrizers. -/
theorem rootLengthRatio_eq_of_cartan_eq_cartan {C' : CartanDatum I} (h : C'.cartan = C.cartan) :
    C'.rootLengthRatio = C.rootLengthRatio :=
  rootLengthRatio_eq_of_cartan_eq h

/-- The ratio of the root lengths of an indecomposable datum is the greatest natural number `m` such
that `m (γ, γ) ≤ (β, β)` for some roots `β` and `γ`. -/
theorem isGreatest_rootLengthRatio (hC : C.IsIndecomposable) :
    IsGreatest {m : ℕ | ∃ β ∈ C.roots, ∃ γ ∈ C.roots, m * C.rootNorm γ ≤ C.rootNorm β}
      C.rootLengthRatio := by
  refine ⟨hC.exists_rootLengthRatio_mul_rootNorm_le, ?_⟩
  rintro m ⟨β, hβ, γ, hγ, hm⟩
  have h1 := hC.rootNorm_lt_succ_rootLengthRatio_mul hβ hγ
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
  have hpos : (0 : ℤ) < C.rootNorm γ := by
    rw [hj]
    have := C.d_pos j
    omega
  have h2 : (m : ℤ) * C.rootNorm γ < (C.rootLengthRatio + 1) * C.rootNorm γ := lt_of_le_of_lt hm h1
  have h3 : (m : ℤ) < C.rootLengthRatio + 1 := lt_of_mul_lt_mul_right h2 hpos.le
  omega

/-- If all symmetrizers of an indecomposable datum are `1`, its ratio of root lengths is `1`. -/
theorem rootLengthRatio_of_isSymmetric [Nonempty I] (hC : C.IsIndecomposable)
    (h : C.IsSymmetric) : C.rootLengthRatio = 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [hC.rootLengthRatio_eq_div (i₀ := i) (j₀ := i) (fun j => by rw [h j, h i])
    (fun j => by rw [h j, h i]), h i]

/-- The normalisation of the source: if some symmetrizer of an indecomposable datum is `1`, the
short roots have square length `2` and the long roots have square length twice the ratio. -/
theorem isLeast_isGreatest_rootNorm_roots_of_d_eq_one (hC : C.IsIndecomposable) {j₀ : I}
    (h1 : C.d j₀ = 1) :
    IsLeast (C.rootNorm '' C.roots) 2 ∧
      IsGreatest (C.rootNorm '' C.roots) (2 * C.rootLengthRatio) := by
  have hmin : ∀ i, C.d j₀ ≤ C.d i := fun i => by rw [h1]; exact C.d_pos i
  have := hC.1
  obtain ⟨i₀, hmax⟩ := Finite.exists_max C.d
  have hD : C.rootLengthRatio = C.d i₀ := by
    rw [hC.rootLengthRatio_eq_div hmax hmin, h1, Nat.div_one]
  refine ⟨?_, ?_⟩
  · simpa [h1] using C.isLeast_rootNorm_roots hmin
  · rw [hD]
    exact C.isGreatest_rootNorm_roots hmax

/-- If some symmetrizer of an indecomposable datum is `1`, the greatest symmetrizer is the ratio: `d
i = 1` on the short simple roots and `d i = D` on the longest ones. -/
theorem d_eq_rootLengthRatio_of_d_eq_one (hC : C.IsIndecomposable) {i₀ j₀ : I}
    (hmax : ∀ i, C.d i ≤ C.d i₀) (h1 : C.d j₀ = 1) : C.d i₀ = C.rootLengthRatio := by
  rw [hC.rootLengthRatio_eq_div hmax (fun i => by rw [h1]; exact C.d_pos i), h1, Nat.div_one]

/-- On an indecomposable datum whose Cartan matrix is symmetric all roots have the same square
length. -/
theorem rootNorm_eq_rootNorm_of_cartan_isSymm (hC : C.IsIndecomposable) (h : C.cartan.IsSymm)
    {β γ : I → ℤ} (hβ : β ∈ C.roots) (hγ : γ ∈ C.roots) : C.rootNorm β = C.rootNorm γ := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
  rw [hi, hj, hC.d_eq_of_isSymm h i j]

end General

/-! ### The table

Mathlib's Cartan matrices follow Bourbaki, `A i j = ⟨α_i, α_j^∨⟩`, while a Cartan datum has
`a i j = ⟨α_j, α_i^∨⟩`; a datum on `CartanMatrix.B n` is of type `C_n` and one on
`CartanMatrix.C n` of type `B_n`.  Both have the ratio `2`. -/

/-- Type `A_n`, `n ≥ 1`: the ratio is `1`. -/
theorem rootLengthRatio_cartanMatrix_A {n : ℕ} (C : CartanDatum (Fin (n + 1)))
    (h : C.cartan = CartanMatrix.A (n + 1)) : C.rootLengthRatio = 1 :=
  rootLengthRatio_of_cartan_eq_A h

/-- The ratio of the root lengths of a datum on `CartanMatrix.B n`, `n ≥ 2`, is `2`. -/
theorem rootLengthRatio_cartanMatrix_B {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = CartanMatrix.B (n + 2)) : C.rootLengthRatio = 2 :=
  rootLengthRatio_of_cartan_eq_B h

/-- The ratio of the root lengths of a datum on `CartanMatrix.C n`, `n ≥ 2`, is `2`. -/
theorem rootLengthRatio_cartanMatrix_C {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = CartanMatrix.C (n + 2)) : C.rootLengthRatio = 2 :=
  rootLengthRatio_of_cartan_eq_C h

/-- Type `D_n`, `n ≥ 3`: the ratio is `1`. -/
theorem rootLengthRatio_cartanMatrix_D {n : ℕ} (C : CartanDatum (Fin (n + 3)))
    (h : C.cartan = CartanMatrix.D (n + 3)) : C.rootLengthRatio = 1 :=
  rootLengthRatio_of_cartan_eq_D h

/-- Type `E₆`: the ratio is `1`. -/
theorem rootLengthRatio_cartanMatrix_E₆ (C : CartanDatum (Fin 6)) (h : C.cartan = CartanMatrix.E₆) :
    C.rootLengthRatio = 1 :=
  rootLengthRatio_of_cartan_eq_E₆ h

/-- Type `E₇`: the ratio is `1`. -/
theorem rootLengthRatio_cartanMatrix_E₇ (C : CartanDatum (Fin 7)) (h : C.cartan = CartanMatrix.E₇) :
    C.rootLengthRatio = 1 :=
  rootLengthRatio_of_cartan_eq_E₇ h

/-- Type `E₈`: the ratio is `1`. -/
theorem rootLengthRatio_cartanMatrix_E₈ (C : CartanDatum (Fin 8)) (h : C.cartan = CartanMatrix.E₈) :
    C.rootLengthRatio = 1 :=
  rootLengthRatio_of_cartan_eq_E₈ h

/-- Type `F₄`: the ratio is `2`. -/
theorem rootLengthRatio_cartanMatrix_F₄ (C : CartanDatum (Fin 4)) (h : C.cartan = CartanMatrix.F₄) :
    C.rootLengthRatio = 2 :=
  rootLengthRatio_of_cartan_eq_F₄ h

/-- Type `G₂`: the ratio is `3`. -/
theorem rootLengthRatio_cartanMatrix_G₂ (C : CartanDatum (Fin 2)) (h : C.cartan = CartanMatrix.G₂) :
    C.rootLengthRatio = 3 :=
  rootLengthRatio_of_cartan_eq_G₂ h

/-- Type `F₄` with the least symmetrizers `(1, 1, 2, 2)`: the first two simple roots are short,
of square length `2`, the last two are long, of square length `4`, which is the ratio
times `2`. -/
theorem rootNorm_single_cartanMatrix_F₄_eq_rootLengthRatio_mul (C : CartanDatum (Fin 4))
    (h : C.cartan = CartanMatrix.F₄) (hd : C.d 0 = 1) :
    C.rootNorm (Pi.single 0 1) = 2 ∧ C.rootNorm (Pi.single 1 1) = 2 ∧
      C.rootNorm (Pi.single 2 1) = 2 * C.rootLengthRatio ∧
      C.rootNorm (Pi.single 3 1) = 2 * C.rootLengthRatio := by
  have hind := isIndecomposable_of_cartan_eq_F₄ h
  have key : ∀ i j, C.d i * ![1, 1, 2, 2] j = C.d j * ![1, 1, 2, 2] i :=
    hind.d_mul_eq ![1, 1, 2, 2] (by rw [h]; decide)
  have h1 := key 1 0
  have h2 := key 2 0
  have h3 := key 3 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hd] at h1 h2 h3
  rw [rootLengthRatio_of_cartan_eq_F₄ h, rootNorm_single, rootNorm_single, rootNorm_single,
    rootNorm_single, hd]
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> push_cast <;> omega

/-! ### The two root lengths

For the Cartan matrices that are not symmetric the roots have two square lengths, and the ratio
is their quotient: the long roots are exactly `D` times as long as the short ones. -/

/-- A datum on `CartanMatrix.B n`, `n ≥ 2`, has two root lengths: every root has the square
length of the first simple root or the ratio times it, as the last simple root has. -/
theorem rootNorm_cartanMatrix_B {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = CartanMatrix.B (n + 2)) :
    (∀ β ∈ C.roots, C.rootNorm β = 2 * C.d 0 ∨ C.rootNorm β = C.rootLengthRatio * (2 * C.d 0)) ∧
      C.rootNorm (Pi.single 0 1) = 2 * C.d 0 ∧
      C.rootNorm (Pi.single (Fin.last (n + 1)) 1) = C.rootLengthRatio * (2 * C.d 0) := by
  rw [rootLengthRatio_of_cartan_eq_B h]
  refine ⟨fun β hβ => ?_, C.rootNorm_single 0, ?_⟩
  · obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
    rw [hi, d_eq_of_cartan_eq_B h i]
    split_ifs
    · right; push_cast; ring
    · left; rfl
  · rw [C.rootNorm_single, d_eq_of_cartan_eq_B h, if_pos (by simp)]
    push_cast; ring

/-- A datum on `CartanMatrix.C n`, `n ≥ 2`, has two root lengths: every root has the square
length of the last simple root or the ratio times it, as the first simple root has. -/
theorem rootNorm_cartanMatrix_C {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = CartanMatrix.C (n + 2)) :
    (∀ β ∈ C.roots, C.rootNorm β = 2 * C.d (Fin.last (n + 1)) ∨
        C.rootNorm β = C.rootLengthRatio * (2 * C.d (Fin.last (n + 1)))) ∧
      C.rootNorm (Pi.single (Fin.last (n + 1)) 1) = 2 * C.d (Fin.last (n + 1)) ∧
      C.rootNorm (Pi.single 0 1) = C.rootLengthRatio * (2 * C.d (Fin.last (n + 1))) := by
  rw [rootLengthRatio_of_cartan_eq_C h]
  refine ⟨fun β hβ => ?_, C.rootNorm_single _, ?_⟩
  · obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
    rw [hi, d_eq_of_cartan_eq_C h i]
    split_ifs
    · left; rfl
    · right; push_cast; ring
  · rw [C.rootNorm_single, d_eq_of_cartan_eq_C h, if_neg (by simp)]
    push_cast; ring

/-- Type `F₄` has two root lengths: every root has the square length of the first simple root or
the ratio times it, as the third simple root has. -/
theorem rootNorm_cartanMatrix_F₄ (C : CartanDatum (Fin 4)) (h : C.cartan = CartanMatrix.F₄) :
    (∀ β ∈ C.roots, C.rootNorm β = 2 * C.d 0 ∨ C.rootNorm β = C.rootLengthRatio * (2 * C.d 0)) ∧
      C.rootNorm (Pi.single 0 1) = 2 * C.d 0 ∧
      C.rootNorm (Pi.single 2 1) = C.rootLengthRatio * (2 * C.d 0) := by
  obtain ⟨h1, h2, h3⟩ := d_eq_of_cartan_eq_F₄ h
  rw [rootLengthRatio_of_cartan_eq_F₄ h]
  refine ⟨fun β hβ => ?_, C.rootNorm_single 0, ?_⟩
  · obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
    rw [hi]
    fin_cases i
    · left; rfl
    · left; simp only [Fin.mk_one, h1]
    · right; simp only [Fin.reduceFinMk, h2]; push_cast; ring
    · right; simp only [Fin.reduceFinMk, h3]; push_cast; ring
  · rw [C.rootNorm_single, h2]
    push_cast; ring

/-- Type `G₂` has two root lengths: every root has the square length of the first simple root or
the ratio times it, as the second simple root has. -/
theorem rootNorm_cartanMatrix_G₂ (C : CartanDatum (Fin 2)) (h : C.cartan = CartanMatrix.G₂) :
    (∀ β ∈ C.roots, C.rootNorm β = 2 * C.d 0 ∨ C.rootNorm β = C.rootLengthRatio * (2 * C.d 0)) ∧
      C.rootNorm (Pi.single 0 1) = 2 * C.d 0 ∧
      C.rootNorm (Pi.single 1 1) = C.rootLengthRatio * (2 * C.d 0) := by
  have h1 := d_eq_of_cartan_eq_G₂ h
  rw [rootLengthRatio_of_cartan_eq_G₂ h]
  refine ⟨fun β hβ => ?_, C.rootNorm_single 0, ?_⟩
  · obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
    rw [hi]
    fin_cases i
    · left; rfl
    · right; simp only [Fin.mk_one, h1]; push_cast; ring
  · rw [C.rootNorm_single, h1]
    push_cast; ring

/-! ### Data that are not indecomposable, or not of finite type -/

/-- The two data of type `A₁ × A₁` have the same Cartan matrix, and neither is indecomposable;
the quotient of the greatest by the least square length of a root is `1` for the first and `2`
for the second, as the two components have no common scale.  Both have the ratio `0`. -/
theorem rootLengthRatio_typeA1A1Unequal :
    Witness.typeA1A1Unequal.cartan = Witness.typeA1A1.cartan ∧
      (sSup (Witness.typeA1A1.rootNorm '' Witness.typeA1A1.roots) /
        sInf (Witness.typeA1A1.rootNorm '' Witness.typeA1A1.roots)).toNat = 1 ∧
      (sSup (Witness.typeA1A1Unequal.rootNorm '' Witness.typeA1A1Unequal.roots) /
        sInf (Witness.typeA1A1Unequal.rootNorm '' Witness.typeA1A1Unequal.roots)).toNat = 2 ∧
      Witness.typeA1A1.rootLengthRatio = 0 ∧ Witness.typeA1A1Unequal.rootLengthRatio = 0 := by
  have hnot := not_isIndecomposable_typeA1A1
  refine ⟨rfl, ?_, ?_, rootLengthRatio_of_not_isIndecomposable hnot, ?_⟩
  · rw [Witness.typeA1A1.sSup_div_sInf_rootNorm_roots (i₀ := 0) (j₀ := 0) (by decide)
      (by decide)]
    rfl
  · rw [Witness.typeA1A1Unequal.sSup_div_sInf_rootNorm_roots (i₀ := 1) (j₀ := 0) (by decide)
      (by decide)]
    rfl
  · rw [rootLengthRatio_eq_of_cartan_eq (C := Witness.typeA1A1) (C' := Witness.typeA1A1Unequal) rfl]
    exact rootLengthRatio_of_not_isIndecomposable hnot

/-- The affine type `A₁⁽¹⁾`, which is indecomposable and not of finite type: all real roots have
the same square length, and the ratio is `1`. -/
theorem rootLengthRatio_typeAffineA1 : Witness.typeAffineA1.rootLengthRatio = 1 :=
  (isIndecomposable_of_exists_lt (n := 1) fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | decide).rootLengthRatio_eq_div
      (i₀ := 0) (j₀ := 0) (by decide) (by decide)

/-- The twisted affine type `A₂⁽²⁾`: the real roots have the square lengths `2` and `8`, and
the ratio is `4`. -/
theorem rootLengthRatio_typeTwistedA2 : Witness.typeTwistedA2.rootLengthRatio = 4 :=
  (isIndecomposable_of_exists_lt (n := 1) fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | decide).rootLengthRatio_eq_div
      (i₀ := 1) (j₀ := 0) (by decide) (by decide)

/-- Rounding down: in the hyperbolic datum with symmetrizers `2` and `3` the real roots have
the square lengths `4` and `6`, and the ratio is `1`. -/
theorem rootLengthRatio_typeHyperbolic : Witness.typeHyperbolic.rootLengthRatio = 1 :=
  (isIndecomposable_of_exists_lt (n := 1) fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | decide).rootLengthRatio_eq_div
      (i₀ := 1) (j₀ := 0) (by decide) (by decide)

/-! ### The number `CartanDatum.lacingNumber`

The number `CartanDatum.lacingNumber` of `Canon.RootSystem.Highest` is the same number: the
ratio of the root lengths on indecomposable data, and `0` on the others. -/

/-- The ratio of the root lengths of a Cartan datum is its number `CartanDatum.lacingNumber`. -/
theorem rootLengthRatio_eq_lacingNumber {I : Type*} [Fintype I] (C : CartanDatum I) :
    C.rootLengthRatio = C.lacingNumber :=
  rfl

end CartanDatum

end QuantumGroup
