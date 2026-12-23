import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import Canon.QuantumGroup.RootDatum

/-!
# Tests for Cartan data and root data

* Cartan data: the examples of types `A`, `B₂`, `G₂`, `F₄` and affine `A₁`, the Cartan matrices of
  Mathlib's root systems, matrices that carry no Cartan datum, the equivalence with Lusztig's
  symmetric pairings, and the extent to which the Cartan matrix determines the symmetrizers: they
  are unique up to a common factor on a connected Dynkin diagram, so that relatively prime
  symmetrizers are unique.
* Symmetric Cartan data: symmetric means `i · i = 2`, which is more than a symmetric Cartan
  matrix.
* Root data: explicit root data of `𝔰𝔩₂` and of type `B₂`, the pairing of the simple roots,
  groups that carry no root datum, and the passage to and from root data in Lusztig's sense.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-! ### Examples of Cartan data -/

/-- The Cartan datum of type `A_n`, on Mathlib's `CartanMatrix.A n`, with all symmetrizers
`1`. -/
def aType (n : ℕ) : CartanDatum (Fin n) where
  cartan := CartanMatrix.A n
  d _ := 1
  cartan_diag i := congrFun (CartanMatrix.A_diag n) i
  cartan_nonpos := CartanMatrix.A_apply_le_zero_of_ne n
  d_pos _ := Nat.one_pos
  symm i j := by rw [(CartanMatrix.A_isSymm n).apply i j]

/-- The Cartan datum of rank two on Mathlib's `CartanMatrix.B 2`, of rows `(2, -2)` and
`(-1, 2)`, with symmetrizers `(1, 2)`. -/
def b2 : CartanDatum (Fin 2) where
  cartan := CartanMatrix.B 2
  d := ![1, 2]
  cartan_diag := CartanMatrix.B_diag 2
  cartan_nonpos := CartanMatrix.B_off_diag_nonpos 2
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of rank two on Mathlib's `CartanMatrix.G₂`, of rows `(2, -3)` and
`(-1, 2)`, with symmetrizers `(1, 3)`. -/
def g2 : CartanDatum (Fin 2) where
  cartan := CartanMatrix.G₂
  d := ![1, 3]
  cartan_diag := CartanMatrix.G₂_diag
  cartan_nonpos := CartanMatrix.G₂_off_diag_nonpos
  d_pos := by decide
  symm := by decide

/-- The affine Cartan datum `A₁⁽¹⁾`, of rows `(2, -2)` and `(-2, 2)`, with symmetrizers `1`. -/
def affA1 : CartanDatum (Fin 2) where
  cartan := !![2, -2; -2, 2]
  d _ := 1
  cartan_diag := by decide
  cartan_nonpos := by simp [Fin.forall_fin_two]
  d_pos _ := Nat.one_pos
  symm := by decide

/-- The Cartan datum of type `F₄`, on Mathlib's `CartanMatrix.F₄`, with symmetrizers
`(1, 1, 2, 2)`. -/
def f4 : CartanDatum (Fin 4) where
  cartan := CartanMatrix.F₄
  d := ![1, 1, 2, 2]
  cartan_diag := CartanMatrix.F₄_diag
  cartan_nonpos := CartanMatrix.F₄_off_diag_nonpos
  d_pos := by decide
  symm := by decide

-- inhabitant: CartanDatum f4

/-- The Cartan matrix of `aType n` is Mathlib's Cartan matrix of type `A`. -/
theorem aType_cartan (n : ℕ) : (aType n).cartan = CartanMatrix.A n :=
  rfl

/-- In type `A₂` the Cartan matrix has rows `(2, -1)` and `(-1, 2)` and both symmetrizers are
`1`. -/
theorem aType_two_values :
    (aType 2).cartan = !![2, -1; -1, 2] ∧ (aType 2).d 0 = 1 ∧ (aType 2).d 1 = 1 :=
  ⟨CartanMatrix.A_two, rfl, rfl⟩

/-- The Cartan matrices of `b2` and `g2` written out: rows `(2, -2)`, `(-1, 2)` in type `B₂` and
rows `(2, -3)`, `(-1, 2)` in type `G₂`. -/
theorem b2_g2_cartan_values :
    b2.cartan = !![2, -2; -1, 2] ∧ g2.cartan = !![2, -3; -1, 2] :=
  ⟨CartanMatrix.B_two, rfl⟩

/-- In type `B₂` the pairing `i · j = d i * a i j` has matrix of rows `(2, -2)` and `(-2, 4)`. -/
theorem b2_pairing :
    b2.pairing 0 0 = 2 ∧ b2.pairing 0 1 = -2 ∧ b2.pairing 1 0 = -2 ∧
      b2.pairing 1 1 = 4 := by
  decide

/-- In type `G₂` the pairing `i · j = d i * a i j` has matrix of rows `(2, -3)` and `(-3, 6)`. -/
theorem g2_pairing :
    g2.pairing 0 0 = 2 ∧ g2.pairing 0 1 = -3 ∧ g2.pairing 1 0 = -3 ∧
      g2.pairing 1 1 = 6 := by
  decide

/-- In type `F₄` the two short simple roots have `i · i = 2` and the two long ones `i · i = 4`,
and the pairing between the middle roots is `-2`. -/
theorem f4_pairing :
    f4.pairing 0 0 = 2 ∧ f4.pairing 1 1 = 2 ∧ f4.pairing 2 2 = 4 ∧ f4.pairing 3 3 = 4 ∧
      f4.pairing 1 2 = -2 ∧ f4.pairing 2 1 = -2 := by
  decide

/-- The Serre exponents `1 - a i j`: `2` in type `A₂`, `3` and `2` in type `B₂`, `4` and `2` in
type `G₂`, and `3` for affine `A₁`. -/
theorem serreExp_values :
    (aType 2).serreExp 0 1 = 2 ∧ b2.serreExp 0 1 = 3 ∧ b2.serreExp 1 0 = 2 ∧
      g2.serreExp 0 1 = 4 ∧ g2.serreExp 1 0 = 2 ∧ affA1.serreExp 0 1 = 3 := by
  decide

/-- The Serre exponent is `1 - a i j`. -/
theorem serreExp_eq {i j : I} (hij : i ≠ j) : (C.serreExp i j : ℤ) = 1 - C.cartan i j := by
  have := C.cartan_nonpos i j hij
  unfold serreExp
  omega

/-- The Cartan matrix of a base of a finite crystallographic root pairing of Mathlib, transposed,
is that of a Cartan datum, whose symmetrizers are the squares of the lengths of the simple roots.
Mathlib writes the pairing of `α i` with the coroot of `α j` in the place `(i, j)`, a Cartan datum
in the place `(j, i)`. -/
theorem exists_cartan_eq_transpose_cartanMatrix {ι R M N : Type*} [Fintype ι] [CommRing R]
    [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base) :
    ∃ C : CartanDatum b.support, C.cartan = b.cartanMatrix.transpose ∧
      ∀ i, (C.d i : ℤ) = (P.posRootForm ℤ).rootLength i := by
  have hd (i : b.support) : 0 < (P.posRootForm ℤ).rootLength i :=
    (P.posRootForm ℤ).rootLength_pos i
  refine ⟨{
    cartan := b.cartanMatrix.transpose
    d := fun i => ((P.posRootForm ℤ).rootLength i).toNat
    cartan_diag := b.cartanMatrix_apply_same
    cartan_nonpos := fun i j hij => b.cartanMatrix_le_zero_of_ne j i hij.symm
    d_pos := fun i => Int.pos_iff_toNat_pos.1 (hd i)
    symm := fun i j => ?_ }, rfl, fun i => Int.toNat_of_nonneg (hd i).le⟩
  rw [Int.toNat_of_nonneg (hd i).le, Int.toNat_of_nonneg (hd j).le]
  exact (mul_comm _ _).trans (((P.posRootForm ℤ).pairingIn_mul_eq_pairingIn_mul_swap
    (i : ι) (j : ι)).trans (mul_comm _ _))

/-! ### Matrices that carry no Cartan datum -/

/-- A matrix with `a 0 1 ≠ 0` and `a 1 0 = 0` is not symmetrizable: it is the Cartan matrix of no
Cartan datum. -/
theorem not_exists_cartan_eq_triangular :
    ¬ ∃ C : CartanDatum (Fin 2), C.cartan = !![2, -1; 0, 2] := by
  rintro ⟨C, hC⟩
  have h := C.symm 0 1
  have hd := C.d_pos 0
  rw [hC] at h
  simp at h
  omega

/-- A generalized Cartan matrix of rank three that is not symmetrizable carries no Cartan
datum: here the symmetrizers would have to satisfy `d 0 = 2 d 1 = 4 d 2 = 8 d 0`. -/
theorem not_exists_cartan_eq_cyclic :
    ¬ ∃ C : CartanDatum (Fin 3), C.cartan = !![2, -1, -2; -2, 2, -1; -1, -2, 2] := by
  rintro ⟨C, hC⟩
  have h01 := C.symm 0 1
  have h12 := C.symm 1 2
  have h20 := C.symm 2 0
  have hd := C.d_pos 0
  rw [hC] at h01 h12 h20
  simp at h01 h12 h20
  omega

/-- A matrix with a positive off-diagonal entry carries no Cartan datum. -/
theorem not_exists_cartan_eq_positive :
    ¬ ∃ C : CartanDatum (Fin 2), C.cartan = !![2, 1; 1, 2] := by
  rintro ⟨C, hC⟩
  have h := C.cartan_nonpos 0 1 (by decide)
  rw [hC] at h
  simp at h

/-- The diagonal of the Cartan matrix is `2`: the identity matrix carries no Cartan datum. -/
theorem not_exists_cartan_eq_one : ¬ ∃ C : CartanDatum (Fin 1), C.cartan = 1 := by
  rintro ⟨C, hC⟩
  have h := C.cartan_diag 0
  rw [hC] at h
  simp at h

/-! ### General properties -/

/-- In a Cartan datum `a i j = 0` if and only if `a j i = 0`. -/
theorem cartan_eq_zero_iff (i j : I) : C.cartan i j = 0 ↔ C.cartan j i = 0 := by
  have h := C.symm i j
  have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have hj : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hj
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hi

/-- The pairing of a Cartan datum is symmetric. -/
theorem pairing_comm (i j : I) : C.pairing i j = C.pairing j i :=
  C.symm i j

/-- `i · i = 2 * d i`. -/
theorem pairing_self (i : I) : C.pairing i i = 2 * C.d i := by
  rw [pairing, C.cartan_diag, mul_comm]

/-- `i · i` is one of `2, 4, 6, …`: it is positive and even. -/
theorem pairing_self_pos_even (i : I) : 0 < C.pairing i i ∧ Even (C.pairing i i) := by
  rw [pairing_self]
  have := C.d_pos i
  exact ⟨by positivity, even_two_mul _⟩

/-- `i · j ≤ 0` for `i ≠ j`. -/
theorem pairing_nonpos {i j : I} (hij : i ≠ j) : C.pairing i j ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i j hij)

/-- The Cartan matrix is recovered from the pairing: `2 (i · j) = (i · i) * a i j`, so that
`-2 (i · j) / (i · i) = -a i j` is a natural number for `i ≠ j`. -/
theorem two_mul_pairing (i j : I) : 2 * C.pairing i j = C.pairing i i * C.cartan i j := by
  rw [pairing_self, pairing]
  ring

/-- The Cartan matrix as a quotient of pairings: `a i j = 2 (i · j) / (i · i)`. -/
theorem cartan_eq_div (i j : I) : C.cartan i j = 2 * C.pairing i j / C.pairing i i := by
  rw [two_mul_pairing, Int.mul_ediv_cancel_left _ (C.pairing_self_pos_even i).1.ne']

/-- Cartan data are the same thing as Lusztig's symmetric pairings: for a symmetric integer
pairing with `i · i` positive and even, `i · j ≤ 0` for `i ≠ j` and `i · i` dividing `2 (i · j)`,
there is exactly one Cartan datum whose pairing it is. -/
theorem existsUnique_pairing_eq (p : I → I → ℤ) (hsymm : ∀ i j, p i j = p j i)
    (hpos : ∀ i, 0 < p i i) (heven : ∀ i, Even (p i i)) (hnonpos : ∀ i j, i ≠ j → p i j ≤ 0)
    (hdvd : ∀ i j, p i i ∣ 2 * p i j) : ∃! C : CartanDatum I, ∀ i j, C.pairing i j = p i j := by
  have hhalf : ∀ i, ((p i i / 2).toNat : ℤ) * 2 = p i i := by
    intro i
    obtain ⟨c, hc⟩ := heven i
    have := hpos i
    omega
  have hquot : ∀ i j, p i i * (2 * p i j / p i i) = 2 * p i j := fun i j =>
    Int.mul_ediv_cancel' (hdvd i j)
  have key : ∀ i j, ((p i i / 2).toNat : ℤ) * (2 * p i j / p i i) = p i j := by
    intro i j
    have h1 := hhalf i
    have h2 := hquot i j
    have : ((p i i / 2).toNat : ℤ) * 2 * (2 * p i j / p i i) = 2 * p i j := by rw [h1, h2]
    linarith
  refine ⟨⟨Matrix.of fun i j => 2 * p i j / p i i, fun i => (p i i / 2).toNat, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro i
    simp only [Matrix.of_apply]
    rw [Int.mul_ediv_assoc 2 (dvd_refl _), Int.ediv_self (hpos i).ne', mul_one]
  · intro i j hij
    simp only [Matrix.of_apply]
    have h1 := hquot i j
    have h2 := hnonpos i j hij
    have h3 := hpos i
    by_contra hcon
    have : 0 < p i i * (2 * p i j / p i i) := mul_pos h3 (not_le.mp hcon)
    omega
  · intro i
    have := hhalf i
    have := hpos i
    omega
  · intro i j
    simp only [Matrix.of_apply]
    rw [key i j, key j i, hsymm i j]
  · intro i j
    simp only [pairing, Matrix.of_apply]
    exact key i j
  · intro C hC
    have hd : ∀ i, C.d i = (p i i / 2).toNat := by
      intro i
      have := hC i i
      rw [pairing_self] at this
      omega
    obtain ⟨a, d, h1, h2, h3, h4⟩ := C
    simp only [mk.injEq]
    refine ⟨?_, funext hd⟩
    ext i j
    simp only [Matrix.of_apply]
    rw [← hC i j, ← hC i i]
    exact cartan_eq_div ⟨a, d, h1, h2, h3, h4⟩ i j

/-- The Cartan matrix of type `A₂` determines the symmetrizers up to a common factor: they are
equal. -/
theorem d_eq_of_cartan_eq_A_two (C : CartanDatum (Fin 2)) (hC : C.cartan = CartanMatrix.A 2) :
    C.d 0 = C.d 1 := by
  have h := C.symm 0 1
  rw [hC, CartanMatrix.A_two] at h
  simp at h
  omega

/-- For the Cartan matrix of rows `(2, -2)` and `(-1, 2)` the second symmetrizer is twice the
first. -/
theorem d_eq_of_cartan_eq_B_two (C : CartanDatum (Fin 2)) (hC : C.cartan = CartanMatrix.B 2) :
    C.d 1 = 2 * C.d 0 := by
  have h := C.symm 0 1
  rw [hC, CartanMatrix.B_two] at h
  simp at h
  omega

/-- The symmetrizers are not unique: multiplying all of them by a positive integer gives another
Cartan datum with the same Cartan matrix. -/
theorem exists_d_eq_mul (n : ℕ) (hn : 0 < n) :
    ∃ C' : CartanDatum I, C'.cartan = C.cartan ∧ ∀ i, C'.d i = n * C.d i :=
  ⟨⟨C.cartan, fun i => n * C.d i, C.cartan_diag, C.cartan_nonpos,
    fun i => Nat.mul_pos hn (C.d_pos i), fun i j => by
      push_cast
      rw [mul_assoc, mul_assoc, C.symm i j]⟩, rfl, fun _ => rfl⟩

/-- Two families of symmetrizers of the same Cartan matrix are proportional along the Dynkin
diagram: if `i` and `j` are joined by a chain of indices with nonzero Cartan entries, then
`d i * d' j = d j * d' i`. -/
theorem d_mul_eq_of_reflTransGen (C' : CartanDatum I) (hC : C'.cartan = C.cartan) {i j : I}
    (hij : Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j) :
    C.d i * C'.d j = C.d j * C'.d i := by
  induction hij with
  | refl => rfl
  | @tail j l _ hjl ih =>
    have h1 := C.symm j l
    have h2 := C'.symm j l
    rw [hC] at h2
    have hlj : C.cartan l j ≠ 0 := fun h => hjl ((C.cartan_eq_zero_iff j l).mpr h)
    have key : (C.d j : ℤ) * C'.d l = C.d l * C'.d j := by
      have : (C.cartan j l * C.cartan l j) * ((C.d j : ℤ) * C'.d l) =
          (C.cartan j l * C.cartan l j) * (C.d l * C'.d j) := by
        linear_combination (C'.d l : ℤ) * C.cartan l j * h1 - (C.d l : ℤ) * C.cartan l j * h2
      exact mul_left_cancel₀ (mul_ne_zero hjl hlj) this
    have hj := C.d_pos j
    have key' : C.d j * C'.d l = C.d l * C'.d j := by exact_mod_cast key
    have : C.d j * (C.d i * C'.d l) = C.d j * (C.d l * C'.d i) := by
      calc C.d j * (C.d i * C'.d l) = C.d i * (C.d j * C'.d l) := by ring
        _ = C.d i * (C.d l * C'.d j) := by rw [key']
        _ = C.d l * (C.d i * C'.d j) := by ring
        _ = C.d l * (C.d j * C'.d i) := by rw [ih]
        _ = C.d j * (C.d l * C'.d i) := by ring
    exact Nat.eq_of_mul_eq_mul_left hj this

/-- For an indecomposable Cartan matrix on a finite index set the relatively prime symmetrizers
are unique: two Cartan data with the same Cartan matrix, whose Dynkin diagram is connected, and
with symmetrizers of greatest common divisor `1`, are equal. -/
theorem eq_of_cartan_eq_of_gcd_eq_one [Fintype I] (C' : CartanDatum I)
    (hC : C'.cartan = C.cartan)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => C.cartan i j ≠ 0) i j)
    (h : Finset.univ.gcd C.d = 1) (h' : Finset.univ.gcd C'.d = 1) : C' = C := by
  have hd : C'.d = C.d := by
    funext i
    have h1 : Finset.univ.gcd (fun j => C.d i * C'.d j) = C.d i := by
      rw [Finset.gcd_mul_left, h', mul_one, normalize_eq]
    have h2 : Finset.univ.gcd (fun j => C.d j * C'.d i) = C'.d i := by
      rw [Finset.gcd_mul_right, h, one_mul, normalize_eq]
    rw [← h1, ← h2]
    exact (Finset.gcd_congr rfl fun j _ => (C.d_mul_eq_of_reflTransGen C' hC (hconn i j))).symm
  obtain ⟨a, d, h1, h2, h3, h4⟩ := C
  obtain ⟨a', d', h1', h2', h3', h4'⟩ := C'
  simp only at hC hd
  subst hC hd
  rfl

/-- Every Cartan matrix of a Cartan datum on a nonempty finite index set carries relatively
prime symmetrizers: divide the given ones by their greatest common divisor. -/
theorem exists_cartan_eq_gcd_eq_one [Fintype I] [Nonempty I] :
    ∃ C' : CartanDatum I, C'.cartan = C.cartan ∧ Finset.univ.gcd C'.d = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hg : ∀ i, Finset.univ.gcd C.d ∣ C.d i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hmul : ∀ i, Finset.univ.gcd C.d * (C.d i / Finset.univ.gcd C.d) = C.d i := fun i =>
    Nat.mul_div_cancel' (hg i)
  have hpos : 0 < Finset.univ.gcd C.d :=
    Nat.pos_of_ne_zero fun h0 => (C.d_pos i₀).ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hg i₀))
  refine ⟨⟨C.cartan, fun i => C.d i / Finset.univ.gcd C.d, C.cartan_diag, C.cartan_nonpos,
    fun i => Nat.div_pos (Nat.le_of_dvd (C.d_pos i) (hg i)) hpos, fun i j => ?_⟩, rfl,
    Finset.gcd_div_eq_one (Finset.mem_univ i₀) (C.d_pos i₀).ne'⟩
  have h := C.symm i j
  rw [← hmul i, ← hmul j, Nat.cast_mul, Nat.cast_mul] at h
  have hg0 : ((Finset.univ.gcd C.d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine mul_left_cancel₀ hg0 ?_
  linear_combination h

/-- The datum `b2` is the only Cartan datum on the Cartan matrix of rows `(2, -2)` and `(-1, 2)`
with relatively prime symmetrizers. -/
theorem eq_b2_of_cartan_eq (C : CartanDatum (Fin 2)) (hC : C.cartan = CartanMatrix.B 2)
    (h : Nat.gcd (C.d 0) (C.d 1) = 1) : C = b2 := by
  have h1 := C.d_eq_of_cartan_eq_B_two hC
  rw [h1, Nat.gcd_mul_left_right] at h
  rw [h] at h1
  obtain ⟨a, d, h1', h2', h3', h4'⟩ := C
  simp only at hC h h1
  subst hC
  have hd : d = ![1, 2] := by
    funext i
    fin_cases i
    · exact h
    · exact h1
  subst hd
  rfl

/-! ### Symmetric Cartan data -/

/-- A Cartan datum is symmetric if and only if `i · i = 2` for all `i`. -/
theorem isSymmetric_iff_pairing_self : C.IsSymmetric ↔ ∀ i, C.pairing i i = 2 := by
  refine forall_congr' fun i => ?_
  rw [pairing_self]
  omega

/-- The Cartan matrix of a symmetric Cartan datum is a symmetric matrix. -/
theorem IsSymmetric.cartan_isSymm (h : C.IsSymmetric) : C.cartan.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have := C.symm j i
  rw [h i, h j] at this
  simpa using this

/-- A symmetric Cartan matrix with all symmetrizers `1` gives a symmetric Cartan datum. -/
theorem exists_isSymmetric_of_isSymm (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (hnonpos : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : A.IsSymm) :
    ∃ C : CartanDatum I, C.cartan = A ∧ C.IsSymmetric :=
  ⟨⟨A, fun _ => 1, hdiag, hnonpos, fun _ => Nat.one_pos, fun i j => by rw [hsymm.apply i j]⟩,
    rfl, fun _ => rfl⟩

/-- Type `A` is symmetric. -/
theorem isSymmetric_aType (n : ℕ) : (aType n).IsSymmetric :=
  fun _ => rfl

/-- Types `B₂`, `G₂` and `F₄` are not symmetric. -/
theorem not_isSymmetric_b2_g2_f4 :
    ¬ b2.IsSymmetric ∧ ¬ g2.IsSymmetric ∧ ¬ f4.IsSymmetric :=
  ⟨fun h => absurd (h 1) (by decide), fun h => absurd (h 1) (by decide),
    fun h => absurd (h 2) (by decide)⟩

/-- Being symmetric is a property of the datum, not of the Cartan matrix alone: the Cartan
matrix of type `A₁` with symmetrizer `2` is a Cartan datum that is not symmetric. -/
theorem exists_cartan_isSymm_not_isSymmetric :
    ∃ C : CartanDatum (Fin 1), C.cartan = CartanMatrix.A 1 ∧ ¬ C.IsSymmetric := by
  obtain ⟨C, hC, hd⟩ := exists_d_eq_mul (aType 1) 2 (by norm_num)
  refine ⟨C, hC, fun h => ?_⟩
  have := hd 0
  rw [h 0] at this
  exact absurd this (by decide)

/-- Symmetric in Lusztig's sense does not mean simply laced: the affine datum `A₁⁽¹⁾` is
symmetric, with `i · j = -2` for its two indices. -/
theorem isSymmetric_affA1 : affA1.IsSymmetric ∧ affA1.pairing 0 1 = -2 :=
  ⟨fun _ => rfl, by decide⟩

/-- For a symmetric Cartan datum, Lusztig's pairing is the Cartan matrix: `i · j = a i j`. -/
theorem IsSymmetric.pairing_eq_cartan (h : C.IsSymmetric) (i j : I) :
    C.pairing i j = C.cartan i j := by
  rw [pairing, h i, Nat.cast_one, one_mul]

/-- The Cartan matrix of type `B₂` carries no symmetric Cartan datum, whatever the symmetrizers:
it is not a symmetric matrix. -/
theorem not_exists_isSymmetric_cartan_b2 :
    ¬ ∃ C : CartanDatum (Fin 2), C.cartan = CartanMatrix.B 2 ∧ C.IsSymmetric := by
  rintro ⟨C, hC, h⟩
  have h01 := (IsSymmetric.cartan_isSymm C h).apply 0 1
  rw [hC] at h01
  revert h01
  decide

/-- The matrix of the form `i · j` of a Cartan datum is always symmetric, with nonpositive entries
off the diagonal.  It is a generalized Cartan matrix, that is, its diagonal entries are `2`,
exactly when the datum is symmetric. -/
theorem isSymmetric_iff_pairing_generalizedCartan :
    C.IsSymmetric ↔ (∀ i, C.pairing i i = 2) ∧ (∀ i j, C.pairing i j = C.pairing j i) ∧
      ∀ i j, i ≠ j → C.pairing i j ≤ 0 := by
  rw [isSymmetric_iff_pairing_self]
  exact ⟨fun h => ⟨h, C.pairing_comm, fun _ _ hij => C.pairing_nonpos hij⟩, fun h => h.1⟩

/-- A Cartan datum is symmetric exactly when its pairing `(i · j)` is its Cartan matrix, which is
then a symmetric generalized Cartan matrix. -/
theorem isSymmetric_iff_pairing_eq_cartan :
    C.IsSymmetric ↔ ∀ i j, C.pairing i j = C.cartan i j := by
  refine ⟨fun h i j => IsSymmetric.pairing_eq_cartan C h i j, fun h => ?_⟩
  rw [isSymmetric_iff_pairing_self]
  intro i
  rw [h i i, C.cartan_diag]

/-- A symmetric Cartan datum is determined by its Cartan matrix: with
`exists_isSymmetric_of_isSymm` and `IsSymmetric.cartan_isSymm`, the symmetric Cartan data on `I`
are the same as the symmetric generalized Cartan matrices indexed by `I`. -/
theorem IsSymmetric.eq_of_cartan_eq {C C' : CartanDatum I} (h : C.IsSymmetric)
    (h' : C'.IsSymmetric) (hA : C.cartan = C'.cartan) : C = C' := by
  obtain ⟨A, d, _, _, _, _⟩ := C
  obtain ⟨A', d', _, _, _, _⟩ := C'
  have hd : d = d' := funext fun i => (h i).trans (h' i).symm
  change A = A' at hA
  subst hA hd
  rfl

/-- The simply laced Cartan data are the symmetric ones whose Cartan matrix has off-diagonal
entries `0` or `-1`: that is, `i · i = 2` for all `i` and `i · j ∈ {0, -1}` for `i ≠ j`. -/
theorem isSymmetric_and_cartan_mem_iff_pairing :
    (C.IsSymmetric ∧ ∀ i j, i ≠ j → C.cartan i j = 0 ∨ C.cartan i j = -1) ↔
      (∀ i, C.pairing i i = 2) ∧ ∀ i j, i ≠ j → C.pairing i j = 0 ∨ C.pairing i j = -1 := by
  constructor
  · rintro ⟨h, hA⟩
    exact ⟨(isSymmetric_iff_pairing_self C).1 h, fun i j hij => by
      rw [IsSymmetric.pairing_eq_cartan C h]; exact hA i j hij⟩
  · rintro ⟨h2, hP⟩
    have h := (isSymmetric_iff_pairing_self C).2 h2
    exact ⟨h, fun i j hij => by rw [← IsSymmetric.pairing_eq_cartan C h]; exact hP i j hij⟩

end CartanDatum

namespace RootDatum

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]

/-! ### Examples of root data -/

/-- The weight lattice datum of `𝔰𝔩₂`: the lattice is `ℤ`, the simple root is `2` and the pairing
with the simple root is the identity, so that `K_μ E = q ^ μ E K_μ`. -/
def sl2Weight : RootDatum (CartanDatum.aType 1) ℤ :=
  RootDatum.mk (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) fun i j => by
    fin_cases i
    fin_cases j
    rfl

/-- The root lattice datum of `𝔰𝔩₂`: the lattice is `ℤ`, the simple root is `1` and the pairing
with the simple root is multiplication by `2`, so that `K_μ E = q ^ (2 μ) E K_μ`. -/
def sl2Root : RootDatum (CartanDatum.aType 1) ℤ :=
  RootDatum.mk (fun _ => 1) (fun _ => zmultiplesHom ℤ 2) fun i j => by
    fin_cases i
    fin_cases j
    rfl

/-- A root datum of type `B₂` on `ℤ × ℤ`, with the simple roots `(1, 0)`, `(0, 1)` and the
pairings `(x, y) ↦ 2 x - 2 y` and `(x, y) ↦ -2 x + 4 y` given by the rows of the symmetrized
Cartan matrix. -/
def b2Root : RootDatum CartanDatum.b2 (ℤ × ℤ) :=
  RootDatum.mk ![(1, 0), (0, 1)]
    ![(zmultiplesHom ℤ 2).coprod (zmultiplesHom ℤ (-2)),
      (zmultiplesHom ℤ (-2)).coprod (zmultiplesHom ℤ 4)]
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [CartanDatum.b2, CartanMatrix.B_two]

/-- The two root data of `𝔰𝔩₂` on `ℤ` differ: the simple root is `2` in the weight lattice and
`1` in the root lattice, and it pairs to `2 = 2 d` with itself in both. -/
theorem sl2_values :
    sl2Weight.root 0 = 2 ∧ sl2Root.root 0 = 1 ∧ sl2Weight.pairing 0 (sl2Weight.root 0) = 2 ∧
      sl2Root.pairing 0 (sl2Root.root 0) = 2 ∧ sl2Weight.pairing 0 1 = 1 ∧
      sl2Root.pairing 0 1 = 2 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩ <;> simp [sl2Root]

/-- In the root datum `b2Root` the simple roots pair by the symmetrized Cartan matrix, of rows
`(2, -2)` and `(-2, 4)`. -/
theorem b2Root_values :
    b2Root.pairing 0 (b2Root.root 0) = 2 ∧ b2Root.pairing 1 (b2Root.root 0) = -2 ∧
      b2Root.pairing 0 (b2Root.root 1) = -2 ∧ b2Root.pairing 1 (b2Root.root 1) = 4 := by
  simp [b2Root]

/-! ### General properties of root data -/

/-- In any root datum the simple roots pair by the pairing of the Cartan datum:
`pairing j (root i) = i · j`. -/
theorem pairing_root_eq_pairing (R : RootDatum C Λ) (i j : I) :
    R.pairing j (R.root i) = C.pairing i j :=
  R.pairing_root i j

/-- A simple root pairs with itself to `2 * d i`. -/
theorem pairing_root_self (R : RootDatum C Λ) (i : I) : R.pairing i (R.root i) = 2 * C.d i := by
  rw [R.pairing_root, C.cartan_diag, mul_comm]

/-- The pairing of the simple roots is symmetric. -/
theorem pairing_root_comm (R : RootDatum C Λ) (i j : I) :
    R.pairing j (R.root i) = R.pairing i (R.root j) := by
  rw [R.pairing_root, R.pairing_root, C.symm]

/-- The simple roots of a root datum have infinite order: no positive multiple vanishes. -/
theorem nsmul_root_ne_zero (R : RootDatum C Λ) (i : I) {n : ℕ} (hn : n ≠ 0) :
    n • R.root i ≠ 0 := by
  intro h
  have h2 := congrArg (R.pairing i) h
  rw [map_nsmul, map_zero, pairing_root_self] at h2
  have := C.d_pos i
  simp only [nsmul_eq_mul] at h2
  have h3 : (n : ℤ) * (2 * (C.d i : ℤ)) ≠ 0 := by positivity
  exact h3 h2

/-- A group of exponent two carries no root datum: the simple root would be a torsion element
that pairs to `2` with itself. -/
theorem not_nonempty_rootDatum_zmod_two :
    ¬ Nonempty (RootDatum (CartanDatum.aType 1) (ZMod 2)) := by
  rintro ⟨R⟩
  refine nsmul_root_ne_zero R 0 (n := 2) (by norm_num) ?_
  generalize R.root 0 = x
  revert x
  decide

/-- The trivial group carries no root datum for a nonempty index set. -/
theorem not_nonempty_rootDatum_punit : ¬ Nonempty (RootDatum (CartanDatum.aType 1) PUnit) := by
  rintro ⟨R⟩
  exact nsmul_root_ne_zero R 0 (n := 1) one_ne_zero (Subsingleton.elim _ _)

/-- Root data in Lusztig's sense are root data: a group `Y` with elements `coroot i` and
additive maps `weight i : Y → ℤ` such that `weight j (coroot i) = a i j` carries the root datum
with `root i = d i • coroot i` and the pairings `weight`. -/
theorem exists_root_eq_nsmul (coroot : I → Λ) (weight : I → Λ →+ ℤ)
    (h : ∀ i j, weight j (coroot i) = C.cartan i j) :
    ∃ R : RootDatum C Λ, (∀ i, R.root i = C.d i • coroot i) ∧ R.pairing = weight :=
  ⟨RootDatum.mk (fun i => C.d i • coroot i) weight fun i j => by simp [h], fun _ => rfl, rfl⟩

/-- Conversely, if the elements `root i` of a root datum are of the form `d i • coroot i`, then
`coroot` and the pairings satisfy Lusztig's condition `pairing j (coroot i) = a i j`; in
particular `pairing i (coroot i) = 2`. -/
theorem pairing_eq_cartan_of_root_eq_nsmul (R : RootDatum C Λ) (coroot : I → Λ)
    (h : ∀ i, R.root i = C.d i • coroot i) (i j : I) : R.pairing j (coroot i) = C.cartan i j := by
  have h1 := R.pairing_root i j
  rw [h i, map_nsmul, nsmul_eq_mul] at h1
  have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  exact mul_left_cancel₀ hi h1

/-- The pairing is additive in the group variable, so the exponents in `K_μ E_i = q ^ ⋯ E_i K_μ`
add up along `K_μ K_ν = K_(μ + ν)`; for instance on sums of simple roots. -/
theorem pairing_root_add (R : RootDatum C Λ) (i j l : I) :
    R.pairing l (R.root i + R.root j) = C.pairing i l + C.pairing j l := by
  rw [map_add, pairing_root_eq_pairing, pairing_root_eq_pairing]

end RootDatum

end QuantumGroup
