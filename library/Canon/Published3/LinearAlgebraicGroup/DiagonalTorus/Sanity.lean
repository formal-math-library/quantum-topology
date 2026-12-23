/-
Tests of the diagonal torus, its characters and its weights.
-/
import Canon.LinearAlgebraicGroup.LieAlgebra.Sanity
import Canon.LinearAlgebraicGroup.Torus.Sanity
import Canon.Published3.LinearAlgebraicGroup.DiagonalTorus

/-!
# Tests of the diagonal torus

* The diagonal torus is isomorphic to a power of the group of units, and over the complex numbers it
  is a maximal torus of the general linear group.
* The character with the exponents `k` is the Laurent monomial in the entries.  Characters with
  different exponents differ over the complex numbers, and the determinant has the exponents `1`.
* The weight `εₐ` is the differential of the entry at `a`, the weights are coordinates of the Lie
  algebra of the torus, and the roots of the general linear group are the differences of weights.
-/

namespace Published3.DiagonalTorusSanity

open LinearAlgebraicGroup Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The diagonal matrix with given invertible entries. -/
def ofEntries (t : n → Rˣ) : diagonalTorus n R :=
  ⟨⟨diagonal fun a => t a, diagonal fun a => ((t a)⁻¹ : Rˣ), by simp, by simp⟩, isDiag_diagonal _⟩

/-- **The torus is split**: its elements are the diagonal matrices with invertible entries. -/
theorem bijective_ofEntries : Function.Bijective (ofEntries (n := n) (R := R)) := by
  refine ⟨fun s t h => funext fun a => Units.ext ?_, fun t => ⟨fun a => diagonalEntry a t, ?_⟩⟩
  · simpa [ofEntries] using congrFun (congrFun (congrArg (fun u => u.1.1) h) a) a
  · exact Subtype.ext (Units.ext (IsDiag.diagonal_diag t.2))

/-- **The characters are the Laurent monomials** in the entries. -/
theorem diagonalCharacter_ofEntries (k : n → ℤ) (t : n → Rˣ) :
    diagonalCharacter k (ofEntries t) = ∏ a, t a ^ k a := by
  have h : ∀ a, diagonalEntry a (ofEntries t) = t a := fun a =>
    Units.ext (diagonal_apply_eq (fun a => (t a : R)) a)
  simp [diagonalCharacter, h]

/-- The exponents add up in a product of characters. -/
theorem diagonalCharacter_add (k l : n → ℤ) :
    (diagonalCharacter (k + l) : diagonalTorus n R →* Rˣ) =
      diagonalCharacter k * diagonalCharacter l := by
  ext t
  simp [diagonalCharacter, _root_.zpow_add, Finset.prod_mul_distrib]

/-- The character of a single exponent is the power of an entry. -/
theorem diagonalCharacter_single (a : n) (m : ℤ) (t : diagonalTorus n R) :
    diagonalCharacter (Pi.single a m) t = diagonalEntry a t ^ m := by
  change ∏ b, diagonalEntry b t ^ (Pi.single a m : n → ℤ) b = _
  rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

/-- Over the complex numbers the exponents are determined by the character. -/
theorem injective_diagonalCharacter :
    Function.Injective (diagonalCharacter : (n → ℤ) → diagonalTorus n ℂ →* ℂˣ) := by
  intro k l h
  funext a
  have hp : ∀ m : n → ℤ,
      diagonalCharacter m (ofEntries (Function.update 1 a (Units.mk0 (2 : ℂ) two_ne_zero))) =
        Units.mk0 (2 : ℂ) two_ne_zero ^ m a := fun m => by
    rw [diagonalCharacter_ofEntries,
      Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp), Function.update_self]
  have ha := (hp k).symm.trans ((DFunLike.congr_fun h _).trans (hp l))
  have hn := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) ha
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at hn
  exact zpow_right_injective₀ two_pos (by norm_num) hn

/-- **The determinant** is the character with all exponents `1`. -/
theorem diagonalCharacter_one (t : diagonalTorus n R) :
    (diagonalCharacter 1 t : R) = t.1.1.det := by
  obtain ⟨t, rfl⟩ := bijective_ofEntries.2 t
  rw [diagonalCharacter_ofEntries]
  simp [ofEntries]

/-- **The roots**: the torus acts on the matrix unit at `(a, b)` by the character with the exponent
`1` at `a` and `-1` at `b`. -/
theorem diagonalTorus_conj_single (t : diagonalTorus n R) (a b : n) :
    t.1.1 * single a b 1 * t⁻¹.1.1 =
      (diagonalCharacter (Pi.single a 1 - Pi.single b 1) t : R) • single a b 1 := by
  have h : diagonalCharacter (Pi.single a 1 - Pi.single b 1) t =
      diagonalEntry a t * diagonalEntry b t⁻¹ := by
    rw [sub_eq_add_neg, ← Pi.single_neg, diagonalCharacter_add, MonoidHom.mul_apply,
      diagonalCharacter_single, diagonalCharacter_single, zpow_one, _root_.zpow_neg_one, map_inv]
  rw [h, ← IsDiag.diagonal_diag t.2, ← IsDiag.diagonal_diag t⁻¹.2]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply]
  split_ifs with hij
  · rw [← hij.1, ← hij.2, mul_one, smul_eq_mul, mul_one]
    rfl
  · simp

/-- **The diagonal torus is its own centraliser** over the complex numbers. -/
theorem centralizer_diagonalTorus :
    Subgroup.centralizer (diagonalTorus n ℂ : Set (GL n ℂ)) = diagonalTorus n ℂ := by
  refine le_antisymm (fun g hg => ?_) fun g hg => Subgroup.mem_centralizer_iff.2 fun t ht => ?_
  · obtain ⟨d, hd⟩ := exists_injective_units n
    exact isDiag_of_mul_diagonal_eq (fun i => (d i : ℂ)) hd _ (congrArg Units.val
      (Subgroup.mem_centralizer_iff.1 hg _ (ofEntries d).2).symm)
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, ← IsDiag.diagonal_diag hg, ← IsDiag.diagonal_diag ht,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]

/-- **Over the complex numbers the diagonal torus is a maximal torus.** -/
theorem isMaximalTorus_diagonalTorus : IsMaximalTorus ⊤ (diagonalTorus n ℂ) :=
  TorusSanity.isMaximalTorus_top_diagonalSubgroup ⊤ rfl

attribute [local instance] LieRing.ofAssociativeRing

/-- The Lie algebra of the diagonal torus consists of the diagonal matrices. -/
theorem mem_lieAlgebra_diagonalTorus_iff (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (diagonalTorus n ℂ) ↔ X.IsDiag :=
  mem_lieAlgebra_diagonalSubgroup_iff X

/-- **The weight is the differential of the entry**: the entry at `a` of the exponential of `H` is
the exponential of `εₐ H`. -/
theorem exp_diagonalWeight (a : n) (H : lieAlgebra (diagonalTorus n ℂ)) (t : diagonalTorus n ℂ)
    (ht : t.1.1 = NormedSpace.exp H.1) :
    (diagonalCharacter (Pi.single a 1) t : ℂ) = Complex.exp (diagonalWeight a H) := by
  rw [diagonalCharacter_single, zpow_one]
  exact (congrFun (congrFun ht a) a).trans
    (exp_apply_of_isDiag _ ((mem_lieAlgebra_diagonalTorus_iff _).1 H.2) a)

/-- **The weights are coordinates** of the Lie algebra of the torus. -/
theorem existsUnique_diagonalWeight (c : n → ℂ) :
    ∃! H : lieAlgebra (diagonalTorus n ℂ), ∀ a, diagonalWeight a H = c a := by
  refine ⟨⟨diagonal c, (mem_lieAlgebra_diagonalTorus_iff _).2 (isDiag_diagonal c)⟩,
    fun a => diagonal_apply_eq c a, fun H hH => Subtype.ext ?_⟩
  rw [← IsDiag.diagonal_diag ((mem_lieAlgebra_diagonalTorus_iff _).1 H.2)]
  exact congrArg diagonal (funext hH)

/-- **The roots of the general linear Lie algebra** are the differences of weights. -/
theorem lie_single_eq (H : lieAlgebra (diagonalTorus n ℂ)) (a b : n) :
    ⁅H.1, single a b (1 : ℂ)⁆ = (diagonalWeight a H - diagonalWeight b H) • single a b 1 := by
  rw [LieRing.of_associative_ring_bracket,
    ← IsDiag.diagonal_diag ((mem_lieAlgebra_diagonalTorus_iff _).1 H.2)]
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply]
  split_ifs with hij
  · rw [← hij.1, ← hij.2, mul_one, one_mul, smul_eq_mul, mul_one]
    rfl
  · simp

end Published3.DiagonalTorusSanity
