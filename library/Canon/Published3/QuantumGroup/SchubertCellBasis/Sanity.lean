/-
Tests for the PBW basis of a quantum Schubert cell.
-/
import Canon.Published3.QuantumGroup.SchubertCellBasis
import Canon.Lemmas.QuantumGroup.SerreTwo
import Canon.Lemmas.QuantumGroup.TypeATwoRootVector
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The PBW basis of a quantum Schubert cell, tested

The members of the basis are the ordered monomials, that of a single position being the root vector;
for one letter they are the powers of a generator.  The monomials in decreasing order are a basis,
too.  In type `A₂`, for the word `s₀ s₁`, the member with exponents `(1, 1)` is `q` times the
product of the root vectors in the opposite order.
-/

namespace Published3.QuantumGroup.SchubertCellBasisSanity

universe u v

open _root_.QuantumGroup

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k] {q : kˣ}
variable [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hC hq

/-- The member of the PBW basis with exponents `m` is the ordered monomial
`e_1^(m_1) ⋯ e_t^(m_t)`. -/
theorem schubertCellBasis_apply {w : List I} (hw : C.IsReducedWord w) (m : Fin w.length → ℕ) :
    (schubertCellBasis hC hq hw m : Uq k q (RootDatum.rootLattice C)) =
      Uq.posPBWMonomial k q C w m :=
  congrArg Subtype.val (Module.Basis.mk_apply (linearIndependent_posPBWMonomial_adjoin hC hq hw)
    (top_le_span_posPBWMonomial hC hq hw) m)

/-- The member of the basis with exponent `1` at one position and `0` elsewhere is the root vector
of that position. -/
theorem schubertCellBasis_single {w : List I} (hw : C.IsReducedWord w) (r : Fin w.length) :
    (schubertCellBasis hC hq hw (Pi.single r 1) : Uq k q (RootDatum.rootLattice C)) =
      Uq.posRootVector k q C w r :=
  (schubertCellBasis_apply hC hq hw _).trans (posPBWMonomial_single w r)

/-- For a word with one letter the basis consists of the powers of the generator of that letter. -/
theorem schubertCellBasis_singleton {i : I} (hw : C.IsReducedWord [i]) (n : ℕ) :
    (schubertCellBasis hC hq hw (fun _ => n) : Uq k q (RootDatum.rootLattice C)) =
      Uq.E k q (RootDatum.rootLattice C) i ^ n := by
  rw [schubertCellBasis_apply hC hq hw, ← posRootVector_cons_zero i []]
  exact List.prod_singleton

/-- The ordered monomials in decreasing order form a basis of the cell, too. -/
theorem exists_basis_reverse {w : List I} (hw : C.IsReducedWord w) :
    ∃ b : Module.Basis (Fin w.length → ℕ) k (schubertCell k q C w), ∀ m : Fin w.length → ℕ,
      (b m : Uq k q (RootDatum.rootLattice C)) =
        (List.ofFn fun r => Uq.posRootVector k q C w r ^ m r).reverse.prod := by
  obtain ⟨-, h, hs, -⟩ := linearIndependent_posPBWMonomial (k := k) hC hq hw
  exact ⟨(Module.Basis.span h).map
    (LinearEquiv.ofEq _ (Subalgebra.toSubmodule (schubertCell k q C w))
      (hs.symm.trans (span_posPBWMonomial hC hq hw))),
    fun m => congrArg Subtype.val (Module.Basis.span_apply h m)⟩

omit [Fintype I] [DecidableEq I] hC in
/-- In type `A₂`, for the word `s₀ s₁` with root vectors `e_0 = E₀` and `e_1 = E₀ E₁ - q⁻¹ E₁ E₀`,
the member of the basis with exponents `(1, 1)` is `e_0 e_1 = q e_1 e_0`. -/
theorem schubertCellBasis_typeA_two (hw : (CartanDatum.typeA 2).IsReducedWord [0, 1]) :
    (schubertCellBasis CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 hq hw (fun _ => 1) :
        Uq k q (RootDatum.rootLattice (CartanDatum.typeA 2))) =
      (q : k) • (Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1] 1 *
        Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1] 0) := by
  have h0 : Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1] 0 =
      Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 := posRootVector_cons_zero 0 [1]
  have h1 : Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1] 1 =
      Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 *
          Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 -
        ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 *
          Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) :=
    Uq.posRootVector_typeA_two k q
  have hs := Uq.qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice (CartanDatum.typeA 2))
    (i := 0) (j := 1) (by decide)
  have hn : (CartanDatum.typeA 2).serreExp 0 1 = 2 := by decide
  have hd : (CartanDatum.typeA 2).d 0 = 1 := by decide
  rw [hn, hd, pow_one, qSerre_exp_two] at hs
  have hm : Uq.posPBWMonomial k q (CartanDatum.typeA 2) [0, 1] (fun _ => 1) =
      Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1] 0 *
        Uq.posRootVector k q (CartanDatum.typeA 2) [0, 1] 1 := by
    simp [Uq.posPBWMonomial]
  rw [schubertCellBasis_apply _ hq hw, hm, h0, h1]
  rw [← sub_eq_zero, ← hs]
  simp only [mul_sub, sub_mul, smul_sub, smul_smul, mul_smul_comm, smul_mul_assoc, add_smul,
    Units.mul_inv, one_smul, pow_two, mul_assoc]
  abel

end Published3.QuantumGroup.SchubertCellBasisSanity
