/-
The defining representation of `sl(n)` as a colour of the quantum invariant of links.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.MatrixUnitRelations
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.QuantumInvariant.LinkValue
import Mathlib.Algebra.Lie.Classical

/-!
# The defining representation of `sl(n)` as a colour

Let `k` be a field.  The Lie algebra `sl(n + 1)` of matrices of trace zero acts on the column
vectors `k ^ (n + 1)` by matrix multiplication: this is its defining representation `V`, with
basis `e_0, …, e_n`.  The quantum group of type `A_n` acts on the same space, its generators
`E_i` and `F_i` by the matrices of the Chevalley generators of `sl(n + 1)` and `K_i` by a
diagonal matrix.  Colouring every component of an oriented framed link by this module gives an
invariant of links, which the sources denote by `P_(n + 1)`.

## Main definitions

* `QuantumInvariant.slDefiningColour k n q`: the defining representation of `sl(n + 1)`, its
  Chevalley generators, its quantum deformation and the invariant of links coloured by it.
* `QuantumInvariant.slDefiningColour.chevalley k n i`: the Chevalley generators
  `(E_i, F_i, H_i)` of `sl(n + 1)`.
* `QuantumInvariant.slDefiningColour.generator k n q i`: the matrices of `E_i`, `F_i`, `K_i` in
  the quantum deformation.
* `QuantumInvariant.slDefiningColour.quantumRep k n q`: the quantum deformation, a module of the
  quantum group of type `A_n`.
* `QuantumInvariant.slDefiningColour.IsValue k n q s L x`: `x` is the value on the framed link
  `L` of the invariant of links coloured by the quantum deformation.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup LieAlgebra.SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] (n : ℕ)

/-- The Chevalley generators `(E_i, F_i, H_i)` of the Lie algebra `sl(n + 1)`, for
`i = 0, …, n - 1`: `E_i` is the matrix unit with entry `1` in row `i` and column `i + 1`, `F_i`
the matrix unit with entry `1` in row `i + 1` and column `i`, and `H_i` the diagonal matrix with
entries `1` at `i`, `-1` at `i + 1` and `0` elsewhere. -/
def slDefiningColour.chevalley (i : Fin n) :
    sl (Fin (n + 1)) k × sl (Fin (n + 1)) k × sl (Fin (n + 1)) k :=
  (single i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne 1,
    single i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne' 1,
    singleSubSingle i.castSucc i.succ 1)

/-- The matrices of `E_i`, `F_i` and `K_i` in the quantum deformation of the defining
representation of `sl(n + 1)`, for a unit `q` of the field: `E_i` and `F_i` act by the matrices
of the Chevalley generators `E_i` and `F_i`, and `K_i` by the diagonal matrix with
`K_i e_j = q ^ (δ_(i, j) - δ_(i + 1, j)) e_j`, which is invertible. -/
def slDefiningColour.generator (q : kˣ) (i : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) k × Matrix (Fin (n + 1)) (Fin (n + 1)) k ×
      (Matrix (Fin (n + 1)) (Fin (n + 1)) k)ˣ :=
  ((slDefiningColour.chevalley k n i).1.val, (slDefiningColour.chevalley k n i).2.1.val,
    ⟨Matrix.diagonal fun j =>
        ((q ^ (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : kˣ) : k),
      Matrix.diagonal fun j =>
        ((q ^ (-(if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0)) : kˣ) : k),
      by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext j
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one],
      by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext j
        rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]⟩)

namespace slDefiningColour

variable {k n}

/-- The matrices of the `K_i` commute. -/
theorem generator_K_comm (q : kˣ) (i j : Fin n) :
    (generator k n q i).2.2 * (generator k n q j).2.2 =
      (generator k n q j).2.2 * (generator k n q i).2.2 := by
  apply Units.ext
  simp only [generator, Units.val_mul, Matrix.diagonal_mul_diagonal, mul_comm]

/-- `K_i E_j K_i⁻¹ = q ^ (a i j) E_j`, with `a` the Cartan matrix of type `A_n`. -/
theorem generator_K_E (q : kˣ) (i j : Fin n) :
    ((generator k n q i).2.2 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) * (generator k n q j).1 *
        (((generator k n q i).2.2)⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) k)ˣ) =
      (((q ^ (CartanDatum.typeA n).d i) ^ (CartanDatum.typeA n).cartan i j : kˣ) : k) •
        (generator k n q j).1 := by
  rw [show q ^ (CartanDatum.typeA n).d i = q from pow_one q]
  simp only [generator, chevalley, val_single, Units.inv_mk, Matrix.diagonal_mul_single_eq,
    Matrix.single_mul_diagonal_eq, Matrix.smul_single, smul_eq_mul, mul_one]
  congr 1
  rw [← Units.val_mul, ← zpow_add]
  congr 2
  show _ = CartanMatrix.A n i j
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- `K_i F_j K_i⁻¹ = q ^ (-a i j) F_j`, with `a` the Cartan matrix of type `A_n`. -/
theorem generator_K_F (q : kˣ) (i j : Fin n) :
    ((generator k n q i).2.2 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) * (generator k n q j).2.1 *
        (((generator k n q i).2.2)⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) k)ˣ) =
      (((q ^ (CartanDatum.typeA n).d i) ^ (-(CartanDatum.typeA n).cartan i j) : kˣ) : k) •
        (generator k n q j).2.1 := by
  rw [show q ^ (CartanDatum.typeA n).d i = q from pow_one q]
  simp only [generator, chevalley, val_single, Units.inv_mk, Matrix.diagonal_mul_single_eq,
    Matrix.single_mul_diagonal_eq, Matrix.smul_single, smul_eq_mul, mul_one]
  congr 1
  rw [← Units.val_mul, ← zpow_add]
  congr 2
  show _ = -CartanMatrix.A n i j
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q - q⁻¹)`, when `q - q⁻¹` is not zero. -/
theorem generator_E_F (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : Fin n) :
    (generator k n q i).1 * (generator k n q i).2.1 -
        (generator k n q i).2.1 * (generator k n q i).1 =
      (((q ^ (CartanDatum.typeA n).d i : kˣ) : k) -
          (((q ^ (CartanDatum.typeA n).d i)⁻¹ : kˣ) : k))⁻¹ •
        (((generator k n q i).2.2 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) -
          (((generator k n q i).2.2)⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) k)ˣ)) := by
  rw [show q ^ (CartanDatum.typeA n).d i = q from pow_one q]
  simp only [generator, chevalley, val_single, Units.inv_mk, Matrix.single_mul_single_ite,
    if_true, mul_one]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  have h3 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  rw [Units.val_inv_eq_inv_val] at hq
  by_cases hab : a = b
  · subst hab
    by_cases h1 : a = i.castSucc
    · subst h1
      simp only [and_self, if_true, h3, Ne.symm h3, if_false, zpow_one, zpow_neg,
        Units.val_inv_eq_inv_val]
      rw [eq_inv_mul_iff_mul_eq₀ hq]
      ring
    · by_cases h2 : a = i.succ
      · subst h2
        simp only [and_self, if_true, h3, Ne.symm h3, if_false, zpow_one, zpow_neg, neg_neg,
          Units.val_inv_eq_inv_val]
        rw [eq_inv_mul_iff_mul_eq₀ hq]
        ring
      · simp only [h1, h2, Ne.symm h1, Ne.symm h2, and_self, if_false, zpow_zero, neg_zero,
          Units.val_one, sub_self, mul_zero, if_true]
  · have h4 : ¬ (i.castSucc = a ∧ i.castSucc = b) := fun h => hab (h.1.symm.trans h.2)
    have h5 : ¬ (i.succ = a ∧ i.succ = b) := fun h => hab (h.1.symm.trans h.2)
    simp only [hab, h4, h5, if_false, sub_zero, mul_zero]

/-- `E_i F_j = F_j E_i` for `i ≠ j`. -/
theorem generator_E_F_of_ne (q : kˣ) {i j : Fin n} (hij : i ≠ j) :
    (generator k n q i).1 * (generator k n q j).2.1 =
      (generator k n q j).2.1 * (generator k n q i).1 := by
  simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.succ_inj,
    Fin.castSucc_inj, hij, Ne.symm hij, if_false]

/-- The quantum Serre relations of type `A_n` hold for the matrices of the `E_i`. -/
theorem generator_serre_E (q : kˣ) {i j : Fin n} (hij : i ≠ j) :
    qSerre k (q ^ (CartanDatum.typeA n).d i) ((CartanDatum.typeA n).serreExp i j)
      (generator k n q i).1 (generator k n q j).1 = 0 := by
  refine qSerre_eq_zero_of_nilpotent _ ?_ _ _ ?_ ?_ ?_
  · show 1 ≤ (1 - CartanMatrix.A n i j).toNat
    simp only [CartanMatrix.A, Matrix.of_apply]
    split_ifs <;> omega
  · simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    rw [if_neg (by omega)]
  · simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc, ite_mul, zero_mul]
    split_ifs <;> first | rfl | omega
  · intro h1
    have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by
      intro hadj
      have : (1 - CartanMatrix.A n i j).toNat = 2 := by
        simp only [CartanMatrix.A, Matrix.of_apply, if_neg hij, if_pos hadj]
        rfl
      exact absurd (this.symm.trans h1) (by norm_num)
    simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    constructor <;> rw [if_neg (by omega)]

/-- The quantum Serre relations of type `A_n` hold for the matrices of the `F_i`. -/
theorem generator_serre_F (q : kˣ) {i j : Fin n} (hij : i ≠ j) :
    qSerre k (q ^ (CartanDatum.typeA n).d i) ((CartanDatum.typeA n).serreExp i j)
      (generator k n q i).2.1 (generator k n q j).2.1 = 0 := by
  refine qSerre_eq_zero_of_nilpotent _ ?_ _ _ ?_ ?_ ?_
  · show 1 ≤ (1 - CartanMatrix.A n i j).toNat
    simp only [CartanMatrix.A, Matrix.of_apply]
    split_ifs <;> omega
  · simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    rw [if_neg (by omega)]
  · simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc, ite_mul, zero_mul]
    split_ifs <;> first | rfl | omega
  · intro h1
    have hadj : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by
      intro hadj
      have : (1 - CartanMatrix.A n i j).toNat = 2 := by
        simp only [CartanMatrix.A, Matrix.of_apply, if_neg hij, if_pos hadj]
        rfl
      exact absurd (this.symm.trans h1) (by norm_num)
    simp only [generator, chevalley, val_single, Matrix.single_mul_single_ite, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    constructor <;> rw [if_neg (by omega)]

variable (k n)

/-- The quantum deformation of the defining representation of `sl(n + 1)`: the module of the
quantum group of type `A_n` with parameter `q`, with torus the root lattice, on the column
vectors `k ^ (n + 1)`, as an algebra map to the matrices.  The generators `E_i`, `F_i` and `K_i`
go to the matrices of `slDefiningColour.generator k n q i`: `E_i` and `F_i` act as the Chevalley
generators of `sl(n + 1)` do, and `K_i e_j = q ^ (δ_(i, j) - δ_(i + 1, j)) e_j`.

The relation `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q - q⁻¹)` of the quantum group asks for
`q - q⁻¹ ≠ 0`, that is, `q ^ 2 ≠ 1`.  For `q ^ 2 = 1` the value is the module on which every
`E_i` and `F_i` acts by zero and every `K_i` by the identity. -/
noncomputable def quantumRep (q : kˣ) :
    Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
      Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  haveI := Classical.dec ((q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)
  if hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 then
    Uq.liftRootLattice (fun i => (generator k n q i).1) (fun i => (generator k n q i).2.1)
      (fun i => (generator k n q i).2.2) (generator_K_comm q) (generator_K_E q)
      (generator_K_F q) (generator_E_F q hq) (fun _ _ => generator_E_F_of_ne q)
      (fun _ _ => generator_serre_E q) (fun _ _ => generator_serre_F q)
  else
    Uq.liftRootLattice (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ _ => rfl)
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp)
      (fun i j hij => qSerre_eq_zero_of_nilpotent _
        (by
          show 1 ≤ (1 - CartanMatrix.A n i j).toNat
          simp only [CartanMatrix.A, Matrix.of_apply]
          split_ifs <;> omega)
        _ _ (mul_zero _) (by simp) (fun _ => ⟨mul_zero _, mul_zero _⟩))
      (fun i j hij => qSerre_eq_zero_of_nilpotent _
        (by
          show 1 ≤ (1 - CartanMatrix.A n i j).toNat
          simp only [CartanMatrix.A, Matrix.of_apply]
          split_ifs <;> omega)
        _ _ (mul_zero _) (by simp) (fun _ => ⟨mul_zero _, mul_zero _⟩))

/-- The element `x` of the field is the value on the oriented framed link `L` in the 3-sphere of
the invariant of links coloured by the defining representation of `sl(n + 1)`, for the parameter
`q` and its root `s`.  The unit `s` is a root of `q`, `s ^ D = q`, where `D` is the determinant
of the Cartan matrix of type `A_n`; the quantum deformation `slDefiningColour.quantumRep k n q`
of the defining representation is an irreducible module with a highest weight `wt`; and `x` is a
value of the quantum invariant `J_L (V_wt, …, V_wt)` of Reshetikhin and Turaev
(`QuantumInvariant.IsLinkValue`) of the link `L` with every component coloured by the module
of highest weight `wt`.  There is a value only when `s` is not a root of unity. -/
def IsValue (q s : kˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (x : k) :
    Prop :=
  s ^ (CartanDatum.typeA n).index = q ∧
    ∃ wt : Fin n → ℤ,
      IsLinkValue.IsHighestWeightSum (CartanDatum.typeA n) s
          (quantumRep k n (s ^ (CartanDatum.typeA n).index)) (fun _ => wt) ∧
        IsLinkValue (CartanDatum.typeA n) s L (fun _ => wt) x

end slDefiningColour

/-- The defining representation of `sl(n + 1)` over the field `k` as a colour, for a unit `q` of
`k`: the representation, the Chevalley generators, the quantum deformation and the link
invariant that it gives, in this order.

* The defining (vector, fundamental) representation `V`: the space `k ^ (n + 1)` of column
  vectors, with basis `e_0, …, e_n`, on which a matrix of `sl(n + 1)` acts by matrix
  multiplication; it is given as the homomorphism of Lie algebras from `sl(n + 1)` to the
  endomorphisms of `k ^ (n + 1)`.
* The Chevalley generators `(E_i, F_i, H_i)` of `sl(n + 1)`, for `i = 0, …, n - 1`
  (`slDefiningColour.chevalley`).  They act by `E_i e_(i + 1) = e_i`, `F_i e_i = e_(i + 1)`,
  `H_i e_i = e_i` and `H_i e_(i + 1) = -e_(i + 1)`, and by zero on the other basis vectors.
* The quantum deformation of `V` (`slDefiningColour.quantumRep`): the module of the quantum
  group of type `A_n` with parameter `q` on the same space, on which `E_i` and `F_i` act by the
  same matrices and `K_i e_j = q ^ (δ_(i, j) - δ_(i + 1, j)) e_j`.
* The invariant of links with every component coloured by `V` (`slDefiningColour.IsValue`):
  the relation between a root `s` of `q`, an oriented framed link `L` in the 3-sphere and the
  values of the invariant of Reshetikhin and Turaev of `L` with every component coloured by the
  quantum deformation of `V`.  The sources denote this invariant by `P_(n + 1)`.

The representation `V` is irreducible with highest weight the first fundamental weight, and
`e_0` is a highest weight vector; so is its quantum deformation, for `q ^ 2 ≠ 1`.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-sl3-link-homology p.2
See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-sl3-link-homology p.2
Convention: the source's sl(n) is sl(n + 1) here, any n, indices from 0; the value is (V, Chevalley generators, quantum deformation, link invariant); for q ^ 2 = 1 the deformation is by default the trivial module; links are framed, in the 3-sphere; s is a root of q, s ^ D = q, D the Cartan determinant. -/
noncomputable def slDefiningColour (q : kˣ) :
    (sl (Fin (n + 1)) k →ₗ⁅k⁆ Module.End k (Fin (n + 1) → k)) ×
      (Fin n → sl (Fin (n + 1)) k × sl (Fin (n + 1)) k × sl (Fin (n + 1)) k) ×
        (Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
          Matrix (Fin (n + 1)) (Fin (n + 1)) k) ×
          (kˣ → ∀ {m : ℕ},
            Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m →
              k → Prop) :=
  (LieModule.toEnd k (sl (Fin (n + 1)) k) (Fin (n + 1) → k), slDefiningColour.chevalley k n,
    slDefiningColour.quantumRep k n q, fun s _ L x => slDefiningColour.IsValue k n q s L x)

end QuantumInvariant
