/-
Tests of the quantum exterior powers.
-/
import Canon.QuantumGroup.ExteriorPower
import Canon.Lemmas.Supplements.QuantumGroup.ExteriorAlgebra.Powers
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Bigon
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Canon.Lemmas.ComplementaryLemmas.QuantumGroup.ExteriorAssociative

/-!
# Tests of the quantum exterior powers

Dimensions, the action on letters, the relations of the letters and the universal property of the
quotient of the tensor algebra, the values of wedge, comultiplication and the pairings for two and
three letters, the first bigon and the equivariance of the maps.
-/

namespace QuantumGroup.exteriorPower.Sanity

open TensorProduct

noncomputable section

variable {K : Type} [Field K] {n : ℕ} (q : Kˣ)

/-- The basis vector of a set of letters. -/
abbrev x {k : ℕ} (S : Finset (Fin n)) (h : S.card = k := by decide) : Subsets n k →₀ K :=
  Finsupp.single ⟨S, h⟩ 1

/-- The dimension in degree `k` is `n` over `k`. -/
theorem finrank_exteriorPower [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] (k : ℕ) :
    Module.finrank K (exteriorPower n q k).V = n.choose k := by
  change Module.finrank K (Subsets n k →₀ K) = _
  simp [Subsets, Fintype.card_finset_len]

/-- Above the top degree the representation is zero. -/
theorem finrank_exteriorPower_eq_zero [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    Module.finrank K (exteriorPower 3 q 4).V = 0 := by
  rw [finrank_exteriorPower]; rfl

section Action

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The first raising operator sends the letter `1` to the letter `0`. -/
theorem E_single :
    (exteriorPower 3 q 1).ρ (Uq.E K q (RootDatum.rootLattice (glCartan 3)) 0)
      (x {1} : Subsets 3 1 →₀ K) = (x {0} : Subsets 3 1 →₀ K) := by
  change rep 3 1 q hq.out _ _ = _
  rw [rep, Uq.liftRootLattice_E, move_single, one_smul, moved, dif_pos (by decide)]
  exact congrArg (Finsupp.single · 1) (Subtype.ext (by decide))

/-- The second raising operator kills the letter `1`. -/
theorem E_single_eq_zero :
    (exteriorPower 3 q 1).ρ (Uq.E K q (RootDatum.rootLattice (glCartan 3)) 1)
      (x {1} : Subsets 3 1 →₀ K) = (0 : Subsets 3 1 →₀ K) := by
  change rep 3 1 q hq.out _ _ = _
  rw [rep, Uq.liftRootLattice_E, move_single, one_smul, moved, dif_neg (by decide)]

/-- The first lowering operator sends the letters `0, 2` to `1, 2`. -/
theorem F_pair :
    (exteriorPower 3 q 2).ρ (Uq.F K q (RootDatum.rootLattice (glCartan 3)) 0)
      (x {0, 2} : Subsets 3 2 →₀ K) = (x {1, 2} : Subsets 3 2 →₀ K) := by
  change rep 3 2 q hq.out _ _ = _
  rw [rep, Uq.liftRootLattice_F, move_single, one_smul, moved, dif_pos (by decide)]
  exact congrArg (Finsupp.single · 1) (Subtype.ext (by decide))

/-- The torus element of the first node has the value `q` on the letter `0`. -/
theorem K_highest :
    (exteriorPower 3 q 1).ρ
        (Uq.K K q (RootDatum.rootLattice (glCartan 3)) (Finsupp.single 0 1))
      (x {0} : Subsets 3 1 →₀ K) = ((q : K) • x {0} : Subsets 3 1 →₀ K) := by
  change rep 3 1 q hq.out _ _ = _
  rw [rep, Uq.liftRootLattice_K_single]
  change diagonal 1 q _ _ = _
  rw [diagonal_single]
  simp [torusExponent, lower, upper]

/-- The torus element of the first node has the value `q⁻¹` on the letter `1`. -/
theorem K_lowest :
    (exteriorPower 3 q 1).ρ
        (Uq.K K q (RootDatum.rootLattice (glCartan 3)) (Finsupp.single 0 1))
      (x {1} : Subsets 3 1 →₀ K) = ((q⁻¹ : Kˣ) : K) • (x {1} : Subsets 3 1 →₀ K) := by
  change rep 3 1 q hq.out _ _ = _
  rw [rep, Uq.liftRootLattice_K_single]
  change diagonal 1 q _ _ = _
  rw [diagonal_single]
  simp [torusExponent, lower, upper]

end Action

section Products

/-- Letters in decreasing order multiply to the basis vector. -/
theorem wedge_decreasing :
    wedge q 1 1 ((x {1} : Subsets 2 1 →₀ K) ⊗ₜ x {0}) = x {0, 1} := by
  simp only [wedge, TensorProduct.lift.tmul, Finsupp.linearCombination_single, one_smul]
  rw [dif_pos (by decide), show ExteriorWebs.cross ({1} : Finset (Fin 2)) {0} = 0 by decide,
    pow_zero]
  exact congrArg (Finsupp.single · 1) (Subtype.ext (by decide))

/-- Letters in increasing order pick up `-q`: the relation of the quantum exterior algebra. -/
theorem wedge_increasing :
    wedge q 1 1 ((x {0} : Subsets 2 1 →₀ K) ⊗ₜ x {1}) = (-(q : K)) • x {0, 1} := by
  simp only [wedge, TensorProduct.lift.tmul, Finsupp.linearCombination_single, one_smul]
  rw [dif_pos (by decide), show ExteriorWebs.cross ({0} : Finset (Fin 2)) {1} = 1 by decide,
    pow_one, Finsupp.smul_single]
  simp

/-- A letter squares to zero. -/
theorem wedge_self :
    wedge q 1 1 ((x {1} : Subsets 2 1 →₀ K) ⊗ₜ x {1}) = 0 := by
  simp only [wedge, TensorProduct.lift.tmul, Finsupp.linearCombination_single, one_smul]
  rw [dif_neg (by decide)]

/-- The relations of the quantum exterior algebra, for any letters: `x_i x_j = -q x_j x_i` for
`i < j`, and `x_i x_i = 0`. -/
theorem wedge_letters (i j : Fin n) :
    (i < j → wedge q 1 1 ((x {i} (by simp) : Subsets n 1 →₀ K) ⊗ₜ x {j} (by simp)) =
        -(q : K) • wedge q 1 1 ((x {j} (by simp) : Subsets n 1 →₀ K) ⊗ₜ x {i} (by simp))) ∧
      wedge q 1 1 ((x {i} (by simp) : Subsets n 1 →₀ K) ⊗ₜ x {i} (by simp)) = 0 :=
  Supplements.ExteriorAlgebra.wedge_letters q i j

/-- The universal property of the tensor algebra modulo the quantum symmetric square: elements of
an algebra with the relations of the letters are the images of the letters under exactly one
family of linear maps that takes `1` to `1` and wedges to products. -/
theorem existsUnique_lift {A : Type*} [Ring A] [Algebra K A] {f : Fin n → A}
    (h : ∀ i j, i < j → f i * f j = -(q : K) • (f j * f i)) (h₀ : ∀ i, f i * f i = 0) :
    ∃! φ : (k : ℕ) → (Subsets n k →₀ K) →ₗ[K] A, φ 0 (x ∅ (by simp)) = 1 ∧
      (∀ i, φ 1 (x {i} (by simp)) = f i) ∧
      ∀ k l v w, φ (k + l) (wedge q k l (v ⊗ₜ w)) = φ k v * φ l w :=
  Supplements.ExteriorAlgebra.existsUnique_powersLift q h h₀

/-- Degree zero is a left unit. -/
theorem wedge_empty {k : ℕ} (S : Subsets n k) :
    wedge q 0 k ((x ∅ (by simp) : Subsets n 0 →₀ K) ⊗ₜ Finsupp.single S 1) =
      Finsupp.single (⟨S.1, by rw [S.2, Nat.zero_add]⟩ : Subsets n (0 + k)) 1 := by
  simp only [wedge, TensorProduct.lift.tmul, Finsupp.linearCombination_single, one_smul]
  rw [dif_pos (by simp), ExteriorWebs.cross_empty_left, pow_zero]
  exact congrArg (Finsupp.single · 1) (Subtype.ext (by simp))

/-- The product is associative: the two products of three factors have the same coefficient at every
set of letters. -/
theorem wedge_wedge {k l m : ℕ} (u : Subsets n k →₀ K) (v : Subsets n l →₀ K)
    (w : Subsets n m →₀ K) (S : Subsets n (k + l + m)) :
    wedge q (k + l) m (wedge q k l (u ⊗ₜ v) ⊗ₜ w) S =
      wedge q k (l + m) (u ⊗ₜ wedge q l m (v ⊗ₜ w)) ⟨S.1, S.2.trans (add_assoc k l m)⟩ :=
  QuantumExteriorLaws.wedge_assoc q u v w S.1 S.2

/-- The splitting is coassociative: a set of letters splits into three parts in one way. -/
theorem comultiply_comultiply {k l m : ℕ} (S : Subsets n (k + l + m)) :
    TensorProduct.assoc K _ _ _ ((comultiply q k l).rTensor _
        (comultiply q (k + l) m (Finsupp.single S 1))) =
      (comultiply q l m).lTensor _ (comultiply q k (l + m)
        (Finsupp.single ⟨S.1, S.2.trans (add_assoc k l m)⟩ 1)) :=
  QuantumExteriorLaws.comultiply_coassoc q S.1 S.2

/-- The part of degree zero splits off with coefficient one, on either side. -/
theorem comultiply_zero {k : ℕ} (S : Subsets n k) :
    comultiply q 0 k (Finsupp.single ⟨S.1, S.2.trans (zero_add k).symm⟩ 1) =
        (x ∅ (by simp) : Subsets n 0 →₀ K) ⊗ₜ[K] Finsupp.single S (1 : K) ∧
      comultiply q k 0 (Finsupp.single S 1) =
        Finsupp.single S (1 : K) ⊗ₜ[K] (x ∅ (by simp) : Subsets n 0 →₀ K) := by
  constructor
  · simp only [comultiply, Finsupp.linearCombination_single, one_smul]
    rw [Fintype.sum_eq_single (⟨∅, rfl⟩ : Subsets n 0) fun T hT =>
      absurd (Subtype.ext (Finset.card_eq_zero.1 T.2)) hT]
    simp
  · simp only [comultiply, Finsupp.linearCombination_single, one_smul]
    rw [Fintype.sum_eq_single S fun T hT => dif_neg fun h =>
      hT (Subtype.ext (Finset.eq_of_subset_of_card_le h (S.2.trans T.2.symm).le))]
    simp

/-- The splitting of the top vector of two letters. -/
theorem comultiply_top :
    comultiply q 1 1 (x {0, 1} : Subsets 2 (1 + 1) →₀ K) =
      (-1 : K) • ((x {0} : Subsets 2 1 →₀ K) ⊗ₜ[K] (x {1} : Subsets 2 1 →₀ K)) +
        ((q⁻¹ : Kˣ) : K) • ((x {1} : Subsets 2 1 →₀ K) ⊗ₜ[K] (x {0} : Subsets 2 1 →₀ K)) := by
  have hu : (Finset.univ : Finset (Subsets 2 1)) = {⟨{0}, by decide⟩, ⟨{1}, by decide⟩} := by
    decide
  simp only [comultiply, Finsupp.linearCombination_single, one_smul, hu]
  rw [Finset.sum_pair (by decide), dif_pos (by decide), dif_pos (by decide)]
  simp only [show (({0, 1} : Finset (Fin 2)) \ {0}) = {1} by decide,
    show (({0, 1} : Finset (Fin 2)) \ {1}) = {0} by decide,
    show ExteriorWebs.cross ({1} : Finset (Fin 2)) {0} = 0 by decide,
    show ExteriorWebs.cross ({0} : Finset (Fin 2)) {1} = 1 by decide]
  simp [smul_add]
  module

/-- Splitting and wedging two letters gives `q + q⁻¹`. -/
theorem wedge_comultiply :
    wedge q 1 1 (comultiply q 1 1 (x {0, 1} : Subsets 2 (1 + 1) →₀ K)) =
      ((q : K) + ((q⁻¹ : Kˣ) : K)) • x {0, 1} := by
  rw [comultiply_top, map_add, map_smul, map_smul, wedge_increasing, wedge_decreasing]
  module

/-- The pairing of complementary degrees for two letters. -/
theorem complementPairing_values :
    complementPairing q 1 1 (x {0} : Subsets 2 1 →₀ K) (x {1}) = -(q : K) ∧
      complementPairing q 1 1 (x {1} : Subsets 2 1 →₀ K) (x {0}) = 1 ∧
      complementPairing q 1 1 (x {1} : Subsets 2 1 →₀ K) (x {1}) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [complementPairing, Finsupp.linearCombination_single, one_smul]
  · rw [if_pos (by decide), show ExteriorWebs.cross ({0} : Finset (Fin 2)) {1} = 1 by decide,
      pow_one]
  · rw [if_pos (by decide), show ExteriorWebs.cross ({1} : Finset (Fin 2)) {0} = 0 by decide,
      pow_zero]
  · rw [if_neg (by decide)]

/-- The pairing asks the letters only to be disjoint: its values on two letters of three. -/
theorem complementPairing_three :
    complementPairing q 1 1 (x {0} : Subsets 3 1 →₀ K) (x {2}) = -(q : K) ∧
      complementPairing q 1 1 (x {2} : Subsets 3 1 →₀ K) (x {0}) = 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [complementPairing, Finsupp.linearCombination_single, one_smul]
  · rw [if_pos (by decide), show ExteriorWebs.cross ({0} : Finset (Fin 3)) {2} = 1 by decide,
      pow_one]
  · rw [if_pos (by decide), show ExteriorWebs.cross ({2} : Finset (Fin 3)) {0} = 0 by decide,
      pow_zero]

/-- In any pair of degrees the pairing adds up the coefficients of the wedge. -/
theorem complementPairing_eq_sum_wedge {k l : ℕ} (v : Subsets n k →₀ K) (w : Subsets n l →₀ K) :
    complementPairing q k l v w =
      Finsupp.linearCombination K (fun _ => (1 : K)) (wedge q k l (v ⊗ₜ w)) := by
  have e : complementPairing (n := n) q k l = (TensorProduct.curry (wedge q k l)).compr₂
      (Finsupp.linearCombination K fun _ => (1 : K)) := by
    refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring <| Finsupp.lhom_ext' fun T =>
      LinearMap.ext_ring ?_
    simp only [complementPairing, wedge, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, LinearMap.compr₂_apply, TensorProduct.curry_apply,
      TensorProduct.lift.tmul]
    split_ifs <;> simp
  rw [e]
  rfl

/-- The pivotal pairing has the value of the torus element `K_{2ρ}` on two letters. -/
theorem pivotPairing_values :
    pivotPairing q 1 ((x {0} : Subsets 2 1 →₀ K) ⊗ₜ Finsupp.lapply ⟨{0}, by decide⟩) = (q : K) ∧
      pivotPairing q 1 ((x {1} : Subsets 2 1 →₀ K) ⊗ₜ Finsupp.lapply ⟨{1}, by decide⟩) =
        ((q⁻¹ : Kˣ) : K) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [pivotPairing, pivotValue, TensorProduct.lift.tmul,
      Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply, Module.Dual.eval_apply,
      Finsupp.lapply_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [show ExteriorWebs.cross ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))ᶜ = 1 by decide]
    norm_num
  · rw [show ExteriorWebs.cross ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2))ᶜ = 0 by decide]
    norm_num

/-- The letter `0` among three has pivotal value `q ^ 2`. -/
theorem pivotPairing_three :
    pivotPairing q 1 ((x {0} : Subsets 3 1 →₀ K) ⊗ₜ Finsupp.lapply ⟨{0}, by decide⟩) =
      (q : K) ^ 2 := by
  simp only [pivotPairing, pivotValue, TensorProduct.lift.tmul,
    Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply, Module.Dual.eval_apply,
    Finsupp.lapply_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [show ExteriorWebs.cross ({0} : Finset (Fin 3)) ({0} : Finset (Fin 3))ᶜ = 2 by decide]
  norm_num [zpow_natCast]

/-- The right cap is the left one, plain evaluation, after the pivotal isomorphism. -/
theorem pivotPairing_tmul {k : ℕ} (v : Subsets n k →₀ K)
    (φ : Module.Dual K (Subsets n k →₀ K)) :
    pivotPairing q k (v ⊗ₜ φ) =
      contractLeft K (Subsets n k →₀ K) (φ ⊗ₜ pivotEnd k q v) := by
  rw [pivotPairing_eq]
  rfl

/-- On three letters the pivotal isomorphism is the action of `K_{2ρ} = K_1 ^ 2 K_2 ^ 2`. -/
theorem pivotPairing_eq_twoRho [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] {k : ℕ}
    (v : Subsets 3 k →₀ K) (φ : Module.Dual K (Subsets 3 k →₀ K)) :
    pivotPairing q k (v ⊗ₜ φ) =
      φ ((exteriorPower 3 q k).ρ (Uq.K K q (RootDatum.rootLattice (glCartan 3))
        (Finsupp.single 0 1 + Finsupp.single 0 1 +
          (Finsupp.single 1 1 + Finsupp.single 1 1))) v) := by
  rw [pivotPairing_tmul, contractLeft_apply]
  change φ _ = φ (rep 3 k q hq.out _ v)
  simp only [← Uq.K_mul_K, map_mul, rep, Uq.liftRootLattice_K_single]
  refine congrArg φ (LinearMap.congr_fun (Finsupp.lhom_ext fun S c => ?_) v)
  simp only [pivotEnd, torusUnit, Module.End.mul_apply, diagonal_single, mul_assoc,
    ← Units.val_mul, ← zpow_add]
  congr 4
  have h : ∀ T : Finset (Fin 3), ExteriorWebs.pivotExp T =
      torusExponent (1 : Fin (3 - 1)) T + (torusExponent (1 : Fin (3 - 1)) T +
        (torusExponent (0 : Fin (3 - 1)) T + torusExponent (0 : Fin (3 - 1)) T)) := by decide
  rw [h S.1]
  ring

/-- The loop through the pivotal copairing has the value `q + q⁻¹` on two letters. -/
theorem contractLeft_pivotCopairing :
    contractLeft K (Subsets 2 1 →₀ K) (pivotCopairing q 1 (1 : K)) =
      (q : K) + ((q⁻¹ : Kˣ) : K) := by
  have hu : (Finset.univ : Finset (Subsets 2 1)) = {⟨{0}, by decide⟩, ⟨{1}, by decide⟩} := by
    decide
  simp only [pivotCopairing, LinearMap.toSpanSingleton_apply, one_smul, hu, map_sum, map_smul,
    contractLeft_apply, Finsupp.lapply_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [Finset.sum_pair (by decide)]
  simp only [pivotValue, show ExteriorWebs.cross ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))ᶜ = 1
      by decide,
    show ExteriorWebs.cross ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2))ᶜ = 0 by decide]
  norm_num [add_comm]

/-- The zigzag of the copairing and the pairing through the pivotal element is the identity. -/
theorem pivot_zigzag {k : ℕ} (S : Subsets n k) :
    TensorProduct.lid K (Subsets n k →₀ K)
        (TensorProduct.map (pivotPairing q k) LinearMap.id
          ((TensorProduct.assoc K _ _ _).symm
            (Finsupp.single S (1 : K) ⊗ₜ[K] pivotCopairing q k (1 : K)))) =
      Finsupp.single S 1 := by
  simp [pivotPairing, pivotCopairing, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    Finsupp.single_apply]

/-- The wedge commutes with the raising operator, whose coproduct is `E ⊗ K + 1 ⊗ E`, on the
square of the letter `1`. -/
theorem wedge_E_square [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    wedge q 1 1 ((Hopf.FDRep.tensor (exteriorPower 2 q 1) (exteriorPower 2 q 1)).ρ
        (Uq.E K q (RootDatum.rootLattice (glCartan 2)) 0)
        ((x {1} : Subsets 2 1 →₀ K) ⊗ₜ[K] (x {1} : Subsets 2 1 →₀ K))) = 0 := by
  change wedge q 1 1 (Hopf.tensorRep (rep 2 1 q hq.out) (rep 2 1 q hq.out) _ _) = _
  rw [Hopf.tensorRep_of_comul_eq (rep 2 1 q hq.out) (rep 2 1 q hq.out)
    ((Uq.uniqueHopfAlgebra K q
      (RootDatum.rootLattice (glCartan 2))).default.2.2.2 (0 : Fin 1)).1]
  have hk : (RootDatum.rootLattice (glCartan 2)).root (0 : Fin 1) =
      Finsupp.single 0 1 := rfl
  simp only [hk, rep, Uq.liftRootLattice_E, Uq.liftRootLattice_K_single]
  have hm : (moved 1 (lower (n := 2) 0) (upper (n := 2) 0) ⟨{1}, by decide⟩ :
      Subsets 2 1 →₀ K) = x {0} := by
    rw [moved, dif_pos (by decide)]
    exact congrArg (Finsupp.single · 1) (Subtype.ext (by decide))
  change wedge q 1 1 (move 1 (lower (n := 2) 0) (upper (n := 2) 0) (x {1} : Subsets 2 1 →₀ K)
    ⊗ₜ[K] diagonal 1 q _ (x {1} : Subsets 2 1 →₀ K) + (x {1} : Subsets 2 1 →₀ K) ⊗ₜ[K]
      move 1 (lower (n := 2) 0) (upper (n := 2) 0) (x {1} : Subsets 2 1 →₀ K)) = _
  rw [move_single, one_smul, hm]
  rw [diagonal_single, show torusExponent (n := 2) 0 ({1} : Finset (Fin 2)) = -1 by decide,
    map_add, wedge_decreasing]
  have hs : (Finsupp.single (⟨{1}, by decide⟩ : Subsets 2 1) (1 * ((q ^ (-1 : ℤ) : Kˣ) : K))) =
      ((q⁻¹ : Kˣ) : K) • (x {1} : Subsets 2 1 →₀ K) := by simp
  rw [hs, TensorProduct.tmul_smul, map_smul, wedge_increasing, smul_smul]
  simp

/-- Wedge, splitting and the pairing of complementary degrees are maps of representations. -/
theorem isRepHom_maps [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] (k l : ℕ) :
    Hopf.IsRepHom (Hopf.tensorRep (exteriorPower n q k).ρ (exteriorPower n q l).ρ)
        (exteriorPower n q (k + l)).ρ (wedge q k l) ∧
      Hopf.IsRepHom (exteriorPower n q (k + l)).ρ
        (Hopf.tensorRep (exteriorPower n q k).ρ (exteriorPower n q l).ρ) (comultiply q k l) ∧
      (k + l = n → Hopf.IsRepHom (exteriorPower n q k).ρ (Hopf.dualRep (exteriorPower n q l).ρ)
        (complementPairing q k l)) :=
  ⟨isRepHom_wedge k l q, isRepHom_comultiply k l q, isRepHom_complementPairing k l q⟩

/-- The pairing and copairing through the pivotal element are maps of representations. -/
theorem isRepHom_pivot [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] (k : ℕ) :
    Hopf.IsRepHom (Hopf.tensorRep (exteriorPower n q k).ρ (Hopf.dualRep (exteriorPower n q k).ρ))
        (Hopf.trivialRep K (Uq K q (RootDatum.rootLattice (CartanDatum.typeA (n - 1)))))
        (pivotPairing q k) ∧
      Hopf.IsRepHom (Hopf.trivialRep K (Uq K q (RootDatum.rootLattice (CartanDatum.typeA (n - 1)))))
        (Hopf.tensorRep (Hopf.dualRep (exteriorPower n q k).ρ) (exteriorPower n q k).ρ)
        (pivotCopairing q k) :=
  ⟨isRepHom_pivotPairing k q, isRepHom_pivotCopairing k q⟩

/-- The pair of the first two of four letters has pivotal value `q ^ 4` at `q = 2`. -/
theorem pivotValue_four :
    ((pivotValue (Units.mk0 (2 : ℚ) two_ne_zero) 2 (⟨{0, 1}, by decide⟩ : Subsets 4 2) : ℚˣ) : ℚ) =
      16 := by
  rw [pivotValue, show ExteriorWebs.cross ({0, 1} : Finset (Fin 4)) ({0, 1} : Finset (Fin 4))ᶜ = 4 by
    decide]
  norm_num [zpow_natCast]

/-- Splitting and wedging back multiplies by the Gaussian binomial `k + l` over `k`. -/
theorem wedge_comultiply_eq {k l : ℕ} (S : Subsets n (k + l)) :
    wedge q k l (comultiply q k l (Finsupp.single S 1)) =
      qBinomial q (k + l) k • Finsupp.single S 1 := by
  refine toWedge_injective (k + l) ?_
  rw [toWedge_wedge, toWedge_comultiply, map_smul, toWedge_single]
  exact (ExteriorWebs.mul_split q k S.1).trans (by rw [S.2]; rfl)

/-- The pivotal value of the letter `0` of two at `q = 2` is `2`. -/
theorem pivotValue_two :
    ((pivotValue (Units.mk0 (2 : ℚ) two_ne_zero) 1 (⟨{0}, by decide⟩ : Subsets 2 1) : ℚˣ) : ℚ) =
      2 := by
  rw [pivotValue, show ExteriorWebs.cross ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))ᶜ = 1 by
    decide]
  norm_num

end Products

end

end QuantumGroup.exteriorPower.Sanity
