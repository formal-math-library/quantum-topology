import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Basis
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerRow
import Canon.Other.Proofs.Skein.Stated.Bigon
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Two copies of the quantum coordinate algebra with the exchange rule of a triangle

Matrix entries satisfying the two cup identities of a biangle give a map out of
`O_q(SL(2))` at `q = ω⁴`. The crossing weights give a matrix valued map `exchange` of this algebra,
and with it two copies of the algebra act on its tensor square: the first by multiplication on
the first factor, the second on both. They satisfy the rule by which two corner arcs with a common
side exchange their heights, and the product of an element of each copy sends `1 ⊗ 1` to the
tensor of the two elements.
-/

noncomputable section

open Finset TensorProduct

namespace Canon.QuantumTrace

open CoordinateSL2 (gen)
open Skein.BigonSkeinAlgebra (standardEntry)

variable {R : Type*} [CommRing R] (ω : Rˣ)

section Lift

variable {A : Type*} [Ring A] [Algebra R A]

/-- A two by two matrix of elements satisfying the cup identities on rows and on columns
satisfies the relations of `O_q(SL(2))` at `q = ω⁴`. -/
theorem rel_of_cupWeight (g : ℤˣ → ℤˣ → A)
    (hr : ∀ p q, ∑ a, ∑ b, cupWeight ω a b • (g p a * g q b) = cupWeight ω p q • (1 : A))
    (hl : ∀ p q, ∑ a, ∑ b, cupWeight ω a b • (g a p * g b q) = cupWeight ω p q • (1 : A))
    ⦃x y : A⦄ (h : CoordinateSL2.Rel (ω ^ 4) (g 1 1) (g 1 (-1)) (g (-1) 1) (g (-1) (-1)) x y) :
    x = y := by
  have hω := ω.mul_inv
  have r₁ := hr 1 1
  have r₂ := hr 1 (-1)
  have r₃ := hr (-1) 1
  have r₄ := hr (-1) (-1)
  have l₁ := hl 1 1
  have l₂ := hl 1 (-1)
  have l₄ := hl (-1) (-1)
  simp [cupWeight] at r₁ r₂ r₃ r₄ l₁ l₂ l₄
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linear_combination (norm := (match_scalars <;> grind)) (-(ω : R) ^ 5) • l₁
  · linear_combination (norm := (match_scalars <;> grind)) (-(ω : R) ^ 5) • l₄
  · linear_combination (norm := (match_scalars <;> grind)) (-(ω : R) ^ 5) • r₁
  · linear_combination (norm := (match_scalars <;> grind)) (-(ω : R) ^ 5) • r₄
  · linear_combination (norm := (match_scalars <;> grind)) (-(ω : R) ^ 5) • l₂ +
      (ω : R) ^ 5 • r₂
  · linear_combination (norm := (match_scalars <;> grind)) (ω : R) • r₂
  · linear_combination (norm := (match_scalars <;> grind)) (-(ω : R) ^ 5) • r₃ +
      (-(ω : R) ^ 9) • l₂ + (ω : R) ^ 9 • r₂

/-- The map out of `O_q(SL(2))`, `q = ω⁴`, given by entries satisfying the cup identities. -/
def cupLift (g : ℤˣ → ℤˣ → A)
    (hr : ∀ p q, ∑ a, ∑ b, cupWeight ω a b • (g p a * g q b) = cupWeight ω p q • (1 : A))
    (hl : ∀ p q, ∑ a, ∑ b, cupWeight ω a b • (g a p * g b q) = cupWeight ω p q • (1 : A)) :
    CoordinateSL2 (ω ^ 4) →ₐ[R] A :=
  CoordinateSL2.lift _ _ _ _ (rel_of_cupWeight ω g hr hl)

/-- The map of `cupLift` sends the standard entries to the given ones. -/
@[simp] theorem cupLift_standardEntry (g : ℤˣ → ℤˣ → A) {hr hl} (p q : ℤˣ) :
    cupLift ω g hr hl (standardEntry _ p q) = g p q := by
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [cupLift, standardEntry, CoordinateSL2.values]

end Lift

/-- The standard entries satisfy the cup identity on rows. -/
theorem sum_cupWeight_standardEntry_right (p q : ℤˣ) :
    ∑ a, ∑ b, cupWeight ω a b • (standardEntry (ω ^ 4) p a * standardEntry (ω ^ 4) q b) =
      cupWeight ω p q • (1 : CoordinateSL2 (ω ^ 4)) := by
  have hω := ω.mul_inv
  have db := CoordinateSL2.eq_of_rel (q := ω ^ 4) .d_b
  have ba := CoordinateSL2.eq_of_rel (q := ω ^ 4) .b_a
  have dc := CoordinateSL2.eq_of_rel (q := ω ^ 4) .d_c
  have cb := CoordinateSL2.eq_of_rel (q := ω ^ 4) .c_b
  have ad := CoordinateSL2.eq_of_rel (q := ω ^ 4) .a_d
  have da := CoordinateSL2.eq_of_rel (q := ω ^ 4) .d_a
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [standardEntry, cupWeight, ba, dc, cb, ad, da, smul_smul]
  all_goals match_scalars
  all_goals grind

/-- The standard entries satisfy the cup identity on columns. -/
theorem sum_cupWeight_standardEntry_left (p q : ℤˣ) :
    ∑ a, ∑ b, cupWeight ω a b • (standardEntry (ω ^ 4) a p * standardEntry (ω ^ 4) b q) =
      cupWeight ω p q • (1 : CoordinateSL2 (ω ^ 4)) := by
  have hω := ω.mul_inv
  have ca := CoordinateSL2.eq_of_rel (q := ω ^ 4) .c_a
  have db := CoordinateSL2.eq_of_rel (q := ω ^ 4) .d_b
  have cb := CoordinateSL2.eq_of_rel (q := ω ^ 4) .c_b
  have ad := CoordinateSL2.eq_of_rel (q := ω ^ 4) .a_d
  have da := CoordinateSL2.eq_of_rel (q := ω ^ 4) .d_a
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [standardEntry, cupWeight, ca, db, cb, ad, da, smul_smul]
  all_goals match_scalars
  all_goals grind

/-- Two crossings slide past a cup at the signs of the strands passed. -/
theorem sum_cupWeight_crossWeight_strand (i j x y : ℤˣ) :
    ∑ a, ∑ b, ∑ c, cupWeight ω a b * (crossWeight ω true x c i a * crossWeight ω true y j c b) =
      (if i = j then cupWeight ω x y else 0) ∧
    ∑ a, ∑ b, ∑ c, cupWeight ω a b * (crossWeight ω true a c i x * crossWeight ω true b j c y) =
      (if i = j then cupWeight ω x y else 0) := by
  have hω := ω.mul_inv
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl <;>
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    constructor <;>
    simp [crossWeight, cupWeight, capWeight, smoothingWeight] <;> grind

/-- A strand slides past a cup at the signs of the cup. -/
theorem sum_cupWeight_crossWeight_cup (i j x y : ℤˣ) :
    ∑ a, ∑ b, ∑ t, cupWeight ω a b * (crossWeight ω true t j b y * crossWeight ω true x i a t) =
      (if x = y then cupWeight ω i j else 0) ∧
    ∑ a, ∑ b, ∑ t, cupWeight ω a b * (crossWeight ω true t b j y * crossWeight ω true x a i t) =
      (if x = y then cupWeight ω i j else 0) := by
  have hω := ω.mul_inv
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl <;>
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    constructor <;>
    simp [crossWeight, cupWeight, capWeight, smoothingWeight] <;> grind

/-- An induction principle on the standard entries. -/
theorem standardEntry_induction {C : CoordinateSL2 (ω ^ 4) → Prop}
    (scalar : ∀ r : R, C (algebraMap R (CoordinateSL2 (ω ^ 4)) r))
    (entry : ∀ p q, C (standardEntry (ω ^ 4) p q)) (add : ∀ x y, C x → C y → C (x + y))
    (mul : ∀ x y, C x → C y → C (x * y)) (z : CoordinateSL2 (ω ^ 4)) : C z := by
  obtain ⟨f, rfl⟩ : ∃ f, CoordinateSL2.mk (ω ^ 4) f = z :=
    RingQuot.mkAlgHom_surjective R (CoordinateSL2.freeRel (ω ^ 4)) z
  induction f using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact scalar r
  | grade1 e =>
    obtain rfl | rfl | rfl | rfl := e.eq_or
    exacts [by simpa [standardEntry, gen] using entry 1 1,
      by simpa [standardEntry, gen] using entry 1 (-1),
      by simpa [standardEntry, gen] using entry (-1) 1,
      by simpa [standardEntry, gen] using entry (-1) (-1)]
  | mul f g hf hg => rw [map_mul]; exact mul _ _ hf hg
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg

/-- The matrix at an entry through which it passes the entries of another matrix. -/
def exchangeEntry (y q : ℤˣ) : Matrix ℤˣ ℤˣ (CoordinateSL2 (ω ^ 4)) :=
  Matrix.of fun p b => ∑ a, crossWeight ω true a b p q • standardEntry (ω ^ 4) y a

/-- The exchange map: how an element of one copy of the algebra passes an entry of the other. -/
def exchange : CoordinateSL2 (ω ^ 4) →ₐ[R] Matrix ℤˣ ℤˣ (CoordinateSL2 (ω ^ 4)) :=
  cupLift ω (exchangeEntry ω)
    (fun p q => by
      ext i j
      calc (∑ a, ∑ b, cupWeight ω a b • (exchangeEntry ω p a * exchangeEntry ω q b)) i j
          = ∑ x, ∑ y, (∑ a, ∑ b, ∑ c, cupWeight ω a b *
              (crossWeight ω true x c i a * crossWeight ω true y j c b)) •
                (standardEntry (ω ^ 4) p x * standardEntry (ω ^ 4) q y) := by
            simp [exchangeEntry, Matrix.mul_apply, mul_add, add_mul, smul_add, smul_smul,
              add_smul]
            match_scalars <;> ring
        _ = _ := by
            simp only [(sum_cupWeight_crossWeight_strand ω i j _ _).1]
            by_cases hij : i = j
            · subst hij
              simp only [if_true, sum_cupWeight_standardEntry_right]
              simp
            · simp [hij])
    (fun p q => by
      ext i j
      calc (∑ a, ∑ b, cupWeight ω a b • (exchangeEntry ω a p * exchangeEntry ω b q)) i j
          = ∑ x, ∑ y, (∑ c, crossWeight ω true x c i p * crossWeight ω true y j c q) •
              ∑ a, ∑ b, cupWeight ω a b •
                (standardEntry (ω ^ 4) a x * standardEntry (ω ^ 4) b y) := by
            simp [exchangeEntry, Matrix.mul_apply, mul_add, add_mul, smul_add, smul_smul,
              add_smul, mul_comm]
            abel
        _ = (∑ x, ∑ y, ∑ c, cupWeight ω x y *
              (crossWeight ω true x c i p * crossWeight ω true y j c q)) •
                (1 : CoordinateSL2 (ω ^ 4)) := by
            simp only [sum_cupWeight_standardEntry_left, sum_smul, smul_smul, sum_mul,
              mul_comm (cupWeight ω _ _)]
        _ = _ := by
            rw [(sum_cupWeight_crossWeight_strand ω i j p q).2]
            by_cases hij : i = j
            · subst hij
              simp
            · simp [hij])

/-- The exchange map on an entry. -/
theorem exchange_standardEntry (y q p b : ℤˣ) :
    exchange ω (standardEntry (ω ^ 4) y q) p b =
      ∑ a, crossWeight ω true a b p q • standardEntry (ω ^ 4) y a := by
  simp [exchange, exchangeEntry]

/-- An element passing a cup of the other copy is unchanged. -/
theorem sum_cupWeight_exchange (z : CoordinateSL2 (ω ^ 4)) (p q : ℤˣ) :
    ∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω z b q) a p = cupWeight ω p q • z ∧
    ∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω z q b) p a = cupWeight ω p q • z := by
  induction z using standardEntry_induction ω generalizing p q with
  | scalar r =>
    simp only [AlgHom.commutes, Matrix.algebraMap_matrix_apply, apply_ite (exchange ω), map_zero]
    constructor <;>
      rcases Int.units_eq_one_or p with rfl | rfl <;>
      rcases Int.units_eq_one_or q with rfl | rfl <;>
      simp [Matrix.algebraMap_matrix_apply, cupWeight]
  | entry y k =>
    refine ⟨?_, ?_⟩
    · calc _ = ∑ x, (∑ a, ∑ b, ∑ t, cupWeight ω a b *
            (crossWeight ω true t q b k * crossWeight ω true x p a t)) •
              standardEntry (ω ^ 4) y x := by
            simp [exchange_standardEntry, Matrix.add_apply, Matrix.smul_apply, smul_add,
              smul_smul, add_smul]
            match_scalars <;> ring
        _ = _ := by
            simp only [(sum_cupWeight_crossWeight_cup ω p q _ _).1, ite_smul, zero_smul,
              sum_ite_eq', mem_univ, if_true]
    · calc _ = ∑ x, (∑ a, ∑ b, ∑ t, cupWeight ω a b *
            (crossWeight ω true t b q k * crossWeight ω true x a p t)) •
              standardEntry (ω ^ 4) y x := by
            simp [exchange_standardEntry, Matrix.add_apply, Matrix.smul_apply, smul_add,
              smul_smul, add_smul]
            match_scalars <;> ring
        _ = _ := by
            simp only [(sum_cupWeight_crossWeight_cup ω p q _ _).2, ite_smul, zero_smul,
              sum_ite_eq', mem_univ, if_true]
  | mul x y hx hy =>
    rw [map_mul]
    refine ⟨?_, ?_⟩
    · calc _ = ∑ d, ∑ e, (∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω x b d) a e) *
            exchange ω (exchange ω y d q) e p := by
            simp [Matrix.mul_apply, Matrix.add_apply, add_mul, smul_add]
            abel
        _ = x * ∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω y b q) a p := by
            simp only [(hx _ _).1, smul_mul_assoc, mul_smul_comm, mul_sum]
            exact sum_comm
        _ = _ := by rw [(hy p q).1, mul_smul_comm]
    · calc _ = ∑ d, ∑ e, exchange ω (exchange ω x q d) p e *
            (∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω y d b) e a) := by
            simp [Matrix.mul_apply, Matrix.add_apply, mul_add, smul_add]
            abel
        _ = (∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω x q b) p a) * y := by
            simp only [(hy _ _).2, smul_mul_assoc, mul_smul_comm, sum_mul]
            exact sum_comm
        _ = _ := by rw [(hx p q).2, smul_mul_assoc]
  | add x y hx hy =>
    constructor <;>
      simp only [map_add, Matrix.add_apply, smul_add, sum_add_distrib, hx, hy]

/-- The first copy of the algebra, multiplying in the first factor. -/
def squareLeft : CoordinateSL2 (ω ^ 4) →ₐ[R]
    Module.End R (CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)) :=
  (Module.End.rTensorAlgHom R (CoordinateSL2 (ω ^ 4)) (CoordinateSL2 (ω ^ 4))).comp
    (Algebra.lmul R (CoordinateSL2 (ω ^ 4)))

/-- The first copy on a simple tensor. -/
@[simp] theorem squareLeft_tmul (x z w : CoordinateSL2 (ω ^ 4)) :
    squareLeft ω x (z ⊗ₜ w) = (x * z) ⊗ₜ w := rfl

/-- An entry of the second copy. -/
def squareEntry (p x : ℤˣ) : Module.End R (CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)) :=
  ∑ b, TensorProduct.map
    ((LinearMap.proj b).comp ((LinearMap.proj p).comp (exchange ω).toLinearMap))
    (Algebra.lmul R (CoordinateSL2 (ω ^ 4)) (standardEntry (ω ^ 4) b x))

/-- An entry of the second copy on a simple tensor. -/
theorem squareEntry_tmul (p x : ℤˣ) (z w : CoordinateSL2 (ω ^ 4)) :
    squareEntry ω p x (z ⊗ₜ w) = ∑ b, exchange ω z p b ⊗ₜ (standardEntry (ω ^ 4) b x * w) := by
  simp only [squareEntry, LinearMap.sum_apply, TensorProduct.map_tmul]
  rfl

/-- The second copy of the algebra. -/
def squareRight : CoordinateSL2 (ω ^ 4) →ₐ[R]
    Module.End R (CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)) :=
  cupLift ω (squareEntry ω)
    (fun p q => TensorProduct.ext' fun z w => by
      calc (∑ a, ∑ b, cupWeight ω a b • (squareEntry ω p a * squareEntry ω q b)) (z ⊗ₜ w)
          = ∑ c, ∑ d, exchange ω (exchange ω z q d) p c ⊗ₜ[R]
              ((∑ a, ∑ b, cupWeight ω a b •
                (standardEntry (ω ^ 4) c a * standardEntry (ω ^ 4) d b)) * w) := by
            simp [squareEntry_tmul, tmul_add, add_mul, tmul_smul, mul_assoc, smul_add]
            abel
        _ = (∑ c, ∑ d, cupWeight ω c d • exchange ω (exchange ω z q d) p c) ⊗ₜ[R] w := by
            simp only [sum_cupWeight_standardEntry_right, smul_mul_assoc, one_mul, tmul_smul,
              sum_tmul, smul_tmul']
        _ = _ := by rw [(sum_cupWeight_exchange ω z p q).2]; rfl)
    (fun p q => TensorProduct.ext' fun z w => by
      calc (∑ a, ∑ b, cupWeight ω a b • (squareEntry ω a p * squareEntry ω b q)) (z ⊗ₜ w)
          = ∑ c, ∑ d, (∑ a, ∑ b, cupWeight ω a b • exchange ω (exchange ω z b d) a c) ⊗ₜ[R]
              (standardEntry (ω ^ 4) c p * standardEntry (ω ^ 4) d q * w) := by
            simp [squareEntry_tmul, add_tmul, smul_add, mul_assoc, ← smul_tmul']
            abel
        _ = z ⊗ₜ[R] ((∑ c, ∑ d, cupWeight ω c d •
              (standardEntry (ω ^ 4) c p * standardEntry (ω ^ 4) d q)) * w) := by
            simp only [(sum_cupWeight_exchange ω z _ _).1, smul_tmul, tmul_sum, sum_mul,
              smul_mul_assoc]
        _ = _ := by
            rw [sum_cupWeight_standardEntry_left, smul_mul_assoc, one_mul, tmul_smul]; rfl)

/-- The second copy on an entry. -/
theorem squareRight_standardEntry (p x : ℤˣ) :
    squareRight ω (standardEntry (ω ^ 4) p x) = squareEntry ω p x := cupLift_standardEntry ω _ _ _

/-- The rule by which two corner arcs with a common side exchange their heights. -/
theorem squareRight_mul_squareLeft (p q x y : ℤˣ) :
    squareRight ω (standardEntry (ω ^ 4) p x) * squareLeft ω (standardEntry (ω ^ 4) y q) =
      ∑ a, ∑ b, crossWeight ω true a b p q •
        (squareLeft ω (standardEntry (ω ^ 4) y a) * squareRight ω (standardEntry (ω ^ 4) b x)) := by
  refine TensorProduct.ext' fun z w => ?_
  simp only [squareRight_standardEntry, Module.End.mul_apply, squareLeft_tmul, squareEntry_tmul,
    map_mul, Matrix.mul_apply, exchange_standardEntry, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, smul_sum, sum_mul, sum_tmul, smul_mul_assoc, smul_tmul']
  rw [sum_comm]
  refine (sum_congr rfl fun c _ => sum_comm).trans ?_
  exact sum_comm

/-- The second copy sends `1 ⊗ 1` to the element in the second factor. -/
theorem squareRight_one_tmul (y w : CoordinateSL2 (ω ^ 4)) :
    squareRight ω y (1 ⊗ₜ w) = 1 ⊗ₜ (y * w) := by
  induction y using standardEntry_induction ω generalizing w with
  | scalar r => simp [Algebra.algebraMap_eq_smul_one, tmul_smul]
  | entry p x =>
    rw [squareRight_standardEntry, squareEntry_tmul, map_one]
    rcases Int.units_eq_one_or p with rfl | rfl <;> simp
  | mul f g hf hg => simp only [map_mul, Module.End.mul_apply, hg, hf, mul_assoc]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, add_mul, tmul_add]

/-- An element of each copy sends `1 ⊗ 1` to their tensor. -/
theorem squareLeft_mul_squareRight_one (x y : CoordinateSL2 (ω ^ 4)) :
    (squareLeft ω x * squareRight ω y) (1 ⊗ₜ 1) = x ⊗ₜ y := by
  rw [Module.End.mul_apply, squareRight_one_tmul, squareLeft_tmul, mul_one, mul_one]

/-- The weights of a row in the two copies: an end whose flag holds gives an entry of the second
copy in the row of its sign on the row, the others an entry of the first copy in the row of their
own sign. -/
def squareWeights :
    RowWeights ω (Module.End R (CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4))) where
  mat e t := if e.1 then squareRight ω (standardEntry (ω ^ 4) t e.2)
    else squareLeft ω (standardEntry (ω ^ 4) e.2 t)
  sum_cupWeight_right b p q := by
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false, ← map_mul, ← map_smul,
      ← map_sum, sum_cupWeight_standardEntry_right, sum_cupWeight_standardEntry_left] <;>
      simp only [map_smul, map_one]
  sum_cupWeight_left b t u := by
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false, ← map_mul, ← map_smul,
      ← map_sum, sum_cupWeight_standardEntry_right, sum_cupWeight_standardEntry_left] <;>
      simp only [map_smul, map_one]
  mul_exchange x y t u := squareRight_mul_squareLeft ω t u x y

end Canon.QuantumTrace
