import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Topology.Compactification.OnePoint.Basic


noncomputable section

open scoped MatrixGroups
open FreeAlgebra (ι)

universe u

namespace QuantumSl2

variable {k : Type u} [Field k]

inductive BorelGenerator | kHalf | kHalfInv | lHalf | lHalfInv | E | F
  deriving DecidableEq

open BorelGenerator

inductive BorelRel (q : kˣ) :
    FreeAlgebra k BorelGenerator → FreeAlgebra k BorelGenerator → Prop
  | kHalf_mul_inv : BorelRel q (ι k kHalf * ι k kHalfInv) 1
  | inv_mul_kHalf : BorelRel q (ι k kHalfInv * ι k kHalf) 1
  | lHalf_mul_inv : BorelRel q (ι k lHalf * ι k lHalfInv) 1
  | inv_mul_lHalf : BorelRel q (ι k lHalfInv * ι k lHalf) 1
  | kHalf_lHalf : BorelRel q (ι k kHalf * ι k lHalf) (ι k lHalf * ι k kHalf)
  | E_kHalf : BorelRel q (ι k E * ι k kHalf) (((q⁻¹ : kˣ) : k) • (ι k kHalf * ι k E))
  | E_lHalf : BorelRel q (ι k E * ι k lHalf) ((q : k) • (ι k lHalf * ι k E))
  | F_kHalf : BorelRel q (ι k F * ι k kHalf) ((q : k) • (ι k kHalf * ι k F))
  | F_lHalf : BorelRel q (ι k F * ι k lHalf) (((q⁻¹ : kˣ) : k) • (ι k lHalf * ι k F))
  | E_F : BorelRel q (((q : k) - ((q⁻¹ : kˣ) : k)) • (ι k E * ι k F - ι k F * ι k E))
      (ι k kHalf ^ 2 - ι k lHalf ^ 2)

abbrev BorelDouble (q : kˣ) : Type u := RingQuot (BorelRel q)

namespace BorelDouble

def gen (q : kˣ) (g : BorelGenerator) : BorelDouble q := RingQuot.mkAlgHom k (BorelRel q) (ι k g)

def boundaryElement (q : kˣ) : BorelDouble q := gen q kHalfInv * gen q lHalfInv

def casimir (q : kˣ) : BorelDouble q :=
  gen q E * gen q F + (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2)⁻¹ •
    ((q : k) • gen q lHalf ^ 2 + ((q⁻¹ : kˣ) : k) • gen q kHalf ^ 2)

def twist (q μ : kˣ) (ε : ℤˣ) : BorelDouble q →ₐ[k] UqTilde q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | kHalf => ((μ : k) * (ε : ℤ)) • UqTilde.gen q .kHalf
    | kHalfInv => (((μ⁻¹ : kˣ) : k) * (ε : ℤ)) • UqTilde.gen q .kHalfInv
    | lHalf => (μ : k) • UqTilde.gen q .kHalfInv
    | lHalfInv => ((μ⁻¹ : kˣ) : k) • UqTilde.gen q .kHalf
    | E => (μ : k) ^ 2 • UqTilde.gen q .E
    | F => UqTilde.gen q .F, by
  have h1 := RingQuot.mkAlgHom_rel k (HalfRel.kHalf_mul_inv (q := q))
  have h2 := RingQuot.mkAlgHom_rel k (HalfRel.inv_mul_kHalf (q := q))
  have hE := RingQuot.mkAlgHom_rel k (HalfRel.E_kHalf (q := q))
  have hF := RingQuot.mkAlgHom_rel k (HalfRel.F_kHalf (q := q))
  have hEF := RingQuot.mkAlgHom_rel k (HalfRel.E_F (q := q))
  simp only [map_mul, map_one, map_smul, map_sub, map_pow] at h1 h2 hE hF hEF
  have conj (c : kˣ) (a b x : UqTilde q) (h1 : a * b = 1) (h2 : b * a = 1)
      (h : x * a = (c : k) • (a * x)) : x * b = ((c⁻¹ : kˣ) : k) • (b * x) := by
    have : b * x = (c : k) • (x * b) := by
      calc _ = b * (x * a) * b := by simp only [mul_assoc, h1, mul_one]
        _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc, ← mul_assoc b a, h2, one_mul]
    rw [this, smul_smul, Units.inv_mul, one_smul]
  have hEb := conj _ _ _ _ h1 h2 hE; have hFb := conj _ _ _ _ h1 h2 hF; rw [inv_inv] at hEb
  have hε : ((ε : ℤ) : k) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hε2 : ((μ : k) * (ε : ℤ)) ^ 2 = (μ : k) ^ 2 := by linear_combination (μ : k) ^ 2 * hε
  have hμ := Units.mul_inv μ
  intro x y r
  cases r <;> simp only [map_mul, map_one, map_sub, map_pow, map_smul, FreeAlgebra.lift_ι_apply,
    mul_smul_comm, smul_mul_assoc, smul_smul, smul_pow, UqTilde.gen]
  · rw [h1]; convert one_smul k (1 : UqTilde q) using 2
    linear_combination (((ε : ℤ) : k) * (ε : ℤ)) * hμ + hε
  · rw [h2]; convert one_smul k (1 : UqTilde q) using 2
    linear_combination (((ε : ℤ) : k) * (ε : ℤ)) * hμ + hε
  · rw [h2]; convert one_smul k (1 : UqTilde q) using 2; linear_combination hμ
  · rw [h1]; convert one_smul k (1 : UqTilde q) using 2
  · rw [h1, h2]; try (congr 1; ring)
  · rw [hE, smul_smul]; try (congr 1; ring)
  · rw [hEb, smul_smul]; try (congr 1; ring)
  · rw [hF, smul_smul]; try (congr 1; ring)
  · rw [hFb, smul_smul]; try (congr 1; ring)
  · rw [hε2]; linear_combination (norm := module) (μ : k) ^ 2 • hEF⟩

def induce {B : Type*} [Ring B] [Algebra k B] (q μ : kˣ) (ε : ℤˣ) (N : ℕ)
    (ρ : SmallUq q N →ₐ[k] B) : BorelDouble q →ₐ[k] B :=
  (ρ.comp (UqTilde.toSmall q N)).comp (twist q μ ε)

structure MatrixRep (q : kˣ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (kh lh e f : Matrix ι ι k) where
  toAlgHom : BorelDouble q →ₐ[k] Matrix ι ι k
  map_kHalf : toAlgHom (gen q kHalf) = kh
  map_lHalf : toAlgHom (gen q lHalf) = lh
  map_E : toAlgHom (gen q E) = e
  map_F : toAlgHom (gen q F) = f

def cycleDown (d : ℕ) (c : ℕ → k) (a : k) : Matrix (Fin d) (Fin d) k :=
  Matrix.of fun i j =>
    if (j : ℕ) = i + 1 then c j else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = d then a else 0

def cycleUp (d : ℕ) (b : k) : Matrix (Fin d) (Fin d) k :=
  Matrix.of fun i j =>
    if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = d then b else 0

def vCoeff (A l m : kˣ) (j : ℕ) : k :=
  ((((A ^ 2) ^ (1 - (j : ℤ)) * l ^ 2 : kˣ) : k) -
      (((A ^ 2) ^ ((j : ℤ) - 1) * m ^ 2 : kˣ) : k)) /
    (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) * balancedInt (A ^ 2) j

abbrev VRep (A l μ : kˣ) (a b : k) (N : ℕ) : Type u :=
  MatrixRep (A ^ 2) (Fin N) ((l : k) • weightKHalf A 0 N) ((μ : k) • weightKHalf A⁻¹ 0 N)
    (cycleDown N (fun j => vCoeff A l μ j + a * b) a) (cycleUp N b)

abbrev VTildeRep (A l μ : kˣ) (c : k) (N : ℕ) : Type u :=
  MatrixRep (A ^ 2) (Fin N) ((l : k) • weightKHalf A⁻¹ 0 N) ((μ : k) • weightKHalf A 0 N)
    (cycleUp N c) (cycleDown N (vCoeff A μ l) 0)

abbrev SRep (A μ : kˣ) (ε : ℤˣ) (n : ℕ) : Type u :=
  MatrixRep (A ^ 2) (Fin (n + 1)) (((μ : k) * (ε : ℤ)) • weightKHalf A n (n + 1))
    ((μ : k) • weightKHalf A⁻¹ n (n + 1)) ((μ : k) ^ 2 • weightE (A ^ 2) n (n + 1))
    (weightF (n + 1))

abbrev PRep (A l μ : kˣ) (a : k) (b : kˣ) (N : ℕ) : Type u :=
  MatrixRep (A ^ 2) (Fin N ⊕ Fin N) (Matrix.fromBlocks ((l : k) • weightKHalf A 0 N) 0 0
      ((l : k) • weightKHalf A 0 N))
    (Matrix.fromBlocks ((μ : k) • weightKHalf A⁻¹ 0 N) 0 0
      ((μ : k) • weightKHalf A⁻¹ 0 N))
    (Matrix.fromBlocks (cycleDown N (fun j => vCoeff A l μ j + a * (b : k)) a)
      (cycleDown N (fun _ => 1) ((b⁻¹ : kˣ) : k)) 0
      (cycleDown N (fun j => vCoeff A l μ j + a * (b : k)) a))
    (Matrix.fromBlocks (cycleUp N (b : k)) 0 0 (cycleUp N (b : k)))

abbrev PTildeRep (A l μ c : kˣ) (N : ℕ) : Type u :=
  MatrixRep (A ^ 2) (Fin N ⊕ Fin N) (Matrix.fromBlocks ((l : k) • weightKHalf A⁻¹ 0 N) 0 0
      ((l : k) • weightKHalf A⁻¹ 0 N))
    (Matrix.fromBlocks ((μ : k) • weightKHalf A 0 N) 0 0 ((μ : k) • weightKHalf A 0 N))
    (Matrix.fromBlocks (cycleUp N (c : k)) 0 0 (cycleUp N (c : k)))
    (Matrix.fromBlocks (cycleDown N (vCoeff A μ l) 0)
      (cycleDown N (fun _ => 1) ((c⁻¹ : kˣ) : k)) 0
      (cycleDown N (vCoeff A μ l) 0))

abbrev ProjRep (A μ : kˣ) (ε : ℤˣ) (N n : ℕ) : Type u :=
  MatrixRep (A ^ 2) (Fin N ⊕ Fin N) (((μ : k) * (ε : ℤ)) • Matrix.fromBlocks
      (weightKHalf A (-n - 2) N) 0 0 (weightKHalf A n N))
    ((μ : k) • Matrix.fromBlocks (weightKHalf A⁻¹ (-n - 2) N) 0 0 (weightKHalf A⁻¹ n N))
    (Matrix.fromBlocks ((μ : k) ^ 2 • weightE (A ^ 2) (-n - 2) N)
      (projE (A ^ 2) N n).toBlocks₁₂ 0
      ((μ : k) ^ 2 • weightE (A ^ 2) n N))
    (Matrix.fromBlocks (weightF N) 0 0 (weightF N))

def shiftMatrix (a b s : ℕ) : Matrix (Fin a) (Fin b) k :=
  Matrix.of fun i j => if (i : ℕ) = j + s then 1 else 0

abbrev ExceptionalRep (A μ : kˣ) (ε : ℤˣ) (N n : ℕ) {J J' : Type} [Fintype J]
    [DecidableEq J] [Fintype J'] [DecidableEq J'] (Φ Ψ : Matrix J' J k) : Type u :=
  let blocks := fun (M : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) k)
      (c : Fin (n + 1) → Fin (N - 2 - n + 1) → J' → J → k) =>
    Matrix.fromBlocks (Matrix.blockDiagonal fun _ : J => M n) 0
      (Matrix.of fun (i', j') (i, j) => c i i' j' j)
      (Matrix.blockDiagonal fun _ : J' => M (N - 2 - n))
  MatrixRep (A ^ 2) (Fin (n + 1) × J ⊕ Fin (N - 2 - n + 1) × J')
    (blocks (fun m => ((μ : k) * (ε : ℤ)) • weightKHalf A m (m + 1)) fun _ _ _ _ => 0)
    (blocks (fun m => (μ : k) • weightKHalf A⁻¹ m (m + 1)) fun _ _ _ _ => 0)
    (blocks (fun m => (μ : k) ^ 2 • weightE (A ^ 2) m (m + 1))
      fun i i' j' j => if (i : ℕ) = 0 ∧ (i' : ℕ) = N - 2 - n then Ψ j' j else 0)
    (blocks (fun m => weightF (m + 1))
      fun i i' j' j => if (i : ℕ) = n ∧ (i' : ℕ) = 0 then Φ j' j else 0)

abbrev OmegaNegRep (A μ : kˣ) (ε : ℤˣ) (N n m : ℕ) : Type u :=
  ExceptionalRep A μ ε N n (shiftMatrix (m + 1) m 1) (shiftMatrix (m + 1) m 0)

abbrev OmegaRep (A μ : kˣ) (ε : ℤˣ) (N n m : ℕ) : Type u :=
  ExceptionalRep A μ ε N n (shiftMatrix m (m + 1) 0) (shiftMatrix (m + 1) m 1).transpose

abbrev MRep (A μ : kˣ) (ε : ℤˣ) (N n m : ℕ) : OnePoint k → Type u
  | .infty => ExceptionalRep A μ ε N n 1 (shiftMatrix m m 1)
  | .some l => ExceptionalRep A μ ε N n (l • 1 + shiftMatrix m m 1) 1

end BorelDouble

def affinePositiveRoots : Set (ℕ × ℕ) := {p | p ≠ 0 ∧ ((p.1 : ℤ) - p.2) ^ 2 ≤ 1}

variable (k) in
inductive IndecLabel
  | S | P | omega (m : ℕ+) | omegaNeg (m : ℕ+) | imaginary (m : ℕ+) (Λ : OnePoint k)

open BorelDouble in
abbrev IndecLabel.Rep (A μ : kˣ) (ε : ℤˣ) (N n : ℕ) : IndecLabel k → Type u
  | .S => SRep A μ ε n
  | .P => ProjRep A μ ε N n
  | .omega m => OmegaRep A μ ε N n m
  | .omegaNeg m => OmegaNegRep A μ ε N n m
  | .imaginary m Λ => MRep A μ ε N n m Λ

abbrev IndecLabel.RepPair (A μ : kˣ) (ε : ℤˣ) (N n : ℕ) (α : IndecLabel k × Fin 2) :
    Type u :=
  α.1.Rep A μ ε N (if α.2 = 0 then n else N - n - 2)

variable (k) in
def TriangularPair : Type u :=
  {g : SL(2, k) × SL(2, k) //
    (g.1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧ (g.2 : Matrix (Fin 2) (Fin 2) k) 0 1 = 0}

def TriangularPair.phi (g : TriangularPair k) : SL(2, k) := g.1.2⁻¹ * g.1.1


def TriangularPair.ofCharacter (q : kˣ) (N : ℕ)
    (χ : Algebra.adjoin k {BorelDouble.gen q kHalf ^ N, BorelDouble.gen q kHalfInv ^ N,
      BorelDouble.gen q lHalf ^ N, BorelDouble.gen q lHalfInv ^ N, BorelDouble.gen q E ^ N,
      BorelDouble.gen q F ^ N} →ₐ[k] k) : TriangularPair k :=
  have pow_inv (a b : BorelGenerator) (r : BorelRel q (ι k a * ι k b) 1)
      (r' : BorelRel q (ι k b * ι k a) 1) :
      BorelDouble.gen q a ^ N * BorelDouble.gen q b ^ N = 1 := by
    have h := RingQuot.mkAlgHom_rel k r; have h' := RingQuot.mkAlgHom_rel k r'
    simp only [map_mul, map_one] at h h'
    change BorelDouble.gen q a * BorelDouble.gen q b = 1 at h
    change BorelDouble.gen q b * BorelDouble.gen q a = 1 at h'
    rw [← (Commute.mul_pow (h.trans h'.symm) N), h, one_pow]
  let δ := (q : k) - ((q⁻¹ : kˣ) : k)
  let c := fun g => χ ⟨BorelDouble.gen q g ^ N, Algebra.subset_adjoin (by cases g <;> simp)⟩
  ⟨(⟨!![c kHalfInv, -δ ^ N * c E * c kHalfInv; 0, c kHalf], by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← map_mul, ← map_one χ]
      exact congrArg χ (Subtype.ext (pow_inv _ _ .inv_mul_kHalf .kHalf_mul_inv))⟩,
    ⟨!![c lHalfInv, 0; δ ^ N * c lHalfInv * c F, c lHalf], by
      rw [Matrix.det_fin_two_of, zero_mul, sub_zero, ← map_mul, ← map_one χ]
      exact congrArg χ (Subtype.ext (pow_inv _ _ .inv_mul_lHalf .lHalf_mul_inv))⟩),
    by simp, by simp⟩

inductive ShadowType | cyclic | semiCyclic | diagonal | central
  deriving DecidableEq

def TriangularPair.shadowType [DecidableEq k] (g : TriangularPair k) : ShadowType :=
  let x : Matrix (Fin 2) (Fin 2) k := g.phi
  if x = 1 ∨ x = -1 then .central else if x 0 1 = 0 ∧ x 1 0 = 0 then .diagonal
  else if x 0 1 = 0 ∨ x 1 0 = 0 then .semiCyclic else .cyclic

end QuantumSl2

end
