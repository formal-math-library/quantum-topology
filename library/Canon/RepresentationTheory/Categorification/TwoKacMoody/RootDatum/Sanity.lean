import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Canon.LinearAlgebra.RootSystem.RootDatumOfType
import Canon.LinearAlgebra.RootSystem.DominantWeights
import Canon.Lemmas.LinearAlgebra.SmallCartanMatrix
import Canon.Lemmas.RootSystem.SlTwoDatum
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for root data of the type of a Cartan matrix

The root data of `SL₂`, `PGL₂`, `SL₃` and of type `B₂`, the simply connected datum of every
generalized Cartan matrix on a finite index set, the laws that every root datum obeys, the data
that a Cartan datum `(I, ·)` gives, and the dominant weights and the dual Weyl
vectors of the examples.  Then the symmetrized forms: `x y / 2` on `SL₂`, `xᵀ C⁻¹ y` on `SL₃`,
the form of type `B₂` with `d = (1, 2)`, and a Cartan matrix of rank three without any.  Then
the quivers with a compatible automorphism, with the folding of `0 → 1 ← 2` to type `B₂`, and
the graph of a matrix.
-/

namespace Matrix.RootDatum.Sanity

open Module

/-! ### Laws of every root datum -/

/-- Every simple coroot pairs with its own simple root to `2`. -/
theorem pairing_simpleCoroot_simpleRoot_self :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (i : I), D.pairing (D.simpleCoroot i) (D.simpleRoot i) = 2 := by
  intro I X Y _ _ C D i
  rw [D.pairing_simpleCoroot_simpleRoot, D.isGeneralizedCartan.diag]

/-- A simple coroot pairs with another simple root to an integer `≤ 0`. -/
theorem pairing_simpleCoroot_simpleRoot_nonpos :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (i j : I), i ≠ j → D.pairing (D.simpleCoroot i) (D.simpleRoot j) ≤ 0 := by
  intro I X Y _ _ C D i j hij
  rw [D.pairing_simpleCoroot_simpleRoot]
  exact D.isGeneralizedCartan.nonpos i j hij

/-- The pairings of two indices vanish together. -/
theorem pairing_simpleCoroot_simpleRoot_eq_zero_iff :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (i j : I), D.pairing (D.simpleCoroot i) (D.simpleRoot j) = 0 ↔
        D.pairing (D.simpleCoroot j) (D.simpleRoot i) = 0 := by
  intro I X Y _ _ C D i j
  rw [D.pairing_simpleCoroot_simpleRoot, D.pairing_simpleCoroot_simpleRoot]
  exact D.isGeneralizedCartan.eq_zero_iff i j

/-- There is no root datum of the type of a matrix that is not a generalized Cartan matrix. -/
theorem isEmpty_of_not_isGeneralizedCartan :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ),
      ¬ C.IsGeneralizedCartan → IsEmpty (C.RootDatum X Y) := by
  intro I X Y _ _ C hC
  exact ⟨fun D => hC D.isGeneralizedCartan⟩

/-- The lattices of weights and of coweights of a root datum have the same rank. -/
theorem finrank_eq :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (_ : C.RootDatum X Y),
      finrank ℤ X = finrank ℤ Y := by
  intro I X Y _ _ C D
  have := D.isPerfPair
  have := D.free_Y
  have := D.finite_Y
  exact (Module.finrank_of_isPerfPair D.pairing).symm

/-- A simple root is not zero. -/
theorem simpleRoot_ne_zero :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (i : I), D.simpleRoot i ≠ 0 := by
  intro I X Y _ _ C D i h
  have h2 := pairing_simpleCoroot_simpleRoot_self I X Y C D i
  rw [h, map_zero] at h2
  exact absurd h2 (by norm_num)

/-- A weight that pairs to zero with every coweight is zero. -/
theorem eq_zero_of_pairing_eq_zero :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (x : X), (∀ y, D.pairing y x = 0) → x = 0 := by
  intro I X Y _ _ C D x h
  have := D.isPerfPair
  refine (LinearMap.IsPerfPair.bijective_right D.pairing).injective ?_
  ext y
  simpa using h y

/-- Every additive map from the weights to `ℤ` is the pairing with one coweight. -/
theorem exists_pairing_eq :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (f : X →ₗ[ℤ] ℤ), ∃ y, D.pairing y = f := by
  intro I X Y _ _ C D f
  have := D.isPerfPair
  exact (LinearMap.IsPerfPair.bijective_left D.pairing).surjective f

/-! ### Rank one: `SL₂` and `PGL₂` -/

/-- The root datum of `SL₂`: `X = Y = ℤ` paired by multiplication, `α = 2` and `α^∨ = 1`. -/
def sl2 : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ where
  isGeneralizedCartan := isGeneralizedCartan_a1
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := RootDatumSl2.isPerfPair_mul_int
  simpleRoot _ := 2
  simpleCoroot _ := 1
  injective_simpleRoot _ _ _ := Subsingleton.elim _ _
  injective_simpleCoroot _ _ _ := Subsingleton.elim _ _
  pairing_simpleCoroot_simpleRoot i j := by fin_cases i; fin_cases j; rfl

/-- The root datum of `PGL₂`: `X = Y = ℤ` paired by multiplication, `α = 1` and `α^∨ = 2`. -/
def pgl2 : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ where
  isGeneralizedCartan := isGeneralizedCartan_a1
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := RootDatumSl2.isPerfPair_mul_int
  simpleRoot _ := 1
  simpleCoroot _ := 2
  injective_simpleRoot _ _ _ := Subsingleton.elim _ _
  injective_simpleCoroot _ _ _ := Subsingleton.elim _ _
  pairing_simpleCoroot_simpleRoot i j := by fin_cases i; fin_cases j; rfl

/-- The pairing of `SL₂` is multiplication of integers. -/
theorem sl2_pairing (y x : ℤ) : sl2.pairing y x = y * x := rfl

/-- On `X = Y = ℤ` the simple root and the simple coroot of a datum of type `A₁` are `±1` and
`±2` in some order: up to signs there are only `SL₂` and `PGL₂`. -/
theorem natAbs_simpleRoot_mul_natAbs_simpleCoroot :
    ∀ D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ,
      (D.simpleRoot 0).natAbs * (D.simpleCoroot 0).natAbs = 2 := by
  intro D
  have h := pairing_simpleCoroot_simpleRoot_self (Fin 1) ℤ ℤ _ D 0
  rw [LinearMap.apply_int_apply_int] at h
  have h2 := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, LinearMap.natAbs_apply_one_one_of_isPerfPair _ D.isPerfPair, mul_one] at h2
  rw [mul_comm]
  exact h2

/-- No root datum of type `A₁` on `X = Y = ℤ` has simple root and simple coroot both equal to
`1`. -/
theorem not_simpleRoot_eq_one_and_simpleCoroot_eq_one :
    ∀ D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ,
      ¬ (D.simpleRoot 0 = 1 ∧ D.simpleCoroot 0 = 1) := by
  rintro D ⟨h1, h2⟩
  have h := natAbs_simpleRoot_mul_natAbs_simpleCoroot D
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- There is no root datum whose weights have rank `1` and whose coweights have rank `2`. -/
theorem isEmpty_int_fin_two :
    ∀ (I : Type) (C : Matrix I I ℤ), IsEmpty (C.RootDatum ℤ (Fin 2 → ℤ)) := by
  intro I C
  refine ⟨fun D => ?_⟩
  have h := finrank_eq I ℤ (Fin 2 → ℤ) C D
  rw [Module.finrank_self, Module.finrank_fin_fun] at h
  exact absurd h (by decide)

/-- A root datum with at least one index has a weight lattice that is not zero. -/
theorem not_subsingleton :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (_ : C.RootDatum X Y),
      Nonempty I → ¬ Subsingleton X := by
  intro I X Y _ _ C D ⟨i⟩ h
  exact simpleRoot_ne_zero I X Y C D i (Subsingleton.elim _ _)

/-! ### The simply connected datum of a generalized Cartan matrix -/

/-- The simply connected root datum of a generalized Cartan matrix `C` on a finite index set:
the weights are `I → ℤ`, the coweights are the dual lattice, the simple roots are the columns of
`C` and the simple coroots are the coordinates. -/
def ofDual {I : Type*} [Finite I] (C : Matrix I I ℤ) (hC : C.IsGeneralizedCartan) :
    C.RootDatum (I → ℤ) (Dual ℤ (I → ℤ)) where
  isGeneralizedCartan := hC
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := LinearMap.IsPerfPair.id
  simpleRoot j i := C i j
  simpleCoroot i := LinearMap.proj i
  injective_simpleRoot := hC.injective_col
  injective_simpleCoroot := LinearMap.injective_proj_int I
  pairing_simpleCoroot_simpleRoot _ _ := rfl

/-- The simple roots of the simply connected datum are the columns of the matrix. -/
theorem ofDual_simpleRoot {I : Type*} [Finite I] (C : Matrix I I ℤ) (hC : C.IsGeneralizedCartan)
    (j i : I) : (ofDual C hC).simpleRoot j i = C i j := rfl

/-- The simple coroots of the simply connected datum are the coordinates of a weight. -/
theorem ofDual_pairing_simpleCoroot {I : Type*} [Finite I] (C : Matrix I I ℤ)
    (hC : C.IsGeneralizedCartan) (i : I) (x : I → ℤ) :
    (ofDual C hC).pairing ((ofDual C hC).simpleCoroot i) x = x i := rfl

/-- Every generalized Cartan matrix on a finite index set is the type of a root datum. -/
theorem nonempty_rootDatum {I : Type*} [Finite I] (C : Matrix I I ℤ)
    (hC : C.IsGeneralizedCartan) : Nonempty (C.RootDatum (I → ℤ) (Dual ℤ (I → ℤ))) :=
  ⟨ofDual C hC⟩

/-- The root datum of `SL₃`: the weights are `ℤ²` in the basis of fundamental weights, the simple
roots are the columns of the Cartan matrix, the simple coroots are the coordinates. -/
def sl3 : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatum (Fin 2 → ℤ)
    (Dual ℤ (Fin 2 → ℤ)) :=
  ofDual _ isGeneralizedCartan_a2

/-- The simple roots of `SL₃` in fundamental weights. -/
theorem sl3_simpleRoot : sl3.simpleRoot 0 = ![2, -1] ∧ sl3.simpleRoot 1 = ![-1, 2] := by
  constructor <;> ext i <;> fin_cases i <;> rfl

/-- The simple coroots of `SL₃` are the coordinates of a weight. -/
theorem sl3_pairing_simpleCoroot (i : Fin 2) (x : Fin 2 → ℤ) :
    sl3.pairing (sl3.simpleCoroot i) x = x i := rfl

/-- In every root datum of type `B₂ = (2, -2; -1, 2)` the first simple coroot pairs with the
second simple root to `-2`, and the second simple coroot with the first simple root to `-1`: the
row index is that of the coroot. -/
theorem pairing_b2 :
    ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y]
      (D : (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatum X Y),
      D.pairing (D.simpleCoroot 0) (D.simpleRoot 1) = -2 ∧
        D.pairing (D.simpleCoroot 1) (D.simpleRoot 0) = -1 := by
  intro X Y _ _ D
  rw [D.pairing_simpleCoroot_simpleRoot, D.pairing_simpleCoroot_simpleRoot]
  exact ⟨rfl, rfl⟩

/-! ### The root data of the entry on types given by a Cartan matrix -/

/-- A root datum, read as a root datum of the type of its matrix in the sense of
`Matrix.RootDatumOfType`: the same lattices, pairing, simple roots and simple coroots. -/
def toRootDatumOfType {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X]
    [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] {C : Matrix I I ℤ}
    (D : C.RootDatum X Y) : C.RootDatumOfType X Y :=
  ⟨D.pairing, D.isPerfPair, D.simpleRoot, D.simpleCoroot, D.injective_simpleRoot,
    D.injective_simpleCoroot, D.pairing_simpleCoroot_simpleRoot⟩

/-- A root datum of the type of a generalized Cartan matrix in the sense of
`Matrix.RootDatumOfType`, read as a root datum. -/
def ofRootDatumOfType {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X]
    [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] {C : Matrix I I ℤ}
    (hC : C.IsGeneralizedCartan) (E : C.RootDatumOfType X Y) : C.RootDatum X Y :=
  ⟨hC, inferInstance, inferInstance, inferInstance, inferInstance, E.pairing, E.isPerfPair,
    E.root, E.coroot, E.injective_root, E.injective_coroot, E.pairing_coroot_root⟩

/-- Reading a root datum as one of the type of its matrix and back gives the root datum. -/
theorem ofRootDatumOfType_toRootDatumOfType {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {C : Matrix I I ℤ} (D : C.RootDatum X Y) :
    ofRootDatumOfType D.isGeneralizedCartan (toRootDatumOfType D) = D :=
  rfl

/-- Reading a root datum of the type of a generalized Cartan matrix as a root datum and back
gives it again. -/
theorem toRootDatumOfType_ofRootDatumOfType {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {C : Matrix I I ℤ} (hC : C.IsGeneralizedCartan) (E : C.RootDatumOfType X Y) :
    toRootDatumOfType (ofRootDatumOfType hC E) = E :=
  rfl

/-- Reading a root datum of the type of a generalized Cartan matrix as a root datum keeps the
pairing, the simple roots and the simple coroots. -/
theorem ofRootDatumOfType_pairing {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {C : Matrix I I ℤ} (hC : C.IsGeneralizedCartan) (E : C.RootDatumOfType X Y) :
    (ofRootDatumOfType hC E).pairing = E.pairing ∧
      (ofRootDatumOfType hC E).simpleRoot = E.root ∧
        (ofRootDatumOfType hC E).simpleCoroot = E.coroot :=
  ⟨rfl, rfl, rfl⟩

/-! ### Root data of the type of a Cartan datum `(I, ·)`

A Cartan datum `(I, ·)` is a symmetric bilinear form on `ℤ[I]` with values in `ℤ` such that
`i · i` is a positive even integer and `-2 (i · j) / (i · i)` is a natural number for `i ≠ j`.
Its integers `2 (i · j) / (i · i)` form a generalized Cartan matrix, and the root data of the
type of this matrix are the root data of type `(I, ·)`. -/

section CartanDatum

variable {I : Type*} (B : LinearMap.BilinForm ℤ (I →₀ ℤ))

/-- The matrix of the integers `2 (i · j) / (i · i)` of a bilinear form on `ℤ[I]`. -/
noncomputable def cartanMatrixOfForm : Matrix I I ℤ :=
  Matrix.of fun i j => 2 * B (Finsupp.single i 1) (Finsupp.single j 1) /
    B (Finsupp.single i 1) (Finsupp.single i 1)

/-- The entries `2 (i · j) / (i · i)` of the matrix of a Cartan datum are exact quotients. -/
theorem cartanMatrixOfForm_mul
    (hpos : ∀ i, ∃ k : ℕ, 0 < k ∧ B (Finsupp.single i 1) (Finsupp.single i 1) = 2 * k)
    (hd : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
      n * B (Finsupp.single i 1) (Finsupp.single i 1)) (i j : I) :
    cartanMatrixOfForm B i j * B (Finsupp.single i 1) (Finsupp.single i 1) =
      2 * B (Finsupp.single i 1) (Finsupp.single j 1) := by
  obtain ⟨k, hk, hk2⟩ := hpos i
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hne : B (Finsupp.single i 1) (Finsupp.single i 1) ≠ 0 := by
    rw [hk2]
    exact (by linarith : (0 : ℤ) < 2 * k).ne'
  by_cases hij : i = j
  · subst hij
    rw [cartanMatrixOfForm, Matrix.of_apply, Int.mul_ediv_cancel _ hne]
  · obtain ⟨n, hn⟩ := hd i j hij
    have h2 : 2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
        -(n : ℤ) * B (Finsupp.single i 1) (Finsupp.single i 1) := by linarith
    rw [cartanMatrixOfForm, Matrix.of_apply, h2, Int.mul_ediv_cancel _ hne]

/-- The integers `2 (i · j) / (i · i)` of a Cartan datum form a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cartanMatrixOfForm (hB : ∀ x y, B x y = B y x)
    (hpos : ∀ i, ∃ k : ℕ, 0 < k ∧ B (Finsupp.single i 1) (Finsupp.single i 1) = 2 * k)
    (hd : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
      n * B (Finsupp.single i 1) (Finsupp.single i 1)) :
    (cartanMatrixOfForm B).IsGeneralizedCartan := by
  have hne : ∀ i, B (Finsupp.single i 1) (Finsupp.single i 1) ≠ 0 := fun i => by
    obtain ⟨k, hk, hk2⟩ := hpos i
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    rw [hk2]
    exact (by linarith : (0 : ℤ) < 2 * k).ne'
  have key : ∀ a b : I, cartanMatrixOfForm B a b = 0 ↔
      B (Finsupp.single a 1) (Finsupp.single b 1) = 0 := fun a b => by
    have h := cartanMatrixOfForm_mul B hpos hd a b
    constructor
    · intro h0
      rw [h0, zero_mul] at h
      linarith
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (hne a)
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · exact mul_right_cancel₀ (hne i) (cartanMatrixOfForm_mul B hpos hd i i)
  · obtain ⟨n, hn⟩ := hd i j hij
    have h2 : cartanMatrixOfForm B i j * B (Finsupp.single i 1) (Finsupp.single i 1) =
        -(n : ℤ) * B (Finsupp.single i 1) (Finsupp.single i 1) := by
      rw [cartanMatrixOfForm_mul B hpos hd i j]
      linarith
    rw [mul_right_cancel₀ (hne i) h2]
    exact neg_nonpos.mpr (Int.natCast_nonneg n)
  · rw [key i j, key j i, hB]

/-- A root datum of the type of a Cartan datum `(I, ·)`: the simple coroot of `i` pairs with
the simple root of `j` to `2 (i · j) / (i · i)`. -/
theorem pairing_mul_form_of_cartanDatum {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (hpos : ∀ i, ∃ k : ℕ, 0 < k ∧ B (Finsupp.single i 1) (Finsupp.single i 1) = 2 * k)
    (hd : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
      n * B (Finsupp.single i 1) (Finsupp.single i 1))
    (D : (cartanMatrixOfForm B).RootDatum X Y) (i j : I) :
    D.pairing (D.simpleCoroot i) (D.simpleRoot j) * B (Finsupp.single i 1) (Finsupp.single i 1) =
      2 * B (Finsupp.single i 1) (Finsupp.single j 1) := by
  rw [D.pairing_simpleCoroot_simpleRoot, cartanMatrixOfForm_mul B hpos hd]

/-- A root datum of the type of a Cartan datum `(I, ·)`: for `i ≠ j` the simple coroot of `i`
pairs with the simple root of `j` to `-d_{ij}`, where `d_{ij} = -2 (i · j) / (i · i)`. -/
theorem pairing_eq_neg_of_cartanDatum {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (hpos : ∀ i, ∃ k : ℕ, 0 < k ∧ B (Finsupp.single i 1) (Finsupp.single i 1) = 2 * k)
    (hd : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
      n * B (Finsupp.single i 1) (Finsupp.single i 1))
    (D : (cartanMatrixOfForm B).RootDatum X Y) {i j : I} (d : ℕ)
    (hdij : -2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
      d * B (Finsupp.single i 1) (Finsupp.single i 1)) :
    D.pairing (D.simpleCoroot i) (D.simpleRoot j) = -(d : ℤ) := by
  obtain ⟨k, hk, hk2⟩ := hpos i
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hne : B (Finsupp.single i 1) (Finsupp.single i 1) ≠ 0 := by
    rw [hk2]
    exact (by linarith : (0 : ℤ) < 2 * k).ne'
  refine mul_right_cancel₀ hne ?_
  rw [pairing_mul_form_of_cartanDatum B hpos hd D i j]
  linarith

/-- Every Cartan datum `(I, ·)` on a finite set is the type of a root datum, the simply
connected one. -/
theorem nonempty_rootDatum_of_cartanDatum [Finite I] (hB : ∀ x y, B x y = B y x)
    (hpos : ∀ i, ∃ k : ℕ, 0 < k ∧ B (Finsupp.single i 1) (Finsupp.single i 1) = 2 * k)
    (hd : ∀ i j, i ≠ j → ∃ n : ℕ, -2 * B (Finsupp.single i 1) (Finsupp.single j 1) =
      n * B (Finsupp.single i 1) (Finsupp.single i 1)) :
    Nonempty ((cartanMatrixOfForm B).RootDatum (I → ℤ) (Dual ℤ (I → ℤ))) :=
  ⟨ofDual _ (isGeneralizedCartan_cartanMatrixOfForm B hB hpos hd)⟩

end CartanDatum

/-! ### Dominant weights -/

/-- The zero weight is dominant. -/
theorem zero_mem_dominantWeights :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y),
      (0 : X) ∈ D.dominantWeights := by
  intro I X Y _ _ C D i
  rw [map_zero]

/-- The sum of two dominant weights is dominant. -/
theorem add_mem_dominantWeights :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (μ ν : X), μ ∈ D.dominantWeights → ν ∈ D.dominantWeights → μ + ν ∈ D.dominantWeights := by
  intro I X Y _ _ C D μ ν hμ hν i
  rw [map_add]
  exact add_nonneg (hμ i) (hν i)

/-- In a root datum of rank one the simple root is a dominant weight. -/
theorem simpleRoot_mem_dominantWeights_a1 :
    ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y]
      (D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum X Y),
      D.simpleRoot 0 ∈ D.dominantWeights := by
  intro X Y _ _ D i
  fin_cases i
  exact (pairing_simpleCoroot_simpleRoot_self (Fin 1) X Y _ D 0).symm ▸ (by norm_num)

/-- The negative of a simple root is never dominant. -/
theorem neg_simpleRoot_notMem_dominantWeights :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (i : I), -D.simpleRoot i ∉ D.dominantWeights := by
  intro I X Y _ _ C D i h
  have h1 := h i
  rw [map_neg, pairing_simpleCoroot_simpleRoot_self I X Y C D i] at h1
  exact absurd h1 (by norm_num)

/-- A simple root joined to another index is not dominant: in type `A₂` neither simple root is. -/
theorem simpleRoot_notMem_dominantWeights_a2 :
    ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y]
      (D : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatum X Y) (i : Fin 2),
      D.simpleRoot i ∉ D.dominantWeights := by
  intro X Y _ _ D i h
  fin_cases i
  · have h1 := h 1
    rw [D.pairing_simpleCoroot_simpleRoot] at h1
    exact absurd h1 (by decide)
  · have h1 := h 0
    rw [D.pairing_simpleCoroot_simpleRoot] at h1
    exact absurd h1 (by decide)

/-- The dominant weights of `SL₂` are the natural numbers in `X = ℤ`. -/
theorem dominantWeights_sl2 : sl2.dominantWeights = {n : ℤ | 0 ≤ n} := by
  ext n
  constructor
  · intro h
    simpa [sl2_pairing, sl2] using h 0
  · intro h i
    simpa [sl2_pairing, sl2] using h

/-- The dominant weights of `SL₃` are the weights with natural coordinates in the fundamental
weights. -/
theorem mem_dominantWeights_sl3 (x : Fin 2 → ℤ) :
    x ∈ sl3.dominantWeights ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

/-- The dominant weights are those of `LinearMap.dominantWeights` for the pairing and the simple
coroots of the root datum. -/
theorem dominantWeights_eq_linearMap {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {C : Matrix I I ℤ} (D : C.RootDatum X Y) :
    D.dominantWeights = LinearMap.dominantWeights D.pairing D.simpleCoroot :=
  rfl

/-! ### Dual Weyl vectors -/

/-- In a root datum of type `A₁` on `X = Y = ℤ` a weight pairing to `1` with the simple coroot is
half the simple root. -/
theorem two_mul_eq_simpleRoot_of_pairing_eq_one :
    ∀ (D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ) (ρ : ℤ),
      (∀ i, D.pairing (D.simpleCoroot i) ρ = 1) → 2 * ρ = D.simpleRoot 0 := by
  intro D ρ h
  have h1 := h 0
  have h2 := pairing_simpleCoroot_simpleRoot_self (Fin 1) ℤ ℤ _ D 0
  rw [LinearMap.apply_int_apply_int] at h1 h2
  have h3 : D.simpleCoroot 0 * D.pairing 1 1 ≠ 0 := by
    intro h0
    have : D.simpleCoroot 0 * ρ * D.pairing 1 1 = 0 := by
      rw [mul_right_comm, h0, zero_mul]
    rw [this] at h1
    exact absurd h1 (by norm_num)
  refine mul_left_cancel₀ h3 ?_
  linear_combination 2 * h1 - h2

/-- A dual Weyl vector takes the value `2` on the sum of two simple roots: it is the height. -/
theorem apply_simpleRoot_add_simpleRoot_of_isDualWeylVector :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y)
      (ρv : X →ₗ[ℤ] ℚ), D.IsDualWeylVector ρv →
        ∀ i j, ρv (D.simpleRoot i + D.simpleRoot j) = 2 := by
  intro I X Y _ _ C D ρv h i j
  rw [map_add, h i, h j]
  norm_num

/-- In a root datum of type `A₁` on `X = Y = ℤ` a dual Weyl vector takes the value `1 / 2` on a
weight pairing to `1` with the simple coroot. -/
theorem apply_eq_half_of_isDualWeylVector :
    ∀ (D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ) (ρ : ℤ) (ρv : ℤ →ₗ[ℤ] ℚ),
      (∀ i, D.pairing (D.simpleCoroot i) ρ = 1) → D.IsDualWeylVector ρv → ρv ρ = 1 / 2 := by
  intro D ρ ρv h hv
  have h1 := hv 0
  rw [← two_mul_eq_simpleRoot_of_pairing_eq_one D ρ h, ← smul_eq_mul, map_smul] at h1
  rw [ofNat_smul_eq_nsmul, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

/-- The dual Weyl vector of `SL₂` is `x ↦ x / 2`. -/
theorem isDualWeylVector_sl2_iff (ρv : ℤ →ₗ[ℤ] ℚ) :
    sl2.IsDualWeylVector ρv ↔ ∀ x : ℤ, ρv x = x / 2 := by
  have key : ∀ x : ℤ, ρv x = x * ρv 1 := fun x => by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, zsmul_eq_mul]
  constructor
  · intro h x
    have h1 : ρv 2 = 1 := h 0
    rw [key 2] at h1
    push_cast at h1
    have h2 : ρv 1 = 1 / 2 := by linarith
    rw [key x, h2]
    ring
  · intro h i
    have h1 : sl2.simpleRoot i = 2 := rfl
    rw [h1, h 2]
    norm_num

/-- The dual Weyl vector of `SL₃` is the sum of the two coordinates in the fundamental weights. -/
theorem isDualWeylVector_sl3_iff (ρv : (Fin 2 → ℤ) →ₗ[ℤ] ℚ) :
    sl3.IsDualWeylVector ρv ↔ ρv ![1, 0] = 1 ∧ ρv ![0, 1] = 1 := by
  have h0 : sl3.simpleRoot 0 = (2 : ℤ) • ![1, 0] + (-1 : ℤ) • ![0, 1] := by
    rw [sl3_simpleRoot.1]
    ext i
    fin_cases i <;> simp
  have h1 : sl3.simpleRoot 1 = (-1 : ℤ) • ![1, 0] + (2 : ℤ) • ![0, 1] := by
    rw [sl3_simpleRoot.2]
    ext i
    fin_cases i <;> simp
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    rw [h0, map_add, map_smul, map_smul] at e0
    rw [h1, map_add, map_smul, map_smul] at e1
    simp only [zsmul_eq_mul] at e0 e1
    push_cast at e0 e1
    constructor <;> linarith
  · rintro ⟨ha, hb⟩ i
    fin_cases i
    · change ρv (sl3.simpleRoot 0) = 1
      rw [h0, map_add, map_smul, map_smul, ha, hb]
      norm_num
    · change ρv (sl3.simpleRoot 1) = 1
      rw [h1, map_add, map_smul, map_smul, ha, hb]
      norm_num

/-- The zero map is no dual Weyl vector of a root datum that has an index. -/
theorem not_isDualWeylVector_zero :
    ∀ (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] (C : Matrix I I ℤ) (D : C.RootDatum X Y),
      Nonempty I → ¬ D.IsDualWeylVector 0 := by
  intro I X Y _ _ C D ⟨i⟩ h
  have h1 := h i
  rw [LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-! ### Symmetrized forms -/

section SymmetrizedForm

/-- On two simple roots a symmetrized form takes the value `(αᵢ, αⱼ) = dᵢ aᵢⱼ`, where
`dᵢ = (αᵢ, αᵢ) / 2`. -/
theorem form_simpleRoot_simpleRoot {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} (S : D.SymmetrizedForm) (i j : I) :
    S.form (D.simpleRoot i) (D.simpleRoot j) =
      S.form (D.simpleRoot i) (D.simpleRoot i) / 2 * C i j := by
  rw [S.form_simpleRoot, D.pairing_simpleCoroot_simpleRoot]

/-- The numbers `dᵢ = (αᵢ, αᵢ) / 2` of a symmetrized form are positive integers, and the form
takes the integer values `(αᵢ, αⱼ) = dᵢ aᵢⱼ` on the simple roots. -/
theorem exists_form_simpleRoot_eq {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} (S : D.SymmetrizedForm) (i : I) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, S.form (D.simpleRoot i) (D.simpleRoot j) = ((d * C i j : ℤ) : ℚ) := by
  obtain ⟨d, hd, h⟩ := S.exists_form_simpleRoot_self i
  refine ⟨d, hd, fun j => ?_⟩
  rw [form_simpleRoot_simpleRoot, h]
  push_cast
  ring

/-- A symmetrized form symmetrizes the Cartan matrix: the positive integers `dᵢ = (αᵢ, αᵢ) / 2`
satisfy `dᵢ aᵢⱼ = dⱼ aⱼᵢ`. -/
theorem isSymmetrizable {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} (S : D.SymmetrizedForm) :
    C.IsSymmetrizable := by
  choose d hd h using S.exists_form_simpleRoot_self
  refine ⟨fun i => d i, fun i => Int.natCast_pos.2 (hd i), fun i j => ?_⟩
  have h1 := form_simpleRoot_simpleRoot S i j
  have h2 := form_simpleRoot_simpleRoot S j i
  rw [h] at h1 h2
  rw [S.symm (D.simpleRoot j) (D.simpleRoot i), h1] at h2
  have h3 : ((d i : ℤ) : ℚ) * C i j = ((d j : ℤ) : ℚ) * C j i := by
    push_cast
    linarith
  exact_mod_cast h3

/-- A root datum whose Cartan matrix is not symmetrizable has no symmetrized form. -/
theorem isEmpty_symmetrizedForm {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} (h : ¬ C.IsSymmetrizable) :
    IsEmpty D.SymmetrizedForm :=
  ⟨fun S => h (isSymmetrizable S)⟩

/-- A symmetrized form is invariant under the simple reflections
`μ ↦ μ - ⟨αᵢ^∨, μ⟩ αᵢ` of the weights. -/
theorem form_reflection {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} (S : D.SymmetrizedForm) (i : I) (μ ν : X) :
    S.form (μ - D.pairing (D.simpleCoroot i) μ • D.simpleRoot i)
      (ν - D.pairing (D.simpleCoroot i) ν • D.simpleRoot i) = S.form μ ν := by
  have h1 := S.form_simpleRoot i ν
  have h2 := S.form_simpleRoot i μ
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]
  rw [S.symm μ (D.simpleRoot i), h1, h2]
  ring

/-- Symmetrized forms are not normalised: every positive integer multiple of one is another. -/
theorem exists_form_eq_nsmul {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} (S : D.SymmetrizedForm) (n : ℕ)
    (hn : 0 < n) :
    ∃ S' : D.SymmetrizedForm, ∀ μ ν, S'.form μ ν = n * S.form μ ν := by
  refine ⟨⟨n • S.form, fun μ ν => ?_, fun i μ => ?_, fun i => ?_⟩, fun μ ν => ?_⟩
  · simp only [LinearMap.smul_apply, S.symm μ ν]
  · simp only [LinearMap.smul_apply, nsmul_eq_mul]
    rw [S.form_simpleRoot i μ]
    ring
  · obtain ⟨d, hd, h⟩ := S.exists_form_simpleRoot_self i
    refine ⟨n * d, Nat.mul_pos hn hd, ?_⟩
    simp only [LinearMap.smul_apply, nsmul_eq_mul, h]
    push_cast
    ring
  · simp only [LinearMap.smul_apply, nsmul_eq_mul]

/-- The bilinear form on `ℤⁿ` with the rational Gram matrix `G`. -/
def gramForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun x y => ∑ i, ∑ j, (x i : ℚ) * G i j * (y j : ℚ))
    (fun x x' y => by
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum,
        mul_assoc])
    (fun x y y' => by
      simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

/-- The value of the form with Gram matrix `G`. -/
theorem gramForm_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (x y : Fin n → ℤ) :
    gramForm G x y = ∑ i, ∑ j, (x i : ℚ) * G i j * (y j : ℚ) := rfl

/-- A symmetric rational matrix `G` with `Cᵀ G = diag(d₁, …, dₙ)`, for positive integers `dᵢ`,
is the Gram matrix, in the basis of fundamental weights, of a symmetrized form of the simply
connected root datum of type `C`, with `(αᵢ, αᵢ) = 2 dᵢ`. -/
def ofGram {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.IsGeneralizedCartan)
    (G : Matrix (Fin n) (Fin n) ℚ) (hG : ∀ i j, G i j = G j i) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i)
    (h : ∀ i l, ∑ k, (C k i : ℚ) * G k l = if i = l then (d i : ℚ) else 0) :
    (ofDual C hC).SymmetrizedForm :=
  have key : ∀ i (μ : Fin n → ℤ),
      gramForm G ((ofDual C hC).simpleRoot i) μ = d i * μ i := fun i μ => by
    rw [gramForm_apply, Finset.sum_comm]
    simp only [ofDual_simpleRoot, ← Finset.sum_mul, h]
    simp
  { form := gramForm G
    symm := fun μ ν => by
      rw [gramForm_apply, gramForm_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hG j i]
      ring
    form_simpleRoot := fun i μ => by
      rw [key, key, ofDual_pairing_simpleCoroot, ofDual_simpleRoot, hC.diag]
      push_cast
      ring
    exists_form_simpleRoot_self := fun i => ⟨d i, hd i, by
      rw [key, ofDual_simpleRoot, hC.diag]
      push_cast
      ring⟩ }

/-- The form built from a Gram matrix has that Gram matrix. -/
theorem ofGram_form {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.IsGeneralizedCartan)
    (G : Matrix (Fin n) (Fin n) ℚ) (hG : ∀ i j, G i j = G j i) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i)
    (h : ∀ i l, ∑ k, (C k i : ℚ) * G k l = if i = l then (d i : ℚ) else 0) (x y : Fin n → ℤ) :
    (ofGram C hC G hG d hd h).form x y = ∑ i, ∑ j, (x i : ℚ) * G i j * (y j : ℚ) := rfl

/-- The symmetrized form `(x, y) = x y / 2` of `SL₂`. -/
def sl2Form : sl2.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ (fun x y : ℤ => (x : ℚ) * y / 2)
    (fun _ _ _ => by push_cast; ring)
    (fun _ _ _ => by simp only [smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun _ _ _ => by push_cast; ring)
    (fun _ _ _ => by simp only [smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  symm μ ν := by simp only [LinearMap.mk₂_apply, mul_comm]
  form_simpleRoot i μ := by
    have h : sl2.pairing (sl2.simpleCoroot i) μ = μ := (sl2_pairing _ μ).trans (one_mul μ)
    rw [h]
    simp only [LinearMap.mk₂_apply, sl2]
    push_cast
    ring
  exists_form_simpleRoot_self i := ⟨1, one_pos, by
    simp only [LinearMap.mk₂_apply, sl2]
    norm_num⟩

/-- The form of `SL₂` is `(x, y) = x y / 2`. -/
theorem sl2Form_apply (x y : ℤ) : sl2Form.form x y = x * y / 2 := rfl

/-- For `SL₂` the simple root has square length `2`, and the fundamental weight `ρ = 1` has
`(ρ, ρ) = 1 / 2`: the form has values that are not integers. -/
theorem sl2Form_simpleRoot_and_fundamentalWeight :
    sl2Form.form (sl2.simpleRoot 0) (sl2.simpleRoot 0) = 2 ∧
      sl2Form.form 1 1 = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [sl2Form_apply]
    norm_num [sl2]
  · rw [sl2Form_apply]
    norm_num

/-- The symmetrized forms of `SL₂` are the positive integer multiples of `x y / 2`: no other
multiple occurs, in particular not `0` and not `3 x y / 4`, for which `(α, α) = 3`. -/
theorem sl2_form_eq (S : sl2.SymmetrizedForm) :
    ∃ d : ℕ, 0 < d ∧ ∀ x y : ℤ, S.form x y = d * (x * y / 2) := by
  obtain ⟨d, hd, h⟩ := S.exists_form_simpleRoot_self 0
  refine ⟨d, hd, fun x y => ?_⟩
  have hf : ∀ a b : ℤ, S.form a b = a * b * S.form 1 1 := fun a b => by
    calc S.form a b = S.form (a • (1 : ℤ)) (b • (1 : ℤ)) := by simp
      _ = a * b * S.form 1 1 := by
        rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
        ring
  have hα : sl2.simpleRoot 0 = 2 := rfl
  rw [hα, hf] at h
  have h1 : S.form 1 1 = d / 2 := by
    push_cast at h
    linarith
  rw [hf, h1]
  ring

/-- The symmetrized form `(x, y) = xᵀ C⁻¹ y` of `SL₃` on the weight lattice, where `C⁻¹` is
`(1/3) [[2, 1], [1, 2]]`. -/
def sl3Form : sl3.SymmetrizedForm :=
  ofGram _ isGeneralizedCartan_a2 !![2 / 3, 1 / 3; 1 / 3, 2 / 3]
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun _ => 1) (fun _ => one_pos)
    (fun i l => by fin_cases i <;> fin_cases l <;> norm_num [Fin.sum_univ_two])

/-- The form of `SL₃` in the coordinates of the fundamental weights. -/
theorem sl3Form_apply (x y : Fin 2 → ℤ) :
    sl3Form.form x y = (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1) / 3 := by
  rw [sl3Form, ofGram_form]
  simp [Fin.sum_univ_two]
  ring

/-- For `SL₃` the simple roots have square length `2` and `(α₁, α₂) = -1`; the first fundamental
weight has `(ω₁, ω₁) = 2 / 3`, and the weight `ρ = ω₁ + ω₂` has `(ρ, ρ) = 2`. -/
theorem sl3Form_values :
    sl3Form.form (sl3.simpleRoot 0) (sl3.simpleRoot 0) = 2 ∧
      sl3Form.form (sl3.simpleRoot 1) (sl3.simpleRoot 1) = 2 ∧
      sl3Form.form (sl3.simpleRoot 0) (sl3.simpleRoot 1) = -1 ∧
      sl3Form.form ![1, 0] ![1, 0] = 2 / 3 ∧
      sl3Form.form ![1, 1] ![1, 1] = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sl3Form_apply]
    norm_num [sl3, ofDual_simpleRoot]
  · rw [sl3Form_apply]
    norm_num [sl3, ofDual_simpleRoot]
  · rw [sl3Form_apply]
    norm_num [sl3, ofDual_simpleRoot]
  · rw [sl3Form_apply]
    norm_num
  · rw [sl3Form_apply]
    norm_num

/-- The simply connected root datum of type `B₂`, with simple roots `(2, -1)` and `(-2, 2)`. -/
def b2 : (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatum (Fin 2 → ℤ)
    (Dual ℤ (Fin 2 → ℤ)) :=
  ofDual _ isGeneralizedCartan_b2

/-- The symmetrized form of type `B₂` with `d = (1, 2)`. -/
def b2Form : b2.SymmetrizedForm :=
  ofGram _ isGeneralizedCartan_b2 !![1, 1; 1, 2]
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) ![1, 2]
    (fun i => by fin_cases i <;> decide)
    (fun i l => by fin_cases i <;> fin_cases l <;> norm_num [Fin.sum_univ_two])

/-- For `B₂` the short simple root has square length `2`, the long one `4`, and
`(α₁, α₂) = -2 = d₁ a₁₂ = d₂ a₂₁`. -/
theorem b2Form_values :
    b2Form.form (b2.simpleRoot 0) (b2.simpleRoot 0) = 2 ∧
      b2Form.form (b2.simpleRoot 1) (b2.simpleRoot 1) = 4 ∧
      b2Form.form (b2.simpleRoot 0) (b2.simpleRoot 1) = -2 ∧
      b2Form.form (b2.simpleRoot 1) (b2.simpleRoot 0) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [b2Form, ofGram_form]
      norm_num [Fin.sum_univ_two, b2, ofDual_simpleRoot]

/-- A generalized Cartan matrix of rank three that is not symmetrizable. -/
theorem isGeneralizedCartan_nonSymm :
    (!![2, -1, -1; -2, 2, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).IsGeneralizedCartan :=
  ⟨by decide, fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢,
    fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

/-- The rank three matrix of `isGeneralizedCartan_nonSymm` is not symmetrizable. -/
theorem not_isSymmetrizable_nonSymm :
    ¬ (!![2, -1, -1; -2, 2, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).IsSymmetrizable := by
  rintro ⟨d, hd, h⟩
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  have h0 := hd 0
  simp at h01 h02 h12
  omega

/-- A root datum whose Cartan matrix is not symmetrizable. -/
def nonSymm : (!![2, -1, -1; -2, 2, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).RootDatum
    (Fin 3 → ℤ) (Dual ℤ (Fin 3 → ℤ)) :=
  ofDual _ isGeneralizedCartan_nonSymm

/-- The root datum `nonSymm` has no symmetrized form. -/
theorem isEmpty_symmetrizedForm_nonSymm : IsEmpty nonSymm.SymmetrizedForm :=
  isEmpty_symmetrizedForm not_isSymmetrizable_nonSymm

/-- The Cartan matrix of `SL₂` has a root datum with a symmetrized form in which the simple root
has square length `2`. -/
theorem exists_symmetrizedForm_a1 :
    ∃ (D : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ) (S : D.SymmetrizedForm),
      S.form (D.simpleRoot 0) (D.simpleRoot 0) = 2 :=
  ⟨sl2, sl2Form, sl2Form_simpleRoot_and_fundamentalWeight.1⟩

end SymmetrizedForm

/-! ### Quivers with a compatible automorphism -/

section WithAutomorphism

/-- An arrow of a quiver with a compatible automorphism is not a loop. -/
theorem left_ne_right {V : Type*} [Quiver V] (Q : Quiver.WithAutomorphism V)
    (h : Quiver.Total V) : h.left ≠ h.right := fun e =>
  Q.not_sameCycle h (e ▸ Equiv.Perm.SameCycle.refl _ _)

/-- A quiver with a loop has no compatible automorphism. -/
theorem isEmpty_of_loop {V : Type*} [Quiver V] (i : V) (f : i ⟶ i) :
    IsEmpty (Quiver.WithAutomorphism V) :=
  ⟨fun Q => left_ne_right Q ⟨i, i, f⟩ rfl⟩

/-- The two ends of an arrow lie in different orbits of the vertices. -/
theorem mk_left_ne_mk_right {V : Type*} [Quiver V] (Q : Quiver.WithAutomorphism V)
    (h : Quiver.Total V) : (Quotient.mk'' h.left : Q.Orbit) ≠ Quotient.mk'' h.right := fun e =>
  Q.not_sameCycle h (Quotient.eq''.mp e)

/-- The automorphism carries arrows from `i` to `j` to arrows from `a i` to `a j`, and every
arrow from `a i` to `a j` comes from one: there is an arrow between the images exactly when
there is one between the vertices. -/
theorem nonempty_hom_vertexAut_iff :
    ∀ (V : Type) [Quiver.{0} V] (Q : Quiver.WithAutomorphism V) (i j : V),
      Nonempty (Q.vertexAut i ⟶ Q.vertexAut j) ↔ Nonempty (i ⟶ j) := by
  intro V _ Q i j
  constructor
  · rintro ⟨g⟩
    have hl := Q.left_arrowAut (Q.arrowAut.symm ⟨_, _, g⟩)
    have hr := Q.right_arrowAut (Q.arrowAut.symm ⟨_, _, g⟩)
    rw [Equiv.apply_symm_apply] at hl hr
    exact ⟨Quiver.homOfEq (Q.arrowAut.symm ⟨_, _, g⟩).hom (Q.vertexAut.injective hl.symm)
      (Q.vertexAut.injective hr.symm)⟩
  · rintro ⟨f⟩
    exact ⟨Quiver.homOfEq (Q.arrowAut ⟨i, j, f⟩).hom (Q.left_arrowAut _) (Q.right_arrowAut _)⟩

/-- A quiver with infinitely many arrows from one vertex to another has no compatible
automorphism. -/
theorem isEmpty_of_infinite_hom :
    ∀ (V : Type) [Quiver.{0} V] (i j : V), Infinite (i ⟶ j) →
      IsEmpty (Quiver.WithAutomorphism V) := by
  intro V _ i j h
  exact ⟨fun Q => not_finite_iff_infinite.mpr h (Q.finite_hom i j)⟩

/-- The identity is a compatible automorphism of a quiver without loops in which any two
vertices are joined by finitely many arrows. -/
def refl (V : Type*) [Quiver V] (hfin : ∀ i j : V, Finite (i ⟶ j))
    (hloop : ∀ i : V, IsEmpty (i ⟶ i)) : Quiver.WithAutomorphism V where
  vertexAut := 1
  arrowAut := 1
  left_arrowAut _ := rfl
  right_arrowAut _ := rfl
  finite_hom := hfin
  not_sameCycle h hs := by
    have e : h.left = h.right := Equiv.Perm.sameCycle_one.mp hs
    exact (hloop h.right).false (e ▸ h.hom)

/-- A quiver has a compatible automorphism exactly when it has no loop and any two of its
vertices are joined by finitely many arrows. -/
theorem nonempty_withAutomorphism_iff (V : Type*) [Quiver V] :
    Nonempty (Quiver.WithAutomorphism V) ↔
      (∀ i j : V, Finite (i ⟶ j)) ∧ ∀ i : V, IsEmpty (i ⟶ i) :=
  ⟨fun ⟨Q⟩ => ⟨Q.finite_hom, fun i => ⟨fun f => left_ne_right Q ⟨i, i, f⟩ rfl⟩⟩,
    fun ⟨hfin, hloop⟩ => ⟨refl V hfin hloop⟩⟩

/-- The two vertices of the quiver with one arrow in each direction. -/
def TwoCycle : Type := Bool

/-- The quiver with two vertices and one arrow in each direction. -/
abbrev twoCycleQuiver : Quiver.{0} TwoCycle := ⟨fun i j : Bool => PLift (i ≠ j)⟩

attribute [local instance] twoCycleQuiver

/-- In the quiver with two vertices and one arrow in each direction, a compatible automorphism
fixes both vertices: the exchange of the vertices respects the arrows, and puts the two ends of
an arrow into one orbit. -/
theorem vertexAut_eq_one_of_twoCycle : ∀ Q : Quiver.WithAutomorphism TwoCycle, Q.vertexAut = 1 := by
  intro Q
  ext b
  by_contra hb
  have h1 : Q.vertexAut b = !(b : Bool) := Bool.eq_not_iff.mpr hb
  exact Q.not_sameCycle ⟨b, (!(b : Bool) : Bool), ⟨by cases (b : Bool) <;> decide⟩⟩
    ⟨1, by rw [zpow_one]; exact h1⟩

/-- The quiver `0 → 1 ← 2` of type `A₃`. -/
abbrev a3Quiver : Quiver.{0} (Fin 3) := ⟨fun i j => PLift (i ≠ 1 ∧ j = 1)⟩

attribute [local instance] a3Quiver

/-- The automorphism of the quiver `0 → 1 ← 2` that exchanges the vertices `0` and `2`, and
with them the two arrows. -/
def foldA3 : Quiver.WithAutomorphism (Fin 3) where
  vertexAut := Equiv.swap 0 2
  arrowAut := Function.Involutive.toPerm
    (fun h => ⟨Equiv.swap 0 2 h.left, Equiv.swap 0 2 h.right,
      ⟨fun e => h.hom.down.1 ((Equiv.swap (0 : Fin 3) 2).injective
          (e.trans (show (1 : Fin 3) = Equiv.swap 0 2 1 by decide))),
        (congrArg (Equiv.swap (0 : Fin 3) 2) h.hom.down.2).trans (by decide)⟩⟩)
    (fun h => by
      obtain ⟨l, r, ⟨hl, hr⟩⟩ := h
      subst hr
      fin_cases l
      · rfl
      · exact absurd rfl hl
      · rfl)
  left_arrowAut _ := rfl
  right_arrowAut _ := rfl
  finite_hom i j := (inferInstance : Finite (PLift (i ≠ 1 ∧ j = 1)))
  not_sameCycle h hs := by
    obtain ⟨l, r, ⟨hl, hr⟩⟩ := h
    subst hr
    have h1 : Equiv.swap (0 : Fin 3) 2 l = l :=
      hs.apply_eq_self_iff.mpr (show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide)
    fin_cases l
    · exact absurd h1 (by decide)
    · exact hl rfl
    · exact absurd h1 (by decide)

/-- The quiver `0 → 1 ← 2` with the exchange of `0` and `2` has two orbits of vertices: that
of the two ends and that of the middle vertex. -/
theorem foldA3_orbit :
    (Quotient.mk'' 0 : foldA3.Orbit) = Quotient.mk'' 2 ∧
      (Quotient.mk'' 0 : foldA3.Orbit) ≠ Quotient.mk'' 1 :=
  ⟨Quotient.eq''.mpr ⟨1, by rw [zpow_one]; rfl⟩,
    mk_left_ne_mk_right foldA3 ⟨0, 1, ⟨by decide, rfl⟩⟩⟩

/-- The orbits of the vertices of `0 → 1 ← 2` under the exchange of `0` and `2` are finite. -/
theorem foldA3_finite (i : foldA3.Orbit) : {x : Fin 3 | Quotient.mk'' x = i}.Finite :=
  Set.toFinite _

/-- Folding the quiver `0 → 1 ← 2` of type `A₃` by the exchange of `0` and `2` gives the Cartan
datum of type `B₂`: the orbit of the ends has `i · i = 4`, the middle vertex has `j · j = 2`, and
`i · j = -2`. -/
theorem foldA3_cartanPairing :
    foldA3.cartanPairing foldA3_finite (Quotient.mk'' 0) (Quotient.mk'' 0) = 4 ∧
      foldA3.cartanPairing foldA3_finite (Quotient.mk'' 1) (Quotient.mk'' 1) = 2 ∧
      foldA3.cartanPairing foldA3_finite (Quotient.mk'' 0) (Quotient.mk'' 1) = -2 ∧
      foldA3.cartanPairing foldA3_finite (Quotient.mk'' 1) (Quotient.mk'' 0) = -2 := by
  have h0 : (foldA3_finite (Quotient.mk'' 0)).toFinset = {0, 2} := by
    ext x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    fin_cases x
    · simp
    · simpa using foldA3_orbit.2.symm
    · simpa using foldA3_orbit.1.symm
  have h1 : (foldA3_finite (Quotient.mk'' 1)).toFinset = {1} := by
    ext x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    fin_cases x
    · simpa using foldA3_orbit.2
    · simp
    · simpa using foldA3_orbit.1 ▸ foldA3_orbit.2
  have hcard : ∀ i j : foldA3.Orbit, i = Quotient.mk'' 0 → j = Quotient.mk'' 1 →
      Nat.card {h : Quiver.Total (Fin 3) // (Quotient.mk'' h.left = i ∧ Quotient.mk'' h.right = j) ∨
        (Quotient.mk'' h.left = j ∧ Quotient.mk'' h.right = i)} = 2 := by
    rintro i j rfl rfl
    have e : {h : Quiver.Total (Fin 3) // (Quotient.mk'' h.left = (Quotient.mk'' 0 : foldA3.Orbit) ∧
        Quotient.mk'' h.right = (Quotient.mk'' 1 : foldA3.Orbit)) ∨
        (Quotient.mk'' h.left = (Quotient.mk'' 1 : foldA3.Orbit) ∧
          Quotient.mk'' h.right = (Quotient.mk'' 0 : foldA3.Orbit))} ≃ {l : Fin 3 // l ≠ 1} :=
      { toFun := fun h => ⟨h.1.left, h.1.hom.down.1⟩
        invFun := fun l => ⟨⟨l.1, 1, ⟨l.2, rfl⟩⟩, Or.inl ⟨by
          obtain ⟨l, hl⟩ := l
          fin_cases l
          · rfl
          · exact absurd rfl hl
          · exact foldA3_orbit.1.symm, rfl⟩⟩
        left_inv := fun h => by
          obtain ⟨⟨l, r, ⟨hl, hr⟩⟩, h⟩ := h
          subst hr
          rfl
        right_inv := fun l => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Quiver.WithAutomorphism.cartanPairing, if_pos rfl, h0]
    rfl
  · rw [Quiver.WithAutomorphism.cartanPairing, if_pos rfl, h1]
    rfl
  · rw [Quiver.WithAutomorphism.cartanPairing, if_neg foldA3_orbit.2, hcard _ _ rfl rfl]
    rfl
  · rw [Quiver.WithAutomorphism.cartanPairing, if_neg foldA3_orbit.2.symm]
    have h := hcard _ _ rfl rfl
    simp only [or_comm] at h ⊢
    rw [h]
    rfl

/-- The Cartan matrix of the folding of `0 → 1 ← 2` is that of type `B₂`, with `-1` in the row
of the orbit of the ends and `-2` in the row of the middle vertex. -/
theorem foldA3_cartanMatrix :
    foldA3.cartanMatrix foldA3_finite (Quotient.mk'' 0) (Quotient.mk'' 1) = -1 ∧
      foldA3.cartanMatrix foldA3_finite (Quotient.mk'' 1) (Quotient.mk'' 0) = -2 ∧
      foldA3.cartanMatrix foldA3_finite (Quotient.mk'' 0) (Quotient.mk'' 0) = 2 ∧
      foldA3.cartanMatrix foldA3_finite (Quotient.mk'' 1) (Quotient.mk'' 1) = 2 := by
  obtain ⟨h00, h11, h01, h10⟩ := foldA3_cartanPairing
  simp only [Quiver.WithAutomorphism.cartanMatrix, h00, h11, h01, h10]
  decide

end WithAutomorphism

/-! ### The graph of a matrix -/

/-- Two indices are joined in the graph of `C` when they are distinct and one of the two entries
of `C` between them is not zero. -/
theorem dynkinGraph_adj {I : Type*} (C : Matrix I I ℤ) (i j : I) :
    (Matrix.dynkinGraph C).Adj i j ↔ i ≠ j ∧ (C i j ≠ 0 ∨ C j i ≠ 0) :=
  SimpleGraph.fromRel_adj _ i j

/-- For a generalized Cartan matrix two distinct indices are joined exactly when the number
`aᵢⱼ aⱼᵢ` of bonds between them in the Dynkin diagram is not zero. -/
theorem dynkinGraph_adj_iff_mul_ne_zero {I : Type*} {C : Matrix I I ℤ}
    (hC : C.IsGeneralizedCartan) (i j : I) :
    (Matrix.dynkinGraph C).Adj i j ↔ i ≠ j ∧ C i j * C j i ≠ 0 := by
  rw [dynkinGraph_adj]
  have h0 := hC.eq_zero_iff i j
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, mul_ne_zero h fun h' => h (h0.mpr h')⟩
    · exact ⟨hne, mul_ne_zero (fun h' => h (h0.mp h')) h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl (left_ne_zero_of_mul h)⟩

/-- In a root datum two distinct indices are joined in the graph of its matrix exactly when the
simple coroot of one does not kill the simple root of the other. -/
theorem dynkinGraph_adj_iff_pairing_ne_zero {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {C : Matrix I I ℤ} (D : C.RootDatum X Y) (i j : I) :
    (Matrix.dynkinGraph C).Adj i j ↔
      i ≠ j ∧ D.pairing (D.simpleCoroot i) (D.simpleRoot j) ≠ 0 := by
  rw [dynkinGraph_adj, D.pairing_simpleCoroot_simpleRoot]
  have h0 := D.isGeneralizedCartan.eq_zero_iff i j
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, fun h' => h (h0.mp h')⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- The graph of the transposed matrix is the same graph: it keeps no orientation. -/
theorem dynkinGraph_transpose {I : Type*} (C : Matrix I I ℤ) :
    Matrix.dynkinGraph Cᵀ = Matrix.dynkinGraph C := by
  ext i j
  rw [dynkinGraph_adj, dynkinGraph_adj, Matrix.transpose_apply, Matrix.transpose_apply, or_comm]

/-- The graph of type `A₂` is the edge joining the two indices. -/
theorem dynkinGraph_a2 :
    Matrix.dynkinGraph (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = ⊤ := by
  ext i j
  rw [dynkinGraph_adj, SimpleGraph.top_adj]
  fin_cases i <;> fin_cases j <;> simp

/-- The graph of type `B₂` is the same edge: the double bond and its arrow are read from the
entries `-2` and `-1` of the matrix, not from the graph. -/
theorem dynkinGraph_b2 :
    Matrix.dynkinGraph (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = ⊤ := by
  ext i j
  rw [dynkinGraph_adj, SimpleGraph.top_adj]
  fin_cases i <;> fin_cases j <;> simp

/-- The graph of type `A₁ × A₁` has no edge. -/
theorem dynkinGraph_a1_a1 :
    Matrix.dynkinGraph (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) = ⊥ := by
  ext i j
  rw [dynkinGraph_adj, SimpleGraph.bot_adj]
  fin_cases i <;> fin_cases j <;> simp

/-- The graph of type `A₃` is the path `0 — 1 — 2`: the two ends are not joined. -/
theorem dynkinGraph_a3 :
    (Matrix.dynkinGraph (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ)).Adj 0 1 ∧
      (Matrix.dynkinGraph (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ)).Adj 1 2 ∧
      ¬ (Matrix.dynkinGraph (!![2, -1, 0; -1, 2, -1; 0, -1, 2] :
        Matrix (Fin 3) (Fin 3) ℤ)).Adj 0 2 := by
  simp [dynkinGraph_adj]

end Matrix.RootDatum.Sanity
