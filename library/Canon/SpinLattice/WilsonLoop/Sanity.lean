import Canon.SpinLattice.MajoranaHamiltonian.Sanity
import Canon.SpinLattice.WilsonLoop
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Tests for `SpinLattice.wilsonLoop`

* The expression of a path in a family `σ` is the product of the expressions `K` of the steps,
  from the last step to the first (`pathOperator_eq_prod`, `pathOperator_three`), and that of a
  path followed by another is the product of the two (`pathOperator_append`). In the free monoid
  on the letters `σ_j^α`, the closed path `0, 1, 2, 0` of a triangle gives the word
  `σ_0^y σ_2^y σ_2^x σ_1^x σ_1^z σ_0^z` (`triangleWalk_word`), and the opposite direction
  another word (`triangleWalk_word_ne_reverse`).
* The Wilson loop of the triangle is `-i σ_0^x σ_1^y σ_2^z` (`wilsonLoop_triangleWalk`); it flips
  the spins `0` and `1` of the state with all spins up (`wilsonLoop_triangleWalk_single`) and has
  square `-1`. The opposite direction gives `i σ_0^x σ_1^y σ_2^z`, the inverse and another
  operator (`wilsonLoop_reverse_mul`, `wilsonLoop_triangleWalk_reverse_ne`).
* The Wilson loop of a path there and back is `1` (`wilsonLoop_back`); the path operator of one
  step is `σ_1^z σ_0^z`, which is not `1` (`pathOperator_stepWalk_ne_one`).
* The Wilson loop commutes with the Pauli operators of the sites off the path
  (`commute_pauli_wilsonLoop`).
* On the honeycomb lattice of the Kitaev model (`honeycomb`, `honeycombLabels`), the Wilson loop
  of the closed path round a hexagon is the product of the Pauli operators of its six sites of
  the types `x`, `y`, `z`, `x`, `y`, `z` (`wilsonLoop_hexagonWalk`).
* For Majorana operators (`majoranaHamiltonian.IsMajorana`) and the representatives
  `i b_j^α c_j` of the Pauli operators, the path operator is
  `(∏ (-i û_{j_s j_{s-1}})) c_{j_n} c_{j_0}` (`pathOperator_spin`), and for a closed path it is
  the product `∏ (-i û_{j_s j_{s-1}})` (`pathOperator_spin_closed`), which commutes with the
  operators `D_l` (`commute_fermionProduct_gauge`); a linear map that carries the Pauli operators
  to their representatives carries the Wilson loop to this product
  (`fermionProduct_mulVec_intertwine`). Matrices for two sites give the values
  `pathOperator_spin_stepWalk` and `fermionProduct_backWalk`.
-/

namespace SpinLattice.wilsonLoop

open SimpleGraph kitaevHamiltonian Quantum

section Monoid

variable {V : Type*} {G : SimpleGraph V} {A : Type*} [Monoid A] (σ : Fin 3 → V → A)
  (C : G.EdgeLabeling (Fin 3))

/-- The expression `K_jk` is the product of the elements of the two sites in the direction of
the link. -/
theorem bond_eq {j k : V} (h : G.Adj j k) :
    bond σ C h = σ (C ⟨s(j, k), h⟩) j * σ (C ⟨s(j, k), h⟩) k :=
  rfl

/-- The expression of a path with no step is `1`. -/
theorem pathOperator_nil (j : V) : pathOperator σ C (Walk.nil : G.Walk j j) = 1 :=
  rfl

/-- A first step from `j` to `k` multiplies the expression of the path on the right by
`K_kj`. -/
theorem pathOperator_cons {j k l : V} (h : G.Adj j k) (p : G.Walk k l) :
    pathOperator σ C (Walk.cons h p) = pathOperator σ C p * bond σ C h.symm :=
  rfl

/-- The expression of a path of three steps:
`W(j₀, j₁, j₂, j₃) = K_{j₃ j₂} K_{j₂ j₁} K_{j₁ j₀}`. -/
theorem pathOperator_three {j₀ j₁ j₂ j₃ : V} (h₁ : G.Adj j₀ j₁) (h₂ : G.Adj j₁ j₂)
    (h₃ : G.Adj j₂ j₃) :
    pathOperator σ C (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil))) =
      bond σ C h₃.symm * bond σ C h₂.symm * bond σ C h₁.symm := by
  simp [pathOperator, mul_assoc]

/-- The expression of a path followed by another is the product of the two expressions, the
one of the first path on the right. -/
theorem pathOperator_append {j k l : V} (p : G.Walk j k) (q : G.Walk k l) :
    pathOperator σ C (p.append q) = pathOperator σ C q * pathOperator σ C p := by
  induction p with
  | nil => simp [pathOperator]
  | cons h p ih => rw [Walk.cons_append, pathOperator_cons, ih, pathOperator_cons, mul_assoc]

/-- The expression of a path is the product of the expressions `K` of its steps, taken from
the last step to the first. -/
theorem pathOperator_eq_prod {j k : V} (p : G.Walk j k) :
    pathOperator σ C p = ((p.darts.map fun d => bond σ C d.adj.symm).reverse).prod := by
  induction p with
  | nil => simp [pathOperator]
  | cons h p ih => simp [pathOperator_cons, ih]

end Monoid

/-! ### The words of a triangle -/

/-- The triangle: three sites, each two of them linked, the link between two sites carrying the
label of the third one, so that the links `{1, 2}`, `{0, 2}`, `{0, 1}` have the directions
`x`, `y`, `z`. -/
def triangleLabels : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => ![![0, 2, 1], ![2, 0, 0], ![1, 0, 0]] x y) fun x y _ => by
    revert x y
    decide

/-- The closed path `0, 1, 2, 0` in the triangle. -/
def triangleWalk : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
    (Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
      (Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 2 0 by decide) Walk.nil))

/-- The path `0, 1, 2` in the triangle. -/
def trianglePath : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 :=
  Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
    (Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide) Walk.nil)

/-- The letter `σ_j^α` of the free monoid on the pairs of a direction and a site. -/
def letter (α j : Fin 3) : FreeMonoid (Fin 3 × Fin 3) :=
  FreeMonoid.of (α, j)

/-- In the free monoid on the letters `σ_j^α` the expression of the closed path `0, 1, 2, 0`
of the triangle is the word `σ_0^y σ_2^y σ_2^x σ_1^x σ_1^z σ_0^z`, that is `K_02 K_21 K_10`. -/
theorem triangleWalk_word :
    pathOperator letter triangleLabels triangleWalk =
      letter 1 0 * letter 1 2 * (letter 0 2 * letter 0 1) * (letter 2 1 * letter 2 0) :=
  rfl

/-- In the free monoid on the letters `σ_j^α` the expression of the path `0, 1, 2` of the
triangle is the word `σ_2^x σ_1^x σ_1^z σ_0^z`, that is `K_21 K_10`. -/
theorem trianglePath_word :
    pathOperator letter triangleLabels trianglePath =
      letter 0 2 * letter 0 1 * (letter 2 1 * letter 2 0) :=
  rfl

/-- In the free monoid on the letters `σ_j^α` the expression depends on the direction in which
the closed path is run: the word of the path `0, 2, 1, 0` is not the word of the path
`0, 1, 2, 0`. -/
theorem triangleWalk_word_ne_reverse :
    pathOperator letter triangleLabels triangleWalk.reverse ≠
      pathOperator letter triangleLabels triangleWalk := by
  intro h
  have h' := congrArg FreeMonoid.toList h
  revert h'
  decide

/-! ### The Pauli operators -/

section Pauli

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Pauli operators of two different spins commute. -/
theorem commute_pauli_of_ne {j k : V} (h : j ≠ k) (α β : Fin 3) :
    Commute (pauli α j) (pauli β k) := by
  fin_cases α <;> fin_cases β
  · exact pauliX_mul_pauliX_comm j k
  · exact pauliX_mul_pauliY_comm_of_ne h
  · exact pauliX_mul_pauliZ_comm_of_ne h
  · exact (pauliX_mul_pauliY_comm_of_ne h.symm).symm
  · exact pauliY_mul_pauliY_comm j k
  · exact pauliY_mul_pauliZ_comm_of_ne h
  · exact (pauliX_mul_pauliZ_comm_of_ne h.symm).symm
  · exact (pauliY_mul_pauliZ_comm_of_ne h.symm).symm
  · exact pauliZ_mul_pauliZ_comm j k

/-- At one spin, `σʸ σᶻ = i σˣ`. -/
theorem pauli_one_mul_pauli_two (j : V) : pauli 1 j * pauli 2 j = Complex.I • pauli 0 j := by
  change pauliY j * pauliZ j = Complex.I • pauliX j
  rw [pauliY_eq_pauliString, pauliZ_eq_pauliString, pauliX_eq_pauliString, smul_mul_assoc,
    pauliString_mul, ZModModule.add_self]
  simp

/-- At one spin, `σᶻ σˣ = i σʸ`. -/
theorem pauli_two_mul_pauli_zero (j : V) : pauli 2 j * pauli 0 j = Complex.I • pauli 1 j := by
  change pauliZ j * pauliX j = Complex.I • pauliY j
  rw [pauliY_eq_pauliString, pauliZ_eq_pauliString, pauliX_eq_pauliString,
    pauliString_mul, smul_smul]
  simp [bitSign]

/-- At one spin, `σʸ σˣ = -i σᶻ`. -/
theorem pauli_one_mul_pauli_zero (j : V) : pauli 1 j * pauli 0 j = -Complex.I • pauli 2 j := by
  have h := congrArg (fun t => pauli 1 j * t) (pauli_one_mul_pauli_two j)
  simp only [← mul_assoc, pauli_mul_self, one_mul, mul_smul_comm] at h
  rw [h, smul_smul]
  simp

/-- At one spin, `σˣ σᶻ = -i σʸ`. -/
theorem pauli_zero_mul_pauli_two (j : V) : pauli 0 j * pauli 2 j = -Complex.I • pauli 1 j := by
  have h := congrArg (fun t => pauli 0 j * t) (pauli_zero_mul_pauli_one j)
  simp only [← mul_assoc, pauli_mul_self, one_mul, mul_smul_comm] at h
  rw [h, smul_smul]
  simp

/-- At one spin, `σᶻ σʸ = -i σˣ`. -/
theorem pauli_two_mul_pauli_one (j : V) : pauli 2 j * pauli 1 j = -Complex.I • pauli 0 j := by
  have h := congrArg (fun t => pauli 2 j * t) (pauli_two_mul_pauli_zero j)
  simp only [← mul_assoc, pauli_mul_self, one_mul, mul_smul_comm] at h
  rw [h, smul_smul]
  simp

end Pauli

/-! ### The Wilson loop -/

section Loop

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : G.EdgeLabeling (Fin 3))

/-- The Wilson loop of a closed path is the expression of the path in the Pauli operators. -/
theorem eq_pathOperator {j : V} (p : G.Walk j j) : wilsonLoop C p = pathOperator pauli C p :=
  rfl

/-- The Wilson loop of a closed path of three steps through `j`, `k`, `l` is
`K_{jl} K_{lk} K_{kj}` with `K_jk = σ_j^α σ_k^α`, `α` being the label of the link. -/
theorem wilsonLoop_three {j k l : V} (h₁ : G.Adj j k) (h₂ : G.Adj k l) (h₃ : G.Adj l j) :
    wilsonLoop C (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil))) =
      pauli (C.get j l h₃.symm) j * pauli (C.get j l h₃.symm) l *
        (pauli (C.get l k h₂.symm) l * pauli (C.get l k h₂.symm) k) *
        (pauli (C.get k j h₁.symm) k * pauli (C.get k j h₁.symm) j) :=
  pathOperator_three pauli C h₁ h₂ h₃

/-- The operator of a link does not depend on the order of its two sites: `K_jk = K_kj`. -/
theorem bond_pauli_symm {j k : V} (h : G.Adj j k) : bond pauli C h.symm = bond pauli C h := by
  rw [bond, bond, C.get_comm j k h.symm]
  exact (commute_pauli_of_ne h.ne' _ _).eq

/-- The operator of a link has square `1`. -/
theorem bond_pauli_mul_self {j k : V} (h : G.Adj j k) : bond pauli C h * bond pauli C h = 1 := by
  rw [bond, mul_assoc, ← mul_assoc (pauli _ k), ← (commute_pauli_of_ne h.ne _ _).eq, mul_assoc,
    pauli_mul_self, mul_one, pauli_mul_self]

/-- The path operator of the reversed path is the inverse of the path operator. -/
theorem pathOperator_pauli_reverse_mul {j k : V} (p : G.Walk j k) :
    pathOperator pauli C p.reverse * pathOperator pauli C p = 1 := by
  induction p with
  | nil => simp [pathOperator]
  | cons h p ih =>
    rw [Walk.reverse_cons, pathOperator_append, pathOperator_cons, pathOperator_cons,
      pathOperator_nil, one_mul, mul_assoc, ← mul_assoc _ (pathOperator pauli C p), ih, one_mul,
      bond_pauli_symm C h.symm, bond_pauli_mul_self]

/-- The Wilson loop of a closed path run in the opposite direction is the inverse of the Wilson
loop of the path. -/
theorem wilsonLoop_reverse_mul {j : V} (p : G.Walk j j) :
    wilsonLoop C p.reverse * wilsonLoop C p = 1 :=
  pathOperator_pauli_reverse_mul C p

/-- The Wilson loop of a path from `j` to a linked site `k` and back is `1`. -/
theorem wilsonLoop_back {j k : V} (h : G.Adj j k) :
    wilsonLoop C (Walk.cons h (Walk.cons h.symm Walk.nil)) = 1 := by
  change pathOperator pauli C (Walk.cons h (Walk.cons h.symm Walk.nil)) = 1
  rw [pathOperator_cons, pathOperator_cons, pathOperator_nil, one_mul, bond_pauli_symm C h.symm,
    bond_pauli_mul_self]

/-- The path operator acts on the spins of the path only: it commutes with the Pauli operators
of every site that is not on the path. -/
theorem commute_pauli_pathOperator {j k : V} (p : G.Walk j k) {l : V} (hl : l ∉ p.support)
    (α : Fin 3) : Commute (pauli α l) (pathOperator pauli C p) := by
  induction p with
  | nil => exact Commute.one_right _
  | @cons j m k h p ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hl
    have hm : l ≠ m := fun e => hl.2 (e ▸ p.start_mem_support)
    exact (ih hl.2).mul_right ((commute_pauli_of_ne hm _ _).mul_right
      (commute_pauli_of_ne hl.1 _ _))

/-- The Wilson loop acts on the spins of the path only: it commutes with the Pauli operators
of every site that is not on the path. -/
theorem commute_pauli_wilsonLoop {j : V} (p : G.Walk j j) {l : V} (hl : l ∉ p.support)
    (α : Fin 3) : Commute (pauli α l) (wilsonLoop C p) :=
  commute_pauli_pathOperator C p hl α

end Loop

/-! ### The triangle -/

section Triangle

/-- For the spins 1/2 at the three sites of the triangle, the Wilson loop of the closed path
`0, 1, 2, 0` is `-i σ_0^x σ_1^y σ_2^z`: at each site the two Pauli operators of the links of
the path multiply to the operator of the third direction. -/
theorem wilsonLoop_triangleWalk :
    wilsonLoop triangleLabels triangleWalk =
      -Complex.I • (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3)) := by
  have h : wilsonLoop triangleLabels triangleWalk =
      pauli 1 (0 : Fin 3) * pauli 1 (2 : Fin 3) * (pauli 0 (2 : Fin 3) * pauli 0 (1 : Fin 3)) *
        (pauli 2 (1 : Fin 3) * pauli 2 (0 : Fin 3)) := by
    change 1 * _ * _ * _ = _
    rw [one_mul]
    rfl
  have h20 : pauli 2 (2 : Fin 3) * pauli 2 (0 : Fin 3) =
      pauli 2 (0 : Fin 3) * pauli 2 (2 : Fin 3) := (commute_pauli_of_ne (by decide) 2 2).eq
  have h10 : pauli 1 (1 : Fin 3) * pauli 2 (0 : Fin 3) =
      pauli 2 (0 : Fin 3) * pauli 1 (1 : Fin 3) := (commute_pauli_of_ne (by decide) 1 2).eq
  have h21 : pauli 2 (2 : Fin 3) * pauli 1 (1 : Fin 3) =
      pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3) := (commute_pauli_of_ne (by decide) 2 1).eq
  calc wilsonLoop triangleLabels triangleWalk
      = pauli 1 (0 : Fin 3) * (pauli 1 (2 : Fin 3) * pauli 0 (2 : Fin 3)) *
          (pauli 0 (1 : Fin 3) * pauli 2 (1 : Fin 3)) * pauli 2 (0 : Fin 3) := by
        rw [h]; simp only [mul_assoc]
    _ = pauli 1 (0 : Fin 3) * (-Complex.I • pauli 2 (2 : Fin 3)) *
          (-Complex.I • pauli 1 (1 : Fin 3)) * pauli 2 (0 : Fin 3) := by
        rw [pauli_one_mul_pauli_zero, pauli_zero_mul_pauli_two]
    _ = (-Complex.I * -Complex.I) •
          (pauli 1 (0 : Fin 3) *
            (pauli 2 (2 : Fin 3) * (pauli 1 (1 : Fin 3) * pauli 2 (0 : Fin 3)))) := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = (-Complex.I * -Complex.I) •
          (pauli 1 (0 : Fin 3) * pauli 2 (0 : Fin 3) * pauli 1 (1 : Fin 3) *
            pauli 2 (2 : Fin 3)) := by
        rw [h10, ← mul_assoc (pauli 2 (2 : Fin 3)), h20, mul_assoc (pauli 2 (0 : Fin 3)), h21]
        simp only [mul_assoc]
    _ = -Complex.I • (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3)) := by
        rw [pauli_one_mul_pauli_two, smul_mul_assoc, smul_mul_assoc, smul_smul]
        congr 1
        rw [neg_mul_neg, Complex.I_mul_I]
        ring

/-- The product `σ_0^x σ_1^y σ_2^z` of Pauli operators of three different spins has
square `1`. -/
theorem pauli_triple_mul_self :
    pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3) *
      (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3)) = 1 := by
  have h20 : pauli 2 (2 : Fin 3) * pauli 0 (0 : Fin 3) =
      pauli 0 (0 : Fin 3) * pauli 2 (2 : Fin 3) := (commute_pauli_of_ne (by decide) 2 0).eq
  have h10 : pauli 1 (1 : Fin 3) * pauli 0 (0 : Fin 3) =
      pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) := (commute_pauli_of_ne (by decide) 1 0).eq
  have h21 : pauli 2 (2 : Fin 3) * pauli 1 (1 : Fin 3) =
      pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3) := (commute_pauli_of_ne (by decide) 2 1).eq
  calc pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3) *
        (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3))
      = pauli 0 (0 : Fin 3) * (pauli 1 (1 : Fin 3) * (pauli 2 (2 : Fin 3) * pauli 0 (0 : Fin 3)) *
          pauli 1 (1 : Fin 3)) * pauli 2 (2 : Fin 3) := by simp only [mul_assoc]
    _ = pauli 0 (0 : Fin 3) * (pauli 1 (1 : Fin 3) * pauli 0 (0 : Fin 3)) *
          (pauli 2 (2 : Fin 3) * pauli 1 (1 : Fin 3)) * pauli 2 (2 : Fin 3) := by
        rw [h20]; simp only [mul_assoc]
    _ = pauli 0 (0 : Fin 3) * pauli 0 (0 : Fin 3) * (pauli 1 (1 : Fin 3) * pauli 1 (1 : Fin 3)) *
          (pauli 2 (2 : Fin 3) * pauli 2 (2 : Fin 3)) := by
        rw [h10, h21]; simp only [mul_assoc]
    _ = 1 := by simp only [pauli_mul_self, mul_one]

/-- The Wilson loop depends on the direction in which the closed path is run: for the triangle
the path `0, 2, 1, 0` gives `i σ_0^x σ_1^y σ_2^z`. -/
theorem wilsonLoop_triangleWalk_reverse :
    wilsonLoop triangleLabels triangleWalk.reverse =
      Complex.I • (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3)) := by
  have hW : wilsonLoop triangleLabels triangleWalk *
      (Complex.I • (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3))) = 1 := by
    rw [wilsonLoop_triangleWalk, smul_mul_smul_comm, pauli_triple_mul_self, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  calc wilsonLoop triangleLabels triangleWalk.reverse
      = wilsonLoop triangleLabels triangleWalk.reverse * (wilsonLoop triangleLabels triangleWalk *
          (Complex.I • (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3)))) := by
        rw [hW, mul_one]
    _ = Complex.I • (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3)) := by
        rw [← mul_assoc, wilsonLoop_reverse_mul, one_mul]

/-- For the triangle the Wilson loops of the two directions are different operators. -/
theorem wilsonLoop_triangleWalk_reverse_ne :
    wilsonLoop triangleLabels triangleWalk.reverse ≠ wilsonLoop triangleLabels triangleWalk := by
  rw [wilsonLoop_triangleWalk_reverse, wilsonLoop_triangleWalk]
  intro h
  have h1 := congrArg
    (fun T => T * (pauli 0 (0 : Fin 3) * pauli 1 (1 : Fin 3) * pauli 2 (2 : Fin 3))) h
  simp only [smul_mul_assoc, pauli_triple_mul_self] at h1
  have h2 := congrArg
    (fun T : EuclideanSpace ℂ (Fin 3 → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin 3 → ZMod 2) =>
      T (EuclideanSpace.single 0 1) 0) h1
  simp at h2
  exact Complex.I_ne_zero (by linear_combination h2 / 2)

/-- The Wilson loop of the triangle is not a multiple of the identity by a sign: its square
is `-1`. -/
theorem wilsonLoop_triangleWalk_mul_self :
    wilsonLoop triangleLabels triangleWalk * wilsonLoop triangleLabels triangleWalk = -1 := by
  rw [wilsonLoop_triangleWalk, smul_mul_smul_comm, pauli_triple_mul_self, neg_mul_neg,
    Complex.I_mul_I]
  module

end Triangle

section TriangleBasis

/-- The Wilson loop of the triangle on the basis state with the three spins up: the spins `0`
and `1` are flipped, with the phase `1`. -/
theorem wilsonLoop_triangleWalk_single :
    wilsonLoop triangleLabels triangleWalk (EuclideanSpace.single 0 1) =
      EuclideanSpace.single (Pi.single 0 1 + Pi.single 1 1) 1 := by
  have h : wilsonLoop triangleLabels triangleWalk =
      pauliY (0 : Fin 3) * pauliY (2 : Fin 3) * (pauliX (2 : Fin 3) * pauliX (1 : Fin 3)) *
        (pauliZ (1 : Fin 3) * pauliZ (0 : Fin 3)) := by
    change 1 * _ * _ * _ = _
    rw [one_mul]
    rfl
  rw [h]
  simp only [mul_apply_eq_comp, pauliX_single, pauliY_single, pauliZ_single]
  have e : (0 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 2 1 + Pi.single 0 1 : Fin 3 → ZMod 2) =
      Pi.single 0 1 + Pi.single 1 1 := by decide
  have c1 : (0 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 2 1 : Fin 3 → ZMod 2) 0 = 0 := by
    decide
  have c2 : ¬(0 + Pi.single 1 1 + Pi.single 2 1 : Fin 3 → ZMod 2) 2 = 0 := by decide
  rw [e, if_pos c1, if_neg c2]
  simp

end TriangleBasis

/-! ### Two spins -/

section TwoSpins

/-- The lattice of two linked sites whose link has the direction `z`. -/
def zLabels : (⊤ : SimpleGraph (Fin 2)).EdgeLabeling (Fin 3) := fun _ => 2

/-- The path `0, 1` of one step. -/
def stepWalk : (⊤ : SimpleGraph (Fin 2)).Walk 0 1 :=
  Walk.cons (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide) Walk.nil

/-- The closed path `0, 1, 0`. -/
def backWalk : (⊤ : SimpleGraph (Fin 2)).Walk 0 0 :=
  Walk.cons (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
    (Walk.cons (show (⊤ : SimpleGraph (Fin 2)).Adj 1 0 by decide) Walk.nil)

/-- For two spins 1/2 linked in the direction `z`, the path operator of the path `0, 1` is
`K_10 = σ_1^z σ_0^z`. -/
theorem pathOperator_stepWalk :
    pathOperator pauli zLabels stepWalk = pauliZ (1 : Fin 2) * pauliZ (0 : Fin 2) :=
  one_mul _

/-- The path operator `σ_1^z σ_0^z` of one step multiplies the basis state of the two spins
`s_0`, `s_1` by `1` if the spins are equal and by `-1` if they are opposite. -/
theorem pathOperator_stepWalk_single (s : Fin 2 → ZMod 2) :
    pathOperator pauli zLabels stepWalk (EuclideanSpace.single s 1) =
      EuclideanSpace.single s (if s 0 = s 1 then 1 else -1) := by
  rw [pathOperator_stepWalk, mul_apply_eq_comp, pauliZ_single, pauliZ_single]
  rcases bit_eq_zero_or_one (s 0) with h0 | h0 <;> rcases bit_eq_zero_or_one (s 1) with h1 | h1 <;>
    simp [h0, h1]

/-- The path operator of an open path is not `1` in general: for two spins 1/2 linked in the
direction `z`, the path operator of the path `0, 1` is not `1`. -/
theorem pathOperator_stepWalk_ne_one : pathOperator pauli zLabels stepWalk ≠ 1 := by
  intro h
  have h1 := pathOperator_stepWalk_single ![0, 1]
  rw [h] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2 → ZMod 2) => v ![0, 1]) h1
  simp at h2
  norm_num at h2

/-- For two spins 1/2 the Wilson loop of the closed path `0, 1, 0` is `1`. -/
theorem wilsonLoop_backWalk : wilsonLoop zLabels backWalk = 1 :=
  wilsonLoop_back zLabels _

end TwoSpins

/-! ### The honeycomb lattice -/

section Honeycomb

/-- Two sites of the honeycomb lattice are joined by links of at most one type. -/
theorem isLink_type_unique {α β : Fin 3} {j k : Site} (h : IsLink α j k ∨ IsLink α k j)
    (h' : IsLink β j k ∨ IsLink β k j) : α = β := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h.type_unique h'
  · exact absurd (h.even.symm.trans h'.odd) (by decide)
  · exact absurd (h'.even.symm.trans h.odd) (by decide)
  · exact h.type_unique h'

/-- The honeycomb lattice of the Kitaev model on a finite set `Λ` of its sites: two sites of `Λ`
are linked when a link of one of the three types joins them. -/
def honeycomb (Λ : Finset Site) : SimpleGraph Λ where
  Adj j k := ∃ α, IsLink α j k ∨ IsLink α k j
  symm := ⟨fun _ _ ⟨α, h⟩ => ⟨α, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.elim (fun h => h.ne rfl) fun h => h.ne rfl⟩

/-- The type of the link between two linked sites of the honeycomb lattice. -/
def linkType (j k : Site) : Fin 3 :=
  if IsLink 0 j k ∨ IsLink 0 k j then 0 else if IsLink 1 j k ∨ IsLink 1 k j then 1 else 2

/-- The type of the link between two sites joined by a link of the type `α` is `α`. -/
theorem linkType_of_isLink {α : Fin 3} {j k : Site} (h : IsLink α j k ∨ IsLink α k j) :
    linkType j k = α := by
  unfold linkType
  split_ifs with h0 h1
  · exact isLink_type_unique h0 h
  · exact isLink_type_unique h1 h
  · fin_cases α
    · exact absurd h h0
    · exact absurd h h1
    · rfl

/-- The type of a link does not depend on the order of its two sites. -/
theorem linkType_comm (j k : Site) : linkType j k = linkType k j := by
  simp only [linkType, or_comm]

/-- The direction labels of the links of the honeycomb lattice on a finite set `Λ` of sites:
the label of a link is its type. -/
def honeycombLabels (Λ : Finset Site) : (honeycomb Λ).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun j k _ => linkType j k) fun j k _ => linkType_comm k j

/-- The label of a link of the type `α` is `α`. -/
theorem honeycombLabels_get {Λ : Finset Site} {α : Fin 3} {j k : Λ}
    (h : IsLink α j k ∨ IsLink α k j) (hadj : (honeycomb Λ).Adj j k) :
    (honeycombLabels Λ).get j k hadj = α :=
  linkType_of_isLink h

/-- The six sites of a hexagon of the honeycomb lattice: the sites `(p, 0)`, `(p, 1)`,
`(p + (1, 0), 0)`, `(p + (1, -1), 1)`, `(p + (1, -1), 0)`, `(p + (0, -1), 1)` for the cell
`p = (0, 0)`. -/
def hexagon : Finset Site :=
  {((0, 0), 0), ((0, 0), 1), ((1, 0), 0), ((1, -1), 1), ((1, -1), 0), ((0, -1), 1)}

/-- The sites of the hexagon, in the order of the circle. -/
def hexagonSite (i : Fin 6) : hexagon :=
  ⟨![((0, 0), 0), ((0, 0), 1), ((1, 0), 0), ((1, -1), 1), ((1, -1), 0), ((0, -1), 1)] i, by
    revert i
    decide⟩

/-- The closed path round the hexagon, through its six sites in the order of the circle: its
steps are links of the types `z`, `x`, `y`, `z`, `x`, `y`. -/
def hexagonWalk : (honeycomb hexagon).Walk (hexagonSite 0) (hexagonSite 0) :=
  Walk.cons (show (honeycomb hexagon).Adj (hexagonSite 0) (hexagonSite 1) from
      ⟨2, Or.inl (by decide)⟩)
    (Walk.cons (show (honeycomb hexagon).Adj (hexagonSite 1) (hexagonSite 2) from
        ⟨0, Or.inr (by decide)⟩)
      (Walk.cons (show (honeycomb hexagon).Adj (hexagonSite 2) (hexagonSite 3) from
          ⟨1, Or.inl (by decide)⟩)
        (Walk.cons (show (honeycomb hexagon).Adj (hexagonSite 3) (hexagonSite 4) from
            ⟨2, Or.inr (by decide)⟩)
          (Walk.cons (show (honeycomb hexagon).Adj (hexagonSite 4) (hexagonSite 5) from
              ⟨0, Or.inl (by decide)⟩)
            (Walk.cons (show (honeycomb hexagon).Adj (hexagonSite 5) (hexagonSite 0) from
                ⟨1, Or.inr (by decide)⟩) Walk.nil)))))

end Honeycomb

section HexagonLoop

/-- On the honeycomb lattice the Wilson loop of the closed path round a hexagon is the product
of one Pauli operator for each site of the hexagon, of the type of the third link of the site,
the one that leaves the hexagon: `σ_0^x σ_1^y σ_2^z σ_3^x σ_4^y σ_5^z` for the sites in the
order of the circle (the six factors commute). -/
theorem wilsonLoop_hexagonWalk :
    wilsonLoop (honeycombLabels hexagon) hexagonWalk =
      pauli 0 (hexagonSite 0) * (pauli 2 (hexagonSite 5) * pauli 1 (hexagonSite 4) *
        pauli 0 (hexagonSite 3) * pauli 2 (hexagonSite 2) * pauli 1 (hexagonSite 1)) := by
  have l10 : ∀ h, (honeycombLabels hexagon).get (hexagonSite 1) (hexagonSite 0) h = 2 :=
    honeycombLabels_get (Or.inr (by decide))
  have l21 : ∀ h, (honeycombLabels hexagon).get (hexagonSite 2) (hexagonSite 1) h = 0 :=
    honeycombLabels_get (Or.inl (by decide))
  have l32 : ∀ h, (honeycombLabels hexagon).get (hexagonSite 3) (hexagonSite 2) h = 1 :=
    honeycombLabels_get (Or.inr (by decide))
  have l43 : ∀ h, (honeycombLabels hexagon).get (hexagonSite 4) (hexagonSite 3) h = 2 :=
    honeycombLabels_get (Or.inl (by decide))
  have l54 : ∀ h, (honeycombLabels hexagon).get (hexagonSite 5) (hexagonSite 4) h = 0 :=
    honeycombLabels_get (Or.inr (by decide))
  have l05 : ∀ h, (honeycombLabels hexagon).get (hexagonSite 0) (hexagonSite 5) h = 1 :=
    honeycombLabels_get (Or.inl (by decide))
  have h : wilsonLoop (honeycombLabels hexagon) hexagonWalk =
      pauli 1 (hexagonSite 0) * pauli 1 (hexagonSite 5) *
        (pauli 0 (hexagonSite 5) * pauli 0 (hexagonSite 4)) *
        (pauli 2 (hexagonSite 4) * pauli 2 (hexagonSite 3)) *
        (pauli 1 (hexagonSite 3) * pauli 1 (hexagonSite 2)) *
        (pauli 0 (hexagonSite 2) * pauli 0 (hexagonSite 1)) *
        (pauli 2 (hexagonSite 1) * pauli 2 (hexagonSite 0)) := by
    simp only [eq_pathOperator, hexagonWalk, pathOperator_cons, pathOperator_nil, one_mul, bond,
      l10, l21, l32, l43, l54, l05]
  have c5 : Commute (pauli 2 (hexagonSite 5)) (pauli 2 (hexagonSite 0)) :=
    commute_pauli_of_ne (by decide) 2 2
  have c4 : Commute (pauli 1 (hexagonSite 4)) (pauli 2 (hexagonSite 0)) :=
    commute_pauli_of_ne (by decide) 1 2
  have c3 : Commute (pauli 0 (hexagonSite 3)) (pauli 2 (hexagonSite 0)) :=
    commute_pauli_of_ne (by decide) 0 2
  have c2 : Commute (pauli 2 (hexagonSite 2)) (pauli 2 (hexagonSite 0)) :=
    commute_pauli_of_ne (by decide) 2 2
  have c1 : Commute (pauli 1 (hexagonSite 1)) (pauli 2 (hexagonSite 0)) :=
    commute_pauli_of_ne (by decide) 1 2
  have hc := ((((c5.mul_left c4).mul_left c3).mul_left c2).mul_left c1).eq
  calc wilsonLoop (honeycombLabels hexagon) hexagonWalk
      = pauli 1 (hexagonSite 0) * (pauli 1 (hexagonSite 5) * pauli 0 (hexagonSite 5)) *
          (pauli 0 (hexagonSite 4) * pauli 2 (hexagonSite 4)) *
          (pauli 2 (hexagonSite 3) * pauli 1 (hexagonSite 3)) *
          (pauli 1 (hexagonSite 2) * pauli 0 (hexagonSite 2)) *
          (pauli 0 (hexagonSite 1) * pauli 2 (hexagonSite 1)) * pauli 2 (hexagonSite 0) := by
        rw [h]; simp only [mul_assoc]
    _ = pauli 1 (hexagonSite 0) * (-Complex.I • pauli 2 (hexagonSite 5)) *
          (-Complex.I • pauli 1 (hexagonSite 4)) *
          (-Complex.I • pauli 0 (hexagonSite 3)) * (-Complex.I • pauli 2 (hexagonSite 2)) *
          (-Complex.I • pauli 1 (hexagonSite 1)) * pauli 2 (hexagonSite 0) := by
        rw [pauli_one_mul_pauli_zero (hexagonSite 5), pauli_zero_mul_pauli_two (hexagonSite 4),
          pauli_two_mul_pauli_one (hexagonSite 3), pauli_one_mul_pauli_zero (hexagonSite 2),
          pauli_zero_mul_pauli_two (hexagonSite 1)]
    _ = pauli 0 (hexagonSite 0) * (pauli 2 (hexagonSite 5) * pauli 1 (hexagonSite 4) *
          pauli 0 (hexagonSite 3) * pauli 2 (hexagonSite 2) * pauli 1 (hexagonSite 1)) := by
        have hs : -Complex.I * (-Complex.I * (-Complex.I * (-Complex.I * -Complex.I))) =
            -Complex.I := by
          linear_combination (Complex.I * (1 - Complex.I ^ 2)) * Complex.I_mul_I
        have e : pauli 1 (hexagonSite 0) * pauli 2 (hexagonSite 5) * pauli 1 (hexagonSite 4) *
            pauli 0 (hexagonSite 3) * pauli 2 (hexagonSite 2) * pauli 1 (hexagonSite 1) *
            pauli 2 (hexagonSite 0) = pauli 1 (hexagonSite 0) * (pauli 2 (hexagonSite 5) *
            pauli 1 (hexagonSite 4) * pauli 0 (hexagonSite 3) * pauli 2 (hexagonSite 2) *
            pauli 1 (hexagonSite 1) * pauli 2 (hexagonSite 0)) := by
          simp only [mul_assoc]
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
        rw [hs, e, hc, ← mul_assoc, pauli_one_mul_pauli_two, smul_mul_assoc, smul_smul, neg_mul,
          Complex.I_mul_I, neg_neg, one_smul]

end HexagonLoop

/-! ### The fermionic form -/

section Majorana

open Matrix majoranaHamiltonian

variable {V : Type*} {G : SimpleGraph V} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {b : V → Fin 3 → Matrix κ κ ℂ} {c : V → Matrix κ κ ℂ} (C : G.EdgeLabeling (Fin 3))

/-- The product `∏ (-i û_{j_s j_{s-1}})` over the steps of a path, the first step on the
right, where `û_jk = i b_j^α b_k^α` is the bond operator of the linked sites `j`, `k` and `α` is
the label of their link. -/
def fermionProduct (b : V → Fin 3 → Matrix κ κ ℂ) (C : G.EdgeLabeling (Fin 3)) :
    {j k : V} → G.Walk j k → Matrix κ κ ℂ
  | _, _, .nil => 1
  | j, _, @Walk.cons _ _ _ l _ h p =>
    fermionProduct b C p * (-Complex.I • bondOperator b (C.get l j h.symm) l j)

/-- The bond operators commute with the operators `c`. -/
theorem bondOperator_mul_c (hM : IsMajorana b c) (α : Fin 3) (j k l : V) :
    bondOperator b α j k * c l = c l * bondOperator b α j k := by
  rw [bondOperator, smul_mul_assoc, mul_smul_comm, mul_assoc, hM.2.2.2.1, mul_neg, ← mul_assoc,
    hM.2.2.2.1, neg_mul, neg_neg, mul_assoc]

/-- The fermionic form of the path operator: with the representatives `i b_j^α c_j` of the
Pauli operators, `W(j_0, …, j_n) = (∏ (-i û_{j_s j_{s-1}})) c_{j_n} c_{j_0}`. -/
theorem pathOperator_spin (hM : IsMajorana b c) {j k : V} (p : G.Walk j k) :
    pathOperator (fun α j => Complex.I • (b j α * c j)) C p =
      fermionProduct b C p * c k * c j := by
  induction p with
  | nil => rw [pathOperator_nil, fermionProduct, one_mul, (hM.2.1 _).2]
  | @cons j l k h p ih =>
    have hu : ∀ m, -Complex.I • bondOperator b (C.get l j h.symm) l j * c m =
        c m * (-Complex.I • bondOperator b (C.get l j h.symm) l j) := fun m => by
      rw [smul_mul_assoc, mul_smul_comm, bondOperator_mul_c hM]
    have hb : bond (fun α j => Complex.I • (b j α * c j)) C h.symm =
        -Complex.I • bondOperator b (C.get l j h.symm) l j * c l * c j :=
      spin_mul_spin hM (C.get l j h.symm) l j
    rw [pathOperator_cons, ih, hb, fermionProduct]
    calc fermionProduct b C p * c k * c l *
          (-Complex.I • bondOperator b (C.get l j h.symm) l j * c l * c j)
        = fermionProduct b C p * c k * (c l * (-Complex.I • bondOperator b (C.get l j h.symm) l j))
            * c l * c j := by simp only [mul_assoc]
      _ = fermionProduct b C p * (c k * (-Complex.I • bondOperator b (C.get l j h.symm) l j)) *
            (c l * c l) * c j := by rw [← hu l]; simp only [mul_assoc]
      _ = fermionProduct b C p * (-Complex.I • bondOperator b (C.get l j h.symm) l j) * c k *
            c j := by rw [← hu k, (hM.2.1 l).2]; simp only [mul_assoc, mul_one]

/-- The fermionic form of the Wilson loop: for a closed path the two end factors `c` cancel,
and with the representatives `i b_j^α c_j` of the Pauli operators the product
`K_{j_n j_{n-1}} ⋯ K_{j_1 j_0}` is `∏ (-i û_{j_s j_{s-1}})`. -/
theorem pathOperator_spin_closed (hM : IsMajorana b c) {j : V} (p : G.Walk j j) :
    pathOperator (fun α j => Complex.I • (b j α * c j)) C p = fermionProduct b C p := by
  rw [pathOperator_spin C hM, mul_assoc, (hM.2.1 j).2, mul_one]

/-- The fermionic form of the Wilson loop commutes with the operators `D_l`: it maps the
physical subspace to itself. -/
theorem commute_fermionProduct_gauge (hM : IsMajorana b c) {j : V} (p : G.Walk j j) (l : V) :
    Commute (fermionProduct b C p) (gauge b c l) := by
  rw [← pathOperator_spin_closed C hM]
  generalize p = q
  revert q
  suffices h : ∀ {j k : V} (q : G.Walk j k),
      Commute (pathOperator (fun α j => Complex.I • (b j α * c j)) C q) (gauge b c l) from
    fun q => h q
  intro j k q
  induction q with
  | nil => exact Commute.one_left _
  | cons h q ih =>
    exact ih.mul_left ((commute_spin_gauge hM _ _ l).mul_left (commute_spin_gauge hM _ _ l))

/-- The Wilson loop and its fermionic form: a linear map `Φ` from the states of the spins to
the extended space that carries every Pauli operator `σ_j^α` to its representative
`i b_j^α c_j` carries the Wilson loop of a closed path to the product
`∏ (-i û_{j_s j_{s-1}})`. -/
theorem fermionProduct_mulVec_intertwine [Fintype V] [DecidableEq V] (hM : IsMajorana b c)
    (Φ : EuclideanSpace ℂ (V → ZMod 2) →ₗ[ℂ] κ → ℂ)
    (hΦ : ∀ α j ξ, (Complex.I • (b j α * c j)) *ᵥ Φ ξ = Φ (pauli α j ξ)) {j : V}
    (p : G.Walk j j) (ξ : EuclideanSpace ℂ (V → ZMod 2)) :
    fermionProduct b C p *ᵥ Φ ξ = Φ (wilsonLoop C p ξ) := by
  rw [← pathOperator_spin_closed C hM, eq_pathOperator]
  generalize p = q
  revert q ξ
  suffices h : ∀ {j k : V} (q : G.Walk j k) (ξ : EuclideanSpace ℂ (V → ZMod 2)),
      pathOperator (fun α j => Complex.I • (b j α * c j)) C q *ᵥ Φ ξ =
        Φ (pathOperator pauli C q ξ) from fun ξ q => h q ξ
  intro j k q
  induction q with
  | nil => intro ξ; rw [pathOperator_nil, pathOperator_nil, one_mulVec]; rfl
  | cons h q ih =>
    intro ξ
    rw [pathOperator_cons, pathOperator_cons, ← mulVec_mulVec, bond, ← mulVec_mulVec, hΦ, hΦ, ih]
    rfl

end Majorana

/-! ### Majorana operators of two sites -/

section TwoSites

open Matrix Kronecker majoranaHamiltonian

/-- The matrices `b_j^α` and `c_j` of two sites given by `majorana` are Majorana operators. -/
theorem isMajorana_twoSites : IsMajorana majoranaB majoranaC :=
  ⟨fun _ _ => ⟨majorana_isHermitian _ _, majorana_sq _ _⟩,
    fun _ => ⟨majorana_isHermitian _ _, majorana_sq _ _⟩,
    fun _ _ _ _ h =>
      majorana_anticomm _ _ _ _ (h.imp_right fun h e => h (Fin.castSucc_injective _ e)),
    fun _ _ α => majorana_anticomm _ _ _ _ (Or.inr (Fin.castSucc_lt_last α).ne),
    fun _ _ h => majorana_anticomm _ _ _ _ (Or.inl h)⟩

/-- In this model the representative `i b_0^z c_0` of `σ_0^z` is `-(1 ⊗ σ^z) ⊗ 1`. -/
theorem spin_twoSites_zero :
    Complex.I • (majoranaB 0 2 * majoranaC 0) = -((1 ⊗ₖ pauliMatrix 2) ⊗ₖ 1) := by
  change Complex.I • (gamma 2 ⊗ₖ 1 * gamma 3 ⊗ₖ 1) = _
  rw [← mul_kronecker_mul, gamma_two_mul_gamma_three, Matrix.mul_one, smul_kronecker, smul_smul,
    Complex.I_mul_I, neg_one_smul]

/-- In this model the representative `i b_1^z c_1` of `σ_1^z` is `-1 ⊗ (1 ⊗ σ^z)`. -/
theorem spin_twoSites_one :
    Complex.I • (majoranaB 1 2 * majoranaC 1) = -(1 ⊗ₖ (1 ⊗ₖ pauliMatrix 2)) := by
  change Complex.I • (parity ⊗ₖ gamma 2 * parity ⊗ₖ gamma 3) = _
  rw [← mul_kronecker_mul, gamma_two_mul_gamma_three, parity_sq, kronecker_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul]

/-- For the Majorana operators of two sites linked in the direction `z`, the path operator of
the path `0, 1` in the representatives is `K_10 = (1 ⊗ σ^z) ⊗ (1 ⊗ σ^z)`. -/
theorem pathOperator_spin_stepWalk :
    pathOperator (fun α j => Complex.I • (majoranaB j α * majoranaC j)) zLabels stepWalk =
      (1 ⊗ₖ pauliMatrix 2) ⊗ₖ (1 ⊗ₖ pauliMatrix 2) := by
  change 1 * (Complex.I • (majoranaB 1 2 * majoranaC 1) *
    (Complex.I • (majoranaB 0 2 * majoranaC 0))) = _
  rw [one_mul, spin_twoSites_zero, spin_twoSites_one, neg_mul_neg, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- For the Majorana operators of two sites, the product `(-i û_01)(-i û_10)` of the closed path
`0, 1, 0` is `1`. -/
theorem fermionProduct_backWalk : fermionProduct majoranaB zLabels backWalk = 1 := by
  rw [← pathOperator_spin_closed zLabels isMajorana_twoSites]
  change 1 * bond (fun α j => Complex.I • (majoranaB j α * majoranaC j)) zLabels _ *
    bond (fun α j => Complex.I • (majoranaB j α * majoranaC j)) zLabels _ = 1
  rw [one_mul]
  change spin majoranaB majoranaC 2 0 * spin majoranaB majoranaC 2 1 *
    (spin majoranaB majoranaC 2 1 * spin majoranaB majoranaC 2 0) = 1
  rw [mul_assoc, ← mul_assoc (spin majoranaB majoranaC 2 1),
    spin_mul_self isMajorana_twoSites, one_mul, spin_mul_self isMajorana_twoSites]

end TwoSites

end SpinLattice.wilsonLoop
