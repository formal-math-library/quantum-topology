import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix


open Matrix

/-- The Cartan matrix of a base in the indexing of Fock and Goncharov, the transpose of
Mathlib's: the entry at `(i, j)` pairs the root `α_j` with the coroot of `α_i`. -/
noncomputable def RootPairing.Base.fgCartanMatrix {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] (b : P.Base) : Matrix b.support b.support ℤ :=
  b.cartanMatrixᵀ

/-- A real matrix is totally positive if all its minors are positive. -/
def Matrix.IsTotallyPositive {m n : Type*} [LinearOrder m] [LinearOrder n]
    (A : Matrix m n ℝ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), StrictMono r → StrictMono c →
    0 < (A.submatrix r c).det

def Matrix.IsTotallyPositiveUpperTriangular {n : Type*} [LinearOrder n]
    (A : Matrix n n ℝ) : Prop :=
  A.IsUpperTriangular ∧ ∀ (k : ℕ) (r c : Fin k → n), StrictMono r → StrictMono c →
    (∃ B : Matrix n n ℝ, B.IsUpperTriangular ∧ (B.submatrix r c).det ≠ 0) →
      0 < (A.submatrix r c).det

/-- The elements of `H` that only `H` fixes among the elements of its normaliser. -/
def Subgroup.regularPart {G : Type*} [Group G] (H : Subgroup G) : Set G :=
  {h | h ∈ H ∧ ∀ w ∈ normalizer (H : Set G), w * h * w⁻¹ = h → w ∈ H}

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] {R : Type*} [CommRing R]

/-- The matrices of determinant `1` that are block triangular for `b` form a subgroup. -/
def blockTriangularSubgroup {α : Type*} [LinearOrder α] (b : n → α) :
    Subgroup (SpecialLinearGroup n R) where
  carrier := {g | (g : Matrix n n R).BlockTriangular b}
  mul_mem' {g h} hg hh := by
    change ((g * h : SpecialLinearGroup n R) : Matrix n n R).BlockTriangular b
    rw [coe_mul]; exact hg.mul hh
  one_mem' := by
    simp only [Set.mem_ofPred_eq, coe_one]
    exact blockTriangular_one
  inv_mem' {g} hg := by
    change ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R).BlockTriangular b
    have h1 : (g : Matrix n n R) * ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R) = 1 := by
      rw [← coe_mul, mul_inv_cancel, coe_one]
    have h2 : ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R) * (g : Matrix n n R) = 1 := by
      rw [← coe_mul, inv_mul_cancel, coe_one]
    have : Invertible (g : Matrix n n R) := ⟨_, h2, h1⟩
    rw [← inv_eq_right_inv h1]
    exact blockTriangular_inv_of_blockTriangular hg

/-- The upper triangular subgroup `B⁺` of `SL_n`. -/
abbrev upperBorel : Subgroup (SpecialLinearGroup n R) := blockTriangularSubgroup (id : n → n)

/-- The lower triangular subgroup `B⁻` of `SL_n`. -/
abbrev lowerBorel : Subgroup (SpecialLinearGroup n R) :=
  blockTriangularSubgroup (OrderDual.toDual : n → nᵒᵈ)

/-- The Cartan subgroup `H = B⁺ ∩ B⁻` of `SL_n` for the two triangular Borel subgroups: the
diagonal matrices of determinant `1`. -/
abbrev diagonalCartan : Subgroup (SpecialLinearGroup n R) := upperBorel ⊓ lowerBorel

/-- The diagonal of a triangular matrix, as a homomorphism. -/
def diagonalHom {α : Type*} [LinearOrder α] (b : n → α) (hb : Function.Injective b) :
    blockTriangularSubgroup (R := R) b →* (n → R) where
  toFun g i := (g : Matrix n n R) i i
  map_one' := by ext i; simp only [OneMemClass.coe_one, coe_one, one_apply_eq, Pi.one_apply]
  map_mul' g h := by
    ext i
    change ((g * h : SpecialLinearGroup n R) : Matrix n n R) i i = _
    rw [coe_mul, mul_apply, Finset.sum_eq_single i]
    · rfl
    · intro k _ hk
      rcases lt_or_gt_of_ne (hb.ne hk) with hl | hl
      · rw [g.2 hl, zero_mul]
      · rw [h.2 hl, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

/-- The unitriangular subgroup of `SL_n` for the order that an injective `b` induces on the
indices: for `b = id` the unipotent radical `U⁺` of `B⁺`, for the dual order that of `B⁻`. -/
def unitriangularSubgroup {α : Type*} [LinearOrder α] (b : n → α) (hb : Function.Injective b) :
    Subgroup (SpecialLinearGroup n R) :=
  (diagonalHom b hb).ker.map (blockTriangularSubgroup b).subtype

/-- `U⁺(ℝ>0)` for `G = SL_n` with its standard pinning, in matrix form: the upper unitriangular
matrices of determinant `1` whose minors are all positive, apart from the minors that vanish on
every upper triangular matrix (`Matrix.IsTotallyPositiveUpperTriangular`).
See more: fock-goncharov-moduli-local-systems p.13
Convention: the matrix form for `SL_n` that the page leaves free; the form for a pinned split group is `HopfAlgebra.SplitReductiveGroup.Pinning.positiveUnipotent`. -/
def positiveUpperUnipotent : Set (SpecialLinearGroup n ℝ) :=
  {g | (∀ i, (g : Matrix n n ℝ) i i = 1) ∧
    (g : Matrix n n ℝ).IsTotallyPositiveUpperTriangular}

/-- `H(ℝ>0)` for `G = SL_n` with its standard pinning, in matrix form: the diagonal matrices of
determinant `1` with positive diagonal entries.
See more: fock-goncharov-moduli-local-systems p.13
Convention: the matrix form for `SL_n` that the page leaves free; the form for a pinned split group is `HopfAlgebra.SplitReductiveGroup.positiveTorus`. -/
def positiveCartan : Set (SpecialLinearGroup n ℝ) :=
  {g | (g : Matrix n n ℝ).IsDiag ∧ ∀ i, 0 < (g : Matrix n n ℝ) i i}

/-- The multiplication `U⁻ × H × U⁺ → SL_n`, `(u, h, v) ↦ u h v`. -/
def gaussMap (x : ↥(unitriangularSubgroup (R := R) (OrderDual.toDual : n → nᵒᵈ)
    OrderDual.toDual.injective) × ↥(diagonalCartan (n := n) (R := R)) ×
    ↥(unitriangularSubgroup (R := R) (id : n → n) Function.injective_id)) :
    SpecialLinearGroup n R :=
  (x.1 : SpecialLinearGroup n R) * x.2.1 * x.2.2

/-- The totally positive part `U⁻(ℝ>0) H(ℝ>0) U⁺(ℝ>0)` of `SL_n(ℝ)`; the transposes of the
elements of `U⁺(ℝ>0)` make up `U⁻(ℝ>0)`. -/
def positivePart : Set (SpecialLinearGroup n ℝ) :=
  {g | ∃ u ∈ positiveUpperUnipotent, ∃ h ∈ positiveCartan, ∃ v ∈ positiveUpperUnipotent,
    g = u.transpose * h * v}

/-- Conjugate to a regular element of `H(ℝ>0)`. -/
def IsPositiveHyperbolic (g : SpecialLinearGroup n ℝ) : Prop :=
  ∃ x : SpecialLinearGroup n ℝ, ∃ h ∈ (diagonalCartan (n := n) (R := ℝ)).regularPart ∩
    positiveCartan, x * h * x⁻¹ = g

variable {n : ℕ} in
/-- The lift `s̄_i = x_i(1) y_i(-1) x_i(1)` of the simple reflection `s_i` of `SL_{n+1}`, for the
pinning with `x_i(t) = 1 + t E_{i+1,i}` and `y_i(t) = 1 + t E_{i,i+1}`.

See more: fock-goncharov-moduli-local-systems p.38
Convention: the positive Borel subgroup of this pinning is the lower triangular one, so the lift is the transpose, and the inverse, of the lift for the upper triangular pinning; the two give the same `s_G`. -/
def simpleReflectionLift (i : Fin n) : SpecialLinearGroup (Fin (n + 1)) R :=
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  ⟨Matrix.transvection i.succ i.castSucc 1, det_transvection_of_ne _ _ h.symm 1⟩ *
    ⟨Matrix.transvection i.castSucc i.succ (-1), det_transvection_of_ne _ _ h (-1)⟩ *
    ⟨Matrix.transvection i.succ i.castSucc 1, det_transvection_of_ne _ _ h.symm 1⟩

/-- The reduced word `(s_1)(s_2 s_1) ⋯ (s_n ⋯ s_1)` of the longest permutation of `n + 1`
letters, with the simple transpositions numbered from zero.

See more: fock-goncharov-moduli-local-systems p.39
Convention: the part defined is one reduced word of the longest Weyl group element for `SL_{n+1}`, the group of the page's example; the lifts satisfy the braid relations, so on that page the word does not matter. -/
def longestWord (n : ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun k => ((List.finRange (k.val + 1)).map (Fin.castLE k.isLt)).reverse

variable {n : ℕ} in
/-- The element `s_G` of `SL_{n+1}`: the square of the lift of the longest element along
`longestWord`.

See more: fock-goncharov-moduli-local-systems p.39
Convention: the group is `SL_{n+1}`, the example on the page; for a pinned split group `s_G` is `HopfAlgebra.SplitReductiveGroup.Pinning.IsSG`. -/
def sG : SpecialLinearGroup (Fin (n + 1)) R :=
  ((longestWord n).map simpleReflectionLift).prod ^ 2

end Matrix.SpecialLinearGroup
