import Canon.RingTheory.ClusterAlgebra.MatrixType
import Canon.Topology.Surface.MarkedSurface.Triangulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix ClusterAlgebra ClusterAlgebra.ExchangePattern CartanMatrix.RankTwo

namespace ClusterAlgebra.MatrixTypeSanity

/-- `B₀ = [[0, 2, -3], [-3, 0, 3], [2, -3, 0]]` (not of the form FZ I (4.7): `b₁₃` is odd). -/
def B₀ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, -3; -3, 0, 3; 2, -3, 0]

/-- FZ I (4.7): `B(α, β, γ) = [[0, 2α, -2αβ], [-βγ, 0, 2β], [γ, -αγ, 0]]`. -/
def fzMatrix (α β γ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 2 * α, -2 * α * β; -β * γ, 0, 2 * β; γ, -α * γ, 0]

/-- The cyclically oriented triangle `0 → 1 → 2 → 0`. -/
def cyc3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- The acyclic triangle `0 → 1 → 2`, `0 → 2`. -/
def tri : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; -1, 0, 1; -1, -1, 0]

/-- The Kronecker matrix: two arrows `0 → 1`. -/
def kron : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

/-- The linear orientation `0 → 1 → 2` of `A₃`. -/
def linA3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

/-- Two disjoint Kronecker blocks. -/
def kron2 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 2, 0, 0; -2, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0]

/-- Test, first half: every skew-symmetric integer matrix is sign-skew-symmetric.
Catalogue: qt-def-sign-skew-symmetric-matrix. -/
theorem isSignSkewSymmetric_of_skew {I : Type*} (B : Matrix I I ℤ) (h : ∀ i j, B j i = -B i j) :
    B.IsSignSkewSymmetric := by
  intro i j
  rw [h i j]
  rcases lt_trichotomy (B i j) 0 with hb | hb | hb
  · right; nlinarith
  · left; simp [hb]
  · right; nlinarith

/-- Instance: the cyclical rank 3 matrix `B₀` is sign-skew-symmetric without being
skew-symmetrizable.
Catalogue: qt-def-sign-skew-symmetric-matrix. -/
theorem B₀_isSignSkewSymmetric_not_isSkewSymmetrizable :
    B₀.IsSignSkewSymmetric ∧ ¬ B₀.IsSkewSymmetrizable := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide, ?_⟩
  rintro ⟨d, hd, h⟩
  have h01 := h 0 1
  have h12 := h 1 2
  have h02 := h 0 2
  simp [B₀] at h01 h12 h02
  have := hd 0
  omega

/-- Test, second half: for `α, β, γ > 0` with `αβγ ≥ 3` the rank 3 matrix `B(α, β, γ)` of
FZ I (4.7) is sign-skew-symmetric without being skew-symmetrizable (`d` would force `αβγ = 2`).
Catalogue: qt-def-sign-skew-symmetric-matrix. -/
theorem fzMatrix_isSignSkewSymmetric_not_isSkewSymmetrizable (α β γ : ℤ) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (h : 3 ≤ α * β * γ) :
    (fzMatrix α β γ).IsSignSkewSymmetric ∧ ¬ (fzMatrix α β γ).IsSkewSymmetrizable := by
  have hαβ := mul_pos hα hβ
  have hαβγ := mul_pos hαβ hγ
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | (left; simp [fzMatrix]; done) | (right; simp [fzMatrix]; nlinarith [hαβγ])
  · rintro ⟨d, hd, h'⟩
    have h01 := h' 0 1
    have h12 := h' 1 2
    have h02 := h' 0 2
    simp [fzMatrix] at h01 h12 h02
    have d0 := hd 0
    have d1 := hd 1
    have e1 : (d 1 * (α * β)) * (4 * d 0) = (d 1 * (α * β)) * (d 2 * γ ^ 2) := by
      linear_combination (2 * β * d 1) * h01 + (β * γ * d 1) * h12
    have e2 := mul_left_cancel₀ (mul_pos d1 hαβ).ne' e1
    have e3 : d 0 * (2 * (α * β * γ)) = d 0 * 4 := by linear_combination γ * h02 - e2
    have e4 := mul_left_cancel₀ d0.ne' e3
    omega

/-- Non-instance: `[[0, 1], [0, 0]]` (`b₁₂ ≠ 0 = b₂₁`) and `[[1]]` (`b₁₁ ≠ 0`) are not
sign-skew-symmetric.
Catalogue: qt-def-sign-skew-symmetric-matrix. -/
theorem not_isSignSkewSymmetric :
    ¬ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSignSkewSymmetric ∧
      ¬ (!![1] : Matrix (Fin 1) (Fin 1) ℤ).IsSignSkewSymmetric :=
  ⟨fun h => absurd (h 0 1) (by decide), fun h => absurd (h 0 0) (by decide)⟩

/-- The quiver on `V` with `N p q` arrows `p ⟶ q`. -/
def ArrowQuiver {V : Type} (_N : Matrix V V ℕ) : Type := V

instance {V : Type} (N : Matrix V V ℕ) : Quiver (ArrowQuiver N) := ⟨fun p q => Fin (N p q)⟩

instance {V : Type} (N : Matrix V V ℕ) (p q : ArrowQuiver N) : Fintype (p ⟶ q) :=
  inferInstanceAs (Fintype (Fin (N p q)))

theorem card_hom_arrowQuiver {V : Type} (N : Matrix V V ℕ) (p q : ArrowQuiver N) :
    Fintype.card (p ⟶ q) = N p q :=
  Fintype.card_fin _

/-- The vertex `v` of `ArrowQuiver N`. -/
def ArrowQuiver.of {V : Type} (N : Matrix V V ℕ) (v : V) : ArrowQuiver N := v

/-- One arrow `0 → 1`. -/
def oneArrow : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 0, 0]

/-- An oriented 2-cycle `0 ⇄ 1`. -/
def twoCycle : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 1, 0]

/-- Characterisation: the quiver with `N p q` arrows `p → q` has `ε_pq = N_pq - N_qp`.
Catalogue: qt-def-exchange-matrix. -/
theorem exchangeMatrix_arrowQuiver {V : Type} (N : Matrix V V ℕ) (p q : V) :
    Quiver.exchangeMatrix (ArrowQuiver N) (.of N p) (.of N q) = (N p q : ℤ) - N q p := by
  simp only [Quiver.exchangeMatrix, of_apply, card_hom_arrowQuiver]
  rfl

/-- Sign convention: one arrow `0 → 1` gives `ε₀₁ = 1` and `ε₁₀ = -1`.
Catalogue: qt-def-exchange-matrix. -/
theorem exchangeMatrix_single_arrow :
    Quiver.exchangeMatrix (ArrowQuiver oneArrow) (.of _ 0) (.of _ 1) = 1 ∧
      Quiver.exchangeMatrix (ArrowQuiver oneArrow) (.of _ 1) (.of _ 0) = -1 := by
  rw [exchangeMatrix_arrowQuiver, exchangeMatrix_arrowQuiver]
  decide

/-- Degenerate: an oriented 2-cycle `0 ⇄ 1` cancels, `ε = 0`.
Catalogue: qt-def-exchange-matrix. -/
theorem exchangeMatrix_two_cycle (p q : Fin 2) :
    Quiver.exchangeMatrix (ArrowQuiver twoCycle) (.of _ p) (.of _ q) = 0 := by
  rw [exchangeMatrix_arrowQuiver]
  fin_cases p <;> fin_cases q <;> decide

/-- Characterisation: the exchange matrix of every finite quiver is sign-skew-symmetric.
Catalogue: qt-def-exchange-matrix. -/
theorem exchangeMatrix_isSignSkewSymmetric (V : Type) [Quiver V]
    [∀ p q : V, Fintype (p ⟶ q)] : (Quiver.exchangeMatrix V).IsSignSkewSymmetric := by
  intro p q
  simp only [Quiver.exchangeMatrix, of_apply]
  rcases lt_trichotomy (Fintype.card (p ⟶ q) : ℤ) (Fintype.card (q ⟶ p)) with h | h | h
  · right; nlinarith
  · left; constructor <;> linarith
  · right; nlinarith

/-- The quiver of a triangulation (`m = 2`): vertices the arcs, one arrow `a → b` for each corner
of a face at which the side `b` follows the side `a` clockwise (sides are numbered
counterclockwise, so `b = side f (k - 1)` when `a = side f k`). -/
def TriangulationQuiver (Δ : CombinatorialTriangulation) : Type := {e // Δ.IsInteriorEdge e}

instance (Δ : CombinatorialTriangulation) : Quiver (TriangulationQuiver Δ) :=
  ⟨fun a b => {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = a.1 ∧ Δ.side p.1 (p.2 - 1) = b.1}⟩

instance (Δ : CombinatorialTriangulation) (a b : TriangulationQuiver Δ) : Fintype (a ⟶ b) :=
  Subtype.fintype _

/-- Test (`m = 2`): for a triangulation without self-folded faces, `ε` of the quiver of `T` is
FST's signed adjacency matrix `B(T)` (FG (1.28) against FST Definition 4.1).
Catalogue: qt-def-exchange-matrix. -/
theorem exchangeMatrix_triangulationQuiver (Δ : CombinatorialTriangulation)
    (h : ∀ f, ¬ Δ.IsSelfFolded f) :
    Quiver.exchangeMatrix (TriangulationQuiver Δ) = Δ.signedAdjacencyMatrix := by
  have hπ (e : Δ.Edge) : Δ.enclosingLoop e = e := by
    unfold CombinatorialTriangulation.enclosingLoop; rw [dif_neg]
    rintro ⟨p, hne, h1, h2⟩
    exact h p.1 ⟨_, _, hne, h1.trans h2.symm⟩
  have hc (a b : TriangulationQuiver Δ) : (Fintype.card (a ⟶ b) : ℤ) =
      ∑ τ, ∑ k : Fin 3, if Δ.side τ k = a.1 ∧ Δ.side τ (k - 1) = b.1 then 1 else 0 := by
    rw [← Fintype.sum_prod_type']
    change ((Fintype.card {p : Δ.Face × Fin 3 // _}) : ℤ) = _
    rw [Fintype.card_subtype, Finset.card_filter]
    push_cast
    rfl
  ext a b
  change Quiver.exchangeMatrix _ a b = Δ.edgeSignedAdjacencyMatrix a.1 b.1
  simp only [Quiver.exchangeMatrix, of_apply, CombinatorialTriangulation.edgeSignedAdjacencyMatrix,
    hπ, Finset.filter_true_of_mem (fun τ _ => h τ), hc, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3))]
  simp [and_comm]

/-- Agreement with Mathlib: `A([[0, 1], [-1, 0]]) = CartanMatrix.A 2` and
`A([[0, 1], [-2, 0]]) = CartanMatrix.C 2`.
Catalogue: qt-def-generalized-cartan-matrix-2. -/
theorem cartanCounterpart_A₂_C₂ :
    cartanCounterpart !![(0 : ℤ), 1; -1, 0] = CartanMatrix.A 2 ∧
      cartanCounterpart !![(0 : ℤ), 1; -2, 0] = CartanMatrix.C 2 := by
  decide

/-- Characterisation: for `B` sign-skew-symmetric, `A(B)` is a generalized Cartan matrix
(`a_ii = 2`, `a_ij ≤ 0` for `i ≠ j`, `a_ij = 0 ↔ a_ji = 0`).
Catalogue: qt-def-generalized-cartan-matrix-2. -/
theorem cartanCounterpart_isGeneralizedCartan {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (hB : B.IsSignSkewSymmetric) :
    (∀ i, B.cartanCounterpart i i = 2) ∧ (∀ i j, i ≠ j → B.cartanCounterpart i j ≤ 0) ∧
      ∀ i j, B.cartanCounterpart i j = 0 ↔ B.cartanCounterpart j i = 0 := by
  refine ⟨fun i => by simp [cartanCounterpart], fun i j h => by simp [cartanCounterpart, h],
    fun i j => ?_⟩
  by_cases h : i = j
  · subst h; rfl
  · simp only [cartanCounterpart, of_apply, h, Ne.symm h, ↓reduceIte, neg_eq_zero, abs_eq_zero]
    rcases hB i j with ⟨h1, h2⟩ | h1
    · simp [h1, h2]
    · constructor <;> intro h2 <;> simp [h2] at h1

/-- Degenerate, off the sign-skew locus: `A([[0, 1], [0, 0]]) = [[2, -1], [0, 2]]` breaks
`a_ij = 0 ↔ a_ji = 0`, so it is no generalized Cartan matrix; `A([[5]]) = [[2]]` (the diagonal is
`2` whatever `b_ii` is). This is why FZ restrict to sign-skew-symmetric `B`.
Catalogue: qt-def-generalized-cartan-matrix-2. -/
theorem cartanCounterpart_offLocus :
    cartanCounterpart !![(0 : ℤ), 1; 0, 0] = !![2, -1; 0, 2] ∧
      cartanCounterpart !![(5 : ℤ)] = !![2] := by
  decide

/-- Instances: `B₀` has the first sign pattern and `-B₀` the second.
Catalogue: qt-def-cyclical-3x3-matrix-proof-local-notion. -/
theorem B₀_isCyclical : B₀.IsCyclical ∧ (-B₀).IsCyclical :=
  ⟨⟨1, Or.inl rfl, fun i j => by fin_cases i <;> fin_cases j <;> decide⟩,
    ⟨-1, Or.inr rfl, fun i j => by fin_cases i <;> fin_cases j <;> decide⟩⟩

/-- Non-instance: the acyclic triangle is not cyclical.
Catalogue: qt-def-cyclical-3x3-matrix-proof-local-notion. -/
theorem tri_not_isCyclical : ¬ tri.IsCyclical := by
  rintro ⟨s, rfl | rfl, h⟩
  · exact absurd (h 0 2) (by decide)
  · exact absurd (h 0 1) (by decide)

/-- Instance (FZ I, proof of Proposition 4.7): `B(α, β, γ)` of (4.7) is cyclical.
Catalogue: qt-def-cyclical-3x3-matrix-proof-local-notion. -/
theorem fzMatrix_isCyclical (α β γ : ℤ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (fzMatrix α β γ).IsCyclical :=
  ⟨1, Or.inl rfl, fun i j => by
    fin_cases i <;> fin_cases j <;> simp [fzMatrix, Int.sign_eq_one_of_pos hα,
      Int.sign_eq_one_of_pos hβ, Int.sign_eq_one_of_pos hγ, show Int.sign 2 = 1 from rfl]⟩

/-- Instance: `B₀` is `1`-biased (`c₁ = 9`, `c₂ = c₃ = 6`, `r = 12`), not `2`-biased.
Catalogue: qt-def-i-biased-3x3-matrix-proof-local-notion. -/
theorem B₀_isBiased : B₀.IsBiased 0 ∧ ¬ B₀.IsBiased 1 := by
  simp only [Matrix.IsBiased]; decide

/-- Non-instance: `[[0, 1, -1], [-1, 0, 4], [2, -1, 0]]` meets `r > c₁ ≥ r/2 ≥ c₂, c₃` with
`r = 8`, but `c₂ = 2 < 6`.
Catalogue: qt-def-i-biased-3x3-matrix-proof-local-notion. -/
theorem small_not_isBiased :
    ¬ (!![0, 1, -1; -1, 0, 4; 2, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ).IsBiased 0 := by
  simp only [Matrix.IsBiased]; decide

/-- Instance (FZ I, p. 16): for `α, β, γ > 0` with `αβγ ≥ 3`, `B(α, β, γ)` of (4.7) is `i`-biased
for every `i` (`r/2 = c₁ = c₂ = c₃ = 2αβγ ≥ 6`).
Catalogue: qt-def-i-biased-3x3-matrix-proof-local-notion. -/
theorem fzMatrix_isBiased (α β γ : ℤ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : 3 ≤ α * β * γ) (i : Fin 3) : (fzMatrix α β γ).IsBiased i := by
  have hαβγ := mul_pos (mul_pos hα hβ) hγ
  fin_cases i <;> refine ⟨?_, ?_, fun j hj => ?_⟩
  all_goals first
    | (fin_cases j <;> simp [fzMatrix, abs_mul, abs_of_pos hα, abs_of_pos hβ, abs_of_pos hγ] at hj ⊢
        <;> constructor <;> linarith)
    | (simp [fzMatrix, abs_mul, abs_of_pos hα, abs_of_pos hβ, abs_of_pos hγ]; linarith)

/-- The type `A₃`. -/
abbrev tA3 : List CartanMatrix.ClusterDynkinType := [.A 3 (by norm_num)]

/-- The type `A₁`. -/
abbrev tA1 : List CartanMatrix.ClusterDynkinType := [.A 1 le_rfl]

/-- Instance: the linear orientation of `A₃` is of type `A₃`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem linA3_isOfCartanType : linA3.IsOfCartanType tA3 :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    (@Equiv.uniqueSigma _ (fun k : Fin tA3.length => Fin (tA3.get k).cartanMatrix.1)
    Fin.instUnique).symm, by decide⟩

/-- Non-instance: the cyclic triangle (mutation equivalent to `A₃`) is not itself of type `A₃`:
its Cartan counterpart is that of `Ã₂`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem cyc3_not_isOfCartanType : ¬ cyc3.IsOfCartanType tA3 := by
  rintro ⟨-, e, he⟩
  have hoff : ∀ a b : Fin 3, a ≠ b → cyc3.cartanCounterpart a b = -1 := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide
  have h := congrFun (congrFun he ⟨⟨0, by simp⟩, (0 : Fin 3)⟩) ⟨⟨0, by simp⟩, (2 : Fin 3)⟩
  rw [reindex_apply, submatrix_apply, hoff _ _ (e.symm.injective.ne (by decide))] at h
  exact absurd h (by decide)

/-- Non-instance: the symmetric `[[0, 1], [1, 0]]` has `b₁₂ b₂₁ = 1 > 0`, so it is not
sign-skew-symmetric and not of type `A₂`, although its Cartan counterpart is `A(A₂)`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem symmetric_not_isOfCartanType :
    ¬ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsOfCartanType [.A 2 (by norm_num)] := by
  rintro ⟨h, -⟩
  exact absurd (h 0 1) (by decide)

theorem exchangeMatrix_fin_one {P : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]
    (M : ExchangePattern P (Fin 1)) (t : RegularTree (Fin 1)) : M.exchangeMatrix t = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [ExchangePattern.exchangeMatrix, M.exp_self]

/-- Degenerate: every rank one cluster algebra has cluster type `A₁`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem rankOne_isOfClusterType {P : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]
    (M : ExchangePattern P (Fin 1)) : M.IsOfClusterType tA1 :=
  ⟨.root, by
    rw [exchangeMatrix_fin_one]
    exact ⟨fun _ _ => Or.inl ⟨rfl, rfl⟩,
      (@Equiv.uniqueSigma _ (fun k : Fin tA1.length => Fin (tA1.get k).cartanMatrix.1)
      Fin.instUnique).symm, by decide⟩⟩

/-- Degenerate (matrix level): rank `0` has type `[]` (the empty matrix on `Fin 0` is of Cartan
type `[]`), and the `1 × 1` zero matrix is of type `A₁`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem empty_zero_isOfCartanType : (∀ B : Matrix (Fin 0) (Fin 0) ℤ, B.IsOfCartanType []) ∧
    (0 : Matrix (Fin 1) (Fin 1) ℤ).IsOfCartanType tA1 :=
  ⟨fun B => ⟨fun i => i.elim0, @Equiv.equivOfIsEmpty _ _ _ ⟨fun x => x.1.elim0⟩,
      by ext ⟨k, _⟩; exact k.elim0⟩,
    ⟨fun _ _ => Or.inl ⟨rfl, rfl⟩,
      (@Equiv.uniqueSigma _ (fun k : Fin tA1.length => Fin (tA1.get k).cartanMatrix.1)
      Fin.instUnique).symm, by decide⟩⟩

/-- Kac's `B₃` exchange matrix `[[0, 1, 0], [-1, 0, 1], [0, -2, 0]]`: `A(B)` has its `-2` in
row `3`, column `2` (short simple root last). -/
def kacB3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -2, 0]

/-- The type `B₃`. -/
abbrev tB3 : List CartanMatrix.ClusterDynkinType := [.B 3 (by norm_num)]

/-- The type `C₃`. -/
abbrev tC3 : List CartanMatrix.ClusterDynkinType := [.C 3 le_rfl]

/-- Convention (Kac, as FZ I (6.4) and FG §3.3): `[[0, 1, 0], [-1, 0, 1], [0, -2, 0]]` is of type
`B₃` and not of type `C₃`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem kacB3_isOfCartanType : kacB3.IsOfCartanType tB3 ∧ ¬ kacB3.IsOfCartanType tC3 := by
  refine ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    (@Equiv.uniqueSigma _ (fun k : Fin tB3.length => Fin (tB3.get k).cartanMatrix.1)
    Fin.instUnique).symm, by decide⟩, ?_⟩
  rintro ⟨-, e, he⟩
  have key : ∀ a b c : Fin 3, kacB3.cartanCounterpart b c = -2 →
      kacB3.cartanCounterpart a b = -1 → kacB3.cartanCounterpart a c = 0 → False := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  let x : Fin 3 → Σ k : Fin tC3.length, Fin (tC3.get k).cartanMatrix.1 := fun a => ⟨⟨0, by simp⟩, a⟩
  have h := fun a b : Fin 3 => congrFun (congrFun he (x a)) (x b)
  simp only [reindex_apply, submatrix_apply] at h
  exact key (e.symm (x 0)) (e.symm (x 1)) (e.symm (x 2))
    ((h 1 2).trans (by decide)) ((h 0 1).trans (by decide)) ((h 0 2).trans (by decide))

/-- Being of Cartan type `T` is invariant under relabelling the index set. -/
theorem isOfCartanType_of_reindex {I J : Type*} [DecidableEq I] [DecidableEq J]
    {B : Matrix I I ℤ} {B' : Matrix J J ℤ} (σ : J ≃ I) (hB : reindex σ σ B' = B)
    {T : List CartanMatrix.ClusterDynkinType} (h : B.IsOfCartanType T) : B'.IsOfCartanType T := by
  obtain ⟨hs, e, he⟩ := h
  refine ⟨fun i j => ?_, σ.trans e, ?_⟩
  · have := hs (σ i) (σ j)
    simp only [← hB, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at this
    exact this
  rw [← he, ← hB]
  ext x y
  simp [cartanCounterpart]

/-- The fan triangulation of the hexagon (unpunctured `(3 + 3)`-gon): boundary segments `0, …, 5`,
diagonals `6, 7, 8` from one vertex, faces `(0, 1, 6)`, `(6, 2, 7)`, `(7, 3, 8)`, `(8, 4, 5)`. -/
abbrev hexagonFan : CombinatorialTriangulation where
  Edge := Fin 9
  Face := Fin 4
  side T i := ![![0, 1, 6], ![6, 2, 7], ![7, 3, 8], ![8, 4, 5]] T i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- Test (`m = 2`) at a concrete triangulation: `ε` of the quiver of the hexagon fan is its
signed adjacency matrix `B(T)` (FG (1.28) against FST Definition 4.1).
Catalogue: qt-def-exchange-matrix. -/
theorem hexagonFan_exchangeMatrix :
    Quiver.exchangeMatrix (TriangulationQuiver hexagonFan) = hexagonFan.signedAdjacencyMatrix :=
  exchangeMatrix_triangulationQuiver hexagonFan (by decide)

theorem hexagonFan_isInteriorEdge_iff (e : Fin 9) : hexagonFan.IsInteriorEdge e ↔ 6 ≤ e.val := by
  rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]; revert e; decide

/-- The arcs `6, 7, 8` of the hexagon fan, numbered `0, 1, 2`. -/
def hexagonFanArcs : {e // hexagonFan.IsInteriorEdge e} ≃ Fin 3 where
  toFun e := ⟨e.1.val - 6, by have := e.1.2; omega⟩
  invFun i := ⟨⟨i.val + 6, by omega⟩, (hexagonFan_isInteriorEdge_iff _).2 (by simp)⟩
  left_inv e := by
    have := (hexagonFan_isInteriorEdge_iff _).1 e.2
    ext; simp only; omega
  right_inv i := by ext; simp

/-- At the matrix level (FST Example 6.6, `n = 3`): the signed adjacency matrix `B(T)` of
the fan triangulation of the hexagon is of Cartan type `A₃`.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem hexagonFan_isOfCartanType : hexagonFan.signedAdjacencyMatrix.IsOfCartanType tA3 := by
  refine isOfCartanType_of_reindex hexagonFanArcs ?_ linA3_isOfCartanType
  have hπ (e : Fin 9) : hexagonFan.enclosingLoop e = e := by
    unfold CombinatorialTriangulation.enclosingLoop; rw [dif_neg]; revert e; decide
  ext i j
  simp only [reindex_apply, submatrix_apply, CombinatorialTriangulation.signedAdjacencyMatrix,
    CombinatorialTriangulation.edgeSignedAdjacencyMatrix, of_apply, hπ]
  fin_cases i <;> fin_cases j <;> decide

theorem indecomposable_of_ne_zero {I : Type*} (A : Matrix I I ℤ) (h : ∀ i j, i ≠ j → A i j ≠ 0) :
    ∀ S : Set I, (∀ i ∈ S, ∀ j ∉ S, A i j = 0) → S = ∅ ∨ S = Set.univ := by
  intro S hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · exact Or.inl h0
  by_cases hu : S = Set.univ
  · exact Or.inr hu
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem S).1 hu
  exact absurd (hS i hi j hj) (h i j (fun e => hj (e ▸ hi)))

theorem cyc3_not_isAcyclicByPermutation : ¬ cyc3.IsAcyclicByPermutation := by
  rintro ⟨lt, hlt, h⟩
  have := hlt
  have key : ∀ i j : Fin 3, cyc3 i j = 1 → lt i j := by
    intro i j hij
    rcases trichotomous_of lt i j with h1 | rfl | h1
    · exact h1
    · exact absurd hij (by fin_cases i <;> decide)
    · have := (h j i h1).2; omega
  exact irrefl_of lt 0 (trans_of lt (trans_of lt (key 0 1 (by decide)) (key 1 2 (by decide)))
    (key 2 0 (by decide)))

/-- Instances: the Kronecker matrix (`Ã₁`) and the acyclic triangle (`Ã₂`) are acyclic affine.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem kron_tri_isAcyclicAffine : kron.IsAcyclicAffine ∧ tri.IsAcyclicAffine :=
  ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
      ⟨(· < ·), inferInstance, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [kron]⟩,
      ⟨0⟩,
      indecomposable_of_ne_zero _ fun i j h => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide,
      ![1, 1], by decide, by decide⟩,
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
      ⟨(· < ·), inferInstance, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [tri]⟩,
      ⟨0⟩,
      indecomposable_of_ne_zero _ fun i j h => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide,
      ![1, 1, 1], by decide, by decide⟩⟩

/-- Non-instance: the cyclically oriented triangle (an orientation of `Ã₂`, of finite type `A₃`)
is not acyclic affine.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem cyc3_not_isAcyclicAffine : ¬ cyc3.IsAcyclicAffine :=
  fun h => cyc3_not_isAcyclicByPermutation h.2.1

/-- Non-instance: the linear `A₂` (finite type) is not affine.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem A₂_not_isAcyclicAffine :
    ¬ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsAcyclicAffine := by
  rintro ⟨-, -, -, -, u, hu, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, cartanCounterpart] at h0 h1
  have := hu 0
  have := hu 1
  omega

/-- Non-instance: two disjoint Kronecker blocks (`Ã₁ ⊔ Ã₁`) are decomposable, so not affine.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem kron2_not_isAcyclicAffine : ¬ kron2.IsAcyclicAffine := by
  rintro ⟨-, -, -, hind, -⟩
  have hS : ∀ i ∈ ({0, 1} : Set (Fin 4)), ∀ j ∉ ({0, 1} : Set (Fin 4)),
      kron2.cartanCounterpart i j = 0 := by
    intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> fin_cases j <;> simp_all [cartanCounterpart, kron2]
  rcases hind _ hS with h | h
  · exact (Set.insert_nonempty 0 {1}).ne_empty h
  · have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ Set.mem_univ _
    simp at this

/-- Non-instance: `[[0, 1, 1], [-1, 0, 1], [0, -2, 0]]` is acyclic (`0 < 1 < 2`), its `A(B)`
`[[2, -1, -1], [-1, 2, -1], [0, -2, 2]]` is indecomposable and kills `(1, 1, 1)`, but `B` is not
sign-skew-symmetric (`b₀₂ = 1`, `b₂₀ = 0`), so `A(B)` is no generalized Cartan matrix and `B` is
no `B(Γ)`.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem nonSignSkew_not_isAcyclicAffine :
    ¬ (!![0, 1, 1; -1, 0, 1; 0, -2, 0] : Matrix (Fin 3) (Fin 3) ℤ).IsAcyclicAffine :=
  fun h => absurd (h.1 0 2) (by decide)

/-- Non-instance: no rank one cluster algebra is of affine type (`A(0) = [2]` has no kernel).
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem rankOne_not_isOfAffineType {P : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]
    (M : ExchangePattern P (Fin 1)) : ¬ M.IsOfAffineType := by
  rintro ⟨t, ht⟩
  rw [exchangeMatrix_fin_one] at ht
  obtain ⟨-, -, -, -, u, hu, h⟩ := ht
  have h0 := congrFun h 0
  simp [mulVec, dotProduct, cartanCounterpart] at h0
  have := hu 0
  omega

/-- Degenerate (matrix level): the empty index set is excluded, so no matrix on `Fin 0` is
acyclic affine; nor is the `1 × 1` zero matrix (`A(0) = [2]` has no kernel).
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem empty_zero_not_isAcyclicAffine :
    (∀ B : Matrix (Fin 0) (Fin 0) ℤ, ¬ B.IsAcyclicAffine) ∧
      ¬ (0 : Matrix (Fin 1) (Fin 1) ℤ).IsAcyclicAffine := by
  refine ⟨fun B h => h.2.2.1.elim fun i => i.elim0, ?_⟩
  rintro ⟨-, -, -, -, u, hu, h⟩
  have h0 := congrFun h 0
  simp [mulVec, dotProduct, cartanCounterpart] at h0
  have := hu 0
  omega

/-- Instances: the Kronecker matrix is `Ã(1, 1)`; the acyclic triangle is `Ã(2, 1)` (the matrix
of the annulus with `2 + 1` marked points, a realization of `Ã(2, 1)`).
Catalogue: qt-def-cluster-algebra-of-affine-type-tilde-a-n1-n2. -/
theorem kron_tri_isAffineACycle : kron.IsAffineACycle 1 1 ∧ tri.IsAffineACycle 2 1 :=
  ⟨⟨by norm_num, le_rfl, Equiv.refl _, ![1, -1], by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, Equiv.refl _, ![1, 1, -1], by decide, by decide, by decide⟩⟩

/-- The 4-cycle `0 → 1 → 2 ← 3 ← 0`. -/
def cyc4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 1; -1, 0, 1, 0; 0, -1, 0, -1; -1, 0, 1, 0]

/-- Instance: the 4-cycle `0 → 1 → 2 ← 3 ← 0`, `B(Γ)` for `s = (1, 1, -1, -1)`, with two edges
each way, is `Ã(2, 2)` (the type of the twice-punctured monogon, FST Example 6.9).
Catalogue: qt-def-cluster-algebra-of-affine-type-tilde-a-n1-n2. -/
theorem cyc4_isAffineACycle : cyc4.IsAffineACycle 2 2 :=
  ⟨by norm_num, le_rfl, Equiv.refl _, ![1, 1, -1, -1], by decide, by decide, by decide⟩

theorem cycleExchangeMatrix_apply_finRotate (s : Fin (2 + 1) → ℤ) (k : Fin (2 + 1)) :
    cycleExchangeMatrix s k (finRotate (2 + 1) k) = s k := by
  fin_cases k <;> simp [cycleExchangeMatrix, Fin.sum_univ_three]

theorem cyc3_card_ne_two : ∀ a b c : Fin 3, (Finset.univ.filter fun k : Fin (2 + 1) =>
    cyc3 (![a, b, c] k) (![a, b, c] (finRotate (2 + 1) k)) = 1).card ≠ 2 := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Non-instance: the cyclically oriented triangle is of no type `Ã(n₁, n₂)` (all its edges
point the same way around the cycle, so `n₂ = 0`).
Catalogue: qt-def-cluster-algebra-of-affine-type-tilde-a-n1-n2. -/
theorem cyc3_not_isAffineACycle (n₁ n₂ : ℕ) : ¬ cyc3.IsAffineACycle n₁ n₂ := by
  rintro ⟨h2, h21, e, s, -, hcard, he⟩
  have hn : n₁ + n₂ = 3 := by simpa using (Fintype.card_congr e).symm
  obtain ⟨rfl, rfl⟩ : n₁ = 2 ∧ n₂ = 1 := by omega
  have hs : ∀ k, s k = cyc3 (e.symm k) (e.symm (finRotate (2 + 1) k)) := by
    intro k
    have := congrFun (congrFun he k) (finRotate (2 + 1) k)
    rw [reindex_apply, submatrix_apply, cycleExchangeMatrix_apply_finRotate] at this
    exact this.symm
  refine cyc3_card_ne_two (e.symm 0) (e.symm 1) (e.symm 2) ((congrArg Finset.card ?_).trans hcard)
  refine Finset.filter_congr fun k _ => ?_
  rw [hs]
  fin_cases k <;> rfl

/-- The `A₂` sequence `x_m = 1, 1, 2, 3, 2` for `m ≡ 1, …, 5 (mod 5)`. -/
def a2Seq (m : ℤ) : ℚ :=
  if (m - 1) % 5 = 0 then 1 else if (m - 1) % 5 = 1 then 1 else if (m - 1) % 5 = 2 then 2
  else if (m - 1) % 5 = 3 then 3 else 2

/-- The `B₂` sequence `x_m = 1, 1, 2, 9, 5, 4` for `m ≡ 1, …, 6 (mod 6)`. -/
def b2Seq (m : ℤ) : ℚ :=
  if (m - 1) % 6 = 0 then 1 else if (m - 1) % 6 = 1 then 1 else if (m - 1) % 6 = 2 then 2
  else if (m - 1) % 6 = 3 then 9 else if (m - 1) % 6 = 4 then 5 else 4

/-- Instance (`A₂`, `b = c = 1`): the 5-periodic sequence `1, 1, 2, 3, 2` solves the recursion.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem a2Seq_isRankTwoXRecursion : IsRankTwoXRecursion 1 1 a2Seq := by
  refine ⟨fun m => by unfold a2Seq; split_ifs <;> norm_num, fun m => ?_⟩
  have e1 : (m - 1 - 1) % 5 = ((m - 1) % 5 + 4) % 5 := by omega
  have e2 : (m + 1 - 1) % 5 = ((m - 1) % 5 + 1) % 5 := by omega
  simp only [a2Seq, e1, e2, ite_self, pow_one]
  rcases (by omega : (m - 1) % 5 = 0 ∨ (m - 1) % 5 = 1 ∨ (m - 1) % 5 = 2 ∨ (m - 1) % 5 = 3 ∨
    (m - 1) % 5 = 4) with h | h | h | h | h <;> simp only [h] <;> norm_num

/-- Instance (`B₂`, `b = 1`, `c = 2`): the 6-periodic sequence `1, 1, 2, 9, 5, 4` solves the
recursion; the exponents alternate with the parity of `m`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem b2Seq_isRankTwoXRecursion : IsRankTwoXRecursion 1 2 b2Seq := by
  refine ⟨fun m => by unfold b2Seq; split_ifs <;> norm_num, fun m => ?_⟩
  have e1 : (m - 1 - 1) % 6 = ((m - 1) % 6 + 5) % 6 := by omega
  have e2 : (m + 1 - 1) % 6 = ((m - 1) % 6 + 1) % 6 := by omega
  have ev : Even m ↔ (m - 1) % 6 % 2 = 1 := by rw [Int.even_iff]; omega
  simp only [b2Seq, e1, e2, ev]
  rcases (by omega : (m - 1) % 6 = 0 ∨ (m - 1) % 6 = 1 ∨ (m - 1) % 6 = 2 ∨ (m - 1) % 6 = 3 ∨
    (m - 1) % 6 = 4 ∨ (m - 1) % 6 = 5) with h | h | h | h | h | h <;> simp only [h] <;> norm_num

/-- Test (periodicity `h + 2`): from `x₁ = x₂ = 1` the `B₂` sequence is `x₀ = 4`, `x₃ = 2`,
`x₄ = 9`, `x₇ = 1 = x₁`; the `A₂` sequence has `x₆ = 1 = x₁` and `x₋₃ = 1 = x₂`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem rankTwoXSequence_values :
    rankTwoXSequence 1 2 (1 : ℚ) 1 0 = 4 ∧ rankTwoXSequence 1 2 (1 : ℚ) 1 3 = 2 ∧
      rankTwoXSequence 1 2 (1 : ℚ) 1 4 = 9 ∧ rankTwoXSequence 1 2 (1 : ℚ) 1 7 = 1 ∧
      rankTwoXSequence 1 1 (1 : ℚ) 1 6 = 1 ∧ rankTwoXSequence 1 1 (1 : ℚ) 1 (-3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | decide | norm_num [rankTwoXSequence, rankTwoXAux, Int.toNat]

/-- Degenerate and non-instance: the constant sequence `1` solves the recursion for `b = c = 0`
(`A₁ × A₁`), and not for `b = c = 1`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem const_one_isRankTwoXRecursion :
    IsRankTwoXRecursion 0 0 (fun _ => (1 : ℚ)) ∧ ¬ IsRankTwoXRecursion 1 1 (fun _ => (1 : ℚ)) := by
  refine ⟨⟨fun _ => one_ne_zero, fun m => by simp⟩, fun ⟨_, h⟩ => ?_⟩
  have := h 0
  norm_num at this

/-- Agreement: at `q = 1` in `ℚ` the quantum recursion is the classical one with `(b, c) = (1, c)`.
Catalogue: qt-def-rank-two-quantum-cluster-x-recursion. -/
theorem isQuantumRankTwoXRecursion_one_iff (c : ℕ) (X : ℤ → ℚ) :
    IsQuantumRankTwoXRecursion (1 : ℚˣ) c X ↔ IsRankTwoXRecursion 1 c X := by
  have hprod : ∀ m, ((List.range c).map fun k => 1 + ((1 : ℚˣ) : ℚ) ^ (2 * k + 1) • X m).prod =
      (1 + X m) ^ c := fun m => by simp
  constructor
  · rintro ⟨hu, -, h⟩
    refine ⟨fun m => (hu m).ne_zero, fun m => ?_⟩
    rw [h m, hprod]
    split_ifs <;> simp
  · rintro ⟨hn, h⟩
    refine ⟨fun m => isUnit_iff_ne_zero.2 (hn m), fun m => by simp [mul_comm], fun m => ?_⟩
    rw [h m, hprod]
    split_ifs <;> simp

/-- Instance at `q = -1`, `c = 1`: `X_m = -x_m` for the `A₂` sequence `x` solves the quantum
recursion (both steps read `X_{m-1}X_{m+1} = 1 - X_m`).
Catalogue: qt-def-rank-two-quantum-cluster-x-recursion. -/
theorem isQuantumRankTwoXRecursion_neg_one :
    IsQuantumRankTwoXRecursion (-1 : ℚˣ) 1 fun m => -a2Seq m := by
  obtain ⟨hn, h⟩ := a2Seq_isRankTwoXRecursion
  refine ⟨fun m => isUnit_iff_ne_zero.2 (neg_ne_zero.2 (hn m)),
    fun m => by norm_num [Units.val_zpow_eq_zpow_val, mul_comm], fun m => ?_⟩
  have := h m
  simp only [ite_self, pow_one] at this
  split_ifs <;> simp [this]

/-- Test (FG §3.3, type `A₂`): in a division ring, with `X₁X₂ = q²X₂X₁` and `c = 1`,
`X₅ = X₂⁻¹(1 + q⁻¹X₁)`. The factor `q⁻¹` depends on the `q`-commutation.
Catalogue: qt-def-rank-two-quantum-cluster-x-recursion. -/
theorem isQuantumRankTwoXRecursion_A₂ {K R : Type*} [Field K] [DivisionRing R] [Algebra K R]
    (q : Kˣ) (X : ℤ → R) (h : IsQuantumRankTwoXRecursion q 1 X) :
    X 5 = (X 2)⁻¹ * (1 + ((q⁻¹ : Kˣ) : K) • X 1) := by
  obtain ⟨hu, hc, hr⟩ := h
  have c1 := hc 1
  have h2 := hr 2
  have h3 := hr 3
  have h4 := hr 4
  norm_num [Units.val_zpow_eq_zpow_val] at c1 h2 h3 h4
  have ha : X 1 ≠ 0 := (hu 1).ne_zero
  have hb : X 2 ≠ 0 := (hu 2).ne_zero
  have h3' : X 3 ≠ 0 := (hu 3).ne_zero
  rw [Units.val_inv_eq_inv_val]
  set t : K := (q : K)
  have ht : t ≠ 0 := q.ne_zero
  set a := X 1
  set b := X 2
  have hab : a * b = t ^ 2 • (b * a) := by
    have := congrArg (t • ·) c1
    simpa [smul_smul, ht, pow_two] using this
  have key : a * b⁻¹ = t⁻¹ ^ 2 • (b⁻¹ * a) := by
    have e : b⁻¹ * a = t ^ 2 • (a * b⁻¹) := by
      calc b⁻¹ * a = b⁻¹ * (a * b) * b⁻¹ := by simp [mul_assoc, hb]
        _ = t ^ 2 • (a * b⁻¹) := by
          rw [hab, mul_smul_comm, smul_mul_assoc, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    rw [e, smul_smul, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_smul]
  have x4 : X 4 = b⁻¹ * (1 + t • X 3) := (eq_inv_mul_iff_mul_eq₀ hb).2 h3
  rw [(eq_inv_mul_iff_mul_eq₀ h3').2 h4, inv_mul_eq_iff_eq_mul₀ h3']
  refine mul_left_cancel₀ ha ?_
  rw [← mul_assoc a (X 3), h2, mul_add, mul_smul_comm, x4, ← mul_assoc, key, smul_mul_assoc,
    mul_assoc, mul_add, mul_smul_comm, h2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_one,
    one_mul, inv_mul_cancel₀ hb, mul_inv_cancel₀ hb, ← mul_assoc]
  match_scalars <;> field_simp

/-- A step in `𝕋₂` changes the parity of the word length. -/
theorem length_step_mod_two_eq_zero_iff (j : Fin 2) (t : RegularTree (Fin 2)) :
    (t.step j).1.length % 2 = 0 ↔ ¬ t.1.length % 2 = 0 := by
  have key : (t.step j).1.length + 1 = t.1.length ∨ (t.step j).1.length = t.1.length + 1 := by
    obtain ⟨w, h⟩ := t
    cases w with
    | nil => simp [RegularTree.step]
    | cons a w => by_cases hj : a = j <;> simp [RegularTree.step, hj]
  omega

/-- The trivial coefficient group `ℤ⁰` of the coefficient-free patterns below. -/
abbrev TrivP : Type := Multiplicative (Fin 0 → ℤ)

/-- The exchange monomials of the coefficient-free Kronecker pattern: at a vertex `t` of even word
length `B(t) = [[0, 2], [-2, 0]]`, so `M₁(t) = x₀²` and `M₀(t) = 1`; at odd length `B(t)` is the
negative, `M₀(t) = x₁²` and `M₁(t) = 1`. -/
noncomputable def kronMono (t : RegularTree (Fin 2)) (j : Fin 2) : ExchangeMonomial TrivP (Fin 2) :=
  ⟨1, if j = 1 then (if t.1.length % 2 = 0 then Finsupp.single 0 2 else 0)
    else (if t.1.length % 2 = 0 then 0 else Finsupp.single 1 2)⟩

/-- The coefficient-free exchange pattern of the Kronecker quiver (two arrows `0 → 1`, type `Ã₁`):
every mutation negates `B = [[0, 2], [-2, 0]]`, and (2.7) holds since `M₀ = 1` on each square. -/
noncomputable def kronPattern :ExchangePattern TrivP (Fin 2) where
  mono := kronMono
  exp_self t j := by
    fin_cases j <;> by_cases hp : t.1.length % 2 = 0 <;> simp [kronMono, hp]
  exp_step t j i h := by
    fin_cases j <;> fin_cases i <;> by_cases hp : t.1.length % 2 = 0 <;>
      simp_all [kronMono, length_step_mod_two_eq_zero_iff, Finsupp.single_apply]
  exp_iff t i j := by
    fin_cases i <;> fin_cases j <;> by_cases hp : t.1.length % 2 = 0 <;>
      simp [kronMono, length_step_mod_two_eq_zero_iff, Finsupp.single_apply, hp]
  ratio t i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · by_cases hp : t.1.length % 2 = 0 <;>
        simp [kronMono, length_step_mod_two_eq_zero_iff, hp, ExchangeMonomial.toMvPolynomial,
          MvPolynomial.aeval_monomial, ← MonoidAlgebra.one_def]
    · by_cases hp : t.1.length % 2 = 0 <;>
        simp [kronMono, length_step_mod_two_eq_zero_iff, hp, ExchangeMonomial.toMvPolynomial,
          MvPolynomial.aeval_monomial, ← MonoidAlgebra.one_def]
    · exact absurd rfl hij

/-- The coefficient-free rank one pattern (type `A₁`): every exchange monomial is `1`. -/
def a1Pattern : ExchangePattern TrivP (Fin 1) where
  mono _ _ := ⟨1, 0⟩
  exp_self _ _ := by simp
  exp_step _ _ _ _ := by simp
  exp_iff _ _ _ := by simp
  ratio _ i j h := absurd (Subsingleton.elim i j) h

/-- The Kronecker pattern has the Kronecker matrix at the base vertex: `B(t₀) = [[0, 2], [-2, 0]]`.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem kronPattern_exchangeMatrix_root : kronPattern.exchangeMatrix .root = kron := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ExchangePattern.exchangeMatrix, kronPattern, kronMono, RegularTree.root,
      RegularTree.step, Finsupp.single_apply, kron]

/-- Value check of `IsOfAffineType`: the coefficient-free Kronecker cluster algebra (`Ã₁`) is of
affine type and the coefficient-free rank one one (`A₁`) is not, so the predicate is neither
constantly false nor constantly true.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem isOfAffineType_kronPattern :
    IsOfAffineType kronPattern ∧ ¬ IsOfAffineType a1Pattern :=
  ⟨⟨.root, by rw [kronPattern_exchangeMatrix_root]; exact kron_tri_isAcyclicAffine.1⟩,
    rankOne_not_isOfAffineType a1Pattern⟩

/-- Value check of `IsOfAffineTypeA`: the coefficient-free Kronecker cluster algebra is of type
`Ã(1, 1)` (the double edge, a `2`-cycle with one edge each way) and not of type `Ã(2, 1)` (rank
`2 ≠ 3`), so the predicate is neither constantly false nor constantly true.
Catalogue: qt-def-cluster-algebra-of-affine-type-tilde-a-n1-n2. -/
theorem isOfAffineTypeA_kronPattern :
    IsOfAffineTypeA kronPattern 1 1 ∧ ¬ IsOfAffineTypeA kronPattern 2 1 := by
  refine ⟨⟨.root, by rw [kronPattern_exchangeMatrix_root]; exact kron_tri_isAffineACycle.1⟩, ?_⟩
  rintro ⟨t, -, -, e, -⟩
  simpa using Fintype.card_congr e

end ClusterAlgebra.MatrixTypeSanity

open ClusterAlgebra.MatrixTypeSanity

namespace ClusterAlgebraMatrixTypeFallback

/-- The fallback `fun _ => 0` of `hexagonFanArcs` (as a function): `e.1.val - 6` with the guard
`6 ≤ e.1.val` dropped truncates to `0`. -/
def hexagonFanArcsFallback : {e // hexagonFan.IsInteriorEdge e} → Fin 3 := fun _ => 0

/-- Test for the fallback row of `hexagonFanArcs`: at the interior edge `7` the guard `6 ≤ 7`
holds, `hexagonFanArcs` reads `1`, and the fallback reads `0`. -/
theorem hexagonFanArcs_seven_ne_fallback :
    (6 : ℕ) ≤ (7 : Fin 9).val ∧
      hexagonFanArcs ⟨7, (hexagonFan_isInteriorEdge_iff 7).2 (by decide)⟩ = 1 ∧
      hexagonFanArcs ⟨7, (hexagonFan_isInteriorEdge_iff 7).2 (by decide)⟩ ≠
        hexagonFanArcsFallback ⟨7, (hexagonFan_isInteriorEdge_iff 7).2 (by decide)⟩ := by
  refine ⟨by decide, rfl, ?_⟩
  show (1 : Fin 3) ≠ 0
  decide

end ClusterAlgebraMatrixTypeFallback

namespace ClusterAlgebra.MatrixTypeSanity

/-- At `c = 1` the quantum rank two recursion is invariant under the shift `X ↦ X (· + n)`: both
steps read `X_{m-1}X_{m+1} = 1 + qX_m`, so the parity of `m` plays no part. -/
theorem isQuantumRankTwoXRecursion_one_shift {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    (q : Kˣ) (X : ℤ → R) (h : IsQuantumRankTwoXRecursion q 1 X) (n : ℤ) :
    IsQuantumRankTwoXRecursion q 1 fun m => X (m + n) := by
  obtain ⟨hu, hc, hr⟩ := h
  refine ⟨fun m => hu _, fun m => ?_, fun m => ?_⟩
  · have e := hc (m + n)
    rw [show m + n + 1 = m + 1 + n by ring] at e
    exact e
  · have e := hr (m + n)
    rw [show m + n - 1 = m - 1 + n by ring, show m + n + 1 = m + 1 + n by ring] at e
    refine e.trans ?_
    simp

/-- Declared widening of `IsAcyclicAffine`: `[[0, 1], [-4, 0]]` is acyclic affine (its
`A(B) = [[2, -1], [-4, 2]]` kills `(1, 2)`) and is not skew-symmetric, so it is no `B(Γ)` of a
graph as in FST Def 6.3.
Catalogue: qt-def-affine-type-cluster-algebra. -/
theorem twisted_isAcyclicAffine_not_skew :
    (!![0, 1; -4, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsAcyclicAffine ∧
      ¬ ∀ i j, (!![0, 1; -4, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i =
        -(!![0, 1; -4, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j :=
  ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
      ⟨(· < ·), inferInstance, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩,
      ⟨0⟩,
      indecomposable_of_ne_zero _ fun i j h => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide,
      ![1, 2], by decide, by decide⟩,
    fun h => absurd (h 0 1) (by decide)⟩

/-- Periodicity of the quantum `A₂` recursion (`c = 1`): `X_{m+5} = X_m` for every `m`, FG
Lemma 3.9 with `h = 3`. It rests on the exponent `q^{2c}` of the `q`-commutation.
Catalogue: qt-def-rank-two-quantum-cluster-x-recursion. -/
theorem period_A₂ {K R : Type*} [Field K] [DivisionRing R] [Algebra K R] (q : Kˣ) (X : ℤ → R)
    (h : IsQuantumRankTwoXRecursion q 1 X) : ∀ m, X (m + 5) = X m := by
  intro m
  have hs := isQuantumRankTwoXRecursion_one_shift q X h m
  have h5 := isQuantumRankTwoXRecursion_A₂ q _ hs
  obtain ⟨hu, hc, hr⟩ := hs
  have c1 := hc 1
  have r1 := hr 1
  simp only [Units.val_zpow_eq_zpow_val] at c1
  norm_num at c1 r1 h5
  rw [add_comm m 5, h5]
  have hb : X (2 + m) ≠ 0 := (hu 2).ne_zero
  set t : K := (q : K)
  have ht : t ≠ 0 := q.ne_zero
  set a := X (1 + m)
  set b := X (2 + m)
  have hab : a * b = t ^ 2 • (b * a) := by
    have := congrArg (t • ·) c1
    simpa [smul_smul, ht, pow_two] using this
  have key : b⁻¹ * a = t ^ 2 • (a * b⁻¹) := by
    calc b⁻¹ * a = b⁻¹ * (a * b) * b⁻¹ := by simp [mul_assoc, hb]
      _ = t ^ 2 • (a * b⁻¹) := by
        rw [hab, mul_smul_comm, smul_mul_assoc, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have x0 : X m = (1 + t • a) * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hb]
    exact r1
  rw [x0, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, key, smul_mul_assoc, smul_smul,
    pow_two, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

end ClusterAlgebra.MatrixTypeSanity
