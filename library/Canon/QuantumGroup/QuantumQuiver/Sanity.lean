/-
Tests for quantum differential operators on quiver representations.
-/
import Canon.QuantumGroup.QuantumQuiver
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeIndependence
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgePowerIdentities
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeReflection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusCentral
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveSingle
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LineBasis
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopCentral
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrientationIndependence
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderIndependence
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for `D_q(Mat(Q, d))`

The universal property of the two algebras; the relations of the smallest arrows and of the
smallest loops in their scalar form; the Weyl algebra at `q = 1`; the exchange relations between
two arrows; a two-dimensional representation of the localised algebra, and the invertibility of
the matrix of a loop.  In dimension two: coordinate relations of the generators, and the
invertibility of a factor against that of its quantum determinant; centrality of the `ℓ`-th
powers.  For every arrow between different vertices the coordinate relations (Lemma 5.7 of
[ganev-jordan-safronov]) and their powers (Lemma 5.17); for one arrow between lines the basis of
ordered monomials (Theorem 5.8); for every quiver without loops the independence of the `ℓ`-th
powers of all generators; the isomorphisms between the algebras of two orders or two orientations
of the arrows (Remark 5.16).
-/

noncomputable section

namespace QuantumGroup.QuantumQuiverSanity

open SourceTargetQuiver Matrix
open scoped Kronecker

section Naturality

variable {k : Type*} [CommRing k] (q : kˣ) {B C : Type*} [Ring B] [Algebra k B] [Ring C]
  [Algebra k C] (f : B →ₐ[k] C)

/-- Equations between the entries of two matrices are carried along a homomorphism. -/
theorem entriesEq_map {ι κ : Type*} (L R : Matrix ι κ B) (a b : C) :
    EntriesEq (L.map f) (R.map f) a b ↔ ∃ a' b', EntriesEq L R a' b' ∧ f a' = a ∧ f b' = b := by
  constructor
  · rintro ⟨i, j, rfl, rfl⟩
    exact ⟨_, _, ⟨i, j, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _, ⟨i, j, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨i, j, rfl, rfl⟩

/-- A homomorphism fixes the identity matrix. -/
theorem one_map (n : Type*) [DecidableEq n] : (1 : Matrix n n B).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

/-- A homomorphism commutes with Kronecker products. -/
theorem kron_map {l m n p : Type*} (X : Matrix l m B) (Y : Matrix n p B) :
    (X ⊗ₖ Y).map f = (X.map f) ⊗ₖ (Y.map f) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

/-- A homomorphism fixes scalar matrices. -/
theorem scalar_map {m n : Type*} (M : Matrix m n k) :
    (M.map (algebraMap k B)).map f = M.map (algebraMap k C) := by
  ext a b
  simp

/-- The relations of an arrow are carried along a homomorphism. -/
theorem edgeRelation_map {N M : ℕ} (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B)
    (a b : C) : EdgeRelation q (X.map f) (D.map f) a b ↔
      ∃ a' b', EdgeRelation q X D a' b' ∧ f a' = a ∧ f b' = b := by
  simp only [EdgeRelation, or_and_right, exists_or, ← entriesEq_map, Matrix.map_mul, kron_map,
    one_map, scalar_map, Matrix.map_add _ (map_add f), Matrix.submatrix_map]
  congr!
  ext x y
  simp [apply_ite f]

/-- The relations of a loop are carried along a homomorphism. -/
theorem loopRelation_map {N : ℕ} (A D : Matrix (Fin N) (Fin N) B)
    (a b : C) : LoopRelation q (A.map f) (D.map f) a b ↔
      ∃ a' b', LoopRelation q A D a' b' ∧ f a' = a ∧ f b' = b := by
  simp only [LoopRelation, or_and_right, exists_or, ← entriesEq_map, Matrix.map_mul, kron_map,
    one_map, scalar_map, Matrix.submatrix_map]

/-- A homomorphism fixes the R-matrices of the vertices. -/
theorem vertexRMatrix_map {V : Type*} [DecidableEq V] (d : V → ℕ) (v w : V) :
    (vertexRMatrix q d v w : Matrix _ _ B).map f = vertexRMatrix q d v w := by
  unfold vertexRMatrix
  split_ifs with h
  · rw [← Matrix.submatrix_map, scalar_map]
  · exact one_map f _

/-- The exchange relations are carried along a homomorphism. -/
theorem braidRelation_map {V : Type*} [DecidableEq V] (d : V → ℕ) {r c r' c' : V}
    (P : Matrix (Fin (d r)) (Fin (d c)) B) (P' : Matrix (Fin (d r')) (Fin (d c')) B)
    (a b : C) : BraidRelation q d (P.map f) (P'.map f) a b ↔
      ∃ a' b', BraidRelation q d P P' a' b' ∧ f a' = a ∧ f b' = b := by
  simp only [BraidRelation, ← entriesEq_map, Matrix.map_mul, kron_map,
    one_map, vertexRMatrix_map]

/-- The relations of a quiver are carried along a homomorphism. -/
theorem quiverRelation_map {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    {d : Q.I₀ → ℕ} (G : Q.MatrixFamily d B) (a b : C) :
    QuiverRelation q (d := d) (fun x => (G x).map f) a b ↔
      ∃ a' b', QuiverRelation q G a' b' ∧ f a' = a ∧ f b' = b := by
  constructor
  · rintro (⟨e, h, H⟩ | ⟨e, h, H⟩ | ⟨x, y, h, H⟩)
    · simp only [Matrix.submatrix_map] at H
      obtain ⟨a', b', H', h1, h2⟩ := (loopRelation_map q f _ _ a b).1 H
      exact ⟨a', b', Or.inl ⟨e, h, H'⟩, h1, h2⟩
    · obtain ⟨a', b', H', h1, h2⟩ := (edgeRelation_map q f _ _ a b).1 H
      exact ⟨a', b', Or.inr (Or.inl ⟨e, h, H'⟩), h1, h2⟩
    · obtain ⟨a', b', H', h1, h2⟩ := (braidRelation_map q f d _ _ a b).1 H
      exact ⟨a', b', Or.inr (Or.inr ⟨x, y, h, H'⟩), h1, h2⟩
  · rintro ⟨a', b', (⟨e, h, H⟩ | ⟨e, h, H⟩ | ⟨x, y, h, H⟩), h1, h2⟩
    · refine Or.inl ⟨e, h, ?_⟩
      simp only [Matrix.submatrix_map]
      exact (loopRelation_map q f _ _ a b).2 ⟨a', b', H, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, h, (edgeRelation_map q f _ _ a b).2 ⟨a', b', H, h1, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨x, y, h, (braidRelation_map q f d _ _ a b).2 ⟨a', b', H, h1, h2⟩⟩)
/-- The factor at the source is carried along a homomorphism. -/
theorem sourceFactor_map {Q : SourceTargetQuiver} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} (c : k)
    (G : Q.MatrixFamily d B) (e : Q.I₁) :
    (sourceFactor c G e).map f = sourceFactor c (fun x => (G x).map f) e := by
  unfold sourceFactor
  split_ifs with h
  · rfl
  · ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul]
    congr 1
    · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    · exact congrArg (c • ·) (congrFun (congrFun (Matrix.map_mul (f := f)) i) j)

/-- The factor at the target is carried along a homomorphism. -/
theorem targetFactor_map {Q : SourceTargetQuiver} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} (c : k)
    (G : Q.MatrixFamily d B) (e : Q.I₁) :
    (targetFactor c G e).map f = targetFactor c (fun x => (G x).map f) e := by
  unfold targetFactor
  split_ifs with h
  · rfl
  · ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul]
    congr 1
    · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    · exact congrArg (c • ·) (congrFun (congrFun (Matrix.map_mul (f := f)) i) j)

/-- The relations of the localised algebra are carried along a homomorphism. -/
theorem localizedQuiverRelation_map {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
    [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (a b : B)
    (h : LocalizedQuiverRelation q G Gs Gt a b) :
    LocalizedQuiverRelation q (fun x => (G x).map f) (fun e => (Gs e).map f)
      (fun e => (Gt e).map f) (f a) (f b) := by
  rcases h with h | ⟨e, h⟩
  · exact Or.inl ((quiverRelation_map q f G _ _).2 ⟨a, b, h, rfl, rfl⟩)
  · refine Or.inr ⟨e, ?_⟩
    simp only [← sourceFactor_map, ← targetFactor_map, ← Matrix.map_mul]
    rcases h with h | h | h | h
    · exact Or.inl (by rw [← one_map f]; exact (entriesEq_map f _ _ _ _).2 ⟨a, b, h, rfl, rfl⟩)
    · exact Or.inr (Or.inl (by
        rw [← one_map f]; exact (entriesEq_map f _ _ _ _).2 ⟨a, b, h, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (by
        rw [← one_map f]; exact (entriesEq_map f _ _ _ _).2 ⟨a, b, h, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (by
        rw [← one_map f]; exact (entriesEq_map f _ _ _ _).2 ⟨a, b, h, rfl, rfl⟩)))

end Naturality

section Universal

variable {k : Type*} [CommRing k] (q : kˣ) {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- The generators of `D_q(Mat(Q, d))` satisfy the relations. -/
theorem gen_relation (a b : QuantumQuiverAlgebra q Q d)
    (h : QuiverRelation q (QuantumQuiverAlgebra.gen q Q d) a b) : a = b := by
  obtain ⟨a', b', H, rfl, rfl⟩ := (quiverRelation_map q (RingQuot.mkAlgHom k _)
    (fun x => Matrix.of fun i j => FreeAlgebra.ι k (⟨x, (i, j)⟩ : Q.Entry d)) a b).1 h
  exact RingQuot.mkAlgHom_rel k H

/-- A family of matrices satisfying the relations gives a homomorphism out of
`D_q(Mat(Q, d))`. -/
theorem exists_hom {B : Type*} [Ring B] [Algebra k B] (G : Q.MatrixFamily d B)
    (hG : ∀ a b, QuiverRelation q G a b → a = b) :
    ∃ φ : QuantumQuiverAlgebra q Q d →ₐ[k] B,
      ∀ x i j, φ (QuantumQuiverAlgebra.gen q Q d x i j) = G x i j := by
  let f : FreeAlgebra k (Q.Entry d) →ₐ[k] B := FreeAlgebra.lift k fun e => G e.1 e.2.1 e.2.2
  have hf : (fun x => (Matrix.of fun i j => FreeAlgebra.ι k (⟨x, (i, j)⟩ : Q.Entry d)).map f)
      = G := by
    funext x
    ext i j
    simp [f]
  refine ⟨RingQuot.liftAlgHom k ⟨f, fun a b h => hG _ _ ?_⟩, fun x i j => ?_⟩
  · exact hf ▸ (quiverRelation_map q f _ (f a) (f b)).2 ⟨a, b, h, rfl, rfl⟩
  · simp only [QuantumQuiverAlgebra.gen]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [f]

/-- The generators of `D_q(Mat(Q, d))°` satisfy the relations of `D_q(Mat(Q, d))`. -/
theorem localized_gen_relation (a b : LocalizedQuantumQuiverAlgebra q Q d)
    (h : QuiverRelation q (LocalizedQuantumQuiverAlgebra.gen q Q d) a b) : a = b := by
  obtain ⟨a', b', H, rfl, rfl⟩ := (quiverRelation_map q (RingQuot.mkAlgHom k _)
    (fun x => Matrix.of fun i j =>
      FreeAlgebra.ι k (Sum.inl ⟨x, (i, j)⟩ : LocalizedEntry Q d)) a b).1 h
  exact RingQuot.mkAlgHom_rel k (Or.inl H)

/-- A family of matrices satisfying the relations of the localised algebra, with the inverse
matrices of its factors, gives a homomorphism out of `D_q(Mat(Q, d))°`. -/
theorem exists_localized_hom {B : Type*} [Ring B] [Algebra k B] (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B)
    (hG : ∀ a b, LocalizedQuiverRelation q G Gs Gt a b → a = b) :
    ∃ φ : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
      ∀ x i j, φ (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) = G x i j := by
  let f : FreeAlgebra k (LocalizedEntry Q d) →ₐ[k] B := FreeAlgebra.lift k (Sum.elim
    (fun e => G e.1 e.2.1 e.2.2)
    (Sum.elim (fun e => Gs e.1 e.2.1 e.2.2) (fun e => Gt e.1 e.2.1 e.2.2)))
  refine ⟨RingQuot.liftAlgHom k ⟨f, fun a b h => hG _ _ ?_⟩, fun x i j => ?_⟩
  · have h' := localizedQuiverRelation_map q f _ _ _ a b h
    simp only [f, Matrix.map, Matrix.of_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
      Sum.elim_inr] at h'
    exact h'
  · simp only [LocalizedQuantumQuiverAlgebra.gen]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [f]

/-- The first powers of the generators generate, and the zeroth ones only the scalars. -/
theorem powerSubalgebra_one_zero :
    QuantumQuiverAlgebra.powerSubalgebra q Q d 1 = ⊤ ∧
      QuantumQuiverAlgebra.powerSubalgebra q Q d 0 = ⊥ := by
  constructor
  · let mk : FreeAlgebra k (Q.Entry d) →ₐ[k] QuantumQuiverAlgebra q Q d := RingQuot.mkAlgHom k _
    have hs : Function.Surjective mk := RingQuot.mkAlgHom_surjective k _
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := hs z
    induction w using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 e =>
      exact Algebra.subset_adjoin ⟨e.1, e.2.1, e.2.2, (pow_one _).symm⟩
    | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ (ha trivial) (hb trivial)
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ (ha trivial) (hb trivial)
  · rw [eq_bot_iff]
    refine Algebra.adjoin_le ?_
    rintro z ⟨x, i, j, rfl⟩
    rw [pow_zero]
    exact Subalgebra.one_mem _

end Universal

section Scalar

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B]

/-- For an arrow between lines the relations give `∂ x = q² x ∂ + q`. -/
theorem edge_one (X D : Matrix (Fin 1) (Fin 1) B)
    (h : ∀ a b, EdgeRelation q X D a b → a = b) :
    D 0 0 * X 0 0 = (q : k) ^ 2 • (X 0 0 * D 0 0) + (q : k) • 1 := by
  have h1 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 0), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one] at h1
  have h2 := congrArg (fun z => (q : k) • z) h1
  simp only [smul_smul, smul_add, Units.mul_inv, one_smul] at h2
  simpa [pow_two] using h2

/-- For an arrow between lines the relation `∂ x = q² x ∂ + q` implies all the others. -/
theorem edge_one_mpr (X D : Matrix (Fin 1) (Fin 1) B)
    (h : D 0 0 * X 0 0 = (q : k) ^ 2 • (X 0 0 * D 0 0) + (q : k) • 1) (a b : B)
    (hab : EdgeRelation q X D a b) : a = b := by
  rcases hab with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
    obtain rfl : i = (0, 0) := Subsingleton.elim _ _ <;>
    obtain rfl : j = (0, 0) := Subsingleton.elim _ _ <;>
    simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one]
  rw [h, smul_add, smul_smul, smul_smul, pow_two, ← mul_assoc, Units.inv_mul, one_mul, one_smul]

/-- For an arrow from a plane to a line, `x₁ x₀ = q x₀ x₁` and `∂₁ ∂₀ = q⁻¹ ∂₀ ∂₁`. -/
theorem edge_two_one (X : Matrix (Fin 2) (Fin 1) B) (D : Matrix (Fin 1) (Fin 2) B)
    (h : ∀ a b, EdgeRelation q X D a b → a = b) :
    X 1 0 * X 0 0 = (q : k) • (X 0 0 * X 1 0) ∧
      (q : k) • (D 0 1 * D 0 0) = D 0 0 * D 0 1 := by
  have h1 := h _ _ (Or.inl ⟨(0, 1), (0, 0), rfl, rfl⟩)
  have h2 := h _ _ (Or.inr (Or.inl ⟨(0, 0), (0, 1), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- For a `2 × 2` matrix, `x₁₀ x₀₁ = x₀₁ x₁₀ + (q - q⁻¹) x₀₀ x₁₁`. -/
theorem edge_two_two (X D : Matrix (Fin 2) (Fin 2) B)
    (h : ∀ a b, EdgeRelation q X D a b → a = b) :
    X 1 0 * X 0 1 = X 0 1 * X 1 0 + ((q : k) - ↑q⁻¹) • (X 0 0 * X 1 1) := by
  have h1 := h _ _ (Or.inl ⟨(0, 1), (1, 0), rfl, rfl⟩)
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one] at h1
  exact h1.trans (add_comm _ _)

/-- For a loop of a line, `A D = q² D A`. -/
theorem loop_one (A D : Matrix (Fin 1) (Fin 1) B)
    (h : ∀ a b, LoopRelation q A D a b → a = b) :
    A 0 0 * D 0 0 = (q : k) ^ 2 • (D 0 0 * A 0 0) := by
  have h1 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 0), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one,
    smul_smul] at h1
  rw [pow_two]
  exact h1.symm

/-- For a loop at a plane `a₁₁ a₀₁ = q² a₀₁ a₁₁`, likewise for `D`, and
`d₁₁ a₀₀ = a₀₀ d₁₁ + (1 - q²) a₀₁ d₁₀`,
`q d₀₁ a₁₀ + (q - q⁻¹) d₁₁ a₀₀ = q a₁₀ d₀₁ + (q - q⁻¹) (a₁₁ d₁₁ - a₁₁ d₀₀)`. -/
theorem loop_two (A D : Matrix (Fin 2) (Fin 2) B)
    (h : ∀ a b, LoopRelation q A D a b → a = b) :
    A 1 1 * A 0 1 = (q : k) ^ 2 • (A 0 1 * A 1 1) ∧
      D 1 1 * D 0 1 = (q : k) ^ 2 • (D 0 1 * D 1 1) ∧
      D 1 1 * A 0 0 = A 0 0 * D 1 1 + (1 - (q : k) ^ 2) • (A 0 1 * D 1 0) ∧
      (q : k) • (D 0 1 * A 1 0) + ((q : k) - ↑q⁻¹) • (D 1 1 * A 0 0) =
        (q : k) • (A 1 0 * D 0 1) + ((q : k) - ↑q⁻¹) • (A 1 1 * D 1 1 - A 1 1 * D 0 0) := by
  have h1 := h _ _ (Or.inl ⟨(1, 0), (1, 1), rfl, rfl⟩)
  have h2 := h _ _ (Or.inr (Or.inl ⟨(1, 0), (1, 1), rfl, rfl⟩))
  have h3 := h _ _ (Or.inr (Or.inr ⟨(1, 0), (1, 0), rfl, rfl⟩))
  have h4 := h _ _ (Or.inr (Or.inr ⟨(0, 1), (1, 0), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, smul_smul, sub_mul, ← pow_two] at h1 h2 h3 h4
  refine ⟨h1, h2, h3.trans (add_comm _ _), (add_comm _ _).trans (h4.trans ?_)⟩
  rw [smul_sub, ← neg_sub (q : k), neg_smul]
  abel

/-- For two arrows between two lines with the same ends, `y x = q⁻² x y`. -/
theorem braid_parallel (P P' : Matrix (Fin 1) (Fin 1) B)
    (h : ∀ a b, BraidRelation q (fun _ : Fin 2 => 1) (r := 0) (c := 1) (r' := 0) (c' := 1)
      P P' a b → a = b) :
    (q : k) ^ 2 • (P' 0 0 * P 0 0) = P 0 0 * P' 0 0 := by
  have h1 := h _ _ ⟨(0, 0), (0, 0), rfl, rfl⟩
  simp [vertexRMatrix, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
    Algebra.algebraMap_eq_smul_one] at h1
  have h2 := congrArg (fun z => (q : k) • z) h1
  simp only [smul_smul, Units.mul_inv, one_smul] at h2
  simpa [pow_two] using h2

/-- For two opposite arrows between two lines, `y x = q² x y`. -/
theorem braid_opposite (P P' : Matrix (Fin 1) (Fin 1) B)
    (h : ∀ a b, BraidRelation q (fun _ : Fin 2 => 1) (r := 0) (c := 1) (r' := 1) (c' := 0)
      P P' a b → a = b) :
    P' 0 0 * P 0 0 = (q : k) ^ 2 • (P 0 0 * P' 0 0) := by
  have h1 := h _ _ ⟨(0, 0), (0, 0), rfl, rfl⟩
  simp [vertexRMatrix, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
    Algebra.algebraMap_eq_smul_one] at h1
  have h2 := congrArg (fun z => (q : k) • z) h1
  simp only [smul_smul, Units.mul_inv, one_smul] at h2
  simpa [pow_two] using h2

/-- Two arrows without a common vertex commute. -/
theorem braid_disjoint (P P' : Matrix (Fin 1) (Fin 1) B)
    (h : ∀ a b, BraidRelation q (fun _ : Fin 4 => 1) (r := 0) (c := 1) (r' := 2) (c' := 3)
      P P' a b → a = b) :
    P' 0 0 * P 0 0 = P 0 0 * P' 0 0 := by
  have h1 := h _ _ ⟨(0, 0), (0, 0), rfl, rfl⟩
  simpa [vertexRMatrix, Matrix.mul_apply, Fintype.sum_prod_type] using h1

/-- Two arrows into one plane are exchanged with the inverse of `R` at their ends:
`y₀₀ x₀₁ = x₀₁ y₀₀` and `y₀₁ x₀₀ = x₀₀ y₀₁ - (q - q⁻¹) x₀₁ y₀₀`. -/
theorem braid_join (P P' : Matrix (Fin 2) (Fin 2) B)
    (h : ∀ a b, BraidRelation q (fun _ : Fin 3 => 2) (r := 0) (c := 2) (r' := 1) (c' := 2)
      P P' a b → a = b) :
    P' 0 0 * P 0 1 = P 0 1 * P' 0 0 ∧
      P' 0 1 * P 0 0 = P 0 0 * P' 0 1 - ((q : k) - ↑q⁻¹) • (P 0 1 * P' 0 0) := by
  have h1 := h _ _ ⟨((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
  have h2 := h _ _ ⟨((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)), rfl, rfl⟩
  simp [vertexRMatrix, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, Matrix.one_apply] at h1 h2
  exact ⟨h1, by rw [h2, ← neg_sub (q : k), neg_smul, ← sub_eq_add_neg]⟩

/-- An arrow `y` that starts at the plane where `x` ends is moved past `x` with `R` at that plane:
`y₁₀ x₀₁ = q x₀₁ y₁₀` and `y₀₀ x₀₀ = q x₀₀ y₀₀ + (q - q⁻¹) x₀₁ y₁₀`. -/
theorem braid_path (P P' : Matrix (Fin 2) (Fin 2) B)
    (h : ∀ a b, BraidRelation q (fun _ : Fin 3 => 2) (r := 0) (c := 1) (r' := 1) (c' := 2)
      P P' a b → a = b) :
    P' 1 0 * P 0 1 = (q : k) • (P 0 1 * P' 1 0) ∧
      P' 0 0 * P 0 0 = (q : k) • (P 0 0 * P' 0 0) + ((q : k) - ↑q⁻¹) • (P 0 1 * P' 1 0) := by
  have h1 := h _ _ ⟨((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
  have h2 := h _ _ ⟨((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
  simp [vertexRMatrix, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, Matrix.one_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- An arrow `y` that ends at the plane where `x` starts is moved past `x` with the inverse of `R`
at that plane: `q⁻¹ y₀₀ x₀₀ = x₀₀ y₀₀` and `q⁻¹ y₀₁ x₁₀ - (q - q⁻¹) y₀₀ x₀₀ = x₁₀ y₀₁`. -/
theorem braid_return (P P' : Matrix (Fin 2) (Fin 2) B)
    (h : ∀ a b, BraidRelation q (fun _ : Fin 3 => 2) (r := 0) (c := 1) (r' := 2) (c' := 0)
      P P' a b → a = b) :
    (↑q⁻¹ : k) • (P' 0 0 * P 0 0) = P 0 0 * P' 0 0 ∧
      (↑q⁻¹ : k) • (P' 0 1 * P 1 0) - ((q : k) - ↑q⁻¹) • (P' 0 0 * P 0 0) = P 1 0 * P' 0 1 := by
  have h1 := h _ _ ⟨((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
  have h2 := h _ _ ⟨((1 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)), rfl, rfl⟩
  simp [vertexRMatrix, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, Matrix.one_apply] at h1 h2
  exact ⟨h1, by rw [← h2, sub_eq_add_neg, ← neg_smul, neg_sub, add_comm]⟩

/-- At `q = 1` the matrix `R` is the identity. -/
theorem glRMatrix_one (N : ℕ) : glRMatrix (1 : kˣ) N = 1 := by
  ext x y
  simp [glRMatrix, Matrix.one_apply, eq_comm]

/-- At `q = 1` an arrow gives a Weyl algebra: the entries of `X` commute, as do those of `D`,
and `∂_pj x_is - x_is ∂_pj = δ_ij δ_ps`. -/
theorem edge_classical {N M : ℕ} (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B)
    (h : ∀ a b, EdgeRelation (1 : kˣ) X D a b → a = b) (i j : Fin N) (p s : Fin M) :
    X j p * X i s = X i s * X j p ∧ D p i * D s j = D s j * D p i ∧
      D p j * X i s = X i s * D p j + if i = j ∧ p = s then 1 else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h _ _ (Or.inl ⟨(i, j), (s, p), rfl, rfl⟩)
    simpa [glRMatrix_one, Matrix.map_one, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1
  · have h1 := h _ _ (Or.inr (Or.inl ⟨(s, p), (j, i), rfl, rfl⟩))
    simpa [glRMatrix_one, Matrix.map_one, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1
  · have h1 := h _ _ (Or.inr (Or.inr ⟨(i, p), (s, j), rfl, rfl⟩))
    simpa [glRMatrix_one, Matrix.map_one, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1

/-- At `q = 1` the entries of the two matrices of a loop commute. -/
theorem loop_classical {N : ℕ} (A D : Matrix (Fin N) (Fin N) B)
    (h : ∀ a b, LoopRelation (1 : kˣ) A D a b → a = b) (i j p s : Fin N) :
    A i j * A p s = A p s * A i j ∧ D i j * D p s = D p s * D i j ∧
      D i j * A p s = A p s * D i j := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h _ _ (Or.inl ⟨(i, p), (j, s), rfl, rfl⟩)
    simpa [glRMatrix_one, Matrix.map_one, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1
  · have h1 := h _ _ (Or.inr (Or.inl ⟨(i, p), (j, s), rfl, rfl⟩))
    simpa [glRMatrix_one, Matrix.map_one, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1
  · have h1 := h _ _ (Or.inr (Or.inr ⟨(i, p), (j, s), rfl, rfl⟩))
    simpa [glRMatrix_one, Matrix.map_one, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1

end Scalar

section Examples

/-- The generators of `D_q(1 → 1)` satisfy `∂ x = q² x ∂ + q`. -/
theorem arrow_gen {k : Type*} [CommRing k] (q : kˣ) :
    let x := QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let y := QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0
    y * x = (q : k) ^ 2 • (x * y) + (q : k) • 1 :=
  edge_one q _ _ fun a b h => gen_relation q a b (Or.inr (Or.inl ⟨0, by decide, h⟩))

/-- In `D_q` of two arrows without a common vertex the two coordinates commute. -/
theorem apart_gen {k : Type*} [CommRing k] (q : kˣ) :
    QuantumQuiverAlgebra.gen q
          (⟨Fin 4, Fin 2, ![0, 2], ![1, 3]⟩ : SourceTargetQuiver) (fun _ => 1) (.inl 1) 0 0 *
        QuantumQuiverAlgebra.gen q
          (⟨Fin 4, Fin 2, ![0, 2], ![1, 3]⟩ : SourceTargetQuiver) (fun _ => 1) (.inl 0) 0 0 =
      QuantumQuiverAlgebra.gen q
          (⟨Fin 4, Fin 2, ![0, 2], ![1, 3]⟩ : SourceTargetQuiver) (fun _ => 1) (.inl 0) 0 0 *
        QuantumQuiverAlgebra.gen q
          (⟨Fin 4, Fin 2, ![0, 2], ![1, 3]⟩ : SourceTargetQuiver) (fun _ => 1) (.inl 1) 0 0 :=
  braid_disjoint q _ _ fun a b h =>
    gen_relation q a b (Or.inr (Or.inr ⟨.inl 0, .inl 1, by decide, h⟩))

/-- In `D_q` of two arrows without a common vertex the coordinate and the derivation of one arrow
commute with those of the other. -/
theorem apart_commute {k : Type*} [CommRing k] (q : kˣ) :
    let Q : SourceTargetQuiver := ⟨Fin 4, Fin 2, ![0, 2], ![1, 3]⟩
    let x : Fin 2 → QuantumQuiverAlgebra q Q fun _ => 1 :=
      fun e => QuantumQuiverAlgebra.gen q Q (fun _ => 1) (.inl e) 0 0
    let y : Fin 2 → QuantumQuiverAlgebra q Q fun _ => 1 :=
      fun e => QuantumQuiverAlgebra.gen q Q (fun _ => 1) (.inr e) 0 0
    Commute (x 0) (x 1) ∧ Commute (x 0) (y 1) ∧ Commute (y 0) (x 1) ∧ Commute (y 0) (y 1) := by
  intro Q x y
  have h : ∀ u v : Fin 2 ⊕ Fin 2, Sum.elim id id u < Sum.elim id id v → _ := fun u v huv =>
    gen_relation q (Q := Q) (d := fun _ => 1) _ _ (Or.inr (Or.inr
      ⟨u, v, huv, ((0 : Fin 1), (0 : Fin 1)), ((0 : Fin 1), (0 : Fin 1)), rfl, rfl⟩))
  have h00 := h (.inl 0) (.inl 1) (by decide)
  have h01 := h (.inl 0) (.inr 1) (by decide)
  have h10 := h (.inr 0) (.inl 1) (by decide)
  have h11 := h (.inr 0) (.inr 1) (by decide)
  simp [Q, vertexRMatrix, Matrix.mul_apply, Fintype.sum_prod_type] at h00 h01 h10 h11
  exact ⟨h00.symm, h01.symm, h10.symm, h11.symm⟩

/-- At `q = 1` the entries of the matrix `A` of a loop at a plane commute. -/
theorem loop_plane_gen {k : Type*} [CommRing k] :
    QuantumQuiverAlgebra.gen (1 : kˣ) oneLoop (fun _ => 2) (.inl 0) 0 1 *
        QuantumQuiverAlgebra.gen (1 : kˣ) oneLoop (fun _ => 2) (.inl 0) 1 0 =
      QuantumQuiverAlgebra.gen (1 : kˣ) oneLoop (fun _ => 2) (.inl 0) 1 0 *
        QuantumQuiverAlgebra.gen (1 : kˣ) oneLoop (fun _ => 2) (.inl 0) 0 1 :=
  (loop_classical _ (QuantumQuiverAlgebra.gen (1 : kˣ) oneLoop (fun _ => 2) (.inr 0))
    (fun a b h => gen_relation 1 a b (Or.inl ⟨0, rfl, h⟩)) 0 1 1 0).1

/-- In `D_q(Mat(Q, d))°` the factors of the moment map of every arrow are invertible matrices. -/
theorem factors_isUnit {k : Type*} [CommRing k] (q : kˣ) {Q : SourceTargetQuiver}
    [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (e : Q.I₁) :
    IsUnit (sourceFactor ((q : k) - ↑q⁻¹) (LocalizedQuantumQuiverAlgebra.gen q Q d) e) ∧
      IsUnit (targetFactor ((q : k) - ↑q⁻¹) (LocalizedQuantumQuiverAlgebra.gen q Q d) e) := by
  let mk : FreeAlgebra k (LocalizedEntry Q d) →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d :=
    RingQuot.mkAlgHom k _
  let G : Q.MatrixFamily d (FreeAlgebra k (LocalizedEntry Q d)) :=
    fun x => Matrix.of fun i j => FreeAlgebra.ι k (Sum.inl ⟨x, (i, j)⟩ : LocalizedEntry Q d)
  have hG : (fun x => (G x).map mk) = LocalizedQuantumQuiverAlgebra.gen q Q d := by
    funext x
    rfl
  constructor
  · refine isUnit_iff_exists.2 ⟨(Matrix.of fun i j => FreeAlgebra.ι k
      (Sum.inr (Sum.inl ⟨e, (i, j)⟩) : LocalizedEntry Q d)).map mk, ?_, ?_⟩
    · rw [← hG, ← sourceFactor_map]
      refine (Matrix.map_mul (f := mk)).symm.trans (Eq.trans ?_ (one_map mk _))
      ext i j
      exact RingQuot.mkAlgHom_rel k (Or.inr ⟨e, Or.inl ⟨i, j, rfl, rfl⟩⟩)
    · rw [← hG, ← sourceFactor_map]
      refine (Matrix.map_mul (f := mk)).symm.trans (Eq.trans ?_ (one_map mk _))
      ext i j
      exact RingQuot.mkAlgHom_rel k (Or.inr ⟨e, Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)⟩)
  · refine isUnit_iff_exists.2 ⟨(Matrix.of fun i j => FreeAlgebra.ι k
      (Sum.inr (Sum.inr ⟨e, (i, j)⟩) : LocalizedEntry Q d)).map mk, ?_, ?_⟩
    · rw [← hG, ← targetFactor_map]
      refine (Matrix.map_mul (f := mk)).symm.trans (Eq.trans ?_ (one_map mk _))
      ext i j
      exact RingQuot.mkAlgHom_rel k (Or.inr ⟨e, Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩))⟩)
    · rw [← hG, ← targetFactor_map]
      refine (Matrix.map_mul (f := mk)).symm.trans (Eq.trans ?_ (one_map mk _))
      ext i j
      exact RingQuot.mkAlgHom_rel k (Or.inr ⟨e, Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl⟩))⟩)

/-- `D_q(Mat(Q, d))°` has a two-dimensional representation at `q = i` for one arrow between
lines, in which `x ∂ ≠ ∂ x`: `x = E₀₁` and `∂ = i E₁₀`. -/
theorem exists_localized_rep :
    ∃ φ : LocalizedQuantumQuiverAlgebra (Units.mk0 Complex.I Complex.I_ne_zero) oneArrow
        (fun _ => 1) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      let x := φ (LocalizedQuantumQuiverAlgebra.gen _ oneArrow (fun _ => 1) (.inl 0) 0 0)
      let y := φ (LocalizedQuantumQuiverAlgebra.gen _ oneArrow (fun _ => 1) (.inr 0) 0 0)
      x * y ≠ y * x := by
  let u : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let v : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; Complex.I, 0]
  let G : oneArrow.MatrixFamily (fun _ => 1) (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x => Matrix.of fun _ _ => Sum.elim (fun _ => u) (fun _ => v) x
  obtain ⟨φ, hφ⟩ := exists_localized_hom (Units.mk0 Complex.I Complex.I_ne_zero) G
    (fun _ => Matrix.of fun _ _ => !![-1, 0; 0, 1])
    (fun _ => Matrix.of fun _ _ => !![1, 0; 0, -1]) (by
      intro a b h
      rcases h with (⟨e, h, -⟩ | ⟨e, -, h⟩ | ⟨x, y, hxy, -⟩) | ⟨e, h⟩
      · exact absurd h (by simp)
      · refine edge_one_mpr _ (G (.inl e) : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ))
          (G (.inr e) : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ)) ?_ a b h
        ext i j
        fin_cases i <;> fin_cases j <;> simp [G, u, v, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      · exact absurd hxy (by simp [Fin.fin_one_eq_zero])
      · have hne : ¬ oneArrow.s e = oneArrow.t e := by simp
        rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
          ⟨i, j, rfl, rfl⟩ <;>
          obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j <;>
          obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0 <;>
          simp only [sourceFactor, targetFactor, dif_neg hne, Matrix.mul_apply] <;>
          ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [G, u, v, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply,
            Complex.ext_iff])
  refine ⟨φ, ?_⟩
  simp only [hφ]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [G, u, v] at this

/-- A character of `D_q(1)°` does not vanish on the generator `A`, whereas one of `D_q(1)` may. -/
theorem loop_character (q : ℂˣ) :
    (∀ φ : LocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
        φ (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inl 0) 0 0) ≠ 0) ∧
      ∃ φ : QuantumQuiverAlgebra q oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
        φ (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inl 0) 0 0) = 0 := by
  refine ⟨fun φ h0 => ?_, ?_⟩
  · have h := ((factors_isUnit q (Q := oneLoop) (d := fun _ => 1) 0).1.map φ.mapMatrix).map
      Matrix.detMonoidHom
    apply isUnit_iff_ne_zero.1 h
    refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 1) fun j => ?_
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    simpa [sourceFactor] using h0
  · obtain ⟨φ, hφ⟩ := exists_hom q (Q := oneLoop) (d := fun _ => 1) (B := ℂ) (fun _ => 0) (by
      rintro a b (⟨e, h, H⟩ | ⟨e, h, -⟩ | ⟨x, y, hxy, -⟩)
      · rcases H with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
          simp [Matrix.mul_apply]
      · exact absurd rfl h
      · exact absurd hxy (by simp [Fin.fin_one_eq_zero]))
    exact ⟨φ, by simp [hφ]⟩

end Examples

section Det

open QuiverFrobenius (IsReflection)
variable {k : Type*} [Field k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B]

/-- The adjugate of a `2 × 2` matrix with the reflection equation. -/
def reflectionAdjugate (A : Matrix (Fin 2) (Fin 2) B) : Matrix (Fin 2) (Fin 2) B :=
  !![A 1 1, -((q : k) ^ 2 • A 0 1); -((q : k) ^ 2 • A 1 0),
    (q : k) ^ 2 • A 0 0 + (1 - (q : k) ^ 2) • A 1 1]

/-- The quantum determinant `a₀₀ a₁₁ - q² a₀₁ a₁₀` of such a matrix. -/
def reflectionDet (A : Matrix (Fin 2) (Fin 2) B) : B :=
  A 0 0 * A 1 1 - (q : k) ^ 2 • (A 0 1 * A 1 0)

/-- The adjugate times the matrix, in either order, is the quantum determinant. -/
theorem mul_reflectionAdjugate {A : Matrix (Fin 2) (Fin 2) B} (h : IsReflection q A) :
    A * reflectionAdjugate q A = scalar (Fin 2) (reflectionDet q A) ∧
      reflectionAdjugate q A * A = scalar (Fin 2) (reflectionDet q A) := by
  have eb := congrFun (congrFun h (0, 0)) (0, 1)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at eb
  have ec := congrFun (congrFun h (0, 1)) (0, 0)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at ec
  have ed := congrFun (congrFun h (0, 1)) (0, 1)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at ed
  have ef := congrFun (congrFun h (1, 0)) (0, 1)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at ef
  have eg := congrFun (congrFun h (0, 1)) (1, 1)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at eg
  have eh := congrFun (congrFun h (1, 1)) (0, 1)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at eh
  have q0 : (q : k) ≠ 0 := q.ne_zero
  have hda : A 1 1 * A 0 0 = A 0 0 * A 1 1 := by
    linear_combination (norm := module) -ed
  have hdb : A 1 1 * A 0 1 = (q : k) ^ 2 • (A 0 1 * A 1 1) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(q : k) • eg
  have hdc : A 1 0 * A 1 1 = (q : k) ^ 2 • (A 1 1 * A 1 0) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : k) • eh
  have hba : A 0 1 * A 0 0 = A 0 0 * A 0 1 + (1 - ((q : k) ^ 2)⁻¹) • (A 0 1 * A 1 1) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -eb
  have hca : A 1 0 * A 0 0 = A 0 0 * A 1 0 - (1 - ((q : k) ^ 2)⁻¹) • (A 1 1 * A 1 0) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -ec
  have hcb : A 1 0 * A 0 1 = A 0 1 * A 1 0 +
      (1 - ((q : k) ^ 2)⁻¹) • (A 0 0 * A 1 1 - A 1 1 * A 1 1) := by
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : k)⁻¹ • ef
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [reflectionAdjugate, reflectionDet, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul,
      sub_eq_add_neg]
  all_goals try simp only [hda, hdb, hdc, hba, hca, hcb]
  all_goals match_scalars <;> field_simp <;> ring

/-- Such a matrix is invertible exactly when its quantum determinant is. -/
theorem isUnit_iff_reflectionDet {A : Matrix (Fin 2) (Fin 2) B} (h : IsReflection q A) :
    IsUnit A ↔ IsUnit (reflectionDet q A) := by
  obtain ⟨hr, hl⟩ := mul_reflectionAdjugate q h
  set δ := reflectionDet q A
  set C := reflectionAdjugate q A
  constructor
  · rintro ⟨u, rfl⟩
    have hc : Commute (scalar (Fin 2) δ) (↑u : Matrix (Fin 2) (Fin 2) B) := by
      show _ * _ = _ * _
      conv_lhs => rw [← hr]
      rw [mul_assoc, hl]
    have hu : ∀ i j, Commute δ ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) B) i j) := by
      intro i j
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Commute, SemiconjBy] using
        congrFun (congrFun hc.units_inv_right.eq i) j
    have hC : ∀ i j, C i j = δ * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) B) i j := fun i j => by
      have e : C = scalar (Fin 2) δ * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) B) := by
        rw [← hl, mul_assoc, Units.mul_inv, mul_one]
      simpa [Matrix.diagonal_mul] using congrFun (congrFun e i) j
    have e1 := congrFun (congrFun (Units.mul_inv u) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e1
    set v := (↑u⁻¹ : Matrix (Fin 2) (Fin 2) B)
    set M := (↑u : Matrix (Fin 2) (Fin 2) B)
    have q0 : (q : k) ≠ 0 := q.ne_zero
    have c00 := hC 0 0
    have c01 := hC 0 1
    have c11 := hC 1 1
    simp only [C, reflectionAdjugate, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at c00 c01 c11
    let a' : B := ((q : k) ^ 2)⁻¹ • (v 1 1 - (1 - (q : k) ^ 2) • v 0 0)
    let b' : B := -(((q : k) ^ 2)⁻¹ • v 0 1)
    have ha : M 0 0 = δ * a' := by
      simp only [a', mul_smul_comm, mul_sub, ← c00, ← c11]
      match_scalars <;> field_simp <;> ring
    have hb : M 0 1 = δ * b' := by
      simp only [b', mul_neg, mul_smul_comm, ← c01]
      match_scalars <;> field_simp
    rw [ha, hb, mul_assoc, mul_assoc, ← mul_add] at e1
    refine isUnit_iff_exists.2 ⟨_, e1, ?_⟩
    have hca : Commute δ a' := ((hu 1 1).sub_right ((hu 0 0).smul_right _)).smul_right _
    have hcb : Commute δ b' := ((hu 0 1).smul_right _).neg_right
    exact ((hca.mul_right (hu 0 0)).add_right (hcb.mul_right (hu 1 0))).eq.symm.trans e1
  · rintro ⟨w, hw⟩
    have hs : scalar (Fin 2) δ * scalar (Fin 2) (↑w⁻¹ : B) = 1 ∧
        scalar (Fin 2) (↑w⁻¹ : B) * scalar (Fin 2) δ = 1 := by
      simp only [← map_mul, ← hw, Units.mul_inv, Units.inv_mul, map_one, and_self]
    have h1 : A * (C * scalar (Fin 2) (↑w⁻¹ : B)) = 1 := by rw [← mul_assoc, hr, hs.1]
    have h2 : (scalar (Fin 2) (↑w⁻¹ : B) * C) * A = 1 := by rw [mul_assoc, hl, hs.2]
    exact isUnit_iff_exists.2 ⟨_, h1, by rwa [← left_inv_eq_right_inv h2 h1]⟩

/-- For a loop at a plane the matrix `A` is invertible exactly when
`a₀₀ a₁₁ - q² a₀₁ a₁₀` is, and likewise `D`. -/
theorem isUnit_loop_iff_det (A D : Matrix (Fin 2) (Fin 2) B)
    (h : ∀ a b, LoopRelation q A D a b → a = b) :
    (IsUnit A ↔ IsUnit (reflectionDet q A)) ∧ (IsUnit D ↔ IsUnit (reflectionDet q D)) :=
  have h' := (QuiverFrobenius.loopRelation_forall q A D).1 h
  ⟨isUnit_iff_reflectionDet q h'.aa, isUnit_iff_reflectionDet q h'.dd⟩

/-- For an arrow out of a plane the factor `g = 1 + (q - q⁻¹) X D` is invertible exactly when
`g₁₁ g₀₀ - q⁻² g₁₀ g₀₁` is. -/
theorem isUnit_momentFactor_iff_det {M : ℕ} (X : Matrix (Fin 2) (Fin M) B)
    (D : Matrix (Fin M) (Fin 2) B) (h : ∀ a b, EdgeRelation q X D a b → a = b) :
    let g : Matrix (Fin 2) (Fin 2) B := 1 + ((q : k) - ↑q⁻¹) • (X * D)
    IsUnit g ↔ IsUnit (g 1 1 * g 0 0 - (↑q⁻¹ : k) ^ 2 • (g 1 0 * g 0 1)) := by
  intro g
  let e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Fin.revPerm.prodCongr Fin.revPerm
  have hg := ((QuiverFrobenius.edgeRelation_forall q X D).1 h).momentFactor_reflection
  have hr : (QuiverFrobenius.rMat q⁻¹ 2 : Matrix _ _ B).submatrix e e =
      QuiverFrobenius.rMat21 q⁻¹ 2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [e, QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix]
  have hr' : (QuiverFrobenius.rMat21 q⁻¹ 2 : Matrix _ _ B).submatrix e e =
      QuiverFrobenius.rMat q⁻¹ 2 := by
    rw [← hr]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [e]
  have hg' := congrArg (fun T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) B => T.submatrix e e) hg
  simp only [← Matrix.submatrix_mul_equiv _ _ _ e _, hr, hr'] at hg'
  have h1 : (QuiverFrobenius.legOne g 2).submatrix e e =
      QuiverFrobenius.legOne (g.submatrix Fin.rev Fin.rev) 2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [e, Matrix.one_apply]
  have h2 : (QuiverFrobenius.legTwo 2 g).submatrix e e =
      QuiverFrobenius.legTwo 2 (g.submatrix Fin.rev Fin.rev) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [e, Matrix.one_apply]
  rw [h1, h2] at hg'
  have key := isUnit_iff_reflectionDet q⁻¹ (A := g.submatrix Fin.rev Fin.rev) hg'
  have hu : IsUnit (g.submatrix Fin.rev Fin.rev) ↔ IsUnit g :=
    isUnit_map_iff (Matrix.reindexAlgEquiv ℕ B Fin.revPerm) g
  rw [← hu, key]
  rfl

/-- A homomorphism out of `D_q(Mat(Q, d))` of a loop at a plane extends to `D_q(Mat(Q, d))°`
exactly when it carries the quantum determinants of `A` and of `D` to units: inverting the
matrices of the loop is inverting their quantum determinants. -/
theorem localized_loop_extends_iff (φ : QuantumQuiverAlgebra q oneLoop (fun _ => 2) →ₐ[k] B) :
    let A : Matrix (Fin 2) (Fin 2) B :=
      (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0)).map φ
    let D : Matrix (Fin 2) (Fin 2) B :=
      (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inr 0)).map φ
    (∃ ψ : LocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 2) →ₐ[k] B,
        ∀ x i j, ψ (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) x i j) =
          φ (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) x i j)) ↔
      IsUnit (reflectionDet q A) ∧ IsUnit (reflectionDet q D) := by
  intro A D
  let G : oneLoop.MatrixFamily (fun _ => 2) B :=
    fun x => (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) x).map φ
  have hq : ∀ a b, QuiverRelation q G a b → a = b := fun a b h => by
    obtain ⟨a', b', H, rfl, rfl⟩ := (quiverRelation_map q φ
      (Q := oneLoop) (d := fun _ => 2) (QuantumQuiverAlgebra.gen q oneLoop fun _ => 2) a b).1 h
    rw [gen_relation q a' b' H]
  have hdet := isUnit_loop_iff_det q A D fun a b h => hq a b (Or.inl ⟨0, rfl, h⟩)
  have hs : ∀ e, sourceFactor ((q : k) - ↑q⁻¹) G e = A := fun e => by
    obtain rfl : e = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ e 0
    exact dif_pos rfl
  have ht : ∀ e, targetFactor ((q : k) - ↑q⁻¹) G e = D := fun e => by
    obtain rfl : e = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ e 0
    exact dif_pos rfl
  rw [← hdet.1, ← hdet.2]
  constructor
  · rintro ⟨ψ, hψ⟩
    have hG : (fun x => (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) x).map ψ) = G :=
      funext fun x => Matrix.ext fun i j => hψ x i j
    have h := factors_isUnit q (Q := oneLoop) (d := fun _ => 2) 0
    have h1 := h.1.map ψ.mapMatrix
    have h2 := h.2.map ψ.mapMatrix
    rw [AlgHom.mapMatrix_apply] at h1 h2
    rw [sourceFactor_map, hG, hs] at h1
    rw [targetFactor_map, hG, ht] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    obtain ⟨ψ, hψ⟩ := exists_localized_hom q G
      (fun _ => (↑u⁻¹ : Matrix (Fin 2) (Fin 2) B)) (fun _ => (↑w⁻¹ : Matrix (Fin 2) (Fin 2) B))
      fun a b h => by
        rcases h with h | ⟨e, h⟩
        · exact hq a b h
        · rw [hs e, ht e, ← hu, ← hw] at h
          simp only [Units.mul_inv, Units.inv_mul] at h
          rcases h with h | h | h | h <;> obtain ⟨i, j, rfl, rfl⟩ := h <;> rfl
    exact ⟨ψ, fun x i j => hψ x i j⟩

end Det
section Coordinates
variable {k : Type*} [Field k] (q : kˣ)

/-- The dimensions of an arrow from a plane to a line. -/
abbrev planeLine : Fin 2 → ℕ := ![2, 1]

/-- Lemma 5.7 at the generators of an arrow from a plane to a line: `x₁ x₀ = q x₀ x₁`,
`∂₀ ∂₁ = q ∂₁ ∂₀`, `∂₁ x₀ = q x₀ ∂₁`, and the two sums
`∂₀ x₀ = q² x₀ ∂₀ + q`, `∂₁ x₁ = q² x₁ ∂₁ + (q² - 1) ∂₀ x₀ + q`. -/
theorem planeLine_gen :
    let X : Matrix (Fin 2) (Fin 1) (QuantumQuiverAlgebra q oneArrow planeLine) :=
      QuantumQuiverAlgebra.gen q oneArrow planeLine (.inl 0)
    let D : Matrix (Fin 1) (Fin 2) (QuantumQuiverAlgebra q oneArrow planeLine) :=
      QuantumQuiverAlgebra.gen q oneArrow planeLine (.inr 0)
    X 1 0 * X 0 0 = (q : k) • (X 0 0 * X 1 0) ∧
      D 0 0 * D 0 1 = (q : k) • (D 0 1 * D 0 0) ∧
      D 0 1 * X 0 0 = (q : k) • (X 0 0 * D 0 1) ∧
      D 0 0 * X 0 0 = (q : k) ^ 2 • (X 0 0 * D 0 0) + (q : k) • 1 ∧
      D 0 1 * X 1 0 = (q : k) ^ 2 • (X 1 0 * D 0 1) + ((q : k) ^ 2 - 1) • (D 0 0 * X 0 0) +
        (q : k) • 1 := by
  intro X D
  have h : ∀ a b, EdgeRelation q X D a b → a = b := fun a b h =>
    gen_relation q a b (Or.inr (Or.inl ⟨0, by decide, h⟩))
  have q0 : (q : k) ≠ 0 := q.ne_zero
  have h1 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 0), rfl, rfl⟩))
  have h2 := h _ _ (Or.inr (Or.inr ⟨(1, 0), (0, 1), rfl, rfl⟩))
  have h3 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 1), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one] at h1 h2 h3
  refine ⟨(edge_two_one q X D h).1, (edge_two_one q X D h).2.symm, h3, ?_, ?_⟩
  · have e := congrArg ((q : k) • ·) h1
    simp only [smul_add, smul_smul, mul_inv_cancel₀ q0, one_smul] at e
    simpa [pow_two] using e
  · have e := congrArg ((q : k) • ·) h2
    simp only [smul_add, smul_smul, mul_inv_cancel₀ q0, one_smul, mul_sub] at e
    rw [← pow_two] at e
    have n : ((q : k) ^ 2 - 1) • (D 0 0 * X 0 0) = -((1 - (q : k) ^ 2) • (D 0 0 * X 0 0)) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_smul, sub_add_sub_cancel, sub_self, zero_smul])
    rw [n, ← sub_eq_iff_eq_add'.2 e.symm]
    abel

/-- The same at the generators of the localised algebra, for `2 × 2` matrices: the off-diagonal
term `x₁₀ x₀₁ - x₀₁ x₁₀ = (q - q⁻¹) x₀₀ x₁₁`. -/
theorem localized_square_gen :
    let X : Matrix (Fin 2) (Fin 2) (LocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 2)) :=
      LocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 2) (.inl 0)
    X 1 0 * X 0 1 = X 0 1 * X 1 0 + ((q : k) - ↑q⁻¹) • (X 0 0 * X 1 1) ∧
      X 1 0 * X 0 0 = (q : k) • (X 0 0 * X 1 0) := by
  intro X
  let D : Matrix (Fin 2) (Fin 2) (LocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 2)) :=
    LocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 2) (.inr 0)
  have h : ∀ a b, EdgeRelation q X D a b → a = b := fun a b h =>
    localized_gen_relation q a b (Or.inr (Or.inl ⟨0, by decide, h⟩))
  refine ⟨edge_two_two q X D h, ?_⟩
  have q0 : (q : k) ≠ 0 := q.ne_zero
  have h1 := h _ _ (Or.inl ⟨(0, 1), (0, 0), rfl, rfl⟩)
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one] at h1
  exact h1

/-- Two arrows out of one plane are exchanged with the off-diagonal term of `R`:
`y₀₀ x₁₀ + (q - q⁻¹) y₁₀ x₀₀ = x₁₀ y₀₀`, and `y₁₀ x₀₀ = x₀₀ y₁₀`. -/
theorem fork_gen :
    let Q : SourceTargetQuiver := ⟨Fin 3, Fin 2, fun _ => 0, ![1, 2]⟩
    let X : Matrix (Fin 2) (Fin 2) (QuantumQuiverAlgebra q Q (fun _ => 2)) :=
      QuantumQuiverAlgebra.gen q Q (fun _ => 2) (.inl 0)
    let Y : Matrix (Fin 2) (Fin 2) (QuantumQuiverAlgebra q Q (fun _ => 2)) :=
      QuantumQuiverAlgebra.gen q Q (fun _ => 2) (.inl 1)
    Y 0 0 * X 1 0 + ((q : k) - (q : k)⁻¹) • (Y 1 0 * X 0 0) = X 1 0 * Y 0 0 ∧
      Y 1 0 * X 0 0 = X 0 0 * Y 1 0 := by
  intro Q X Y
  have h : ∀ a b, BraidRelation q (fun _ : Fin 3 => 2) (r := 0) (c := 1) (r' := 0) (c' := 2)
      X Y a b → a = b := fun a b h =>
    gen_relation q a b (Or.inr (Or.inr ⟨.inl 0, .inl 1, by decide, h⟩))
  have h1 := h _ _ ⟨((0 : Fin 2), (1 : Fin 2)), ((0 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
  have h2 := h _ _ ⟨((1 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
  simp [vertexRMatrix, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, Matrix.one_apply] at h1 h2
  exact ⟨(add_comm _ _).trans h2, h1⟩

/-- For one arrow and `q` of odd order `ℓ > 1` the `ℓ`-th powers of all generators are central,
though the generators are not: those of `D_q(1 → 1)` at `q = i` do not commute. -/
theorem powerSubalgebra_le_center {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : k) ℓ) (d : Fin 2 → ℕ) :
    QuantumQuiverAlgebra.powerSubalgebra q oneArrow d ℓ ≤
        Subalgebra.center k (QuantumQuiverAlgebra q oneArrow d) ∧
      ¬ QuantumQuiverAlgebra.powerSubalgebra (Units.mk0 Complex.I Complex.I_ne_zero) oneArrow
          (fun _ => 1) 1 ≤
        Subalgebra.center ℂ (QuantumQuiverAlgebra (Units.mk0 Complex.I Complex.I_ne_zero) oneArrow
          (fun _ => 1)) := by
  constructor
  · refine Algebra.adjoin_le ?_
    rintro z ⟨x, i, j, rfl⟩
    exact QuiverFrobenius.commute_quiverGen_pow hℓ h1 hq x (fun e => by decide +revert) i j
  · intro hle
    obtain ⟨ψ, hψ⟩ := exists_localized_rep
    obtain ⟨φ, hφ⟩ := exists_hom (Units.mk0 Complex.I Complex.I_ne_zero)
      (LocalizedQuantumQuiverAlgebra.gen (Units.mk0 Complex.I Complex.I_ne_zero) oneArrow
        fun _ => 1) (localized_gen_relation _)
    apply hψ
    rw [← hφ, ← hφ, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg (ψ ∘ φ) (Subalgebra.mem_center_iff.1 (hle (Algebra.subset_adjoin
      ⟨.inr 0, 0, 0, (pow_one _).symm⟩)) _)

end Coordinates


section Edge

open Finset QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {e : Q.I₁} (he : Q.s e ≠ Q.t e)
include he

/-- Lemma 5.7 for any arrow between different vertices: `x` is the matrix of the arrow, with rows
at its source, and `y` that of the reversed arrow. -/
theorem coordinate_relations :
    let x := QuantumQuiverAlgebra.gen q Q d (.inl e)
    let y := QuantumQuiverAlgebra.gen q Q d (.inr e)
    (∀ i j, j < i → ∀ m n, x i m * x j n = (if m = n then (q : k) else 1) • (x j n * x i m) +
      (if m < n then (q : k) - ↑q⁻¹ else 0) • (x j m * x i n)) ∧
    (∀ i m n, n < m → x i m * x i n = (↑q⁻¹ : k) • (x i n * x i m)) ∧
    (∀ i j, j < i → ∀ m n, y i m * y j n = (if m = n then (q : k) else 1) • (y j n * y i m) +
      (if m < n then (q : k) - ↑q⁻¹ else 0) • (y j m * y i n)) ∧
    (∀ i m n, n < m → y i m * y i n = (↑q⁻¹ : k) • (y i n * y i m)) ∧
    ∀ (i n : Fin (d (Q.t e))) (j m : Fin (d (Q.s e))), y i m * x j n =
      ((if i = n then (q : k) else 1) * if j = m then (q : k) else 1) • (x j n * y i m) +
      (if i = n then (if j = m then (q : k) else 1) * ((q : k) - ↑q⁻¹) else 0) •
          ∑ p ∈ Ioi i, x j p * y p m +
      (if j = m then (q : k) ^ 2 - 1 else 0) • ∑ p ∈ Iio j, y i p * x p n +
      (if i = n ∧ j = m then (q : k) else 0) • 1 := by
  intro x y
  have h := (isQuiverFamily_gen (q := q) (Q := Q) (d := d)).edge e he
  exact ⟨fun i j hij m n => exch_exchange h.xx hij m n,
    fun i m n hnm => exchange_symm (exch_same_row h.xx i hnm),
    fun i j hij m n => exch_exchange h.dd hij m n,
    fun i m n hnm => exchange_symm (exch_same_row h.dd i hnm), h.dx_exchange⟩

/-- Lemma 5.17 within one matrix: a power of an entry against an entry of an earlier row, and two
powers in one row. -/
theorem coordinate_powers :
    let x := QuantumQuiverAlgebra.gen q Q d (.inl e)
    let y := QuantumQuiverAlgebra.gen q Q d (.inr e)
    let t : ℕ → k := fun r => (q : k) ^ (2 * r + 1) - ↑q⁻¹
    (∀ i j, j < i → ∀ m n r, x i m * x j n ^ (r + 1) =
      (if m = n then (q : k) ^ (r + 1) else 1) • (x j n ^ (r + 1) * x i m) +
        (if m < n then t r else 0) • (x j n ^ r * (x j m * x i n))) ∧
    (∀ i j, j < i → ∀ m n r, x i m ^ (r + 1) * x j n =
      (if m = n then (q : k) ^ (r + 1) else 1) • (x j n * x i m ^ (r + 1)) +
        (if m < n then t r else 0) • (x j m * x i n * x i m ^ r)) ∧
    (∀ i m n, n < m → ∀ r s, x i m ^ r * x i n ^ s =
      (↑q⁻¹ : k) ^ (r * s) • (x i n ^ s * x i m ^ r)) ∧
    (∀ i j, j < i → ∀ m n r, y i m * y j n ^ (r + 1) =
      (if m = n then (q : k) ^ (r + 1) else 1) • (y j n ^ (r + 1) * y i m) +
        (if m < n then t r else 0) • (y j n ^ r * (y j m * y i n))) ∧
    (∀ i j, j < i → ∀ m n r, y i m ^ (r + 1) * y j n =
      (if m = n then (q : k) ^ (r + 1) else 1) • (y j n * y i m ^ (r + 1)) +
        (if m < n then t r else 0) • (y j m * y i n * y i m ^ r)) ∧
    ∀ i m n, n < m → ∀ r s, y i m ^ r * y i n ^ s =
      (↑q⁻¹ : k) ^ (r * s) • (y i n ^ s * y i m ^ r) := by
  intro x y t
  have h := (isQuiverFamily_gen (q := q) (Q := Q) (d := d)).edge e he
  exact ⟨fun i j hij m n r => exch_mul_pow h.xx hij m n r,
    fun i j hij m n r => exch_pow_mul h.xx hij m n r,
    fun i m n hnm r s => exch_pow_pow h.xx i hnm r s,
    fun i j hij m n r => exch_mul_pow h.dd hij m n r,
    fun i j hij m n r => exch_pow_mul h.dd hij m n r,
    fun i m n hnm r s => exch_pow_pow h.dd i hnm r s⟩

/-- Lemma 5.17 for an entry of `y` against a power of one of `x`: the four cases of equal and
different indices. -/
theorem mixed_powers :
    let x := QuantumQuiverAlgebra.gen q Q d (.inl e)
    let y := QuantumQuiverAlgebra.gen q Q d (.inr e)
    (∀ i n, i ≠ n → ∀ j m, j ≠ m → ∀ r, y i m * x j n ^ r = x j n ^ r * y i m) ∧
    (∀ i j m, j ≠ m → ∀ r, y i m * x j i ^ r = (q : k) ^ r • (x j i ^ r * y i m) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • ∑ p ∈ Ioi i, x j i ^ (r - 1) * (x j p * y p m)) ∧
    (∀ i n, i ≠ n → ∀ j r, y i j * x j n ^ r = (q : k) ^ r • (x j n ^ r * y i j) +
      ((q : k) * ((q : k) ^ r - (↑q⁻¹ : k) ^ r)) •
        ∑ p ∈ Iio j, x j n ^ (r - 1) * (y i p * x p n)) ∧
    ∀ i j r, y i j * x j i ^ r = (q : k) ^ (2 * r) • (x j i ^ r * y i j) +
      ((q : k) ^ (2 * r) - 1) • ∑ p ∈ Ioi i, x j i ^ (r - 1) * (x j p * y p j) +
      ((q : k) ^ (2 * r) - 1) • ∑ p' ∈ Iio j, x j i ^ (r - 1) * (y i p' * x p' i) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • x j i ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) •
        ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, x j i ^ (r - 2) * (x j p * y p p' * x p' i) := by
  intro x y
  have h := (isQuiverFamily_gen (q := q) (Q := Q) (d := d)).edge e he
  exact ⟨fun i n hin j m hjm r =>
      ((h.commute_entries hjm hin.symm).symm.pow_right r).eq,
    fun i j m hjm r => h.d_mul_pow_x_row i hjm r, fun i n hin j r => h.d_mul_pow_x_col hin j r,
    h.d_mul_pow_x_both⟩

/-- Lemma 5.17 for a power of an entry of `y` against an entry of `x`. -/
theorem mixed_powers_left :
    let x := QuantumQuiverAlgebra.gen q Q d (.inl e)
    let y := QuantumQuiverAlgebra.gen q Q d (.inr e)
    (∀ i n, i ≠ n → ∀ j m, j ≠ m → ∀ r, y i m ^ r * x j n = x j n * y i m ^ r) ∧
    (∀ i j m, j ≠ m → ∀ r, y i m ^ r * x j i = (q : k) ^ r • (x j i * y i m ^ r) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • ∑ p ∈ Ioi i, x j p * y p m * y i m ^ (r - 1)) ∧
    (∀ i n, i ≠ n → ∀ j r, y i j ^ r * x j n = (q : k) ^ r • (x j n * y i j ^ r) +
      ((q : k) * ((q : k) ^ r - (↑q⁻¹ : k) ^ r)) •
        ∑ p ∈ Iio j, y i p * x p n * y i j ^ (r - 1)) ∧
    ∀ i j r, y i j ^ r * x j i = (q : k) ^ (2 * r) • (x j i * y i j ^ r) +
      ((q : k) ^ (2 * r) - 1) • ∑ p ∈ Ioi i, x j p * y p j * y i j ^ (r - 1) +
      ((q : k) ^ (2 * r) - 1) • ∑ p' ∈ Iio j, y i p' * x p' i * y i j ^ (r - 1) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • y i j ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) •
        ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, y i p' * x p' p * y p j * y i j ^ (r - 2) := by
  intro x y
  have h := (isQuiverFamily_gen (q := q) (Q := Q) (d := d)).edge e he
  exact ⟨fun i n hin j m hjm r =>
      ((h.commute_entries hjm hin.symm).symm.pow_left r).eq,
    fun i j m hjm r => h.d_pow_mul_x_row i hjm r, fun i n hin j r => h.d_pow_mul_x_col hin j r,
    h.d_pow_mul_x_both⟩

end Edge

section Structure

open QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ)

/-- The monomials `x ^ a * y ^ b` are a basis of `D_q(1 → 1)`. -/
theorem line_basis :
    let x := QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let y := QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0
    LinearIndependent k (fun p : ℕ × ℕ => x ^ p.1 * y ^ p.2) ∧
      Submodule.span k (Set.range fun p : ℕ × ℕ => x ^ p.1 * y ^ p.2) = ⊤ :=
  ⟨linearIndependent_lineMonomial q, span_lineMonomial q⟩

/-- **Without loops the `ℓ`-th powers of all generators are algebraically independent** when `q`
has odd order `ℓ > 1`. -/
theorem exists_injective_powers {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver) [DecidableEq Q.I₀]
    [LinearOrder Q.I₁] [Finite Q.I₁] (hne : ∀ e, Q.s e ≠ Q.t e) (d : Q.I₀ → ℕ) :
    ∃ φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d,
      Function.Injective φ ∧ ∀ x i j,
        φ (.X ⟨x, (i, j)⟩) = LocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ := by
  obtain ⟨ψ, hψ⟩ := exists_frobeniusHom hℓ h1 hq (isLoopCentral_reflectionCoeff (Q := Q) (d := d)
    hq hℓ h1)
  have hinj := injective_frobeniusHom hℓ h1 hq
    (fun Q _ _ d => isLoopCentral_reflectionCoeff hq hℓ h1)
    (injective_single hℓ h1 hq (powersIndependent_oneArrow hℓ h1 hq)) Q d ψ hψ
  have hc : ((q : ℂ) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero _ fun e => by
    refine (pow_two_ne_one hℓ h1 hq).1 ?_
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 e]
    exact q.mul_inv
  set c := ((q : ℂ) - ↑q⁻¹) ^ ℓ with hcdef
  have hs : (scaleArrows Q d c).comp (scaleArrows Q d c⁻¹) = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun z => by
      obtain ⟨e | e, p⟩ := z <;> simp [scaleArrows, smul_smul, hc]
  refine ⟨ψ.comp (scaleArrows Q d c⁻¹), hinj.comp
    (Function.LeftInverse.injective (g := scaleArrows Q d c) fun z => DFunLike.congr_fun hs z), fun x i j => ?_⟩
  rcases x with e | e
  · simp only [AlgHom.comp_apply, scaleArrows, MvPolynomial.aeval_X, Sum.elim_inl, map_smul]
    rw [hψ]
    simp only [frobMatrix, dif_neg (hne e)]
    exact inv_smul_smul₀ hc _
  · simp only [AlgHom.comp_apply, scaleArrows, MvPolynomial.aeval_X, Sum.elim_inr, one_smul]
    rw [hψ]
    simp only [frobMatrix, dif_neg (hne e)]
    rfl

variable {Q : SourceTargetQuiver} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} [Fintype Q.I₁]

/-- Two orders of the arrows give algebras with isomorphic localisations, compatibly with the
quantum moment maps; so `D_q(Mat(Q, d))` of either maps to both. -/
theorem order_independent (o o' : LinearOrder Q.I₁) :
    ∃ (φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o ≃ₐ[k]
          @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o')
      (f : @QuantumQuiverAlgebra k _ q Q d _ o →ₐ[k]
          @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o'),
      (∀ v, (@DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o _ v).map φ.toAlgHom =
        @DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o' _ v) ∧
      ∀ x i j, f (@QuantumQuiverAlgebra.gen k _ q Q d _ o x i j) =
        φ (@DetLocalizedQuantumQuiverAlgebra.gen k _ q Q d _ o x i j) := by
  obtain ⟨φ, hφ⟩ := exists_orderEquiv (q := q) (d := d) o o'
  let _ := o
  exact ⟨φ, φ.toAlgHom.comp (quiverLift _ DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen), hφ,
    fun x i j => congrArg φ (quiverLift_gen _ _ x i j)⟩

/-- Two orientations of the arrows give algebras with isomorphic localisations, compatibly with
the quantum moment maps. -/
theorem orientation_independent [LinearOrder Q.I₁] (s' t' : Q.I₁ → Q.I₀)
    (h : ∀ e, (s' e = Q.s e ∧ t' e = Q.t e) ∨ (s' e = Q.t e ∧ t' e = Q.s e)) :
    ∃ (φ : DetLocalizedQuantumQuiverAlgebra q (reoriented Q s' t') d ≃ₐ[k]
          DetLocalizedQuantumQuiverAlgebra q Q d)
      (f : QuantumQuiverAlgebra q (reoriented Q s' t') d →ₐ[k]
          DetLocalizedQuantumQuiverAlgebra q Q d),
      (∀ v, (DetLocalizedQuantumQuiverAlgebra.momentMap q (reoriented Q s' t') d v).map
          φ.toAlgHom = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) ∧
      ∀ x i j, f (QuantumQuiverAlgebra.gen q (reoriented Q s' t') d x i j) =
        φ (DetLocalizedQuantumQuiverAlgebra.gen q (reoriented Q s' t') d x i j) := by
  obtain ⟨φ, hφ⟩ := exists_orientationEquiv (q := q) (d := d) (hor := h)
  exact ⟨φ, φ.toAlgHom.comp (quiverLift _ DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen), hφ,
    fun x i j => congrArg φ (quiverLift_gen _ _ x i j)⟩

end Structure

end QuantumGroup.QuantumQuiverSanity

end
