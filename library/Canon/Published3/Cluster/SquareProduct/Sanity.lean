/-
Tests for the square product of quivers.
-/
import Canon.Cluster.ExceptionalQuiver
import Canon.Cluster.MutationFinite
import Canon.Published3.Cluster.SquareProduct
import Mathlib.Tactic

/-!
# Tests for the square product

* The square of an arrow `i → j` of the first factor and an arrow `a → b` of the second is an
  oriented cycle, and there are no other arrows than those parallel to a factor.
* Exchanging the factors reverses all arrows.
* The products of Dynkin quivers have the cluster types found by Fomin, Shapiro and Thurston:
  `A₂ □ D₄` and `A₃ □ A₃` are mutation equivalent to quivers of the extended affine types
  `E₆^(1,1)` and `E₇^(1,1)`, and `A₂ □ A₃` to a quiver of type `E₆`.
-/

namespace Published3.Cluster

namespace SquareProductSanity

open _root_.Cluster (ExceptionalType IsExceptionalQuiver matrixMutation mutationClass)

section General

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {B : Matrix V V ℤ} {C : Matrix W W ℤ}

/-- The square product of two quivers is a quiver: its matrix is skew-symmetric. -/
theorem squareProduct_skew (hB : ∀ i j, B j i = -B i j) (hC : ∀ a b, C b a = -C a b)
    (p r : V × W) : squareProduct B C r p = -squareProduct B C p r := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := r
  simp only [squareProduct, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, hC a b]
    split_ifs <;> simp
  · by_cases hab : a = b
    · subst hab
      simp only [if_neg hij, if_neg (Ne.symm hij), if_true, hB i j]
      split_ifs <;> simp
    · simp [hij, hab, Ne.symm hij, Ne.symm hab]

/-- Two vertices that differ in both coordinates are not joined. -/
theorem squareProduct_diagonal {i j : V} {a b : W} (hij : i ≠ j) (hab : a ≠ b) :
    squareProduct B C (i, a) (j, b) = 0 := by
  simp [squareProduct, hij, hab]

/-- An arrow `i → j` of an alternating quiver and an arrow `a → b` of another one give an oriented
square `(i, a) → (i, b) → (j, b) → (j, a) → (i, a)` with the same numbers of arrows. -/
theorem squareProduct_square (hB : ∀ i j, B j i = -B i j) (hC : ∀ a b, C b a = -C a b)
    (hB' : ∀ i, (∀ j, 0 ≤ B i j) ∨ ∀ j, B i j ≤ 0) (hC' : ∀ a, (∀ b, 0 ≤ C a b) ∨ ∀ b, C a b ≤ 0)
    {i j : V} {a b : W} (hij : 0 < B i j) (hab : 0 < C a b) :
    squareProduct B C (i, a) (i, b) = C a b ∧ squareProduct B C (i, b) (j, b) = B i j ∧
      squareProduct B C (j, b) (j, a) = C a b ∧ squareProduct B C (j, a) (i, a) = B i j := by
  have hne : i ≠ j := by
    rintro rfl
    have := hB i i
    omega
  have h1 : ¬ ∀ k, B i k ≤ 0 := fun h => (h j).not_gt hij
  have h2 : ¬ ∀ c, 0 ≤ C b c := fun h => by
    have := h a
    have := hC a b
    omega
  have h3 : ∀ k, B j k ≤ 0 := (hB' j).resolve_left fun h => by
    have := h i
    have := hB i j
    omega
  have h4 : ∀ c, 0 ≤ C a c := (hC' a).resolve_right fun h => (h b).not_gt hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [squareProduct, h1]
  · simp [squareProduct, hne, h2]
  · simp [squareProduct, h3, hC a b]
  · simp [squareProduct, hne.symm, h4, hB i j]

/-- Exchanging the factors reverses all arrows, if every vertex of the two quivers has an arrow. -/
theorem squareProduct_swap (hB : ∀ i j, B j i = -B i j) (hC : ∀ a b, C b a = -C a b)
    (hB' : ∀ i, (∀ j, 0 ≤ B i j) ∨ ∀ j, B i j ≤ 0) (hC' : ∀ a, (∀ b, 0 ≤ C a b) ∨ ∀ b, C a b ≤ 0)
    (hB₀ : ∀ i, ∃ j, B i j ≠ 0) (hC₀ : ∀ a, ∃ b, C a b ≠ 0) (p r : V × W) :
    squareProduct C B p.swap r.swap = -squareProduct B C p r := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := r
  have h1 : B i i = 0 := by have := hB i i; omega
  have h2 : C a a = 0 := by have := hC a a; omega
  simp only [squareProduct, Matrix.of_apply, Prod.swap_prod_mk]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      simp [h1, h2]
    · obtain ⟨k, hk⟩ := hB₀ i
      by_cases hi : ∀ k, B i k ≤ 0
      · have hi' : ¬ ∀ k, 0 ≤ B i k := fun h => hk (le_antisymm (hi k) (h k))
        simp only [if_neg hab, if_true, if_pos hi, if_neg hi', neg_neg]
      · simp only [if_neg hab, if_true, if_neg hi, if_pos ((hB' i).resolve_right hi)]
  · by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc⟩ := hC₀ a
      by_cases ha : ∀ c, 0 ≤ C a c
      · have ha' : ¬ ∀ c, C a c ≤ 0 := fun h => hc (le_antisymm (h c) (ha c))
        simp only [if_neg hij, if_true, if_pos ha, if_neg ha', neg_neg]
      · simp only [if_neg hij, if_true, if_neg ha, if_pos ((hC' a).resolve_left ha)]
    · simp [hij, hab]

end General

section Dynkin

/-- The alternating quiver `0 → 1 ← 2 → ⋯` of type `A n`. -/
def quiverA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (if (i : ℕ) % 2 = 0 then 1 else -1) else 0

/-- The quiver of type `D₄` with arrows from the centre `0` to the three other vertices. -/
def quiverD₄ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; -1, 0, 0, 0; -1, 0, 0, 0; -1, 0, 0, 0]

/-- The square product of two arrows is the oriented square. -/
theorem squareProduct_A₂_A₂ : ∀ p : (Fin 2 × Fin 2) × Fin 2 × Fin 2,
    squareProduct (quiverA 2) (quiverA 2) p.1 p.2 =
      if p ∈ [((0, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (0, 0))] then 1
      else if p.swap ∈ [((0, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (0, 0))]
      then -1 else 0 := by
  decide

/-- A quiver is mutation equivalent to one of an exceptional type if the mutations of a list lead
to an orientation of the diagram of the type in which all triangles are oriented. -/
theorem exists_isExceptionalQuiver {V : Type*} [DecidableEq V] (t : ExceptionalType) {n : ℕ}
    (hn : n = t.rank) (B : Matrix V V ℤ) (l : List V) (f : V → Fin n) (hf : Function.Bijective f)
    (h : ∀ p : V × V, l.foldl (matrixMutation id) B p.2 p.1 =
      -l.foldl (matrixMutation id) B p.1 p.2 ∧ |l.foldl (matrixMutation id) B p.1 p.2| =
        t.graph (Fin.cast hn (f p.1)) (Fin.cast hn (f p.2)))
    (h' : ∀ p : V × V × V, 0 < l.foldl (matrixMutation id) B p.1 p.2.1 →
      0 < l.foldl (matrixMutation id) B p.2.1 p.2.2 →
        ¬ 0 < l.foldl (matrixMutation id) B p.1 p.2.2) :
    ∃ X ∈ mutationClass B, IsExceptionalQuiver t X := by
  refine ⟨l.foldl (matrixMutation id) B, ?_, (Equiv.ofBijective f hf).trans (finCongr hn),
    fun i j => h (i, j), fun i j k => h' (i, j, k)⟩
  clear h h'
  induction l generalizing B with
  | nil => exact Relation.ReflTransGen.refl
  | cons k l ih => exact Relation.ReflTransGen.head ⟨k, rfl⟩ (ih (matrixMutation id B k))

/-- The product `A₂ □ D₄` is mutation equivalent to a quiver of extended affine type `E₆^(1,1)`. -/
theorem squareProduct_A₂_D₄ : ∃ X ∈ mutationClass (squareProduct (quiverA 2) quiverD₄),
    IsExceptionalQuiver .ellipticE₆ X :=
  exists_isExceptionalQuiver (n := 8) _ rfl _ [(0, 0), (0, 1), (0, 2), (0, 3)]
    (fun p => ![![0, 2, 4, 6], ![1, 3, 5, 7]] p.1 p.2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The product `A₂ □ A₃` is mutation equivalent to a quiver of type `E₆`. -/
theorem squareProduct_A₂_A₃ : ∃ X ∈ mutationClass (squareProduct (quiverA 2) (quiverA 3)),
    IsExceptionalQuiver .E₆ X :=
  exists_isExceptionalQuiver (n := 6) _ rfl _ [(0, 0), (0, 1), (0, 2), (0, 0)]
    (fun p => ![![1, 3, 2], ![4, 5, 0]] p.1 p.2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The product `A₃ □ A₃` is mutation equivalent to a quiver of extended affine type `E₇^(1,1)`. -/
theorem squareProduct_A₃_A₃ : ∃ X ∈ mutationClass (squareProduct (quiverA 3) (quiverA 3)),
    IsExceptionalQuiver .ellipticE₇ X :=
  exists_isExceptionalQuiver (n := 9) _ rfl _ [(1, 1), (0, 1), (1, 0), (0, 2), (1, 2), (0, 0)]
    (fun p => ![![4, 0, 7], ![6, 2, 3], ![8, 1, 5]] p.1 p.2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Dynkin

end SquareProductSanity

end Published3.Cluster
