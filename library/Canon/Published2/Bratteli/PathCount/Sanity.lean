/-
Tests for the numbers of ascending paths in a Bratteli diagram.
-/
import Canon.Lemmas.Links2.Bratteli.Dimension
import Canon.Published2.Bratteli.PathCount
import Canon.Subfactor.BratteliDiagram.Sanity
import Mathlib.Data.Nat.Choose.Basic

/-!
# Tests for path counts in a Bratteli diagram

The count as the number of paths; the dimensions of the algebras of a tower; Pascal's triangle,
with the binomial coefficients as path counts; the tower `ℂ ⊆ ℂ × M₂(ℂ)`; and double edges.
-/

namespace Published2.Bratteli.Sanity

open Module Subfactor

universe u

variable {ι : Type u} {V : ℕ → Set ι} {mult : ι → ι → ℕ}

/-- Value. Exactly one path leads to a vertex of level `0`. -/
theorem pathCount_zero {y : ι} (hy : y ∈ V 0) : pathCount V mult 0 y = 1 :=
  Set.indicator_of_mem hy _

/-- Value. No path leads to a point that is not a vertex of the level. -/
theorem pathCount_eq_zero {n : ℕ} {y : ι} (hy : y ∉ V n) : pathCount V mult n y = 0 :=
  pathCount_of_notMem mult hy

/-- Property. The paths to a vertex pass through the vertices of the level below. -/
theorem pathCount_succ {n : ℕ} {s : Finset ι} (hs : ↑s = V n) {y : ι} (hy : y ∈ V (n + 1)) :
    pathCount V mult (n + 1) y = ∑ x ∈ s, pathCount V mult n x * mult x y := by
  rw [pathCount, Set.indicator_of_mem hy]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [hs]
  by_contra h
  exact hx (by simp only [pathCount_eq_zero h, zero_mul])

/-- The ascending paths from level `0` to the vertex `y` of level `n`: a path to a vertex of level
`n + 1` is a path to a vertex `x` of level `n` followed by one of the edges from `x` to `y`. -/
def Ascent (V : ℕ → Set ι) (mult : ι → ι → ℕ) : (n : ℕ) → V n → Type u
  | 0, _ => PUnit
  | n + 1, y => Σ x : V n, Ascent V mult n x × Fin (mult x y)

/-- Property. If the levels are finite, the path count is the number of ascending paths. -/
theorem pathCount_eq_card (hV : ∀ n, (V n).Finite) (n : ℕ) (y : V n) :
    Finite (Ascent V mult n y) ∧ pathCount V mult n y = Nat.card (Ascent V mult n y) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (Finite PUnit),
      (pathCount_zero y.2).trans (Nat.card_unique (α := PUnit)).symm⟩
  | succ n ih =>
    have := (hV n).fintype
    have hfin : ∀ x, Finite (Ascent V mult n x) := fun x => (ih x).1
    refine ⟨inferInstanceAs (Finite (Σ x : V n, Ascent V mult n x × Fin (mult x y))), ?_⟩
    have h1 : Nat.card (Ascent V mult (n + 1) y) =
        ∑ x : V n, Nat.card (Ascent V mult n x × Fin (mult x y)) := Nat.card_sigma
    rw [h1, pathCount_succ (Set.coe_toFinset (V n)) y.2, ← Finset.sum_set_coe]
    exact Finset.sum_congr rfl fun x _ => by rw [Nat.card_prod, Nat.card_fin, (ih x).2]

/-! ### Towers of algebras -/

/-- Property. In a tower that starts with the scalars, the simple summands of each level are matrix
algebras whose sizes are the path counts of the vertices. -/
theorem exists_algEquiv_matrix {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B]
    {A : ℕ → Subalgebra ℂ B} (h : IsBratteliDiagram A V mult) (h0 : A 0 = ⊥) (n : ℕ) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (x : Fin k → ι),
      Nonempty (A n ≃ₐ[ℂ] Π i, Matrix (Fin (a i)) (Fin (a i)) ℂ) ∧ Function.Injective x ∧
        Set.range x = V n ∧ ∀ i, a i = pathCount V mult n (x i) :=
  exists_size_eq_pathCount h h0 n

/-- Property. In such a tower `dim (A n) = ∑ₓ (pathCount x) ^ 2`. -/
theorem finrank_tower {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B]
    {A : ℕ → Subalgebra ℂ B} (h : IsBratteliDiagram A V mult) (h0 : A 0 = ⊥) (n : ℕ) :
    finrank ℂ (A n) = ∑ᶠ x, pathCount V mult n x ^ 2 :=
  finrank_eq_finsum_sq h h0 n

/-- Example. The tower `ℂ ⊆ ℂ × M₂(ℂ)`, whose algebra on level `1` has dimension `1 + 4`. -/
theorem finsum_sq_tower :
    ∑ᶠ x, pathCount BratteliDiagramSanity.labels BratteliDiagramSanity.edges 1 x ^ 2 = 5 := by
  rw [← finrank_tower BratteliDiagramSanity.isBratteliDiagram_tower rfl]
  let e := Subalgebra.topEquiv (R := ℂ) (A := BratteliDiagramSanity.M)
  refine e.toLinearEquiv.finrank_eq.trans ?_
  simp [Module.finrank_matrix]

/-! ### Pascal's triangle -/

/-- The vertices of Pascal's triangle: level `n` has the vertices `0, …, n`. -/
def pascalLevel (n : ℕ) : Set ℕ :=
  {k | k ≤ n}

/-- The edges of Pascal's triangle: each `k` is joined to `k` and to `k + 1`. -/
def pascalEdge (k l : ℕ) : ℕ :=
  if l = k ∨ l = k + 1 then 1 else 0

/-- The vertices of a level as a finite set. -/
theorem coe_range_eq_pascalLevel (n : ℕ) : ↑(Finset.range (n + 1)) = pascalLevel n := by
  ext l
  simp [pascalLevel]

/-- Example. The path counts of Pascal's triangle are the binomial coefficients. -/
theorem pathCount_pascal (n k : ℕ) : pathCount pascalLevel pascalEdge n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact pathCount_zero (Nat.le_refl 0)
    · rw [pathCount_eq_zero (by simpa [pascalLevel] using hk.ne'), Nat.choose_eq_zero_of_lt hk]
  | succ n ih =>
    by_cases hk : k ∈ pascalLevel (n + 1)
    · have h1 : ∀ l, (if l ∈ Finset.range (n + 1) then n.choose l else 0) = n.choose l := by
        intro l
        split_ifs with h
        · rfl
        · exact (Nat.choose_eq_zero_of_lt (by simpa using h)).symm
      rw [pathCount_succ (coe_range_eq_pascalLevel n) hk]
      cases k with
      | zero =>
        have h2 : ∀ l, n.choose l * pascalEdge l 0 = if 0 = l then n.choose l else 0 := by
          intro l
          simp [pascalEdge]
        simp only [ih, h2]
        rw [Finset.sum_ite_eq, h1, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
        have h2 : ∀ l, n.choose l * pascalEdge l (k + 1) =
            (if k = l then n.choose l else 0) + if k + 1 = l then n.choose l else 0 := by
          intro l
          unfold pascalEdge
          split_ifs <;> omega
        simp only [ih, h2, Finset.sum_add_distrib, Finset.sum_ite_eq, h1, Nat.choose_succ_succ]
    · rw [pathCount_eq_zero hk, Nat.choose_eq_zero_of_lt (not_le.1 hk)]

/-! ### Double edges -/

/-- Example. In the diagram with one vertex on each level and two edges from each level to the next,
`2 ^ n` paths lead to level `n`, as for the tower of matrix algebras of sizes `2 ^ n`. -/
theorem pathCount_double (n : ℕ) :
    pathCount (fun _ => {()}) (fun _ _ => 2) n () = 2 ^ n := by
  induction n with
  | zero => exact pathCount_zero rfl
  | succ n ih =>
    rw [pathCount_succ (s := {()}) (by simp) rfl, Finset.sum_singleton, ih, pow_succ]

end Published2.Bratteli.Sanity
