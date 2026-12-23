import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The grid triangulation of the square and the maps it defines

The square is cut by an `n × n` grid and one diagonal of each cell into triangles. A function from
the vertices of the grid to a type of vertices `V` gives the piecewise linear map of the square to
the weights on `V`, linear on each triangle.

## Main definitions

* `Canon.PiTwo.cell`: the weights of the closed simplex on a finite set of vertices.
* `Canon.PiTwo.pushWeights`: weights pushed forward along a map of vertices.
* `Canon.PiTwo.gridCorner`: the corners of a triangle of the grid.
* `Canon.PiTwo.gridMap`: the piecewise linear map given by the values at the grid points.
-/

open Set unitInterval

namespace Canon.PiTwo

variable {V ι κ : Type*}

/-- The weights on `V` of the points of the closed simplex with vertices `s`. -/
def cell (s : Finset V) : Set (V → ℝ) :=
  {w | (∀ v, 0 ≤ w v) ∧ (∀ v ∉ s, w v = 0) ∧ ∑ v ∈ s, w v = 1}

/-- Weights pushed forward along a map of vertices. -/
def pushWeights [Fintype ι] [DecidableEq V] (g : ι → V) (x : ι → ℝ) : V → ℝ :=
  fun v ↦ ∑ i, if g i = v then x i else 0

variable [Fintype ι] [Fintype κ] [DecidableEq V]

/-- Pushing weights forward is continuous. -/
theorem continuous_pushWeights (g : ι → V) : Continuous (pushWeights g) :=
  continuous_pi fun v ↦ continuous_finsetSum _ fun i _ ↦ by
    split_ifs
    · exact continuous_apply i
    · exact continuous_const

/-- Pushed weights lie in the simplex on the image. -/
theorem pushWeights_mem_cell (g : ι → V) {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) :
    pushWeights g x ∈ cell (Finset.univ.image g) := by
  refine ⟨fun v ↦ Finset.sum_nonneg fun i _ ↦ ?_, fun v hv ↦ Finset.sum_eq_zero fun i _ ↦ ?_, ?_⟩
  · split_ifs
    · exact hx.1 i
    · exact le_rfl
  · exact if_neg fun h ↦ hv (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)
  · unfold pushWeights
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite_eq] using hx.2

/-- Pushing forward in two steps. -/
theorem pushWeights_pushWeights [DecidableEq ι] (g : ι → V) (e : κ → ι) (x : κ → ℝ) :
    pushWeights g (pushWeights e x) = pushWeights (g ∘ e) x := by
  funext v
  unfold pushWeights
  calc (∑ i, if g i = v then (∑ c, if e c = i then x c else 0) else 0)
      = ∑ i, ∑ c, if e c = i then (if g i = v then x c else 0) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ c, if g (e c) = v then x c else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ by simp

/-- The vertices of the `n × n` grid of the square. -/
abbrev GridVertex (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

/-- The triangles of the grid: a cell, and whether it is the one above the diagonal. -/
abbrev GridTriangle (n : ℕ) : Type := (Fin n × Fin n) × Bool

variable {n : ℕ}

/-- The corners of a triangle of the grid, anticlockwise. -/
def gridCorner (t : GridTriangle n) : Fin 3 → GridVertex n :=
  bif t.2 then ![(t.1.1.castSucc, t.1.2.castSucc), (t.1.1.succ, t.1.2.succ),
      (t.1.1.castSucc, t.1.2.succ)]
    else ![(t.1.1.castSucc, t.1.2.castSucc), (t.1.1.succ, t.1.2.castSucc),
      (t.1.1.succ, t.1.2.succ)]

/-- A vertex of the grid on the edge of the square. -/
def IsBorder (p : GridVertex n) : Prop :=
  p.1 = 0 ∨ p.1 = Fin.last n ∨ p.2 = 0 ∨ p.2 = Fin.last n

/-- The point of the square at a vertex of the grid. -/
noncomputable def gridPoint (p : GridVertex n) : Fin 2 → I :=
  fun c ↦ ⟨((![p.1, p.2] c : Fin (n + 1)) : ℕ) / (n : ℝ),
    by positivity,
    div_le_one_of_le₀ (Nat.cast_le.2 (Fin.is_le _)) (Nat.cast_nonneg _)⟩

/-- The piecewise linear function of the square which is `1` at one vertex of the grid and `0` at
the others. -/
noncomputable def gridWeight (p : GridVertex n) (y : Fin 2 → I) : ℝ :=
  max 0 (1 - max (max |n * (y 0 : ℝ) - (p.1 : ℕ)| |n * (y 1 : ℝ) - (p.2 : ℕ)|)
    |(n * (y 0 : ℝ) - (p.1 : ℕ)) - (n * (y 1 : ℝ) - (p.2 : ℕ))|)

/-- The piecewise linear map of the square to the weights on `V` with given values on the grid. -/
noncomputable def gridMap (g : GridVertex n → V) (y : Fin 2 → I) : V → ℝ :=
  pushWeights g fun p ↦ gridWeight p y

/-- The piecewise linear map of the square is continuous. -/
theorem continuous_gridMap (g : GridVertex n → V) : Continuous (gridMap g) :=
  (continuous_pushWeights g).comp (continuous_pi fun _ ↦ by unfold gridWeight; fun_prop)

/-- The horizontal position of a point inside a cell. -/
def cellX (t : GridTriangle n) (y : Fin 2 → I) : ℝ := n * (y 0 : ℝ) - (t.1.1 : ℕ)

/-- The vertical position of a point inside a cell. -/
def cellY (t : GridTriangle n) (y : Fin 2 → I) : ℝ := n * (y 1 : ℝ) - (t.1.2 : ℕ)

/-- The closed triangle of the grid. -/
def gridRegion (t : GridTriangle n) : Set (Fin 2 → I) :=
  {y | 0 ≤ cellX t y ∧ cellX t y ≤ 1 ∧ 0 ≤ cellY t y ∧ cellY t y ≤ 1 ∧
    bif t.2 then cellX t y ≤ cellY t y else cellY t y ≤ cellX t y}

/-- The barycentric coordinates in a triangle of the grid with horizontal position `a` and vertical
position `b`. -/
def triangleCoord (upper : Bool) (a b : ℝ) : Fin 3 → ℝ :=
  bif upper then ![1 - b, a, b - a] else ![1 - a, a - b, b]

/-- The triangles of the grid cover the square. -/
theorem exists_mem_gridRegion (hn : 0 < n) (y : Fin 2 → I) :
    ∃ t : GridTriangle n, y ∈ gridRegion t := by
  have key : ∀ c : Fin 2, ∃ i : Fin n, 0 ≤ n * (y c : ℝ) - (i : ℕ) ∧
      n * (y c : ℝ) - (i : ℕ) ≤ 1 := fun c ↦ by
    refine ⟨⟨min ⌊n * (y c : ℝ)⌋₊ (n - 1), by omega⟩, ?_, ?_⟩
    · have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (y c).2.1)
      have h₂ : ((min ⌊n * (y c : ℝ)⌋₊ (n - 1) : ℕ) : ℝ) ≤ (⌊n * (y c : ℝ)⌋₊ : ℕ) :=
        Nat.cast_le.2 (min_le_left _ _)
      simp only
      linarith
    · simp only
      rcases le_total ⌊n * (y c : ℝ)⌋₊ (n - 1) with h | h
      · rw [min_eq_left h]
        have := Nat.lt_floor_add_one (n * (y c : ℝ))
        linarith
      · rw [min_eq_right h, Nat.cast_sub hn, Nat.cast_one]
        nlinarith [(y c).2.2, show (0 : ℝ) < n from Nat.cast_pos.2 hn]
  obtain ⟨i, hi₀, hi₁⟩ := key 0
  obtain ⟨j, hj₀, hj₁⟩ := key 1
  rcases le_total (n * (y 1 : ℝ) - (j : ℕ)) (n * (y 0 : ℝ) - (i : ℕ)) with h | h
  · exact ⟨((i, j), false), hi₀, hi₁, hj₀, hj₁, h⟩
  · exact ⟨((i, j), true), hi₀, hi₁, hj₀, hj₁, h⟩

/-- The coordinates in a triangle lie in the standard simplex. -/
theorem triangleCoord_mem_stdSimplex {t : GridTriangle n} {y : Fin 2 → I} (hy : y ∈ gridRegion t) :
    triangleCoord t.2 (cellX t y) (cellY t y) ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hy
  refine ⟨fun c ↦ ?_, ?_⟩
  · cases ht : t.2 <;> rw [ht] at h₄ <;> simp only [cond_true, cond_false] at h₄ <;>
      fin_cases c <;> simp [triangleCoord] <;> linarith
  · cases t.2 <;> simp [triangleCoord, Fin.sum_univ_three]

/-- The values of the piecewise linear hat function at the offsets from the corners of a cell. -/
theorem hat_values {a b : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (h₂ : 0 ≤ b) (h₃ : b ≤ 1) :
    max 0 (1 - max (max |a| |b|) |a - b|) = 1 - max a b ∧
    max 0 (1 - max (max |a - 1| |b|) |a - 1 - b|) = max 0 (a - b) ∧
    max 0 (1 - max (max |a| |b - 1|) |a - (b - 1)|) = max 0 (b - a) ∧
    max 0 (1 - max (max |a - 1| |b - 1|) |a - 1 - (b - 1)|) = min a b := by
  rw [abs_of_nonneg h₀, abs_of_nonneg h₂, abs_of_nonpos (by linarith : a - 1 ≤ 0),
    abs_of_nonpos (by linarith : b - 1 ≤ 0), abs_of_nonpos (by linarith : a - 1 - b ≤ 0),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - (b - 1))]
  have e : a - 1 - (b - 1) = a - b := by ring
  rw [e]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right h, min_eq_left h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def] <;> split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left h, min_eq_right h]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def] <;> split_ifs <;> linarith

/-- On a triangle the grid weights are the barycentric coordinates at its corners. -/
theorem gridWeight_eq_pushWeights {t : GridTriangle n} {y : Fin 2 → I} (hy : y ∈ gridRegion t) :
    (fun p ↦ gridWeight p y) =
      pushWeights (gridCorner t) (triangleCoord t.2 (cellX t y) (cellY t y)) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hy
  funext ⟨p, q⟩
  obtain ⟨⟨i, j⟩, u⟩ := t
  simp only [cellX, cellY] at h₀ h₁ h₂ h₃ h₄
  have hfar : ∀ x : ℝ, ∀ c : Fin n, ∀ e : Fin (n + 1), 0 ≤ x - (c : ℕ) → x - (c : ℕ) ≤ 1 →
      e ≠ c.castSucc → e ≠ c.succ → 1 ≤ |x - (e : ℕ)| := by
    intro x c e hx₀ hx₁ he₀ he₁
    have he₀' : (e : ℕ) ≠ c := fun h ↦ he₀ (Fin.ext h)
    have he₁' : (e : ℕ) ≠ c + 1 := fun h ↦ he₁ (Fin.ext h)
    rcases Nat.lt_or_ge (e : ℕ) c with h | h
    · have : ((e : ℕ) : ℝ) + 1 ≤ (c : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : (c : ℕ) + 2 ≤ (e : ℕ) := by omega
      have : ((c : ℕ) : ℝ) + 2 ≤ (e : ℕ) := by exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
  by_cases hp : p = i.castSucc ∨ p = i.succ
  swap
  · obtain ⟨hp₀, hp₁⟩ := not_or.1 hp
    have hfar' := hfar _ i p h₀ h₁ hp₀ hp₁
    rw [gridWeight, max_eq_left (sub_nonpos.2
      ((hfar'.trans (le_max_left _ _)).trans (le_max_left _ _)))]
    cases u <;> simp [pushWeights, gridCorner, Fin.sum_univ_three, Ne.symm hp₀, Ne.symm hp₁]
  by_cases hq : q = j.castSucc ∨ q = j.succ
  swap
  · obtain ⟨hq₀, hq₁⟩ := not_or.1 hq
    have hfar' := hfar _ j q h₂ h₃ hq₀ hq₁
    rw [gridWeight, max_eq_left (sub_nonpos.2
      ((hfar'.trans (le_max_right _ _)).trans (le_max_left _ _)))]
    cases u <;> simp [pushWeights, gridCorner, Fin.sum_univ_three, Ne.symm hq₀, Ne.symm hq₁]
  have e₁ : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have e₂ : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    simp only [gridWeight, pushWeights, Fin.sum_univ_three, cellX, cellY, Fin.val_castSucc,
      Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub] <;>
    obtain ⟨k₀₀, k₁₀, k₀₁, k₁₁⟩ := hat_values h₀ h₁ h₂ h₃ <;>
    simp only [k₀₀, k₁₀, k₀₁, k₁₁] <;> cases u <;>
    simp only [cond_true, cond_false] at h₄ <;>
    simp [gridCorner, triangleCoord, e₁, e₁.symm, e₂, e₂.symm, h₄]

/-- On a triangle the piecewise linear map is linear in the barycentric coordinates. -/
theorem gridMap_eq {g : GridVertex n → V} {t : GridTriangle n} {y : Fin 2 → I}
    (hy : y ∈ gridRegion t) :
    gridMap g y = pushWeights (g ∘ gridCorner t) (triangleCoord t.2 (cellX t y) (cellY t y)) := by
  rw [gridMap, gridWeight_eq_pushWeights hy, pushWeights_pushWeights]

/-- The piecewise linear map takes a triangle into the simplex on the values at its corners. -/
theorem gridMap_mem_cell {g : GridVertex n → V} {t : GridTriangle n} {y : Fin 2 → I}
    (hy : y ∈ gridRegion t) :
    gridMap g y ∈ cell (Finset.univ.image (g ∘ gridCorner t)) := by
  rw [gridMap_eq hy]
  exact pushWeights_mem_cell _ (triangleCoord_mem_stdSimplex hy)

/-- The triangles of the grid are closed. -/
theorem isClosed_gridRegion (t : GridTriangle n) : IsClosed (gridRegion t) := by
  have ha : Continuous (cellX t) := by unfold cellX; fun_prop
  have hb : Continuous (cellY t) := by unfold cellY; fun_prop
  refine (isClosed_le continuous_const ha).inter ((isClosed_le ha continuous_const).inter
    ((isClosed_le continuous_const hb).inter ((isClosed_le hb continuous_const).inter ?_)))
  cases t.2 <;> exact isClosed_le (by assumption) (by assumption)

end Canon.PiTwo
