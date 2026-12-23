import Canon.CobordismGeneral.Generation.Proofs.Slots.CellSlots
import Canon.TangleGeneral.Higher.Proofs.Pairs.Configuration

/-!
# The long box on the cube

The long box of the configuration of a pair, read on the cube with one interval in each
direction, carries placed pairs at every time and in either chirality.

## Main definitions

* `TangleGeneral.Higher.cubeLongMap j`: the long box as a map out of the cube.
* `TangleGeneral.Higher.longIntervals j l`: its intervals.

## Main results

* `TangleGeneral.Higher.isPairPlaced_longIntervals`: **the long box is placed.**
-/

open CategoryTheory Simplicial Set HigherBord
open CobordismLow.Sites (pairProfile)
open CobordismLow.Local (longVertices)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeBox prefixGrid_cubeBox_last
  pairGrid_long_outside)
open TangleGeneral.Generation (pairIntervals chirality
  BirthPath.abs_lt_three_of_pairProfile BirthPath.abs_pairProfile_le_one)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {j l : ℕ}

/-- The cube times the long box, as a map out of the cube. -/
def cubeLongMap (j : ℕ) : cubeIndex (j + 2) ⟶ cubePairIndex j :=
  fun i ↦ SimplexCategory.Hom.mk (cubeBox j longVertices i).toOrderHom

/-- The intervals of the long box on the cube. -/
abbrev longIntervals (j l : ℕ) : ∀ i, IntSimplex (cubeIndex (j + 2) i).len l :=
  pairIntervals (cubeLongMap j) l

/-- They are constant in the parameters. -/
theorem longIntervals_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (j + 2)) :
    (longIntervals j l i).spatial f = longIntervals j m i :=
  rfl

variable {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubeIndex (j + 2))

/-- The intervals selected on a face are those of the face in the configuration. -/
theorem longIntervals_reindex (i : Fin (j + 2)) :
    (longIntervals j l i).reindex (g i).toOrderHom = pairIntervals (g ≫ cubeLongMap j) l i :=
  rfl

/-- The intervals of the long box in the last two directions are three and two away from the
origin. -/
theorem longIntervals_outside (x y) (s : ExtSimplex l) :
    ((pairIntervals (g ≫ cubeLongMap j) l (Fin.last j).castSucc).b x s ≤ -3 ∨
      3 ≤ (pairIntervals (g ≫ cubeLongMap j) l (Fin.last j).castSucc).a x s) ∧
    ((pairIntervals (g ≫ cubeLongMap j) l (Fin.last (j + 1))).b y s ≤ -2 ∨
      2 ≤ (pairIntervals (g ≫ cubeLongMap j) l (Fin.last (j + 1))).a y s) := by
  let D := CobordismLow.Sites.pairGrid PUnit.{1}
  have h₀ := prefixGrid_cubeBox_last D longVertices j (Fin.last j).castSucc 0 rfl
    ((g _).toOrderHom x)
  have h₁ := prefixGrid_cubeBox_last D longVertices j (Fin.last (j + 1)) 1 rfl
    ((g _).toOrderHom y)
  exact ⟨(pairGrid_long_outside ((g _).toOrderHom x) PUnit.unit).1.imp
      ((DFunLike.congr_fun h₀.2 PUnit.unit).le.trans ·)
      (·.trans (DFunLike.congr_fun h₀.1 PUnit.unit).ge),
    (pairGrid_long_outside ((g _).toOrderHom y) PUnit.unit).2.imp
      ((DFunLike.congr_fun h₁.2 PUnit.unit).le.trans ·)
      (·.trans (DFunLike.congr_fun h₁.1 PUnit.unit).ge)⟩

/-- At the critical points of the profile the abscissa and the value are within one. -/
theorem abs_le_of_deriv_pairAxisProfile {c : Bool} {T : (Fin (l + 1) → ℝ) → ℝ}
    (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1) {σ : Fin (l + 1) → ℝ} {X : ℝ}
    (hd : deriv (fun x ↦ pairAxisProfile c T (x, σ)) X = 0) :
    |X| ≤ 1 ∧ |pairAxisProfile c T (X, σ)| ≤ 1 := by
  have hd' : (chirality c * X) ^ 2 = 1 - 2 * T σ := by
    simp only [pairAxisProfile] at hd
    rw [deriv_comp_mul_left, (CobordismLow.Sites.hasDerivAt_pairProfile _ _).deriv] at hd
    cases c <;> simp [chirality] at hd ⊢ <;> linarith
  refine ⟨?_, BirthPath.abs_pairProfile_le_one (hT σ).1 hd'⟩
  have h : X ^ 2 ≤ 1 := by
    cases c <;> simp [chirality] at hd' <;> linarith [(hT σ).1]
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- **The long box is placed at every time**, in either chirality. -/
theorem isPairPlaced_longIntervals (c : Bool) {T : (Fin (l + 1) → ℝ) → ℝ}
    (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1) :
    IsPairPlaced (fun i ↦ (longIntervals j l i).reindex (g i).toOrderHom)
      (pairAxisProfile c T) := by
  have w := fun s ↦ pairIntervals_walls (l := l) (g ≫ cubeLongMap j) s
  refine ⟨fun i hi x s ↦ ((w s).1 i hi x).1, fun i hi x s ↦ ((w s).1 i hi x).2,
    fun x y s ↦ (w s).2 x y, pairAxisProfile_mem c hT, fun s X _ hh x ↦ ?_,
    fun s X _ _ hd y ↦ ?_⟩
  · have h := abs_lt.1 (BirthPath.abs_lt_three_of_pairProfile (hT s.1) (X := chirality c * X)
      (h := abs_lt.2 ⟨((w s).2 0 0).2.1.trans_lt hh.1,
        hh.2.trans_le ((w s).2 0 (Fin.last _)).2.2⟩))
    have hX : -3 < X ∧ X < 3 := by
      cases c <;> simp [chirality] at h <;> constructor <;> linarith [h.1, h.2]
    rcases (longIntervals_outside g x 0 s).1 with e | e
    · exact Or.inr (e.trans_lt hX.1)
    · exact Or.inl (hX.2.trans_le e)
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_of_deriv_pairAxisProfile hT hd).2
    rcases (longIntervals_outside g 0 y s).2 with e | e
    · exact Or.inr (e.trans_lt (by linarith))
    · exact Or.inl (lt_of_lt_of_le (by linarith) e)

end TangleGeneral.Higher
