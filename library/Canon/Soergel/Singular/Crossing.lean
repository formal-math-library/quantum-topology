import Canon.Lemmas.Soergel.Singular.BlockAction
import Canon.Lemmas.Soergel.Singular.PiPiece
import Canon.Lemmas.Soergel.Singular.SquareComplex
import Canon.Soergel.Singular.Basic

/-!
# The complexes of a crossing of two coloured strands

A crossing of strands of colours `a` and `b` has two complexes of singular Soergel bimodules over
`R^{a, b}` and `R^{b, a}`, with terms the bimodules `M_i`, `i ≤ min a b`: one with the maps
`M_(i+1) → M_i` for a positive crossing and one with the maps `M_i → M_(i+1)` for a negative one.

## Main definitions

* `Soergel.Singular.positiveCrossing k a b`, `Soergel.Singular.negativeCrossing k a b`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

/-- The degrees of the variables of `R^{a, b}`: the coefficient of `T ^ r` of the monic
polynomial of a block of size `n` has degree `2 (n - r)`. -/
def pairWeight (a b : ℕ) : Fin a ⊕ Fin b → ℤ :=
  Sum.elim (fun r => 2 * ((a : ℤ) - r)) (fun r => 2 * ((b : ℤ) - r))

variable (k : Type) [CommRing k] (a b : ℕ)

/-- The direct sum of the bimodules `M_i`. -/
abbrev CrossingModule : Type := ∀ i : Fin (min a b + 1), SquareRing k a b i

/-- Multiplication by one element in every term. -/
def crossingMul (v : ∀ i : Fin (min a b + 1), SquareRing k a b i) :
    CrossingModule k a b →ₗ[k] CrossingModule k a b :=
  LinearMap.pi fun i => LinearMap.mulLeft k (v i) ∘ₗ LinearMap.proj i

theorem crossingMul_comm (u v : ∀ i : Fin (min a b + 1), SquareRing k a b i) :
    crossingMul k a b u ∘ₗ crossingMul k a b v = crossingMul k a b v ∘ₗ crossingMul k a b u :=
  LinearMap.ext fun m => funext fun i => mul_left_comm (u i) (v i) (m i)

theorem leftValue_mem {i : ℕ} (ha : i ≤ a) (x : Fin a ⊕ Fin b) :
    leftValue k a b i x ∈ squarePiece k a b i (pairWeight a b x) := by
  cases x with
  | inl r =>
    refine mem_of_eq (((isHomogeneousPoly_squarePoly_common k).mul
      (isHomogeneousPoly_squarePoly_leftFirst k)) r) ?_
    simp only [pairWeight, Sum.elim_inl]
    omega
  | inr r =>
    refine mem_of_eq (isHomogeneousPoly_squarePoly k a b i (g := SquareGen.leftSecond)
      (fun _ => rfl) r) ?_
    simp only [pairWeight, Sum.elim_inr]
    ring

theorem rightValue_mem {i : ℕ} (hb : i ≤ b) (x : Fin b ⊕ Fin a) :
    rightValue k a b i x ∈ squarePiece k a b i (pairWeight b a x) := by
  cases x with
  | inl r =>
    refine mem_of_eq (((isHomogeneousPoly_squarePoly_common k).mul
      (isHomogeneousPoly_squarePoly k a b i (g := SquareGen.rightFirst) fun _ => rfl)) r) ?_
    simp only [pairWeight, Sum.elim_inl]
    omega
  | inr r =>
    refine mem_of_eq (isHomogeneousPoly_squarePoly k a b i (g := SquareGen.rightSecond)
      (fun _ => rfl) r) ?_
    simp only [pairWeight, Sum.elim_inr]
    ring

/-- The pieces of the complex with the term `M_i` in homological degree `σ i` and its internal
degrees shifted by `c i`. -/
def crossingPiece (σ c : Fin (min a b + 1) → ℤ) (p h : ℤ) : Submodule k (CrossingModule k a b) :=
  Internal.placedPiece σ c (fun i => squarePiece k a b i) p h

theorem isInternal_crossingPiece (σ c : Fin (min a b + 1) → ℤ) :
    DirectSum.IsInternal (fun q : ℤ × ℤ => crossingPiece k a b σ c q.1 q.2) :=
  Internal.isInternal_placedPiece fun i =>
    isInternal_squarePiece k a b i (by omega) (by omega)

theorem crossingMul_mem (σ c : Fin (min a b + 1) → ℤ) {w : ℤ}
    {v : ∀ i : Fin (min a b + 1), SquareRing k a b i}
    (hv : ∀ i : Fin (min a b + 1), v i ∈ squarePiece k a b (i : ℕ) w) {p h : ℤ}
    {m : CrossingModule k a b}
    (hm : m ∈ crossingPiece k a b σ c p h) :
    crossingMul k a b v m ∈ crossingPiece k a b σ c (p + w) h :=
  Internal.pi_comp_proj_mem (fun i => LinearMap.mulLeft k (v i))
    (fun i _ _ hx => mem_of_eq (SetLike.GradedMul.mul_mem (hv i) hx) (add_comm _ _)) hm

/-- The differential `M_(i+1) → M_i`. -/
def positiveD : CrossingModule k a b →ₗ[k] CrossingModule k a b :=
  LinearMap.pi (Fin.lastCases 0 fun j =>
    squareDown k (i := j) (by omega) (by omega) ∘ₗ LinearMap.proj j.succ)

/-- The differential `M_i → M_(i+1)`. -/
def negativeD : CrossingModule k a b →ₗ[k] CrossingModule k a b :=
  LinearMap.pi (Fin.cases 0 fun j =>
    squareUp k (i := j) (by omega) (by omega) ∘ₗ LinearMap.proj j.castSucc)

theorem positiveD_last (m : CrossingModule k a b) : positiveD k a b m (Fin.last _) = 0 := by
  simp [positiveD]

theorem positiveD_castSucc (m : CrossingModule k a b) (j : Fin (min a b)) :
    positiveD k a b m j.castSucc = squareDown k (i := j) (by omega) (by omega) (m j.succ) := by
  simp [positiveD]

theorem negativeD_zero (m : CrossingModule k a b) : negativeD k a b m 0 = 0 := by
  rw [negativeD, LinearMap.pi_apply, Fin.cases_zero]
  rfl

theorem negativeD_succ (m : CrossingModule k a b) (j : Fin (min a b)) :
    negativeD k a b m j.succ = squareUp k (i := j) (by omega) (by omega) (m j.castSucc) := by
  simp [negativeD]

theorem positiveD_comp_positiveD : positiveD k a b ∘ₗ positiveD k a b = 0 := by
  refine LinearMap.ext fun m => funext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  induction i using Fin.lastCases with
  | last => exact positiveD_last k a b _
  | cast j =>
    rw [positiveD_castSucc]
    rcases Nat.lt_or_ge ((j : ℕ) + 1) (min a b) with hj | hj
    · exact (congrArg _ (positiveD_castSucc k a b m ⟨j + 1, hj⟩)).trans
        (squareDown_squareDown k (by omega) (by omega) _)
    · have hlast : ∀ i : Fin (min a b + 1), (i : ℕ) = min a b → positiveD k a b m i = 0 :=
        fun i hi => by
          obtain rfl : i = Fin.last _ := Fin.ext hi
          exact positiveD_last k a b m
      exact (congrArg _ (hlast j.succ (by rw [Fin.val_succ]; omega))).trans (map_zero _)

theorem negativeD_comp_negativeD : negativeD k a b ∘ₗ negativeD k a b = 0 := by
  refine LinearMap.ext fun m => funext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  induction i using Fin.cases with
  | zero => exact negativeD_zero k a b _
  | succ j =>
    rw [negativeD_succ]
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => exact (congrArg _ (negativeD_zero k a b m)).trans (map_zero _)
    | succ l =>
      exact (congrArg _ (negativeD_succ k a b m ⟨l, by omega⟩)).trans
        (squareUp_squareUp k (by omega) (by omega) _)

theorem positiveD_comp_mul {v : ∀ i : Fin (min a b + 1), SquareRing k a b i}
    (h : ∀ j : Fin (min a b), ∀ x, squareDown k (i := j) (by omega) (by omega) (v j.succ * x) =
      (show SquareRing k a b (j : ℕ) from v j.castSucc) *
        squareDown k (i := j) (by omega) (by omega) x) :
    positiveD k a b ∘ₗ crossingMul k a b v = crossingMul k a b v ∘ₗ positiveD k a b := by
  refine LinearMap.ext fun m => funext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    refine (positiveD_last k a b _).trans ?_
    exact ((congrArg _ (positiveD_last k a b m)).trans (mul_zero _)).symm
  | cast j =>
    refine (positiveD_castSucc k a b _ j).trans ((h j (m j.succ)).trans ?_)
    exact (congrArg (v j.castSucc * ·) (positiveD_castSucc k a b m j)).symm

theorem negativeD_comp_mul {v : ∀ i : Fin (min a b + 1), SquareRing k a b i}
    (h : ∀ j : Fin (min a b), ∀ x, squareUp k (i := j) (by omega) (by omega) (v j.castSucc * x) =
      (show SquareRing k a b ((j : ℕ) + 1) from v j.succ) *
        squareUp k (i := j) (by omega) (by omega) x) :
    negativeD k a b ∘ₗ crossingMul k a b v = crossingMul k a b v ∘ₗ negativeD k a b := by
  refine LinearMap.ext fun m => funext fun i => ?_
  induction i using Fin.cases with
  | zero =>
    refine (negativeD_zero k a b _).trans ?_
    exact ((congrArg _ (negativeD_zero k a b m)).trans (mul_zero _)).symm
  | succ j =>
    refine (negativeD_succ k a b _ j).trans ((h j (m j.castSucc)).trans ?_)
    exact (congrArg (v j.succ * ·) (negativeD_succ k a b m j)).symm

/-- The complex of a positive crossing of strands of colours `a` and `b`: the complex
`⋯ → M_(i+1) → M_i → ⋯ → M_0` of singular Soergel bimodules over `R^{a, b}` on the left and
`R^{b, a}` on the right, with the ring `M_i` in homological degree `-i`, its unit in internal degree
`i ^ 2 + i - a b`, and differential the integral over the fibres of the pullback to the
correspondence.

The first block of the left ring is the union of the common alphabet and the rest of the left
one of size `a`, the second the left one of size `b`; likewise on the right with `a` and `b`
exchanged.  A variable acts as the corresponding coefficient of the monic polynomial of its
block.

See more: webster-williamson-geometric-construction-colored p.22
See more: webster-williamson-geometric-construction-colored p.21
See more: webster-williamson-geometric-construction-colored p.25
Convention: `M_i(m)` lowers degrees by `m`; a positive crossing is `σ_i`, with the sheaf `j_*` and the complex `𝐌⁺` (p.25), of terms `M_i(ab - i(1 + i))`; its arrows run from `M_(i+1)` to `M_i`, as for `j_*` on p.21; p.22 prints them reversed, where every map of degree zero vanishes; any commutative ring of coefficients. -/
def positiveCrossing : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a) where
  carrier := CrossingModule k a b
  xl x := crossingMul k a b fun i => leftValue k a b i x
  xr x := crossingMul k a b fun i => rightValue k a b i x
  xl_comm x y := crossingMul_comm k a b _ _
  xr_comm x y := crossingMul_comm k a b _ _
  xl_xr_comm x y := crossingMul_comm k a b _ _
  piece := crossingPiece k a b (fun i => -(i : ℤ))
    (fun i => (a * b : ℤ) - (i : ℤ) * i - i)
  isInternal := isInternal_crossingPiece k a b _ _
  xl_mem x p h m hm := crossingMul_mem k a b _ _ (fun i => leftValue_mem k a b (by omega) x) hm
  xr_mem x p h m hm := crossingMul_mem k a b _ _ (fun i => rightValue_mem k a b (by omega) x) hm
  d := positiveD k a b
  d_xl x := positiveD_comp_mul k a b fun j y => by
    have h := squareDown_mul k (i := j) (by omega) (by omega)
      (downClass_mul_leftValue k (by omega) x) y
    rwa [mk_freeLeftValue] at h
  d_xr x := positiveD_comp_mul k a b fun j y => by
    have h := squareDown_mul k (i := j) (by omega) (by omega)
      (downClass_mul_rightValue k (by omega) x) y
    rwa [mk_freeRightValue] at h
  d_mem p h m hm := by
    refine Internal.mem_placedPiece.mpr fun i => ?_
    induction i using Fin.lastCases with
    | last => simp [positiveD_last]
    | cast j =>
      have hm' := Internal.mem_placedPiece.mp hm j.succ
      rw [positiveD_castSucc]
      simp only [Fin.val_castSucc, Fin.val_succ] at hm' ⊢
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · refine mem_of_eq (squareDown_mem k _ _ (hm'.1 (by omega))) ?_
        push_cast
        ring
      · rw [hm'.2 (by omega), map_zero]
  d_comp_d := positiveD_comp_positiveD k a b

/-- The complex of a negative crossing of strands of colours `a` and `b`: the complex
`M_0 → ⋯ → M_i → M_(i+1) → ⋯` of singular Soergel bimodules over `R^{a, b}` on the left and
`R^{b, a}` on the right, with the ring `M_i` in homological degree `i`, its unit in internal degree
`i ^ 2 - i - a b`, and differential the integral over the fibres of the pullback to the
correspondence.

See more: webster-williamson-geometric-construction-colored p.22
See more: webster-williamson-geometric-construction-colored p.21
See more: webster-williamson-geometric-construction-colored p.25
Convention: `M_i(m)` lowers degrees by `m`; a negative crossing is `σ_i⁻¹`, with the sheaf `j_!` and the complex `𝐌⁻` (p.25), of terms `M_(i+1)(ab - i(i + 1))`, so `M_i(ab - i(i - 1))`; its arrows run from `M_i` to `M_(i+1)`, as for `j_!` on p.21; p.22 prints them reversed, where every map of degree zero vanishes; any commutative ring of coefficients. -/
def negativeCrossing : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a) where
  carrier := CrossingModule k a b
  xl x := crossingMul k a b fun i => leftValue k a b i x
  xr x := crossingMul k a b fun i => rightValue k a b i x
  xl_comm x y := crossingMul_comm k a b _ _
  xr_comm x y := crossingMul_comm k a b _ _
  xl_xr_comm x y := crossingMul_comm k a b _ _
  piece := crossingPiece k a b (fun i => (i : ℤ))
    (fun i => (a * b : ℤ) - (i : ℤ) * i + i)
  isInternal := isInternal_crossingPiece k a b _ _
  xl_mem x p h m hm := crossingMul_mem k a b _ _ (fun i => leftValue_mem k a b (by omega) x) hm
  xr_mem x p h m hm := crossingMul_mem k a b _ _ (fun i => rightValue_mem k a b (by omega) x) hm
  d := negativeD k a b
  d_xl x := negativeD_comp_mul k a b fun j y =>
    squareUp_mul k _ _ (upHom_leftValue k (by omega) (by omega) x) y
  d_xr x := negativeD_comp_mul k a b fun j y =>
    squareUp_mul k _ _ (upHom_rightValue k (by omega) (by omega) x) y
  d_mem p h m hm := by
    refine Internal.mem_placedPiece.mpr fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [negativeD_zero]
      exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
    | succ j =>
      have hm' := Internal.mem_placedPiece.mp hm j.castSucc
      rw [negativeD_succ]
      simp only [Fin.val_castSucc, Fin.val_succ] at hm' ⊢
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · refine mem_of_eq (squareUp_mem k _ _ (hm'.1 (by omega))) ?_
        push_cast
        ring
      · rw [hm'.2 (by omega), map_zero]
  d_comp_d := negativeD_comp_negativeD k a b

end Soergel.Singular
