/-
Tests for the minors of frames of affine flags and for positive triples and configurations.
-/
import Canon.Lemmas.Links2.AffineFlags.SLTwo
import Canon.Published2.AffineFlags
import Mathlib.Data.Real.Basic

/-!
# Tests for `Published2.AffineFlags`

* The functions of four flags are the minors of four frames, do not depend on the frames that
  represent the flags, become the functions of three flags when the fourth index is zero, and
  satisfy the exchange relation of the octahedra.
* Positive triples do not depend on coordinates, on the choice of the frames of the affine flags,
  or, up to the sign of the twisted cyclic shift, on the starting point.
* The same holds for positive configurations.  Two flags are one when the functions of their edge
  are positive, three flags when they are a positive triple.
* The positive real numbers are a semifield; a finite field contains none.
* A configuration is positive in the charts of all triangulations as soon as it is in one, and
  exactly when its pairs and triples are positive.
* In the plane the affine flags of real numbers form a positive configuration exactly when the
  numbers increase; the tangents of a conic form one at increasing parameters.
* For the group `SL₂` the positive configurations are those of the split group with its pinning.
-/

namespace Published2.AffineFlags.Sanity

open FockGoncharov HigherTeichmuller Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ}

/-- The functions of four flags are the minors of four frames. -/
theorem quadMinor_eq_wedgeMinor (X : Fin 4 → Fin m → Fin m → K) (a : Fin 4 → ℕ) :
    quadMinor (X 0) (X 1) (X 2) (X 3) (a 0) (a 1) (a 2) (a 3) = wedgeMinor X a := by
  have h1 : (![X 0, X 1, X 2, X 3] : Fin 4 → Fin m → Fin m → K) = X := by
    funext i
    fin_cases i <;> rfl
  have h2 : (![a 0, a 1, a 2, a 3] : Fin 4 → ℕ) = a := by
    funext i
    fin_cases i <;> rfl
  rw [quadMinor, h1, h2]

/-- The first vectors of a frame. -/
private abbrev initial (X : Fin m → Fin m → K) (a : ℕ) : List (Fin m → K) :=
  prefixCols (Matrix.of X)ᵀ a

private theorem quadMinor_eq_rowsDet (X Y Z T : Fin m → Fin m → K) {a b c d : ℕ}
    (h : a + b + c + d = m) :
    quadMinor X Y Z T a b c d =
      rowsDet (initial X a ++ (initial Y b ++ (initial Z c ++ initial T d))) := by
  rw [quadMinor, wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_four] using h)]
  simp [List.ofFn_succ, Fin.succ]

private theorem triple_eq_rowsDet (X Y Z : Fin m → Fin m → K) {a b c : ℕ} (h : a + b + c = m) :
    wedgeMinor ![X, Y, Z] ![a, b, c] = rowsDet (initial X a ++ (initial Y b ++ initial Z c)) := by
  rw [wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h)]
  simp [List.ofFn_succ, Fin.succ]

private theorem pair_eq_rowsDet (X Y : Fin m → Fin m → K) {a b : ℕ} (h : a + b = m) :
    wedgeMinor ![X, Y] ![a, b] = rowsDet (initial X a ++ initial Y b) := by
  rw [wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_two] using h)]
  simp [List.ofFn_succ, Fin.succ]

/-- When the fourth index is zero, the functions of four flags are those of three flags. -/
theorem quadMinor_zero (X Y Z T : Fin m → Fin m → K) {a b c : ℕ} (h : a + b + c = m) :
    quadMinor X Y Z T a b c 0 = wedgeMinor ![X, Y, Z] ![a, b, c] := by
  rw [quadMinor_eq_rowsDet X Y Z T (by omega), triple_eq_rowsDet X Y Z h]
  simp

/-- The three-term relation of Plücker for `m - 2` fixed vectors, without assumptions on the
determinants. -/
private theorem plucker (l : List (Fin m → K)) (hl : l.length + 2 = m) (p q r w : Fin m → K) :
    rowsDet (l ++ [p, q]) * rowsDet (l ++ [r, w]) + rowsDet (l ++ [p, w]) * rowsDet (l ++ [q, r]) =
      rowsDet (l ++ [p, r]) * rowsDet (l ++ [q, w]) := by
  have hs : ∀ u v : Fin m → K, rowsDet (l ++ [u, v]) = -rowsDet (l ++ [v, u]) := fun u v =>
    rowsDet_swap l [] u v (by omega)
  by_cases h1 : rowsDet (l ++ [p, q]) = 0
  · by_cases h2 : rowsDet (l ++ [q, r]) = 0
    · by_cases h3 : rowsDet (l ++ [p, r]) = 0
      · rw [h1, h2, h3]
        ring
      · have h := rowsDet_plucker l hl r p q w (by rwa [hs, neg_ne_zero])
        rw [hs r p] at h
        linear_combination h
    · have h := rowsDet_plucker l hl q r p w h2
      rw [hs r p] at h
      linear_combination h
  · have h := rowsDet_plucker l hl p q r w h1
    rw [hs r p] at h
    linear_combination h

/-- Two vectors are moved to the end of a list of blocks. -/
private theorem rowsDet_insert_two (l s r : List (Fin m → K)) (u v : Fin m → K)
    (h : l.length + s.length + r.length + 2 = m) :
    rowsDet (l ++ u :: (s ++ v :: r)) =
      (-1) ^ r.length * (-1) ^ (s.length + r.length) * rowsDet (l ++ (s ++ r) ++ [u, v]) := by
  have h1 := rowsDet_move (l ++ u :: s) r [] v (by simp; omega)
  have h2 := rowsDet_move l (s ++ r) [v] u (by simp; omega)
  simp only [List.append_nil, List.append_assoc, List.cons_append, List.length_append] at h1 h2
  rw [h1, h2]
  simp only [List.append_assoc]
  ring

/-- The relation of an octahedron, the exchange relation of a mutation (Lemma 10.3 of the source):
the values of `Δ` at the six corners of an octahedron satisfy a relation with three terms. -/
theorem quadMinor_octahedron (X Y Z T : Fin m → Fin m → K) {a b c d : ℕ}
    (h : a + b + c + d + 2 = m) (Δ : ℕ → ℕ → ℕ → ℕ → K) (hΔ : Δ = quadMinor X Y Z T) :
    Δ (a + 1) (b + 1) c d * Δ a b (c + 1) (d + 1) + Δ (a + 1) b c (d + 1) * Δ a (b + 1) (c + 1) d =
      Δ (a + 1) b (c + 1) d * Δ a (b + 1) c (d + 1) := by
  subst hΔ
  set A := initial X a
  set B := initial Y b
  set C := initial Z c
  set D := initial T d
  have hA : A.length = a := length_prefixCols _ _
  have hB : B.length = b := length_prefixCols _ _
  have hC : C.length = c := length_prefixCols _ _
  have hD : D.length = d := length_prefixCols _ _
  set p := colVec (Matrix.of X)ᵀ a
  set q := colVec (Matrix.of Y)ᵀ b
  set r := colVec (Matrix.of Z)ᵀ c
  set w := colVec (Matrix.of T)ᵀ d
  have hp := plucker (A ++ (B ++ (C ++ D))) (by simp [hA, hB, hC, hD]; omega) p q r w
  have h1 := rowsDet_insert_two A B (C ++ D) p q (by simp [hA, hB, hC, hD]; omega)
  have h2 := rowsDet_insert_two (A ++ (B ++ C)) D [] r w (by simp [hA, hB, hC, hD]; omega)
  have h3 := rowsDet_insert_two A (B ++ (C ++ D)) [] p w (by simp [hA, hB, hC, hD]; omega)
  have h4 := rowsDet_insert_two (A ++ B) C D q r (by simp [hA, hB, hC, hD]; omega)
  have h5 := rowsDet_insert_two A (B ++ C) D p r (by simp [hA, hB, hC, hD]; omega)
  have h6 := rowsDet_insert_two (A ++ B) (C ++ D) [] q w (by simp [hA, hB, hC, hD]; omega)
  simp only [List.append_nil, List.append_assoc, List.length_append,
    List.length_nil, hB, hC, hD, pow_zero, one_mul, add_zero] at h1 h2 h3 h4 h5 h6 hp
  rw [quadMinor_eq_rowsDet _ _ _ _ (by omega), quadMinor_eq_rowsDet _ _ _ _ (by omega),
    quadMinor_eq_rowsDet _ _ _ _ (by omega), quadMinor_eq_rowsDet _ _ _ _ (by omega),
    quadMinor_eq_rowsDet _ _ _ _ (by omega), quadMinor_eq_rowsDet _ _ _ _ (by omega)]
  simp only [initial, prefixCols_succ, List.append_assoc, List.cons_append, List.nil_append]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [pow_add]
  rcases neg_one_pow_eq_or K b with hb | hb <;> rcases neg_one_pow_eq_or K c with hc | hc <;>
    rcases neg_one_pow_eq_or K d with hd | hd <;> rw [hb, hc, hd] <;>
    first | linear_combination hp | linear_combination -hp

/-! ### Positive triples -/

/-- The frame whose vector `i` is the combination `∑ L i j • x_j` of the vectors of a frame. -/
private def change (L : Matrix (Fin m) (Fin m) K) (X : Fin m → Fin m → K) : Fin m → Fin m → K :=
  fun i => ∑ j, L i j • X j

private theorem transpose_change (L : Matrix (Fin m) (Fin m) K) (X : Fin m → Fin m → K) :
    (Matrix.of (change L X))ᵀ = (Matrix.of X)ᵀ * Lᵀ := by
  ext i j
  simp [change, Matrix.mul_apply, mul_comm]

private theorem quadMinor_change (X : Fin 4 → Fin m → Fin m → K)
    (L : Fin 4 → Matrix (Fin m) (Fin m) K) (hL : ∀ i, (L i).IsLowerTriangular) {a b c d : ℕ}
    (h : a + b + c + d = m) :
    quadMinor (change (L 0) (X 0)) (change (L 1) (X 1)) (change (L 2) (X 2)) (change (L 3) (X 3))
        a b c d =
      diagProd (L 0)ᵀ a * (diagProd (L 1)ᵀ b * (diagProd (L 2)ᵀ c * (diagProd (L 3)ᵀ d *
        quadMinor (X 0) (X 1) (X 2) (X 3) a b c d))) := by
  rw [quadMinor_eq_rowsDet _ _ _ _ h, quadMinor_eq_rowsDet _ _ _ _ h]
  have h1 := rowsDet_prefixCols_mul (Matrix.of (X 0))ᵀ (L 0)ᵀ (hL 0).transpose a []
    (initial (change (L 1) (X 1)) b ++ (initial (change (L 2) (X 2)) c ++
      initial (change (L 3) (X 3)) d)) (by simp; omega)
  have h2 := rowsDet_prefixCols_mul (Matrix.of (X 1))ᵀ (L 1)ᵀ (hL 1).transpose b
    (initial (X 0) a) (initial (change (L 2) (X 2)) c ++ initial (change (L 3) (X 3)) d)
    (by simp; omega)
  have h3 := rowsDet_prefixCols_mul (Matrix.of (X 2))ᵀ (L 2)ᵀ (hL 2).transpose c
    (initial (X 0) a ++ initial (X 1) b) (initial (change (L 3) (X 3)) d) (by simp; omega)
  have h4 := rowsDet_prefixCols_mul (Matrix.of (X 3))ᵀ (L 3)ᵀ (hL 3).transpose d
    (initial (X 0) a ++ (initial (X 1) b ++ initial (X 2) c)) [] (by simp; omega)
  simp only [← transpose_change, List.nil_append, List.append_nil, List.append_assoc] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private theorem minor_change (X : Fin 3 → Fin m → Fin m → K) (L : Fin 3 → Matrix (Fin m) (Fin m) K)
    (hL : ∀ i, (L i).IsLowerTriangular) {a b c : ℕ} (h : a + b + c = m) :
    wedgeMinor ![change (L 0) (X 0), change (L 1) (X 1), change (L 2) (X 2)] ![a, b, c] =
      diagProd (L 0)ᵀ a * (diagProd (L 1)ᵀ b * (diagProd (L 2)ᵀ c *
        wedgeMinor ![X 0, X 1, X 2] ![a, b, c])) := by
  have h1 := quadMinor_change ![X 0, X 1, X 2, X 2] ![L 0, L 1, L 2, L 2]
    (fun i => by fin_cases i; exacts [hL 0, hL 1, hL 2, hL 2]) (d := 0) h
  simp only [quadMinor_zero _ _ _ _ h] at h1
  simpa [diagProd] using h1

/-- The matrices of `U⁺` are upper triangular with diagonal entries 1. -/
private theorem unipotentUpper_triangular {u : SpecialLinearGroup (Fin m) K}
    (hu : u ∈ unipotentUpper m K) :
    (u : Matrix (Fin m) (Fin m) K).IsUpperTriangular ∧
      ∀ i, (u : Matrix (Fin m) (Fin m) K) i i = 1 := by
  have ht : ∀ i j : Fin m, i < j → ∀ c : K, (transvection i j c).IsUpperTriangular ∧
      ∀ r, transvection i j c r r = 1 := fun i j hij c =>
    ⟨blockTriangular_transvection hij.le c, fun r => by
      rw [transvection, Matrix.add_apply, one_apply_eq, single_apply_of_ne, add_zero]
      rintro ⟨rfl, rfl⟩
      exact hij.false⟩
  induction hu using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    exact hg ▸ ht i j hij c
  | inv_mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    have h1 : ((g⁻¹ : SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * g = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    have h2 : (g : Matrix (Fin m) (Fin m) K) * transvection i j (-c) = 1 := by
      rw [hg, transvection_mul_transvection_same _ _ hij.ne, add_neg_cancel, transvection_zero]
    exact left_inv_eq_right_inv h1 h2 ▸ ht i j hij (-c)
  | one => exact ⟨blockTriangular_one, fun i => one_apply_eq i⟩
  | mul g h _ _ hg hh =>
    rw [SpecialLinearGroup.coe_mul]
    refine ⟨hg.1.mul hh.1, fun i => ?_⟩
    rw [mul_apply, Finset.sum_eq_single i, hg.2, hh.2, one_mul]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h1 | h1
      · rw [hg.1 h1, zero_mul]
      · rw [hh.1 h1, mul_zero]
    · simp

/-- The functions of four flags are those of the classes of frames in `SL_m / U⁺`, whichever frames
represent the classes. -/
theorem affineFlagMinor_eq_quadMinor (g : Fin 4 → SpecialLinearGroup (Fin m) K) (a : Fin 4 → ℕ) :
    affineFlagMinor (fun i => (g i : SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K)) a =
      quadMinor (g 0 : Matrix (Fin m) (Fin m) K)ᵀ (g 1 : Matrix (Fin m) (Fin m) K)ᵀ
        (g 2 : Matrix (Fin m) (Fin m) K)ᵀ (g 3 : Matrix (Fin m) (Fin m) K)ᵀ
        (a 0) (a 1) (a 2) (a 3) := by
  by_cases h : a 0 + a 1 + a 2 + a 3 = m
  · choose u hu using fun i => QuotientGroup.mk_out_eq_mul (unipotentUpper m K) (g i)
    have ht := fun i => unipotentUpper_triangular (u i).2
    have h1 : ∀ i, ((Quotient.out (g i : SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K) :
        SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ =
        change (u i : Matrix (Fin m) (Fin m) K)ᵀ (g i : Matrix (Fin m) (Fin m) K)ᵀ := fun i => by
      rw [hu, SpecialLinearGroup.coe_mul]
      exact congrArg transpose (transpose_change _ _).symm
    have h2 : ∀ i n, diagProd (u i : Matrix (Fin m) (Fin m) K)ᵀᵀ n = 1 := fun i n => by
      simp [diagProd, (ht i).2]
    have h3 := quadMinor_change (fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ)
      (fun i => (u i : Matrix (Fin m) (Fin m) K)ᵀ) (fun i => (ht i).1.transpose) h
    exact (congrArg (wedgeMinor · a) (funext h1)).trans ((quadMinor_eq_wedgeMinor _ a).symm.trans
      (h3.trans (by simp only [h2, one_mul])))
  · have h1 : ¬ ∑ i, a i = m := by rwa [Fin.sum_univ_four]
    exact (dif_neg h1).trans ((quadMinor_eq_wedgeMinor
      (fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ) a).trans (dif_neg h1)).symm

/-- Positivity depends only on the affine flags: in the frames that represent them, combinations of
the earlier vectors may be added to each vector. -/
theorem isPositiveTriple_change {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin 3 → Fin m → Fin m → K) (L : Fin 3 → Matrix (Fin m) (Fin m) K)
    (hL : ∀ i, (L i).IsLowerTriangular) (h1 : ∀ i r, L i r r = 1) :
    IsPositiveTriple hP ε (fun r => ∑ s, L 0 r s • X 0 s) (fun r => ∑ s, L 1 r s • X 1 s)
      (fun r => ∑ s, L 2 r s • X 2 s) ↔ IsPositiveTriple hP ε (X 0) (X 1) (X 2) := by
  have hd : ∀ i a, diagProd (L i)ᵀ a = 1 := fun i a => by simp [diagProd, h1]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun h => ?_
  have := minor_change X L hL h
  rw [hd, hd, hd, one_mul, one_mul, one_mul] at this
  exact this ▸ Iff.rfl

private theorem change_one (X : Fin m → Fin m → K) : change 1 X = X := by
  funext i
  simp [change, Matrix.one_apply]

private theorem change_diagonal (s : K) (X : Fin m → Fin m → K) :
    change (Matrix.diagonal fun _ => s) X = s • X := by
  funext i
  simp [change, Matrix.diagonal_apply]

/-- The functions of three flags are invariant under the twisted cyclic shift, formula (9.3) of the
source. -/
private theorem minor_shift (X Y Z : Fin m → Fin m → K) {a b c : ℕ} (h : a + b + c = m) :
    wedgeMinor ![(-1 : K) ^ (m - 1) • Z, X, Y] ![c, a, b] = wedgeMinor ![X, Y, Z] ![a, b, c] := by
  have h1 := minor_change ![Z, X, Y] ![Matrix.diagonal fun _ => (-1) ^ (m - 1), 1, 1]
    (fun i => by
      fin_cases i
      exacts [Matrix.blockTriangular_diagonal _, Matrix.blockTriangular_one,
        Matrix.blockTriangular_one]) (a := c) (b := a) (c := b) (by omega)
  have h2 : diagProd (Matrix.diagonal fun _ : Fin m => (-1 : K) ^ (m - 1))ᵀ c =
      (-1) ^ ((m - 1) * c) := by
    rw [diagProd_eq_prod _ (by omega)]
    simp [pow_mul]
  have h3 : ∀ n, diagProd (1 : Matrix (Fin m) (Fin m) K)ᵀ n = 1 := fun n => by simp [diagProd]
  have h4 := rowsDet_append_comm [] (initial Z c) (initial X a ++ initial Y b) [] (by simp; omega)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, change_one,
    change_diagonal, h2, h3, one_mul] at h1
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.length_append,
    length_prefixCols] at h4
  rw [h1, triple_eq_rowsDet _ _ _ (by omega), triple_eq_rowsDet _ _ _ h, h4, ← mul_assoc, ← pow_add,
    Even.neg_one_pow, one_mul]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self c
  obtain rfl | hc := Nat.eq_zero_or_pos c
  · simp
  · refine ⟨c * (a + b) + k, ?_⟩
    rw [← h, show a + b + c - 1 = a + b + (c - 1) by omega, add_mul, mul_comm (c - 1), hk]
    ring

/-- Positivity is invariant under the twisted cyclic shift. -/
theorem isPositiveTriple_shift {P : Set K} (hP : IsSemifield P) (ε : K)
    (X Y Z : Fin m → Fin m → K) :
    IsPositiveTriple hP ε ((-1 : K) ^ (m - 1) • Z) X Y ↔ IsPositiveTriple hP ε X Y Z :=
  ⟨fun H a b c h => minor_shift X Y Z h ▸ H c a b (by omega), fun H c a b h =>
    (minor_shift X Y Z (by omega : a + b + c = m)).symm ▸ H a b c (by omega)⟩

private theorem minor_mulVec (ε : K) (X Y Z : Fin m → Fin m → K) (A : Matrix (Fin m) (Fin m) K)
    (hA : A.det ≠ 0) {a b c : ℕ} (h : a + b + c = m) :
    wedgeMinor ![fun r => A *ᵥ X r, fun r => A *ᵥ Y r, fun r => A *ᵥ Z r] ![a, b, c] / (A.det * ε) =
      wedgeMinor ![X, Y, Z] ![a, b, c] / ε := by
  have hm : ∀ (W : Fin m → Fin m → K) (n : ℕ),
      initial (fun r => A *ᵥ W r) n = (initial W n).map (A *ᵥ ·) := fun W n => by
    rw [initial, ← prefixCols_mul]
    rfl
  rw [triple_eq_rowsDet _ _ _ h, triple_eq_rowsDet _ _ _ h, hm, hm, hm, ← List.map_append,
    ← List.map_append, rowsDet_map_mulVec, mul_div_mul_left _ _ hA]

/-- A change of coordinates with determinant `d` multiplies the volume form by `1 / d`. -/
theorem isPositiveTriple_mulVec {P : Set K} (hP : IsSemifield P) (ε : K)
    (X Y Z : Fin m → Fin m → K) (A : Matrix (Fin m) (Fin m) K) (hA : A.det ≠ 0) :
    IsPositiveTriple hP (A.det * ε) (fun r => A *ᵥ X r) (fun r => A *ᵥ Y r) (fun r => A *ᵥ Z r) ↔
      IsPositiveTriple hP ε X Y Z :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h => by
    rw [minor_mulVec ε X Y Z A hA h]

/-- The affine flags of the tangents of a conic at increasing parameters are positive. -/
theorem isPositiveTriple_conic (hP : IsSemifield {x : ℝ | 0 < x}) (r s t : ℝ) (hrs : r < s)
    (hst : s < t) (F : ℝ → Fin 3 → Fin 3 → ℝ)
    (hF : ∀ x, F x = ![![1, x, x ^ 2], ![0, 1, 2 * x], ![0, 0, 1]]) :
    IsPositiveTriple hP 1 (F r) (F s) (F t) := by
  have h1 := sub_pos.2 hrs
  have h2 := sub_pos.2 hst
  have h3 := sub_pos.2 (hrs.trans hst)
  intro a b c h
  rw [div_one, triple_eq_rowsDet _ _ _ h, hF, hF, hF]
  obtain rfl : c = 3 - a - b := by omega
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 - a := by omega
  interval_cases a <;> interval_cases b <;>
    simp [rowsDet, rowsMatrix, initial, prefixCols, colVec, List.range_succ, det_fin_three]
  all_goals nlinarith [mul_pos h1 h1, mul_pos h2 h2, mul_pos h3 h3, mul_pos (mul_pos h1 h2) h3]

/-- In the plane the affine flags of three real numbers `r`, `s` and `t`, which consist of the
vectors `(1, r)`, `(1, s)` and `(1, t)` and the area form, are positive exactly when the numbers
increase. -/
theorem isPositiveTriple_plane (hP : IsSemifield {x : ℝ | 0 < x}) (r s t : ℝ)
    (F : ℝ → Fin 2 → Fin 2 → ℝ) (hF : ∀ x, F x = ![![1, x], ![0, 1]]) :
    IsPositiveTriple hP 1 (F r) (F s) (F t) ↔ r < s ∧ s < t := by
  constructor
  · intro H
    have h1 : 0 < wedgeMinor ![F r, F s, F t] ![1, 1, 0] / 1 := H 1 1 0 rfl
    have h2 : 0 < wedgeMinor ![F r, F s, F t] ![0, 1, 1] / 1 := H 0 1 1 rfl
    rw [triple_eq_rowsDet _ _ _ (show 1 + 1 + 0 = 2 from rfl), hF, hF, hF] at h1
    rw [triple_eq_rowsDet _ _ _ (show 0 + 1 + 1 = 2 from rfl), hF, hF, hF] at h2
    simp [rowsDet, rowsMatrix, initial, prefixCols, colVec, det_fin_two] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ a b c h
    have h3 := h1.trans h2
    rw [div_one, triple_eq_rowsDet _ _ _ h, hF, hF, hF]
    obtain rfl : c = 2 - a - b := by omega
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 - a := by omega
    interval_cases a <;> interval_cases b <;>
      simp [rowsDet, rowsMatrix, initial, prefixCols, colVec, List.range_succ, det_fin_two, h1, h2,
        h3]

/-! ### Positive configurations -/

/-- Two flags are a positive configuration when the functions of their edge are positive. -/
theorem isPositiveConfiguration_two {P : Set K} (hP : IsSemifield P) (ε : K)
    (X Y : Fin m → Fin m → K) : IsPositiveConfiguration hP ε ![X, Y] ↔
      ∀ a b : ℕ, a + b = m → wedgeMinor ![X, Y] ![a, b] / ε ∈ P := by
  have h2 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
  constructor
  · rintro ⟨T, hT, h, -⟩
    exact h 0 1 (mem_of_not_cross hT (by decide) fun x y _ => by simp only [Fin.lt_def]; omega)
  · intro h
    obtain ⟨T, hT, -⟩ := exists_triangulation (n := 2) ∅ (by simp)
    refine ⟨T, hT, fun i j hij => ?_, fun i j k hij hjk => ?_⟩
    · obtain ⟨rfl, rfl⟩ := h2 i j (hT.1 _ hij).1
      exact h
    · have h3 := h2 i j (hT.1 _ hij).1
      have h4 := h2 j k (hT.1 _ hjk).1
      exact absurd (h3.2.symm.trans h4.1) (by decide)

/-- Three flags are a positive configuration when they are a positive triple: the triangle has only
one triangulation. -/
theorem isPositiveConfiguration_three {P : Set K} (hP : IsSemifield P) (ε : K)
    (X Y Z : Fin m → Fin m → K) :
    IsPositiveConfiguration hP ε ![X, Y, Z] ↔ IsPositiveTriple hP ε X Y Z := by
  have h3 : ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 := by decide
  constructor
  · rintro ⟨T, hT, -, h⟩
    have hmem : ∀ i j : Fin 3, i < j → (i, j) ∈ T := fun i j hij =>
      mem_of_not_cross hT hij fun x y hxy => by
        have := (hT.1 _ hxy).1
        simp only [Fin.lt_def] at *
        omega
    exact h 0 1 2 (hmem _ _ (by decide)) (hmem _ _ (by decide)) (hmem _ _ (by decide))
  · intro h
    have H : ∀ i j k : Fin 3, i < j → j < k →
        IsPositiveTriple hP ε (![X, Y, Z] i) (![X, Y, Z] j) (![X, Y, Z] k) :=
          fun i j k hij hjk => by
      obtain ⟨rfl, rfl, rfl⟩ := h3 i j k hij hjk
      exact h
    obtain ⟨T, hT, -⟩ := exists_triangulation (n := 3) ∅ (by simp)
    exact ⟨T, hT, fun i j hij a b hab => pair_mem_of_triple H le_rfl (hT.1 _ hij).1 hab,
      fun i j k hij hjk _ => H i j k (hT.1 _ hij).1 (hT.1 _ hjk).1⟩

/-- A semifield in a field is what the lemmas on charts ask of the positive elements. -/
private theorem isPositivePart {P : Set K} (hP : IsSemifield P) : IsPositivePart P where
  one_mem := hP.1
  zero_notMem := hP.2.1
  add_mem {x y} hx hy := (hP.2.2.1 x hx y hy).1
  mul_mem {x y} hx hy := (hP.2.2.1 x hx y hy).2
  inv_mem {x} hx := hP.2.2.2 x hx

/-- The pairs and the triples suffice: a configuration is positive exactly when every two and every
three of its flags, taken in their order, have positive coordinates. -/
theorem isPositiveConfiguration_iff_pair_triple {n : ℕ} {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin n → Fin m → Fin m → K) : IsPositiveConfiguration hP ε X ↔
      (∀ i j, i < j → ∀ a b : ℕ, a + b = m → wedgeMinor ![X i, X j] ![a, b] / ε ∈ P) ∧
        ∀ i j k, i < j → j < k → IsPositiveTriple hP ε (X i) (X j) (X k) :=
  exists_chart_iff (isPositivePart hP) X

/-- In one chart, hence in any: positivity can be read off any one ideal triangulation of the
polygon. -/
theorem isPositiveConfiguration_iff_chart {n : ℕ} {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin n → Fin m → Fin m → K) {T : Set (Fin n × Fin n)} (hT : IsPolygonTriangulation T) :
    IsPositiveConfiguration hP ε X ↔
      (∀ i j, (i, j) ∈ T → ∀ a b : ℕ, a + b = m → wedgeMinor ![X i, X j] ![a, b] / ε ∈ P) ∧
        ∀ i j k, (i, j) ∈ T → (j, k) ∈ T → (i, k) ∈ T →
          IsPositiveTriple hP ε (X i) (X j) (X k) := by
  refine ⟨fun H => ?_, fun H => ⟨T, hT, H⟩⟩
  rw [isPositiveConfiguration_iff_pair_triple hP] at H
  exact ⟨fun i j h => H.1 i j (hT.1 _ h).1, fun i j k h h' _ =>
    H.2 i j k (hT.1 _ h).1 (hT.1 _ h').1⟩

/-- Positivity depends only on the functions of three flags. -/
private theorem configuration_congr {n : ℕ} {P : Set K} (hP : IsSemifield P) {ε δ : K}
    {X Y : Fin n → Fin m → Fin m → K} (h : ∀ i j k, ∀ a b c : ℕ, a + b + c = m →
      wedgeMinor ![X i, X j, X k] ![a, b, c] / ε = wedgeMinor ![Y i, Y j, Y k] ![a, b, c] / δ) :
    IsPositiveConfiguration hP ε X ↔ IsPositiveConfiguration hP δ Y := by
  have h2 : ∀ i j, ∀ a b : ℕ, a + b = m →
      wedgeMinor ![X i, X j] ![a, b] / ε = wedgeMinor ![Y i, Y j] ![a, b] / δ := by
    intro i j a b hab
    rw [← (wedgeMinor_pair _ _ (X j) hab).1, ← (wedgeMinor_pair _ _ (Y j) hab).1]
    exact h i j j a b 0 hab
  simp +contextual only [IsPositiveConfiguration, IsPositiveTriple, h, h2]

/-- Positivity depends only on the affine flags: in the frames that represent them, combinations of
the earlier vectors may be added to each vector. -/
theorem isPositiveConfiguration_change {n : ℕ} {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin n → Fin m → Fin m → K) (L : Fin n → Matrix (Fin m) (Fin m) K)
    (hL : ∀ i, (L i).IsLowerTriangular) (h1 : ∀ i r, L i r r = 1) :
    IsPositiveConfiguration hP ε (fun i r => ∑ s, L i r s • X i s) ↔
      IsPositiveConfiguration hP ε X :=
  configuration_congr hP fun i j k a b c h => by
    have hd : ∀ i a, diagProd (L i)ᵀ a = 1 := fun i a => by simp [diagProd, h1]
    have := minor_change ![X i, X j, X k] ![L i, L j, L k]
      (fun r => by fin_cases r; exacts [hL i, hL j, hL k]) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hd, one_mul] at this
    exact congrArg (· / ε) this

/-- Positivity depends only on the configuration: a change of coordinates with determinant `d`
multiplies the volume form by `1 / d`. -/
theorem isPositiveConfiguration_mulVec {n : ℕ} {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin n → Fin m → Fin m → K) (A : Matrix (Fin m) (Fin m) K) (hA : A.det ≠ 0) :
    IsPositiveConfiguration hP (A.det * ε) (fun i r => A *ᵥ X i r) ↔
      IsPositiveConfiguration hP ε X :=
  configuration_congr hP fun _ _ _ _ _ _ h => minor_mulVec ε _ _ _ A hA h

/-- The real numbers greater than zero are a semifield. -/
theorem isSemifield_real : IsSemifield {x : ℝ | 0 < x} :=
  ⟨one_pos (α := ℝ), lt_irrefl (0 : ℝ), fun _ hx _ hy => ⟨add_pos (α := ℝ) hx hy,
    mul_pos (α := ℝ) hx hy⟩, fun x hx => inv_pos.2 (show 0 < x from hx)⟩

/-- A finite field contains no semifield, as the multiples of `1` come back to zero. -/
theorem not_isSemifield_of_finite {K : Type} [Field K] [Finite K] (P : Set K) :
    ¬ IsSemifield P := fun h => by
  have hn : ∀ n : ℕ, ((n + 1 : ℕ) : K) ∈ P := fun n => by
    induction n with
    | zero => simpa using h.1
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (h.2.2.1 _ ih _ h.1).1
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
  exact h.2.1 (CharP.cast_eq_zero K (n + 1) ▸ hn n)

/-- For real flags it is sufficient to check the positivity of all pairs and triples (remark after
Definition 8.5 of the source). -/
theorem isPositiveConfiguration_real (hP : IsSemifield {x : ℝ | 0 < x}) {n : ℕ} (ε : ℝ)
    (X : Fin n → Fin m → Fin m → ℝ) :
    IsPositiveConfiguration hP ε X ↔
      (∀ i j, i < j → IsPositiveConfiguration hP ε ![X i, X j]) ∧
        ∀ i j k, i < j → j < k → IsPositiveConfiguration hP ε ![X i, X j, X k] := by
  simp only [isPositiveConfiguration_two, isPositiveConfiguration_three]
  exact isPositiveConfiguration_iff_pair_triple hP ε X

/-- In the plane the affine flags of a row of real numbers are a positive configuration exactly when
the numbers increase. -/
theorem isPositiveConfiguration_plane (hP : IsSemifield {x : ℝ | 0 < x}) {n : ℕ} (t : Fin n → ℝ)
    (F : ℝ → Fin 2 → Fin 2 → ℝ) (hF : ∀ x, F x = ![![1, x], ![0, 1]]) :
    IsPositiveConfiguration hP 1 (fun i => F (t i)) ↔ StrictMono t := by
  rw [isPositiveConfiguration_iff_pair_triple hP]
  constructor
  · intro H i j hij
    have h : 0 < wedgeMinor ![F (t i), F (t j)] ![1, 1] / 1 := H.1 i j hij 1 1 rfl
    rw [pair_eq_rowsDet _ _ (show 1 + 1 = 2 from rfl), hF, hF] at h
    simpa [rowsDet, rowsMatrix, initial, prefixCols, colVec, det_fin_two] using h
  · intro H
    refine ⟨fun i j hij a b h => ?_, fun i j k hij hjk =>
      (isPositiveTriple_plane hP _ _ _ F hF).2 ⟨H hij, H hjk⟩⟩
    rw [← (wedgeMinor_pair (F (t i)) (F (t j)) (F (t j + 1)) h).1]
    exact (isPositiveTriple_plane hP _ _ _ F hF).2 ⟨H hij, lt_add_one _⟩ a b 0 h

/-- The affine flags of the tangents of a conic at increasing parameters are a positive
configuration. -/
theorem isPositiveConfiguration_conic (hP : IsSemifield {x : ℝ | 0 < x}) {n : ℕ} (t : Fin n → ℝ)
    (ht : StrictMono t) (F : ℝ → Fin 3 → Fin 3 → ℝ)
    (hF : ∀ x, F x = ![![1, x, x ^ 2], ![0, 1, 2 * x], ![0, 0, 1]]) :
    IsPositiveConfiguration hP 1 (fun i => F (t i)) := by
  rw [isPositiveConfiguration_iff_pair_triple hP]
  refine ⟨fun i j hij a b h => ?_, fun i j k hij hjk =>
    isPositiveTriple_conic hP _ _ _ (ht hij) (ht hjk) F hF⟩
  rw [← (wedgeMinor_pair (F (t i)) (F (t j)) (F (t j + 1)) h).1]
  exact isPositiveTriple_conic hP _ _ _ (ht hij) (lt_add_one _) F hF a b 0 h

/-- Corollary 8.1 of the source: positivity is invariant under the twisted cyclic shift, which
takes the last flag to the beginning and multiplies its frame by `s_G = (-1)^(m - 1)`. -/
theorem isPositiveConfiguration_shift {n : ℕ} {P : Set K} (hP : IsSemifield P) (ε : K)
    (X : Fin (n + 1) → Fin m → Fin m → K) :
    IsPositiveConfiguration hP ε
        (Fin.cons ((-1 : K) ^ (m - 1) • X (Fin.last n)) (fun i => X i.castSucc) :
          Fin (n + 1) → Fin m → Fin m → K) ↔
      IsPositiveConfiguration hP ε X := by
  have hpair : ∀ (Y Z : Fin m → Fin m → K) {a b : ℕ}, a + b = m →
      wedgeMinor ![(-1 : K) ^ (m - 1) • Z, Y] ![b, a] = wedgeMinor ![Y, Z] ![a, b] :=
    fun Y Z a b h => by
      rw [← (wedgeMinor_pair Y Z Y h).2.1, ← (wedgeMinor_pair _ Y Y (by omega)).1]
      exact minor_shift Y Y Z (a := a) (b := 0) (c := b) (by omega)
  rw [isPositiveConfiguration_iff_pair_triple hP, isPositiveConfiguration_iff_pair_triple hP]
  constructor
  · rintro ⟨H2, H3⟩
    refine ⟨fun i j hij a b h => ?_, fun i j k hij hjk => ?_⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
      refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j hij
      · have := H2 0 i.succ (Fin.succ_pos i) b a (by omega)
        rwa [Fin.cons_zero, Fin.cons_succ, hpair _ _ h] at this
      · simpa using H2 i.succ j.succ (by simpa using hij) a b h
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hjk)
      refine Fin.lastCases (fun _ => ?_) (fun k hjk => ?_) k hjk
      · have := H3 0 i.succ j.succ (Fin.succ_pos i) (by simpa using hij)
        rwa [Fin.cons_zero, Fin.cons_succ, Fin.cons_succ, isPositiveTriple_shift] at this
      · simpa using H3 i.succ j.succ k.succ (by simpa using hij) (by simpa using hjk)
  · rintro ⟨H2, H3⟩
    refine ⟨fun i j hij a b h => ?_, fun i j k hij hjk => ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      refine Fin.cases (fun hij => ?_) (fun i hij => ?_) i hij
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hpair _ _ (by omega)]
        exact H2 _ _ (Fin.castSucc_lt_last j) _ _ (by omega)
      · simp only [Fin.cons_succ]
        exact H2 _ _ (by simpa using hij) _ _ h
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk)
      refine Fin.cases (fun hij => ?_) (fun i hij => ?_) i hij
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact (isPositiveTriple_shift hP _ _ _ _).2 (H3 _ _ _ (by simpa using hjk)
          (Fin.castSucc_lt_last k))
      · simp only [Fin.cons_succ]
        exact H3 _ _ _ (by simpa using hij) (by simpa using hjk)

/-- For the group `SL₂` over the real numbers the positive configurations are those of the pinned
group, where the pairs and triples in each triangulation have positive parameters in the torus and
in the unipotent group. -/
theorem isPositiveConfiguration_slTwo (hP : IsSemifield {x : ℝ | 0 < x}) {n : ℕ}
    (a : Fin n → SL(2, ℝ)) :
    IsPositiveConfiguration hP 1 (fun i r s => a i s r) ↔
      IsPositiveAffineConfiguration HopfAlgebra.SLTwo.pinning HopfAlgebra.SLTwo.opposite
        (fun i => QuotientGroup.mk (HopfAlgebra.SLTwo.pt (a i))) := by
  refine Iff.trans ?_ (SLTwo.isPositiveAffineConfiguration_iff_det a).symm
  have h1 : ∀ i, a i 0 0 * a i 1 1 - a i 0 1 * a i 1 0 = 1 := fun i =>
    (det_fin_two (a i : Matrix (Fin 2) (Fin 2) ℝ)).symm.trans (a i).2
  have h2 : ∀ i j, HopfAlgebra.SLTwo.det2 (HopfAlgebra.SLTwo.firstCol (a i))
      (HopfAlgebra.SLTwo.firstCol (a j)) = a i 0 0 * a j 1 0 - a i 1 0 * a j 0 0 := fun _ _ => rfl
  simp only [isPositiveConfiguration_iff_pair_triple hP, h2]
  constructor
  · intro H i j hij
    have h : 0 < wedgeMinor ![fun r s => a i s r, fun r s => a j s r] ![1, 1] / 1 :=
      H.1 i j hij 1 1 rfl
    rw [pair_eq_rowsDet _ _ (show 1 + 1 = 2 from rfl)] at h
    simpa [rowsDet, rowsMatrix, initial, prefixCols, colVec, det_fin_two] using h
  · refine fun H => ⟨fun i j hij b c h => ?_, fun i j k hij hjk b c d h => ?_⟩
    · rw [div_one, pair_eq_rowsDet _ _ h]
      have h3 := H i j hij
      have h4 := h1 i
      have h5 := h1 j
      obtain rfl : c = 2 - b := by omega
      have hb : b ≤ 2 := by omega
      interval_cases b <;>
        simp [rowsDet, rowsMatrix, initial, prefixCols, colVec, List.range_succ, det_fin_two] <;>
        linarith
    · rw [div_one, triple_eq_rowsDet _ _ _ h]
      have h3 := H i j hij
      have h4 := H j k hjk
      have h5 := H i k (hij.trans hjk)
      have h6 := h1 i
      have h7 := h1 j
      have h8 := h1 k
      obtain rfl : d = 2 - b - c := by omega
      have hb : b ≤ 2 := by omega
      have hc : c ≤ 2 - b := by omega
      interval_cases b <;> interval_cases c <;>
        simp [rowsDet, rowsMatrix, initial, prefixCols, colVec, List.range_succ, det_fin_two] <;>
        linarith

end Published2.AffineFlags.Sanity
