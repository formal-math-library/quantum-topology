/-
The flattened Rogers values of the three ordered tetrahedra of the gluing of the knot 5₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellOrder
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellSign
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Rate

/-!
# The flattened gluing of the knot `5₂`

With the first two vertices of the outer tetrahedra exchanged, the pairings of
`Canon.FiveTwo.gluing q` keep the order of the vertices on the faces and all three tetrahedra are
negative.  Every determinant of two vertices is a signed power of `q`; the same multiples of
`log q` are logarithms of their squares that agree on glued faces, and flatten the tetrahedra to
`(q², 0, 1)` and twice `(-q⁻³, 1, 0)`.  At a saddle the signed sum of their Rogers values is
`2π i ς`, so minus its real part is `2π Im ς`.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.isVertexOrder_gluing`
* `VolumeConjecture.Expansion.FiveTwo.exp_two_mul_edgeLog`
* `VolumeConjecture.Expansion.FiveTwo.facePairs_edgeLog`
* `VolumeConjecture.Expansion.FiveTwo.exists_flattening_gluing`
* `VolumeConjecture.Expansion.FiveTwo.exists_flattening_saddle`
-/

noncomputable section

open Complex RogersSheets
open scoped Real

open Canon.IdealTetrahedron (vecDet crossRatio)
open Canon.FiveTwo (IsShape IsSaddle gluing potential detExp tileNeighbour permTable)

namespace VolumeConjecture.Expansion.FiveTwo

/-- The first two vertices of the outer tetrahedra are exchanged. -/
def vertexOrder : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1, 1, Equiv.swap 0 1]

/-- The pairings keep the order of the vertices on their faces. -/
theorem isVertexOrder_gluing (q : ℂ) : IsVertexOrder (gluing q) vertexOrder := by
  show ∀ i a b c, b ≠ a → c ≠ a → (vertexOrder i).symm b < (vertexOrder i).symm c →
    (vertexOrder (tileNeighbour i a)).symm (permTable i a b) <
      (vertexOrder (tileNeighbour i a)).symm (permTable i a c)
  decide +kernel

/-- The multiple of `log q` at an edge of an ordered tetrahedron. -/
def edgeLog (q : ℂ) (i : Fin 3) (k l : Fin 4) : ℂ :=
  detExp i (vertexOrder i k) (vertexOrder i l) * log q

/-- It is half a logarithm of the square of the determinant of the two vertices. -/
theorem exp_two_mul_edgeLog {q : ℂ} (hq : IsShape q) (i : Fin 3) {k l : Fin 4} (hkl : k ≠ l) :
    exp (2 * edgeLog q i k l) =
      vecDet (orderedVertices (gluing q) vertexOrder i k)
        (orderedVertices (gluing q) vertexOrder i l) ^ 2 := by
  show _ = vecDet (Canon.FiveTwo.tileVertex q i (vertexOrder i k))
    (Canon.FiveTwo.tileVertex q i (vertexOrder i l)) ^ 2
  rw [Canon.FiveTwo.vecDet_tileVertex hq i ((vertexOrder i).injective.ne hkl), mul_pow,
    ← pow_mul, mul_comm _ 2, ← Int.cast_pow, pow_two (Canon.FiveTwo.detSign _ _ _),
    Canon.FiveTwo.detSign_mul_self, Int.cast_one, one_mul, edgeLog, ← mul_assoc,
    ← Nat.cast_ofNat, ← Nat.cast_mul, exp_nat_mul, exp_log hq.ne_zero]

/-- The logarithms agree on glued faces. -/
theorem facePairs_edgeLog (q : ℂ) (f : Fin 3 × Fin 4) :
    facePairs (edgeLog q f.1) f.2 =
      facePairs (edgeLog q (orderedPair (gluing q) vertexOrder f).1)
        (orderedPair (gluing q) vertexOrder f).2 := by
  let e : Fin 3 × Fin 4 → Fin 3 × Fin 4 := fun f =>
    (tileNeighbour f.1 (vertexOrder f.1 f.2),
      (vertexOrder (tileNeighbour f.1 (vertexOrder f.1 f.2))).symm
        (permTable f.1 (vertexOrder f.1 f.2) (vertexOrder f.1 f.2)))
  have h : ∀ f : Fin 3 × Fin 4, ∀ a b : Fin 3,
      detExp f.1 (vertexOrder f.1 (f.2.succAbove a)) (vertexOrder f.1 (f.2.succAbove b)) =
        detExp (e f).1 (vertexOrder (e f).1 ((e f).2.succAbove a))
          (vertexOrder (e f).1 ((e f).2.succAbove b)) := by
    decide +kernel
  show _ = facePairs (edgeLog q (e f).1) (e f).2
  funext j
  fin_cases j <;> exact congrArg (fun n : ℕ => (n : ℂ) * log q) (h f _ _)

/-- All three ordered tetrahedra are negative. -/
theorem cellSign_orderedVertices {q : ℂ} (hq : IsShape q) (i : Fin 3) :
    cellSign (orderedVertices (gluing q) vertexOrder i) = -1 := by
  have hp : ∀ i, Canon.FiveTwo.imSign (Canon.FiveTwo.crossExp (i, vertexOrder i),
      Canon.FiveTwo.crossSign (i, vertexOrder i)) = 1 := by decide +kernel
  have h := Canon.FiveTwo.imSign_mul_im_pos hq (Canon.FiveTwo.crossExp_mem (i, vertexOrder i))
  rw [hp, Int.cast_one, one_mul] at h
  have hv : Canon.IdealTetrahedron.IsIndependent (orderedVertices (gluing q) vertexOrder i) :=
    (Canon.FiveTwo.independent_tileVertex hq i).comp _ (vertexOrder i).injective
  rw [cellSign_eq_neg_sign_im_crossRatio hv]
  rw [show crossRatio (orderedVertices (gluing q) vertexOrder i 0)
      (orderedVertices (gluing q) vertexOrder i 1) (orderedVertices (gluing q) vertexOrder i 2)
      (orderedVertices (gluing q) vertexOrder i 3) = _ from
    Canon.FiveTwo.crossRatio_tileVertex hq (i, vertexOrder i), sign_pos h]
  decide

/-- The principal logarithms of the two shapes and their complements. -/
theorem log_shapes {q : ℂ} (hq : IsShape q) :
    log (q ^ 2) = 2 * log q ∧ log (1 - q ^ 2) = 3 * log q + π * I ∧
      log (-q ^ (-3 : ℤ)) = -(3 * log q) - π * I ∧
        log (1 - -q ^ (-3 : ℤ)) = -log q := by
  obtain ⟨h1, h2⟩ := hq.arg_mem
  have hπ := Real.pi_pos
  have hL : exp (log q) = q := exp_log hq.ne_zero
  have h2e : exp (2 * log q) = q ^ 2 := by rw [two_mul, exp_add, hL, sq]
  have h3e : exp (3 * log q) = q ^ 3 := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, exp_nat_mul, hL]
  have e1 : q ^ 2 = exp (2 * log q) := h2e.symm
  have e2 : 1 - q ^ 2 = exp (3 * log q + π * I) := by
    rw [exp_add, h3e, exp_pi_mul_I]; linear_combination hq.cube
  have e3 : -q ^ (-3 : ℤ) = exp (-(3 * log q) - π * I) := by
    rw [exp_sub, exp_neg, h3e, exp_pi_mul_I, div_neg, div_one, _root_.zpow_neg, zpow_ofNat]
  have e4 : 1 - -q ^ (-3 : ℤ) = exp (-log q) := by
    rw [exp_neg, hL, _root_.zpow_neg, zpow_ofNat]
    field_simp [hq.ne_zero]
    linear_combination hq.cube
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, log_exp] <;> simp [log_im] <;> linarith
  · rw [e2, log_exp] <;> simp [log_im] <;> linarith
  · rw [e3, log_exp] <;> simp [log_im] <;> linarith
  · rw [e4, log_exp] <;> simp [log_im] <;> linarith

/-- **The flattenings and their Rogers values.** -/
theorem exists_flattening_gluing {q : ℂ} (hq : IsShape q) :
    ∃ F : Fin 3 → FlattenedBloch.Flattening,
      (∀ i, (F i).logParam 0 =
          edgeLog q i 0 3 + edgeLog q i 1 2 - edgeLog q i 0 2 - edgeLog q i 1 3 ∧
        (F i).logParam 1 =
          edgeLog q i 0 2 + edgeLog q i 1 3 - edgeLog q i 0 1 - edgeLog q i 2 3) ∧
      ∑ i, (cellSign (orderedVertices (gluing q) vertexOrder i) : ℂ) * rogersTerm (F i) =
        principal (q ^ (-2 : ℤ)) -
          2 * (principal (-q ^ (-3 : ℤ)) + π * I / 2 * log (1 - -q ^ (-3 : ℤ))) := by
  obtain ⟨l2, l2', l3, l3'⟩ := log_shapes hq
  have him : (q ^ 2).im < 0 := by
    have h := Canon.FiveTwo.imSign_mul_im_pos hq
      (p := (2, 1)) (by decide)
    norm_num [Canon.FiveTwo.imSign, zpow_ofNat] at h
    exact h
  have him' : (-q ^ (-3 : ℤ)).im < 0 := by
    have h := Canon.FiveTwo.imSign_mul_im_pos hq
      (p := (-3, -1)) (by decide)
    norm_num [Canon.FiveTwo.imSign] at h ⊢
    exact h
  have hmem : ∀ {z : ℂ}, z.im < 0 → z ≠ 0 ∧ z ≠ 1 := fun h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  let Z : PreBloch.Shape := ⟨q ^ 2, hmem him⟩
  let W : PreBloch.Shape := ⟨-q ^ (-3 : ℤ), hmem him'⟩
  let A : FlattenedBloch.Flattening := ⟨W, 1, 0⟩
  let B : FlattenedBloch.Flattening := ⟨Z, 0, 1⟩
  have hA : A.logParam 0 = ((-3 : ℤ) : ℂ) * log q ∧ A.logParam 1 = ((1 : ℤ) : ℂ) * log q := by
    simp only [FlattenedBloch.Flattening.logParam, A, W, Matrix.cons_val_zero,
      Matrix.cons_val_one, l3, l3']
    constructor <;> push_cast <;> ring
  have hB : B.logParam 0 = ((2 : ℤ) : ℂ) * log q ∧ B.logParam 1 = ((-3 : ℤ) : ℂ) * log q := by
    simp only [FlattenedBloch.Flattening.logParam, B, Z, Matrix.cons_val_zero,
      Matrix.cons_val_one, l2, l2']
    constructor <;> push_cast <;> ring
  refine ⟨![A, B, A], fun i => ?_, ?_⟩
  · have hn : ∀ i, ((detExp i (vertexOrder i 0) (vertexOrder i 3) : ℤ) +
          detExp i (vertexOrder i 1) (vertexOrder i 2) -
          detExp i (vertexOrder i 0) (vertexOrder i 2) -
          detExp i (vertexOrder i 1) (vertexOrder i 3) = ![-3, 2, -3] i) ∧
        ((detExp i (vertexOrder i 0) (vertexOrder i 2) : ℤ) +
          detExp i (vertexOrder i 1) (vertexOrder i 3) -
          detExp i (vertexOrder i 0) (vertexOrder i 1) -
          detExp i (vertexOrder i 2) (vertexOrder i 3) = ![1, -3, 1] i) := by decide +kernel
    obtain ⟨h0, h1⟩ := hn i
    simp only [edgeLog, ← add_mul, ← sub_mul]
    have h0' := congrArg (Int.cast : ℤ → ℂ) h0
    have h1' := congrArg (Int.cast : ℤ → ℂ) h1
    push_cast at h0' h1'
    rw [h0', h1']
    fin_cases i
    exacts [hA, hB, hA]
  · rw [show q ^ (-2 : ℤ) = (q ^ 2)⁻¹ by rw [_root_.zpow_neg, zpow_ofNat], principal_inv him]
    simp only [Fin.sum_univ_three, cellSign_orderedVertices hq, rogersTerm, principal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A, B, Z, W]
    push_cast
    ring

/-- **At a saddle the signed sum of the Rogers values is `2π i ς`**, so minus its real part is
`2π Im ς`. -/
theorem exists_flattening_saddle {t₀ u₀ : ℂ} (hs : IsSaddle t₀ u₀) :
    ∃ F : Fin 3 → FlattenedBloch.Flattening,
      (∀ i, (F i).logParam 0 =
          edgeLog (exp (-(π * I * t₀))) i 0 3 + edgeLog (exp (-(π * I * t₀))) i 1 2 -
            edgeLog (exp (-(π * I * t₀))) i 0 2 - edgeLog (exp (-(π * I * t₀))) i 1 3 ∧
        (F i).logParam 1 =
          edgeLog (exp (-(π * I * t₀))) i 0 2 + edgeLog (exp (-(π * I * t₀))) i 1 3 -
            edgeLog (exp (-(π * I * t₀))) i 0 1 - edgeLog (exp (-(π * I * t₀))) i 2 3) ∧
      ∑ i, (cellSign (orderedVertices (gluing (exp (-(π * I * t₀)))) vertexOrder i) : ℂ) *
          rogersTerm (F i) = 2 * π * I * (potential t₀ u₀ - 3 * π * I / 8) ∧
      -(∑ i, (cellSign (orderedVertices (gluing (exp (-(π * I * t₀)))) vertexOrder i) : ℂ) *
          rogersTerm (F i)).re = 2 * π * (potential t₀ u₀ - 3 * π * I / 8).im := by
  obtain ⟨F, hF, hsum⟩ := exists_flattening_gluing hs.isShape.1
  rw [← two_pi_I_mul_rate hs] at hsum
  refine ⟨F, hF, hsum, ?_⟩
  rw [hsum]
  simp

end VolumeConjecture.Expansion.FiveTwo

end
