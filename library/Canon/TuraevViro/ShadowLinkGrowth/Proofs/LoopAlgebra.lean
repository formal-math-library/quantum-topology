/-
Orthogonality of the tetrahedral coefficients and the algebra of the loop operators.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MoveIdentities
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralRecurrence

/-!
# The algebra of the loops on a sphere with three punctures

The identity of the five tetrahedra with an edge of colour `0` is the orthogonality of the
tetrahedral coefficients.  With it the loops about the punctures are self-adjoint for the weights
of the triples, the loop of colour `0` is the identity on the admissible triples, two loops about
one puncture fuse and loops about different punctures commute.

## Main results

* `TuraevViro.ShadowLink.sum_tetrahedronTerm_mul`: orthogonality.
* `TuraevViro.ShadowLink.sum_tripleWeight_mul_loopOp`: self-adjointness.
* `TuraevViro.ShadowLink.loopOp_loopOp`,
  `TuraevViro.ShadowLink.loopOp_comm`, `TuraevViro.ShadowLink.loopOp_unitVec`.
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- The value of the colour `0`. -/
@[simp]
theorem zeroColour_val : (zeroColour : Colour r).1 = 0 := rfl

/-- The colours are at most `r - 2`. -/
theorem colour_le (a : Colour r) : a.1 ≤ r - 2 :=
  mem_Iic.1 (mem_filter.1 a.2).1

/-- The trihedral coefficient of an admissible triple is not zero. -/
theorem thetaCoefficient_ne_zero (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    {i j k : ℕ} (h : IsAdmissibleTriple r i j k) : thetaCoefficient q i j k ≠ 0 := by
  obtain ⟨⟨hi, hj, hk⟩, ⟨h₁, h₂, h₃⟩, -, h₄⟩ := h
  have hf : ∀ n, n < r → Canon.qFactorial q n ≠ 0 := fun n hn => qFactorial_ne_zero_of_lt q hz hn
  rw [thetaCoefficient]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> exact hf _ (by omega)
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact hf _ (by omega)

/-- The weight of a colour is not zero. -/
theorem colorWeight_ne_zero (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (a : Colour r) : colorWeight q a.1 ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (hz (a.1 + 1) (Nat.succ_pos _) (by have := colour_le a; omega))

open Classical in
/-- The reciprocal trihedral coefficient is not zero exactly on admissible triples. -/
theorem triangleInv_ne_zero_iff (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    {i j k : ℕ} : triangleInv r q i j k ≠ 0 ↔ IsAdmissibleTriple r i j k :=
  ⟨isAdmissibleTriple_of_triangleInv_ne_zero, fun h => by
    rw [triangleInv, if_pos h]
    exact inv_ne_zero (thetaCoefficient_ne_zero hr hz h)⟩

open Classical in
/-- The triangle with an edge of colour `0`. -/
theorem triangleInv_zero (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (a b : Colour r) :
    triangleInv r q 0 a.1 b.1 = if a = b then (colorWeight q a.1)⁻¹ else 0 := by
  rw [triangleInv]
  by_cases hab : a = b
  · subst hab
    have ha := colour_le a
    rw [if_pos ⟨⟨Nat.zero_le _, ha, ha⟩, ⟨by omega, by omega, by omega⟩, ⟨a.1, by omega⟩,
      by omega⟩, if_pos rfl, inv_inj, thetaCoefficient, show (0 + a.1 + a.1) / 2 = a.1 by omega,
      show (0 + a.1 - a.1) / 2 = 0 by omega, show (a.1 + a.1 - 0) / 2 = a.1 by omega,
      show (a.1 + 0 - a.1) / 2 = 0 by omega, qFactorial_add_one, colorWeight, Nat.cast_succ]
    have hf : Canon.qFactorial q a.1 ≠ 0 := qFactorial_ne_zero_of_lt q hz (by omega)
    simp only [show Canon.qFactorial q 0 = 1 by simp [Canon.qFactorial]]
    field_simp
  · rw [if_neg hab, if_neg]
    rintro ⟨-, ⟨h₁, -, h₃⟩, -, -⟩
    exact hab (Subtype.ext (by omega))

/-- A tetrahedron with an edge of colour `0` against its triangle. -/
theorem triangleInv_mul_tetrahedronTerm_zero (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0) (a b d : Colour r) :
    triangleInv r q a.1 b.1 d.1 * tetrahedronTerm r q 0 a.1 a.1 d.1 b.1 b.1 =
      if triangleInv r q a.1 b.1 d.1 ≠ 0 then 1 else 0 := by
  by_cases h : triangleInv r q a.1 b.1 d.1 = 0
  · simp [h]
  rw [if_pos h]
  have hadm := isAdmissibleTriple_of_triangleInv_ne_zero h
  have ha := colour_le a
  have hb := colour_le b
  have hs : IsAdmissibleSextuple r a.1 0 a.1 b.1 d.1 b.1 := by
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at hadm ⊢
    omega
  rw [tetrahedronTerm_swap12, tetrahedronTerm, if_pos hs,
    tetrahedralCoefficient_eq_theta q hz hs (Nat.add_zero _).symm (Nat.zero_add _).symm,
    triangleInv, if_pos hadm, inv_mul_cancel₀ (thetaCoefficient_ne_zero hr hz hadm)]

/-- The exchange of two opposite edges by a half turn. -/
theorem tetrahedronTerm_turn (a b c d e f : ℕ) :
    tetrahedronTerm r q a b c d e f = tetrahedronTerm r q d b f a e c := by
  have h := tetrahedronTerm_perm (r := r) (q := q)
    (e := ![![0, a, b, f], ![a, 0, c, e], ![b, c, 0, d], ![f, e, d, 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (Equiv.swap 0 2 * Equiv.swap 1 3)
  simpa [Equiv.swap_apply_def] using h.symm

variable {K : ℂ}

open Classical in
/-- **Orthogonality**: two tetrahedra that differ in an edge, summed over the opposite edge. -/
theorem sum_tetrahedronTerm_mul (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q K) (a a' b c e f : Colour r) :
    ∑ x : Colour r, colorWeight q x.1 *
          (triangleInv r q b.1 c.1 x.1 * triangleInv r q e.1 f.1 x.1) *
        (tetrahedronTerm r q a.1 b.1 e.1 x.1 f.1 c.1 *
          tetrahedronTerm r q a'.1 b.1 e.1 x.1 f.1 c.1) =
      if a = a' then (colorWeight q a.1)⁻¹ * (tetrahedronTerm r q 0 a.1 a.1 e.1 b.1 b.1 *
        tetrahedronTerm r q 0 a.1 a.1 f.1 c.1 c.1) else 0 := by
  have h := H.pentagon zeroColour a b c a' b c e f
  simp only [zeroColour_val] at h
  rw [triangleInv_zero hr hz a a'] at h
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (h.trans ?_)
  · have h0 := triangleInv_mul_tetrahedronTerm_zero hr hz b c x
    by_cases hb : triangleInv r q b.1 c.1 x.1 = 0
    · simp [hb]
    rw [if_pos hb] at h0
    linear_combination (-(colorWeight q x.1) * triangleInv r q b.1 c.1 x.1 *
      triangleInv r q e.1 f.1 x.1 * tetrahedronTerm r q a.1 b.1 e.1 x.1 f.1 c.1 *
      tetrahedronTerm r q a'.1 b.1 e.1 x.1 f.1 c.1) * h0
  · split_ifs with ha
    · subst ha
      ring
    · ring

open Classical in
/-- Orthogonality for a variable first edge, with the two triangles of the fixed colours. -/
theorem sum_tetrahedronTerm_mul_first (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q K) (y y' x₁ p b' s : Colour r) :
    ∑ b : Colour r, colorWeight q b.1 *
        (triangleInv r q x₁.1 b.1 p.1 * triangleInv r q b.1 b'.1 s.1) *
        (tetrahedronTerm r q b.1 x₁.1 p.1 y.1 s.1 b'.1 *
          tetrahedronTerm r q b.1 x₁.1 p.1 y'.1 s.1 b'.1) *
        (triangleInv r q x₁.1 b'.1 y.1 * triangleInv r q p.1 s.1 y.1) =
      if y = y' ∧ triangleInv r q x₁.1 b'.1 y.1 ≠ 0 ∧ triangleInv r q p.1 s.1 y.1 ≠ 0 then
        (colorWeight q y.1)⁻¹ else 0 := by
  rw [← sum_mul, sum_congr rfl fun b _ => show colorWeight q b.1 *
      (triangleInv r q x₁.1 b.1 p.1 * triangleInv r q b.1 b'.1 s.1) *
      (tetrahedronTerm r q b.1 x₁.1 p.1 y.1 s.1 b'.1 *
        tetrahedronTerm r q b.1 x₁.1 p.1 y'.1 s.1 b'.1) =
      colorWeight q b.1 * (triangleInv r q x₁.1 p.1 b.1 * triangleInv r q b'.1 s.1 b.1) *
      (tetrahedronTerm r q y.1 x₁.1 b'.1 b.1 s.1 p.1 *
        tetrahedronTerm r q y'.1 x₁.1 b'.1 b.1 s.1 p.1) by
    rw [tetrahedronTerm_turn b.1, tetrahedronTerm_turn b.1, triangleInv_swap x₁.1 p.1,
      triangleInv_rotate p.1, triangleInv_rotate b'.1 s.1, triangleInv_rotate s.1],
    sum_tetrahedronTerm_mul hr hz H]
  by_cases hy : y = y'
  · subst hy
    have h1 := triangleInv_mul_tetrahedronTerm_zero hr hz y x₁ b'
    have h2 := triangleInv_mul_tetrahedronTerm_zero hr hz y p s
    have e1 : triangleInv r q x₁.1 b'.1 y.1 = triangleInv r q y.1 x₁.1 b'.1 :=
      (triangleInv_rotate ..).symm
    have e2 : triangleInv r q p.1 s.1 y.1 = triangleInv r q y.1 p.1 s.1 :=
      (triangleInv_rotate ..).symm
    simp only [e1, e2, true_and, if_true]
    by_cases g1 : triangleInv r q y.1 x₁.1 b'.1 = 0
    · simp [g1]
    by_cases g2 : triangleInv r q y.1 p.1 s.1 = 0
    · simp [g2]
    rw [if_pos g1] at h1
    rw [if_pos g2] at h2
    rw [if_pos ⟨g1, g2⟩]
    linear_combination (colorWeight q y.1)⁻¹ *
      (triangleInv r q y.1 p.1 s.1 * tetrahedronTerm r q 0 y.1 y.1 s.1 p.1 p.1) * h1 +
      (colorWeight q y.1)⁻¹ * h2
  · simp [hy]

/-- The weight of a triple from any place. -/
theorem tripleWeight_eq (x : Fin 3 → Colour r) (j : Fin 3) :
    tripleWeight q x = colorWeight q (x j).1 * colorWeight q (x (j + 1)).1 *
      colorWeight q (x (j + 2)).1 *
      triangleInv r q (x j).1 (x (j + 1)).1 (x (j + 2)).1 ^ 2 := by
  rw [tripleWeight, Fin.prod_univ_three, triInv]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, Fin.reduceAdd]
  · rw [triangleInv_rotate (x 0).1]
    ring
  · rw [triangleInv_rotate (x 2).1]
    ring

/-- The values of a triple with two entries replaced. -/
theorem update_update_apply (x : Fin 3 → Colour r) (j : Fin 3) (b c : Colour r) :
    Function.update (Function.update x (j + 1) b) (j + 2) c j = x j ∧
      Function.update (Function.update x (j + 1) b) (j + 2) c (j + 1) = b ∧
      Function.update (Function.update x (j + 1) b) (j + 2) c (j + 2) = c := by
  have h1 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have h2 : j ≠ j + 1 := by fin_cases j <;> decide
  have h3 : j ≠ j + 2 := by fin_cases j <;> decide
  simp [h1, h2, h3]

/-- A triple is its three entries. -/
theorem update_update_update (x : Fin 3 → Colour r) (j : Fin 3) (b c : Colour r) :
    Function.update (Function.update (Function.update (Function.update x (j + 1) b) (j + 2) c)
      (j + 1) (x (j + 1))) (j + 2) (x (j + 2)) = x := by
  have h1 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  funext n
  by_cases hn2 : n = j + 2
  · subst hn2; simp
  by_cases hn1 : n = j + 1
  · subst hn1; simp [h1]
  simp [hn1, hn2]

/-- The replacement of the other two entries, exchanged with the entries. -/
def swapTriple (j : Fin 3) :
    (Fin 3 → Colour r) × Colour r × Colour r ≃ (Fin 3 → Colour r) × Colour r × Colour r where
  toFun u := (Function.update (Function.update u.1 (j + 1) u.2.1) (j + 2) u.2.2,
    u.1 (j + 1), u.1 (j + 2))
  invFun u := (Function.update (Function.update u.1 (j + 1) u.2.1) (j + 2) u.2.2,
    u.1 (j + 1), u.1 (j + 2))
  left_inv u := by
    obtain ⟨x, b, c⟩ := u
    obtain ⟨-, hb, hc⟩ := update_update_apply x j b c
    simp only [hb, hc, update_update_update]
  right_inv u := by
    obtain ⟨x, b, c⟩ := u
    obtain ⟨-, hb, hc⟩ := update_update_apply x j b c
    simp only [hb, hc, update_update_update]

/-- **The loops are self-adjoint** for the weights of the triples. -/
theorem sum_tripleWeight_mul_loopOp (j : Fin 3) (p : Colour r)
    (f g : (Fin 3 → Colour r) → ℂ) :
    ∑ x, tripleWeight q x * g x * loopOp q j p f x =
      ∑ x, tripleWeight q x * loopOp q j p g x * f x := by
  simp only [loopOp, mul_sum, sum_mul, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swapTriple j) _ _ fun u => ?_
  obtain ⟨x, b, c⟩ := u
  obtain ⟨h0, hb, hc⟩ := update_update_apply x j b c
  simp only [swapTriple,
    Equiv.coe_fn_mk, update_update_update, tripleWeight_eq _ j, h0, hb, hc]
  rw [tetrahedronTerm_swap23 (x j).1 (x (j + 1)).1, triangleInv_swap b.1 (x (j + 1)).1,
    triangleInv_swap c.1 (x (j + 2)).1]
  ring

/-- A pair of tetrahedra on a common triangle, squared, as a double sum over three round an
edge. -/
theorem sq_pair_eq (H : HasMoveIdentities r q K) (x₀ x₁ x₂ b c p b' c' s : Colour r) :
    triangleInv r q x₀.1 b.1 c.1 ^ 2 *
        tetrahedronTerm r q x₀.1 x₁.1 x₂.1 p.1 c.1 b.1 ^ 2 *
        tetrahedronTerm r q x₀.1 b.1 c.1 s.1 c'.1 b'.1 ^ 2 =
      ∑ y : Colour r, ∑ y' : Colour r, colorWeight q y.1 * colorWeight q y'.1 *
        (tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y.1 c'.1 b'.1 *
          tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y'.1 c'.1 b'.1) *
        ((tetrahedronTerm r q b.1 x₁.1 p.1 y.1 s.1 b'.1 *
            tetrahedronTerm r q b.1 x₁.1 p.1 y'.1 s.1 b'.1) *
          (tetrahedronTerm r q c.1 x₂.1 p.1 y.1 s.1 c'.1 *
            tetrahedronTerm r q c.1 x₂.1 p.1 y'.1 s.1 c'.1)) *
        ((triangleInv r q x₁.1 b'.1 y.1 * triangleInv r q x₂.1 c'.1 y.1 *
            triangleInv r q p.1 s.1 y.1) *
          (triangleInv r q x₁.1 b'.1 y'.1 * triangleInv r q x₂.1 c'.1 y'.1 *
            triangleInv r q p.1 s.1 y'.1)) := by
  have h := H.pentagon x₀ b x₁ b' c x₂ c' p s
  rw [sq, sq, sq, show ∀ u v w : ℂ, u * u * (v * v) * (w * w) = (v * w * u) * (v * w * u) from
    fun u v w => by ring, show tetrahedronTerm r q x₀.1 x₁.1 x₂.1 p.1 c.1 b.1 =
      tetrahedronTerm r q x₀.1 b.1 c.1 p.1 x₂.1 x₁.1 from tetrahedronTerm_swap23 .., ← h,
    sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  ring

open Classical in
/-- **Fusion**: two loops about one puncture are the loops of the colours of their product. -/
theorem loopOp_loopOp (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q K) (j : Fin 3) (p s : Colour r) (f : (Fin 3 → Colour r) → ℂ)
    (x : Fin 3 → Colour r) :
    loopOp q j p (loopOp q j s f) x =
      ∑ u ∈ univ.filter (fun u : Colour r => IsAdmissibleTriple r p.1 s.1 u.1),
        loopOp q j u f x := by
  set x₀ := x j
  set x₁ := x (j + 1)
  set x₂ := x (j + 2)
  have hupd : ∀ b c b' c' : Colour r,
      Function.update (Function.update (Function.update (Function.update x (j + 1) b) (j + 2) c)
        (j + 1) b') (j + 2) c' = Function.update (Function.update x (j + 1) b') (j + 2) c' := by
    intro b c b' c'
    funext n
    by_cases hn2 : n = j + 2
    · subst hn2; simp
    by_cases hn1 : n = j + 1
    · subst hn1; simp [hn2]
    simp [hn1, hn2]
  simp only [loopOp, mul_sum, (update_update_apply x j _ _).1, (update_update_apply x j _ _).2.1,
    (update_update_apply x j _ _).2.2, hupd]
  have swap : ∀ F : Colour r → Colour r → Colour r → Colour r → ℂ,
      ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := fun F =>
    sum_comm_cycle.trans (sum_congr rfl fun _ _ => sum_comm_cycle)
  rw [swap]
  conv_rhs => rw [sum_comm_cycle, sum_comm_cycle]
  refine sum_congr rfl fun b' _ => sum_congr rfl fun c' _ => ?_
  set A := colorWeight q b'.1 * colorWeight q c'.1 * triangleInv r q x₀.1 b'.1 c'.1 ^ 2 *
    f (Function.update (Function.update x (j + 1) b') (j + 2) c')
  calc _ = ∑ b : Colour r, ∑ c : Colour r, A * (colorWeight q b.1 * colorWeight q c.1 *
        (triangleInv r q x₁.1 b.1 p.1 * triangleInv r q b.1 b'.1 s.1) *
        (triangleInv r q x₂.1 c.1 p.1 * triangleInv r q c.1 c'.1 s.1) *
        (triangleInv r q x₀.1 b.1 c.1 ^ 2 *
          tetrahedronTerm r q x₀.1 x₁.1 x₂.1 p.1 c.1 b.1 ^ 2 *
          tetrahedronTerm r q x₀.1 b.1 c.1 s.1 c'.1 b'.1 ^ 2)) :=
        sum_congr rfl fun b _ => sum_congr rfl fun c _ => by simp only [A]; ring
    _ = ∑ y : Colour r, ∑ y' : Colour r, A * colorWeight q y.1 * colorWeight q y'.1 *
        (tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y.1 c'.1 b'.1 *
          tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y'.1 c'.1 b'.1) *
        (triangleInv r q x₁.1 b'.1 y'.1 * triangleInv r q x₂.1 c'.1 y'.1 *
            triangleInv r q p.1 s.1 y'.1) *
        ((∑ b : Colour r, colorWeight q b.1 *
            (triangleInv r q x₁.1 b.1 p.1 * triangleInv r q b.1 b'.1 s.1) *
            (tetrahedronTerm r q b.1 x₁.1 p.1 y.1 s.1 b'.1 *
              tetrahedronTerm r q b.1 x₁.1 p.1 y'.1 s.1 b'.1) *
            (triangleInv r q x₁.1 b'.1 y.1 * triangleInv r q p.1 s.1 y.1)) *
          ∑ c : Colour r, colorWeight q c.1 *
            (triangleInv r q x₂.1 c.1 p.1 * triangleInv r q c.1 c'.1 s.1) *
            (tetrahedronTerm r q c.1 x₂.1 p.1 y.1 s.1 c'.1 *
              tetrahedronTerm r q c.1 x₂.1 p.1 y'.1 s.1 c'.1) *
            triangleInv r q x₂.1 c'.1 y.1) := by
        simp only [sq_pair_eq H x₀ x₁ x₂ _ _ p b' c' s]
        simp only [sum_mul_sum]
        simp only [mul_sum]
        rw [swap]
        exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => sum_congr rfl fun b _ =>
          sum_congr rfl fun c _ => by ring
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      simp only [sum_tetrahedronTerm_mul_first hr hz H]
      rw [sum_eq_single y (fun y' _ hy' => by simp [Ne.symm hy']) (by simp)]
      by_cases hu : IsAdmissibleTriple r p.1 s.1 y.1
      · have hps := (triangleInv_ne_zero_iff hr hz).2 hu
        rw [if_pos hu]
        by_cases h1 : triangleInv r q x₁.1 b'.1 y.1 = 0
        · simp [h1, x₁]
        rw [if_pos ⟨rfl, h1, hps⟩]
        have h2 := sum_tetrahedronTerm_mul_first hr hz H y y x₂ p c' s
        simp only [← sum_mul, ← mul_assoc (b := triangleInv r q x₂.1 c'.1 y.1)] at h2
        by_cases g2 : triangleInv r q x₂.1 c'.1 y.1 = 0
        · simp [g2, x₂]
        rw [if_pos (by simp [g2, hps])] at h2
        have hy := colorWeight_ne_zero hr hz y
        rw [← sum_mul]
        simp only [A]
        field_simp at h2 ⊢
        linear_combination (tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y.1 c'.1 b'.1 ^ 2 *
          triangleInv r q x₁.1 b'.1 y.1 * triangleInv r q x₂.1 c'.1 y.1 * colorWeight q b'.1 *
          colorWeight q c'.1 * triangleInv r q x₀.1 b'.1 c'.1 ^ 2 *
          f (Function.update (Function.update x (j + 1) b') (j + 2) c')) * h2
      · rw [if_neg hu]
        have hps : triangleInv r q p.1 s.1 y.1 = 0 := by
          by_contra h
          exact hu (isAdmissibleTriple_of_triangleInv_ne_zero h)
        simp [hps]

/-- The sum at the heart of the exchange of two loops. -/
theorem loop_pair_sum (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q K) (x₀ x₁ x₂ p s z₀ z₁ z₂ : Colour r) :
    ∑ c : Colour r, colorWeight q c.1 * triangleInv r q x₀.1 z₁.1 c.1 ^ 2 *
        (triangleInv r q x₂.1 c.1 p.1 * triangleInv r q c.1 z₂.1 s.1) *
        (tetrahedronTerm r q x₀.1 x₁.1 x₂.1 p.1 c.1 z₁.1 ^ 2 *
          tetrahedronTerm r q z₁.1 c.1 x₀.1 s.1 z₀.1 z₂.1 ^ 2) =
      ∑ y : Colour r, colorWeight q y.1 * triangleInv r q x₁.1 y.1 z₀.1 ^ 2 *
        (triangleInv r q x₂.1 y.1 s.1 * triangleInv r q y.1 z₂.1 p.1) *
        (tetrahedronTerm r q x₁.1 x₂.1 x₀.1 s.1 z₀.1 y.1 ^ 2 *
          tetrahedronTerm r q z₀.1 x₁.1 y.1 p.1 z₂.1 z₁.1 ^ 2) := by
  have hswap : ∀ a b c : ℕ, triangleInv r q a b c = triangleInv r q a c b := fun a b c => by
    rw [triangleInv_rotate a, triangleInv_swap b, triangleInv_rotate c, triangleInv_rotate b]
  have hL : ∀ c : Colour r, tetrahedronTerm r q z₁.1 c.1 x₀.1 s.1 z₀.1 z₂.1 =
      tetrahedronTerm r q x₀.1 z₁.1 c.1 z₂.1 s.1 z₀.1 := fun c => by
    rw [tetrahedronTerm_swap01 z₁.1, tetrahedronTerm_swap12 z₁.1]
  have hR₁ : ∀ y : Colour r, tetrahedronTerm r q x₁.1 x₂.1 x₀.1 s.1 z₀.1 y.1 =
      tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y.1 s.1 z₀.1 := fun y => by
    rw [tetrahedronTerm_swap12 x₁.1, tetrahedronTerm_swap01 x₂.1, tetrahedronTerm_swap12 x₂.1,
      tetrahedronTerm_swap01 x₀.1]
  have hR₂ : ∀ y : Colour r, tetrahedronTerm r q z₀.1 x₁.1 y.1 p.1 z₂.1 z₁.1 =
      tetrahedronTerm r q z₁.1 x₁.1 p.1 y.1 z₂.1 z₀.1 := fun y => by
    rw [tetrahedronTerm_turn, tetrahedronTerm_swap12 p.1, tetrahedronTerm_swap01 x₁.1,
      tetrahedronTerm_swap12 x₁.1]
  calc _ = ∑ c : Colour r, colorWeight q c.1 *
        (triangleInv r q x₂.1 c.1 p.1 * triangleInv r q c.1 s.1 z₂.1) *
        (triangleInv r q x₀.1 z₁.1 c.1 ^ 2 *
          tetrahedronTerm r q x₀.1 x₁.1 x₂.1 p.1 c.1 z₁.1 ^ 2 *
          tetrahedronTerm r q x₀.1 z₁.1 c.1 z₂.1 s.1 z₀.1 ^ 2) :=
        sum_congr rfl fun c _ => by rw [hL c, hswap c.1 z₂.1]; ring
    _ = ∑ y : Colour r, ∑ y' : Colour r, colorWeight q y.1 * colorWeight q y'.1 *
        (tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y.1 s.1 z₀.1 *
          tetrahedronTerm r q x₀.1 x₁.1 x₂.1 y'.1 s.1 z₀.1) *
        (tetrahedronTerm r q z₁.1 x₁.1 p.1 y.1 z₂.1 z₀.1 *
          tetrahedronTerm r q z₁.1 x₁.1 p.1 y'.1 z₂.1 z₀.1) *
        (triangleInv r q x₁.1 z₀.1 y.1 * (triangleInv r q x₁.1 z₀.1 y'.1 *
          triangleInv r q x₂.1 s.1 y'.1 * triangleInv r q p.1 z₂.1 y'.1)) *
        ∑ c : Colour r, colorWeight q c.1 *
          (triangleInv r q x₂.1 c.1 p.1 * triangleInv r q c.1 s.1 z₂.1) *
          (tetrahedronTerm r q c.1 x₂.1 p.1 y.1 z₂.1 s.1 *
            tetrahedronTerm r q c.1 x₂.1 p.1 y'.1 z₂.1 s.1) *
          (triangleInv r q x₂.1 s.1 y.1 * triangleInv r q p.1 z₂.1 y.1) := by
        simp only [sq_pair_eq H x₀ x₁ x₂ z₁ _ p z₀ s z₂, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y' _ => sum_congr rfl fun c _ => by ring
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      simp only [sum_tetrahedronTerm_mul_first hr hz H]
      rw [sum_eq_single y (fun y' _ hy' => by simp [Ne.symm hy']) (by simp), hR₁, hR₂,
        hswap x₁.1 y.1, hswap x₂.1 y.1, ← triangleInv_rotate p.1 y.1 z₂.1, hswap p.1 y.1]
      by_cases g : triangleInv r q x₂.1 s.1 y.1 = 0
      · simp [g]
      by_cases g' : triangleInv r q p.1 z₂.1 y.1 = 0
      · simp [g']
      rw [if_pos ⟨rfl, g, g'⟩]
      have hy := colorWeight_ne_zero hr hz y
      field_simp

/-- The exchange of the loops at two places that follow each other. -/
theorem loopOp_comm_succ (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q K) (j : Fin 3) (p s : Colour r) (f : (Fin 3 → Colour r) → ℂ) :
    loopOp q j p (loopOp q (j + 1) s f) = loopOp q (j + 1) s (loopOp q j p f) := by
  funext x
  have e1 : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
  have e2 : j + 1 + 2 = j := by fin_cases j <;> decide
  have h1 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have h2 : j + 1 ≠ j := by fin_cases j <;> decide
  have h3 : j + 2 ≠ j := by fin_cases j <;> decide
  have hj : ∀ n : Fin 3, n = j ∨ n = j + 1 ∨ n = j + 2 := by fin_cases j <;> decide
  let z : Colour r → Colour r → Colour r → Fin 3 → Colour r := fun a b c =>
    Function.update (Function.update (Function.update x j a) (j + 1) b) (j + 2) c
  have hzL : ∀ b c a c' : Colour r, Function.update (Function.update (Function.update
      (Function.update x (j + 1) b) (j + 2) c) (j + 2) c') j a = z a b c' := fun b c a c' => by
    funext n
    rcases hj n with rfl | rfl | rfl <;> simp [z, h1, h2.symm, h3.symm]
  have hzR : ∀ d a b c : Colour r, Function.update (Function.update (Function.update
      (Function.update x (j + 2) d) j a) (j + 1) b) (j + 2) c = z a b c := fun d a b c => by
    funext n
    rcases hj n with rfl | rfl | rfl <;> simp [z, h1, h2.symm, h3.symm]
  have permL : ∀ F : Colour r → Colour r → Colour r → Colour r → ℂ,
      ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ c, ∑ b, F a b c d := fun F => by
    rw [sum_congr rfl fun a _ => sum_comm_cycle, sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => sum_comm
  have permR : ∀ F : Colour r → Colour r → Colour r → Colour r → ℂ,
      ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := fun F => by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_comm
  simp only [loopOp, e1, e2, mul_sum, Function.update_self, Function.update_of_ne h1,
    Function.update_of_ne h2.symm, Function.update_of_ne h3.symm, Function.update_of_ne h2,
    Function.update_of_ne h3, hzL, hzR]
  rw [permL]
  conv_rhs => rw [permR]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  set W := colorWeight q a.1 * colorWeight q b.1 * colorWeight q c.1 * f (z a b c) *
    triangleInv r q (x (j + 1)).1 b.1 p.1 * triangleInv r q (x j).1 a.1 s.1 *
    triangleInv r q b.1 c.1 a.1 ^ 2
  have h := congrArg (W * ·) (loop_pair_sum hr hz H (x j) (x (j + 1)) (x (j + 2)) p s a b c)
  simp only [mul_sum] at h
  refine (sum_congr rfl fun g _ => ?_).trans (h.trans (sum_congr rfl fun g _ => ?_))
  · simp only [W]
    ring
  · rw [show triangleInv r q a.1 b.1 c.1 = triangleInv r q b.1 c.1 a.1 from triangleInv_rotate ..]
    simp only [W]
    ring

/-- **The loops commute.** -/
theorem loopOp_comm (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (H : HasMoveIdentities r q K) (j k : Fin 3) (p s : Colour r)
    (f : (Fin 3 → Colour r) → ℂ) :
    loopOp q j p (loopOp q k s f) = loopOp q k s (loopOp q j p f) := by
  have hk : k = j ∨ k = j + 1 ∨ j = k + 1 := by fin_cases j <;> fin_cases k <;> decide
  rcases hk with rfl | rfl | rfl
  · funext x
    classical
    simp only [loopOp_loopOp hr hz H, sum_filter]
    exact sum_congr rfl fun u _ =>
      if_congr ⟨isAdmissibleTriple_swap, isAdmissibleTriple_swap⟩ rfl rfl
  · exact loopOp_comm_succ hr hz H j p s f
  · exact (loopOp_comm_succ hr hz H k s p f).symm

/-- **The loop of colour `p` at the triple of zeros** is the single function at the triple with
`0` at `j` and `p` elsewhere. -/
theorem loopOp_unitVec (hr : 2 ≤ r) (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0)
    (j : Fin 3) (p : Colour r) :
    loopOp q j p unitVec = Pi.single (Function.update (fun _ => p) j zeroColour) 1 := by
  classical
  funext x
  rw [Pi.single_apply]
  have h1 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have h2 : j + 1 ≠ j := by fin_cases j <;> decide
  have h3 : j + 2 ≠ j := by fin_cases j <;> decide
  have hj : ∀ n : Fin 3, n = j ∨ n = j + 1 ∨ n = j + 2 := by fin_cases j <;> decide
  simp only [loopOp]
  rw [sum_eq_single zeroColour ?_ (by simp), sum_eq_single zeroColour ?_ (by simp)]
  · have hx0 : Function.update (Function.update x (j + 1) zeroColour) (j + 2) zeroColour =
        (fun _ => (zeroColour : Colour r)) ↔ x j = zeroColour := by
      refine ⟨fun h => ?_, fun h => funext fun n => ?_⟩
      · simpa [h2.symm, h3.symm] using congrFun h j
      · rcases hj n with rfl | rfl | rfl <;> simp [h, h1, h2.symm, h3.symm]
    have hx : x = Function.update (fun _ => p) j zeroColour ↔
        x j = zeroColour ∧ x (j + 1) = p ∧ x (j + 2) = p := by
      refine ⟨fun h => by simp [h, h2, h3], fun h => funext fun n => ?_⟩
      rcases hj n with rfl | rfl | rfl <;> simp [h.1, h.2.1, h.2.2, h2, h3]
    simp only [unitVec, hx0, hx]
    by_cases ha : x j = zeroColour
    swap
    · simp [ha]
    have hzero : ∀ a : Colour r, triangleInv r q a.1 0 p.1 =
        if a = p then (colorWeight q p.1)⁻¹ else 0 := fun a => by
      rw [triangleInv_swap, triangleInv_zero hr hz]
      split_ifs with h
      · rw [h]
      · rfl
    simp only [ha, zeroColour_val, hzero, if_true, true_and]
    by_cases hb : x (j + 1) = p
    swap
    · simp [hb]
    by_cases hc : x (j + 2) = p
    swap
    · simp [hc]
    simp only [hb, hc, if_true, and_self]
    have h0 := triangleInv_mul_tetrahedronTerm_zero hr hz p zeroColour p
    simp only [zeroColour_val] at h0
    have e : triangleInv r q p.1 0 p.1 = (colorWeight q p.1)⁻¹ := by simp [hzero]
    have hw := colorWeight_ne_zero hr hz p
    simp only [e, ne_eq, inv_eq_zero, hw, not_false_eq_true, if_true] at h0
    have hw0 : colorWeight q 0 = 1 := by simp [colorWeight, Canon.qInt, Canon.qNat]
    have h00 : triangleInv r q 0 0 0 = 1 := by
      have := triangleInv_zero hr hz (zeroColour : Colour r) zeroColour
      simpa [hw0] using this
    rw [hw0, h00]
    field_simp at h0 ⊢
    linear_combination (tetrahedronTerm r q 0 p.1 p.1 p.1 0 0 + colorWeight q p.1) * h0
  · intro c _ hc
    refine mul_eq_zero_of_right _ (if_neg fun h => hc ?_)
    simpa using congrFun h (j + 2)
  · intro b _ hb
    refine sum_eq_zero fun c _ => mul_eq_zero_of_right _ (if_neg fun h => hb ?_)
    simpa [h1] using congrFun h (j + 1)

end TuraevViro.ShadowLink

end
