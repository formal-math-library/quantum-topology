/-
Tests of the Turaev–Viro state sums.
-/
import Canon.TuraevViro.StateSum
import Canon.TuraevViro.Colouring.Sanity
import Canon.TuraevViro.Coefficient.Sanity
import Canon.Lemmas.TuraevViro.StateSum
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Turaev–Viro state sums

The weights of faces and tetrahedra and the two state sums: that the weight of a face does not
depend on the side from which it is read nor the weight of a tetrahedron on the numbering of its
vertices, the values at the zero colouring, the weights `1` of all faces and tetrahedra at the
level `3` (Lemma A.2 of the source), the state sums at the lowest levels for every triangulation
(at the level `3` and a primitive sixth root of unity, `TV_3` is the number of admissible
colourings divided by `2^|V|` and `TV'_3 = 1`), and the weights and state sums of the two small
triangulations declared in the tests of the triangulations and of the colourings.  The first is
the rotated tetrahedron `rotated`, one tetrahedron glued to itself, with two edges and one vertex:
for every `A`, at a primitive sixth root of unity, where `TV_3 = 1`, at `A = 2` in the rational
numbers, and at the level `5` at a primitive tenth root of unity, where
`TV_5 = TV'_5 = (2 + A + A⁻¹) / 5`.  The second is the doubled tetrahedron `doubled I`, two
tetrahedra glued along their boundaries: without ideal vertices it triangulates the 3-sphere,
where `TV_3 = 2^(b₂ - b₀) = 1/2` and the `SO(3)` state sum at the level `3` is `1`, and with one
ideal vertex the closed 3-ball, where `TV_3 = 2^b₂ = 1`; in both state sums only the vertices that
are not ideal are counted.

The two state sums are tied together by the identity `TV_r = TV_3 · TV'_r` of the source
(Theorem 2.9 (1)), proved here for every triangulation and every odd `r ≥ 3` from the behaviour of
the weights of edges, faces and tetrahedra under complements `i ↦ r - 2 - i` of colours.
-/

namespace TuraevViro.StateSumSanity

open GluedTetrahedra QuantumGroup rotatedTetrahedron GluedTetrahedraSanity ColouringSanity

variable {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]

/-! ### The weights of faces and tetrahedra -/

/-- The weight of a face under the colouring with all colours zero is `1`. -/
theorem faceWeight_zero (T : GluedTetrahedra M) (A : Kˣ) (f : T.Face) :
    T.faceWeight A (fun _ => 0) f = 1 := by
  simp [faceWeight, sideColours, colour, faceSymbol]

/-- The weight of a tetrahedron under the colouring with all colours zero is `1`. -/
theorem tetWeight_zero (T : GluedTetrahedra M) (A : Kˣ) (t : T.Tet) :
    T.tetWeight A (fun _ => 0) t = 1 := by
  simp [tetWeight, colour, sixJ]

/-- The weight of a face does not depend on the side from which its three edges are read: the
second side gives the same face symbol as the first. -/
theorem faceWeight_eq_side_true (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ) (f : T.Face) :
    T.faceWeight A c f = faceSymbol A (T.sideColours c (T.side (f, true))).1
      (T.sideColours c (T.side (f, true))).2.1 (T.sideColours c (T.side (f, true))).2.2 := by
  refine faceSymbol_congr A ?_
  rw [T.sideColours_multiset, T.sideColours_multiset]
  exact (T.sideMultiset_glue c f).symm

/-- The weight of a tetrahedron does not depend on the numbering of its vertices: for every
permutation `σ` of the vertices it is the `6j`-symbol of the colours of the edges `{σ 0, σ 1}`,
`{σ 0, σ 2}`, `{σ 1, σ 2}`, `{σ 2, σ 3}`, `{σ 1, σ 3}`, `{σ 0, σ 3}`.  The transposition of `0`
and `1` and the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` generate the permutations of the vertices, and each
acts on the six colours by a symmetry of the `6j`-symbol. -/
theorem tetWeight_eq_sixJ_perm (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ) (t : T.Tet)
    (σ : Equiv.Perm (Fin 4)) :
    T.tetWeight A c t = sixJ A (T.colour c t (σ 0) (σ 1) (σ.injective.ne (by decide)))
      (T.colour c t (σ 0) (σ 2) (σ.injective.ne (by decide)))
      (T.colour c t (σ 1) (σ 2) (σ.injective.ne (by decide)))
      (T.colour c t (σ 2) (σ 3) (σ.injective.ne (by decide)))
      (T.colour c t (σ 1) (σ 3) (σ.injective.ne (by decide)))
      (T.colour c t (σ 0) (σ 3) (σ.injective.ne (by decide))) := by
  classical
  -- the colour of the edge `{a, b}`, as a symmetric function of two vertices
  let g : Fin 4 → Fin 4 → ℕ := fun a b => if h : a = b then 0 else T.colour c t a b h
  have hg : ∀ a b, g a b = g b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : b ≠ a := fun h'' => h h''.symm
      simp only [g, dif_neg h, dif_neg h', colour]
      congr 2
      exact Subtype.ext (Finset.pair_comm a b)
  have hcol : ∀ (a b : Fin 4) (h : a ≠ b), T.colour c t a b h = g a b :=
    fun a b h => (dif_neg h).symm
  let W : Equiv.Perm (Fin 4) → K := fun τ => sixJ A (g (τ 0) (τ 1)) (g (τ 0) (τ 2))
    (g (τ 1) (τ 2)) (g (τ 2) (τ 3)) (g (τ 1) (τ 3)) (g (τ 0) (τ 3))
  have h1 : ∀ τ : Equiv.Perm (Fin 4), W (τ * Equiv.swap (0 : Fin 4) 1) = W τ := by
    intro τ
    have e0 : (τ * Equiv.swap (0 : Fin 4) 1) 0 = τ 1 := by simp
    have e1 : (τ * Equiv.swap (0 : Fin 4) 1) 1 = τ 0 := by simp
    have e2 : (τ * Equiv.swap (0 : Fin 4) 1) 2 = τ 2 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    have e3 : (τ * Equiv.swap (0 : Fin 4) 1) 3 = τ 3 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp only [W, e0, e1, e2, e3]
    rw [CoefficientSanity.sixJ_swap, CoefficientSanity.sixJ_rotate, hg (τ 1) (τ 0)]
  have h2 : ∀ τ : Equiv.Perm (Fin 4), W (τ * finRotate 4) = W τ := by
    intro τ
    have e0 : (τ * finRotate 4) 0 = τ 1 := by simp
    have e1 : (τ * finRotate 4) 1 = τ 2 := by simp
    have e2 : (τ * finRotate 4) 2 = τ 3 := by simp
    have e3 : (τ * finRotate 4) 3 = τ 0 := by simp
    simp only [W, e0, e1, e2, e3]
    rw [CoefficientSanity.sixJ_rotate, CoefficientSanity.sixJ_swap, CoefficientSanity.sixJ_flip,
      hg (τ 3) (τ 0), hg (τ 2) (τ 0), hg (τ 1) (τ 0)]
  have hclosure : Subgroup.closure ({finRotate 4, Equiv.swap (0 : Fin 4) (finRotate 4 0)} :
      Set (Equiv.Perm (Fin 4))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by decide))
      (support_finRotate_of_le (by decide)) 0
  have key : ∀ ρ τ : Equiv.Perm (Fin 4), W (τ * ρ) = W τ := by
    intro ρ
    have hρ : ρ ∈ Subgroup.closure ({finRotate 4, Equiv.swap (0 : Fin 4) (finRotate 4 0)} :
        Set (Equiv.Perm (Fin 4))) := by
      rw [hclosure]
      exact Subgroup.mem_top ρ
    induction hρ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact h2
      · exact h1
    | one => intro τ; rw [mul_one]
    | mul x y _ _ hx hy => intro τ; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro τ; rw [← hx (τ * x⁻¹), inv_mul_cancel_right]
  have h := key σ 1
  rw [one_mul] at h
  simp only [hcol]
  exact h.symm.trans (by simp only [W])

/-- At the level `3`, that is at a primitive sixth root of unity, every face of a triangulation has
the weight `1` under every admissible colouring: its colours are `0, 0, 0` or `1, 1, 0` in some
order (Lemma A.2 of the source). -/
theorem faceWeight_level_three {A : Kˣ} (hA : IsPrimitiveRoot A 6) (T : GluedTetrahedra M)
    {c : T.Edge → ℕ} (hc : c ∈ T.admissibleColourings 3) (f : T.Face) :
    T.faceWeight A c f = 1 := by
  classical
  have h2 := CoefficientSanity.qInt_two_of_isPrimitiveRoot_six hA
  rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h2
  simp only [admissibleColourings, Finset.mem_filter] at hc
  have h := hc.2 (T.side (f, false))
  rw [faceWeight]
  generalize (T.sideColours c (T.side (f, false))).1 = i at h ⊢
  generalize (T.sideColours c (T.side (f, false))).2.1 = j at h ⊢
  generalize (T.sideColours c (T.side (f, false))).2.2 = k at h ⊢
  obtain ⟨hi, hj, hk, h1, h2', h3, he, -⟩ := h
  have hi' : i ≤ 1 := by omega
  have hj' : j ≤ 1 := by omega
  have hk' : k ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    first
    | (exfalso; revert he; decide)
    | simp [faceSymbol, qFactorial_two, h2]

/-- At the level `3`, that is at a primitive sixth root of unity, every tetrahedron of a
triangulation has the weight `1` under every admissible colouring (Lemma A.2 of the source). -/
theorem tetWeight_level_three {A : Kˣ} (hA : IsPrimitiveRoot A 6) (T : GluedTetrahedra M)
    {c : T.Edge → ℕ} (hc : c ∈ T.admissibleColourings 3) (t : T.Tet) :
    T.tetWeight A c t = 1 := by
  have h2 := CoefficientSanity.qInt_two_of_isPrimitiveRoot_six hA
  rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h2
  obtain ⟨hb, hadm⟩ := (mem_admissibleColourings_iff T 3 c).1 hc
  have f3 := hadm t 0 1 2 (by decide) (by decide) (by decide)
  have f2 := hadm t 0 1 3 (by decide) (by decide) (by decide)
  have f1 := hadm t 0 2 3 (by decide) (by decide) (by decide)
  have f0 := hadm t 1 2 3 (by decide) (by decide) (by decide)
  rw [tetWeight]
  generalize T.colour c t 0 1 (by decide) = i at f3 f2 ⊢
  generalize T.colour c t 0 2 (by decide) = j at f3 f1 ⊢
  generalize T.colour c t 1 2 (by decide) = k at f3 f0 ⊢
  generalize T.colour c t 2 3 (by decide) = l at f1 f0 ⊢
  generalize T.colour c t 1 3 (by decide) = m at f2 f0 ⊢
  generalize T.colour c t 0 3 (by decide) = n at f2 f1 ⊢
  obtain ⟨hi, hj, hk, -, -, -, e3, -⟩ := f3
  obtain ⟨-, hn, hm, -, -, -, e2, -⟩ := f2
  obtain ⟨-, -, hl, -, -, -, e1, -⟩ := f1
  obtain ⟨-, -, -, -, -, -, -, -⟩ := f0
  have hi' : i ≤ 1 := by omega
  have hj' : j ≤ 1 := by omega
  have hk' : k ≤ 1 := by omega
  have hl' : l ≤ 1 := by omega
  have hm' : m ≤ 1 := by omega
  have hn' : n ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;>
    interval_cases m <;> interval_cases n <;>
    first
    | (exfalso; revert e3; decide)
    | (exfalso; revert e2; decide)
    | (exfalso; revert e1; decide)
    | simp [sixJ, qFactorial_two, h2]

/-- In the rotated tetrahedron, with the colour `1` on the four outer edges and `0` on the two
diagonals, both faces carry the colours `1, 1, 0`; at `A = 2` in the rational numbers their weight
is the face symbol `-1/[2] = -4/17`. -/
theorem faceWeight_rotated_rat (f : rotated.Face) :
    rotated.faceWeight (Units.mk0 (2 : ℚ) two_ne_zero) (rotatedColouring 1 0) f = -4 / 17 := by
  obtain ⟨h0, -, h2, -⟩ := sideColours_colouring 1 0
  have key : ∀ g : Fin 2, rotatedTetrahedron.faceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
      (colouring 1 0) g = -4 / 17 := by
    intro g
    fin_cases g
    · show faceSymbol _ (rotatedTetrahedron.sideColours (colouring 1 0) ((), 0)).1
        (rotatedTetrahedron.sideColours (colouring 1 0) ((), 0)).2.1
        (rotatedTetrahedron.sideColours (colouring 1 0) ((), 0)).2.2 = _
      rw [h0]
      simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
        Units.val_zpow_eq_zpow_val]
      norm_num
    · show faceSymbol _ (rotatedTetrahedron.sideColours (colouring 1 0) ((), 2)).1
        (rotatedTetrahedron.sideColours (colouring 1 0) ((), 2)).2.1
        (rotatedTetrahedron.sideColours (colouring 1 0) ((), 2)).2.2 = _
      rw [h2]
      simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
        Units.val_zpow_eq_zpow_val]
      norm_num
  exact key f

/-- In the rotated tetrahedron, with the colour `1` on the four outer edges and `0` on the two
diagonals, the six edges `e₁₂, e₁₃, e₂₃, e₃₄, e₂₄, e₁₄` of the tetrahedron carry the colours
`1, 0, 1, 1, 0, 1`; at `A = 2` in the rational numbers its weight is the `6j`-symbol
`-[2] = -17/4`. -/
theorem tetWeight_rotated_rat :
    rotated.tetWeight (Units.mk0 (2 : ℚ) two_ne_zero) (rotatedColouring 1 0) () = -17 / 4 := by
  show sixJ _ 1 0 1 1 0 1 = _
  simp [sixJ, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- In the doubled tetrahedron, with the colour `2` on the edge `{1, 2}`, `0` on the opposite edge
`{0, 3}` and `1` on the four other edges, the six edges `e₁₂, e₁₃, e₂₃, e₃₄, e₂₄, e₁₄` of either
tetrahedron carry the colours `1, 1, 2, 1, 1, 0`; at `A = 2` in the rational numbers its weight is
the `6j`-symbol of `1, 1, 2, 1, 1, 0`, which is `[3]! = 4641/64`. -/
theorem tetWeight_doubled_rat (I : Fin 4 → Prop) (t : Bool) :
    (doubled I).tetWeight (Units.mk0 (2 : ℚ) two_ne_zero) (doubledColouring I skewColours) t =
      4641 / 64 := by
  obtain ⟨e01, e02, e12, e23, e13, e03⟩ := skewColours_apply
  have hc : ∀ (a b : Fin 4) (h : a ≠ b),
      (doubled I).colour (doubledColouring I skewColours) t a b h =
        skewColours (TetEdge.mk' a b h) := fun _ _ _ => rfl
  simp only [tetWeight, hc, e01, e02, e12, e23, e13, e03]
  simp [sixJ, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- Under the same colouring of the doubled tetrahedron the faces opposite to the vertices `0` and
`3` carry the colours `1, 1, 2` and the two others the colours `1, 1, 0`; at `A = 2` in the
rational numbers their weights are the face symbols `1/[3]! = 64/4641` and `-1/[2] = -4/17`. -/
theorem faceWeight_doubled_rat (I : Fin 4 → Prop) (f : Fin 4) :
    (doubled I).faceWeight (Units.mk0 (2 : ℚ) two_ne_zero) (doubledColouring I skewColours) f =
      if f = 0 ∨ f = 3 then 64 / 4641 else -4 / 17 := by
  obtain ⟨e01, e02, e12, e23, e13, e03⟩ := skewColours_apply
  obtain ⟨h0, h1, h2, h3⟩ := doubledTetrahedron.sideColours_colouring I skewColours false
  simp only [e01, e02, e12, e23, e13, e03] at h0 h1 h2 h3
  have key : ∀ a : Fin 4, (doubled I).faceWeight (Units.mk0 (2 : ℚ) two_ne_zero)
      (doubledColouring I skewColours) a =
      faceSymbol _ ((doubledTetrahedron I).sideColours
          (doubledTetrahedron.colouring I skewColours) (false, a)).1
        ((doubledTetrahedron I).sideColours
          (doubledTetrahedron.colouring I skewColours) (false, a)).2.1
        ((doubledTetrahedron I).sideColours
          (doubledTetrahedron.colouring I skewColours) (false, a)).2.2 := fun _ => rfl
  have hf : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rw [key]
  rcases hf f with rfl | rfl | rfl | rfl
  · rw [h0, if_pos (by decide)]
    simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num
  · rw [h1, if_neg (by decide)]
    simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num
  · rw [h2, if_neg (by decide)]
    simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num
  · rw [h3, if_pos (by decide)]
    simp [faceSymbol, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
      Units.val_zpow_eq_zpow_val]
    norm_num

/-! ### The state sums in terms of the weights -/

/-- Over any field in which the quantum integers `[1], …, [r - 1]` do not vanish, the state sum
`TV_r` of a triangulation is `η_r^(2|V|)` times the sum over the admissible colourings of the
products of the weights `(-1)^c [c + 1]` of the edges, of the weights of the faces and of the
weights of the tetrahedra.  At the roots of unity of the source this is its
Proposition A.1 (a). -/
theorem turaevViro_eq_sum_weights (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) :
    T.turaevViro r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
        ∑ c ∈ T.admissibleColourings r,
          (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) *
            (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t := by
  classical
  rw [turaevViro]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [admissibleColourings] at hc
  exact T.kauffmanLinsWeight_eq hA (Finset.mem_filter.mp hc).2

/-- The same for the `SO(3)` state sum `TV'_r`, with `η'_r` and the admissible colourings with
even colours.  At the roots of unity of the source, for odd `r`, this is its
Proposition A.1 (b). -/
theorem turaevViroSO3_eq_sum_weights (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) :
    T.turaevViroSO3 r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
        ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
          (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) *
            (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t := by
  classical
  rw [turaevViroSO3]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := (Finset.mem_filter.mp hc).1
  rw [admissibleColourings] at hc'
  exact T.kauffmanLinsWeight_eq hA (Finset.mem_filter.mp hc').2

/-! ### The state sums at the lowest levels -/

/-- At the level `2` the only colour is `0`, and the state sum of any triangulation is
`η₂^(2|V|)` with `η₂² = (A² - A⁻²)² / (-4)`. -/
theorem turaevViro_two (T : GluedTetrahedra M) (A : Kˣ) :
    T.turaevViro 2 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 2)) ^ Nat.card T.Vertex := by
  classical
  have h : T.admissibleColourings 2 = {fun _ => 0} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hc, -⟩
      funext e
      have := hc e
      omega
    · rintro rfl
      exact ⟨fun _ => Nat.zero_lt_one, fun x => by simp [sideColours, colour, Admissible]⟩
  rw [turaevViro, h, Finset.sum_singleton, kauffmanLinsWeight_zero, mul_one]
  norm_num

/-- Below the level `2` there are no colours, so both state sums of a triangulation with an edge
are `0`: the default outside the domain `r ≥ 3` of the source. -/
theorem turaevViro_of_le_one (T : GluedTetrahedra M) [Nonempty T.Edge] {r : ℕ} (hr : r ≤ 1)
    (A : Kˣ) : T.turaevViro r A = 0 ∧ T.turaevViroSO3 r A = 0 := by
  classical
  have h : T.admissibleColourings r = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hc
    have := hc.1 (Classical.arbitrary T.Edge)
    omega
  simp [turaevViro, turaevViroSO3, h]

/-- At the level `2` the colour `0` is even, so the `SO(3)` state sum of any triangulation is
`η'₂^(2|V|)` with `η'₂² = (A² - A⁻²)² / (-2)`: the default outside the domain of odd `r ≥ 3`. -/
theorem turaevViroSO3_two (T : GluedTetrahedra M) (A : Kˣ) :
    T.turaevViroSO3 2 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2)) ^ Nat.card T.Vertex := by
  classical
  have h : ((T.admissibleColourings 2).filter fun c => ∀ e, Even (c e)) = {fun _ => 0} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hc, -⟩, -⟩
      funext e
      have := hc e
      omega
    · rintro rfl
      exact ⟨⟨fun _ => Nat.zero_lt_one, fun x => by simp [sideColours, colour, Admissible]⟩,
        fun _ => Even.zero⟩
  rw [turaevViroSO3, h, Finset.sum_singleton, kauffmanLinsWeight_zero, mul_one]
  norm_num

/-- At the level `3` the only even colour is `0`, and the `SO(3)` state sum of any triangulation
is `η'₃^(2|V|)` with `η'₃² = (A² - A⁻²)² / (-3)`. -/
theorem turaevViroSO3_three (T : GluedTetrahedra M) (A : Kˣ) :
    T.turaevViroSO3 3 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-3)) ^ Nat.card T.Vertex := by
  classical
  have h : ((T.admissibleColourings 3).filter fun c => ∀ e, Even (c e)) = {fun _ => 0} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hc, -⟩, he⟩
      funext e
      have h1 := hc e
      have h2 := he e
      rw [Nat.even_iff] at h2
      omega
    · rintro rfl
      exact ⟨⟨fun _ => Nat.zero_lt_two, fun x => by simp [sideColours, colour, Admissible]⟩,
        fun _ => Even.zero⟩
  rw [turaevViroSO3, h, Finset.sum_singleton, kauffmanLinsWeight_zero, mul_one]
  norm_num

/-- At the level `3`, at a primitive sixth root of unity, every admissible colouring has the
weight `1`, so the state sum of any triangulation is the number of its admissible colourings
divided by `2^|V|`.  The admissible colourings at the level `3` are the cocycles modulo `2` on the
edges, which gives the value `2^(b₂ - b₀)` of the source for a closed manifold. -/
theorem turaevViro_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6)
    (T : GluedTetrahedra M) :
    T.turaevViro 3 A = (T.admissibleColourings 3).card / 2 ^ Nat.card T.Vertex := by
  classical
  have hQ : QIntNeZero (A ^ 2) 3 := qIntNeZero_of_isPrimitiveRoot_two_mul (by decide) hA
  have h2 := CoefficientSanity.qInt_two_of_isPrimitiveRoot_six hA
  have hx := sq_sq_add_sq_add_one_of_isPrimitiveRoot_six hA
  have hinv := val_inv_sq_of_isPrimitiveRoot_six hA
  have h3 : ((A : K) ^ 2 - ((A : K) ^ 2) ^ 2) ^ 2 = -3 := by
    linear_combination (((A : K) ^ 2) ^ 2 - 3 * (A : K) ^ 2 + 3) * hx
  have key : ∀ c ∈ T.admissibleColourings 3, T.kauffmanLinsWeight A c = 1 := by
    intro c hc
    have hc' := hc
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hc'
    rw [T.kauffmanLinsWeight_eq hQ hc'.2,
      Finset.prod_eq_one fun f _ => faceWeight_level_three hA T hc f,
      Finset.prod_eq_one fun t _ => tetWeight_level_three hA T hc t, mul_one, mul_one]
    refine Finset.prod_eq_one fun e _ => ?_
    have he := hc'.1 e
    have he' : c e ≤ 1 := by omega
    interval_cases c e
    · simp
    · simp [h2]
  rw [turaevViro, Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, mul_one, hinv,
    Units.val_pow_eq_pow_val, h3]
  rw [show (-3 : K) / (-2 * (3 : ℕ)) = 1 / 2 by norm_num, one_div, inv_pow, mul_comm,
    div_eq_mul_inv]

/-- At the level `3`, at a primitive sixth root of unity, the `SO(3)` state sum of any
triangulation is `1`: only the colouring zero has even colours, and `η'₃² = 1`.  This is the case
`r = 3` of the identity `TV_r = TV_3 · TV'_r` of the source. -/
theorem turaevViroSO3_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6)
    (T : GluedTetrahedra M) : T.turaevViroSO3 3 A = 1 := by
  have hx := sq_sq_add_sq_add_one_of_isPrimitiveRoot_six hA
  have hinv := val_inv_sq_of_isPrimitiveRoot_six hA
  have h3 : ((A : K) ^ 2 - ((A : K) ^ 2) ^ 2) ^ 2 = -3 := by
    linear_combination (((A : K) ^ 2) ^ 2 - 3 * (A : K) ^ 2 + 3) * hx
  rw [turaevViroSO3_three, hinv, Units.val_pow_eq_pow_val, h3]
  norm_num

/-! ### Complements of colours and the identity `TV_r = TV_3 · TV'_r`

For odd `r` the colours `0, …, r - 2` are the even colours and their complements `i ↦ r - 2 - i`.
Complementing an admissible colouring along an admissible colouring of level `3`, which has the
colour `1` on none or on two of the edges of every face, gives an admissible colouring with the
same weights of edges, faces and tetrahedra at a primitive `2r`-th root of unity (Lemmas A.3 and
A.4 of the source), and every admissible colouring is got exactly once in this way from an even
one.  Hence `TV_r = TV_3 · TV'_r` for every triangulation, Theorem 2.9 (1) of the source. -/

/-- The colouring obtained from `c` by replacing the colour `i` of an edge by its complement
`r - 2 - i` on the edges where `ε` does not vanish. -/
def complementAlong {E : Type*} (r : ℕ) (ε c : E → ℕ) : E → ℕ :=
  fun e => if ε e = 0 then c e else r - 2 - c e

/-- At a primitive `2r`-th root of unity, `r ≥ 3` odd, the weight `(-1)^i [i + 1]` of an edge of
colour `i ≤ r - 2` is that of the complementary colour `r - 2 - i` (Lemma A.3 (a) of the
source). -/
theorem edgeWeight_complement {A : Kˣ} {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hA : IsPrimitiveRoot A (2 * r)) {i : ℕ} (hi : i + 2 ≤ r) :
    (-1 : K) ^ (r - 2 - i) * qInt (A ^ 2) ((r - 2 - i : ℕ) + 1) =
      (-1) ^ i * qInt (A ^ 2) (i + 1) := by
  have hv : (A ^ 2) ^ r = 1 := by rw [← pow_mul, hA.pow_eq_one]
  have h2 := val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (K := K) hr3 hA
  have h := qInt_natCast_sub_of_pow_eq_one hv h2 ((i : ℤ) + 1)
  have e : (((r - 2 - i : ℕ) : ℤ) + 1) = (r : ℤ) - ((i : ℤ) + 1) := by omega
  rw [e, h]
  obtain ⟨t, rfl⟩ := hr
  have hp : (-1 : K) ^ (2 * t + 1 - 2 - i) = -(-1) ^ i := by
    have h3 : (-1 : K) ^ (2 * t + 1 - 2 - i) * (-1) ^ i = -1 := by
      rw [← pow_add, show 2 * t + 1 - 2 - i + i = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]
      simp
    have h1 : ((-1 : K) ^ i) * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    linear_combination (-1 : K) ^ i * h3 - (-1 : K) ^ (2 * t + 1 - 2 - i) * h1
  rw [hp]
  ring

/-- If `(i, j, k)` is admissible at the level `r` and `(a, b, d)` at the level `3`, so that none
or two of `a, b, d` are `1`, then the triple obtained from `(i, j, k)` by complementing the colours
at the places where `(a, b, d)` does not vanish is admissible at the level `r`. -/
theorem admissible_complement {r i j k a b d : ℕ} (h : Admissible r i j k)
    (h3 : Admissible 3 a b d) :
    Admissible r (if a = 0 then i else r - 2 - i) (if b = 0 then j else r - 2 - j)
      (if d = 0 then k else r - 2 - k) := by
  obtain ⟨ha, hb, hd, -, -, -, he, -⟩ := h3
  rw [Nat.even_iff] at he
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    first
    | omega
    | simp only [if_true, one_ne_zero, if_false]
  · exact h
  · exact h.rotate.sub_sub.rotate.rotate
  · exact h.rotate.rotate.sub_sub.rotate
  · exact h.sub_sub

/-- At a primitive `2r`-th root of unity, `r` odd, the face symbol of an admissible triple does
not change when the colours at two of its three places are complemented, whichever the two places
are: the places are those where an admissible triple `(a, b, d)` of level `3` does not vanish. -/
theorem faceSymbol_complement {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k a b d : ℕ} (h : Admissible r i j k) (h3 : Admissible 3 a b d) :
    faceSymbol A (if a = 0 then i else r - 2 - i) (if b = 0 then j else r - 2 - j)
      (if d = 0 then k else r - 2 - k) = faceSymbol A i j k := by
  obtain ⟨ha, hb, hd, -, -, -, he, -⟩ := h3
  rw [Nat.even_iff] at he
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    first
    | omega
    | simp only [if_true, one_ne_zero, if_false]
  · rw [CoefficientSanity.faceSymbol_rotate, CoefficientSanity.faceSymbol_reflect hr hA h.rotate,
      ← CoefficientSanity.faceSymbol_rotate]
  · rw [CoefficientSanity.faceSymbol_rotate, CoefficientSanity.faceSymbol_rotate,
      CoefficientSanity.faceSymbol_reflect hr hA h.rotate.rotate,
      ← CoefficientSanity.faceSymbol_rotate, ← CoefficientSanity.faceSymbol_rotate]
  · exact CoefficientSanity.faceSymbol_reflect hr hA h

/-- At a primitive `2r`-th root of unity, `r` odd, the `6j`-symbol of an admissible 6-tuple
`(i, j, k, l, m, n)` does not change when colours are complemented at the places where a 6-tuple
`(a, b, c, d, e, f)` that is admissible at the level `3` does not vanish.  These places are none,
the three edges at one of the four vertices of the tetrahedron, or the four edges other than one
of the three pairs of opposite edges; each case is brought by a symmetry of the `6j`-symbol to one
of the two cases of Lemma A.3 (c) of the source. -/
theorem sixJ_complement {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k l m n a b c d e f : ℕ} (h1 : Admissible r i j k) (h2 : Admissible r i m n)
    (h3 : Admissible r j l n) (h4 : Admissible r k l m) (g1 : Admissible 3 a b c)
    (g2 : Admissible 3 a e f) (g3 : Admissible 3 b d f) (g4 : Admissible 3 c d e) :
    sixJ A (if a = 0 then i else r - 2 - i) (if b = 0 then j else r - 2 - j)
        (if c = 0 then k else r - 2 - k) (if d = 0 then l else r - 2 - l)
        (if e = 0 then m else r - 2 - m) (if f = 0 then n else r - 2 - n) =
      sixJ A i j k l m n := by
  obtain ⟨ha, hb, hc, -, -, -, e1, -⟩ := g1
  obtain ⟨-, he, hf, -, -, -, e2, -⟩ := g2
  obtain ⟨-, hd, -, -, -, -, e3, -⟩ := g3
  obtain ⟨-, -, -, -, -, -, e4, -⟩ := g4
  rw [Nat.even_iff] at e1 e2 e3 e4
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
    first
    | omega
    | simp only [if_true, one_ne_zero, if_false]
  · -- `l, m, n`: the edges at the vertex `3`
    exact (CoefficientSanity.sixJ_reflect hr hA h1 h2 h3 h4).1
  · -- `j, k, l`: the edges at the vertex `2`
    rw [CoefficientSanity.sixJ_rotate, CoefficientSanity.sixJ_flip,
      (CoefficientSanity.sixJ_reflect hr hA h2.rotate h4.rotate.rotate h3.rotate.rotate h1).1,
      CoefficientSanity.sixJ_rotate A i j k, CoefficientSanity.sixJ_flip A j k i]
  · -- `j, k, m, n`: all but the opposite edges `i`, `l`
    rw [CoefficientSanity.sixJ_rotate,
      (CoefficientSanity.sixJ_reflect hr hA h1.rotate h3.swap_right h4.swap_right h2).2,
      CoefficientSanity.sixJ_rotate A i j k]
  · -- `i, k, m`: the edges at the vertex `1`
    rw [CoefficientSanity.sixJ_swap, CoefficientSanity.sixJ_rotate, CoefficientSanity.sixJ_flip,
      (CoefficientSanity.sixJ_reflect hr hA h3.rotate h4.rotate.swap_right h2.rotate.rotate
        h1.rotate.swap_right).1,
      CoefficientSanity.sixJ_swap A i j k, CoefficientSanity.sixJ_rotate A j i k,
      CoefficientSanity.sixJ_flip A i k j]
  · -- `i, k, l, n`: all but the opposite edges `j`, `m`
    rw [CoefficientSanity.sixJ_rotate, CoefficientSanity.sixJ_rotate,
      (CoefficientSanity.sixJ_reflect hr hA h1.rotate.rotate h4 h2.swap_right h3.swap_right).2,
      CoefficientSanity.sixJ_rotate A i j k, CoefficientSanity.sixJ_rotate A j k i]
  · -- `i, j, l, m`: all but the opposite edges `k`, `n`
    exact (CoefficientSanity.sixJ_reflect hr hA h1 h2 h3 h4).2
  · -- `i, j, n`: the edges at the vertex `0`
    rw [CoefficientSanity.sixJ_flip,
      (CoefficientSanity.sixJ_reflect hr hA h4.rotate h3.rotate.swap_right h2.rotate.swap_right
        h1.rotate.rotate).1,
      CoefficientSanity.sixJ_flip A i j k]

/-- Complementing an admissible colouring of level `r` along an admissible colouring of level `3`
gives an admissible colouring of level `r`. -/
theorem complementAlong_mem_admissibleColourings (T : GluedTetrahedra M) {r : ℕ}
    {ε c : T.Edge → ℕ} (hε : ε ∈ T.admissibleColourings 3) (hc : c ∈ T.admissibleColourings r) :
    complementAlong r ε c ∈ T.admissibleColourings r := by
  obtain ⟨-, hε'⟩ := (mem_admissibleColourings_iff T 3 ε).1 hε
  obtain ⟨hb, hc'⟩ := (mem_admissibleColourings_iff T r c).1 hc
  refine (mem_admissibleColourings_iff T r _).2 ⟨fun e => ?_, fun t a b d hab had hbd => ?_⟩
  · have := hb e
    unfold complementAlong
    split_ifs <;> omega
  · exact admissible_complement (hc' t a b d hab had hbd) (hε' t a b d hab had hbd)

/-- The parities of the colours of an admissible colouring form an admissible colouring of
level `3`. -/
theorem mod_two_mem_admissibleColourings (T : GluedTetrahedra M) {r : ℕ} {c : T.Edge → ℕ}
    (hc : c ∈ T.admissibleColourings r) :
    (fun e => c e % 2) ∈ T.admissibleColourings 3 := by
  obtain ⟨-, hc'⟩ := (mem_admissibleColourings_iff T r c).1 hc
  refine (mem_admissibleColourings_iff T 3 _).2 ⟨fun e => by omega, fun t a b d hab had hbd => ?_⟩
  obtain ⟨-, -, -, -, -, -, he, -⟩ := hc' t a b d hab had hbd
  rw [Nat.even_iff] at he
  show Admissible 3 (T.colour c t a b hab % 2) (T.colour c t a d had % 2)
    (T.colour c t b d hbd % 2)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
  rw [Nat.even_iff]
  omega

/-- At a primitive `2r`-th root of unity, `r` odd, the weight of a face does not change when an
admissible colouring of level `r` is complemented along an admissible colouring of level `3`. -/
theorem faceWeight_complementAlong {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    (T : GluedTetrahedra M) {ε c : T.Edge → ℕ} (hε : ε ∈ T.admissibleColourings 3)
    (hc : c ∈ T.admissibleColourings r) (f : T.Face) :
    T.faceWeight A (complementAlong r ε c) f = T.faceWeight A c f := by
  classical
  simp only [admissibleColourings, Finset.mem_filter] at hε hc
  exact faceSymbol_complement hr hA (hc.2 (T.side (f, false))) (hε.2 (T.side (f, false)))

/-- At a primitive `2r`-th root of unity, `r` odd, the weight of a tetrahedron does not change
when an admissible colouring of level `r` is complemented along an admissible colouring of
level `3`. -/
theorem tetWeight_complementAlong {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    (T : GluedTetrahedra M) {ε c : T.Edge → ℕ} (hε : ε ∈ T.admissibleColourings 3)
    (hc : c ∈ T.admissibleColourings r) (t : T.Tet) :
    T.tetWeight A (complementAlong r ε c) t = T.tetWeight A c t := by
  obtain ⟨-, hε'⟩ := (mem_admissibleColourings_iff T 3 ε).1 hε
  obtain ⟨-, hc'⟩ := (mem_admissibleColourings_iff T r c).1 hc
  exact sixJ_complement hr hA (hc' t 0 1 2 (by decide) (by decide) (by decide))
    (hc' t 0 1 3 (by decide) (by decide) (by decide)).swap_right
    (hc' t 0 2 3 (by decide) (by decide) (by decide)).swap_right
    (hc' t 1 2 3 (by decide) (by decide) (by decide)).swap_right
    (hε' t 0 1 2 (by decide) (by decide) (by decide))
    (hε' t 0 1 3 (by decide) (by decide) (by decide)).swap_right
    (hε' t 0 2 3 (by decide) (by decide) (by decide)).swap_right
    (hε' t 1 2 3 (by decide) (by decide) (by decide)).swap_right

/-- For every triangulation and every odd `r ≥ 3`, with `TV_r` and `TV'_r` at a primitive `2r`-th
root of unity `A` and `TV_3` at a primitive sixth root of unity `B`,
`TV_r = TV_3 · TV'_r` (Theorem 2.9 (1) of the source).  Every admissible colouring of level `r` is
the complement of exactly one even admissible colouring along exactly one admissible colouring of
level `3`, complements do not change the weights, `TV_3` is the number of the admissible colourings
of level `3` over `2^|V|`, and `η_r² = η'_r² / 2`. -/
theorem turaevViro_eq_three_mul_turaevViroSO3 [CharZero K] {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {A B : Kˣ} (hA : IsPrimitiveRoot A (2 * r)) (hB : IsPrimitiveRoot B 6)
    (T : GluedTetrahedra M) :
    T.turaevViro r A = T.turaevViro 3 B * T.turaevViroSO3 r A := by
  classical
  have hq := qIntNeZero_of_isPrimitiveRoot_two_mul hr hA
  -- the weight of a colouring in the form with quantum `6j`-symbols
  set W : (T.Edge → ℕ) → K := fun c =>
    (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) *
      (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t with hW
  -- complementing along a colouring of level `3` does not change the weight
  have hinv : ∀ ε ∈ T.admissibleColourings 3, ∀ c ∈ T.admissibleColourings r,
      W (complementAlong r ε c) = W c := by
    intro ε hε c hc
    obtain ⟨hb, -⟩ := (mem_admissibleColourings_iff T r c).1 hc
    simp only [hW]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun e _ => ?_
        unfold complementAlong
        split_ifs
        · rfl
        · exact_mod_cast edgeWeight_complement hr hr3 hA (hb e)
      · exact Finset.prod_congr rfl fun f _ => faceWeight_complementAlong hr hA T hε hc f
    · exact Finset.prod_congr rfl fun t _ => tetWeight_complementAlong hr hA T hε hc t
  -- the admissible colourings of level `r` are the complements of the even ones along those of
  -- level `3`
  have hsum : ∑ c ∈ T.admissibleColourings r, W c =
      (T.admissibleColourings 3).card *
        ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e), W c := by
    have h1 : ∑ p ∈ T.admissibleColourings 3 ×ˢ
        (T.admissibleColourings r).filter fun c => ∀ e, Even (c e), W p.2 =
        ∑ c ∈ T.admissibleColourings r, W c := by
      refine Finset.sum_nbij' (fun p => complementAlong r p.1 p.2)
        (fun c => (fun e => c e % 2, complementAlong r (fun e => c e % 2) c)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨ε, c⟩ hp
        obtain ⟨hε, hc⟩ := Finset.mem_product.mp hp
        exact complementAlong_mem_admissibleColourings T hε (Finset.mem_filter.mp hc).1
      · intro c hc
        have hm := mod_two_mem_admissibleColourings T hc
        obtain ⟨hb, -⟩ := (mem_admissibleColourings_iff T r c).1 hc
        refine Finset.mem_product.mpr ⟨hm, Finset.mem_filter.mpr
          ⟨complementAlong_mem_admissibleColourings T hm hc, fun e => ?_⟩⟩
        have := hb e
        obtain ⟨s, rfl⟩ := hr
        rw [Nat.even_iff]
        show (if c e % 2 = 0 then c e else 2 * s + 1 - 2 - c e) % 2 = 0
        split_ifs <;> omega
      · rintro ⟨ε, c⟩ hp
        obtain ⟨hε, hc⟩ := Finset.mem_product.mp hp
        obtain ⟨hc, hev⟩ := Finset.mem_filter.mp hc
        obtain ⟨hbε, -⟩ := (mem_admissibleColourings_iff T 3 ε).1 hε
        obtain ⟨hb, -⟩ := (mem_admissibleColourings_iff T r c).1 hc
        have key : ∀ e, complementAlong r ε c e % 2 = ε e := by
          intro e
          have h1 := hbε e
          have h2 := hb e
          have h3 : Even (c e) := hev e
          rw [Nat.even_iff] at h3
          obtain ⟨s, rfl⟩ := hr
          unfold complementAlong
          split_ifs <;> omega
        refine Prod.ext (funext key) (funext fun e => ?_)
        have h2 := hb e
        show (if complementAlong r ε c e % 2 = 0 then complementAlong r ε c e
          else r - 2 - complementAlong r ε c e) = c e
        rw [key e]
        unfold complementAlong
        split_ifs <;> omega
      · intro c hc
        obtain ⟨hb, -⟩ := (mem_admissibleColourings_iff T r c).1 hc
        funext e
        have := hb e
        show complementAlong r (fun e => c e % 2) (complementAlong r (fun e => c e % 2) c) e = c e
        simp only [complementAlong]
        split_ifs <;> omega
      · rintro ⟨ε, c⟩ hp
        obtain ⟨hε, hc⟩ := Finset.mem_product.mp hp
        exact (hinv ε hε c (Finset.mem_filter.mp hc).1).symm
    rw [← h1, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [turaevViro_eq_sum_weights T r A hq, turaevViroSO3_eq_sum_weights T r A hq,
    turaevViro_level_three hB T, hsum]
  rw [show (-2 * (r : K)) = -(r : K) * 2 by ring, ← div_div, div_pow]
  ring

/-! ### The rotated tetrahedron -/

/-- The state sum at the level `3` of the rotated tetrahedron, which has one vertex: there are two
admissible colourings, both of weight `1`, so that `TV_3 = 2 η₃²`, for every `A` with
`[2] ≠ 0`. -/
theorem turaevViro_rotated_three (A : Kˣ) (h : qInt (A ^ 2) 2 ≠ (0 : K)) :
    rotated.turaevViro 3 A = 2 * ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 3)) := by
  show rotatedTetrahedron.turaevViro 3 A = _
  rw [turaevViro, card_vertex, sum_admissibleColourings]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    rotatedTetrahedron.kauffmanLinsWeight_colouring]
  rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  have h1 : tet A 1 0 1 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have h2 : theta A 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h3 : theta A 1 1 0 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h4 : tet A 0 0 0 0 0 0 = 1 := by
    simp [tet, Fin.prod_univ_succ]
  have h5 : theta A 0 0 0 = 1 := by
    simp [theta]
  rw [h1, h2, h3, h4, h5]
  simp only [pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, zero_add, qInt_one]
  norm_num
  field_simp
  ring

/-- At a primitive sixth root of unity `A` the state sum at the level `3` of the rotated
tetrahedron is `1`: there `η₃² = 1/2`. -/
theorem turaevViro_rotated_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    rotated.turaevViro 3 A = 1 := by
  have hx := sq_sq_add_sq_add_one_of_isPrimitiveRoot_six hA
  have hinv := val_inv_sq_of_isPrimitiveRoot_six hA
  have h2 : qInt (A ^ 2) 2 = (-1 : K) := by
    rw [qInt_two, hinv, Units.val_pow_eq_pow_val]
    linear_combination hx
  rw [turaevViro_rotated_three A (by rw [h2]; norm_num), hinv, Units.val_pow_eq_pow_val]
  field_simp
  linear_combination (-(A : K) ^ 4 + 3 * (A : K) ^ 2 - 3) * hx

/-- At `A = 2` in the rational numbers the state sum at the level `3` of the rotated tetrahedron
is `2 η₃² = -75/16`. -/
theorem turaevViro_rotated_rat :
    rotated.turaevViro 3 (Units.mk0 (2 : ℚ) two_ne_zero) = -75 / 16 := by
  show rotatedTetrahedron.turaevViro 3 _ = _
  rw [turaevViro, card_vertex, sum_admissibleColourings]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    rotatedTetrahedron.kauffmanLinsWeight_colouring]
  rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 2 = 1 from rfl]
  norm_num

/-- At `A = 2` in the rational numbers the `SO(3)` state sum at the level `5` of the rotated
tetrahedron is `-3330765/65792`: the admissible colourings with even colours are those with the
colours `(0, 0)`, `(2, 0)` and `(2, 2)`. -/
theorem turaevViroSO3_rotated_rat :
    rotated.turaevViroSO3 5 (Units.mk0 (2 : ℚ) two_ne_zero) = -3330765 / 65792 := by
  show rotatedTetrahedron.turaevViroSO3 5 _ = _
  rw [turaevViroSO3, card_vertex, Finset.sum_filter, sum_admissibleColourings]
  simp only [forall_even_colouring, rotatedTetrahedron.kauffmanLinsWeight_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 3 = 1 from rfl, hI]
  norm_num

/-- At a primitive tenth root of unity `A`, where `[5] = 0`, `[4] = -1` and `[3] = -[2]`, the six
admissible colourings of the rotated tetrahedron at the level `5`, with the colours `(0, 0)`,
`(1, 0)`, `(1, 2)`, `(2, 0)`, `(2, 2)` and `(3, 0)`, have the weights `1`, `1`, `-1`, `1`, `-1`
and `1`. -/
theorem kauffmanLinsWeight_rotated_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    rotated.kauffmanLinsWeight A (rotatedColouring 0 0) = 1 ∧
      rotated.kauffmanLinsWeight A (rotatedColouring 1 0) = 1 ∧
      rotated.kauffmanLinsWeight A (rotatedColouring 1 2) = -1 ∧
      rotated.kauffmanLinsWeight A (rotatedColouring 2 0) = 1 ∧
      rotated.kauffmanLinsWeight A (rotatedColouring 2 2) = -1 ∧
      rotated.kauffmanLinsWeight A (rotatedColouring 3 0) = 1 := by
  have hv : (A ^ 2) ^ 5 = 1 := by rw [← pow_mul]; exact hA.pow_eq_one
  have hne : ((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) ≠ 0 :=
    val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (r := 5) (by norm_num) hA
  have q5 : qInt (A ^ 2) 5 = (0 : K) := qInt_natCast_eq_zero_of_pow_eq_one hv hne
  have q4 : qInt (A ^ 2) 4 = (-1 : K) := by
    have h := qInt_natCast_sub_of_pow_eq_one hv hne 1
    rw [qInt_one] at h
    exact h
  have q3 : qInt (A ^ 2) 3 = -qInt (A ^ 2) 2 := qInt_natCast_sub_of_pow_eq_one hv hne 2
  have h2 : qInt (A ^ 2) 2 ≠ (0 : K) := by
    intro h
    have hx := qInt_two_mul (v := A ^ 2) (R := K) 2
    rw [show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl, q3, qInt_one, h] at hx
    norm_num at hx
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  have key : ∀ a b : ℕ, rotated.kauffmanLinsWeight A (rotatedColouring a b) =
      ((-1) ^ a * qInt (A ^ 2) (a + 1)) * ((-1) ^ b * qInt (A ^ 2) (b + 1)) *
        tet A a b a a b a / (theta A a b a * theta A a a b) :=
    rotatedTetrahedron.kauffmanLinsWeight_colouring A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key]
    simp [theta, tet, Fin.prod_univ_succ]
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
    exact h2
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3]
    field_simp
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3]
    field_simp
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp
  · rw [key]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp

/-- For a primitive tenth root of unity `A` of a field, `A ^ 5 = -1`, the inverse of `A` is
`-A ^ 4` and the inverse of `A ^ 2` is `-A ^ 3`. -/
theorem val_pow_five_of_isPrimitiveRoot_ten {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    (A : K) ^ 5 = -1 ∧ ((A⁻¹ : Kˣ) : K) = -(A : K) ^ 4 ∧
      (((A ^ 2)⁻¹ : Kˣ) : K) = -(A : K) ^ 3 := by
  have h10 : (A : K) ^ 10 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  have hne : (A : K) ^ 5 ≠ 1 := fun h =>
    hA.pow_ne_one_of_pos_of_lt (l := 5) (by norm_num) (by norm_num)
      (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))
  have h5 : (A : K) ^ 5 = -1 := by
    have h : ((A : K) ^ 5 - 1) * ((A : K) ^ 5 + 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨h5, ?_, ?_⟩
  · rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -h5)
  · rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -h5)

/-- At a primitive tenth root of unity `A` the `SO(3)` state sum at the level `5` of the rotated
tetrahedron is `(2 + A + A⁻¹) / 5`: the three admissible colourings with even colours, `(0, 0)`,
`(2, 0)` and `(2, 2)`, have the weights `1`, `1` and `-1`, and `η'₅² = (2 + A + A⁻¹) / 5`. -/
theorem turaevViroSO3_rotated_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    rotated.turaevViroSO3 5 A = (2 + (A : K) + ((A⁻¹ : Kˣ) : K)) / 5 := by
  obtain ⟨w00, -, -, w20, w22, -⟩ := kauffmanLinsWeight_rotated_level_five hA
  obtain ⟨h5, hinv, hinv2⟩ := val_pow_five_of_isPrimitiveRoot_ten hA
  have e00 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 0 0) = 1 := w00
  have e20 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 2 0) = 1 := w20
  have e22 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 2 2) = -1 := w22
  show rotatedTetrahedron.turaevViroSO3 5 _ = _
  rw [turaevViroSO3, card_vertex, Finset.sum_filter, sum_admissibleColourings]
  simp only [forall_even_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  rw [e00, e20, e22, hinv, hinv2, Units.val_pow_eq_pow_val, pow_one, Nat.cast_ofNat, div_neg]
  linear_combination (-(2 + (A : K)) / 5) * h5

/-- At a primitive tenth root of unity `A` the state sum at the level `5` of the rotated
tetrahedron is `(2 + A + A⁻¹) / 5` as well: the weights of its six admissible colourings add up
to `2`, and `η₅²` is half of `η'₅²`.  As `TV_3 = 1` for this triangulation, the two values
computed here agree with the identity `TV_5 = TV_3 · TV'_5`. -/
theorem turaevViro_rotated_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    rotated.turaevViro 5 A = (2 + (A : K) + ((A⁻¹ : Kˣ) : K)) / 5 := by
  obtain ⟨w00, w10, w12, w20, w22, w30⟩ := kauffmanLinsWeight_rotated_level_five hA
  obtain ⟨h5, hinv, hinv2⟩ := val_pow_five_of_isPrimitiveRoot_ten hA
  have e00 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 0 0) = 1 := w00
  have e10 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 1 0) = 1 := w10
  have e12 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 1 2) = -1 := w12
  have e20 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 2 0) = 1 := w20
  have e22 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 2 2) = -1 := w22
  have e30 : rotatedTetrahedron.kauffmanLinsWeight A (colouring 3 0) = 1 := w30
  have h10 : ((10 : ℕ) : K) ≠ 0 := (IsPrimitiveRoot.coe_units_iff.mpr hA).neZero'.ne
  have h2 : (2 : K) ≠ 0 := fun h => h10 (by push_cast; linear_combination (5 : K) * h)
  have h5' : (5 : K) ≠ 0 := fun h => h10 (by push_cast; linear_combination (2 : K) * h)
  show rotatedTetrahedron.turaevViro 5 _ = _
  rw [turaevViro, card_vertex, sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  rw [e00, e10, e12, e20, e22, e30, hinv, hinv2, Units.val_pow_eq_pow_val, pow_one,
    Nat.cast_ofNat]
  field_simp
  linear_combination (-2 * (2 + (A : K))) * h5

/-! ### The doubled tetrahedron: the 3-sphere and the 3-ball -/

/-- The state sum at the level `3` of the doubled tetrahedron with any ideal vertices, two
tetrahedra glued along their boundaries, with six edges: the colouring zero has the weight `1` and
the seven other admissible colourings have the weight `[2]²`, so that
`TV_3 = η₃^(2|V|) (1 + 7 [2]²)` with `|V|` the number of the vertices that are not ideal, for
every `A` with `[2] ≠ 0`: this is `η₃⁸ (1 + 7 [2]²)` without ideal vertices and
`η₃⁶ (1 + 7 [2]²)` with one ideal vertex. -/
theorem turaevViro_doubled_three (A : Kˣ) (h : qInt (A ^ 2) 2 ≠ (0 : K)) (I : Fin 4 → Prop) :
    (doubled I).turaevViro 3 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 3)) ^ Nat.card {a : Fin 4 // ¬ I a} *
        (1 + 7 * qInt (A ^ 2) 2 ^ 2) := by
  show (doubledTetrahedron I).turaevViro 3 A = _
  rw [turaevViro, Nat.card_congr (doubledTetrahedron.vertexEquiv I),
    doubledTetrahedron.sum_admissibleColourings_three]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    doubledTetrahedron.kauffmanLinsWeight_colouring, prod_tetEdge,
    doubledTetrahedron.coboundary_mk']
  have t0 : tet A 0 0 0 0 0 0 = 1 := by
    simp [tet, Fin.prod_univ_succ]
  have t1 : tet A 1 1 0 0 0 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t2 : tet A 1 0 1 0 1 0 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t3 : tet A 0 1 1 1 0 0 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t4 : tet A 0 1 1 0 1 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t5 : tet A 1 0 1 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t6 : tet A 1 1 0 1 1 0 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t7 : tet A 0 0 0 1 1 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have h0 : theta A 0 0 0 = 1 := by
    simp [theta]
  have h1 : theta A 1 1 0 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h2 : theta A 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h3 : theta A 0 1 1 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have e3 : ∀ x : K, x ≠ 0 → x * x * x * (x * x) / (x * x * x) = x ^ 2 := fun x hx => by
    field_simp
  have e4 : ∀ x : K, x ≠ 0 → x * x * x * x * (x * x) / (x * x * x * x) = x ^ 2 := fun x hx => by
    field_simp
  simp [t0, t1, t2, t3, t4, t5, t6, t7, h0, h1, h2, h3]
  rw [e3 _ h, e4 _ h]
  ring

/-- At a primitive sixth root of unity `A` the state sum at the level `3` of the doubled
tetrahedron without ideal vertices is `1/2`: there `[2] = -1` and `η₃² = 1/2`. -/
theorem turaevViro_doubled_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    (doubled fun _ => False).turaevViro 3 A = 1 / 2 := by
  have hx := sq_sq_add_sq_add_one_of_isPrimitiveRoot_six hA
  have hinv := val_inv_sq_of_isPrimitiveRoot_six hA
  have h2 : qInt (A ^ 2) 2 = (-1 : K) := by
    rw [qInt_two, hinv, Units.val_pow_eq_pow_val]
    linear_combination hx
  have h3 : ((A : K) ^ 2 - ((A : K) ^ 2) ^ 2) ^ 2 = -3 := by
    linear_combination (((A : K) ^ 2) ^ 2 - 3 * (A : K) ^ 2 + 3) * hx
  rw [turaevViro_doubled_three A (by rw [h2]; norm_num), hinv, Units.val_pow_eq_pow_val, h2, h3,
    Nat.card_eq_fintype_card]
  norm_num [Fintype.card_subtype_compl]

/-- The 3-sphere has a triangulation by two tetrahedra, glued as in the doubled tetrahedron, whose
state sum at the level `3`, at a primitive sixth root of unity, is `1/2`, the value `2^(b₂ - b₀)`
of the source: the sphere is connected and its second Betti number is zero. -/
theorem exists_triangulation_sphere_turaevViro_three [CharZero K] {A : Kˣ}
    (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ T.turaevViro 3 A = 1 / 2 := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  exact ⟨{ doubled fun _ => False with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    turaevViro_doubled_level_three hA⟩

/-- The same triangulation of the 3-sphere has the `SO(3)` state sum `1` at the level `3`, at a
primitive sixth root of unity: only the colouring zero has even colours, and `η'₃² = 1`. -/
theorem exists_triangulation_sphere_turaevViroSO3_three [CharZero K] {A : Kˣ}
    (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ T.turaevViroSO3 3 A = 1 := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  refine ⟨{ doubled fun _ => False with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  have hx := sq_sq_add_sq_add_one_of_isPrimitiveRoot_six hA
  have hinv := val_inv_sq_of_isPrimitiveRoot_six hA
  have h3 : ((A : K) ^ 2 - ((A : K) ^ 2) ^ 2) ^ 2 = -3 := by
    linear_combination (((A : K) ^ 2) ^ 2 - 3 * (A : K) ^ 2 + 3) * hx
  rw [turaevViroSO3_three, hinv, Units.val_pow_eq_pow_val, h3]
  norm_num

/-- The state sum at the level `3` of the doubled tetrahedron with any ideal vertices, at a
primitive sixth root of unity: it has eight admissible colourings, and only the vertices that are
not ideal count, so that `TV_3 = 8 / 2^|V|`: this is `1/2` without ideal vertices, `1` with one
ideal vertex and `8` with all four vertices ideal. -/
theorem turaevViro_doubled_ideal_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6)
    (I : Fin 4 → Prop) :
    (doubled I).turaevViro 3 A = 8 / 2 ^ Nat.card {a : Fin 4 // ¬ I a} := by
  rw [turaevViro_level_three hA, card_admissibleColourings_doubled, card_vertex_doubled]
  norm_num

/-- The closed 3-ball has a partially ideal triangulation by two tetrahedra, glued as in the
doubled tetrahedron with the vertex `0` ideal, whose state sum at the level `3`, at a primitive
sixth root of unity, is `1`, the value `2^b₂` of the source for a connected manifold with
boundary: the ideal vertex is not counted among the vertices. -/
theorem exists_triangulation_closedBall_turaevViro_three [CharZero K] {A : Kˣ}
    (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SameGluing (doubled fun a => a = 0) T ∧ T.turaevViro 3 A = 1 := by
  obtain ⟨e, -⟩ := exists_realization_doubled_homeomorph_closedBall
  refine ⟨{ doubled fun a => a = 0 with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  show (doubled fun a => a = 0).turaevViro 3 A = 1
  rw [turaevViro_doubled_ideal_level_three hA, Nat.card_eq_fintype_card]
  norm_num [Fintype.card_subtype_compl]

/-- The `SO(3)` state sum at the level `3` of the doubled tetrahedron with any ideal vertices, for
every `A`: only the colouring zero has even colours, and only the vertices that are not ideal
count, so that `TV'_3 = η'₃^(2|V|)` with `|V|` the number of the vertices that are not ideal. -/
theorem turaevViroSO3_doubled_ideal_three (A : Kˣ) (I : Fin 4 → Prop) :
    (doubled I).turaevViroSO3 3 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-3)) ^ Nat.card {a : Fin 4 // ¬ I a} := by
  rw [turaevViroSO3_three, card_vertex_doubled]

/-- The closed 3-ball has a partially ideal triangulation by two tetrahedra, glued as in the
doubled tetrahedron with the vertex `0` ideal, whose `SO(3)` state sum at the level `3` at `A = 2`
in the rational numbers is `η'₃⁶ = (-75/16)³ = -421875/4096`: the three vertices that are not
ideal are counted, and the ideal vertex is not. -/
theorem exists_triangulation_closedBall_turaevViroSO3_rat :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SameGluing (doubled fun a => a = 0) T ∧
        T.turaevViroSO3 3 (Units.mk0 (2 : ℚ) two_ne_zero) = -421875 / 4096 := by
  obtain ⟨e, -⟩ := exists_realization_doubled_homeomorph_closedBall
  refine ⟨{ doubled fun a => a = 0 with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  show (doubled fun a => a = 0).turaevViroSO3 3 _ = _
  rw [turaevViroSO3_doubled_ideal_three, Nat.card_eq_fintype_card]
  norm_num [Fintype.card_subtype_compl, Units.val_zpow_eq_zpow_val]

end TuraevViro.StateSumSanity
