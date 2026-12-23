/-
Tests for the identities of the Pachner moves.
-/
import Canon.Published3.StateSum.PachnerIdentities
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.StateSum.GaugeWeights
import Canon.Lemmas.StateSum.LabelModel
import Canon.Lemmas.TuraevViro.FiniteField
import Canon.TuraevViro.StateSum
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the identities of the Pachner moves

The coefficients of Kauffman and Lins satisfy the identities at the levels `3` and `5`, with the
factor of the Turaev–Viro state sum for a vertex.  So do the weights of gauge theory with the group
of two elements, with the factor `1 / 2` and no other.
-/

namespace Published3.StateSumPachnerSanity

open StateSumWeights TuraevViro QuantumGroup

attribute [local instance] fact_prime_eleven

/-- For an admissible colouring `c` of the edges of a triangulation the product of the weights
`kauffmanLins A r id` of its edges, triangles and tetrahedra is the summand of `c` in the
Turaev–Viro state sum. -/
theorem prod_kauffmanLins {K M : Type*} [Field K] [TopologicalSpace M] (T : GluedTetrahedra M)
    (A : Kˣ) (r : ℕ) {c : T.Edge → ℕ} (hc : c ∈ T.admissibleColourings r) :
    (∏ e, (kauffmanLins A r id).edge (c e)) *
        (∏ t, (kauffmanLins A r id).tetrahedron (T.colour c t 0 1 (by decide))
          (T.colour c t 0 2 (by decide)) (T.colour c t 1 2 (by decide))
          (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide))
          (T.colour c t 0 3 (by decide))) *
        ∏ f : T.Face, (kauffmanLins A r id).triangle (T.sideColours c (T.side (f, false))).1
          (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2 =
      T.kauffmanLinsWeight A c := by
  have h (f : T.Face) := (Finset.mem_filter.mp hc).2 (T.side (f, false))
  simp only [kauffmanLins, id, h, if_true, Finset.prod_inv_distrib,
    GluedTetrahedra.kauffmanLinsWeight]
  rw [div_eq_mul_inv]

/-- An edge of the colour `1` has the weight `-(A² + A⁻²)`, the value of a closed loop. -/
theorem kauffmanLins_edge {K J : Type*} [Field K] (A : Kˣ) (r : ℕ) (c : J → ℕ) (i : J)
    (hi : c i = 1) : (kauffmanLins A r c).edge i = -((A : K) ^ 2 + (A : K)⁻¹ ^ 2) := by
  have h : qInt (A ^ 2) ((1 : ℕ) + 1) = (A : K) ^ 2 + (A : K)⁻¹ ^ 2 := by
    rw [Nat.cast_one, one_add_one_eq_two, qInt_two, inv_pow, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
  change (-1) ^ c i * qInt (A ^ 2) (c i + 1) = _
  rw [hi, h, pow_one, neg_one_mul]

set_option synthInstance.maxSize 1000 in
/-- At the level `5` and a primitive tenth root of unity the coefficients with the even colours `0`
and `2` satisfy the identities, with the factor `η'² = (A² - A⁻²)² / (-5)` for a vertex. -/
theorem isMoveInvariant_level_five :
    (kauffmanLins (Units.mk (7 : ZMod 11) 8 (by decide) (by decide)) 5 ![0, 2]).IsMoveInvariant
      ((7 ^ 2 - 8 ^ 2) ^ 2 / (-5)) := by
  constructor
  · decide +kernel
  unfold IsOneFour
  decide +kernel

/-- The number `13` is prime. -/
theorem fact_prime_thirteen : Fact (Nat.Prime 13) :=
  ⟨by norm_num⟩

attribute [local instance] fact_prime_thirteen in
set_option synthInstance.maxSize 1000 in
/-- At the level `3` and a primitive twelfth root of unity the coefficients with the colours `0`
and `1` satisfy the identities, with the factor `η² = (A² - A⁻²)² / (-6)` for a vertex. -/
theorem isMoveInvariant_level_three :
    (kauffmanLins (Units.mk (2 : ZMod 13) 7 (by decide) (by decide)) 3 ![0, 1]).IsMoveInvariant
      ((2 ^ 2 - 7 ^ 2) ^ 2 / (-6)) := by
  constructor
  · decide +kernel
  unfold IsOneFour
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- The weights of gauge theory with the group of two elements, by which a colouring counts when the
colours around every triangle add up to zero, satisfy the identities with the factor `1 / 2` for a
vertex. -/
theorem isMoveInvariant_gauge : StateSum.gaugeWeights.IsMoveInvariant (1 / 2) := by
  constructor
  · decide +kernel
  unfold IsOneFour
  decide +kernel

/-- The factor for a vertex is determined by the weights, if a tetrahedron with admissible colours
has a weight that is not zero. -/
theorem factor_unique {K J : Type*} [Field K] [Fintype J] (W : StateSumWeights K J) {κ κ' : K}
    (h : W.IsOneFour κ) (h' : W.IsOneFour κ') (i j k l m n : J) (h₁ : W.triangle i j k ≠ 0)
    (h₂ : W.triangle i m n ≠ 0) (h₃ : W.triangle j l n ≠ 0) (h₄ : W.triangle k l m ≠ 0)
    (h0 : W.tetrahedron i j k l m n ≠ 0) : κ = κ' := by
  have h5 := h i j k l m n h₁ h₂ h₃ h₄
  exact mul_right_cancel₀ (right_ne_zero_of_mul (h5 ▸ h0))
    (h5.symm.trans (h' i j k l m n h₁ h₂ h₃ h₄))

/-- So the weights of gauge theory do not satisfy the identity of the 1–4 move with the factor
`1`. -/
theorem not_isOneFour_gauge : ¬ StateSum.gaugeWeights.IsOneFour 1 := fun h =>
  absurd (factor_unique _ h isMoveInvariant_gauge.isOneFour 0 0 0 0 0 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) one_ne_zero) (by norm_num)

/-- They are not invariant under the moves with this factor. -/
theorem not_isMoveInvariant_gauge : ¬ StateSum.gaugeWeights.IsMoveInvariant 1 := fun h =>
  not_isOneFour_gauge h.isOneFour

/-- With two colours and all weights equal to `1` the identity of the 1–4 move holds with the factor
`1 / 16`, but the identity of the 2–3 move does not hold. -/
theorem isOneFour_one_and_not_isMoveInvariant {W : StateSumWeights ℚ (Fin 2)}
    (h₁ : ∀ i, W.edge i = 1) (h₂ : ∀ i j k, W.triangle i j k = 1)
    (h₃ : ∀ i j k l m n, W.tetrahedron i j k l m n = 1) :
    W.IsOneFour (1 / 16) ∧ ¬ W.IsMoveInvariant (1 / 16) := by
  refine ⟨fun i j k l m n _ _ _ _ => ?_, fun h => ?_⟩
  · simp only [h₁, h₂, h₃]
    norm_num
  · have h1 := h.isTwoThree 0 0 0 0 0 0 0 0 0
    simp [h₁, h₂, h₃] at h1

/-- For weights that are `0` or `1` on triangles, the identity of the 1–4 move is the identity that
the library uses for state sums in which the weights of the triangles are absorbed in those of the
tetrahedra; there the factor for a vertex is the inverse of the sum of the squares of the weights of
the edges. -/
theorem isOneFour_iff_stateSum {K J : Type*} [Field K] [Fintype J] {W : StateSumWeights K J} {κ : K}
    (hW : ∀ i j k, W.triangle i j k = 0 ∨ W.triangle i j k = 1)
    (h0 : ∀ i j k l m n, W.tetrahedron i j k l m n ≠ 0 → W.triangle i j k ≠ 0 ∧
      W.triangle i m n ≠ 0 ∧ W.triangle j l n ≠ 0 ∧ W.triangle k l m ≠ 0)
    (hκ : κ * ∑ i, W.edge i ^ 2 = 1) :
    W.IsOneFour κ ↔ StateSum.IsOneFour W.edge
      (fun i j k l m n (_ _ _ _ : Unit) => W.tetrahedron i j k l m n)
      (fun i j k l m n (_ _ _ _ : Unit) => W.tetrahedron i j k l m n) := by
  have hs := W.triangle_swap'
  have h1 {x y z : J} (h : W.triangle x y z ≠ 0) : W.triangle x z y = 1 :=
    (hs x y z).trans ((hW x y z).resolve_left h)
  have hr (x y z u v w : J) : W.tetrahedron x y z u v w = W.tetrahedron w x v z u y := by
    rw [← W.tetrahedron_flip x y z u v w, ← W.tetrahedron_swap', ← W.tetrahedron_swap]
  have key (i j k l m n a b c d : J) :
      W.triangle i a b * W.triangle j a c * W.triangle k b c * W.triangle l c d * W.triangle m b d *
          W.triangle n a d *
        (W.tetrahedron i j k c b a * W.tetrahedron i n m d b a * W.tetrahedron j n l d c a *
          W.tetrahedron k m l d c b) =
        W.tetrahedron a i b k c j * W.tetrahedron a j c l d n * W.tetrahedron b c k l m d *
          W.tetrahedron a i b m d n := by
    rw [← hr i j k c b a, ← hr j n l d c a, ← hr i n m d b a, W.tetrahedron_swap' b k c l d m,
      ← hr k m l d c b]
    by_cases h : W.tetrahedron i j k c b a * W.tetrahedron i n m d b a *
      W.tetrahedron j n l d c a * W.tetrahedron k m l d c b = 0
    · rw [h, mul_zero, ← h]
      ring
    · obtain ⟨⟨⟨hA, hB⟩, hC⟩, -⟩ := by simpa only [mul_ne_zero_iff] using h
      obtain ⟨-, hA₁, hA₂, hA₃⟩ := h0 _ _ _ _ _ _ hA
      obtain ⟨-, -, hB₂, hB₃⟩ := h0 _ _ _ _ _ _ hB
      rw [h1 hA₁, h1 hA₂, h1 hA₃, h1 hB₂, h1 hB₃, h1 (h0 _ _ _ _ _ _ hC).2.2.2]
      ring
  have hS (i j k l m n : J) :
      ∑ a, ∑ b, ∑ c, ∑ d, W.edge a * W.edge b * W.edge c * W.edge d *
        (W.triangle i a b * W.triangle j a c * W.triangle k b c * W.triangle l c d *
          W.triangle m b d * W.triangle n a d) *
        (W.tetrahedron i j k c b a * W.tetrahedron i n m d b a * W.tetrahedron j n l d c a *
          W.tetrahedron k m l d c b) =
      ∑ a, ∑ b, ∑ c, ∑ d, W.edge a * W.edge b * W.edge c * W.edge d *
        (W.tetrahedron a i b k c j * W.tetrahedron a j c l d n * W.tetrahedron b c k l m d *
          W.tetrahedron a i b m d n) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by rw [mul_assoc (W.edge a * _ * _ * _), key]
  unfold StateSum.IsOneFour
  simp only [Finset.univ_unique, Finset.sum_singleton, forall_const]
  refine ⟨fun h i j n k m l => ?_, fun h i j k l m n _ _ _ _ => ?_⟩
  · by_cases hA : W.triangle i j k ≠ 0 ∧ W.triangle i m n ≠ 0 ∧ W.triangle j l n ≠ 0 ∧
      W.triangle k l m ≠ 0
    · rw [h i j k l m n hA.1 hA.2.1 hA.2.2.1 hA.2.2.2, hS, ← mul_assoc, mul_comm (∑ i, _), hκ,
        one_mul]
    · rw [not_imp_comm.mp (h0 i j k l m n) hA, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      rw [← key]
      by_contra h3
      obtain ⟨-, -, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := by simpa only [mul_ne_zero_iff] using h3
      exact hA ⟨(h0 _ _ _ _ _ _ h4).1, hs i m n ▸ (h0 _ _ _ _ _ _ h5).1,
        hs j l n ▸ (h0 _ _ _ _ _ _ h6).1, hs k l m ▸ (h0 _ _ _ _ _ _ h7).1⟩
  · rw [hS, h, ← mul_assoc, hκ, one_mul]

end Published3.StateSumPachnerSanity
