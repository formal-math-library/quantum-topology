/-
Tests for the connected sum of a knot with a long knot.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Links3.Knot.HalfSpaceChart
import Canon.Published3.Knot.LongKnotClosure
import Canon.Published3.Knot.TiedLongKnot

/-!
# Tests for `Published3.LongKnot.IsTiedInto`

Tying the straight line into a knot does nothing, and nothing else has this effect.  A long knot
tied into the trivial knot gives its closure.  Every connected sum of two closed knots, in the
sense of `Knot.IsConnectedSum`, comes from a long knot tied into the first of them.
-/

namespace Published3.LongKnot.TiedSanity

open scoped Manifold ContDiff
open Knot

section

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N] {o : Manifold.Orientation (𝓡 3) N} {K M : Link (𝓡 3) N 1}
  {J : Knot.LongKnot}

/-- Degenerate case. Tying the straight line into a knot does not change the knot. -/
theorem eq_of_isTiedInto_straight (h : IsTiedInto o K straight M) : M = K := by
  obtain ⟨φ, a, b, u, -, -, -, -, -, h1, h2⟩ := h
  refine Link.ext fun i θ => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hp : Function.Periodic (fun t => (M 0 t, K 0 t)) (2 * Real.pi) := fun t =>
    Prod.ext (M.periodic 0 t) (K.periodic 0 t)
  obtain ⟨t, ht, he⟩ := hp.exists_mem_Ioc Real.two_pi_pos θ a
  obtain ⟨hM, hK⟩ := Prod.mk.inj he
  rw [hM, hK]
  rcases lt_or_ge t b with hb | hb
  · exact (h1 t ⟨ht.1, hb⟩).2.trans (h1 t ⟨ht.1, hb⟩).1.symm
  · exact (h2 t ⟨hb, ht.2⟩).2

/-- Non-example. Tying in any other long knot changes the knot. -/
theorem eq_straight_of_isTiedInto_self (h : IsTiedInto o K J K) : J = straight := by
  obtain ⟨φ, a, b, u, hφ, -, -, -, hu, h1, -⟩ := h
  refine Knot.LongKnot.ext fun s => ?_
  obtain ⟨t, ht, rfl⟩ := hu (Set.mem_univ s)
  exact hφ.injective ((h1 t ht).2.symm.trans (h1 t ht).1)

end

/-- Example. Tying the long knot `J` into the closure of the straight line, a trivial knot, gives
the closure of `J`. -/
theorem isTiedInto_closure (J : Knot.LongKnot) :
    IsTiedInto (Manifold.sphereOrientation 3) (closure straight) J (closure J) := by
  have hc (t : ℝ) (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : Real.cos (t / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  refine ⟨stereoInv, -Real.pi, Real.pi, fun θ => Real.tan (θ / 2), isOpenEmbedding_stereoInv,
    contMDiff_stereoInv, preserves_stereoInv, fun s hs t ht hst => ?_, fun s _ => ?_,
    fun t ht => ⟨Subtype.ext (if_neg (hc t ht)), Subtype.ext (if_neg (hc t ht))⟩, fun t ht => ?_⟩
  · exact Real.strictMonoOn_tan ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
  · refine ⟨2 * Real.arctan s, ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.neg_pi_div_two_lt_arctan s]
    · linarith [Real.arctan_lt_pi_div_two s]
    · simp [Real.tan_arctan]
  · obtain rfl : t = Real.pi := le_antisymm (by linarith [ht.2]) ht.1
    have h1 (J : Knot.LongKnot) :
        (closure J 0 Real.pi : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, 1] :=
      if_pos Real.cos_pi_div_two
    refine ⟨?_, Subtype.ext ((h1 J).trans (h1 straight).symm)⟩
    rintro ⟨x, hx⟩
    refine stereoInv_apply_three_ne_one x ?_
    rw [hx, h1]
    rfl

/-- Property. Every connected sum of knots of `ℝ³` comes from a long knot: if `k` is the sum of `k₁`
and `k₂` in the standard position, then `k` arises from `k₁` by tying in the long knot that `k₂` is
in a chart of the half-space `x > 0`. -/
theorem isTiedInto_of_isSumPosition {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    IsTiedInto (Manifold.Orientation.euclidean 3) k₁ (ofLeftCapped h.2.1) k := by
  obtain ⟨⟨c, hc, h1, h1'⟩, h2, h3, h4⟩ := h
  have hcos (t : ℝ) (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ht
  refine ⟨toHalfSpace, -(Real.pi / 2), Real.pi / 2, Real.tan, isOpenEmbedding_toHalfSpace,
    contDiff_toHalfSpace.contMDiff, preserves_toHalfSpace, Real.strictMonoOn_tan,
    Real.surjOn_tan, fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rw [h1 t (hc.trans (hcos t ht))]
    simp [toHalfSpace, Knot.LongKnot.line, Real.arctan_tan ht.1 ht.2]
  · change _ = toHalfSpace (ofHalfSpace (k₂ 0 (Real.arctan (Real.tan t))))
    rw [toHalfSpace_ofHalfSpace (IsLeftCapped.arctan_pos h2 _), Real.arctan_tan ht.1 ht.2,
      h3 t (hcos t ht).le]
  · have h0 : Real.cos t ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
    refine ⟨?_, h4 t h0⟩
    rintro ⟨x, hx⟩
    have hx0 := toHalfSpace_zero_pos x
    rw [hx] at hx0
    rcases h0.lt_or_eq with h0 | h0
    · exact lt_asymm hx0 (h1' t h0)
    · rw [h1 t (h0 ▸ hc)] at hx0
      exact hx0.ne' h0

end Published3.LongKnot.TiedSanity
