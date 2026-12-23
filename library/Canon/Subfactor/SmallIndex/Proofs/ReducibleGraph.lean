import Canon.Lemmas.SmallIndexSubfactors.Reducible
import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.Ladder
import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.OfCorners
import Canon.Subfactor.ADE.Proofs.Existence
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# The principal graph of a reducible inclusion of small index

A reducible inclusion of factors of type II₁ of index below `3 + 2√2` and different from `4` has
two trivial corners of different traces, and the partial isometry between the corners makes it a
twisted corner. So its principal graph is the two-sided infinite path.

## Main results

* `SmallIndexSubfactors.isPrincipalGraph_dynkinAInftyInfty_of_not_isIrreducible`
-/

open scoped ENNReal
open VonNeumannAlgebra Subfactor

namespace SmallIndexSubfactors

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A reducible inclusion of small index has a corner of trace above one half. -/
theorem exists_corner_of_not_isIrreducible (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hred : ¬ IsIrreducible N M)
    (hlt : jonesIndex N M < ENNReal.ofReal (3 + 2 * √2)) (h4 : jonesIndex N M ≠ 4) :
    ∃ (p : H →L[ℂ] H) (t : ℝ), p ∈ M ∧ IsStarProjection p ∧ (∀ a ∈ N, a * p = p * a) ∧
      1 / 2 < t ∧ t < 1 ∧ (∀ τ, M.IsTrace τ → τ p = t) ∧
      (∀ x ∈ M, p * x * p = x → ∃ a ∈ N, x = a * p) ∧
      ∀ x ∈ M, (1 - p) * x * (1 - p) = x → ∃ a ∈ N, x = a * (1 - p) := by
  obtain ⟨-, p, t, hpM, hpN, hp, ht0, ht1, hhalf, hτp, -, -, hcp, hcq⟩ :=
    exists_corners_of_not_isIrreducible hN hM hNM hred hlt h4
  have hc : ∀ a ∈ N, a * p = p * a := mem_commutant_iff.1 hpN
  rcases lt_or_gt_of_ne hhalf with h | h
  · refine ⟨1 - p, 1 - t, sub_mem (one_mem M) hpM, hp.one_sub, fun a ha => ?_, by linarith,
      by linarith, fun τ hτ => ?_, hcq, fun x hx hfix => ?_⟩
    · rw [mul_sub, sub_mul, mul_one, one_mul, hc a ha]
    · rw [hτ.map_sub (one_mem M) hpM, hτ.map_one, hτp τ hτ]
      push_cast
      rfl
    · rw [sub_sub_cancel] at hfix ⊢
      exact hcp x hx hfix
  · exact ⟨p, t, hpM, hp, hc, h, ht1, hτp, hcp, hcq⟩

/-- A partial isometry between projections that exhausts one of them exhausts the smaller one. -/
theorem star_mul_self_eq_of_trace_lt {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    {p q v : H →L[ℂ] H} {a b : ℝ} (hqM : q ∈ M) (hvM : v ∈ M) (hq : IsStarProjection q)
    (hvvv : v * star v * v = v) (hvq : v * q = v) (hcase : star v * v = q ∨ v * star v = p)
    (hτq : τ q = b) (hτp : τ p = a) (hlt : b < a) : star v * v = q := by
  refine hcase.resolve_right fun hvv => ?_
  have hi := isStarProjection_star_mul_self_of_partialIsometry hvvv
  have hiq : star v * v * q = star v * v := by rw [mul_assoc, hvq]
  have hqi : q * (star v * v) = star v * v := by
    have := congrArg star hiq
    rwa [star_mul, hq.isSelfAdjoint.star_eq, hi.isSelfAdjoint.star_eq] at this
  have hiM : star v * v ∈ M := mul_mem (star_mem hvM) hvM
  have hnn := hτ.star_mul_self_nonneg (sub_mem hqM hiM)
  rw [star_sub, hq.isSelfAdjoint.star_eq, hi.isSelfAdjoint.star_eq, mul_sub, sub_mul, sub_mul,
    hq.isIdempotentElem.eq, hqi, hiq, hi.isIdempotentElem.eq, sub_self, sub_zero,
    hτ.map_sub hqM hiM, hτ.mul_comm (star_mem hvM) hvM, hvv, hτq, hτp, ← Complex.ofReal_sub] at hnn
  have := Complex.zero_le_real.1 hnn
  linarith

/-- **The principal graph of the reducible inclusions of small index** is the two-sided infinite
path. -/
theorem isPrincipalGraph_dynkinAInftyInfty_of_not_isIrreducible (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hred : ¬ IsIrreducible N M)
    (hlt : jonesIndex N M < ENNReal.ofReal (3 + 2 * √2)) (h4 : jonesIndex N M ≠ 4) :
    VonNeumannAlgebra.IsPrincipalGraph N M PointedGraph.dynkinAInftyInfty := by
  have hidx : jonesIndex N M ≠ ⊤ := hlt.ne_top
  obtain ⟨p, t, hpM, hp, hpN, ht, ht1, hτp, hcp, hcq⟩ :=
    exists_corner_of_not_isIrreducible hN hM hNM hred hlt h4
  obtain ⟨τ, -, n, -, -, hτ, -, -, -, -, -, E, -, -, tr, -, -, -, htr, hEN, hEl, hEr, -, -, -,
    htrc, htrE⟩ := exists_algebraic_data N M hN hM hNM hidx
  have hqM : 1 - p ∈ M := sub_mem (one_mem M) hpM
  obtain ⟨v, hvM, hvvv, hvq, hpv, hcase⟩ :=
    exists_partialIsometry_comparison M hM.1 hqM hpM hp.one_sub hp
  have hτq : τ (1 - p) = ((1 - t : ℝ) : ℂ) := by
    rw [hτ.map_sub (one_mem M) hpM, hτ.map_one, hτp τ hτ]
    push_cast
    rfl
  have hsv : star v * v = 1 - p := star_mul_self_eq_of_trace_lt hτ hqM hvM hp.one_sub hvvv hvq
    hcase hτq (hτp τ hτ) (by linarith)
  have hvp : v * p = 0 := by
    rw [← hvq, mul_assoc, sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, mul_zero]
  have hwp : star v * p = star v := by
    have := congrArg star hpv
    rwa [star_mul, hp.isSelfAdjoint.star_eq] at this
  have hpw : p * star v = 0 := by
    have := congrArg star hvp
    rwa [star_mul, hp.isSelfAdjoint.star_eq, star_zero] at this
  have htr1 : tr 1 = 1 := by rw [htr]; exact hτ.map_one
  let A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra
  have hcentral : ∀ a : A, (∀ b : A, a * b = b * a) → ∃ z : ℂ, a = z • 1 := fun a ha => by
    obtain ⟨z, hz⟩ := hN.1 _ a.2 (mem_commutant_iff.2 fun b hb =>
      congrArg (fun x : A => (x.1 : H →L[ℂ] H)) (ha ⟨⟨b, hNM hb⟩, hb⟩).symm)
    exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
  have hscalar : ∀ (w : M.toSubalgebra) (c : ℂ), (∀ a : A, (a : M.toSubalgebra) * w = w * a) →
      tr w = c → E w = c • 1 := fun w c hw hc => by
    obtain ⟨z, hz⟩ := hcentral ⟨E w, hEN w⟩ fun b => Subtype.ext (by
      show E w * b.1 = b.1 * E w
      rw [← hEr _ b.2, ← hw, hEl _ b.2])
    have hz' : E w = z • 1 := congrArg Subtype.val hz
    rw [hz', ← hc, ← htrE w, hz', map_smul, htr1, smul_eq_mul, mul_one]
  have hcomm : ∀ a : A, (a : M.toSubalgebra) * ⟨p, hpM⟩ = ⟨p, hpM⟩ * a := fun a =>
    Subtype.ext (hpN _ a.2)
  have hEP : E ⟨p, hpM⟩ = (t : ℂ) • 1 :=
    hscalar _ _ hcomm ((htr _).trans (hτp τ hτ))
  have hEQ : E (1 - ⟨p, hpM⟩) = ((1 - t : ℝ) : ℂ) • 1 := by
    refine hscalar _ _ (fun a => ?_) ((htr _).trans hτq)
    rw [mul_sub, sub_mul, mul_one, one_mul, hcomm a]
  obtain ⟨D, hD⟩ := exists_twistedCorner (p := (⟨p, hpM⟩ : M.toSubalgebra)) (v := ⟨v, hvM⟩)
    (w := ⟨star v, (star_mem hvM : star v ∈ M)⟩) (hN.isSimpleRing_comap hNM) hcentral
    (Subtype.ext hp.isIdempotentElem.eq) hcomm (Subtype.ext hsv) (Subtype.ext hpv)
    (Subtype.ext hvq) (Subtype.ext hwp) (Subtype.ext hpw)
    (fun x hx => by
      obtain ⟨a, ha, hxa⟩ := hcp x.1 x.2 (congrArg Subtype.val hx)
      exact ⟨⟨⟨a, hNM ha⟩, ha⟩, Subtype.ext hxa⟩)
    (fun x hx => by
      obtain ⟨a, ha, hxa⟩ := hcq x.1 x.2 (congrArg Subtype.val hx)
      exact ⟨⟨⟨a, hNM ha⟩, ha⟩, Subtype.ext hxa⟩)
    hEl htrc htr1 htrE ht ht1 hEP hEQ
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM hidx
  exact isPrincipalGraph_of_isomorphic hΓ (TwistedCorner.isomorphic_dynkinAInftyInfty D
    (fun k => ((isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx).1 k).1) hEl
    (Complex.ofReal_ne_zero.2 (by linarith : t ≠ 0))
    (Complex.ofReal_ne_zero.2 (by linarith : (1 : ℝ) - t ≠ 0)) (hD ▸ hEP) (hD ▸ hEQ)
    hΓ.2.2.2.2)

/-- The reducible inclusions of index in `(5, 21/4]` have the two-sided infinite path as principal
graph. -/
theorem isPrincipalGraph_dynkinAInftyInfty_of_five_lt (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h5 : 5 < jonesIndex N M)
    (hle : jonesIndex N M ≤ ENNReal.ofReal (21 / 4)) (hred : ¬ IsIrreducible N M) :
    VonNeumannAlgebra.IsPrincipalGraph N M PointedGraph.dynkinAInftyInfty := by
  have hlt : jonesIndex N M < ENNReal.ofReal (3 + 2 * √2) := by
    refine hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    have : (7 / 5 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h4 : jonesIndex N M ≠ 4 := fun h => by
    rw [h] at h5
    exact absurd h5 (by norm_num)
  exact isPrincipalGraph_dynkinAInftyInfty_of_not_isIrreducible hN hM hNM hred hlt h4

end SmallIndexSubfactors
