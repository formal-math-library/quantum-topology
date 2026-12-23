import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.KnotSurgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WRTEmptyDiagram
import Canon.Other.Proofs.QuantumInvariant.WRT.Pair

/-!
# The pair invariant of a surgery link without other components

With every component marked, `⟨M, ∅⟩` read from a diagram is `⟨·⟩'_p` at odd `p` and, for a
nonsingular linking matrix, `η θ_p` at even `p`, since the factors `η ⟨ω⟩` of the two curls are
inverse to each other at every `p ≥ 3`. So a framed link that Kirby moves lead to the empty link
gives `η`, the value of the sphere.

## Main results

* `Canon.LinkDiagram.bhmvKappa_mul_mirror`
* `Canon.SpatialFramedLink.pairValue_univ_eq_so3Eta`
-/

noncomputable section

open Finset

namespace Canon

namespace LinkDiagram

variable {p : ℕ} {a : ℂˣ} (D : LinkDiagram)

/-- The signature of all components is that of the linking matrix. -/
theorem subSignature_univ_eq :
    D.subSignature Finset.univ = (D.positiveIndex : ℤ) - D.negativeIndex := by
  let e : D.Component ≃ (Finset.univ : Finset D.Component) :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have h := IntegralForm.equivalent_realForm_reindex e D.doubledLinkingMatrix
  rw [subSignature, IntegralForm.signature, positiveIndex, negativeIndex, h.sigPos_eq,
    h.sigNeg_eq]
  rfl

/-- At even `p` the multi-bracket with all components marked is the Kirby bracket. -/
theorem pairBracket_univ_of_even (hp : Even p) :
    D.pairBracket p Finset.univ = D.kirbyBracket ((p - 1) / 2) := by
  rw [pairBracket, kirbyBracket]
  let e : (Finset.univ : Finset D.Component) ≃ D.Component :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  refine Fintype.sum_bijective (fun f i => f (e.symm i))
    (e.arrowCongr (Equiv.refl (Fin ((p - 1) / 2)))).bijective _ _ fun f => ?_
  refine congrArg₂ _ (Fintype.prod_equiv e _ _ fun i => ?_) (congrArg _ (funext fun i => ?_))
  · simp only [e.symm_apply_apply, bhmvColour, if_pos hp]
  · rw [dif_pos (Finset.mem_univ i), bhmvColour, if_pos hp]
    rfl

/-- At odd `p` the multi-bracket with all components marked has the even colours. -/
theorem pairBracket_univ_of_odd (hp : Odd p) :
    D.pairBracket p Finset.univ = D.evenKirbyBracket p := by
  have hne : ¬Even p := Nat.not_even_iff_odd.2 hp
  rw [pairBracket, evenKirbyBracket]
  let e : (Finset.univ : Finset D.Component) ≃ D.Component :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  refine Fintype.sum_bijective (fun f i => f (e.symm i))
    (e.arrowCongr (Equiv.refl (Fin ((p - 1) / 2)))).bijective _ _ fun f => ?_
  refine congrArg₂ _ (Fintype.prod_equiv e _ _ fun i => ?_) (congrArg _ (funext fun i => ?_))
  · simp only [e.symm_apply_apply, bhmvColour, if_neg hne]
  · rw [dif_pos (Finset.mem_univ i), bhmvColour, if_neg hne]
    push_cast
    rfl

/-- At odd `p` the invariant with all components marked is `⟨·⟩'_p`. -/
theorem pairValue_univ_of_odd (hp : Odd p) (a : ℂˣ) :
    D.pairValue p a Finset.univ = D.so3RTValue p a := by
  rw [pairValue, so3RTValue, subSignature_univ_eq, bhmvKappa, pairBracket_univ_of_odd D hp,
    pairBracket_univ_of_odd curl hp, Finset.card_univ,
    UnorientedDiagram.card_component_eq_numComponents]

/-- The Kirby colour on the positive curl by its Gauss sum. -/
theorem sq_mul_bracketEval_kirbyBracket_curl (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hp : 3 ≤ p) :
    -(a : ℂ) * ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 *
        bracketEval a (curl.kirbyBracket ((p - 1) / 2)) =
      ((a : ℂ) ^ (-4 : ℤ) - 1) * gaussPeriodSum (-a) p := by
  refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_
  rw [← mul_assoc (2 : ℂ) ((a : ℂ) ^ (-4 : ℤ) - 1), ← sum_kinkTerm ha (by omega),
    ← two_mul_sum_kinkTerm ha hp, bracketEval_kirbyBracket_curl, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sub_mul_qNat (a ^ 2) (i + 1)
  have hq : qInt (a ^ 2) ((i : ℤ) + 1) = qNat (a ^ 2) (i + 1) := by
    rw [qInt, if_pos (by omega)]; congr 1
  push_cast at h
  rw [hq, kinkTerm, show (((i : ℤ) + 1)) ^ 2 = ((i ^ 2 + 2 * i + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, show 2 * ((i : ℤ) + 1) = ((2 * (i + 1) : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, pow_mul, ← inv_pow ((a : ℂ) ^ 2) (i + 1), ← h, pow_succ]
  ring

/-- The factors `η ⟨ω⟩` of the two curls are inverse to each other. -/
theorem bhmvKappa_mul_mirror (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    bhmvKappa p a * (so3Eta p a * bracketEval a (curl.mirror.pairBracket p Finset.univ)) = 1 := by
  rcases Nat.even_or_odd p with he | ho
  · rw [bhmvKappa, pairBracket_univ_of_even _ he, pairBracket_univ_of_even _ he,
      kirbyBracket_mirror, bracketEval_invert]
    have hB := sq_mul_bracketEval_kirbyBracket_curl ha hp
    have hB' := sq_mul_bracketEval_kirbyBracket_curl (a := a⁻¹) (by simpa using ha.inv) hp
    have hG := gaussPeriodSum_mul_inv ha (by omega)
    rw [show (-a)⁻¹ = -a⁻¹ from inv_neg] at hG
    simp only [Units.val_inv_eq_inv_val, inv_pow, inv_inv, inv_zpow', neg_neg] at hB'
    set B := bracketEval a (curl.kirbyBracket ((p - 1) / 2))
    set B' := bracketEval a⁻¹ (curl.kirbyBracket ((p - 1) / 2))
    set G := gaussPeriodSum (-a) p
    set G' := gaussPeriodSum (-a⁻¹) p
    set s := (a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹ with hs
    have hs0 : s ≠ 0 := sq_sub_inv_sq_ne_zero ha hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have ha0 := a.ne_zero
    have hη : so3Eta p a ^ 2 = s ^ 2 / (-(p : ℂ)) := by
      rw [so3Eta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, neg_one_mul]
    have h4 : ((a : ℂ) ^ (-4 : ℤ) - 1) * ((a : ℂ) ^ (4 : ℤ) - 1) = -(s ^ 2) := by
      rw [hs, zpow_neg, zpow_ofNat]
      field_simp
      ring
    have hsneg : ((a : ℂ) ^ 2)⁻¹ - (a : ℂ) ^ 2 = -s := by rw [hs]; ring
    rw [hsneg] at hB'
    have key : s ^ 2 * (B * B') = -(p : ℂ) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hs0) ?_
      have h : (-(a : ℂ) * s ^ 2 * B) * (-(a : ℂ)⁻¹ * (-s) ^ 2 * B') = -(s ^ 2) * (p : ℂ) := by
        rw [hB, hB', ← hG, ← h4]
        ring
      field_simp at h
      linear_combination s ^ 2 * h
    calc so3Eta p a * B * (so3Eta p a * B') = so3Eta p a ^ 2 * (B * B') := by ring
      _ = 1 := by rw [hη, div_mul_eq_mul_div, key, div_self (neg_ne_zero.2 hp0)]
  · rw [bhmvKappa, pairBracket_univ_of_odd _ ho, pairBracket_univ_of_odd _ ho]
    exact so3Eta_sq_mul_curls hp ho ha

/-- At even `p` and full indices of inertia the invariant with all components marked is `η θ_p`. -/
theorem pairValue_univ_of_even (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p)
    (he : Even p) (hn : D.positiveIndex + D.negativeIndex = D.numComponents) :
    D.pairValue p a Finset.univ = so3Eta p a * D.thetaValue p a := by
  have h1 := bhmvKappa_mul_mirror ha hp
  rw [pairValue, subSignature_univ_eq, Finset.card_univ,
    UnorientedDiagram.card_component_eq_numComponents, ← hn, thetaValue,
    pairBracket_univ_of_even _ he]
  rw [bhmvKappa, pairBracket_univ_of_even _ he, pairBracket_univ_of_even _ he] at h1
  rw [bhmvKappa, pairBracket_univ_of_even _ he]
  set η := so3Eta p a
  set B := bracketEval a (curl.kirbyBracket ((p - 1) / 2))
  set B' := bracketEval a (curl.mirror.kirbyBracket ((p - 1) / 2))
  have hη : η ≠ 0 := fun h => by simp [h] at h1
  have hB : B ≠ 0 := fun h => by simp [h] at h1
  have hB' : B' ≠ 0 := fun h => by simp [h] at h1
  have hinv : (η * B)⁻¹ = η * B' := inv_eq_of_mul_eq_one_right h1
  have e : (η * B) ^ (-((D.positiveIndex : ℤ) - D.negativeIndex)) =
      ((η * B) ^ D.positiveIndex)⁻¹ * ((η * B') ^ D.negativeIndex)⁻¹ := by
    rw [← hinv, inv_pow, inv_inv, neg_sub, zpow_sub₀ (mul_ne_zero hη hB), zpow_natCast,
      zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [e, pow_add, pow_add, pow_one, mul_pow, mul_pow]
  field_simp

end LinkDiagram

open LinkDiagram in
/-- A framed link that Kirby moves lead to the empty link, with nonsingular linking matrix, gives
the value `η` of the sphere at every `p ≥ 3`. -/
theorem SpatialFramedLink.pairValue_univ_eq_so3Eta {F F₀ : SpatialFramedLink} {D : LinkDiagram}
    {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (h : F.IsKirbyEquivalent F₀) (h₀ : (circles 0).RepresentsFramed F₀)
    (hD : D.RepresentsFramed F) (hdet : IsUnit F.linkingMatrix.det) :
    D.pairValue p a Finset.univ = so3Eta p a := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨r, rfl⟩ := he
    rw [← two_mul] at hp ha
    have hn : D.positiveIndex + D.negativeIndex = D.numComponents := by
      obtain ⟨h1, h2⟩ := hD.indices_eq_inertia
      rw [h1, h2, hD.represents.numComponents_eq]
      have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical
        (Q := IntegralForm.realForm F.linkingMatrix)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
      suffices hr : (IntegralForm.realForm F.linkingMatrix).radical = ⊥ by
        rw [hr, finrank_bot] at h3
        exact h3
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      rw [QuadraticMap.mem_radical_iff'] at hx
      set B := F.linkingMatrix.map (Int.cast : ℤ → ℝ)
      have hB : IsUnit B.det := by
        rw [show B.det = ((F.linkingMatrix.det : ℤ) : ℝ) from
          (RingHom.map_det (Int.castRingHom ℝ) F.linkingMatrix).symm]
        exact hdet.map (Int.castRingHom ℝ)
      refine Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hB)
        (show B.mulVec x = B.mulVec 0 from ?_)
      rw [Matrix.mulVec_zero]
      funext i
      have hs : Matrix.IsSymm B := F.isSymm_linkingMatrix.map _
      have key : ∀ z, IntegralForm.realForm F.linkingMatrix z =
          dotProduct z (B.mulVec z) := fun z => by
        simp [IntegralForm.realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', B]
      have e := hx.2 (Pi.single i 1)
      rw [key, key, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        Matrix.dotProduct_mulVec x B (Pi.single i 1), ← Matrix.mulVec_transpose, hs.eq,
        dotProduct_comm (B.mulVec x), single_one_dotProduct] at e
      have h0 := hx.1
      rw [key] at h0
      simp only [Pi.zero_apply]
      linarith
    have hz : IsPrimitiveRoot ((-a : ℂˣ) : ℂ) (4 * r) := by
      have h2 := LinkDiagram.isPrimitiveRoot_neg (r := r) (z := a) (by
        rwa [show 2 * (2 * r) = 4 * r by ring] at ha) (by omega)
      rwa [show 2 * (2 * r) = 4 * r by ring] at h2
    have hw := (h.hasSameWRTValues r (by omega) (-a) hz
      (D.wrtValue r (-a))).1 ((hD.isWRTValue_iff _ _ _).2 rfl)
    rw [h₀.isWRTValue_iff, wrtValue_circles_zero] at hw
    obtain ⟨L, hL, -⟩ := id hD
    rw [hL.wrtValue_eq_thetaValue (by omega) (-a), neg_neg] at hw
    rw [← two_mul, D.pairValue_univ_of_even ha hp (even_two_mul r) hn, hw, mul_one]
  · have hs := (h.hasSameSO3RTValues p hp ho a ha (D.so3RTValue p a)).1
      ((hD.isSO3RTValue_iff _).2 rfl)
    rw [h₀.isSO3RTValue_iff] at hs
    rw [D.pairValue_univ_of_odd ho, hs, so3RTValue, index_circles_zero.1, index_circles_zero.2,
      evenKirbyBracket_circles_zero,
      show (circles 0).numComponents = 0 by
        rw [← UnorientedDiagram.card_component_eq_numComponents]
        have := isEmpty_component_circles_zero
        exact Fintype.card_eq_zero]
    simp

end Canon
