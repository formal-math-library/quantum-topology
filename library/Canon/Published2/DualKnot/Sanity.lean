/-
Tests for the homology classes of dual knots.
-/
import Canon.Lemmas.Knot.DoublyPrimitiveUnknot
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Links2.DualKnot.Order
import Canon.FurtherTheorems.BergeKnots.Sanity
import Canon.Published2.DualKnot

/-!
# Tests for the homology classes of dual knots

* The class of the dual knot counts modulo the coefficient of the surgery, for either direction of
  the dual knot, and is prime to the coefficient.  The coefficient is not zero.
* For the unknot the class is `± 1`.
* In lens spaces of order `4` no doubly primitive knot has a dual knot of class `2`.
* The mirror image of a knot has the same classes for the opposite coefficients.
* The dual of a knot on Berge's list has the class of the dual of a doubly primitive knot.
-/

namespace Published2.DualKnot.Sanity

open Knot Manifold3 Metric FurtherTheorems.BergeKnots FurtherTheorems.BergeKnots.BergeKnotsSanity
open StandardForms.Blanchfield
open scoped Manifold ContDiff

/-! ### The homology class of the dual knot -/

section HasDualClass

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n k k' : ℤ}

/-- The surgery with coefficient `0` on a knot is not a lens space of positive order. -/
theorem not_hasDualClass_zero : ¬ HasDualClass K 0 k :=
  fun ⟨_, _, _, _, _, _, _, h, hT, ⟨_, _, hg, _⟩, _⟩ =>
    absurd (Links.DualKnot.natAbs_eq_one_of_homeomorph hT hg zero_le_one h) (by decide)

/-- Only the class modulo the coefficient matters. -/
theorem hasDualClass_of_modEq (h : HasDualClass K n k) (hk : k ≡ k' [ZMOD n]) :
    HasDualClass K n k' := by
  obtain rfl | hn := eq_or_ne n 0
  · exact absurd h not_hasDualClass_zero
  obtain ⟨T, M, t, cs, hM, K', q, h, hT, hK', hq, hc⟩ := h
  have hq' : IsCoprime (n.natAbs : ℤ) q := by rwa [Int.natCast_natAbs, IsCoprime.abs_left_iff]
  exact ⟨T, M, t, cs, hM, K', q, h, hT, hK', hq,
    (hasCoreClass_iff_modEq (Int.natAbs_pos.2 hn) hq' hc).2
      (Int.modEq_iff_dvd.2 (Int.natAbs_dvd.2 (Int.modEq_iff_dvd.1 hk)))⟩

/-- The dual knot may run in either direction. -/
theorem hasDualClass_neg (h : HasDualClass K n k) : HasDualClass K n (-k) := by
  obtain ⟨T, M, t, cs, hM, K', q, h, hT, hK', hq, hc⟩ := h
  exact ⟨T, M, t, cs, hM, K'.reverse, q, h, hT, isDualKnot_reverse hK', hq, hasCoreClass_reverse hc⟩

/-- **The dual class is prime to the coefficient**: the dual knot generates the first homology. -/
theorem isCoprime_of_hasDualClass (h : HasDualClass K n k) : IsCoprime n k := by
  obtain rfl | hn := eq_or_ne n 0
  · exact absurd h not_hasDualClass_zero
  obtain ⟨T, M, _, _, _, K', q, h, -, hK', hq, hc⟩ := h
  have hp := Int.natAbs_pos.2 hn
  have hq' : IsCoprime (n.natAbs : ℤ) q := by rwa [Int.natCast_natAbs, IsCoprime.abs_left_iff]
  have := ComplexSphere.simplyConnectedSpace
  have : PathConnectedSpace (LensSpace n.natAbs q) :=
    Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  have : PathConnectedSpace M := h.symm.surjective.pathConnectedSpace h.symm.continuous
  -- the dual knot and the core as closed curves
  obtain ⟨c, hcK⟩ := exists_circleMap (K'.contMDiff 0).continuous (K'.periodic 0)
  obtain ⟨b, hb⟩ := exists_core hq'
  obtain ⟨m, hm⟩ :=
    exists_zsmul_curveClass hK' hcK (ContinuousMap.comp ⟨h.symm, h.symm.continuous⟩ b)
  have h1 := (BergeKnotsSanity.hasCoreClass_iff_curveClass hp hq' hb
    (ContinuousMap.comp ⟨h, h.continuous⟩ c) k).1 (by simpa [hcK] using hc)
  have h2 := (BergeKnotsSanity.hasCoreClass_iff_curveClass hp hq' hb b 1).2 (one_zsmul _).symm
  have h3 := (BergeKnotsSanity.hasCoreClass_iff_curveClass hp hq' hb b (m * k)).2 (by
    rw [mul_smul, ← h1, ← homologyMap_curveClass, ← map_zsmul, ← hm, homologyMap_curveClass]
    congr 1
    ext z
    exact (h.apply_symm_apply _).symm)
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.1 ((hasCoreClass_iff_modEq hp hq' h3).1 h2)
  obtain ⟨e, he⟩ := Int.dvd_natAbs_self (a := n)
  exact ⟨e * w, m, by linear_combination -hw - w * he⟩

/-- For no knot does the surgery with coefficient `2` have a dual knot of class `0`. -/
theorem not_hasDualClass_two_zero : ¬ HasDualClass K 2 0 := fun h =>
  absurd (isCoprime_of_hasDualClass h) (by rw [isCoprime_zero_right, Int.isUnit_iff]; decide)

/-- A diffeomorphism of the sphere does not change the framing of a tube. -/
theorem hasFraming_mapDiffeo {T : Tube K} (hT : T.HasFraming 0 n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : (T.mapDiffeo Φ).HasFraming 0 n := by
  let h := Tube.complHomeomorph K Φ 0
  have := congrArg (Abelianization.map (FundamentalGroup.map
    (h : C(↥(Set.range (K 0))ᶜ, ↥(Set.range (K.mapDiffeo Φ 0))ᶜ)) (T.framingBase 0))) hT
  rw [map_zpow] at this
  exact this

/-- **The mirror image has the opposite slopes** and the same classes. -/
theorem hasDualClass_mapDiffeo (h : HasDualClass K n k)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ) :
    HasDualClass (K.mapDiffeo Φ) (-n) k := by
  obtain ⟨T, M, t, cs, hM, K', q, h, hT, ⟨oM, g, hg, hK'⟩, hq, hc⟩ := h
  have hT' := hasFraming_mapDiffeo ((T.hasFraming_conj_iff 0 (-n)).2 ((neg_neg n).symm ▸ hT)) Φ
  have hdual : IsDualKnot (T.conj.mapDiffeo Φ) K' := by
    refine ⟨-oM, g ∘ Φ.symm, ?_, ?_⟩
    · convert (isSurgeryMap_reversed hg).mapDiffeo Φ
        (oY' := Manifold.sphereOrientation 3) ?_ using 1
      · exact funext fun i => by fin_cases i; rfl
      · intro x
        have := (hΦ x).neg_neg
        rwa [Manifold.Orientation.neg_neg] at this
    · rw [hK', Link.carrier_mapDiffeo, ← Set.image_compl_eq (f := ⇑Φ) Φ.bijective,
        Set.image_image]
      simp
  revert h
  rw [← Int.natAbs_neg]
  intro h hc
  exact ⟨T.conj.mapDiffeo Φ, M, t, cs, hM, K', q, h, hT', hdual, hq.neg_left, hc⟩

/-- Example.  For the surgeries on the unknot with positive coefficient the dual class is `± 1`. -/
theorem hasDualClass_unknot {p : ℕ} (hp : 0 < p) :
    HasDualClass SphereTube.greatCircle p 1 ∧ HasDualClass SphereTube.greatCircle p (-1) := by
  obtain ⟨cs, hM, K', hK', h⟩ := exists_isDualKnot_unknot hp
  have hp1 : IsCoprime (p : ℤ) (-1) := isCoprime_one_right.neg_right
  have h1 : HasDualClass SphereTube.greatCircle p (-1) :=
    ⟨SphereTube.tube p, _, _, cs, hM, K', -1, Homeomorph.refl (LensSpace p (-1)),
      (SphereTube.hasFraming_tube_iff _ _ 0).2 rfl, hK', hp1, by
        rw [show (fun t => Homeomorph.refl (LensSpace p (-1)) (K' 0 t)) = fun t =>
          LensSpace.mk p (-1) (leftPoint (t / p)) from funext fun t => h t _ (by simp [leftPoint])]
        exact hasCoreClass_otherCore hp hp1 fun t => by simp [leftPoint]⟩
  exact ⟨neg_neg (1 : ℤ) ▸ hasDualClass_neg h1, h1⟩

end HasDualClass

/-! ### The classes of doubly primitive knots -/

/-- Example.  For every positive order `± 1` is the class of the dual of a doubly primitive knot. -/
theorem isDoublyPrimitiveClass_one {p : ℕ} (hp : 0 < p) :
    IsDoublyPrimitiveClass p 1 ∧ IsDoublyPrimitiveClass p (-1) :=
  ⟨⟨_, isDoublyPrimitive_greatCircle, (hasDualClass_unknot hp).1⟩,
    _, isDoublyPrimitive_greatCircle, (hasDualClass_unknot hp).2⟩

/-- The class is prime to the order of the lens space. -/
theorem isCoprime_of_isDoublyPrimitiveClass {p : ℕ} {k : ℤ} (h : IsDoublyPrimitiveClass p k) :
    IsCoprime (p : ℤ) k := by
  obtain ⟨B, -, hB⟩ := h
  exact isCoprime_of_hasDualClass hB

/-- Non-example.  No dual of a doubly primitive knot has the class `2` in a lens space of order
`4`. -/
theorem not_isDoublyPrimitiveClass_four_two : ¬ IsDoublyPrimitiveClass 4 2 := fun h => by
  have := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_of_isDoublyPrimitiveClass h)
  norm_num at this

/-- Only the class modulo the order matters, and the direction does not. -/
theorem isDoublyPrimitiveClass_of_modEq {p : ℕ} {k k' : ℤ} (h : IsDoublyPrimitiveClass p k)
    (hk : k ≡ k' [ZMOD p] ∨ k ≡ -k' [ZMOD p]) : IsDoublyPrimitiveClass p k' := by
  obtain ⟨B, hB, hk'⟩ := h
  rcases hk with hk | hk
  · exact ⟨B, hB, hasDualClass_of_modEq hk' hk⟩
  · exact ⟨B, hB, neg_neg k' ▸ hasDualClass_neg (hasDualClass_of_modEq hk' hk)⟩

/-- **The classes of the Berge knots.**  The surgery on a Berge knot with the framing of the surface
is a lens space, with a class `c` on Berge's list, and `c` is the class of the dual of a doubly
primitive knot. -/
theorem exists_isDoublyPrimitiveClass_of_isBergeKnot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsBergeKnot K) :
    ∃ (p : ℕ) (q c : ℤ), IsBergeClass p q c ∧ IsDoublyPrimitiveClass p c := by
  obtain ⟨H₁, H₂, k, T, hH, -, h₁, h₂, -, M, _, _, _, K', p, q, c, h, hd, hc, hb⟩ := hK
  refine ⟨p, q, c, hb, ?_⟩
  have hB : IsDoublyPrimitive k := ⟨H₁, H₂, k, hH, .refl k, h₁, h₂⟩
  have hq := isCoprime_of_isBergeClass hb
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨a, ha⟩ := T.exists_hasFraming 0
  have hap : p = a.natAbs := by
    obtain ⟨_, _, hg, _⟩ := id hd
    have hs := hg.isOrientedDehnSurgery
    have := hs.pathConnectedSpace_of_sphere
    obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
    obtain ⟨e⟩ := LensSpace.Sanity.nonempty_fundamentalGroup_mulEquiv p
      (IsBergePairSanity.pos hb.1) q hq (h x)
    have hbij : Function.Bijective (FundamentalGroup.map (h : C(M, LensSpace p q)) x) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv).fullyFaithfulFunctor
        |>.map_bijective _ _
    have hcard := Nat.card_congr ((MulEquiv.abelianizationCongr
      ((MulEquiv.ofBijective _ hbij).trans e)).trans Abelianization.equivOfComm.symm).toEquiv
    rw [hs.card_abelianization ha x, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard
    simpa using hcard.symm
  subst hap
  have hda : HasDualClass k a c := ⟨T, M, _, _, _, K', q, h, ha, hd, by
    rwa [Int.natCast_natAbs, IsCoprime.abs_left_iff] at hq, hc⟩
  obtain h | h := Int.natAbs_eq a
  · exact ⟨k, hB, h ▸ hda⟩
  · exact ⟨_, hB.mapDiffeo Braid.reflectDiffeomorph, by
      rw [← neg_eq_iff_eq_neg.2 h]
      exact hasDualClass_mapDiffeo hda Braid.reflectDiffeomorph_reverses⟩

end Published2.DualKnot.Sanity
