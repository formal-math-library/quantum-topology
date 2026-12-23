/-
Tests for slopes of simple closed curves on the torus.
-/
import Canon.Surface.TorusCurve
import Canon.Manifold3.SlopeCurve
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Models.TorusLoopHomology
import Canon.Lemmas.Surface.TorusCircleMaps
import Canon.Algebra.Slope.Sanity
import Canon.Lemmas.Torus.CircleCurve

/-!
# Tests for `Surface.HasTorusSlope`

The homomorphism on first homology of a loop is fixed by its two coordinate degrees.  The linear
curve of class `(p, q)` has slope `p / q` and no other, so the meridian has slope `∞` and the
longitude slope `0`; contractible curves and points have none.  In terms of the fundamental
group, the curves of slope `p / q` are those of the class with winding numbers `(p, q)`.
-/

namespace Surface

open CategoryTheory AlgebraicTopology Topology FirstHomology

/-- The two coordinate degrees of the `(p, q)`-curve are `p` and `q`, in this order. -/
theorem loopClass_torusCurve (p q : ℤ) : Torus.loopClass (torusCurve p q) = ![p, q] :=
  Torus.loopClass_slopeMap p q

/-- The curve is an embedding exactly when the pair is coprime. -/
theorem isEmbedding_torusCurve_iff (p q : ℤ) :
    IsEmbedding (torusCurve p q) ↔ IsCoprime p q :=
  ⟨fun h => Torus.isCoprime_of_slopeMap_injective h.injective,
    fun h => ((torusCurve p q).continuous.isClosedEmbedding
      (Torus.slopeMap_injective h)).isEmbedding⟩

/-- The homomorphism of the `(p, q)`-curve is `p` times that of the meridian plus `q` times that of
the longitude: it represents the class `p μ + q λ`. -/
theorem torusLoopHomology_torusCurve (p q : ℤ) :
    torusLoopHomology (torusCurve p q) =
      p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1) :=
  ModuleCat.hom_ext (H1map_torusCurve p q)

/-- The homomorphism of a loop is that of the linear curve with its coordinate degrees. -/
theorem torusLoopHomology_eq (γ : C(Circle, Circle × Circle)) :
    torusLoopHomology γ =
      torusLoopHomology (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1)) :=
  ModuleCat.hom_ext (H1map_eq_torusCurve γ)

/-- The homomorphism determines the two degrees. -/
theorem eq_of_torusLoopHomology_torusCurve_eq {p q p' q' : ℤ}
    (h : torusLoopHomology (torusCurve p q) = torusLoopHomology (torusCurve p' q')) :
    p = p' ∧ q = q' :=
  ⟨by simpa using TorusCircle.coeff_eq (pr := ContinuousMap.fst) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (h.trans (torusLoopHomology_torusCurve p' q')),
    by simpa using TorusCircle.coeff_eq (pr := ContinuousMap.snd) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (h.trans (torusLoopHomology_torusCurve p' q'))⟩

/-- Negating the pair negates the homomorphism. -/
theorem torusLoopHomology_neg (p q : ℤ) :
    torusLoopHomology (torusCurve (-p) (-q)) = -torusLoopHomology (torusCurve p q) := by
  rw [torusLoopHomology_torusCurve, torusLoopHomology_torusCurve p q, neg_smul, neg_smul, neg_add]

/-- Example: for a coprime pair the curve of class `(p, q)` has slope `p / q`. -/
theorem hasTorusSlope_torusCurve (p q : ℤ) (h : IsCoprime p q) :
    HasTorusSlope (Set.range (torusCurve p q)) (Slope.ofSegment (0, 0) (q, p)) := by
  have he := (isEmbedding_torusCurve_iff p q).2 h
  refine ⟨⟨torusCurve p q, he, rfl⟩, p, q, h, (Slope.ofSegment_zero p q).symm, fun γ hγ hr => ?_⟩
  -- a second parametrisation differs by a homeomorphism of the circle
  let s : Circle ≃ₜ Circle := hγ.toHomeomorph.trans
    ((Homeomorph.setCongr hr).trans he.toHomeomorph.symm)
  have hs : γ = (torusCurve p q).comp (s : C(Circle, Circle)) := by
    refine ContinuousMap.ext fun z => ?_
    have e : he.toHomeomorph (s z) = (Homeomorph.setCongr hr) (hγ.toHomeomorph z) :=
      Homeomorph.apply_symm_apply _ _
    exact (congrArg Subtype.val e).symm
  rw [torusLoopHomology_eq γ, hs, ← torusLoopHomology_torusCurve p q]
  rcases Torus.loopClass_comp_homeomorph (torusCurve p q) s with e | e
  · left
    rw [e, loopClass_torusCurve]
    rfl
  · right
    rw [e, loopClass_torusCurve, ← torusLoopHomology_neg]
    rfl

/-- A curve has at most one slope. -/
theorem hasTorusSlope_unique {C : Set (Circle × Circle)} {r r' : OnePoint ℚ}
    (h : HasTorusSlope C r) (h' : HasTorusSlope C r') : r = r' := by
  obtain ⟨⟨g, hg, hgC⟩, p, q, hpq, rfl, hC⟩ := h
  obtain ⟨-, p', q', hpq', rfl, hC'⟩ := h'
  let γ : C(Circle, Circle × Circle) := ⟨g, hg.continuous⟩
  have a := hC γ hg hgC
  have b := hC' γ hg hgC
  rw [← torusLoopHomology_torusCurve, ← torusLoopHomology_neg] at a b
  rw [Slope.ofPair_eq_ofPair_iff_of_isCoprime p q p' q' hpq hpq']
  rcases a with a | a <;> rcases b with b | b <;>
    obtain ⟨e1, e2⟩ := eq_of_torusLoopHomology_torusCurve_eq (a.symm.trans b) <;>
    omega

/-- The meridian has slope `∞`. -/
theorem hasTorusSlope_meridian :
    HasTorusSlope (Set.range (torusCurve 1 0)) OnePoint.infty := by
  have := hasTorusSlope_torusCurve 1 0 isCoprime_one_left
  rwa [Slope.ofSegment_zero, Slope.ofPair_one_zero] at this

/-- The longitude has slope `0`. -/
theorem hasTorusSlope_longitude :
    HasTorusSlope (Set.range (torusCurve 0 1)) ((0 : ℚ) : OnePoint ℚ) := by
  have := hasTorusSlope_torusCurve 0 1 isCoprime_one_right
  rwa [Slope.ofSegment_zero, Slope.ofPair_zero_one] at this

/-- The curve of class `(6, 1)` has slope `6` and not `1 / 6`. -/
theorem hasTorusSlope_six :
    HasTorusSlope (Set.range (torusCurve 6 1)) ((6 : ℚ) : OnePoint ℚ) ∧
      ¬ HasTorusSlope (Set.range (torusCurve 6 1)) ((1 / 6 : ℚ) : OnePoint ℚ) := by
  have h := hasTorusSlope_torusCurve 6 1 isCoprime_one_right
  rw [Slope.ofSegment_zero, Slope.ofPair_six_one] at h
  refine ⟨h, fun h' => ?_⟩
  exact Slope.ofPair_one_six.2
    (Slope.ofPair_one_six.1.trans ((hasTorusSlope_unique h' h).trans Slope.ofPair_six_one.symm))

/-- The meridian does not have the slope of the longitude. -/
theorem not_hasTorusSlope_meridian_zero :
    ¬ HasTorusSlope (Set.range (torusCurve 1 0)) ((0 : ℚ) : OnePoint ℚ) :=
  fun h => OnePoint.infty_ne_coe (0 : ℚ) (hasTorusSlope_unique hasTorusSlope_meridian h)

/-- Non-example: a curve that is null-homotopic has no slope. -/
theorem not_hasTorusSlope_of_isContractibleCurve {C : Set (Circle × Circle)}
    (hC : IsContractibleCurve C) (r : OnePoint ℚ) : ¬ HasTorusSlope C r := by
  rintro ⟨-, p, q, hpq, -, h⟩
  obtain ⟨γ, hγ, hrange, hnull⟩ := hC
  have h0 : Torus.loopClass γ = 0 := Torus.loopClass_eq_zero_iff.2 hnull
  have hγ0 : torusLoopHomology γ = torusLoopHomology (torusCurve 0 0) := by
    rw [torusLoopHomology_eq γ, h0]
    rfl
  have e := h γ hγ hrange
  rw [hγ0, ← torusLoopHomology_torusCurve, ← torusLoopHomology_neg] at e
  have hz : p = 0 ∧ q = 0 := by
    rcases e with e | e <;> obtain ⟨e1, e2⟩ := eq_of_torusLoopHomology_torusCurve_eq e <;> omega
  obtain ⟨rfl, rfl⟩ := hz
  simp [IsCoprime] at hpq

/-- Non-example: a small round circle on the torus has no slope. -/
theorem not_hasTorusSlope_smallCircle (r : OnePoint ℚ) :
    ¬ HasTorusSlope (Set.range TorusCircle.smallCircle) r :=
  not_hasTorusSlope_of_isContractibleCurve
    ⟨TorusCircle.smallCircle, TorusCircle.isEmbedding_smallCircle, rfl,
      TorusCircle.smallCircle_nullhomotopic⟩ r

/-- Non-example: a point has no slope. -/
theorem not_hasTorusSlope_singleton (x : Circle × Circle) (r : OnePoint ℚ) :
    ¬ HasTorusSlope {x} r := by
  rintro ⟨⟨γ, hγ, hr⟩, -⟩
  have key : ∀ z : Circle, γ z = x := fun z => by
    have : γ z ∈ ({x} : Set (Circle × Circle)) := hr ▸ Set.mem_range_self z
    simpa using this
  have := hγ.injective ((key (Circle.exp Real.pi)).trans (key 1).symm)
  exact Real.pi_ne_zero (by
    have h2 := congrArg Complex.arg (congrArg (fun z : Circle => (z : ℂ)) this)
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h2
    simp at h2)

/-- For coprime `p` and `q`, a curve has slope `p / q` exactly when it is a curve of the slope
given by the element of `π₁(T)` with winding numbers `(p, q)`, in the sense of
`Manifold3.IsCurveOfSlope`. -/
theorem hasTorusSlope_iff_isCurveOfSlope {p q : ℤ} (hpq : IsCoprime p q) {z w : Circle}
    {α : FundamentalGroup (Circle × Circle) (z, w)}
    (hα : FundamentalGroup.torusEquiv z w α = (Multiplicative.ofAdd p, Multiplicative.ofAdd q))
    (C : Set (Circle × Circle)) :
    HasTorusSlope C (Slope.ofPair p q) ↔ Manifold3.IsCurveOfSlope α C := by
  constructor
  · rintro ⟨⟨g, hg, hgC⟩, p', q', hpq', hr, hC⟩
    have hne : α ≠ 1 := by
      intro h
      rw [h, map_one] at hα
      have h1 : p = 0 := by simpa using (congrArg Prod.fst hα).symm
      have h2 : q = 0 := by simpa using (congrArg Prod.snd hα).symm
      subst h1; subst h2
      simp [IsCoprime] at hpq
    let γ : C(Circle, Circle × Circle) := ⟨g, hg.continuous⟩
    have e := hC γ hg hgC
    rw [← torusLoopHomology_torusCurve, ← torusLoopHomology_neg, torusLoopHomology_eq γ] at e
    rw [Slope.ofPair_eq_ofPair_iff_of_isCoprime p' q' p q hpq' hpq] at hr
    have hcl : (Torus.loopClass γ 0 = p ∧ Torus.loopClass γ 1 = q) ∨
        (Torus.loopClass γ 0 = -p ∧ Torus.loopClass γ 1 = -q) := by
      rcases e with e | e <;> obtain ⟨e1, e2⟩ := eq_of_torusLoopHomology_torusCurve_eq e <;>
        omega
    refine ⟨hne, ?_⟩
    rcases hcl with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨γ, hg, hgC, ?_⟩
      rw [Torus.representsLoop_iff_torusEquiv, hα, h0, h1]
    · have hinv : FundamentalGroup.RepresentsLoop α⁻¹ γ := by
        rw [Torus.representsLoop_iff_torusEquiv, map_inv, hα, h0, h1]
        simp
      simpa using FundamentalGroup.exists_embedding_representsLoop_inv ⟨γ, hg, hgC, hinv⟩
  · rintro ⟨-, γ, hγ, hr, hrep⟩
    rw [Torus.representsLoop_iff_torusEquiv, hα] at hrep
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hrep
    refine ⟨⟨γ, hγ, hr⟩, p, q, hpq, rfl, fun γ' hγ' hr' => ?_⟩
    rw [← torusLoopHomology_torusCurve, ← torusLoopHomology_neg, torusLoopHomology_eq γ']
    have h0' : Torus.loopClass γ 0 = p := Multiplicative.ofAdd.injective h0.symm
    have h1' : Torus.loopClass γ 1 = q := Multiplicative.ofAdd.injective h1.symm
    rcases Torus.loopClass_eq_or_eq_neg_of_range_eq hγ hγ' (hr.trans hr'.symm) with e | e
    · left
      rw [e, h0', h1']
    · right
      rw [e, Pi.neg_apply, Pi.neg_apply, h0', h1']

end Surface
