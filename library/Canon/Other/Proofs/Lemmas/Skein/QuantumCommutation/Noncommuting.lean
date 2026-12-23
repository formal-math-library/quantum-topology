import Canon.Other.Proofs.Lemmas.Skein.Curve.SegmentValue
import Canon.Other.Proofs.Lemmas.Skein.Center.CubicPartner
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.SmoothingLoops

/-!
# Curves meeting twice that do not commute

If the two words of the smoothings of transverse curves `c`, `d` meeting twice with opposite signs
are non-trivial and neither is conjugate to the other or its inverse, the smoothing curves bound no
disc and are not isotopic. So, where multicurves are independent and `A⁴ ≠ 1`, `c` and `d` do not
commute.

## Main results

* `Canon.QuantumCommutation.exists_essential_smoothings`;
* `Canon.QuantumCommutation.skein_mul_ne_and_exists_commute_quadratic`;
* `Canon.QuantumCommutation.skein_ne_zero_and_exists_quadratic`: the relation of curves meeting once.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

variable {F : Type*} [TopologicalSpace F] [PathConnectedSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  (o : ManifoldOrientation (𝓡 2) F) {c d : SimpleClosedCurve (𝓡 2) F} {s₀ s₁ t₀ t₁ : ℝ}
  {y₀ : (univ : Set F)}

/-- The commutator of the curves is `A² - A⁻²` times the difference of two curves that bound no
disc and are not isotopic. -/
theorem exists_essential_smoothings (ht : c.IsTransverse d) (hs : s₁ ∈ Ioo s₀ (s₀ + 1))
    (htt : t₁ ∈ Ioo t₀ (t₀ + 1)) (h₀ : c s₀ = d t₀) (h₁ : c s₁ = d t₁)
    (h : c.range ∩ d.range = {c s₀, c s₁})
    (hsign : c.IsPositiveSide o planeOrientation s₀ (d.velocity t₀) ↔
      ¬c.IsPositiveSide o planeOrientation s₁ (d.velocity t₁))
    (hw : let a₁ := segmentValue y₀ c.toFun s₁ s₀
      let a₂ := segmentValue y₀ c.toFun (s₀ + 1) s₁
      let b₁ := segmentValue y₀ d.toFun t₁ t₀
      let b₂ := segmentValue y₀ d.toFun (t₀ + 1) t₁
      let w := b₂ * a₂⁻¹ * b₁⁻¹ * a₁
      let w' := b₁⁻¹ * a₂⁻¹ * b₂ * a₁
      w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹) :
    ∃ γ δ : SimpleClosedCurve (𝓡 2) F,
      (∀ (R : Type*) [CommRing R] (A : Rˣ),
        c.skein o R A * d.skein o R A - d.skein o R A * c.skein o R A =
          ((A : R) * A - (↑A⁻¹ : R) * ↑A⁻¹) • (γ.skein o R A - δ.skein o R A)) ∧
      ¬γ.BoundsDisc ∧ ¬δ.BoundsDisc ∧ ¬γ.IsIsotopic δ := by
  obtain ⟨γ, δ, hrel, hval⟩ := exists_commutator_values o ht hs htt h₀ h₁ h hsign y₀
  obtain ⟨hw₁, hw₂, hn, hn'⟩ := hw
  refine ⟨γ, δ, fun R _ A => hrel R A, fun hb => ?_, fun hb => ?_, fun hi => ?_⟩
  · have e := SimpleClosedCurve.segmentValue_eq_one_of_boundsDisc (y₀ := y₀) hb
    rcases hval with ⟨hg, -⟩ | ⟨hg, -⟩ <;> rw [e, isConj_one_right] at hg
    exacts [hw₁ hg, hw₂ hg]
  · have e := SimpleClosedCurve.segmentValue_eq_one_of_boundsDisc (y₀ := y₀) hb
    rcases hval with ⟨-, hd⟩ | ⟨-, hd⟩ <;> rw [e, isConj_one_right, inv_eq_one] at hd
    exacts [hw₂ hd, hw₁ hd]
  · have inv : ∀ {x y : FundamentalGroup (univ : Set F) y₀}, IsConj x y → IsConj x⁻¹ y⁻¹ :=
      fun hxy => by
        obtain ⟨z, hz⟩ := isConj_iff.1 hxy
        exact isConj_iff.2 ⟨z, by rw [← hz, conj_inv]⟩
    rcases SimpleClosedCurve.isConj_segmentValue_of_isIsotopic (y₀ := y₀) hi with e | e <;>
      rcases hval with ⟨hg, hd⟩ | ⟨hg, hd⟩
    · exact hn' ((hg.symm.trans e).trans hd)
    · have x := inv ((hg.symm.trans e).trans hd)
      rw [inv_inv] at x
      exact hn' x.symm
    · have x := (hg.symm.trans e).trans (inv hd)
      rw [inv_inv] at x
      exact hn x
    · have x := (hg.symm.trans e).trans (inv hd)
      rw [inv_inv] at x
      exact hn x.symm

/-- Where multicurves are independent, the curves do not commute unless `A⁴ = 1`, and they are in
the commutation relation of parameter `A⁴`. -/
theorem skein_mul_ne_and_exists_commute_quadratic {k : Type*} [Field k] {A : kˣ}
    (hind : LinearIndependent k fun q : Multicurve (𝓡 2) F =>
      SkeinAlgebra.mk o k A (Quot.out q).flatLift)
    (ht : c.IsTransverse d) (hs : s₁ ∈ Ioo s₀ (s₀ + 1))
    (htt : t₁ ∈ Ioo t₀ (t₀ + 1)) (h₀ : c s₀ = d t₀) (h₁ : c s₁ = d t₁)
    (h : c.range ∩ d.range = {c s₀, c s₁})
    (hsign : c.IsPositiveSide o planeOrientation s₀ (d.velocity t₀) ↔
      ¬c.IsPositiveSide o planeOrientation s₁ (d.velocity t₁))
    (hw : let a₁ := segmentValue y₀ c.toFun s₁ s₀
      let a₂ := segmentValue y₀ c.toFun (s₀ + 1) s₁
      let b₁ := segmentValue y₀ d.toFun t₁ t₀
      let b₂ := segmentValue y₀ d.toFun (t₀ + 1) t₁
      let w := b₂ * a₂⁻¹ * b₁⁻¹ * a₁
      let w' := b₁⁻¹ * a₂⁻¹ * b₂ * a₁
      w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹) :
    let C := c.skein o k A
    let D := d.skein o k A
    ((A : k) ^ 4 ≠ 1 → C * D ≠ D * C) ∧ ∃ a : k, Commute C
      (C * C * D - ((A : k) ^ 4 + ((A : k) ^ 4)⁻¹) • (C * D * C) + D * C * C - a • D) := by
  intro C D
  simp only [C, D, SimpleClosedCurve.skein]
  refine ⟨fun h4 hCD => ?_, ?_⟩
  · obtain ⟨γ, δ, hrel, hγ, hδ, hi⟩ := exists_essential_smoothings o ht hs htt h₀ h₁ h hsign hw
    refine SkeinAlgebra.commutator_ne_zero hind hγ hδ hi ?_ (hrel k A) (sub_eq_zero.2 hCD)
    rw [sub_ne_zero, Units.val_inv_eq_inv_val]
    intro e
    refine h4 ?_
    have hA : (A : k) ≠ 0 := A.ne_zero
    field_simp at e
    linear_combination e
  · obtain ⟨a, ha⟩ := exists_commute_quadratic_of_meet_twice o k A ht h₀ h₁ (fun e => by
      obtain ⟨m, hm⟩ := c.injective_mod _ _ e
      have h1 : (0 : ℝ) < m := by linarith [hs.1]
      have h2 : (m : ℝ) < 1 := by linarith [hs.2]
      have : (0 : ℤ) < m := by exact_mod_cast h1
      have : m < 1 := by exact_mod_cast h2
      omega) h hsign
    exact ⟨a, by simpa only [Units.val_inv_eq_inv_val, inv_pow] using ha⟩

omit [PathConnectedSpace F] in
/-- Where multicurves are independent, curves meeting once give a non-zero partner in the exact
relation of parameter `A²`. -/
theorem skein_ne_zero_and_exists_quadratic {k : Type*} [Field k] {A : kˣ}
    (hind : LinearIndependent k fun q : Multicurve (𝓡 2) F =>
      SkeinAlgebra.mk o k A (Quot.out q).flatLift)
    (hb : ¬d.BoundsDisc) (ht : c.IsTransverse d) (h : (c.range ∩ d.range).ncard = 1) :
    let C := c.skein o k A
    let D := d.skein o k A
    D ≠ 0 ∧ ∃ a : k,
      C * C * D - ((A : k) ^ 2 + ((A : k) ^ 2)⁻¹) • (C * D * C) + D * C * C = a • D := by
  intro C D
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 h
  refine ⟨SkeinAlgebra.skein_ne_zero hind hb, -((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) ^ 2, ?_⟩
  simpa only [C, D, SimpleClosedCurve.skein, Units.val_inv_eq_inv_val, inv_pow] using
    quadratic_relation_of_meet_once o k A ht hp

end Canon.QuantumCommutation

end
