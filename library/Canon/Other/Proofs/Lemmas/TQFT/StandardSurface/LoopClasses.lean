import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.GenusOnePair
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass

/-!
# Curves of the standard surface that are not null-homologous

A closed curve whose loop has a non-zero exponent sum at some handle has a non-zero homology
class; the circle round a hole and the curves across it are such curves.

## Main results

* `Canon.StandardSurface.loopHomologyClass_ne_zero_of_handleClass`
* `Canon.StandardSurface.loopHomologyClass_holeCircle_ne_zero`,
  `Canon.StandardSurface.loopHomologyClass_arcBand_ne_zero`
-/

noncomputable section

open Function
open scoped Manifold Real unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- A curve whose loop has a non-zero exponent sum is not null-homologous. -/
theorem loopHomologyClass_ne_zero_of_handleClass {γ : C(Circle, Surface g)}
    {w : FundamentalGroup (Surface g) (base g)}
    (h : LoopRepresents (fun t => γ (Circle.exp (2 * π * t))) w) (hw : handleClass g w ≠ 1) :
    loopHomologyClass γ ≠ 0 := fun h0 => by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  refine hw ?_
  rw [← MonoidHom.mem_ker, ker_handleClass, ← Abelianization.ker_of, MonoidHom.mem_ker]
  suffices hcl : abelianizedClass
      (FundamentalGroup.fromPath (mk ((p.trans ℓ).trans p.symm))) = 0 from
    congrArg Additive.toMul hcl
  refine EulerSpider.bijective_hurewiczHom.1 (Eq.trans ?_ (map_zero _).symm)
  rw [hurewiczHom_conj]
  have key : ∀ {z : Surface g} (l : Path z z), (∀ t : I, γ (Circle.exp (2 * π * t)) = l t) →
      hurewiczHom z (abelianizedClass (FundamentalGroup.fromPath (mk l))) =
        loopHomologyClass γ := by
    intro z l hl
    obtain rfl : γ 1 = z := by simpa using (hl 0).trans l.source
    exact congrArg (fun q => hurewiczHom (γ 1) (abelianizedClass q))
      (congrArg (Quotient.mk _) (Path.ext (funext fun t => (hl t).symm)))
  exact (key ℓ fun t => (hℓ t).symm).trans h0

/-- The circle round a hole is not null-homologous. -/
theorem loopHomologyClass_holeCircle_ne_zero {k : ℕ} (hk : k < g) {γ : C(Circle, Surface g)}
    (hγ : ∀ t : ℝ, incl (γ (Circle.exp (2 * π * t))) =
      !₂[3 * ((k : ℝ) + 1) + Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) :
    loopHomologyClass γ ≠ 0 := by
  obtain ⟨a, ha, hat⟩ := exists_holeCircle hk
  have e : a.toFun = fun t => γ (Circle.exp (2 * π * t)) := funext fun t =>
    isEmbedding_incl.injective ((hat t).trans (hγ t).symm)
  refine loopHomologyClass_ne_zero_of_handleClass (e ▸ ha) fun h => ?_
  rw [map_inv, inv_eq_one, show upperLoop g k = (loops g).x k from rfl, handleClass_x hk] at h
  simpa using congrFun (congrArg Multiplicative.toAdd h) ⟨k, hk⟩

/-- The curves across a hole are not null-homologous. -/
theorem loopHomologyClass_arcBand_ne_zero {k : ℕ} (hk : k < g) (s : Bool)
    {γ : C(Circle, Surface g)}
    (hγ : ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = arcBand g k s (t, 0)) :
    loopHomologyClass γ ≠ 0 := by
  have e : (arcCurve g s hk).toFun = fun t => γ (Circle.exp (2 * π * t)) :=
    funext fun t => (hγ t).symm
  refine loopHomologyClass_ne_zero_of_handleClass (e ▸ loopRepresents_arcCurve hk s) fun h => ?_
  have hc : handleClass g (arcLoop g k) = 1 := by
    have hof : Abelianization.of (crossing g (s, false) (s, true) k) =
        Abelianization.of (arcLoop g k) := by
      rw [show crossing g (s, false) (s, true) k = (crossing g (s, true) (s, false) k)⁻¹ from
        (switch_inv _ _).symm, map_inv, arcLoop, map_inv]
      cases s
      · rw [of_crossing_back hk]
      · rfl
    rw [← h, ← Abelianization.lift_apply_of (f := handleClass g), ← hof,
      Abelianization.lift_apply_of]
  rw [show arcLoop g k = (loops g).s k from rfl, handleClass_s hk] at hc
  simpa using congrFun (congrArg Multiplicative.toAdd hc) ⟨k, hk⟩

end Canon.StandardSurface

end
