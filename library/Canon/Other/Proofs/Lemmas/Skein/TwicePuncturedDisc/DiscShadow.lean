import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.DiscLink

/-!
# Regular shadows of links given in coordinates

The shadow of a link given by planar coordinates and heights moves with the derivative of the
planar coordinates, so its regularity is a condition on these.

## Main results

* `Canon.Skein.TwicePuncturedDisc.isRegularShadow_discLink`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.TwicePuncturedDisc

variable {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {c : ℝ}

lemma curve_discLink (hc : c ≠ 0) (h : IsDiscLink V Z) (i : Fin n) (t : ℝ) :
    (discLink c hc h).curve i t = (toDisc (V i t), Skein.Torus.toHeight (Z i t)) := rfl

/-- The velocity of the shadow is the derivative of the planar coordinates. -/
lemma shadowVelocity_discLink (hc : c ≠ 0) (h : IsDiscLink V Z) (i : Fin n) (t : ℝ) :
    (discLink c hc h).shadowVelocity 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc) i t =
      deriv (V i) t := by
  have hd := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_toDisc (h.smooth i).contMDiff (h.mem i)).mdifferentiableAt (by simp) (x := t))
    (g := (Subtype.val : twicePuncturedDisc → ℝ × ℝ))
  rw [show Subtype.val ∘ (fun u => toDisc (V i u)) = V i from
    funext fun u => coe_toDisc (h.mem i u), mfderiv_eq_fderiv, mfderiv_opens_val] at hd
  rw [← fderiv_apply_one_eq_deriv, hd]
  rfl

/-- A link given in the plane has regular shadow when its coordinates cross transversally and no
three of its points lie over one. -/
theorem isRegularShadow_discLink (hc : c ≠ 0) (h : IsDiscLink V Z)
    (htr : ∀ i j s t, V i s = V j t → Z i s ≠ Z j t →
      LinearIndependent ℝ ![deriv (V i) s, deriv (V j) t])
    (hno : ∀ i j k r s t, V i r = V j s → V i r = V k t →
      Z i r = Z j s ∨ Z i r = Z k t ∨ Z j s = Z k t) :
    (discLink c hc h).IsRegularShadow 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc) := by
  have hfst : ∀ i j s t, ((discLink c hc h).curve i s).1 = ((discLink c hc h).curve j t).1 →
      V i s = V j t := fun i j s t e => by
    rw [← coe_toDisc (h.mem i s), ← coe_toDisc (h.mem j t)]
    exact congrArg Subtype.val e
  have heq : ∀ i j s t, V i s = V j t → Z i s = Z j t →
      (discLink c hc h).curve i s = (discLink c hc h).curve j t := fun i j s t e e' => by
    rw [curve_discLink, curve_discLink, e, e']
  refine ⟨fun i t => BoundarylessManifold.isInteriorPoint, fun i t => ?_, fun i j s t e hne => ?_,
    fun y hy z hz w hw e₁ e₂ => ?_⟩
  · erw [shadowVelocity_discLink]
    exact h.immersion i t
  · erw [shadowVelocity_discLink, shadowVelocity_discLink]
    exact htr i j s t (hfst _ _ _ _ e) fun e' => hne (heq _ _ _ _ (hfst _ _ _ _ e) e')
  · obtain ⟨i, r, rfl⟩ := FramedLink.mem_image.1 hy
    obtain ⟨j, s, rfl⟩ := FramedLink.mem_image.1 hz
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hw
    have a := hfst _ _ _ _ e₁
    have b := hfst _ _ _ _ e₂
    exact (hno i j k r s t a b).imp (heq _ _ _ _ a)
      (Or.imp (heq _ _ _ _ b) (heq _ _ _ _ (a.symm.trans b)))

end Canon.Skein.TwicePuncturedDisc

end
