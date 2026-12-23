import Canon.Lemmas.ComplementaryLemmas.Soergel.RotationTwist
import Canon.RepresentationTheory.Soergel.Classical.NormalisedTwist

/-!
# Tests of the normalised isomorphism of a twisted Soergel bimodule
-/

namespace ComplementaryLemmas.TwistedBimodule

universe u

open CategoryTheory Module
open scoped GradedBimodule

attribute [local instance] ComplementaryLemmas.GradedTensor.hasFiniteBiproducts

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [AddCommGroup h]
  [Module k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (ι : P.TwistDatum) {x : W}
  (hx : ∀ r, ι.aut.symm (P.polyAction cs x (ι.aut r)) = P.polyAction cs x r)
  (X : (sharp ι).Twisted)
  (hX : Soergel.IsIndecomposableSoergel cs (gradedBottSamelson P cs) x X.obj.a)
  (h1 : finrank k ((X.obj.a ⟶ P.gradedStandardBimodule cs x (cs.length x)) ⧸
    positivePart P cs x (cs.length x) X.obj.a) = 1)

include h1 in
/-- `(B_x, φ_x)` lies in the twisted category. -/
theorem isTwisted_normalised : (sharp ι).IsTwisted ⟨X.obj.a, normalised ι hx X hX⟩ :=
  TwistedTrace.isTwisted_smul _ X.property
    (TwistedTrace.twistedTrace_pow _ X (standard ι hx _) _ (positivePart_le ι hx _ X) h1)

include h1 in
/-- `ε^x_{ℓ(x)}(B_x, φ_x) = 1`. -/
theorem trace_normalised :
    standardTrace ι hx (cs.length x) ⟨_, isTwisted_normalised ι hx X hX h1⟩ = 1 := by
  have h0 : standardTrace ι hx (cs.length x) X ≠ 0 := fun h0 ↦ by
    have := TwistedTrace.twistedTrace_pow _ X (standard ι hx _) _ (positivePart_le ι hx _ X) h1
    rw [show (sharp ι).twistedTrace k X _ _ _ = 0 from h0, zero_pow ι.order_pos.ne'] at this
    exact zero_ne_one this
  exact (TwistedTrace.twistedTrace_smul (standard ι hx _) X.property h0 _ _ _ _).trans
    (inv_mul_cancel₀ h0)

/-- Uniqueness: `φ_x` is the only `φ` with `(B_x, φ)` in the twisted category and
`ε^x_{ℓ(x)}(B_x, φ) = 1`, as `End(B_x) = k`; so it does not depend on the `φ` in its definition. -/
theorem eq_normalised (hE : ∀ f : X.obj.a ⟶ X.obj.a, ∃ c : k, f = c • 𝟙 _)
    {φ : (sharp ι).functor.obj X.obj.a ⟶ X.obj.a} (h : (sharp ι).IsTwisted ⟨X.obj.a, φ⟩)
    (ht : standardTrace ι hx (cs.length x) ⟨_, h⟩ = 1) : φ = normalised ι hx X hX := by
  have := X.property.1
  have hφ := h.1
  obtain ⟨c, hc⟩ := hE (inv X.obj.str ≫ φ)
  have hc' : φ = c • X.obj.str := by
    rw [← cancel_epi (inv X.obj.str), hc, Linear.comp_smul, IsIso.inv_hom_id]
  subst hc'
  have h0 : c ≠ 0 := fun h0 ↦ hX.1.1 ((Limits.IsZero.iff_id_eq_zero _).2 (by
    rw [← IsIso.inv_hom_id (c • X.obj.str)]
    simp only [h0, zero_smul, Limits.comp_zero]))
  have h2 := (TwistedTrace.twistedTrace_smul (standard ι hx _) X.property h0 h _
    (positivePart_le ι hx _ X) (positivePart_le ι hx _ ⟨_, h⟩)).symm.trans ht
  rw [normalised, show standardTrace ι hx (cs.length x) X = c from
    (eq_inv_of_mul_eq_one_right h2).trans (inv_inv c)]

/-- Value: for a simple reflection `s` fixed by `ι`, `φ_s` is the map `f ⊗ g ↦ ι⁻¹ f ⊗ ι⁻¹ g` from
`B_s^♯` to `B_s`: it fixes the 1-tensor, whichever `φ` one starts from. -/
theorem normalised_simple {s : B} (hs : ι.perm s = s)
    {φ : (sharp ι).functor.obj (gradedBottSamelson P cs [s]) ⟶ gradedBottSamelson P cs [s]}
    (hφ : (sharp ι).IsTwisted ⟨_, φ⟩)
    (hB : Soergel.IsIndecomposableSoergel cs (gradedBottSamelson P cs) (cs.simple s)
      (gradedBottSamelson P cs [s])) :
    (normalised ι (fixed_simple ι hs) ⟨⟨_, φ⟩, hφ⟩ hB).hom.hom (one P cs s) = one P cs s := by
  obtain ⟨ψ, hψ, h1⟩ := exists_twisted (cs := cs) ι hs
  have hl : (cs.length (cs.simple s) : ℤ) = 1 := by rw [cs.length_simple, Nat.cast_one]
  rw [← eq_normalised ι (fixed_simple ι hs) ⟨⟨_, φ⟩, hφ⟩ hB exists_eq_smul_id hψ
    (trace_simple ι (fixed_simple ι hs) hl hψ h1), h1]

include h1 in
/-- `φ_x` does not depend on the `φ` in its definition. -/
theorem normalised_congr (hE : ∀ f : X.obj.a ⟶ X.obj.a, ∃ c : k, f = c • 𝟙 _)
    {φ : (sharp ι).functor.obj X.obj.a ⟶ X.obj.a} (h : (sharp ι).IsTwisted ⟨X.obj.a, φ⟩) :
    normalised ι hx ⟨⟨X.obj.a, φ⟩, h⟩ hX = normalised ι hx X hX :=
  eq_normalised ι hx X hX hE (isTwisted_normalised ι hx ⟨_, h⟩ hX h1)
    (trace_normalised ι hx ⟨_, h⟩ hX h1)

/-- Example: in type `A₁⁵` let `ι` rotate four of the simple reflections and fix the fifth, `s`. The
objects of the twisted category over `B_s` are the `(B_s, c φ_s)` for the fourth roots of unity `c`;
each of them gives the `φ_s` that fixes the 1-tensor. -/
theorem normalised_rotation {φ : (sharp rotationDatum).functor.obj fifth ⟶ fifth}
    (hφ : (sharp rotationDatum).IsTwisted ⟨_, φ⟩) :
    (normalised rotationDatum (fixed_simple rotationDatum rfl) ⟨⟨_, φ⟩, hφ⟩
      (isIndecomposableSoergel_simple two_ne_zero none)).hom.hom fifthOne = fifthOne :=
  normalised_simple rotationDatum rfl hφ (isIndecomposableSoergel_simple two_ne_zero none)

end ComplementaryLemmas.TwistedBimodule
