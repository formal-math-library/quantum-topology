/-
Tests for `Canon.Published3.Knot.PushOff`: push-offs of the components of a framed link.
-/
import Canon.Published3.Knot.PushOff
import Canon.Knot.FramedPushoff.Sanity
import Canon.Knot.SelfLinking.Sanity

noncomputable section

namespace Published3.FramedLink.PushOffSanity

open scoped Manifold ContDiff
open Knot

/-! ### First properties -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (L : Knot.FramedLink F n)
  (i : Fin n)

/-- The push-off by `0` is the component. -/
theorem pushOff_zero : pushOff L i 0 = L.toFun i := by
  funext t
  simp [pushOff]

/-- The push-offs are smooth closed curves. -/
theorem contDiff_and_periodic (ε : ℝ) :
    ContDiff ℝ ∞ (pushOff L i ε) ∧ Function.Periodic (pushOff L i ε) (2 * Real.pi) := by
  refine ⟨(L.toLink.contDiff i).add ((L.contDiff_framing i).const_smul ε), fun t => ?_⟩
  have h : L.toFun i (t + 2 * Real.pi) = L.toFun i t := L.toLink.periodic i t
  simp only [pushOff, h, L.periodic_framing i t]

/-- From the push-off by `a` to the push-off by `b` the points move by `b - a` times the vectors of
the field. -/
theorem pushOff_sub_pushOff (a b t : ℝ) :
    pushOff L i b t - pushOff L i a t = (b - a) • L.framing i t := by
  rw [pushOff, pushOff, add_sub_add_left_eq_sub, sub_smul]

end

/-! ### The other notions of the library -/

variable {n : ℕ}

/-- **A component and its small push-off are disjoint**: they are the two components of a link. -/
theorem exists_pos_forall_exists_link (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        P 0 = L.toFun i ∧ P 1 = pushOff L i ε := by
  obtain ⟨_, ε₀, hε₀, h⟩ := L.exists_int_forall_linkingIntegral_pushoff
  exact ⟨ε₀, hε₀, fun ε h0 h1 i => (h ε h0 h1 i).2⟩

/-- **The framing number**: the self-linking number of a framed knot is the linking number of the
knot with its small push-offs, given by the Gauss integral. -/
theorem isSelfLinkingNumber_iff (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (z : ℤ) :
    K.IsSelfLinkingNumber z ↔ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (pushOff K 0 ε) = 4 * Real.pi * z :=
  Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_iff_linkingIntegral

/-- **Fields of unit vectors**: if the vectors of the field of a framed knot have length one, the
push-off by `ε` is the copy of the knot moved by the distance `ε`. -/
theorem eq_pushOff_of_isPushoff {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, ‖K.framing 0 t‖ = 1) {ε : ℝ} {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsPushoff ε K') : K' 0 = pushOff K 0 ε :=
  funext fun t =>
    Knot.FramedLink.PushoffSanity.apply_of_isPushoff_of_norm_eq_one h (hK t)

/-! ### The plane circle -/

/-- The push-offs of the plane circle along its radial field are the concentric circles of the
radii `1 + ε`; the push-off by `-1` is the centre, and so no parallel. -/
theorem pushOff_radialCircle (ε t : ℝ) :
    pushOff radialCircle 0 ε t = (1 + ε) • unknotCurve t := by
  rw [add_smul, one_smul]
  rfl

/-- The push-offs of the plane circle along the vertical field are its translates: the push-off by
`ε` lies at the height `ε`. -/
theorem pushOff_verticalCircle (ε t : ℝ) :
    pushOff verticalCircle 0 ε t = !₂[Real.cos t, Real.sin t, ε] := by
  change unknotCurve t + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _
  ext j
  fin_cases j <;> simp [unknotCurve]

/-- **The length of the vectors counts**: along twice the radial field the push-off by `ε` is the
circle of radius `1 + 2 ε`. -/
theorem pushOff_doubleCircle (ε t : ℝ) :
    pushOff doubleCircle 0 ε t = (1 + 2 * ε) • unknotCurve t := by
  change unknotCurve t + ε • ((2 : ℝ) • unknotCurve t) = _
  module

end Published3.FramedLink.PushOffSanity

end
