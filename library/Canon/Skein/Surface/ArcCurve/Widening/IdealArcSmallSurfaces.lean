import Canon.Skein.Surface.ArcCurve

noncomputable section

namespace IdealArcWidening

open Set unitInterval

local notation "D²" => Metric.closedBall (0 : ℂ) 1

/-- Two points of the disc model of `F̄_g` with the same image are equal when one of them is inside
the open disc: the gluing only touches the boundary circle.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem eq_of_mk_eq {g : ℕ} {z w : D²} (hw : ‖(w : ℂ)‖ < 1)
    (h : (Quotient.mk _ z : ClosedSurface g) = Quotient.mk _ w) : z = w := by
  have h' := Setoid.ker_def.1 (Quotient.exact h)
  unfold Canon.Skein.polygonCode at h'
  by_cases hz : ‖(z : ℂ)‖ < 1
  · rw [if_pos hz, if_pos hw] at h'
    exact Subtype.ext (Sum.inl_injective h')
  · rw [if_neg hz, if_pos hw] at h'
    cases h'

/-- The point of the disc model at the real number `t(1 - t)`, `t ∈ [0, 1]`.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
def bump (t : I) : D² :=
  ⟨(((t : ℝ) * (1 - t) : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> nlinarith⟩

/-- `t ↦ t(1 - t)` into the disc is continuous.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem continuous_bump : Continuous bump :=
  Continuous.subtype_mk (Complex.continuous_ofReal.comp
    (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))) _

/-- The centre of the disc model of the sphere `F̄_0`.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
def centre : ClosedSurface 0 := Quotient.mk _ ⟨0, by simp⟩

/-- The puncture set of the sphere with one puncture: `V = {centre}`, so `g = 0`, `s = 1`.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
def onePuncture : Finset (ClosedSurface 0) := {centre}

/-- The loop at the puncture `t ↦ [t(1 - t)]` of the sphere: it leaves the centre and comes back.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
def bumpLoop : C(I, ClosedSurface 0) :=
  ⟨fun t => Quotient.mk _ (bump t), continuous_quotient_mk'.comp continuous_bump⟩

/-- The loop `t ↦ [t(1 - t)]` is an ideal path of the sphere with one puncture: it is at the
puncture exactly at `t = 0` and `t = 1`.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem bumpLoop_mem_idealPaths : bumpLoop ∈ FiniteTypeSurface.idealPaths onePuncture := by
  intro t
  rw [onePuncture, Finset.mem_singleton]
  constructor
  · intro h
    have h' := congrArg Subtype.val (eq_of_mk_eq (by simp) h)
    simp only [bump, Complex.ofReal_eq_zero] at h'
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
  · rintro (rfl | rfl) <;>
      exact congrArg (Quotient.mk _) (Subtype.ext (by simp [bump]))

/-- The sphere with one puncture has an ideal arc.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem nonempty_idealArc_onePuncture : Nonempty (FiniteTypeSurface.IdealArc onePuncture) :=
  ⟨Quot.mk _ ⟨bumpLoop, bumpLoop_mem_idealPaths⟩⟩

/-- Kashaev's second standing assumption fails on the sphere with one puncture:
`2g - 2 + s = 2·0 - 2 + 1` is not positive.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem not_kashaev_onePuncture : ¬ (0 < 2 * (0 : ℤ) - 2 + (onePuncture.card : ℤ)) := by
  rw [onePuncture, Finset.card_singleton]
  norm_num

/-- The witness together: the sphere with one puncture carries an ideal arc, and Kashaev's
assumption `2g - 2 + s > 0` fails on it.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem idealArc_onePuncture_outside_range :
    Nonempty (FiniteTypeSurface.IdealArc onePuncture) ∧
      ¬ (0 < 2 * (0 : ℤ) - 2 + (onePuncture.card : ℤ)) :=
  ⟨nonempty_idealArc_onePuncture, not_kashaev_onePuncture⟩

/-- On the sphere (`g = 0`) with no puncture there is no ideal arc: an ideal path starts at a
puncture. This instance is degenerate (the type is empty).
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem isEmpty_idealArc_empty :
    IsEmpty (FiniteTypeSurface.IdealArc (∅ : Finset (ClosedSurface 0))) :=
  ⟨fun q => Quot.inductionOn q fun γ =>
    absurd ((γ.2 0).2 (Or.inl rfl)) (Finset.notMem_empty _)⟩

/-- Kashaev's first standing assumption `s > 0` fails on the sphere with no puncture.
See more: kashaev-quantization-teichmuller, Definition 1.
Catalogue: qt-def-ideal-arc-2. -/
theorem not_pos_card_empty : ¬ (0 < (∅ : Finset (ClosedSurface 0)).card) := by
  simp

end IdealArcWidening
