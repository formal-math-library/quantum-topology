import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Canon.Topology.Knot.Kontsevich.Morse
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations


noncomputable section

open Set MeasureTheory Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ChordsOn " X:max m:max => Fin m → (TangleSkeleton.Component X × ℝ) ×
  (TangleSkeleton.Component X × ℝ)

def IsMorseCurveFamily {ι : Type*} (S : ι → Set ℝ) (γ : ι → ℝ → ℝ³) : Prop :=
  ∀ c, ∀ s ∈ S c, deriv (fun s => γ c s 2) s = 0 → deriv (deriv fun s => γ c s 2) s ≠ 0

def IsStrictMorseCurveFamily {ι : Type*} (S : ι → Set ℝ) (γ : ι → ℝ → ℝ³) : Prop :=
  IsMorseCurveFamily S γ ∧ ∀ c, ∀ s ∈ S c, ∀ c', ∀ s' ∈ S c', deriv (fun s => γ c s 2) s = 0 →
    deriv (fun s => γ c' s 2) s' = 0 → γ c s 2 = γ c' s' 2 → γ c s = γ c' s'

def ParametrizedLink.IsMorse {n : ℕ} (L : ParametrizedLink n) : Prop :=
  IsMorseCurveFamily (fun _ => univ) fun i θ => L.toFun (i, Circle.exp θ)

def ParametrizedLink.IsStrictMorse {n : ℕ} (L : ParametrizedLink n) : Prop :=
  IsStrictMorseCurveFamily (fun _ => univ) fun i θ => L.toFun (i, Circle.exp θ)

/-- The interval of parameters that covers a component of a skeleton once: `[0, 2π)` for a circle
component, parametrised by angle, and `[0, 1]` for an interval component.

See more: standard textbooks
Convention: the part of the Morse condition that fixes where it is tested: the parameters of each component at which the height along `Tangle.curve` is differentiated, so that every point of the tangle is met once; the embedding is `Tangle`, the height conditions are `Tangle.IsMorse` and `Tangle.IsStrictMorse`. -/
def TangleSkeleton.paramDomain (X : TangleSkeleton) : X.Component → Set ℝ
  | .inl _ => Ico 0 (2 * π)
  | .inr _ => Icc 0 1

namespace Tangle

variable {X : TangleSkeleton} (T : Tangle X)

def curve : X.Component → ℝ → ℝ³
  | .inl i => fun θ => T.circ i (Circle.exp θ)
  | .inr j => T.arc j

def IsMorse : Prop := IsMorseCurveFamily X.paramDomain T.curve

def IsStrictMorse : Prop := IsStrictMorseCurveFamily X.paramDomain T.curve

def IsPairing {m : ℕ} (t : Fin m → ℝ) (P : ChordsOn X m) : Prop :=
  ∀ j, (P j).1.2 ∈ X.paramDomain (P j).1.1 ∧ (P j).2.2 ∈ X.paramDomain (P j).2.1 ∧
    T.curve (P j).1.1 (P j).1.2 2 = t j ∧ T.curve (P j).2.1 (P j).2.2 2 = t j ∧ (P j).1 ≠ (P j).2

def pairingWeight {m : ℕ} (P : ChordsOn X m) : ℂ :=
  let z (c : X.Component) (s : ℝ) : ℂ := ⟨T.curve c s 0, T.curve c s 1⟩
  let h (a : X.Component × ℝ) : ℝ := deriv (fun s => T.curve a.1 s 2) a.2
  let σ (a : X.Component × ℝ) : ℂ := if h a < 0 then -1 else 1
  let v (a : X.Component × ℝ) : ℂ := deriv (z a.1) a.2 / (h a : ℂ)
  ∏ j, σ (P j).1 * σ (P j).2 * (v (P j).1 - v (P j).2) /
    (z (P j).1.1 (P j).1.2 - z (P j).2.1 (P j).2.2)

def IsPairingDiagram {m : ℕ} (P : ChordsOn X m) (D : JacobiDiagram X Empty) : Prop :=
  let r (a : X.Component × ℝ) :=
    (Finset.univ.filter fun j => (P j).1.1 = a.1 ∧ (P j).1.2 < a.2).card +
      (Finset.univ.filter fun j => (P j).2.1 = a.1 ∧ (P j).2.2 < a.2).card
  D.IsChordDiagram ∧ D.degree = m ∧
    ∀ j, D.pair (.foot (P j).1.1 (r (P j).1)) = .foot (P j).2.1 (r (P j).2)

def kontsevichIntegral : TangleSkeleton.CompletedFramingFreeChordModule ℂ X := fun m =>
  ((2 * π * Complex.I) ^ m * 2 ^ m)⁻¹ • ∑ᶠ D : TangleSkeleton.ChordGenerator X m,
    (∫ t in {t : Fin m → ℝ | StrictMono t ∧ ∀ j, t j ∈ Ioo 0 T.height},
      ∑ᶠ (P : ChordsOn X m) (_ : T.IsPairing t P ∧ IsPairingDiagram P D.1), T.pairingWeight P) •
      Submodule.Quotient.mk (Finsupp.single D 1)

def IsRescale (ε : ℝ) (T' : Tangle X) : Prop :=
  0 < ε ∧ T'.width = ε * T.width ∧ T'.height = T.height ∧
    (∀ i z, T'.circ i z = !₂[ε * T.circ i z 0, ε * T.circ i z 1, T.circ i z 2]) ∧
    ∀ j s, T'.arc j s = !₂[ε * T.arc j s 0, ε * T.arc j s 1, T.arc j s 2]

def IsParamTensor {X₁ X₂ : TangleSkeleton} (T₁ : Tangle X₁) (ε : ℝ) (T₂ : Tangle X₂)
    (S : Tangle X) : Prop :=
  ε ≤ 1 ∧ ∃ (S₁ : Tangle X₁) (S₂ : Tangle X₂), T₁.IsRescale ε S₁ ∧ T₂.IsRescale ε S₂ ∧
    T₁.height = S.height ∧ T₂.height = S.height ∧ S.width = S₁.width + (1 - ε) + S₂.width ∧
    S.orientedImage = S₁.orientedImage ∪
      (fun q => (q.1 + !₂[S₁.width + (1 - ε), 0, 0], q.2)) '' S₂.orientedImage

def criticalSet : Set ℝ³ :=
  {x | ∃ c, ∃ s ∈ X.paramDomain c, deriv (fun s => T.curve c s 2) s = 0 ∧ T.curve c s = x}

def tube (a : ℝ → ℂ) (ε t₁ t₂ : ℝ) : Set ℝ³ :=
  {x | x 2 ∈ Icc t₁ t₂ ∧ ‖(⟨x 0, x 1⟩ : ℂ) - a (x 2)‖ ≤ ε / 2}

structure SpecialMovement (T₀ T₁ : Tangle X) where
  (centre : ℝ → ℂ) (continuous_centre : Continuous centre) (ε : ℝ) (ε_pos : 0 < ε)
  (bot top : ℝ) (bot_lt_top : bot < top)
  isMorse : T₀.IsMorse ∧ T₁.IsMorse
  box : T₀.width = T₁.width ∧ T₀.height = T₁.height
  eq_off : ∀ c,
    {q ∈ unitTangent (T₀.curve c) '' X.paramDomain c | q.1 ∉ tube centre ε bot top} =
      {q ∈ unitTangent (T₁.curve c) '' X.paramDomain c | q.1 ∉ tube centre ε bot top}
  critical : (∃ x, T₀.criticalSet ∩ tube centre ε bot top = {x}) ∧
    ∃ x, T₁.criticalSet ∩ tube centre ε bot top = {x}
  meets : ∀ t ∈ Icc bot top, (T₀.image ∩ tube centre ε t t).encard ≤ 2 ∧
    (T₁.image ∩ tube centre ε t t).encard ≤ 2

/-- The horizontal segment from `x` to `y` is a **short chord** of the framed tangle `L` and its copy
shifted by `ε` along the framing: one end is a point of `L`, and the other is the point of the
shifted copy that lies next to it at the same height.  Next to it means that the parameters `s` and
`s'` of the two ends belong to one component, and that the height of `L` has no critical point
between them.

Where the framing is horizontal, the other end is the shift of the first (`s' = s`).  Where it is
not, the shift of a point lies at another height, and a neighbouring point of the copy takes its
place.  For `ε → 0` the lengths of all short chords tend to zero.

See more: standard; cdm-vassiliev-book p.270
Convention: wider than the source, which first draws the framed component so that its framing is a horizontal shift: any framing is allowed here, and `ε` any real number; the condition is symmetric in the two ends. -/
def _root_.FramedTangle.IsShortChord (L : FramedTangle X) (ε : ℝ) (x y : ℝ³) : Prop :=
  x 2 = y 2 ∧ ∃ c : X.Component,
    let S : Set ℝ := c.elim (fun _ => univ) fun _ => Icc 0 1
    let f : ℝ → ℝ³ := c.elim (fun i θ => L.circFrame i (Circle.exp θ)) L.arcFrame
    ∃ s ∈ S, ∃ s' ∈ S, (∀ r ∈ uIoo s s', deriv (fun r => L.curve c r 2) r ≠ 0) ∧
      (x = L.curve c s ∧ y = L.curve c s' + ε • f s' ∨
        y = L.curve c s ∧ x = L.curve c s' + ε • f s')

end Tangle

def GeometricBraid.relativePosition (β : GeometricBraid 2) : C(unitInterval, {z : ℂ // z ≠ 0}) where
  toFun t := ⟨((β.strand 1 t).1 - (β.strand 0 t).1 : ℝ) +
      ((β.strand 1 t).2 - (β.strand 0 t).2 : ℝ) * Complex.I, fun h => by
    have h' := Complex.ext_iff.1 h
    simp only [Fin.isValue, Complex.ofReal_sub, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.sub_im, Complex.ofReal_im, sub_self,
      Complex.I_im, mul_one, add_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, zero_add,
      Complex.zero_im] at h'
    exact absurd (@β.injective t 1 0 (Prod.ext (by linarith) (by linarith))) (by decide)⟩
  continuous_toFun := by fun_prop

def GeometricBraid.braidingNumber (β : GeometricBraid 2) : ℝ :=
  (Complex.isCoveringMap_exp.liftPath β.relativePosition 0 (Subtype.ext (by
    simp only [GeometricBraid.relativePosition, ContinuousMap.coe_mk]
    rw [(β.strand 1).source, (β.strand 0).source]
    simp only [GeometricBraid.basePoint, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
      Nat.cast_one, Nat.zero_mod, CharP.cast_eq_zero, sub_zero, Complex.ofReal_one, sub_self,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero])) 1).im /
      (2 * π)
