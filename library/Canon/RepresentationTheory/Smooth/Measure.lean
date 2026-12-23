import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.ModularCharacter

open MeasureTheory

/-- `C_c^∞(X; V)`: the `R`-submodule of `X → V` of locally constant, compactly supported
functions on the topological space `X` with values in the `R`-module `V` (the source: `R = ℂ`,
`V` a complex vector space, `X` an l.c.t.d. space). For `R = V = ℂ` this is
`smoothCompactSupport X`.
See more: clay-harmonic-analysis-trace-formula, §2.1, unnumbered (eq. 2.1.2).
Catalogue: nt-def-vector-valued-locally-constant-compactly-supported-functions. -/
def smoothCompactSupportVec (R X V : Type*) [Semiring R] [TopologicalSpace X] [AddCommMonoid V]
    [Module R V] : Submodule R (X → V) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨hf.1.comp (c • ·), hf.2.mono (Function.support_const_smul_subset c f)⟩

namespace MeasureTheory

/-- A locally compact topological group `G` is unimodular when its modulus character
`δ_G = Measure.modularCharacter` is trivial, i.e. a left Haar measure is also right invariant.
See more: clay-harmonic-analysis-trace-formula, §2.3, unnumbered.
See more: getz-hahn, Definition 3.1.
Catalogue: nt-def-unimodular-group. -/
def IsUnimodular (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : Prop :=
  Measure.modularCharacter (G := G) = 1

end MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- The averaging map `f ↦ f^♮`, `f^♮(Hg) = ∫_H f(hg) dh`, from functions on `G` to functions on
the right coset space `H\G = Quotient (QuotientGroup.rightRel H)`, for a right-invariant measure
`dh = ν` on `H` (the source takes `H` closed and unimodular, `ν` a Haar measure); right invariance
of `ν` is exactly what makes `f^♮` constant on the cosets `Hg`. The values are Bochner integrals, so
`f^♮(Hg) = 0` when `h ↦ f(hg)` is not integrable, and `f^♮` is identically `0` when `E` is not
complete (no `CompleteSpace E` is assumed; the source's `E = ℂ` is complete).
See more: clay-harmonic-analysis-trace-formula, §2.4, unnumbered (eq. 2.4.2-2.4.3).
Catalogue: nt-con-pushforward-map-cc-g-cc-h-g. -/
noncomputable def rightCosetIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Subgroup G) (ν : Measure H) [ν.IsMulRightInvariant] (f : G → E) :
    Quotient (QuotientGroup.rightRel H) → E :=
  Quotient.lift (fun g => ∫ h : H, f (h * g) ∂ν) fun a b hab => by
    have : MeasurableMul H :=
      ⟨fun c => (measurable_subtype_coe.const_mul (c : G)).subtype_mk,
        fun c => (measurable_subtype_coe.mul_const (c : G)).subtype_mk⟩
    obtain ⟨k, rfl⟩ : ∃ k : H, (k : G) * a = b :=
      ⟨⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩, by simp only [inv_mul_cancel_right]⟩
    have key : ∫ h : H, f (h * (k * a)) ∂ν = ∫ h : H, f (h * a) ∂ν := by
      simpa only [Subgroup.coe_mul, mul_assoc] using
        integral_mul_right_eq_self (μ := ν) (fun h : H => f (h * a)) k
    simp only [key]

/-- `μQ` is the quotient measure `dg/dh` of `dg = μ` by `dh = ν` on the right coset space
`H\G`: integration in stages `∫_G f(g) dg = ∫_{H\G} ∫_H f(hg) dh d(g/h)` holds for every
`f ∈ C_c^∞(G)`. (The source: `G` unimodular l.c.t.d., `H` closed and unimodular, `μ`, `ν` Haar
measures; then such a `μQ` exists, is unique among Radon measures and is right `G`-invariant.)
See more: clay-harmonic-analysis-trace-formula, §2.4, unnumbered (eq. 2.4.1).
Catalogue: nt-def-quotient-invariant-measure-integration-in-stages. -/
def IsQuotientMeasure (H : Subgroup G) (μ : Measure G) (ν : Measure H) [ν.IsMulRightInvariant]
    (μQ : Measure (Quotient (QuotientGroup.rightRel H))) : Prop :=
  ∀ f ∈ smoothCompactSupport G, ∫ g, f g ∂μ = ∫ x, H.rightCosetIntegral ν f x ∂μQ

end Subgroup
