import Canon.RepresentationTheory.Smooth.ShalikaGerm.NiceFunction
import Canon.RepresentationTheory.Smooth.ParabolicLevi.Basic
import Canon.AlgebraicGeometry.Group.Reductive.Parabolic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

open MeasureTheory TopologicalSpace

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The `δ_P`-quasi-invariant functions on `G`: the locally constant `ψ : G → ℂ` with
`ψ(pg) = δ_P(p) ψ(g)` for `p ∈ P`, `δ_P` the modulus character of `P`; the integrands of the
`G`-invariant linear form `∫_{P\G}`.
See more: clay-harmonic-analysis-trace-formula, §13.4, unnumbered (within the proof of Lemma 13.1),
equations (13.4.2)-(13.4.6).
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
def quasiInvariantFunctions (P : Subgroup G) [LocallyCompactSpace P] : Submodule ℂ (G → ℂ) where
  carrier := {ψ | IsLocallyConstant ψ ∧
    ∀ (p : P) (g : G), ψ (p * g) = (Measure.modularCharacter p : ℝ) * ψ g}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => by simp only [Pi.zero_apply, mul_zero]⟩
  add_mem' hψ hφ := ⟨hψ.1.add hφ.1, fun p g => by
    simp only [Pi.add_apply, hψ.2 p g, hφ.2 p g, mul_add]⟩
  smul_mem' c _ hψ := ⟨hψ.1.comp (c • ·), fun p g => by
    simp only [Pi.smul_apply, hψ.2 p g, smul_eq_mul, mul_left_comm]⟩

variable [MeasurableSpace G] [BorelSpace G]

/-- The `G`-invariant linear form `∫_{P\G} ψ := ∫_K ψ(k) dk` on `δ_P`-quasi-invariant `ψ`, `dk` the
Haar measure of mass `1` on the compact subgroup `K` (for `G = PK`).
See more: clay-harmonic-analysis-trace-formula, §13.4, unnumbered (within the proof of Lemma 13.1),
equations (13.4.2)-(13.4.6).
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
def quotientIntegral (P K : Subgroup G) [LocallyCompactSpace P] [CompactSpace K] :
    P.quasiInvariantFunctions →ₗ[ℂ] ℂ where
  toFun ψ := ∫ k : K, (ψ : G → ℂ) k ∂Measure.haarMeasure (⊤ : PositiveCompacts K)
  map_add' ψ φ := integral_add
    ((ψ.2.1.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((φ.2.1.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  map_smul' c _ := integral_const_mul c _

/-- The group-level parabolic descent `f^(P)(m) = δ_P(m)^{1/2} ∫_U f̃(mu) du` for `m ∈ M ≤ P`,
where `f̃(x) = ∫_K f(k⁻¹xk) dk` (`dk` of mass `1`) and `du` is an input (Haar) measure on `U`.
See more: clay-harmonic-analysis-trace-formula, §13.7, formula (13.7.1).
Catalogue: nt-con-group-level-analog-of-parabolic-descent-f-f-p-on-g. -/
def parabolicDescent (P M U K : Subgroup G) (hMP : M ≤ P) [LocallyCompactSpace P]
    [CompactSpace K] (du : Measure U) (f : G → ℂ) (m : M) : ℂ :=
  (NNReal.sqrt (Measure.modularCharacter (inclusion hMP m)) : ℝ) *
    ∫ u : U, ∫ k : K, f ((k : G)⁻¹ * ((m : G) * u) * k) ∂Measure.haarMeasure ⊤ ∂du

end Subgroup

namespace Subgroup

variable {G : Type*} [Group G]

/-- `Z(w)`: the `Q`-orbit of the point `Pw⁻¹` of `X = P\G` (`Q` acting by right translation), i.e.
the image of `Pw⁻¹Q`; for `w ∈ W^{P,N}` it is the `Q`-orbit labelled by `w`.
See more: bernstein-zelevinsky-induced, §6.4, unnumbered.
Catalogue: nt-def-labelling-q-orbits-on-p-g-by-w-p-n. -/
def doubleCosetOrbit (P Q : Subgroup G) (w : G) : Set (Quotient (QuotientGroup.rightRel P)) :=
  {x | ∃ q ∈ Q, Quotient.mk _ (w⁻¹ * q) = x}

/-- The relative position `inv(x₁, x₂) = K g₂⁻¹ g₁ K ∈ K\G/K` of `x₁ = g₁K` and `x₂ = g₂K` in
`X = G/K`; it does not depend on the `g_i`.
See more: clay-harmonic-analysis-trace-formula, §3.4, unnumbered.
Catalogue: nt-def-the-invariant-inv-x1-x2-of-two-points-of-g-k. -/
def relativePosition (K : Subgroup G) : G ⧸ K → G ⧸ K → DoubleCoset.Quotient (K : Set G) K :=
  Quotient.lift₂ (s₁ := QuotientGroup.leftRel K) (s₂ := QuotientGroup.leftRel K)
    (fun g₁ g₂ => DoubleCoset.mk K K (g₂⁻¹ * g₁)) fun a₁ b₁ a₂ b₂ h₁ h₂ =>
      (DoubleCoset.eq _ _ _ _).mpr ⟨b₂⁻¹ * b₁, by
        have h := K.inv_mem (QuotientGroup.leftRel_apply.mp h₂)
        simp only [mul_inv_rev, inv_inv] at h
        exact h, a₁⁻¹ * a₂,
        QuotientGroup.leftRel_apply.mp h₁, by group⟩

end Subgroup

namespace LieAlgebra

variable {𝔤 : Type*} [AddCommGroup 𝔤]

/-- Harish-Chandra's parabolic descent `f^P(Y) = ∫_𝔲 f(Y + Z) dZ` (`Y ∈ 𝔪`) of a function `f` on
`𝔤`, `𝔭 = 𝔪 ⊕ 𝔲`, for a Haar measure `dZ` on `𝔲`.
See more: clay-harmonic-analysis-trace-formula, §13.1, equation (13.1.1).
Catalogue: nt-def-parabolic-descent-harish-chandra. -/
def parabolicDescent [MeasurableSpace 𝔤] (m u : AddSubgroup 𝔤) (dZ : Measure u) (f : 𝔤 → ℂ)
    (Y : m) : ℂ :=
  ∫ Z, f ((Y : 𝔤) + Z) ∂dZ

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [MulAction G 𝔤]

/-- The `K`-average `f̃(X) = ∫_K f(k⁻¹Xk) dk = ∫_K f(Ad(k)⁻¹X) dk`, `dk` the Haar measure of mass
`1` on the compact subgroup `K`.
See more: clay-harmonic-analysis-trace-formula, §13.3, equations (13.3.1)-(13.3.2).
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
def conjAverage (K : Subgroup G) [CompactSpace K] (f : 𝔤 → ℂ) (X : 𝔤) : ℂ :=
  ∫ k : K, f ((k : G)⁻¹ • X) ∂Measure.haarMeasure (⊤ : PositiveCompacts K)

/-- `f^(P) := f̃^P`: the `K`-average `f̃` of `f` followed by parabolic descent to `𝔪`.
See more: clay-harmonic-analysis-trace-formula, §13.3, equations (13.3.1)-(13.3.2).
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
def averagedParabolicDescent [MeasurableSpace 𝔤] (K : Subgroup G) [CompactSpace K]
    (m u : AddSubgroup 𝔤) (dZ : Measure u) (f : 𝔤 → ℂ) : m → ℂ :=
  parabolicDescent m u dZ (conjAverage K f)

variable [TopologicalSpace 𝔤]

/-- Parabolic induction `i^G_P(T)(f) := T(f^(P))` of a distribution `T` on `𝔪` to `𝔤`; `D` is the
linear map `f ↦ f^(P)` of `C_c^∞(𝔤)` into `C_c^∞(𝔪)`, determined by `_hD`.
See more: clay-harmonic-analysis-trace-formula, §13.4, equation (13.4.1).
Catalogue: nt-def-parabolic-induction-of-invariant-distributions. -/
def parabolicInduction [MeasurableSpace 𝔤] (K : Subgroup G) [CompactSpace K]
    (m u : AddSubgroup 𝔤) (dZ : Measure u)
    (D : smoothCompactSupport 𝔤 →ₗ[ℂ] smoothCompactSupport m)
    (_hD : ∀ f : smoothCompactSupport 𝔤, (D f : m → ℂ) = averagedParabolicDescent K m u dZ f)
    (T : Module.Dual ℂ (smoothCompactSupport m)) : Module.Dual ℂ (smoothCompactSupport 𝔤) :=
  T ∘ₗ D

/-- `C_c(𝔤/L)`: the `f ∈ C_c^∞(𝔤)` invariant under translation by the lattice `L`.
See more: clay-harmonic-analysis-trace-formula, §26.2, unnumbered (prose, introduces (26.2.1)).
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
def latticeInvariantFunctions (L : AddSubgroup 𝔤) : Submodule ℂ (smoothCompactSupport 𝔤) where
  carrier := {f | ∀ ℓ ∈ L, ∀ X, (f : 𝔤 → ℂ) (X + ℓ) = (f : 𝔤 → ℂ) X}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg ℓ hℓ X := by simp only [Submodule.coe_add, Pi.add_apply, hf ℓ hℓ X, hg ℓ hℓ X]
  smul_mem' c _ hf ℓ hℓ X := by simp only [SetLike.val_smul, Pi.smul_apply, hf ℓ hℓ X, smul_eq_mul]

/-- The restriction map `D(𝔤) = C_c^∞(𝔤)^* → C_c(𝔤/L)^*`, dual to the inclusion.
See more: clay-harmonic-analysis-trace-formula, §26.2, unnumbered (prose, introduces (26.2.1)).
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
def latticeRestriction (L : AddSubgroup 𝔤) :
    Module.Dual ℂ (smoothCompactSupport 𝔤) →ₗ[ℂ] Module.Dual ℂ (latticeInvariantFunctions L) :=
  LinearMap.dualMap (latticeInvariantFunctions L).subtype

end LieAlgebra
