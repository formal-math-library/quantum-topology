/-
Tests for gauge transformations of Seiberg-Witten configurations.
-/
import Canon.SeibergWitten.Gauge
import Canon.SeibergWitten.Monopole.Sanity
import Canon.SeibergWitten.Spinor.Sanity
import Canon.Lemmas.Checks.SeibergWitten.GaugeTransformation
import Canon.Lemmas.Checks.SeibergWitten.Irreducible
import Canon.Lemmas.Manifold.CubeFrame
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.CubeTwist
import Canon.Lemmas.Manifold.TorusJump
import Canon.Lemmas.Manifold.TorusSobolevContinuous
import Canon.Lemmas.Manifold.TorusSobolevFourier
import Canon.Lemmas.SeibergWitten.CubeConfiguration
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.FrameRotation.Gauge
import Canon.Lemmas.SeibergWitten.PillowField
import Canon.Lemmas.SeibergWitten.SmoothGaugeAction
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.SeibergWitten.TorusGauge
import Canon.Lemmas.SeibergWitten.TorusGaugeAction
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# Tests for gauge transformations

General facts: a gauge transformation exists only when the volume of the frame is finite, as on the
closed manifolds of the source; gauge transformations are stable under inversion, under
multiplication by a constant of modulus one and under changes on a null set; on a compact manifold
with a smooth nowhere vanishing field a configuration whose spinor vanishes almost nowhere is
irreducible; on a manifold which is not compact no configuration is irreducible; for a field with a
zero and for a field which is not smooth, neither being the field of a spin-c structure, nothing is
carried and no configuration is irreducible.  On every compact Hausdorff three-manifold without
boundary, for every frame: every smooth map into the unit circle is a gauge transformation, the
constants of modulus one fix every configuration whose spinor vanishes almost everywhere, and such a
configuration is reducible (the divergence theorem for the frame, in
`Canon.Lemmas.Manifold.Divergence.Frame`); the gauge transformations are the same for all smooth
frames, so that the gauge group does not depend on the frame nor on its metric; and for two
frames which differ by a map into the rotation group `SO(3)`, orthonormal for one metric and
defining one orientation, the action of the gauge group, gauge equivalence and irreducibility
correspond under the rotation of configurations
(`Canon.Lemmas.SeibergWitten.FrameRotation.Gauge`).

The examples live on the flat cube `Manifold.cubeFrame`, a frame of finite volume on
`Fin 3 → ℝ`.  The phases `Manifold.cubePhase k = exp (i k θ)` are gauge transformations, and
`exp (i k θ)` carries a configuration `(ψ, a)` exactly to `(exp (-i k θ) ψ, a + 2 k dθ)`: this
fixes the inverse, the sign and the factor two of the action, and with it the phases carry
monopoles to monopoles (Lemma (I, 2.5) of the source).  Constants which are not of modulus
one are not gauge transformations, and flat space, of infinite volume, has none; the constant
`2` satisfies the formula of the action (`SeibergWitten.IsGaugeImage`) from the zero
configuration to itself and does not carry it to itself.  The functions
`Manifold.cubeTwist p = exp (i s ^ p)` of the distance `s` to a face fix the regularity: for
`p = 5 / 2` a gauge transformation which is not of class `L²_3`, for `p = 3 / 2` a function of
modulus one and of class `L²_1` which is not a gauge transformation.  The flat cube and flat
space are not compact, and none of their configurations is irreducible: not the constant spinor
`1` on the cube, which no gauge transformation other than `1` fixes, and not the zero
configuration of flat space, where there is no gauge transformation to fix it.

On the flat three-torus `Manifold.FlatTorus.torusFrame`, a closed connected manifold: the
characters are gauge transformations; the character with frequency `n` carries the reducible
configuration with constant one-form `a₀` to the one with one-form `a₀ + 4 π n`, and two such
configurations are gauge equivalent exactly when their one-forms differ by an element of
`4 π ℤ³`, so that the flat gauge fields modulo gauge form a torus; a configuration is irreducible
exactly when its spinor does not vanish almost everywhere, as in the source.  The gauge
transformations are described by Fourier series: a function `γ` of modulus one almost everywhere
is one exactly when the family `|n|⁴ |γ̂ n|²` is summable, the classical class `L²_2` of the torus;
a function of modulus one with a jump across a two-torus is not one.  Every map to the
circle of class `C²` is a gauge transformation; the gauge transformations form a group under
multiplication, which acts on the configurations for the spin-c structure of every smooth
nowhere vanishing vector field (products and inverses in the relation
`SeibergWitten.GaugeCarries`), and gauge equivalence is an equivalence relation; for the zero
field, and for a field without zeros which is not continuous, both outside the domain of the
source, nothing is carried and no configuration is irreducible, and for the zero field the
formula alone would not be an action.  The action is everywhere defined: for a smooth nowhere
vanishing vector field, such as the coordinate fields and the field
`cos (2 π q₀) e 0 + sin (2 π q₀) e 1`, every gauge transformation of class `L²_2` carries every
configuration of class `L²_1` to exactly one configuration of class `L²_1`.  It is affine with
linear part `(φ, a) ↦ (γ⁻¹ φ, a)`, formula (I, 6) of the source, and the Seiberg-Witten map is
equivariant, Lemma (I, 2.5): gauge equivalent configurations are monopoles for the same
perturbations.  The action carries irreducible configurations to irreducible ones; the
stabiliser of a configuration with zero spinor is the circle of constant gauge transformations.
Gauge transformations of class `L²_2` are continuous, Theorem (A, 1.1) of the source in
dimension three: each agrees almost everywhere with a continuous map to the unit circle.

The smooth gauge group of a closed three-manifold, for every smooth frame and the spin-c
structure of every smooth vector field without zeros: the smooth gauge transformations are
exactly the smooth maps to the unit circle; the constant `1` acts as the identity, conjugates
act as inverses and products with a smooth factor compose the actions, so that smooth gauge
equivalence is an equivalence relation; a gauge transformation carries a configuration to at
most one configuration, and the relation only depends on the class of the function.  The
smooth maps to the circle act on the whole configuration space, each configuration having
exactly one image; they do not change the gauge equivalence class, and irreducibility is
invariant along their orbits.

On every closed three-manifold with a frame: the gauge transformations are the continuous maps
to the unit circle of class `L²_2`; if the manifold is connected, a configuration is irreducible
exactly when its spinor does not vanish almost everywhere, Lemma (I, 2.3) of the source; and for
the spinor bundle `S` of every spin-c structure, with its sections and spin-c connections, the
relation of the gauge action in the frame model is `s' = γ⁻¹ s`, `∇' = γ⁻¹ ∘ ∇ ∘ γ`.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

/-- A complex number of modulus one which fixes a nonzero spinor is `1`. -/
theorem eq_one_of_spinorSMul_eq (n : Fin 3 → ℝ) {z : ℂ} {ψ : ℍ[ℝ]} (hz : ‖z‖ = 1) (hψ : ψ ≠ 0)
    (h : spinorSMul n z ψ = ψ) : z = 1 := by
  unfold spinorSMul at h
  have h1 : ψ * (((z.re : ℍ[ℝ]) - z.im • imQ n) - 1) = 0 := by
    rw [mul_sub, h, mul_one, sub_self]
  have h2 : ((z.re : ℍ[ℝ]) - z.im • imQ n) - 1 = 0 := (mul_eq_zero.mp h1).resolve_left hψ
  have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h2
  have hre : z.re = 1 := by
    simp [imQ_re] at h3
    linarith
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h4 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h4
    nlinarith
  have him : z.im = 0 := by
    rw [hre] at hn
    nlinarith
  exact Complex.ext hre him

/-- Every complex number fixes the spinor `0`. -/
theorem spinorSMul_zero (n : Fin 3 → ℝ) (z : ℂ) : spinorSMul n z 0 = 0 := by
  simp [spinorSMul]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {γ γ' : M → ℂ}

/-- A gauge transformation exists only on a manifold of finite volume: a function of modulus one
is square integrable only then.  The source works on closed manifolds. -/
theorem IsGaugeTransformation.measure_univ_lt_top (h : IsGaugeTransformation he γ) :
    frameVolume e univ < ⊤ := by
  have h1 : MemLp (fun _ : M => (1 : ℝ)) 2 (frameVolume e) := by
    refine MemLp.ae_eq ?_ h.1.memLp.norm
    filter_upwards [h.2] with x hx
    exact hx
  rcases (memLp_const_iff (by norm_num) (by norm_num)).mp h1 with h2 | h2
  · exact absurd h2 one_ne_zero
  · exact h2

/-- Being a gauge transformation only depends on the function up to a null set. -/
theorem IsGaugeTransformation.congr_ae (h : IsGaugeTransformation he γ)
    (hγ : γ =ᵐ[frameVolume e] γ') : IsGaugeTransformation he γ' := by
  refine ⟨h.1.congr_ae hγ, ?_⟩
  filter_upwards [h.2, hγ] with x hx hx'
  rw [← hx', hx]

/-- The complex conjugate of a gauge transformation is a gauge transformation. -/
theorem IsGaugeTransformation.conj (h : IsGaugeTransformation he γ) :
    IsGaugeTransformation he fun x => (starRingEnd ℂ) (γ x) := by
  refine ⟨h.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ?_⟩
  filter_upwards [h.2] with x hx
  rw [RCLike.norm_conj, hx]

/-- The inverse of a gauge transformation is a gauge transformation. -/
theorem IsGaugeTransformation.inv (h : IsGaugeTransformation he γ) :
    IsGaugeTransformation he fun x => (γ x)⁻¹ := by
  refine h.conj.congr_ae ?_
  filter_upwards [h.2] with x hx
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
  simp

/-- A constant of modulus one times a gauge transformation is a gauge transformation. -/
theorem IsGaugeTransformation.const_mul (h : IsGaugeTransformation he γ) {z : ℂ}
    (hz : ‖z‖ = 1) : IsGaugeTransformation he fun x => z * γ x := by
  refine ⟨h.1.clm_comp (ContinuousLinearMap.mul ℝ ℂ z), ?_⟩
  filter_upwards [h.2] with x hx
  rw [norm_mul, hz, hx, one_mul]

/-- On a compact manifold, for a smooth nowhere vanishing field, a configuration whose spinor
vanishes almost nowhere is irreducible: a gauge transformation which fixes a nonzero spinor at a
point is `1` there. -/
theorem isIrreducible_of_ae_ne_zero [CompactSpace M] (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he)
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 ≠ 0) : IsIrreducible he u c := by
  refine ⟨inferInstance, hu, fun γ hcar => ?_⟩
  obtain ⟨hγ, -, dγ, -, hae⟩ := hcar
  filter_upwards [hγ.2, hc, hae] with x h1 h2 h3
  have h4 : (γ x)⁻¹ = 1 :=
    eq_one_of_spinorSMul_eq _ (by rw [norm_inv, h1, inv_one]) h2 h3.1.symm
  exact inv_eq_one.mp h4

/-- **The smooth gauge group of a closed three-manifold.**  On every compact Hausdorff
three-manifold without boundary and for every frame, every smooth map into the unit circle is a
gauge transformation of class `L²_2`: its classical derivatives along the frame are weak
derivatives, by the divergence theorem for the frame
(`Manifold.integral_frameDeriv_add_frameDivergence_smul`).  In particular the constants of
modulus one are gauge transformations, and the gauge group has its identity. -/
theorem isGaugeTransformation_of_contMDiff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (h1 : ∀ x, ‖γ x‖ = 1) :
    IsGaugeTransformation he γ :=
  ⟨memFrameL2Sobolev_of_contMDiff he 2 hγ, Filter.Eventually.of_forall h1⟩

/-- **The action of the source on its smooth gauge group.**  On a compact Hausdorff three-manifold
without boundary with a smooth frame and a smooth nowhere vanishing field `u`, a smooth map `γ` into
the unit circle carries the configuration `c = (ψ, a)` to `c' = (ψ', a')` exactly when almost
everywhere `ψ' = γ⁻¹ ψ` and `a' (e i) = a (e i) + 2 Im (γ⁻¹ (e i γ))` with the classical derivative
of `γ` and `γ⁻¹` the conjugate of `γ`: this is formula (I, 5) of the source,
`(γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, on the group `C^∞(M, U₁)`. -/
theorem gaugeCarries_iff_of_contMDiff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (h1 : ∀ x, ‖γ x‖ = 1) (c c' : Configuration he) :
    GaugeCarries he u γ c c' ↔
      ∀ᵐ x ∂frameVolume e,
        (c'.1 x).1.1 = spinorSMul (direction he u x) (starRingEnd ℂ (γ x)) (c.1 x).1.1 ∧
          ∀ i, (c'.1 x).1.2 i =
            (c.1 x).1.2 i + 2 * (starRingEnd ℂ (γ x) * frameDeriv e i γ x).im := by
  have hw : ∀ i, IsWeakFrameDeriv he i γ (frameDeriv e i γ) := fun i =>
    isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp))
  constructor
  · rintro ⟨-, -, dγ, hd, hae⟩
    have hW : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i γ x :=
      ae_all_iff.mpr fun i => (hd i).ae_eq (hw i)
    filter_upwards [hae, hW] with x hx hx'
    rw [← Complex.inv_eq_conj (h1 x)]
    exact ⟨hx.1, fun i => by rw [hx.2 i, hx' i]⟩
  · intro h
    refine ⟨isGaugeTransformation_of_contMDiff he hγ h1, hu, fun i => frameDeriv e i γ, hw, ?_⟩
    filter_upwards [h] with x hx
    rw [Complex.inv_eq_conj (h1 x)]
    exact hx

/-- On every compact Hausdorff three-manifold without boundary, for every frame and every smooth
nowhere vanishing vector field `u`, each constant of modulus one fixes every configuration whose
spinor vanishes almost everywhere: the weak derivatives of a constant vanish.  So the stabiliser of
such a configuration contains the circle of constant gauge transformations. -/
theorem gaugeCarries_const_of_ae_eq_zero [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    GaugeCarries he u (fun _ => z) c c := by
  refine ⟨isGaugeTransformation_of_contMDiff he contMDiff_const fun _ => hz, hu,
    fun _ _ => 0, fun i => ?_, ?_⟩
  · refine (isWeakFrameDeriv_frameDeriv he i (contMDiff_const (c := z))).congr (ae_eq_refl _)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [frameDeriv, mfderiv_const]
    rfl
  · filter_upwards [hc] with x hx
    exact ⟨by rw [hx, spinorSMul_zero], fun i => by simp⟩

/-- On every nonempty compact Hausdorff three-manifold without boundary, for every frame and
every vector field `u`, a configuration whose spinor vanishes almost everywhere is reducible: the
constant `-1` is a gauge transformation which fixes it, and it differs from `1` on a set of
positive volume.  With `SeibergWitten.isIrreducible_of_ae_ne_zero` this is the source's
criterion for the configurations whose spinor vanishes almost everywhere or almost nowhere. -/
theorem not_isIrreducible_of_ae_eq_zero_of_compactSpace [T2Space M] [CompactSpace M] [Nonempty M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (c : Configuration he)
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) : ¬ IsIrreducible he u c := by
  intro h
  have h1 := h.2.2 (fun _ => -1)
    (gaugeCarries_const_of_ae_eq_zero he u h.2.1 c hc (z := -1) (by simp))
  have := isOpenPosMeasure_frameVolume he
  have hne : (ae (frameVolume e)).NeBot :=
    ae_neBot.mpr fun h0 => (isOpen_univ.measure_pos (frameVolume e) univ_nonempty).ne'
      (by rw [h0]; rfl)
  have h2 := Filter.eventually_const.mp h1
  norm_num at h2

/-- On a manifold which is not compact no configuration is irreducible: the manifolds of the
source are closed, and compactness is part of the notion. -/
theorem not_isIrreducible_of_noncompactSpace [NoncompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    ¬ IsIrreducible he u c :=
  fun h => not_compactSpace_iff.mpr ‹NoncompactSpace M› h.1

/-- The default outside the source's domain: for a vector field with a zero, which is not the
field of a spin-c structure, no function carries any configuration to any other, and no
configuration is irreducible. -/
theorem not_gaugeCarries_of_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} {x : M} (hx : u x = 0) (γ : M → ℂ)
    (c c' : Configuration he) :
    ¬ GaugeCarries he u γ c c' ∧ ¬ IsIrreducible he u c :=
  ⟨fun h => h.2.1.2 x hx, fun h => h.2.1.2 x hx⟩

/-- The default outside the source's domain: for a vector field which is not smooth, which is
not the field of a spin-c structure, no function carries any configuration to any other, and no
configuration is irreducible. -/
theorem not_gaugeCarries_of_not_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ¬ ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (γ : M → ℂ)
    (c c' : Configuration he) :
    ¬ GaugeCarries he u γ c c' ∧ ¬ IsIrreducible he u c :=
  ⟨fun h => hu h.2.1.1, fun h => hu h.2.1.1⟩

/-- **The gauge group does not depend on the frame.**  On a compact Hausdorff three-manifold
without boundary the gauge transformations of class `L²_2` are the same for any two smooth
frames: the Sobolev class `L²_2` and the sets of volume zero do not depend on the frame, nor
therefore on the metric for which the frame is orthonormal. -/
theorem isGaugeTransformation_iff_of_frames [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (γ : M → ℂ) :
    IsGaugeTransformation he γ ↔ IsGaugeTransformation he' γ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.of_frames he he', (frameVolume_absolutelyContinuous_of_frames he he').ae_le h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.of_frames he' he, (frameVolume_absolutelyContinuous_of_frames he' he).ae_le h2⟩

/-- **Gauge equivalence and irreducibility do not depend on the orthonormal frame.**  Let `e`
and `e' i = ∑ j, A i j • e j` be smooth frames of a compact Hausdorff three-manifold without
boundary, with `A` a map into the rotation group `SO(3)`: the two frames are orthonormal for one
metric and define one orientation.  Let `u` be a smooth vector field without zeros.  Any two
configurations `c₁`, `c₂` of `e` have rotations `c₁'`, `c₂'`, configurations of `e'` whose
spinors are rotated by `A` (`SeibergWitten.rotQ`) and whose one-forms have the components
`∑ j, A i j (a j - β j)`, with `β` the difference of the two base gauge fields
(`SeibergWitten.frameRotationForm`).  A function `γ` carries `c₁` to `c₂` for the frame `e` if
and only if it carries `c₁'` to `c₂'` for the frame `e'`; so `c₁` and `c₂` are gauge equivalent
exactly when their rotations are, and `c₁` is irreducible exactly when its rotation is. -/
theorem exists_configuration_gaugeCarries_iff_of_frames_of_specialOrthogonalGroup [T2Space M]
    [CompactSpace M] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (c₁ c₂ : Configuration he) :
    ∃ c₁' c₂' : Configuration he',
      (∀ᵐ x ∂frameVolume e', (c₁'.1 x).1.1 = rotQ (A x) (c₁.1 x).1.1 ∧
        ∀ i, (c₁'.1 x).1.2 i
          = ∑ j, A x i j * ((c₁.1 x).1.2 j - frameRotationForm he e' u j x)) ∧
      (∀ᵐ x ∂frameVolume e', (c₂'.1 x).1.1 = rotQ (A x) (c₂.1 x).1.1 ∧
        ∀ i, (c₂'.1 x).1.2 i
          = ∑ j, A x i j * ((c₂.1 x).1.2 j - frameRotationForm he e' u j x)) ∧
      (∀ γ : M → ℂ, GaugeCarries he u γ c₁ c₂ ↔ GaugeCarries he' u γ c₁' c₂') ∧
      (GaugeEquivalent he u c₁ c₂ ↔ GaugeEquivalent he' u c₁' c₂') ∧
      (IsIrreducible he u c₁ ↔ IsIrreducible he' u c₁') := by
  obtain ⟨hM, hO, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  obtain ⟨c₁', h₁⟩ := exists_configuration_rotatedJet he he' hO hu hu0 c₁
  obtain ⟨c₂', h₂⟩ := exists_configuration_rotatedJet he he' hO hu hu0 c₂
  refine ⟨c₁', c₂', ?_, ?_, fun γ => gaugeCarries_iff_of_rotatedJet he he' hO hdet u γ h₁ h₂,
    gaugeEquivalent_iff_of_rotatedJet he he' hO hdet u h₁ h₂,
    isIrreducible_iff_of_rotatedJet he he' hO hdet u h₁⟩
  · filter_upwards [h₁] with x hx
    rw [hx, ← hM x]
    exact ⟨rfl, fun i => rfl⟩
  · filter_upwards [h₂] with x hx
    rw [hx, ← hM x]
    exact ⟨rfl, fun i => rfl⟩

end General

section Cube

variable (u : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)

/-! ### Gauge transformations of the flat cube -/

/-- The phases `exp (i k θ)` are gauge transformations of the flat cube. -/
theorem isGaugeTransformation_cubePhase (k : ℝ) :
    IsGaugeTransformation isLocalFrameOn_cubeFrame (cubePhase k) := by
  refine ⟨?_, ae_of_all _ (norm_cubePhase k)⟩
  have h := memFrameL2Sobolev_cubePhase 2 k 1
  simpa using h

/-- The constants of modulus one are gauge transformations of the flat cube. -/
theorem isGaugeTransformation_const {z : ℂ} (hz : ‖z‖ = 1) :
    IsGaugeTransformation isLocalFrameOn_cubeFrame fun _ => z :=
  ⟨memFrameL2Sobolev_cubeFrame_const 2 z, ae_of_all _ fun _ => hz⟩

/-- A constant which is not of modulus one is not a gauge transformation. -/
theorem not_isGaugeTransformation_const {z : ℂ} (hz : ‖z‖ ≠ 1) :
    ¬ IsGaugeTransformation isLocalFrameOn_cubeFrame fun _ => z := by
  intro h
  have : (ae (frameVolume cubeFrame)).NeBot := ae_neBot.mpr frameVolume_cubeFrame_ne_zero
  exact hz (Filter.eventually_const.mp h.2)

/-- The constant `2` is not a gauge transformation. -/
theorem not_isGaugeTransformation_two :
    ¬ IsGaugeTransformation isLocalFrameOn_cubeFrame fun _ => (2 : ℂ) :=
  not_isGaugeTransformation_const (by norm_num)

/-- The constant `0` is not a gauge transformation. -/
theorem not_isGaugeTransformation_zero :
    ¬ IsGaugeTransformation isLocalFrameOn_cubeFrame fun _ => (0 : ℂ) :=
  not_isGaugeTransformation_const (by norm_num)

/-- Flat space has infinite volume, so it has no gauge transformation at all. -/
theorem not_isGaugeTransformation_stdFrame (γ : (Fin 3 → ℝ) → ℂ) :
    ¬ IsGaugeTransformation isLocalFrameOn_stdFrame γ := by
  intro h
  have h1 := h.measure_univ_lt_top
  have h2 : frameVolume stdFrame = (volume : Measure (Fin 3 → ℝ)) := by
    unfold stdFrame
    rw [frameVolume_diagFrame]
    simp
  rw [h2, measure_univ_of_isAddLeftInvariant] at h1
  exact lt_irrefl _ h1

/-- The regularity asked of a gauge transformation is no more than `L²_2`: the function
`exp (i s ^ (5 / 2))` of the distance `s` to a face of the flat cube is a gauge transformation,
and it is not of Sobolev class `L²_3`. -/
theorem isGaugeTransformation_cubeTwist :
    IsGaugeTransformation isLocalFrameOn_cubeFrame (cubeTwist (5 / 2)) ∧
      ¬ MemFrameL2Sobolev isLocalFrameOn_cubeFrame 3 (cubeTwist (5 / 2)) :=
  ⟨⟨memFrameL2Sobolev_two_cubeTwist (by norm_num), ae_of_all _ (norm_cubeTwist _)⟩,
    not_memFrameL2Sobolev_three_cubeTwist⟩

/-- The regularity asked of a gauge transformation is no less than `L²_2`: the function
`exp (i s ^ (3 / 2))` of the distance `s` to a face of the flat cube is of Sobolev class `L²_1`
and has modulus one everywhere, and it is not a gauge transformation. -/
theorem not_isGaugeTransformation_cubeTwist :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame 1 (cubeTwist (3 / 2)) ∧
      (∀ x, ‖cubeTwist (3 / 2) x‖ = 1) ∧
      ¬ IsGaugeTransformation isLocalFrameOn_cubeFrame (cubeTwist (3 / 2)) :=
  ⟨memFrameL2Sobolev_one_cubeTwist (by norm_num), norm_cubeTwist _,
    fun h => not_memFrameL2Sobolev_two_cubeTwist h.1⟩

/-! ### The action on configurations -/

/-- For a smooth nowhere vanishing field the constant `1` carries every configuration to itself. -/
theorem gaugeCarries_one
    (hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) ∧ ∀ x, u x ≠ 0)
    (c : Configuration isLocalFrameOn_cubeFrame) :
    GaugeCarries isLocalFrameOn_cubeFrame u (fun _ => 1) c c :=
  ⟨isGaugeTransformation_const (by simp), hu, fun _ _ => 0,
    fun i => isWeakFrameDeriv_cubeFrame_const 1 i,
    ae_of_all _ fun x => ⟨by rw [inv_one, spinorSMul_one], fun i => by simp⟩⟩

/-- Only gauge transformations carry configurations: the constant `2` satisfies the formula of
the action from the zero configuration to itself, and it does not carry the zero configuration
to itself, not being of modulus one. -/
theorem not_gaugeCarries_two_zero :
    IsGaugeImage isLocalFrameOn_cubeFrame u (fun _ => 2) 0 0 ∧
      ¬ GaugeCarries isLocalFrameOn_cubeFrame u (fun _ => 2) 0 0 := by
  refine ⟨⟨fun _ _ => 0, fun i => isWeakFrameDeriv_cubeFrame_const 2 i, ?_⟩,
    fun h => not_isGaugeTransformation_two h.1⟩
  filter_upwards [zero_configuration_ae isLocalFrameOn_cubeFrame] with x h0
  rw [h0]
  exact ⟨by simp [spinorSMul_zero], fun i => by simp⟩

/-- The action of the phase `exp (i k θ)` on the flat cube, for a smooth nowhere vanishing field: it
carries `(ψ, a)` to `(ψ', a')` exactly when `ψ' = exp (-i k θ) ψ` and `a' = a + 2 k dθ` almost
everywhere, where `dθ` has the components `1, 0, 0` in the frame.  This is
`(γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` for `γ = exp (i k θ)`. -/
theorem gaugeCarries_cubePhase_iff
    (hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) ∧ ∀ x, u x ≠ 0)
    (k : ℝ)
    (c c' : Configuration isLocalFrameOn_cubeFrame) :
    GaugeCarries isLocalFrameOn_cubeFrame u (cubePhase k) c c' ↔
      ∀ᵐ x ∂frameVolume cubeFrame,
        (c'.1 x).1.1 = spinorSMul (direction isLocalFrameOn_cubeFrame u x) (cubePhase (-k) x)
          (c.1 x).1.1 ∧
        ∀ i, (c'.1 x).1.2 i = (c.1 x).1.2 i + if i = 0 then 2 * k else 0 := by
  have hw : ∀ i, IsWeakFrameDeriv isLocalFrameOn_cubeFrame i (cubePhase k)
      (frameDeriv cubeFrame i (cubePhase k)) := fun i =>
    isWeakFrameDeriv_cubeFrame ((contDiff_cubePhase k).of_le (by simp)) i
  constructor
  · rintro ⟨-, -, dγ, hd, hae⟩
    have hdu : ∀ᵐ x ∂frameVolume cubeFrame, ∀ i,
        dγ i x = frameDeriv cubeFrame i (cubePhase k) x :=
      ae_all_iff.mpr fun i => (hd i).ae_eq (hw i)
    filter_upwards [hae, hdu] with x hx hx'
    refine ⟨by rw [hx.1, cubePhase_inv], fun i => ?_⟩
    rw [hx.2 i, hx' i, im_inv_mul_frameDeriv_cubePhase]
    split_ifs <;> ring
  · intro h
    refine ⟨isGaugeTransformation_cubePhase k, hu,
      fun i => frameDeriv cubeFrame i (cubePhase k), hw, ?_⟩
    filter_upwards [h] with x hx
    refine ⟨by rw [hx.1, cubePhase_inv], fun i => ?_⟩
    rw [hx.2 i, im_inv_mul_frameDeriv_cubePhase]
    split_ifs <;> ring

/-- The constant `1` carries a configuration only to itself. -/
theorem gaugeCarries_one_iff
    (hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) ∧ ∀ x, u x ≠ 0)
    (c c' : Configuration isLocalFrameOn_cubeFrame) :
    GaugeCarries isLocalFrameOn_cubeFrame u (fun _ => 1) c c' ↔
      ∀ᵐ x ∂frameVolume cubeFrame, (c'.1 x).1 = (c.1 x).1 := by
  have h1 : (fun _ : Fin 3 → ℝ => (1 : ℂ)) = cubePhase 0 := by
    funext x
    rw [cubePhase_zero]
  rw [h1, gaugeCarries_cubePhase_iff u hu]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with x hx
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [hx.1, neg_zero, cubePhase_zero, spinorSMul_one]
    · rw [hx.2 i]
      simp
  · filter_upwards [h] with x hx
    rw [hx]
    exact ⟨by rw [neg_zero, cubePhase_zero, spinorSMul_one], fun i => by simp⟩

/-- The phase `exp (i k θ)` carries the zero configuration, the trivial gauge field without
spinor, to the constant configuration with the one-form `2 k dθ`. -/
theorem gaugeCarries_cubePhase_zero
    (hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) ∧ ∀ x, u x ≠ 0)
    (k : ℝ) :
    GaugeCarries isLocalFrameOn_cubeFrame u (cubePhase k) 0
      (cubeConfiguration 0 fun i => if i = 0 then 2 * k else 0) := by
  rw [gaugeCarries_cubePhase_iff u hu]
  filter_upwards [zero_configuration_ae isLocalFrameOn_cubeFrame,
    cubeConfiguration_ae 0 fun i => if i = 0 then 2 * k else 0] with x h0 h1
  rw [h0, h1]
  exact ⟨by simp [spinorSMul_zero], fun i => by simp⟩

/-- A configuration to which the phase `exp (i k θ)` carries the zero configuration has the
one-form `2 k dθ`: its component along the first frame field is `2 k`, not `k`. -/
theorem component_eq_of_gaugeCarries_cubePhase_zero (k : ℝ)
    (c' : Configuration isLocalFrameOn_cubeFrame)
    (h : GaugeCarries isLocalFrameOn_cubeFrame u (cubePhase k) 0 c') :
    ∀ᵐ x ∂frameVolume cubeFrame, (c'.1 x).1.2 0 = 2 * k := by
  have h' := (gaugeCarries_cubePhase_iff u h.2.1 k 0 c').mp h
  filter_upwards [h', zero_configuration_ae isLocalFrameOn_cubeFrame] with x hx h0
  rw [hx.2 0, h0]
  simp

/-- A phase which is not constant does not fix the zero configuration. -/
theorem not_gaugeCarries_cubePhase_zero_zero {k : ℝ} (hk : k ≠ 0) :
    ¬ GaugeCarries isLocalFrameOn_cubeFrame u (cubePhase k) 0 0 := by
  intro h
  have h1 := component_eq_of_gaugeCarries_cubePhase_zero u k 0 h
  have : (ae (frameVolume cubeFrame)).NeBot := ae_neBot.mpr frameVolume_cubeFrame_ne_zero
  have h2 : ∀ᵐ x ∂frameVolume cubeFrame, (0 : ℝ) = 2 * k := by
    filter_upwards [h1, zero_configuration_ae isLocalFrameOn_cubeFrame] with x hx h0
    rw [← hx, h0]
    rfl
  have h3 := Filter.eventually_const.mp h2
  exact hk (by linarith)

/-- For a smooth nowhere vanishing field every configuration of the flat cube is gauge equivalent to
itself. -/
theorem gaugeEquivalent_refl
    (hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) ∧ ∀ x, u x ≠ 0)
    (c : Configuration isLocalFrameOn_cubeFrame) :
    GaugeEquivalent isLocalFrameOn_cubeFrame u c c :=
  ⟨fun _ => 1, gaugeCarries_one u hu c⟩

/-- The zero configuration is gauge equivalent to the constant configuration with the one-form
`2 k dθ`. -/
theorem gaugeEquivalent_zero_cubeConfiguration
    (hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) ∧ ∀ x, u x ≠ 0)
    (k : ℝ) :
    GaugeEquivalent isLocalFrameOn_cubeFrame u 0
      (cubeConfiguration 0 fun i => if i = 0 then 2 * k else 0) :=
  ⟨cubePhase k, gaugeCarries_cubePhase_zero u hu k⟩

/-- The set of monopoles is invariant under the action of the gauge group, Lemma (I, 2.5) of the
source, for the phases of the flat cube: if `exp (i k θ)` carries the configuration `c` to `c'`,
then `c` is a monopole exactly when `c'` is, for every perturbation. -/
theorem GaugeCarries.isMonopole_iff_cubePhase {k : ℝ}
    {c c' : Configuration isLocalFrameOn_cubeFrame}
    (h : GaugeCarries isLocalFrameOn_cubeFrame (cubeFrame 2) (cubePhase k) c c')
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η c ↔
      IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η c' := by
  refine isMonopole_cubePhase_iff η k c c' ?_
  filter_upwards [(gaugeCarries_cubePhase_iff (cubeFrame 2) h.2.1 k c c').mp h] with x hx
  rw [direction_frame isLocalFrameOn_cubeFrame 2 x] at hx
  exact hx

/-! ### Irreducible configurations -/

/-- The flat cube is not compact, so none of its configurations is irreducible: not even the
constant configuration with spinor `1` and trivial gauge field, although every gauge
transformation which fixes it is `1` almost everywhere. -/
theorem not_isIrreducible_cubeConfiguration_one :
    ¬ IsIrreducible isLocalFrameOn_cubeFrame u (cubeConfiguration 1 0) ∧
      ∀ γ : (Fin 3 → ℝ) → ℂ,
        GaugeCarries isLocalFrameOn_cubeFrame u γ (cubeConfiguration 1 0) (cubeConfiguration 1 0) →
        ∀ᵐ x ∂frameVolume cubeFrame, γ x = 1 := by
  refine ⟨not_isIrreducible_of_noncompactSpace _ u _, fun γ hcar => ?_⟩
  obtain ⟨hγ, -, dγ, -, hae⟩ := hcar
  filter_upwards [hγ.2, cubeConfiguration_ae 1 0, hae] with x h1 h2 h3
  have h5 := h3.1
  rw [h2] at h5
  have h4 : (γ x)⁻¹ = 1 :=
    eq_one_of_spinorSMul_eq (direction isLocalFrameOn_cubeFrame u x)
      (by rw [norm_inv, h1, inv_one]) (one_ne_zero (α := ℍ[ℝ])) h5.symm
  exact inv_eq_one.mp h4

/-- Flat space is not compact, so none of its configurations is irreducible.  Without
compactness in the notion every configuration of flat space, the zero configuration included,
would be irreducible, for want of a gauge transformation
(`SeibergWitten.not_isGaugeTransformation_stdFrame`). -/
theorem not_isIrreducible_stdFrame (c : Configuration isLocalFrameOn_stdFrame) :
    ¬ IsIrreducible isLocalFrameOn_stdFrame u c :=
  not_isIrreducible_of_noncompactSpace _ u c

end Cube

section Torus

open Manifold.FlatTorus
open scoped Real

/-- Gauge transformations on a closed manifold: the characters of the flat three-torus are gauge
transformations of class `L²_2`. -/
theorem isGaugeTransformation_torusPhase
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (n : Fin 3 → ℤ) : IsGaugeTransformation he (torusPhase n) :=
  ⟨memFrameL2Sobolev_torusFrame 2 ((contDiff_torusPhase n).of_le (WithTop.coe_le_coe.2 le_top)),
    ae_of_all _ (norm_torusPhase n)⟩

/-- On the flat three-torus, for a smooth nowhere vanishing field, the constant `1` carries every
configuration to itself. -/
theorem gaugeCarries_one_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0)
    (c : Configuration he) :
    GaugeCarries he u (fun _ => 1) c c := by
  refine ⟨⟨memFrameL2Sobolev_torusFrame 2 contDiff_const, ae_of_all _ fun _ => by simp⟩, hu,
    fun _ _ => 0, fun i => ?_, ae_of_all _ fun q => ⟨?_, fun i => ?_⟩⟩
  · refine (isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus 3 => (1 : ℂ))
      contDiff_const i).congr (ae_eq_refl _) (ae_of_all _ fun q => ?_)
    exact frameDeriv_torusFrame_const i (1 : ℂ) q
  · simp [spinorSMul]
  · simp

/-- **The gauge action on flat gauge fields of the torus.**  For a smooth nowhere vanishing field
the character of the flat three-torus with frequency `n` carries the reducible configuration with
constant one-form `a₀` to the one with constant one-form `a₀ + 4 π n`: the gauge field changes by
`2 γ⁻¹ dγ`. -/
theorem gaugeCarries_torusPhase_reducible
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0)
    (n : Fin 3 → ℤ)
    {a₀ : Fin 3 → ℝ} {c c' : Configuration he}
    (hc : ∀ᵐ q ∂haar 3, (c.1 q).1 = (0, a₀))
    (hc' : ∀ᵐ q ∂haar 3, (c'.1 q).1 = (0, fun j => a₀ j + 4 * π * n j)) :
    GaugeCarries he u (torusPhase n) c c' := by
  refine ⟨isGaugeTransformation_torusPhase he n, hu,
    fun i => frameDeriv torusFrame i (torusPhase n), fun i =>
    isWeakFrameDeriv_torusFrame ((contDiff_torusPhase n).of_le (by simp)) i, ?_⟩
  rw [ae_frameVolume_torusFrame]
  filter_upwards [hc, hc'] with q hq hq'
  rw [hq, hq']
  refine ⟨(spinorSMul_zero _ _).symm, fun i => ?_⟩
  have hne : torusPhase n q ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_torusPhase]
    exact one_ne_zero
  have h1 : (torusPhase n q)⁻¹ * frameDeriv torusFrame i (torusPhase n) q =
      ((2 * π * n i : ℝ) : ℂ) * Complex.I := by
    rw [frameDeriv_torusPhase]
    push_cast
    field_simp
  rw [h1]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero]
  ring

/-- **Gauge classes of flat gauge fields on a closed manifold.**  On the flat three-torus with
a smooth nowhere vanishing field two reducible configurations with constant one-forms `a₀` and `a₀'`
are gauge equivalent exactly when `a₀' - a₀` lies in `4 π ℤ³`: a gauge transformation `γ`
changes the gauge field by `2 γ⁻¹ dγ`, and the closed form `γ⁻¹ dγ / i` has periods in
`2 π ℤ`.  So the flat gauge fields modulo gauge form a three-torus. -/
theorem exists_gaugeCarries_torusFrame_reducible_iff
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0)
    {a₀ a₀' : Fin 3 → ℝ}
    {c c' : Configuration he}
    (hc : ∀ᵐ q ∂haar 3, (c.1 q).1 = (0, a₀)) (hc' : ∀ᵐ q ∂haar 3, (c'.1 q).1 = (0, a₀')) :
    (∃ γ : FlatTorus 3 → ℂ, GaugeCarries he u γ c c') ↔
      ∀ j, ∃ m : ℤ, a₀' j - a₀ j = 4 * π * m := by
  constructor
  · rintro ⟨γ, hcar⟩ j
    have h1 := gaugeCarries_one_torusFrame u hu c'
    refine exists_int_of_isGaugeImage_torusFrame (j := j) h1.1 hcar.1 h1.2.2 hcar.2.2 ?_
    filter_upwards [hc, hc'] with q hq hq'
    rw [hq, hq']
  · intro h
    choose m hm using h
    refine ⟨torusPhase m, gaugeCarries_torusPhase_reducible u hu m hc ?_⟩
    filter_upwards [hc'] with q hq
    rw [hq]
    refine Prod.ext rfl (funext fun j => ?_)
    change a₀' j = a₀ j + 4 * π * m j
    linarith [hm j]

/-- **Irreducible configurations of a closed connected manifold.**  On the flat three-torus with a
smooth nowhere vanishing field a configuration is irreducible exactly when its spinor does not
vanish almost everywhere: a gauge transformation fixing the gauge field is constant, and a constant
fixing a spinor which is not zero is `1`; the constants fix the configurations with zero spinor. -/
theorem isIrreducible_torusFrame_iff
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0)
    (c : Configuration he) :
    IsIrreducible he u c ↔ ¬ ∀ᵐ q ∂haar 3, (c.1 q).1.1 = 0 := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  constructor
  · intro hirr h0
    have hγ : IsGaugeTransformation he fun _ => (-1 : ℂ) :=
      ⟨memFrameL2Sobolev_torusFrame 2 contDiff_const, ae_of_all _ fun _ => by simp⟩
    have hcar : GaugeCarries he u (fun _ => (-1 : ℂ)) c c := by
      refine ⟨hγ, hu, fun _ _ => 0, fun i => ?_, ?_⟩
      · refine (isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus 3 => (-1 : ℂ))
          contDiff_const i).congr (ae_eq_refl _) (ae_of_all _ fun q => ?_)
        exact frameDeriv_torusFrame_const i (-1 : ℂ) q
      · rw [ae_frameVolume_torusFrame]
        filter_upwards [h0] with q hq
        refine ⟨?_, fun i => by simp⟩
        rw [hq, spinorSMul_zero]
    have h1 := hirr.2.2 _ hcar
    rw [ae_frameVolume_torusFrame] at h1
    obtain ⟨q, hq⟩ := h1.exists
    norm_num at hq
  · refine fun hnz => ⟨inferInstance, hu, fun γ hcar => ?_⟩
    obtain ⟨hγ, -, dγ, hd, hae⟩ := hcar
    have hn := hγ.2
    rw [ae_frameVolume_torusFrame] at hae hn ⊢
    have h0 : ∀ᵐ q ∂haar 3, ∀ i, ((γ q)⁻¹ * dγ i q).im = 0 := by
      filter_upwards [hae] with q hq i
      have h1 := hq.2 i
      linarith
    obtain ⟨z, hz, hconst⟩ := exists_ae_eq_const_of_im_inv_mul_eq_zero hγ.1.of_succ hn hd h0
    obtain ⟨q, hq0, hqz, hq⟩ :=
      ((Filter.not_eventually.mp hnz).and_eventually (hconst.and hae)).exists
    have hq' : γ q = z := hqz
    have hz1 : z⁻¹ = 1 := by
      refine eq_one_of_spinorSMul_eq (direction he u q)
        (by rw [norm_inv, hz, inv_one]) hq0 ?_
      rw [← hq']
      exact hq.1.symm
    filter_upwards [hconst] with x hx
    rw [hx]
    exact inv_eq_one.mp hz1

/-- An irreducible and a reducible configuration of the source's kind: on the flat three-torus
with the spin-c structure of a coordinate field, the configuration with constant spinor `1` and
gauge field `A₀` is irreducible, and the configuration `(0, A₀)` is not. -/
theorem isIrreducible_torusConstJet_one_and_not_isIrreducible_torusConstJet_zero
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (j : Fin 3) :
    IsIrreducible he (torusFrame j) (torusConstJet ((1 : ℍ[ℝ]), (0 : Fin 3 → ℝ))) ∧
      ¬ IsIrreducible he (torusFrame j) (torusConstJet ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ))) := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  have h1 := torusConstJet_ae (d := 3) (((1 : ℍ[ℝ]), (0 : Fin 3 → ℝ)))
  have h0 := torusConstJet_ae (d := 3) (((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ)))
  rw [ae_frameVolume_torusFrame] at h1 h0
  rw [isIrreducible_torusFrame_iff _ ⟨contMDiff_torusFrame j, torusFrame_ne_zero j⟩,
    isIrreducible_torusFrame_iff _ ⟨contMDiff_torusFrame j, torusFrame_ne_zero j⟩, not_not]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, hq, hq1⟩ := (h.and h1).exists
    rw [hq1] at hq
    exact one_ne_zero hq
  · filter_upwards [h0] with q hq
    rw [hq]

/-- **Maps to the circle of class `C²` are gauge transformations.**  On the flat three-torus, a
closed manifold, every function of class `C²` with values of modulus one is a gauge
transformation of class `L²_2`. -/
theorem isGaugeTransformation_torusFrame_of_contMDiff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {γ : FlatTorus 3 → ℂ} (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) 2 γ) (h1 : ∀ q, ‖γ q‖ = 1) :
    IsGaugeTransformation he γ :=
  ⟨memFrameL2Sobolev_torusFrame 2 ((contMDiff_iff_contDiff_comp_proj γ).1 hγ), ae_of_all _ h1⟩

/-- **The gauge group of the flat three-torus in Fourier coefficients.**  A function
`γ : ℝ³ / ℤ³ → ℂ` is a gauge transformation of class `L²_2` if and only if it is square
integrable, the family `|n|⁴ |γ̂ n|²` of its Fourier coefficients is summable over `n ∈ ℤ³`, and
its values have modulus one almost everywhere: the classical description of the maps of class
`L²_2` from the torus to the circle by Fourier series. -/
theorem isGaugeTransformation_torusFrame_iff_summable
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (γ : FlatTorus 3 → ℂ) :
    IsGaugeTransformation he γ ↔
      (MemLp γ 2 (haar 3) ∧ Summable fun n : Fin 3 → ℤ =>
        (∑ j, (n j : ℝ) ^ 2) ^ 2 * ‖UnitAddTorus.mFourierCoeff γ n‖ ^ 2) ∧
      ∀ᵐ q ∂haar 3, ‖γ q‖ = 1 := by
  unfold IsGaugeTransformation
  rw [FlatTorus.memFrameL2Sobolev_torusFrame_iff_summable 2, frameVolume_torusFrame_eq_haar]

/-- **A map to the circle with a jump is not a gauge transformation.**  On the flat three-torus
let `t ∈ [0, 1)` be the representative of the first coordinate.  The function `exp (π i t)` has
modulus one everywhere and is square integrable, but it jumps from `-1` to `1` across the
two-torus `t = 0`: it is not of class `L²_1`, let alone `L²_2`, and so it is not a gauge
transformation. -/
theorem not_isGaugeTransformation_torusFrame_jump
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    (∀ q : FlatTorus 3, ‖Complex.exp (π * Complex.I * (lift q 0 : ℝ))‖ = 1) ∧
      MemLp (fun q : FlatTorus 3 => Complex.exp (π * Complex.I * (lift q 0 : ℝ))) 2 (haar 3) ∧
      ¬ IsGaugeTransformation he fun q : FlatTorus 3 =>
        Complex.exp (π * Complex.I * (lift q 0 : ℝ)) :=
  ⟨norm_exp_pi_I_lift 0, memLp_exp_pi_I_lift 0,
    fun h => not_memFrameL2Sobolev_succ_exp_pi_I_lift 0 1 h.1⟩

/-- **The gauge group of a closed manifold.**  On the flat three-torus the gauge transformations
of class `L²_2` form a group under pointwise multiplication: the constant `1` is one, and so are
the product of two of them and the inverse of one.  The product needs the embedding of `L²_1`
in `L⁴`, which holds in dimension three. -/
theorem isGaugeTransformation_torusFrame_group
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    IsGaugeTransformation he (fun _ => 1) ∧
      (∀ γ δ : FlatTorus 3 → ℂ, IsGaugeTransformation he γ → IsGaugeTransformation he δ →
        IsGaugeTransformation he fun q => γ q * δ q) ∧
      ∀ γ : FlatTorus 3 → ℂ, IsGaugeTransformation he γ →
        IsGaugeTransformation he fun q => (γ q)⁻¹ :=
  ⟨⟨memFrameL2Sobolev_torusFrame 2 contDiff_const, ae_of_all _ fun _ => by simp⟩,
    fun _ _ hγ hδ => hγ.mul_torusFrame hδ, fun _ hγ => hγ.inv⟩

/-- **The gauge group acts on configurations.**  On the flat three-torus with the spin-c
structure of a smooth nowhere vanishing vector field `u`: if `γ` carries `c` to `c'` and `δ` carries
`c'` to `c''`, then the product `γ δ` carries `c` to `c''`, and the inverse of `γ` carries `c'`
back to `c`.  With `gaugeCarries_one_torusFrame` these are the laws of a group action. -/
theorem gaugeCarries_torusFrame_mul_and_inv
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    {γ δ : FlatTorus 3 → ℂ} {c c' c'' : Configuration he}
    (h : GaugeCarries he u γ c c') (h' : GaugeCarries he u δ c' c'') :
    GaugeCarries he u (fun q => γ q * δ q) c c'' ∧ GaugeCarries he u (fun q => (γ q)⁻¹) c' c :=
  ⟨⟨h.1.mul_torusFrame h'.1, h.2.1,
      IsGaugeImage.trans_torusFrame h.2.1.2 h.1 h'.1 h.2.2 h'.2.2⟩,
    ⟨h.1.inv, h.2.1, IsGaugeImage.symm_torusFrame h.2.1.2 h.1 h.2.2⟩⟩

/-- **The gauge field changes by `2 γ⁻¹ dγ`.**  On the flat three-torus, if `γ` carries the
configuration `c = (ψ, A₀ + i a)` to `c' = (ψ', A₀ + i a')` and `dγ i` is a weak derivative of
`γ` along the `i`-th coordinate field, then almost everywhere `i (a' i - a i) = 2 γ⁻¹ dγ i`:
the difference of the gauge fields is all of `2 γ⁻¹ dγ`, as in formula (I, 5) of the source,
because the real part of `γ⁻¹ dγ` vanishes for a function of modulus one. -/
theorem GaugeCarries.ofReal_sub_mul_I_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q} {γ : FlatTorus 3 → ℂ}
    {c c' : Configuration he} (h : GaugeCarries he u γ c c') {dγ : Fin 3 → FlatTorus 3 → ℂ}
    (hd : ∀ i, IsWeakFrameDeriv he i γ (dγ i)) :
    ∀ᵐ q ∂haar 3, ∀ i,
      (((c'.1 q).1.2 i - (c.1 q).1.2 i : ℝ) : ℂ) * Complex.I = 2 * ((γ q)⁻¹ * dγ i q) := by
  obtain ⟨⟨hγS, hγ1⟩, -, dγ', hd', hae⟩ := h
  rw [ae_frameVolume_torusFrame] at hae hγ1
  have hγb : ∀ᵐ q ∂haar 3, ‖γ q‖ ≤ 1 := hγ1.mono fun q h => h.le
  have hcb : ∀ᵐ q ∂haar 3, ‖starRingEnd ℂ (γ q)‖ ≤ 1 := hγb.mono fun q h => by
    rwa [RCLike.norm_conj]
  obtain ⟨hγ2, gγ, gγ₂, hgγ⟩ := memFrameL2Sobolev_two_torusFrame_iff.1 hγS
  have key : ∀ i, ∀ᵐ q ∂haar 3, ((γ q)⁻¹ * dγ i q).re = 0 := by
    intro i
    have hdγ2 : MemLp (dγ i) 2 (haar 3) := by
      have hae' := (hgγ i).1.ae_eq (hd i)
      rw [frameVolume_torusFrame_eq_haar] at hae'
      exact (hgγ i).2.1.ae_eq hae'
    have hW := isWeakFrameDeriv_mul hγ2 hγ2.star hdγ2 hdγ2.star (hd i)
      ((hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      (memLp_mul_of_norm_le_one hγ2.1 hγb hγ2.star)
      ((memLp_two_mul_of_norm_le_one_right hdγ2 hγ2.star.1 hcb).add
        (memLp_mul_of_norm_le_one hγ2.1 hγb hdγ2.star))
    have hW0 : IsWeakFrameDeriv he i (fun q => γ q * starRingEnd ℂ (γ q)) fun _ => 0 := by
      refine (isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus 3 => (1 : ℂ))
        contDiff_const i).congr ?_ (ae_of_all _ fun q => frameDeriv_torusFrame_const i (1 : ℂ) q)
      rw [Filter.EventuallyEq, ae_frameVolume_torusFrame]
      filter_upwards [hγ1] with q hq
      rw [Complex.mul_conj', hq]
      norm_num
    have h0 := hW.ae_eq hW0
    rw [Filter.EventuallyEq, ae_frameVolume_torusFrame] at h0
    filter_upwards [h0, hγ1] with q hq hq1
    rw [Complex.inv_eq_conj hq1]
    have h2 := congrArg Complex.re hq
    simp only [Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.zero_re] at h2 ⊢
    linarith
  have hdd : ∀ᵐ q ∂haar 3, ∀ i, dγ' i q = dγ i q := by
    rw [ae_all_iff]
    intro i
    have h1 := (hd' i).ae_eq (hd i)
    rwa [Filter.EventuallyEq, ae_frameVolume_torusFrame] at h1
  filter_upwards [hae, hdd, ae_all_iff.mpr key] with q hq hdq hre i
  rw [hq.2 i, hdq i]
  apply Complex.ext
  · simp [hre i]
  · simp

/-- The default outside the source's domain: the laws of the action need a field which does
not vanish, and for a field with a zero nothing is carried.  On the flat three-torus with the
zero field no function carries any configuration to any other, and no configuration is
irreducible.  The formula of the action alone
would not be an action there: the direction of the zero field is `0` by convention and the
complex multiple `γ⁻¹ ψ` is `Re (γ⁻¹) ψ`, so that by the formula the constant `i` takes the
configuration with constant spinor `1` to the one with spinor `0`, which it fixes, while the
product `i · i = -1` does not take the first one to the second. -/
theorem not_gaugeCarries_torusFrame_of_zero
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ} :
    (∀ (γ : FlatTorus 3 → ℂ) (c c' : Configuration he),
        ¬ GaugeCarries he (fun _ => 0) γ c c' ∧ ¬ IsIrreducible he (fun _ => 0) c) ∧
      ∃ c c' : Configuration he,
        IsGaugeImage he (fun _ => 0) (fun _ => Complex.I) c c' ∧
          IsGaugeImage he (fun _ => 0) (fun _ => Complex.I) c' c' ∧
          ¬ IsGaugeImage he (fun _ => 0) (fun _ => Complex.I * Complex.I) c c' := by
  refine ⟨fun γ c c' => ⟨fun h => h.2.1.2 0 rfl, fun h => h.2.1.2 0 rfl⟩, ?_⟩
  have hne : (ae (frameVolume (torusFrame (d := 3)))).NeBot :=
    ae_neBot.mpr frameVolume_torusFrame_ne_zero
  have hd : ∀ q : FlatTorus 3, direction he (fun _ => 0) q = 0 := by
    intro q
    funext i
    simp [direction]
  have hw : ∀ (z : ℂ) (i : Fin 3), IsWeakFrameDeriv he i (fun _ : FlatTorus 3 => z)
      fun _ => 0 := fun z i =>
    (isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus 3 => z) contDiff_const i).congr
      (ae_eq_refl _) (ae_of_all _ fun q => frameDeriv_torusFrame_const i z q)
  have hs : ∀ (z : ℂ) (ψ : ℍ[ℝ]), spinorSMul 0 z ψ = z.re • ψ := by
    intro z ψ
    have h : imQ 0 = 0 := by ext <;> simp [imQ]
    rw [spinorSMul, h, smul_zero, sub_zero, Quaternion.mul_coe_eq_smul]
  have h1 := torusConstJet_ae (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  have h0 := torusConstJet_ae (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  refine ⟨torusConstJet (1, 0), torusConstJet (0, 0), ⟨fun _ _ => 0, hw _, ?_⟩,
    ⟨fun _ _ => 0, hw _, ?_⟩, ?_⟩
  · filter_upwards [h1, h0] with q hq1 hq0
    rw [hq1, hq0, hd, hs]
    exact ⟨by simp, fun i => by simp⟩
  · filter_upwards [h0] with q hq0
    rw [hq0, hd, hs]
    exact ⟨by simp, fun i => by simp⟩
  · rintro ⟨dγ, -, hae⟩
    obtain ⟨q, hq, hq1, hq0⟩ := (hae.and (h1.and h0)).exists
    have h2 := hq.1
    rw [hq1, hq0, hd, hs] at h2
    have h3 := congrArg (fun w : ℍ[ℝ] => w.re) h2
    simp at h3

/-- The default outside the source's domain, for a field which is not smooth.  The field `u` of
the flat three-torus equal to `2 e 0` at the point `0` and to `e 0` elsewhere is nowhere zero
and not smooth, so it is not the field of a spin-c structure: the constant `1` satisfies the
formula of the action from every configuration to itself, and it carries no configuration to
itself; no configuration is irreducible. -/
theorem not_gaugeCarries_torusFrame_of_step
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : u 0 = (2 : ℝ) • torusFrame 0 0) (hu' : ∀ q, q ≠ 0 → u q = torusFrame 0 q)
    (c : Configuration he) :
    (∀ q, u q ≠ 0) ∧
      ¬ ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧
      IsGaugeImage he u (fun _ => 1) c c ∧ ¬ GaugeCarries he u (fun _ => 1) c c ∧
      ¬ IsIrreducible he u c := by
  have h0 : ∀ q, u q ≠ 0 := fun q => by
    by_cases hq : q = 0
    · rw [hq, hu]
      exact smul_ne_zero two_ne_zero (torusFrame_ne_zero 0 0)
    · rw [hu' q hq]
      exact torusFrame_ne_zero 0 q
  have hn : ¬ ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) := by
    intro hs
    have hc := (Manifold.contMDiff_frame_coeff_apply he hs 0).continuous
    have hc0 : he.coeff 0 0 (u 0) = 2 := by
      rw [hu, map_smul, he.coeff_self (mem_univ _)]
      simp
    have hc1 : ∀ q, q ≠ 0 → he.coeff 0 q (u q) = 1 := fun q hq => by
      rw [hu' q hq, he.coeff_self (mem_univ _)]
      simp
    have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
    have hq₁ : proj (EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)) ≠ (0 : FlatTorus 3) := by
      rw [← proj_zero, Ne, proj_eq_proj_iff]
      intro h
      obtain ⟨n, hn⟩ := h 0
      have h2 : (2 * n : ℤ) = -1 := by
        have h3 : (2 * (n : ℝ)) = -1 := by rw [← hn]; simp
        exact_mod_cast h3
      omega
    obtain ⟨q, hq⟩ := intermediate_value_univ _ 0 hc
      (show (3 / 2 : ℝ) ∈ Icc _ _ by rw [hc1 _ hq₁, hc0]; norm_num)
    dsimp only at hq
    by_cases hq0 : q = 0
    · rw [hq0, hc0] at hq
      norm_num at hq
    · rw [hc1 q hq0] at hq
      norm_num at hq
  exact ⟨h0, hn, IsGaugeImage.one he u c, fun h => hn h.2.1.1, fun h => hn h.2.1.1⟩

/-- **Gauge equivalence is an equivalence relation.**  On the configurations of the flat three-torus
with the spin-c structure of a smooth nowhere vanishing vector field `u`, being carried to one
another by a gauge transformation of class `L²_2` is reflexive, symmetric and transitive, so that
the quotient of the source, configurations modulo gauge, makes sense. -/
theorem gaugeEquivalent_torusFrame_equivalence
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0) :
    Equivalence (GaugeEquivalent he u) where
  refl c := ⟨fun _ => 1, gaugeCarries_one_torusFrame _ hu c⟩
  symm := by
    rintro c c' ⟨γ, h⟩
    exact ⟨fun q => (γ q)⁻¹,
      (gaugeCarries_torusFrame_mul_and_inv h (gaugeCarries_one_torusFrame u hu c')).2⟩
  trans := by
    rintro c c' c'' ⟨γ, h⟩ ⟨δ, h'⟩
    exact ⟨fun q => γ q * δ q, (gaugeCarries_torusFrame_mul_and_inv h h').1⟩

/-- **The gauge group acts on the configuration space.**  On the flat three-torus with the spin-c
structure of a smooth vector field `u` without zeros, every gauge transformation `γ` of class
`L²_2` carries every configuration `c` of class `L²_1` to exactly one configuration of class
`L²_1`.  The products `γ⁻¹ ψ` and `γ⁻¹ dγ` are of class `L²_1` again,
by the embedding of `L²_1` in `L⁴` in dimension three, and the weak derivatives of the image are
determined almost everywhere: the relation `GaugeCarries` is the graph of a map for each `γ`,
the action of the group of gauge transformations of class `L²_2` on the configurations of class
`L²_1` of the source. -/
theorem existsUnique_gaugeCarries_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0)
    {γ : FlatTorus 3 → ℂ} (hγ : IsGaugeTransformation he γ) (c : Configuration he) :
    ∃! c' : Configuration he, GaugeCarries he u γ c c' := by
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u) :=
    (contMDiff_direction he u hu.1 hu.2).of_le (by simp)
  obtain ⟨c', hc'⟩ :=
    exists_isGaugeImage_torusFrame ((contMDiff_iff_contDiff_comp_proj _).1 hdir) hγ c
  exact ⟨c', ⟨hγ, hu, hc'⟩, fun c'' hc'' => hc''.2.2.unique_torusFrame hc'⟩

/-- Examples of spin-c structures on the flat three-torus: the coordinate fields, and the field
`cos (2 π q₀) e 0 + sin (2 π q₀) e 1`, which turns once in the plane of the first two coordinate
fields, are smooth without zeros, and for each of them every gauge transformation of class
`L²_2` carries every configuration of class `L²_1` to exactly one configuration. -/
theorem existsUnique_gaugeCarries_torusFrame_coordinate_and_winding
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q = (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q)
    {γ : FlatTorus 3 → ℂ} (hγ : IsGaugeTransformation he γ) (c : Configuration he) :
    (∀ j, ∃! c' : Configuration he, GaugeCarries he (torusFrame j) γ c c') ∧
      ∃! c' : Configuration he, GaugeCarries he u γ c c' := by
  have hu0 : ∀ q, u q ≠ 0 := by
    intro q h0
    have hd := direction_torusFrame_winding he hu q
    have hz : direction he u q = 0 := by
      funext i
      simp [direction, h0]
    rw [hz] at hd
    have h1 := congrFun hd 0
    have h2 := congrFun hd 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h3 := norm_torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q
    have h4 : torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q = 0 :=
      Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)
    rw [h4, norm_zero] at h3
    exact zero_ne_one h3
  have hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) := by
    have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)) :=
      (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
    have hre : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
        fun q => (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q).re :=
      Complex.reCLM.contMDiff.comp hφ
    have him : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
        fun q => (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q).im :=
      Complex.imCLM.contMDiff.comp hφ
    have h := (hre.smul_section (contMDiff_torusFrame 0)).add_section
      (him.smul_section (contMDiff_torusFrame 1))
    rw [show u = fun q => (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q from funext hu]
    exact h
  exact ⟨fun j => existsUnique_gaugeCarries_torusFrame
      ⟨contMDiff_torusFrame j, torusFrame_ne_zero j⟩ hγ c,
    existsUnique_gaugeCarries_torusFrame ⟨hus, hu0⟩ hγ c⟩

/-- **Gauge transformations preserve irreducibility.**  On the flat three-torus with the spin-c
structure of a smooth nowhere vanishing vector field `u`, if a gauge transformation carries the
configuration `c` to `c'`, then `c` is irreducible if and only if `c'` is: the irreducible
configurations are a union of orbits of the gauge group, so that the space of irreducible
configurations modulo gauge of the source makes sense. -/
theorem GaugeCarries.isIrreducible_iff_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration he} (h : GaugeCarries he u γ c c') :
    IsIrreducible he u c ↔ IsIrreducible he u c' := by
  have key : ∀ {δ : FlatTorus 3 → ℂ} {c₁ c₂ : Configuration he},
      GaugeCarries he u δ c₁ c₂ → (∀ᵐ q ∂haar 3, (c₁.1 q).1.1 = 0) →
      ∀ᵐ q ∂haar 3, (c₂.1 q).1.1 = 0 := by
    rintro δ c₁ c₂ ⟨-, -, dδ, -, hae⟩ h0
    rw [ae_frameVolume_torusFrame] at hae
    filter_upwards [hae, h0] with q hq hq0
    rw [hq.1, hq0, spinorSMul_zero]
  rw [isIrreducible_torusFrame_iff u h.2.1, isIrreducible_torusFrame_iff u h.2.1]
  exact not_congr ⟨key h,
    key (gaugeCarries_torusFrame_mul_and_inv h (gaugeCarries_one_torusFrame u h.2.1 c')).2⟩

/-- **The linearised action of the gauge group**, formula (I, 6) of the source.  On the flat
three-torus, for the spin-c structure of every vector field `u`, the action of a gauge
transformation `γ` is affine in the configuration, with linear part `(φ, a) ↦ (γ⁻¹ φ, a)`: if
`γ` carries `c` to `c'` and `c + d` to `c''`, where `d = (φ, a)`, then `c'' - c'` is almost
everywhere `(γ⁻¹ φ, a)`.  So the derivative at `t = 0` of `γ · (c + t d)` is `(γ⁻¹ φ, a)`, the
action of `γ` on the tangent space of the configuration space; the term `2 γ⁻¹ dγ` of the
action does not depend on the configuration. -/
theorem GaugeCarries.sub_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q) {γ : FlatTorus 3 → ℂ}
    {c d c' c'' : Configuration he}
    (h : GaugeCarries he u γ c c') (h' : GaugeCarries he u γ (c + d) c'') :
    ∀ᵐ q ∂haar 3, ((c'' - c').1 q).1 =
      (spinorSMul (direction he u q) (γ q)⁻¹ (d.1 q).1.1, (d.1 q).1.2) := by
  obtain ⟨-, -, dγ, hd, hae⟩ := h
  obtain ⟨-, -, dγ', hd', hae'⟩ := h'
  have hdd : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), ∀ i, dγ i x = dγ' i x := by
    rw [ae_all_iff]
    exact fun i => (hd i).ae_eq (hd' i)
  rw [← ae_frameVolume_torusFrame]
  filter_upwards [hae, hae', hdd, Lp.coeFn_add c.1 d.1, Lp.coeFn_sub c''.1 c'.1]
    with q hq hq' hdq hadd hsub
  have e1 : (c'' - c').1 q = c''.1 q - c'.1 q := hsub
  have e2 : (c + d).1 q = c.1 q + d.1 q := hadd
  rw [e1]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show (c''.1 q).1.1 - (c'.1 q).1.1 = _
    rw [hq'.1, hq.1, e2]
    simp [spinorSMul_add]
  · show (c''.1 q).1.2 i - (c'.1 q).1.2 i = (d.1 q).1.2 i
    rw [hq'.2 i, hq.2 i, e2, hdq i]
    simp

/-- **The Seiberg-Witten map is equivariant under the gauge group**, Lemma (I, 2.5) of the
source.  On the flat three-torus with the spin-c structure of a vector field `u`: if the gauge
transformation `γ` of class `L²_2` carries the configuration `c` of class `L²_1` to `c'`, the
field being smooth without zeros by the laws of the relation, then almost everywhere the
Seiberg-Witten map at `c'` is the one at `c` with its spinor component multiplied by `γ⁻¹` and
its one-form component unchanged, which is the linear action (I, 6) of `γ` on the target of
the map.  The weak derivatives of `c'` are those of `(γ⁻¹ ψ, a + 2 γ⁻¹ dγ)` by the product rule
for a function of class `L²_2`. -/
theorem GaugeCarries.ae_seibergWittenAt_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) {γ : FlatTorus 3 → ℂ}
    {c c' : Configuration he} (h : GaugeCarries he u γ c c') :
    ∀ᵐ q ∂haar 3, seibergWittenAt he u η q (c'.1 q) =
      (spinorSMul (direction he u q) (γ q)⁻¹ (seibergWittenAt he u η q (c.1 q)).1,
        (seibergWittenAt he u η q (c.1 q)).2) := by
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u) :=
    (contMDiff_direction he u h.2.1.1 h.2.1.2).of_le (by simp)
  obtain ⟨θ, dθ, hj⟩ :=
    h.2.2.exists_ae_jet_torusFrame ((contMDiff_iff_contDiff_comp_proj _).1 hdir) h.1
  have hu := h.2.1.2
  rw [← ae_frameVolume_torusFrame]
  filter_upwards [hj] with x hx
  obtain ⟨hn, hs, hc⟩ := hx
  have hinv : (γ x)⁻¹ = starRingEnd ℂ (γ x) := Complex.inv_eq_conj hn
  have hz : (starRingEnd ℂ (γ x)).re ^ 2 + (starRingEnd ℂ (γ x)).im ^ 2 = 1 := by
    have h2 := Complex.sq_norm (γ x)
    rw [hn, Complex.normSq_apply] at h2
    simp only [Complex.conj_re, Complex.conj_im]
    nlinarith [h2]
  have hG := seibergWittenAt_gauge he u hu η x (starRingEnd ℂ (γ x)) hz (θ x) (dθ x)
    (fun i j => by simp [structureFunction_torusFrame, hs i j])
    (c.1 x).1.1 (c.1 x).1.2 (fun j => ((c.1 x).2 j).1) (fun j => ((c.1 x).2 j).2)
  rw [hc, hinv]
  exact hG

/-- **The monopoles are a union of orbits of the gauge group**, Lemma (I, 2.5) of the source.  On
the flat three-torus with the spin-c structure of a vector field `u`, two gauge equivalent
configurations of class `L²_1` are monopoles for the same perturbations: the action
`(γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` of the gauge transformations of class `L²_2` preserves the Seiberg-Witten
equations, so that the moduli space, monopoles modulo gauge, makes sense. -/
theorem GaugeEquivalent.isMonopole_iff_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
    {c c' : Configuration he} (h : GaugeEquivalent he u c c') :
    IsMonopole he u η c ↔ IsMonopole he u η c' := by
  obtain ⟨γ, hcar⟩ := h
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u) :=
    (contMDiff_direction he u hcar.2.1.1 hcar.2.1.2).of_le (by simp)
  exact (isMonopole_iff_of_gaugeCarries_torusFrame hcar.2.1.2 hdir η hcar.1 hcar).symm

/-- **The stabiliser of a reducible configuration is the circle of constants.**  On the flat
three-torus, a closed connected manifold, let `c` be a configuration whose spinor vanishes almost
everywhere.  A gauge transformation of class `L²_2` carries `c` to itself if and only if it is
almost everywhere equal to a constant: the stabiliser of a reducible configuration is the group
of constant gauge transformations, a circle, as in the source. -/
theorem gaugeCarries_self_iff_torusFrame_reducible
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0)
    {c : Configuration he}
    (hc : ∀ᵐ q ∂haar 3, (c.1 q).1.1 = 0) {γ : FlatTorus 3 → ℂ}
    (hγ : IsGaugeTransformation he γ) :
    GaugeCarries he u γ c c ↔ ∃ z : ℂ, ∀ᵐ q ∂haar 3, γ q = z := by
  constructor
  · rintro ⟨-, -, dγ, hd, hae⟩
    have hn := hγ.2
    rw [ae_frameVolume_torusFrame] at hae hn
    have h0 : ∀ᵐ q ∂haar 3, ∀ i, ((γ q)⁻¹ * dγ i q).im = 0 := by
      filter_upwards [hae] with q hq i
      have h1 := hq.2 i
      linarith
    obtain ⟨z, -, hconst⟩ := exists_ae_eq_const_of_im_inv_mul_eq_zero hγ.1.of_succ hn hd h0
    exact ⟨z, hconst⟩
  · rintro ⟨z, hz⟩
    refine ⟨hγ, hu, fun _ _ => 0, fun i => ?_, ?_⟩
    · refine (isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus 3 => z)
        contDiff_const i).congr ?_ (ae_of_all _ fun q => ?_)
      · rw [Filter.EventuallyEq, ae_frameVolume_torusFrame]
        filter_upwards [hz] with q hq
        exact hq.symm
      · exact frameDeriv_torusFrame_const i z q
    · rw [ae_frameVolume_torusFrame]
      filter_upwards [hc] with q hq
      refine ⟨?_, fun i => by simp⟩
      rw [hq, spinorSMul_zero]

/-- **Gauge transformations of class `L²_2` are continuous**, Theorem (A, 1.1) of the source in
dimension three, on the flat three-torus: every gauge transformation agrees almost everywhere
with a continuous map to the unit circle, the sum of its Fourier series, which converges
uniformly.  So the gauge group of class `L²_2` consists of the classes of continuous maps to the
circle which are of class `L²_2`. -/
theorem IsGaugeTransformation.exists_continuous_torusFrame {γ : FlatTorus 3 → ℂ}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ) :
    ∃ F : FlatTorus 3 → ℂ, Continuous F ∧ (∀ q, ‖F q‖ = 1) ∧ γ =ᵐ[haar 3] F := by
  obtain ⟨F, hF, hfF⟩ := exists_continuous_ae_eq_of_memFrameL2Sobolev_two hγ.1
  have h1 := hγ.2
  rw [ae_frameVolume_torusFrame] at h1
  have := isOpenPosMeasure_haar (d := 3)
  refine ⟨F, hF, fun q => ?_, hfF⟩
  have hae : (fun q => ‖F q‖) =ᵐ[haar 3] fun _ => (1 : ℝ) := by
    filter_upwards [hfF, h1] with q hq hq1
    rw [← hq, hq1]
  exact congrFun ((hF.norm.ae_eq_iff_eq (haar 3) continuous_const).1 hae) q

end Torus

section SmoothGauge

/-! ### The action of the smooth gauge transformations, on every closed three-manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **The smooth gauge transformations of a closed three-manifold are the smooth maps to the
circle.**  On a compact Hausdorff three-manifold without boundary with a smooth frame, a smooth
complex function is a gauge transformation of class `L²_2` exactly when all its values have
modulus one: modulus one almost everywhere is modulus one everywhere for a continuous function,
the volume of a frame being positive on nonempty open sets. -/
theorem isGaugeTransformation_iff_of_contMDiff [T2Space M] [CompactSpace M] {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) : IsGaugeTransformation he γ ↔ ∀ x, ‖γ x‖ = 1 :=
  ⟨fun h => h.norm_eq_one_of_continuous hγ.continuous,
    fun h => isGaugeTransformation_of_contMDiff he hγ h⟩

/-- **The identity of the gauge action, on every closed three-manifold.**  On a compact
Hausdorff three-manifold without boundary with a smooth frame, for a smooth vector field `u`
without zeros, the constant `1` carries a configuration `c` to `c'` exactly when `c' = c`. -/
theorem gaugeCarries_one_iff_eq [T2Space M] [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c c' : Configuration he) : GaugeCarries he u (fun _ => 1) c c' ↔ c' = c := by
  refine ⟨fun h => h.2.2.unique (IsGaugeImage.one he u c), ?_⟩
  rintro rfl
  exact ⟨isGaugeTransformation_of_contMDiff he contMDiff_const fun _ => norm_one, hu,
    IsGaugeImage.one he u c'⟩

/-- **The image of a configuration is unique, on every three-manifold.**  On a Hausdorff,
σ-compact three-manifold without boundary with a smooth frame, a gauge transformation carries a
configuration of class `L²_1` to at most one configuration of class `L²_1`: the relation
`GaugeCarries` is the graph of a partial map for each `γ`. -/
theorem GaugeCarries.eq_of_gaugeCarries [T2Space M] [SigmaCompactSpace M] {γ : M → ℂ}
    {c c' c'' : Configuration he} (h : GaugeCarries he u γ c c')
    (h' : GaugeCarries he u γ c c'') : c' = c'' :=
  h.2.2.unique h'.2.2

/-- The gauge relation only depends on the class of the function: two functions which agree
almost everywhere carry the same configurations to the same configurations.  So the relation is
defined on the classes of functions of the Sobolev space `L²_2`. -/
theorem gaugeCarries_congr_ae {γ γ' : M → ℂ} (hγ : γ =ᵐ[frameVolume e] γ')
    (c c' : Configuration he) : GaugeCarries he u γ c c' ↔ GaugeCarries he u γ' c c' :=
  ⟨fun h => ⟨h.1.congr_ae hγ, h.2.1, h.2.2.congr_ae hγ⟩,
    fun h => ⟨h.1.congr_ae hγ.symm, h.2.1, h.2.2.congr_ae hγ.symm⟩⟩

/-- **Inverses in the gauge action, on every three-manifold.**  For every frame, every vector
field and every function `γ`: the conjugate of `γ`, which for a gauge transformation is `γ⁻¹`,
carries `c'` to `c` exactly when `γ` carries `c` to `c'`. -/
theorem gaugeCarries_conj_iff {γ : M → ℂ} (c c' : Configuration he) :
    GaugeCarries he u (fun x => starRingEnd ℂ (γ x)) c' c ↔ GaugeCarries he u γ c c' := by
  refine ⟨fun h => ?_,
    fun h => ⟨h.1.conj, h.2.1, h.2.2.conj_of_ae_norm_eq_one h.2.1.2 h.1.2⟩⟩
  have h1 := h.1.conj
  have h2 := h.2.2.conj_of_ae_norm_eq_one h.2.1.2 h.1.2
  simp only [Complex.conj_conj] at h1 h2
  exact ⟨h1, h.2.1, h2⟩

/-- **Composition in the gauge action, on every closed three-manifold.**  On a compact Hausdorff
three-manifold without boundary with a smooth frame, let `γ` be a smooth function of modulus
one and `δ` any function.  If `γ` carries `c` to `c'` and `δ` carries `c'` to `c''`, or if `δ`
carries `c` to `c'` and `γ` carries `c'` to `c''`, then the product `γ δ` carries `c` to `c''`;
here `δ` is any gauge transformation of class `L²_2`, and so is the product. -/
theorem gaugeCarries_mul_of_contMDiff [T2Space M] [CompactSpace M] {γ δ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) (c c' c'' : Configuration he) :
    (GaugeCarries he u γ c c' → GaugeCarries he u δ c' c'' →
        GaugeCarries he u (fun x => γ x * δ x) c c'') ∧
      (GaugeCarries he u δ c c' → GaugeCarries he u γ c' c'' →
        GaugeCarries he u (fun x => γ x * δ x) c c'') := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  refine ⟨fun h h' => ⟨h'.1.mul_of_contMDiff hγ hγ1, h.2.1, ?_⟩,
    fun h h' => ⟨h.1.mul_of_contMDiff hγ hγ1, h.2.1, ?_⟩⟩
  · exact h.2.2.mul_of_contMDiff h.2.1.2 hγ hγ1 (h'.1.1.memLp.locallyIntegrable one_le_two)
      h'.1.2 h'.2.2
  · exact h.2.2.mul_of_contMDiff' h.2.1.2 hγ hγ1 (h.1.1.memLp.locallyIntegrable one_le_two)
      h.1.2 h'.2.2

/-- **Smooth gauge equivalence is an equivalence relation, on every closed three-manifold.**
On a compact Hausdorff three-manifold without boundary with a smooth frame, for a smooth vector
field `u` without zeros, the relation that some smooth gauge transformation carries `c` to
`c'` is reflexive, symmetric and transitive: the smooth maps to the circle form a group which
acts on the configurations through `GaugeCarries`. -/
theorem equivalence_gaugeCarries_of_contMDiff [T2Space M] [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    Equivalence fun c c' : Configuration he =>
      ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ GaugeCarries he u γ c c' := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  refine ⟨fun c => ⟨fun _ => 1, contMDiff_const,
    isGaugeTransformation_of_contMDiff he contMDiff_const fun _ => norm_one, hu,
    IsGaugeImage.one he u c⟩, ?_, ?_⟩
  · rintro c c' ⟨γ, hγ, h⟩
    exact ⟨fun x => starRingEnd ℂ (γ x), (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ,
      h.1.conj, hu, h.2.2.conj_of_ae_norm_eq_one hu.2 h.1.2⟩
  · rintro c c' c'' ⟨γ, hγ, h⟩ ⟨δ, hδ, h'⟩
    have hγ1 := h.1.norm_eq_one_of_continuous hγ.continuous
    exact ⟨fun x => γ x * δ x, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hγ hδ,
      h'.1.mul_of_contMDiff hγ hγ1, hu,
      h.2.2.mul_of_contMDiff hu.2 hγ hγ1 hδ.continuous.locallyIntegrable h'.1.2 h'.2.2⟩

/-- **The smooth gauge group acts on the configuration space of every closed three-manifold.**
On a compact Hausdorff three-manifold without boundary with a smooth frame, for the spin-c
structure of a smooth vector field `u` without zeros, every smooth function `γ` of modulus one
carries every configuration `c` of class `L²_1` to exactly one configuration of class `L²_1`:
the products `γ⁻¹ ψ` and `γ⁻¹ dγ` are of class `L²_1` again, with the weak derivatives of the
product rule, and the weak derivatives of the image are determined almost everywhere. -/
theorem existsUnique_gaugeCarries_of_contMDiff [T2Space M] [CompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1)
    (c : Configuration he) : ∃! c' : Configuration he, GaugeCarries he u γ c c' := by
  obtain ⟨c', hc'⟩ :=
    exists_isGaugeImage_of_contMDiff (contMDiff_direction he u hu.1 hu.2) hγ hγ1 c
  exact ⟨c', ⟨isGaugeTransformation_of_contMDiff he hγ hγ1, hu, hc'⟩,
    fun c'' hc'' => hc''.2.2.unique hc'⟩

/-- **Gauge equivalence and the smooth gauge transformations of a closed three-manifold.**  On
a compact Hausdorff three-manifold without boundary with a smooth frame, let the smooth gauge
transformation `γ` carry `c` to `c'`.  Then `c` and `c'` are gauge equivalent, and they are
gauge equivalent to the same configurations, on either side: the products of `γ` and of its
conjugate with a gauge transformation of class `L²_2` are gauge transformations of class `L²_2`
which compose the actions. -/
theorem gaugeEquivalent_iff_of_gaugeCarries_of_contMDiff [T2Space M] [CompactSpace M]
    {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') (c'' : Configuration he) :
    GaugeEquivalent he u c c' ∧
      (GaugeEquivalent he u c' c'' ↔ GaugeEquivalent he u c c'') ∧
      (GaugeEquivalent he u c'' c' ↔ GaugeEquivalent he u c'' c) := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  have hu := h.2.1
  have hγ1 := h.1.norm_eq_one_of_continuous hγ.continuous
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (γ x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hz1 : ∀ x, ‖starRingEnd ℂ (γ x)‖ = 1 := fun x => by rw [RCLike.norm_conj, hγ1 x]
  have hinv := h.2.2.conj_of_norm_eq_one hu.2 hγ1
  have hloc : ∀ {δ : M → ℂ}, IsGaugeTransformation he δ →
      LocallyIntegrable δ (frameVolume e) := fun hδ => hδ.1.memLp.locallyIntegrable one_le_two
  refine ⟨⟨γ, h⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨δ, hδ, -, h'⟩
    exact ⟨_, hδ.mul_of_contMDiff hγ hγ1, hu,
      h.2.2.mul_of_contMDiff hu.2 hγ hγ1 (hloc hδ) hδ.2 h'⟩
  · rintro ⟨δ, hδ, -, h'⟩
    exact ⟨_, hδ.mul_of_contMDiff hz hz1, hu,
      hinv.mul_of_contMDiff hu.2 hz hz1 (hloc hδ) hδ.2 h'⟩
  · rintro ⟨δ, hδ, -, h'⟩
    exact ⟨_, hδ.mul_of_contMDiff hz hz1, hu,
      h'.mul_of_contMDiff' hu.2 hz hz1 (hloc hδ) hδ.2 hinv⟩
  · rintro ⟨δ, hδ, -, h'⟩
    exact ⟨_, hδ.mul_of_contMDiff hγ hγ1, hu,
      h'.mul_of_contMDiff' hu.2 hγ hγ1 (hloc hδ) hδ.2 h.2.2⟩

/-- **Irreducibility is invariant under the smooth gauge transformations of a closed
three-manifold.**  On a compact Hausdorff three-manifold without boundary with a smooth frame,
if the smooth gauge transformation `γ` carries `c` to `c'`, then `c'` is irreducible exactly
when `c` is: the gauge group is commutative, so the two configurations have the same
stabiliser. -/
theorem GaugeCarries.isIrreducible_iff_of_contMDiff [T2Space M] [CompactSpace M]
    {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') : IsIrreducible he u c' ↔ IsIrreducible he u c := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  have hu := h.2.1
  have hγ1 := h.1.norm_eq_one_of_continuous hγ.continuous
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => starRingEnd ℂ (γ x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hz1 : ∀ x, ‖starRingEnd ℂ (γ x)‖ = 1 := fun x => by rw [RCLike.norm_conj, hγ1 x]
  have hinv := h.2.2.conj_of_norm_eq_one hu.2 hγ1
  have key : ∀ δ : M → ℂ, GaugeCarries he u δ c' c' ↔ GaugeCarries he u δ c c := fun δ =>
    ⟨fun hδ => ⟨hδ.1, hu, h.2.2.stabilizer_of_contMDiff hu.2 hγ hγ1
        (hδ.1.1.memLp.locallyIntegrable one_le_two) hδ.1.2 hδ.2.2⟩,
      fun hδ => ⟨hδ.1, hu, hinv.stabilizer_of_contMDiff hu.2 hz hz1
        (hδ.1.1.memLp.locallyIntegrable one_le_two) hδ.1.2 hδ.2.2⟩⟩
  simp only [IsIrreducible, key]

end SmoothGauge

section ClosedManifold

open Bundle Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The gauge group of a closed three-manifold.**  A function of class `L²_2` is a gauge
transformation exactly when it is almost everywhere equal to a continuous map to the unit circle,
and there is only one such map. -/
theorem isGaugeTransformation_iff_existsUnique_continuousMap [Nonempty M] (γ : M → ℂ) :
    IsGaugeTransformation he γ ↔
      MemFrameL2Sobolev he 2 γ ∧ ∃! δ : C(M, Circle), γ =ᵐ[frameVolume e] fun x => δ x := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hE : Module.finrank ℝ E = 3 :=
    (Module.finrank_eq_card_basis (he.toBasisAt (mem_univ x))).trans (Fintype.card_fin 3)
  exact isGaugeTransformation_iff hE γ

/-- **The irreducible configurations of a closed connected three-manifold** are those whose
spinor does not vanish almost everywhere. -/
theorem isIrreducible_iff_not_ae_eq_zero [Nonempty M] [PreconnectedSpace M]
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (hu0 : ∀ x, u x ≠ 0)
    (c : Configuration he) : IsIrreducible he u c ↔ ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hE : Module.finrank ℝ E = 3 :=
    (Module.finrank_eq_card_basis (he.toBasisAt (mem_univ x))).trans (Fintype.card_fin 3)
  exact isIrreducible_iff hE hu hu0 c

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S]
  [VectorBundle ℝ F S] [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I]
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}

/-- **The gauge action on a spin-c structure.**  Let `S` be the spinor bundle of a spin-c
structure on a closed three-manifold with an orthonormal frame.  It is the spinor bundle of a
field `u` in the frame model, every spin-c connection has a gauge field there, and a smooth map
`γ` to the unit circle carries the configuration of a section `s` and a spin-c connection `A` to
the one of `s'` and `A'` exactly when `s' = γ⁻¹ s` and `A' = γ⁻¹ ∘ A ∘ γ`. -/
theorem exists_isFrameModel_gaugeCarries_iff (hc : IsSpinorBundle (F := F) g e c)
    (hlc : IsLeviCivita g lc) :
    ∃ (u : (x : M) → TangentSpace I x) (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x)
      (h : IsFrameModel (F := F) he c u Φ), ∀ A A' : ComplexVectorBundle.Connection I F S,
      IsDiracConnection lc c A → IsDiracConnection lc c A' →
      ∃ (a a' : M → Fin 3 → ℝ) (ha : IsGaugeField he u Φ A a) (ha' : IsGaugeField he u Φ A' a'),
        ∀ (s s' : (x : M) → S x) (hs : CMDiff ∞ (T% s)) (hs' : CMDiff ∞ (T% s')) (γ : M → ℂ),
          ContMDiff I 𝓘(ℝ, ℂ) ∞ γ → (∀ x, ‖γ x‖ = 1) →
          (GaugeCarries he u γ (configuration h hs ha.contMDiff)
              (configuration h hs' ha'.contMDiff) ↔
            (∀ x, s' x = (γ x)⁻¹ • s x) ∧ ∀ t : (x : M) → S x, CMDiff ∞ (T% t) → ∀ x v,
              A'.toFun t x v = (γ x)⁻¹ • A.toFun (γ • t) x v) := by
  obtain ⟨u, Φ, h⟩ := hc.exists_isFrameModel he
  refine ⟨u, Φ, h, fun A A' hA hA' => ?_⟩
  obtain ⟨a, ha, -⟩ := hA.existsUnique_gaugeField hlc hc.orthonormal h
  obtain ⟨a', ha', -⟩ := hA'.existsUnique_gaugeField hlc hc.orthonormal h
  refine ⟨a, a', ha, ha', fun s s' hs hs' γ hγ hγ1 => ?_⟩
  rw [ha.gaugeCarries_iff h ha' hγ hγ1 hs hs']
  exact ⟨fun hT => ⟨hT.1, hT.2⟩, fun hT => ⟨hT.1, hT.2⟩⟩

end ClosedManifold

end SeibergWitten
