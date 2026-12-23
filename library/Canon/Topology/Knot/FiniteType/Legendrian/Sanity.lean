import Canon.EulerStructure.Canonical.Sanity
import Canon.EulerStructure.Combinatorial.Sanity
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Core
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.SolidTorsion
import Canon.Lemmas.EulerStructure.IntegralMilnorTorsion
import Canon.Lemmas.Knot.TubeTopology
import Canon.Topology.Knot.FiniteType.Legendrian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open Set Function Manifold Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace ℝ³ W] [IsManifold (𝓡 3) ∞ W]

omit [IsManifold (𝓡 3) ∞ W] in
/-- A constant loop is not an immersed loop, so never underlies a knot of any category.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem not_isImmersedLoop_const (x : W) : ¬ IsImmersedLoop W (fun _ => x) := fun h =>
  h.immersion 0 (by rw [loopVelocity, mfderiv_const]; rfl)

/-- The field of a (pL)-immersion is nowhere a multiple of the velocity of the loop.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem pseudoLegendrian_field_not_tangent {γ : ℝ → W} {v : (x : W) → TangentSpace (𝓡 3) x}
    (h : (LoopCategory.pseudoLegendrian W).IsObject γ v) (t c : ℝ) :
    (v (γ t) : ℝ³) ≠ c • (loopVelocity γ t : ℝ³) := by
  intro hc
  have h2 := LinearIndependent.pair_iff.1 (h.2 t) c (-1) (by rw [hc]; simp)
  norm_num at h2

/-- The field of a (pL)-immersion is nonsingular on all of `W`, not only along the knot.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem pseudoLegendrian_field_ne_zero {γ : ℝ → W} {v : (x : W) → TangentSpace (𝓡 3) x}
    (h : (LoopCategory.pseudoLegendrian W).IsObject γ v) (x : W) : v x ≠ 0 :=
  h.1.2 x

/-- (pL)-isotopy is reflexive: the constant family.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem pseudoLegendrianPair_isotopic_refl (P : PseudoLegendrianPair W) :
    PseudoLegendrianPair.Isotopic P P := by
  obtain ⟨⟨⟨γ, v⟩, hγ, hobj⟩, hinj⟩ := P
  exact ⟨fun _ => γ, fun _ => v, ⟨⟨hγ.smooth.comp contDiff_snd.contMDiff, fun _ => hγ⟩,
    fun _ => hobj, hobj.1.1.continuous.comp continuous_snd⟩, fun _ => hinj, rfl, rfl⟩

namespace LegendrianSanity

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => !₂[f t, g t, h t]) !₂[f', g', h'] t := by
  have hd : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

theorem loopVelocity_eq {γ : ℝ → ℝ³} {v : ℝ³} {t : ℝ} (h : HasDerivAt γ v t) :
    loopVelocity γ t = v := by
  rw [loopVelocity, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  exact one_smul ℝ v

/-- The round unit circle `t ↦ (cos 2πt, sin 2πt, 0)` in the plane `z = 0`. -/
def roundCircle (t : ℝ) : ℝ³ := !₂[cos (2 * π * t), sin (2 * π * t), 0]

/-- The vertical unit field `∂_z` on `ℝ³`. -/
def vertical : (x : ℝ³) → TangentSpace (𝓡 3) x := fun _ => (!₂[0, 0, 1] : ℝ³)

theorem roundCircle_hasDerivAt (t : ℝ) :
    HasDerivAt roundCircle !₂[-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π), 0] t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact hasDerivAt_vec h.cos h.sin (hasDerivAt_const t 0)

theorem linearIndependent_velocity_vertical (θ : ℝ) :
    LinearIndependent ℝ ![(!₂[-sin θ * (2 * π), cos θ * (2 * π), 0] : ℝ³), (!₂[0, 0, 1] : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  have h2 := congrArg (fun v : ℝ³ => v 2) hab
  simp at h0 h1 h2
  refine ⟨?_, h2⟩
  rcases h0 with h0 | h0
  · exact h0
  rcases h1 with h1 | h1
  · exact h1
  have := sin_sq_add_cos_sq θ
  rw [h0, h1] at this
  norm_num at this

theorem linearIndependent_roundCircle_vertical (t : ℝ) :
    LinearIndependent ℝ ![(loopVelocity roundCircle t : ℝ³), (vertical (roundCircle t) : ℝ³)] := by
  rw [loopVelocity_eq (roundCircle_hasDerivAt t)]
  exact linearIndependent_velocity_vertical _

theorem isImmersedLoop_roundCircle : IsImmersedLoop ℝ³ roundCircle where
  smooth := by
    refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [roundCircle] <;> fun_prop
  periodic t := by
    simp only [roundCircle, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  immersion t h := (linearIndependent_roundCircle_vertical t).ne_zero 0 h

theorem eq_of_sin_cos_eq {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h1 : sin (2 * π * s) = sin (2 * π * t)) (h2 : cos (2 * π * s) = cos (2 * π * t)) :
    s = t := by
  have hc : cos (2 * π * s - 2 * π * t) = 1 := by
    rw [cos_sub, ← h1, ← h2]; linear_combination cos_sq_add_sin_sq (2 * π * s)
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hc
  have hn' : (n : ℝ) = s - t :=
    mul_right_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
      (hn.trans (by ring : 2 * π * s - 2 * π * t = (s - t) * (2 * π)))
  have h3 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by rw [hn']; linarith [hs.1, ht.2])
  have h4 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by rw [hn']; linarith [hs.2, ht.1])
  have h5 : n = 0 := by omega
  rw [h5, Int.cast_zero] at hn'
  linarith

theorem injOn_roundCircle : InjOn roundCircle (Ico 0 1) := fun s hs t ht h =>
  eq_of_sin_cos_eq hs ht (by simpa [roundCircle] using congrArg (fun v : ℝ³ => v 1) h)
    (by simpa [roundCircle] using congrArg (fun v : ℝ³ => v 0) h)

/-- Continuity in `TW` of `q ↦ a q • v (g q) + b q • v' (g q)` for continuous coefficients. -/
theorem continuous_tangent_combination {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    {g : X → W} (ha : Continuous a) (hb : Continuous b) (hg : Continuous g)
    {v v' : (x : W) → TangentSpace (𝓡 3) x}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) W))
    (hv' : Continuous fun x => (⟨x, v' x⟩ : TangentBundle (𝓡 3) W)) :
    Continuous fun q => (⟨g q, a q • v (g q) + b q • v' (g q)⟩ : TangentBundle (𝓡 3) W) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  let e := trivializationAt ℝ³ (TangentSpace (𝓡 3) : W → Type _) (g q₀)
  have h1 : ContinuousAt (fun x => (e ⟨g x, v (g x)⟩).2) q₀ :=
    ((FiberBundle.continuousAt_totalSpace ℝ³ _).1 ((hv.comp hg).continuousAt (x := q₀))).2
  have h2 : ContinuousAt (fun x => (e ⟨g x, v' (g x)⟩).2) q₀ :=
    ((FiberBundle.continuousAt_totalSpace ℝ³ _).1 ((hv'.comp hg).continuousAt (x := q₀))).2
  refine (FiberBundle.continuousAt_totalSpace ℝ³ _).2 ⟨hg.continuousAt, ?_⟩
  refine ((ha.continuousAt.smul h1).add (hb.continuousAt.smul h2)).congr ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (g q₀)))] with x hx
  let L := IsLinearMap.mk' _ (e.linear ℝ hx)
  show a x • L (v (g x)) + b x • L (v' (g x)) = L (a x • v (g x) + b x • v' (g x))
  rw [map_add, map_smul, map_smul]

/-- The Lie bracket of vector fields on `ℝ³` in coordinates: `[X, Y] = DY · X - DX · Y`. -/
theorem mlieBracket_eq (X Y : (x : ℝ³) → TangentSpace (𝓡 3) x) (x : ℝ³) :
    (VectorField.mlieBracket (𝓡 3) X Y x : ℝ³) =
      fderiv ℝ (Y : ℝ³ → ℝ³) x (X x) - fderiv ℝ (X : ℝ³ → ℝ³) x (Y x) := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  simp only [VectorField.lieBracketWithin]
  have hY : fderivWithin ℝ (Y : ℝ³ → ℝ³) univ = fderiv ℝ (Y : ℝ³ → ℝ³) := fderivWithin_univ
  have hX : fderivWithin ℝ (X : ℝ³ → ℝ³) univ = fderiv ℝ (X : ℝ³ → ℝ³) := fderivWithin_univ
  exact hY ▸ hX ▸ rfl

theorem contDiff_of_isSmoothVectorField {X : (x : ℝ³) → TangentSpace (𝓡 3) x}
    (h : IsSmoothVectorField ℝ³ X) : ContDiff ℝ ∞ (X : ℝ³ → ℝ³) :=
  contMDiff_vectorSpace_iff_contDiff.1 h

/-- The standard contact form `dz - y dx` on `ℝ³`, at the point `x`. -/
def stdAlpha (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  EuclideanSpace.proj (2 : Fin 3) - x 1 • EuclideanSpace.proj (0 : Fin 3)

theorem stdAlpha_apply (x v : ℝ³) : stdAlpha x v = v 2 - x 1 * v 0 := by
  simp only [stdAlpha, Fin.isValue, sub_apply, PiLp.proj_apply, smul_apply, smul_eq_mul]

/-- Differentiating `α (Y y) = 0` in the direction `w`. -/
theorem stdAlpha_fderiv {Y : ℝ³ → ℝ³} (hY : ContDiff ℝ ∞ Y) (h : ∀ y, stdAlpha y (Y y) = 0)
    (x w : ℝ³) : fderiv ℝ Y x w 2 - x 1 * fderiv ℝ Y x w 0 - w 1 * Y x 0 = 0 := by
  have hd : HasFDerivAt Y (fderiv ℝ Y x) x :=
    (hY.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x hd
  have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x hd
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hg := h2.sub (h1.mul h0)
  have hg' := hg.congr_of_eventuallyEq (f₁ := fun _ : ℝ³ => (0 : ℝ))
    (Filter.Eventually.of_forall fun y => by simpa [stdAlpha_apply] using (h y).symm)
  have := congrArg (fun L : ℝ³ →L[ℝ] ℝ => L w) ((hasFDerivAt_const (0 : ℝ) x).unique hg')
  simp at this
  linarith

/-- Two independent vectors of a plane `v₂ = c v₀` have independent `(v₀, v₁)`-projections. -/
theorem det_ne_zero_of_linearIndependent {a b : ℝ³} (c : ℝ) (ha : a 2 = c * a 0)
    (hb : b 2 = c * b 0) (h : LinearIndependent ℝ ![a, b]) : a 1 * b 0 - b 1 * a 0 ≠ 0 := by
  intro hd
  by_cases h0 : a 0 = 0 ∧ b 0 = 0
  · obtain ⟨ha0, hb0⟩ := h0
    have := LinearIndependent.pair_iff.1 h (b 1) (-a 1) (by
      ext i; fin_cases i <;> simp [ha, hb, ha0, hb0]; ring)
    have ha1 : a 1 = 0 := by linarith [this.2]
    refine h.ne_zero 0 ?_
    ext i; fin_cases i <;> simp [ha, ha0, ha1]
  · have := LinearIndependent.pair_iff.1 h (b 0) (-a 0) (by
      ext i; fin_cases i <;> simp [ha, hb] <;> ring_nf; linarith)
    exact h0 ⟨by linarith [this.2], this.1⟩

theorem stdAlpha_bracket_ne_zero {x a b p q : ℝ³} (ha : stdAlpha x a = 0)
    (hb : stdAlpha x b = 0) (hp : p 2 - x 1 * p 0 - b 1 * a 0 = 0)
    (hq : q 2 - x 1 * q 0 - a 1 * b 0 = 0) (h : LinearIndependent ℝ ![a, b]) :
    stdAlpha x (q - p) ≠ 0 := by
  rw [stdAlpha_apply] at ha hb ⊢
  have hd := det_ne_zero_of_linearIndependent (x 1) (by linarith) (by linarith) h
  simp only [PiLp.sub_apply]
  intro h'
  exact hd (by linarith)

/-- The constant vector field with value `e` on `ℝ³`. -/
def constField (e : ℝ³) : (x : ℝ³) → TangentSpace (𝓡 3) x := fun _ => e

theorem isSmoothVectorField_constField (e : ℝ³) : IsSmoothVectorField ℝ³ (constField e) :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

theorem mlieBracket_constField (e e' : ℝ³) (x : ℝ³) :
    VectorField.mlieBracket (𝓡 3) (constField e) (constField e') x = 0 := by
  have h := mlieBracket_eq (constField e) (constField e') x
  have hc : ∀ e'' : ℝ³, fderiv ℝ (constField e'' : ℝ³ → ℝ³) x = 0 := fun _ => fderiv_const_apply _
  rw [hc, hc] at h
  exact h.trans (show (0 : ℝ³ →L[ℝ] ℝ³) e - (0 : ℝ³ →L[ℝ] ℝ³) e' = 0 by
    rw [zero_apply, zero_apply, sub_zero])

theorem linearIndependent_e₀_e₁ : LinearIndependent ℝ ![(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0]] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- The figure eight `t ↦ (sin 2πt, sin 4πt, c cos 2πt)`: the loop of the witness
`figureEightCube` at parameter `p₀ = c`, its two branches at heights `± c` over the double
point `(0, 1/2)` of the plane projection. -/
def figureEight (c t : ℝ) : ℝ³ := !₂[sin (2 * π * t), sin (4 * π * t), c * cos (2 * π * t)]

theorem figureEight_hasDerivAt (c t : ℝ) :
    HasDerivAt (figureEight c) !₂[cos (2 * π * t) * (2 * π), cos (4 * π * t) * (4 * π),
      c * (-sin (2 * π * t) * (2 * π))] t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h4 : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  exact hasDerivAt_vec h2.sin h4.sin (h2.cos.const_mul c)

theorem not_cos_eq_zero_and (t : ℝ) : ¬ (cos (2 * π * t) = 0 ∧ cos (4 * π * t) = 0) := by
  rintro ⟨h1, h2⟩
  rw [show 4 * π * t = 2 * (2 * π * t) by ring, cos_two_mul, h1] at h2
  norm_num at h2

theorem linearIndependent_figureEightVelocity_vertical (c t : ℝ) :
    LinearIndependent ℝ ![(!₂[cos (2 * π * t) * (2 * π), cos (4 * π * t) * (4 * π),
      c * (-sin (2 * π * t) * (2 * π))] : ℝ³), (!₂[0, 0, 1] : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  have h2 := congrArg (fun v : ℝ³ => v 2) hab
  simp at h0 h1 h2
  have ha : a = 0 := by
    by_contra ha
    refine not_cos_eq_zero_and t ⟨?_, ?_⟩
    · rcases h0 with h0 | h0
      · exact absurd h0 ha
      · simpa [pi_ne_zero] using h0
    · rcases h1 with h1 | h1
      · exact absurd h1 ha
      · simpa [pi_ne_zero] using h1
  subst ha
  simpa using h2

theorem linearIndependent_figureEight_vertical (c t : ℝ) :
    LinearIndependent ℝ ![(loopVelocity (figureEight c) t : ℝ³),
      (vertical (figureEight c t) : ℝ³)] := by
  rw [loopVelocity_eq (figureEight_hasDerivAt c t)]
  exact linearIndependent_figureEightVelocity_vertical c t

theorem contDiff_figureEight_family :
    ContDiff ℝ ∞ (uncurry fun (p : Fin 1 → ℝ) => figureEight (1 - 2 * p 0)) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [figureEight, uncurry] <;> fun_prop

theorem isImmersedLoop_figureEight (c : ℝ) : IsImmersedLoop ℝ³ (figureEight c) where
  smooth := by
    refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [figureEight] <;> fun_prop
  periodic t := by
    simp only [figureEight, mul_add, mul_one,
      show 4 * π = 2 * π + 2 * π by ring, ← add_assoc, sin_add_two_pi, cos_add_two_pi]
  immersion t h := (linearIndependent_figureEight_vertical c t).ne_zero 0 h

theorem isSmoothVectorField_vertical : IsSmoothVectorField ℝ³ vertical :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

theorem vertical_ne_zero (x : ℝ³) : vertical x ≠ 0 := fun h => by
  have := congrArg (fun v : ℝ³ => v 2) (show (!₂[0, 0, 1] : ℝ³) = 0 from h)
  simp at this

/-- The (pL)-immersion `(figureEight c, ∂_z)` of `ℝ³`. For `c = 1` and `c = -1` it is the corner
`figureEightCube.vertex ∅`, resp. `figureEightCube.vertex {0}`, of the witness crossing change. -/
def figureEightCorner (c : ℝ) : (LoopCategory.pseudoLegendrian ℝ³).Immersion :=
  ⟨(figureEight c, vertical), isImmersedLoop_figureEight c,
    ⟨⟨isSmoothVectorField_vertical, vertical_ne_zero⟩, linearIndependent_figureEight_vertical c⟩⟩

end LegendrianSanity

open LegendrianSanity in
/-- A (pL)-pair exists in `ℝ³`: the round unit circle with the vertical field `∂_z`.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem exists_pseudoLegendrianPair_euclidean : Nonempty (PseudoLegendrianPair ℝ³) :=
  ⟨⟨⟨(roundCircle, vertical), isImmersedLoop_roundCircle,
    ⟨contMDiff_vectorSpace_iff_contDiff.2 contDiff_const, fun x h => by
      have := congrArg (fun v : ℝ³ => v 2) (show (!₂[0, 0, 1] : ℝ³) = 0 from h)
      simp at this⟩, linearIndependent_roundCircle_vertical⟩, injOn_roundCircle⟩⟩

open LegendrianSanity in
/-- The integrable form `dz` on `ℝ³` is not a contact form: the constant fields `∂_x`, `∂_y` lie
in `ker dz`, are independent, and have Lie bracket `0`.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem not_contactForm_dz :
    ¬ ∃ ξ : ContactForm ℝ³, ∀ (x : ℝ³) (v : TangentSpace (𝓡 3) x),
      ξ.toFun x v = (show ℝ³ from v) 2 := by
  rintro ⟨ξ, hξ⟩
  have h := ξ.contact (constField !₂[1, 0, 0]) (constField !₂[0, 1, 0])
    (isSmoothVectorField_constField _) (isSmoothVectorField_constField _)
    (fun x => by rw [hξ]; simp [constField]) (fun x => by rw [hξ]; simp [constField]) 0
    linearIndependent_e₀_e₁
  rw [mlieBracket_constField, map_zero] at h
  exact h rfl

open LegendrianSanity in
/-- The standard form `dz - y dx` on `ℝ³` is a contact form: along `ker α`,
`α [X, Y] = X₁ Y₀ - X₀ Y₁ ≠ 0` for independent `X`, `Y`.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
theorem exists_contactForm_std :
    ∃ ξ : ContactForm ℝ³, ∀ (x : ℝ³) (v : TangentSpace (𝓡 3) x),
      ξ.toFun x v = (show ℝ³ from v) 2 - x 1 * (show ℝ³ from v) 0 := by
  refine ⟨⟨stdAlpha, fun X hX => ?_, fun x h => ?_, fun X Y hX hY hXα hYα x hind => ?_⟩,
    stdAlpha_apply⟩
  · have hc := contDiff_of_isSmoothVectorField hX
    refine contMDiff_iff_contDiff.2 ?_
    have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp hc
    have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp hc
    have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff (n := ∞)
    convert h2.sub (h1.mul h0) using 1
    funext y; exact stdAlpha_apply y (X y)
  · have h' : stdAlpha x !₂[0, 0, 1] = 0 := by rw [h]; rfl
    simp [stdAlpha_apply] at h'
  · have hx := stdAlpha_fderiv (contDiff_of_isSmoothVectorField hX) hXα x (Y x)
    have hy := stdAlpha_fderiv (contDiff_of_isSmoothVectorField hY) hYα x (X x)
    rw [mlieBracket_eq]
    exact stdAlpha_bracket_ne_zero (hXα x) (hYα x) hx hy hind

/-- A field positively transverse to `ξ` is transverse to every immersed `ξ`-Legendrian loop.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
theorem legendrian_transverse (ξ : ContactForm W) (v : (x : W) → TangentSpace (𝓡 3) x)
    (hpos : ∀ x, 0 < ξ.toFun x (v x)) (γ : ℝ → W) (hγ : IsImmersedLoop W γ)
    (hL : ∀ t, ξ.toFun (γ t) (loopVelocity γ t) = 0) (t : ℝ) :
    LinearIndependent ℝ ![(loopVelocity γ t : ℝ³), (v (γ t) : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := congrArg (ξ.toFun (γ t)) hab
  simp only [map_add, map_smul, smul_eq_mul, map_zero, hL t, mul_zero, zero_add] at h1
  have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right (hpos _).ne'
  subst hb
  rw [zero_smul, add_zero, smul_eq_zero] at hab
  exact ⟨hab.resolve_right (hγ.immersion t), rfl⟩

/-- A loop framed by its own velocity is not a framed knot: a framing is nowhere tangent.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
theorem not_framed_isObject_velocity (γ : ℝ → W) :
    ¬ (LoopCategory.framed W).IsObject γ fun t => (loopVelocity γ t : ℝ³) := fun h =>
  one_ne_zero (LinearIndependent.pair_iff.1 (h.2.2 0) 1 (-1) (by
    simp only [one_smul, neg_smul, add_neg_cancel])).1

open LegendrianSanity in
/-- `f₁` on Legendrian isotopy classes does not depend on the positively transverse field: the
fields `(1 - s) v + s v'`, `s ∈ [0, 1]`, are positively transverse, so `(K, v)` and `(K, v')` are
(pL)-isotopic.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
theorem f₁_indep (ξ : ContactForm W) (v v' : (x : W) → TangentSpace (𝓡 3) x)
    (hv : IsSmoothVectorField W v) (hv' : IsSmoothVectorField W v')
    (hpos : ∀ x, 0 < ξ.toFun x (v x)) (hpos' : ∀ x, 0 < ξ.toFun x (v' x)) :
    (LoopCategory.Hom.legendrianToPseudoLegendrian ξ v hv hpos).mapIsotopyClass =
      (LoopCategory.Hom.legendrianToPseudoLegendrian ξ v' hv' hpos').mapIsotopyClass := by
  funext K
  induction K using Quot.ind with | mk K => ?_
  obtain ⟨⟨⟨γ, d⟩, hγ, hL⟩, hinj⟩ := K
  let c : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one s
  have hc : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  let w : ℝ → (x : W) → TangentSpace (𝓡 3) x := fun s x => (1 - c s) • v x + c s • v' x
  have hw : ∀ s, IsSmoothVectorField W (w s) := fun s =>
    ContMDiff.add_section (ContMDiff.const_smul_section hv) (ContMDiff.const_smul_section hv')
  have hwpos : ∀ s x, 0 < ξ.toFun x (w s x) := fun s x => by
    simp only [w, map_add, map_smul, smul_eq_mul]
    have hm := lt_min (hpos x) (hpos' x)
    obtain ⟨h0, h1⟩ := hc s
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (ξ.toFun x (v x)) (ξ.toFun x (v' x)))
      (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left (min_le_right (ξ.toFun x (v x))
      (ξ.toFun x (v' x))) h0]
  apply Quot.sound
  refine ⟨fun _ => γ, fun p => w (p 0), ⟨⟨hγ.smooth.comp contDiff_snd.contMDiff, fun _ => hγ⟩,
    fun p => (LoopCategory.Hom.legendrianToPseudoLegendrian ξ (w (p 0)) (hw _)
      (hwpos _)).isObject γ d hγ hL, ?_⟩, fun _ => hinj, ?_, ?_⟩
  · exact continuous_tangent_combination
      (continuous_const.sub (hcc.comp ((continuous_apply 0).comp continuous_fst)))
      (hcc.comp ((continuous_apply 0).comp continuous_fst)) continuous_snd hv.continuous
      hv'.continuous
  · refine Prod.ext rfl (funext fun x => ?_)
    show (1 - c 0) • v x + c 0 • v' x = v x
    simp only [c, projIcc_left, sub_zero, one_smul, zero_smul, add_zero]
  · refine Prod.ext rfl (funext fun x => ?_)
    show (1 - c 1) • v x + c 1 • v' x = v' x
    simp only [c, projIcc_right, sub_self, one_smul, zero_smul, zero_add]

omit [IsManifold (𝓡 3) ∞ W] in
/-- Constant invariants have order `0`.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
theorem const_mem_finiteTypeFiltration_zero (C : LoopCategory W) (α : C.HomotopyImmersionClass)
    (c : ℤ) : (fun _ => c) ∈ C.finiteTypeFiltration α ℤ 0 := by
  intro m hm Q h
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [← Finset.sum_mul, ← Finset.powerset_univ,
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_mul]

omit [IsManifold (𝓡 3) ∞ W] in
/-- The order filtration is increasing: `Fₙ(α) ⊆ Fₙ₊ₖ(α)`.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
theorem finiteTypeFiltration_mono (C : LoopCategory W) (α : C.HomotopyImmersionClass) (R : Type*)
    [CommRing R] {n n' : ℕ} (hn : n ≤ n') :
    C.finiteTypeFiltration α R n ≤ C.finiteTypeFiltration α R n' :=
  fun _ hv m hm Q h => hv m (lt_of_le_of_lt hn hm) Q h

omit [IsManifold (𝓡 3) ∞ W] in
/-- A forgetting map pulls invariants of order `≤ n` on `f(α)` back to invariants of order `≤ n`
on `α`; so `f*` maps `F(f α)` to `F(α)`.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
theorem pullback_mem_finiteTypeFiltration {C D : LoopCategory W} (f : C.Hom D)
    (α : C.HomotopyImmersionClass) (R : Type*) [CommRing R] (n : ℕ) {v}
    (hv : v ∈ D.finiteTypeFiltration (f.mapHomotopyClass α) R n) :
    f.pullback α R v ∈ C.finiteTypeFiltration α R n := by
  intro m hm Q h
  let Q' : D.ResolutionCube m := ⟨Q.Φ, fun p => f.map (Q.Φ p) (Q.δ p),
    ⟨Q.admissible.1, fun p => f.isObject _ _ (Q.admissible.1.2 p) (Q.admissible.2.1 p),
      f.isContinuousFamily m Q.Φ Q.δ Q.admissible⟩, Q.dbl, Q.dbl_mem, Q.double_iff, Q.distinct,
    Q.transverse⟩
  have h' : ∀ S, (Q'.vertex S).homotopyClass = f.mapHomotopyClass α := fun S => by
    rw [← h S]; rfl
  exact hv m hm Q' h'

omit [IsManifold (𝓡 3) ∞ W] in
/-- No collapse of the order filtration: a family whose hyperplanes all cross the same double
point, the product height `Φ p = Ψ (p₀ p₁)` of a single crossing change `Ψ`, is not a cube of
resolutions (at `p = 0` its `p₀`-derivative vanishes, so the crossing is not transverse). Such
product cubes have alternating sum `2 (v K₊ - v K₋)` and would force `Fₙ(α) = F₀(α)` over `ℤ`.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
theorem resolutionCube_ne_productHeight (C : LoopCategory W) (Ψ : (Fin 1 → ℝ) → ℝ → W)
    (Q : C.ResolutionCube 2) : Q.Φ ≠ fun p => Ψ fun _ => p 0 * p 1 := by
  intro hQ
  have h := Q.transverse 0 0 rfl
  have hconst : ∀ a, (fun s => Q.Φ (update 0 0 s) a) = fun _ => Ψ (fun _ => 0) a := fun a => by
    funext s
    rw [hQ]
    simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide), Pi.zero_apply, mul_zero]
  have hz : ∀ x : W, loopVelocity (fun _ : ℝ => x) 0 = 0 := fun x => by
    rw [loopVelocity, mfderiv_const]; rfl
  rw [hconst, hconst, hz, hz] at h
  exact h.ne_zero 2 (sub_self _)

open LegendrianSanity in
/-- Test, part 1: the two corners `(figureEight (± 1), ∂_z)` of the figure-eight crossing change
lie in one (pL)-homotopy immersion class, through the family `p ↦ figureEight (1 - 2 p₀)`
(the crossing-change family reparametrised; the (pL) family condition is plain continuity).
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
theorem figureEight_corners_homotopic :
    (Quot.mk _ (figureEightCorner 1) :
        (LoopCategory.pseudoLegendrian ℝ³).HomotopyImmersionClass) =
      Quot.mk _ (figureEightCorner (-1)) := by
  refine Quot.sound ⟨fun p => figureEight (1 - 2 * p 0), fun _ => vertical,
    ⟨⟨contDiff_figureEight_family.contMDiff, fun p => isImmersedLoop_figureEight _⟩,
      fun p => (figureEightCorner _).2.2, isSmoothVectorField_vertical.continuous.comp
        continuous_snd⟩, ?_, ?_⟩ <;>
    norm_num [figureEightCorner]

section Torsion

universe u

open Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
  [IsManifold J ∞ X] {P P' : PseudoLegendrianPair W} {j j' : X → W} {T : TriangulationB X}
  [cw : CWComplex (univ : Set X)] [fin : CWComplex.Finite (univ : Set X)]
  {o : AlgebraicTopology.HomologyOrientation X}
  {q q' : CWComplex.MaximalAbelianTorsionSanity.QH X}

/-- The torsion changes sign with the homology orientation of the exterior.
Catalogue: qt-con-reidemeister-turaev-torsion-of-pl-knots. -/
theorem PseudoLegendrianTorsion.neg (h : PseudoLegendrianTorsion J P j T o q) :
    PseudoLegendrianTorsion J P j T (-o) (-q) := by
  obtain ⟨u, hu, e, hj, hc, hq⟩ := h
  exact ⟨u, hu, e, hj, hc, CWComplex.MaximalAbelianTorsionSanity.neg e o q hq⟩

/-- The torsion lifts the Alexander invariant of the knot: whatever the fields are, the torsions of
two (pL)-pairs with the same exterior differ by an element of its first homology group.
Catalogue: qt-con-reidemeister-turaev-torsion-of-pl-knots. -/
theorem PseudoLegendrianTorsion.exists_eq_mul [ConnectedSpace X]
    (h : PseudoLegendrianTorsion J P j T o q) (h' : PseudoLegendrianTorsion J P' j' T o q') :
    ∃ g : Multiplicative (CWComplex.MaximalAbelianTorsionSanity.H₁ X),
      q' = algebraMap _ _ (MonoidAlgebra.of ℤ _ g) * q := by
  obtain ⟨u, hu, e, -, -, hq⟩ := h
  obtain ⟨u', hu', e', -, -, hq'⟩ := h'
  obtain ⟨g, rfl⟩ := CWComplex.EulerStructure.exists_vadd_eq e e'
  exact ⟨.ofAdd g, (CWComplex.MaximalAbelianTorsionSanity.existsUnique _ o).unique hq'
    (CWComplex.MaximalAbelianTorsionSanity.vadd g e o q hq)⟩

/-- A (pL)-pair in `ℝ³` has no torsion: the exterior of its knot is not compact.
Catalogue: qt-con-reidemeister-turaev-torsion-of-pl-knots. -/
theorem not_pseudoLegendrianTorsion_euclidean {P : PseudoLegendrianPair ℝ³} {j : X → ℝ³} :
    ¬ PseudoLegendrianTorsion J P j T o q := by
  rintro ⟨_, _, _, ⟨K, U, _, -, -, ⟨hj, -, -, hr⟩, -⟩, -⟩
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace X := T.toHomeomorph.compactSpace
  have h : IsCompact (U.closedTube ∪ range j) :=
    U.isCompact_closedTube.union (isCompact_range hj.continuous)
  refine noncompact_univ ℝ³ (h.of_isClosed_subset isClosed_univ fun x _ => ?_)
  by_contra hx
  rw [hr] at hx
  refine hx (Or.inr fun h' => hx (Or.inl ?_))
  obtain ⟨i, hi⟩ := mem_iUnion.1 h'
  exact mem_iUnion.2 ⟨i, image_mono (prod_mono_right Metric.ball_subset_closedBall) hi⟩

end Torsion

namespace ComplementaryLemmas.HopfExterior

open ThreeSphere
open Topology.CWComplex.MaximalAbelianTorsionSanity (H₁ QH)

/-- The great circle `z₂ = 0` of the 3-sphere with the Hopf field `x ↦ x j` is a (pL)-pair. -/
def hopfPair : PseudoLegendrianPair S3 :=
  ⟨⟨(coreLoop, hopfField), ⟨contMDiff_coreLoop, coreLoop_add_one, fun t h =>
    (linearIndependent_coreLoop t).ne_zero 0 h⟩, ⟨contMDiff_hopfField, hopfField_ne_zero⟩,
      linearIndependent_coreLoop⟩, injOn_coreLoop⟩

/-- The exterior of the great circle is a solid torus, on which the Hopf field, turned outwards
along the boundary, is the field that runs backwards along the circle. -/
theorem isExteriorField_hopfPair :
    IsExteriorField solidModel hopfPair exteriorMap backwardField :=
  ⟨Knot.SphereTube.greatCircle, Knot.SphereTube.tube 0, middleField, greatCircle_eq_coreLoop,
    fun t w _ => linearIndependent_hopfField (t, w),
    ⟨isEmbedding_exteriorMap, contMDiff_exteriorMap, injective_mfderiv_exteriorMap,
      range_exteriorMap⟩, continuous_middleField,
    fun x t w => mfderiv_middleField_of_norm_eq_one x t w,
    fun x => ⟨not_sameRay_neg_hopfField x, not_sameRay_neg_middleField x⟩⟩

/-- The simplices of the triangulation are the cells of the solid torus. -/
local instance : Topology.CWComplex (univ : Set SolidTorus) := solidTriangulation.cwComplex

local instance : Topology.CWComplex.Finite (univ : Set SolidTorus) :=
  solidTriangulation.finite_cwComplex

/-- An example: the pair of the great circle and the Hopf field has a torsion.
Catalogue: qt-con-reidemeister-turaev-torsion-of-pl-knots. -/
theorem exists_pseudoLegendrianTorsion_hopfPair :
    ∃ (o : AlgebraicTopology.HomologyOrientation SolidTorus) (q : QH SolidTorus),
      PseudoLegendrianTorsion solidModel hopfPair exteriorMap solidTriangulation o q := by
  obtain ⟨o⟩ := AlgebraicTopology.nonempty_homologyOrientation SolidTorus
  obtain ⟨g⟩ := nonempty_homology_addEquiv
  obtain ⟨e, he⟩ := exists_isCanonical_backwardField
  obtain ⟨q, hq, -⟩ := exists_isMaximalAbelianTorsion_solid e o g
  exact ⟨o, q, backwardField, isRelativeVectorField_backwardField, e, isExteriorField_hopfPair, he,
    hq⟩

/-- The torsion of an unknot of the 3-sphere is `± t ^ k / (t - 1)`, whatever the field is, where
`t` generates the first homology group of the exterior.
Catalogue: qt-con-reidemeister-turaev-torsion-of-pl-knots. -/
theorem exists_mul_sub_one_eq {P : PseudoLegendrianPair S3} {j : SolidTorus → S3}
    {o : AlgebraicTopology.HomologyOrientation SolidTorus} {q : QH SolidTorus}
    (h : PseudoLegendrianTorsion solidModel P j solidTriangulation o q) (g : H₁ SolidTorus ≃+ ℤ) :
    ∃ (s : ℤˣ) (k : ℤ),
      q * algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm 1)) - 1) =
        algebraMap _ _ ((s : ℤ) • MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm k))) := by
  obtain ⟨_, _, _, -, -, hq⟩ := h
  exact (ne_zero_and_exists_mul_sub_one_eq g
    (fun _ _ _ _ => contractibleSpace_maximalAbelian) hq).2

end ComplementaryLemmas.HopfExterior

namespace LegendrianSanity

/-- The standard contact form `α = dz - y dx` on `ℝ³`: along `ξ = ker α`,
`α [X, Y] = X₁ Y₀ - X₀ Y₁ ≠ 0` for independent `X`, `Y` in `ξ`.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def stdContactForm_prepWitness : ContactForm ℝ³ where
  toFun := stdAlpha
  smooth X hX := by
    have hc := contDiff_of_isSmoothVectorField hX
    refine contMDiff_iff_contDiff.2 ?_
    have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp hc
    have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp hc
    have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff (n := ∞)
    convert h2.sub (h1.mul h0) using 1
    funext y; exact stdAlpha_apply y (X y)
  ne_zero x h := by
    have h' : stdAlpha x !₂[0, 0, 1] = 0 := by rw [h]; rfl
    simp [stdAlpha_apply] at h'
  contact X Y hX hY hXα hYα x hind := by
    have hx := stdAlpha_fderiv (contDiff_of_isSmoothVectorField hX) hXα x (Y x)
    have hy := stdAlpha_fderiv (contDiff_of_isSmoothVectorField hY) hYα x (X x)
    rw [mlieBracket_eq]
    exact stdAlpha_bracket_ne_zero (hXα x) (hYα x) hx hy hind

/-- The (pL) knot category of `ℝ³`: knots with a nonsingular vector field on `ℝ³` transverse to
them.
Catalogue: qt-def-pseudo-legendrian-pairs-and-pseudo-legendrian-isotopy. -/
def pseudoLegendrianR3_prepWitness : LoopCategory ℝ³ := LoopCategory.pseudoLegendrian ℝ³

theorem stdAlpha_vertical_pos_prep (x : ℝ³) :
    0 < stdContactForm_prepWitness.toFun x (vertical x) := by
  show 0 < stdAlpha x (!₂[0, 0, 1] : ℝ³)
  simp [stdAlpha_apply]

/-- The forgetting map `f₁` for the standard contact structure of `ℝ³`: a Legendrian knot `K` goes to the (pL)-knot `(K, ∂_z)`, `∂_z` positively transverse to
`ξ_std = ker (dz - y dx)`.
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
def stdLegendrianToPseudoLegendrian_prepWitness :
    (LoopCategory.legendrian ℝ³ stdContactForm_prepWitness).Hom
      (LoopCategory.pseudoLegendrian ℝ³) :=
  LoopCategory.Hom.legendrianToPseudoLegendrian stdContactForm_prepWitness vertical
    isSmoothVectorField_vertical stdAlpha_vertical_pos_prep

end LegendrianSanity

namespace LegendrianSanity.CubePrep

theorem hasDerivAt_two_pi_mul (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * π)

theorem eq_zero_or_half_of_sin_eq_zero {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : sin (2 * π * s) = 0) : s = 0 ∨ s = 1 / 2 := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  have hn' : (n : ℝ) = 2 * s :=
    mul_right_cancel₀ pi_ne_zero (hn.trans (by ring : 2 * π * s = 2 * s * π))
  have h3 : (0 : ℝ) ≤ n := by rw [hn']; linarith [hs.1]
  have h4 : (n : ℝ) < 2 := by rw [hn']; linarith [hs.2]
  have h0 : (0 : ℤ) ≤ n := by exact_mod_cast h3
  have h2 : n < (2 : ℤ) := by exact_mod_cast h4
  interval_cases n
  · left; simp at hn'; linarith
  · right; simp at hn'; linarith

/-- `Φ p t = (sin 2πt, sin 4πt, p₀ cos 2πt)`: the plane figure eight lifted to heights `±p₀` at
its two branches over the double point `t = 0, 1/2`. -/
def cubeLoop (p : Fin 1 → ℝ) (t : ℝ) : ℝ³ :=
  !₂[sin (2 * π * t), sin (4 * π * t), p 0 * cos (2 * π * t)]

/-- The velocity of `cubeLoop p` at `t`. -/
def cubeVelocity (p : Fin 1 → ℝ) (t : ℝ) : ℝ³ :=
  !₂[cos (2 * π * t) * (2 * π), cos (4 * π * t) * (4 * π), p 0 * (-sin (2 * π * t) * (2 * π))]

theorem cubeLoop_hasDerivAt (p : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (cubeLoop p) (cubeVelocity p t) t := by
  have h4 : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  exact hasDerivAt_vec (hasDerivAt_two_pi_mul t).sin h4.sin
    ((hasDerivAt_two_pi_mul t).cos.const_mul (p 0))

theorem contDiff_cubeLoop : ContDiff ℝ ∞ (uncurry cubeLoop) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [cubeLoop, uncurry] <;> fun_prop

theorem linearIndependent_cubeVelocity_vertical (p : Fin 1 → ℝ) (t : ℝ) :
    LinearIndependent ℝ ![cubeVelocity p t, (!₂[0, 0, 1] : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  have h2 := congrArg (fun v : ℝ³ => v 2) hab
  simp [cubeVelocity] at h0 h1 h2
  have ha : a = 0 := by
    by_contra ha
    refine not_cos_eq_zero_and t ⟨?_, ?_⟩
    · rcases h0 with h0 | h0
      · exact absurd h0 ha
      · simpa [pi_ne_zero] using h0
    · rcases h1 with h1 | h1
      · exact absurd h1 ha
      · simpa [pi_ne_zero] using h1
  subst ha
  simpa using h2

theorem cubeLoop_eq_iff {p : Fin 1 → ℝ} {s t : ℝ} :
    cubeLoop p s = cubeLoop p t ↔ sin (2 * π * s) = sin (2 * π * t) ∧
      sin (4 * π * s) = sin (4 * π * t) ∧ p 0 * cos (2 * π * s) = p 0 * cos (2 * π * t) := by
  constructor
  · intro h
    exact ⟨by simpa [cubeLoop] using congrArg (fun v : ℝ³ => v 0) h,
      by simpa [cubeLoop] using congrArg (fun v : ℝ³ => v 1) h,
      by simpa [cubeLoop] using congrArg (fun v : ℝ³ => v 2) h⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [cubeLoop, h0, h1, h2]

theorem injOn_cubeLoop {p : Fin 1 → ℝ} (hp : p 0 ≠ 0) : InjOn (cubeLoop p) (Ico 0 1) := by
  intro s hs t ht h
  obtain ⟨h0, -, h2⟩ := cubeLoop_eq_iff.1 h
  exact eq_of_sin_cos_eq hs ht h0 (mul_left_cancel₀ hp h2)

theorem linearIndependent_cubeVelocity_crossing (p : Fin 1 → ℝ) :
    LinearIndependent ℝ ![cubeVelocity p 0, cubeVelocity p (1 / 2)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  have e1 : 2 * π * 2⁻¹ = π := by ring
  have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
  simp [cubeVelocity, e1, e2] at h0 h1
  have hπ := pi_pos
  constructor <;> nlinarith

theorem cubeLoop_double_unique {p : Fin 1 → ℝ} {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) (hab : a < b) (h : cubeLoop p a = cubeLoop p b) :
    a = 0 ∧ b = 1 / 2 := by
  obtain ⟨h0, h1, -⟩ := cubeLoop_eq_iff.1 h
  rw [show 4 * π * a = 2 * (2 * π * a) by ring, show 4 * π * b = 2 * (2 * π * b) by ring,
    sin_two_mul, sin_two_mul, ← h0] at h1
  have hc : sin (2 * π * a) * (cos (2 * π * a) - cos (2 * π * b)) = 0 := by linarith
  rcases mul_eq_zero.1 hc with hs | hc
  · have hs' : sin (2 * π * b) = 0 := h0 ▸ hs
    rcases eq_zero_or_half_of_sin_eq_zero ha hs with rfl | rfl <;>
      rcases eq_zero_or_half_of_sin_eq_zero hb hs' with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · norm_num at hab
    · exact absurd hab (lt_irrefl _)
  · exact absurd (eq_of_sin_cos_eq ha hb h0 (by linarith)) hab.ne

theorem linearIndependent_cubeCrossing_param {p : Fin 1 → ℝ} (hp : p 0 = 0) :
    LinearIndependent ℝ ![cubeVelocity p 0, cubeVelocity p (1 / 2),
      (!₂[0, 0, cos (2 * π * 0)] : ℝ³) - !₂[0, 0, cos (2 * π * (1 / 2))]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : ℝ³ => v 0) hg
  have h1 := congrArg (fun v : ℝ³ => v 1) hg
  have h2 := congrArg (fun v : ℝ³ => v 2) hg
  have e1 : 2 * π * 2⁻¹ = π := by ring
  have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
  simp [Fin.sum_univ_three, cubeVelocity, e1, e2, hp] at h0 h1 h2
  have hπ := pi_pos
  intro i; fin_cases i <;> simp <;> nlinarith

theorem cubeLoop_velocity (p : Fin 1 → ℝ) (t : ℝ) :
    loopVelocity (cubeLoop p) t = cubeVelocity p t :=
  loopVelocity_eq (cubeLoop_hasDerivAt p t)

theorem isImmersedLoop_cubeLoop (p : Fin 1 → ℝ) : IsImmersedLoop ℝ³ (cubeLoop p) where
  smooth := by
    have := contDiff_cubeLoop.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞
      fun t : ℝ => (p, t))
    exact contMDiff_iff_contDiff.2 this
  periodic t := by
    simp only [cubeLoop, mul_add, mul_one,
      show 4 * π = 2 * π + 2 * π by ring, ← add_assoc, sin_add_two_pi, cos_add_two_pi]
  immersion t h := by
    rw [cubeLoop_velocity] at h
    exact (linearIndependent_cubeVelocity_vertical p t).ne_zero 0 h

/-- The `p₀`-velocity of the cube loop at `t`: `∂_{p₀} Φ p t = (0, 0, cos 2πt)`. -/
theorem cubeLoop_paramVelocity (p : Fin 1 → ℝ) (t : ℝ) :
    loopVelocity (fun s => cubeLoop (update p 0 s) t) 0 = (!₂[0, 0, cos (2 * π * t)] : ℝ³) := by
  have h : (fun s => cubeLoop (update p 0 s) t) =
      fun s => !₂[sin (2 * π * t), sin (4 * π * t), s * cos (2 * π * t)] := by
    funext s; simp only [cubeLoop, update_self]
  have hd := hasDerivAt_vec (hasDerivAt_const (0 : ℝ) (sin (2 * π * t)))
    (hasDerivAt_const (0 : ℝ) (sin (4 * π * t)))
    ((hasDerivAt_id' (0 : ℝ)).mul_const (cos (2 * π * t)))
  rw [one_mul] at hd
  rw [h]
  exact loopVelocity_eq hd

end LegendrianSanity.CubePrep

namespace LegendrianSanity

open CubePrep in
/-- The crossing-change cube of the figure-eight singular unknot in the (pL) category of `ℝ³`,
decorated by the vertical field `∂_z`: one double point, at `(0, 1/2)`, crossed transversally
in `p₀`; its two corners are the two resolutions.
Catalogue: qt-def-c-homotopy-immersion-class-and-its-set-of-finite-type-invari. -/
def figureEightCube_prepWitness : (LoopCategory.pseudoLegendrian ℝ³).ResolutionCube 1 where
  Φ := cubeLoop
  δ _ := vertical
  admissible :=
    ⟨⟨contDiff_cubeLoop.contMDiff, isImmersedLoop_cubeLoop⟩,
      fun p => ⟨⟨isSmoothVectorField_vertical, vertical_ne_zero⟩, fun t => by
        rw [cubeLoop_velocity]; exact linearIndependent_cubeVelocity_vertical p t⟩,
      isSmoothVectorField_vertical.continuous.comp continuous_snd⟩
  dbl _ _ := (0, 1 / 2)
  dbl_mem _ _ _ := ⟨le_rfl, by norm_num, by norm_num⟩
  double_iff p a ha b hb hab := by
    constructor
    · intro h
      by_cases hp : p 0 = 0
      · obtain ⟨rfl, rfl⟩ := cubeLoop_double_unique ha hb hab h
        exact ⟨0, hp, rfl⟩
      · exact absurd (injOn_cubeLoop hp ha hb h) hab.ne
    · rintro ⟨i, hi, hd⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      have e1 : 2 * π * 2⁻¹ = π := by ring
      have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
      refine cubeLoop_eq_iff.2 ⟨?_, ?_, ?_⟩ <;> simp [e1, e2, hi]
  distinct _ i j _ _ hij := absurd (Subsingleton.elim i j) hij
  transverse p i hi := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [cubeLoop_velocity, cubeLoop_velocity, cubeLoop_paramVelocity, cubeLoop_paramVelocity]
    exact linearIndependent_cubeCrossing_param hi

end LegendrianSanity

open LegendrianSanity in
/-- Legendrian knots carry the trivial decoration, so every family of Legendrian loops is a
continuous family of decorations: catches a Legendrian category whose family condition rejects
the trivial decorations (no Legendrian isotopy at all, so `f₁` acts on knots, not classes).
Catalogue: qt-con-forgetting-maps-between-legendrian-pseudo-legendrian-and-fra. -/
theorem legendrian_isContinuousFamily_std :
    (LoopCategory.legendrian ℝ³ stdContactForm_prepWitness).IsContinuousFamily 1
      (fun _ => roundCircle) fun _ => () :=
  trivial

