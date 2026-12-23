import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# Pillowcase coordinates on a four-holed sphere

The plane minus the points `((2m+1)π, (2n+1)π)`, modulo the translations by multiples of `4π` and
the point reflection in `(π, π)`, is a sphere with four points removed. A pillow map is such a
coordinate system of a piece of an oriented surface. Lines of rational slope that avoid the removed
points give simple closed curves, and the integral affine maps of determinant one fixing `(π, π)`
turn pillow maps into pillow maps.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

/-- Two points of the plane are the same point of the pillowcase. -/
def PillowRel (v w : ℝ × ℝ) : Prop :=
  ∃ m n : ℤ, (v.1 = w.1 + m * (4 * π) ∧ v.2 = w.2 + n * (4 * π)) ∨
    (v.1 = 2 * π - w.1 + m * (4 * π) ∧ v.2 = 2 * π - w.2 + n * (4 * π))

/-- The plane without the four removed points of the pillowcase and their images. -/
def pillowDomain : Set (ℝ × ℝ) := angleMap 1 ⁻¹' (punctured : Set Torus)

lemma isOpen_pillowDomain : IsOpen pillowDomain :=
  punctured.isOpen.preimage (contMDiff_angleMap 1).continuous

lemma mem_pillowDomain_iff {v : ℝ × ℝ} :
    v ∈ pillowDomain ↔ ∀ m n : ℤ, ¬(v.1 = (2 * m + 1) * π ∧ v.2 = (2 * n + 1) * π) := by
  rw [pillowDomain, mem_preimage, SetLike.mem_coe]
  show angleMap 1 v ≠ puncture ↔ _
  rw [puncture_eq_angleMap, Ne, angleMap_one_eq_iff]
  constructor
  · intro h m n ⟨h₁, h₂⟩
    exact h ⟨⟨m, by linarith⟩, n, by linarith⟩
  · rintro h ⟨⟨m, hm⟩, n, hn⟩
    exact h m n ⟨by linarith, by linarith⟩

/-- The affine map with linear part `!![a, b; c, d]` that fixes `(π, π)`. -/
def pillowAffine (a b c d : ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (π + a * (v.1 - π) + b * (v.2 - π), π + c * (v.1 - π) + d * (v.2 - π))

lemma contDiff_pillowAffine (a b c d : ℤ) : ContDiff ℝ ∞ (pillowAffine a b c d) := by
  unfold pillowAffine; fun_prop

lemma PillowRel.affine {v w : ℝ × ℝ} (h : PillowRel v w) (a b c d : ℤ) :
    PillowRel (pillowAffine a b c d v) (pillowAffine a b c d w) := by
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · refine ⟨a * m + b * n, c * m + d * n, .inl ⟨?_, ?_⟩⟩ <;>
      simp only [pillowAffine, h₁, h₂] <;> push_cast <;> ring
  · refine ⟨a * m + b * n, c * m + d * n, .inr ⟨?_, ?_⟩⟩ <;>
      simp only [pillowAffine, h₁, h₂] <;> push_cast <;> ring

lemma pillowAffine_inv {a b c d : ℤ} (h : a * d - b * c = 1) (v : ℝ × ℝ) :
    pillowAffine d (-b) (-c) a (pillowAffine a b c d v) = v := by
  have h' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  refine Prod.ext ?_ ?_ <;> simp only [pillowAffine, Int.cast_neg]
  · linear_combination (v.1 - π) * h'
  · linear_combination (v.2 - π) * h'

lemma mapsTo_pillowAffine {a b c d : ℤ} (h : a * d - b * c = 1) :
    MapsTo (pillowAffine a b c d) pillowDomain pillowDomain := by
  intro v hv
  rw [mem_pillowDomain_iff] at hv ⊢
  rintro m n ⟨h₁, h₂⟩
  refine hv (d * m - b * n) (-c * m + a * n) ?_
  rw [← pillowAffine_inv h v]
  simp only [pillowAffine] at h₁ h₂ ⊢
  rw [h₁, h₂]
  constructor <;> push_cast <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A pillow map: pillowcase coordinates of an open piece of an oriented surface. -/
structure IsPillowMap (o : ManifoldOrientation I F) (P : ℝ × ℝ → F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ P pillowDomain
  positive : ∀ v ∈ pillowDomain, PreservesOrientationAt planeManifoldOrientation o P v
  eq_iff : ∀ v ∈ pillowDomain, ∀ w ∈ pillowDomain, P v = P w ↔ PillowRel v w

/-- A path in the plane that is a simple closed curve of the pillowcase. -/
structure IsPillowPath (V : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  mem : ∀ t, V t ∈ pillowDomain
  periodic : ∀ t, PillowRel (V (t + 1)) (V t)
  injective : ∀ s t, PillowRel (V s) (V t) → ∃ k : ℤ, t = s + k
  immersion : ∀ t, deriv V t ≠ 0

variable {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}

namespace IsPillowMap

lemma mdifferentiableAt (hP : IsPillowMap o P) {v : ℝ × ℝ} (hv : v ∈ pillowDomain) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I P v :=
  (hP.smooth.contMDiffAt (isOpen_pillowDomain.mem_nhds hv)).mdifferentiableAt (by simp)

/-- An integral affine map of determinant one that fixes `(π, π)` keeps pillow maps. -/
theorem comp_affine (hP : IsPillowMap o P) {a b c d : ℤ} (h : a * d - b * c = 1) :
    IsPillowMap o (P ∘ pillowAffine a b c d) := by
  have hm := mapsTo_pillowAffine h
  refine ⟨hP.smooth.comp (contDiff_pillowAffine a b c d).contMDiff.contMDiffOn hm, fun v hv => ?_,
    fun v hv w hw => ⟨fun e => ?_, fun e =>
      (hP.eq_iff _ (hm hv) _ (hm hw)).2 (e.affine a b c d)⟩⟩
  · refine (hP.positive _ (hm hv)).comp ?_ (hP.mdifferentiableAt (hm hv))
      ((contDiff_pillowAffine a b c d).contMDiff.mdifferentiableAt (by simp))
    set L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ((a : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((c : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : HasFDerivAt (pillowAffine a b c d) L v := by
      refine (L.hasFDerivAt.add_const (pillowAffine a b c d 0)).congr_of_eventuallyEq
        (.of_forall fun w => ?_)
      refine Prod.ext ?_ ?_ <;> simp [pillowAffine, L] <;> ring
    show PreservesOrientation (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ v).toLinearMap _ _
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine (preservesOrientation_self_iff_det_pos L.toLinearMap planeOrientation).2 ?_
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
    have h' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
    linarith
  · have := ((hP.eq_iff _ (hm hv) _ (hm hw)).1 e).affine d (-b) (-c) a
    rwa [pillowAffine_inv h, pillowAffine_inv h] at this

/-- The simple closed curve of a pillow path. -/
def curve (hP : IsPillowMap o P) {V : ℝ → ℝ × ℝ} (h : IsPillowPath V) :
    SimpleClosedCurve I F where
  toFun := P ∘ V
  contMDiff_toFun := hP.smooth.comp_contMDiff h.smooth.contMDiff h.mem
  periodic t := (hP.eq_iff _ (h.mem _) _ (h.mem _)).2 (h.periodic t)
  injective_mod s t e := h.injective s t ((hP.eq_iff _ (h.mem _) _ (h.mem _)).1 e)
  immersion t := by
    intro h0
    rw [mfderiv_comp t (hP.mdifferentiableAt (h.mem t))
      ((h.smooth.differentiable (by simp) t).mdifferentiableAt)] at h0
    refine h.immersion t ((hP.positive _ (h.mem t)).bijective.1 ?_)
    rw [map_zero]
    refine Eq.trans ?_ h0
    show differential 𝓘(ℝ, ℝ × ℝ) I P (V t) (deriv V t) =
      differential 𝓘(ℝ, ℝ × ℝ) I P (V t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) V t (1 : ℝ))
    rw [mfderiv_eq_fderiv]
    exact congrArg _ (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := V) (x := t)).symm

lemma range_curve (hP : IsPillowMap o P) {V : ℝ → ℝ × ℝ} (h : IsPillowPath V) :
    (hP.curve h).range = range fun t => P (V t) := rfl

/-- Two pillow curves, in coordinates differing by an affine map, through the same points. -/
theorem range_curve_eq (hP : IsPillowMap o P) {a b c d : ℤ} (hM : a * d - b * c = 1)
    {V W : ℝ → ℝ × ℝ} (hV : IsPillowPath V) (hW : IsPillowPath W) {σ : ℝ → ℝ}
    (hσ : Surjective σ) (h : ∀ t, PillowRel (pillowAffine a b c d (V (σ t))) (W t)) :
    ((hP.comp_affine hM).curve hV).range = (hP.curve hW).range := by
  rw [range_curve, range_curve,
    show (fun t => (P ∘ pillowAffine a b c d) (V t)) = P ∘ pillowAffine a b c d ∘ V from rfl,
    ← hσ.range_comp]
  exact congrArg range (funext fun t =>
    (hP.eq_iff _ (mapsTo_pillowAffine hM (hV.mem _)) _ (hW.mem t)).2 (h t))

/-- A family of pillow paths gives an isotopy of their curves. -/
theorem curve_isIsotopic (hP : IsPillowMap o P) {W : ℝ × ℝ → ℝ × ℝ} (hW : ContDiff ℝ ∞ W)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsPillowPath fun t => W (u, t)) :
    (hP.curve (h 0 (left_mem_Icc.2 zero_le_one))).IsIsotopic
      (hP.curve (h 1 (right_mem_Icc.2 zero_le_one))) := by
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun s => hP.curve (h _ (hτ s)), ?_, funext fun t => ?_, ?_⟩
  · exact hP.smooth.comp_contMDiff (f := fun p : ℝ × ℝ => W (τ p.1, p.2))
      ((hW.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)).contMDiff.comp
          (contMDiff_fst.prodMk_space contMDiff_snd)) fun p => (h _ (hτ p.1)).mem p.2
  · show P (W (τ 0, t)) = P (W (0, t))
    simp [τ, Real.smoothTransition.zero]
  · simp [range_curve, τ, Real.smoothTransition.one]

end IsPillowMap

/-- The straight path of direction `(p, q)` through a point. -/
def linePath (v : ℝ × ℝ) (p q : ℤ) (t : ℝ) : ℝ × ℝ :=
  (v.1 + t * (4 * π * p), v.2 + t * (4 * π * q))

/-- A line of rational slope is a simple closed curve of the pillowcase if it misses the removed
points, that is, if its offset has the right parity. -/
theorem isPillowPath_linePath {v : ℝ × ℝ} {p q k : ℤ} (hpq : IsCoprime p q)
    (hk : q * v.1 - p * v.2 = k * π) (hodd : Odd (k + p + q)) :
    IsPillowPath (linePath v p q) := by
  obtain ⟨j, hj⟩ := hodd
  refine ⟨by unfold linePath; fun_prop, fun t => ?_, fun t => ⟨p, q, .inl ⟨?_, ?_⟩⟩,
    fun s t => ?_, fun t => ?_⟩
  · rw [mem_pillowDomain_iff]
    rintro m n ⟨h₁, h₂⟩
    simp only [linePath] at h₁ h₂
    have e : ((k - q * (2 * m + 1) + p * (2 * n + 1) : ℤ) : ℝ) * π = 0 := by
      push_cast; linear_combination (q : ℝ) * h₁ - (p : ℝ) * h₂ - hk
    have e' : k - q * (2 * m + 1) + p * (2 * n + 1) = 0 :=
      Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right Real.pi_ne_zero)
    have : 2 * (q * m - p * n + q - j) = 1 := by linarith
    omega
  · simp only [linePath]; ring
  · simp only [linePath]; ring
  · rintro ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> simp only [linePath] at h₁ h₂
    · obtain ⟨x, y, hxy⟩ := hpq
      refine ⟨-(x * m + y * n), ?_⟩
      have hxy' : (x : ℝ) * p + y * q = 1 := by exact_mod_cast hxy
      refine mul_left_cancel₀ (show (4 * π) ≠ 0 by positivity) ?_
      push_cast
      linear_combination -(x : ℝ) * h₁ - (y : ℝ) * h₂ + (4 * π * (s - t)) * hxy'
    · have e : ((2 * k - 2 * q + 2 * p - 4 * (q * m - p * n) : ℤ) : ℝ) * π = 0 := by
        push_cast; linear_combination (q : ℝ) * h₁ - (p : ℝ) * h₂ - 2 * hk
      have e' : 2 * k - 2 * q + 2 * p - 4 * (q * m - p * n) = 0 :=
        Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right Real.pi_ne_zero)
      have : 2 * (j - q - (q * m - p * n)) = -1 := by linarith
      omega
  · have hd : HasDerivAt (linePath v p q) (4 * π * p, 4 * π * q) t := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using ((hasDerivAt_id t).mul_const (4 * π * (p : ℝ))).const_add v.1
      · simpa using ((hasDerivAt_id t).mul_const (4 * π * (q : ℝ))).const_add v.2
    rw [hd.deriv]
    intro h0
    have : p = 0 ∧ q = 0 := by simpa [Prod.ext_iff, pi_ne_zero] using h0
    exact not_isCoprime_zero_zero (this.1 ▸ this.2 ▸ hpq)

/-- The four lines: the two axes and the two diagonals moved off the removed points. -/
theorem isPillowPath_axisLine : IsPillowPath (linePath (0, 0) 1 0) :=
  isPillowPath_linePath isCoprime_one_left (k := 0) (by simp) ⟨0, by norm_num⟩

theorem isPillowPath_crossLine : IsPillowPath (linePath (0, 0) 0 1) :=
  isPillowPath_linePath isCoprime_one_right (k := 0) (by simp) ⟨0, by norm_num⟩

theorem isPillowPath_risingLine : IsPillowPath (linePath (π, 0) 1 1) :=
  isPillowPath_linePath isCoprime_one_left (k := 1) (by simp) ⟨1, by norm_num⟩

theorem isPillowPath_fallingLine : IsPillowPath (linePath (π, 0) (-1) 1) :=
  isPillowPath_linePath isCoprime_one_right (k := 1) (by simp) ⟨0, by norm_num⟩

end Canon.QuantumCommutation
