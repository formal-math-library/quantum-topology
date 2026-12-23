import Canon.Skein.WRT.AMU
import Mathlib.Analysis.Convex.Contractible

namespace SurgeryWidening

open scoped Manifold

/-- The unit circle `S¹ ⊂ ℂ`, a one-component link in the plane.
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
def unitCircleLink : SurfaceLink 𝓘(ℝ, ℂ) ℂ where
  ι := Unit
  toFun _ := ⟨fun θ => (θ : ℂ), continuous_subtype_val⟩
  injective := by
    rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, φ⟩ h
    exact Prod.ext rfl (Circle.ext h)
  mem_interior _ _ := by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _

/-- The collar `N(θ, t) = (t + 1/2) θ` of the unit circle: the closed annulus
`1/2 ≤ |z| ≤ 3/2`, with core `N(θ, 1/2) = θ`.
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
noncomputable def unitCircleCollar : unitCircleLink.Collar where
  toFun _ := ⟨fun x => ((((x.2 : ℝ) + 1 / 2 : ℝ)) : ℂ) * (x.1 : ℂ),
    (Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_snd).add
      continuous_const)).mul (continuous_subtype_val.comp continuous_fst)⟩
  injective := by
    rintro ⟨⟨⟩, θ, t⟩ ⟨⟨⟩, φ, s⟩ h
    simp only [ContinuousMap.coe_mk] at h
    have ht0 : (0 : ℝ) < (t : ℝ) + 1 / 2 := by linarith [unitInterval.nonneg t]
    have hs0 : (0 : ℝ) < (s : ℝ) + 1 / 2 := by linarith [unitInterval.nonneg s]
    have hn := congrArg norm h
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg hs0.le] at hn
    have hts : t = s := Subtype.ext (by linarith)
    subst hts
    have hne : ((((t : ℝ) + 1 / 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    have hθ := mul_left_cancel₀ hne h
    rw [Circle.coe_inj] at hθ
    rw [hθ]
  core _ θ := by
    simp only [ContinuousMap.coe_mk, unitCircleLink]
    norm_num
    rfl

/-- The surgery exterior of the unit circle in `ℂ`, evaluated: the centre `0` is kept (it lies
off the open annulus `1/2 < |z| < 3/2`), the point `1` of the core is removed.
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
theorem zero_mem_one_not_mem_surgeryExterior :
    (0 : ℂ) ∈ SurfaceLink.surgeryExterior unitCircleCollar ∧
      (1 : ℂ) ∉ SurfaceLink.surgeryExterior unitCircleCollar := by
  constructor
  · simp only [SurfaceLink.surgeryExterior, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image,
      not_exists, not_and]
    rintro ⟨⟩ ⟨θ, t⟩ - h
    have ht0 : (0 : ℝ) < (t : ℝ) + 1 / 2 := by linarith [unitInterval.nonneg t]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 ht0.ne') (Circle.coe_ne_zero θ) h
  · simp only [SurfaceLink.surgeryExterior, Set.mem_compl_iff, not_not, Set.mem_iUnion,
      Set.mem_image]
    refine ⟨(), (1, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨?_, ?_⟩, ?_⟩
    · intro h
      have := congrArg Subtype.val h
      norm_num at this
    · intro h
      have := congrArg Subtype.val h
      norm_num at this
    · simp only [unitCircleCollar, ContinuousMap.coe_mk, Circle.coe_one]
      norm_num

/-- The source's hypothesis fails here: the unit circle is nullhomotopic in `ℂ`, so it is not a
multicurve.
Catalogue: qt-con-the-surgered-surface-with-marked-points. -/
theorem not_isMulticurve_unitCircleLink : ¬unitCircleLink.IsMulticurve := by
  intro h
  have hn := (id_nullhomotopic ℂ).comp_left (unitCircleLink.toFun ())
  rw [ContinuousMap.id_comp] at hn
  exact (h.1 ()).1 hn

end SurgeryWidening
