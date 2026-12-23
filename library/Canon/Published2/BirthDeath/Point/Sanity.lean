import Canon.Lemmas.Links2.Morse.Line
import Canon.Lemmas.Links2.Morse.UnfoldingFamily
import Canon.Manifold.GenericMorsePath
import Canon.Published2.BirthDeath.Point
import Canon.Published2.BirthDeath.Unfolding

/-!
# Tests for birth–death points of a family of functions

The standard family has one birth–death point, at the origin and the parameter `0`.  A family that
has this form in some coordinates near a point has a birth–death point there.  The families
`x³ + t² x`, `x⁴ + t x` and `x³ + y³ + t x` have none at the origin, and a constant family has none.
-/

namespace Published2.BirthDeath.PointSanity

open Filter Topology
open scoped Manifold ContDiff

section Line

variable {G : ℝ → ℝ → ℝ} {s x : ℝ}

/-- On the line the conditions are those on the derivatives of the function of two variables. -/
theorem isBirthDeathPoint_real_iff (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2) :
    IsBirthDeathPoint 𝓘(ℝ, ℝ) G s x ↔ deriv (G s) x = 0 ∧ iteratedDeriv 2 (G s) x = 0 ∧
      iteratedDeriv 3 (G s) x ≠ 0 ∧ deriv (fun t => deriv (G t) x) s ≠ 0 := by
  have h1 : ContDiff ℝ ∞ (G s) := hG.comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => G q.1 q.2) (s, x) := by
    have := hG.contDiffAt.contMDiffAt (x := (s, x))
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  have h3 (v : ℝ) : iteratedDeriv 3 (fun r : ℝ => G s (x + r • v)) 0 =
      v ^ 3 * iteratedDeriv 3 (G s) x :=
    Morse.iteratedDeriv_three_line (h1.of_le (by norm_cast)) x v
  have h6 (v : ℝ) :
      deriv (fun t => fderiv ℝ (G t) x v) s = v * deriv (fun t => deriv (G t) x) s := by
    simp [fderiv_eq_smul_deriv]
  rw [IsBirthDeathPoint, and_iff_right h2, and_iff_right BoundarylessManifold.isInteriorPoint,
    Morse.isCriticalPoint_real_iff, and_iff_right (h1.differentiable (by simp) x)]
  simp only [mfderiv_eq_fderiv, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, id, h3, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨1, one_ne_zero, ?_⟩⟩
  · rintro ⟨v, hv, h7, h8, h9⟩
    exact ⟨(Morse.ker_chartHessian_real_eq_span_iff _ _ hv).1 h7, right_ne_zero_of_mul h8,
      right_ne_zero_of_mul (h6 v ▸ h9)⟩
  · exact ⟨(Morse.ker_chartHessian_real_eq_span_iff _ _ one_ne_zero).2 h.1, by simpa using h.2.1,
      (h6 1).trans_ne (by simpa using h.2.2)⟩

private theorem deriv_pow_add (m : ℕ) (c : ℝ) : deriv (fun x : ℝ => x ^ (m + 2) + c * x) 0 = c := by
  simpa using ((hasDerivAt_pow (m + 2) (0 : ℝ)).fun_add ((hasDerivAt_id' 0).const_mul c)).deriv

/-- The family `x³ + t x`. -/
theorem isBirthDeathPoint_cubic : IsBirthDeathPoint 𝓘(ℝ, ℝ) (fun t x => x ^ 3 + t * x) 0 0 := by
  rw [isBirthDeathPoint_real_iff (by fun_prop)]
  simp [deriv_pow_add]

/-- In the family `x³ + t² x` the derivative at the origin is of second order in `t`. -/
theorem not_isBirthDeathPoint_sq :
    ¬ IsBirthDeathPoint 𝓘(ℝ, ℝ) (fun t x => x ^ 3 + t ^ 2 * x) 0 0 := by
  rw [isBirthDeathPoint_real_iff (by fun_prop)]
  simp [deriv_pow_add]

/-- In the family `x⁴ + t x` the third derivative vanishes at the origin. -/
theorem not_isBirthDeathPoint_quartic :
    ¬ IsBirthDeathPoint 𝓘(ℝ, ℝ) (fun t x => x ^ 4 + t * x) 0 0 := by
  rw [isBirthDeathPoint_real_iff (by fun_prop)]
  simp

end Line

/-- In the family `x³ + y³ + t x` the kernel of the Hessian at the origin is a plane. -/
theorem not_isBirthDeathPoint_plane : ¬ IsBirthDeathPoint (𝓡 2)
    (fun t (p : EuclideanSpace ℝ (Fin 2)) => p 0 ^ 3 + p 1 ^ 3 + t * p 0) 0 0 := by
  have h1 (i : Fin 2) : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have h2 : (fun t (p : EuclideanSpace ℝ (Fin 2)) => p 0 ^ 3 + p 1 ^ 3 + t * p 0) =
      fun t p => ∑ i, (p i ^ 3 + (if i = 0 then t else 0) * p i) := by
    funext t p
    simp only [Fin.sum_univ_two]
    simp
    ring
  rw [h2]
  refine mt (isBirthDeathPoint_sum_coord_iff
    (h := fun t i x => x ^ 3 + (if i = 0 then t else 0) * x)
    (h' := fun t i x => 3 * x ^ 2 + if i = 0 then t else 0) (h'' := fun _ x => 6 * x)
    (h''' := fun _ => 6) ?_ ?_ ?_ ?_).1 ?_
  · refine ContDiff.contDiffAt (ContDiff.sum fun i _ => ((h1 i).pow 3).add (ContDiff.mul ?_ (h1 i)))
    split_ifs
    · exact contDiff_fst
    · exact contDiff_const
  · intro t i x
    simpa using (hasDerivAt_pow 3 x).fun_add ((hasDerivAt_id' x).const_mul (if i = 0 then t else 0))
  · intro i x
    refine (((hasDerivAt_pow 2 x).const_mul 3).add_const _).congr_deriv ?_
    norm_num
    ring
  · intro i
    simpa using (hasDerivAt_id' _).const_mul (6 : ℝ)
  · rintro ⟨-, j, hj, -⟩
    exact zero_ne_one (((hj 0).1 (by simp)).trans ((hj 1).1 (by simp)).symm)

section Unfolding

variable {n k : ℕ}

/-- The standard family has one birth–death point: the origin, at the parameter `0`.  A translation
of the parameter moves it, and a constant summand changes nothing. -/
theorem isBirthDeathPoint_unfolding_iff {a c s : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    IsBirthDeathPoint (𝓡 (n + 1)) (fun t y => c + unfolding n k (t - a) y) s x ↔
      s = a ∧ x = 0 :=
  BirthDeath.isBirthDeathPoint_unfolding_iff

end Unfolding

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {F : ℝ → M → ℝ} {s : ℝ} {x : M}

/-- A constant family has no birth–death point. -/
theorem not_isBirthDeathPoint_const (f : M → ℝ) : ¬ IsBirthDeathPoint I (fun _ => f) s x :=
  fun ⟨_, _, _, _, _, _, _, h⟩ => h (deriv_const s _)

/-- A birth–death point is a degenerate critical point. -/
theorem not_isNondegenerateCriticalPointB (h : IsBirthDeathPoint I F s x) :
    ¬ Manifold.IsNondegenerateCriticalPointB I (F s) x := by
  obtain ⟨-, -, -, v, hv, h1, -, -⟩ := h
  rintro ⟨-, -, h2⟩
  obtain ⟨w, hw⟩ := h2 v hv
  have h3 : v ∈ ℝ ∙ v := Submodule.mem_span_singleton_self v
  rw [← h1] at h3
  exact hw (DFunLike.congr_fun h3 w)

/-- A family that has the standard form in some coordinates has a birth–death point. -/
theorem isBirthDeathPoint_of_unfolding {n k : ℕ}
    {φ : PartialDiffeomorph I (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞}
    (hx : x ∈ φ.source) (h0 : φ x = 0)
    (h : ∀ᶠ q : ℝ × M in 𝓝 (s, x), F q.1 q.2 = F s x + unfolding n k (q.1 - s) (φ q.2)) :
    IsBirthDeathPoint I F s x :=
  BirthDeath.isBirthDeathPoint_of_unfolding hx h0 h

/-- Birth–death points may be found in any coordinates. -/
theorem isBirthDeathPoint_coord_iff {φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} (hx : x ∈ φ.source) :
    IsBirthDeathPoint I F s x ↔ IsBirthDeathPoint 𝓘(ℝ, E) (fun t y => F t (φ.symm y)) s (φ x) := by
  have h1 : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ φ x := φ.isLocalDiffeomorphAt _ _ _ hx
  have h2 : φ x ∈ φ.target := φ.map_source hx
  have h3 : φ.symm (φ x) = x := φ.left_inv hx
  have h4 : ∀ᶠ q : ℝ × M in 𝓝 (s, x), F q.1 q.2 = F q.1 (φ.symm (φ q.2)) := by
    filter_upwards [continuousAt_snd.eventually (φ.open_source.mem_nhds hx)] with q hq
    exact congrArg (F q.1) (φ.left_inv hq).symm
  have h5 : Function.Bijective (mfderiv I 𝓘(ℝ, E) φ x) :=
    (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
  refine ⟨fun h => (isBirthDeathPoint_comp_iff h.2.1 h1.contMDiffAt h5 ?_ h4).1 h,
    fun h => (isBirthDeathPoint_comp_iff ((h1.isInteriorPoint_iff (by simp)).2 h.2.1)
      h1.contMDiffAt h5 (isBirthDeathPoint_iff_fderiv.1 h).1 h4).2 h⟩
  have h6 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ x) :=
    (φ.symm.contMDiffOn _ h2).contMDiffAt (φ.open_target.mem_nhds h2)
  have h7 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × E => F q.1 (φ.symm q.2)) (s, φ x) :=
    ContMDiffAt.comp_of_eq (g := fun q : ℝ × M => F q.1 q.2) h.1
      (contMDiffAt_fst.prodMk (h6.comp (s, φ x) contMDiffAt_snd)) (Prod.ext rfl h3)
  rwa [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- At a birth–death time of a generic path of functions there is one birth–death point. -/
theorem isBirthDeathTime_iff [BoundarylessManifold I M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) :
    Manifold.IsBirthDeathTime I F s ↔ ∃ x, IsBirthDeathPoint I F s x ∧
      (∀ y, Manifold.IsCriticalPoint I (F s) y → y ≠ x →
        Manifold.IsNondegenerateCriticalPointB I (F s) y) ∧
      Set.InjOn (F s) {y | Manifold.IsCriticalPoint I (F s) y} := by
  have hx (x : M) : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  constructor
  · rintro ⟨x, v, h1, h2, h3, h4, h5, h6⟩
    exact ⟨x, ⟨hF (s, x), hx x, h1, v, h2, h3, h4, h5⟩, h6⟩
  · rintro ⟨x, ⟨-, -, h1, v, h2, h3, h4, h5⟩, h6⟩
    exact ⟨x, v, h1, h2, h3, h4, h5, h6⟩

end Manifold

end Published2.BirthDeath.PointSanity
