/-
Tests for meridians as framed links.
-/
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Published2.MeridianBand
import Canon.Skein.Framing

/-!
# Tests for framed meridians

The framed link of meridians frames the meridians of the library, lies on the boundary tori and has
no annulus for a component of the link that is not chosen.  The example is the round unit circle of
`ℝ³`, whose meridian goes round it once and is framed by vectors parallel to the circle.
-/

namespace Published2.MeridianBand.Sanity

open scoped Manifold ContDiff

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The framed link frames the meridians of the library. -/
theorem isFramingOf_meridians (T : Knot.Tube L) (s : Finset (Fin n)) :
    (meridians T s).IsFramingOf {x | ∃ i ∈ s, ∃ θ, T.meridian i 0 θ = x} := by
  have h1 : ((meridians T s : Set L.complement)) =
      Skein.bandSet fun k => band T (s.orderEmbOfFin rfl k) := by
    rw [bandSet_band]
    ext x
    show (∃ i ∈ s, _) ↔ _
    simp only [Set.mem_ofPred_eq, ← Finset.mem_coe (s := s), ← s.range_orderEmbOfFin rfl,
      Set.exists_range_iff]
  refine ⟨(meridians T s).isManifold, (meridians T s).t2Space, s.card,
    fun k => band T (s.orderEmbOfFin rfl k),
    isBandFamily_band T (s.orderEmbOfFin rfl).injective, h1, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, θ, hθ⟩
    rw [← Finset.mem_coe, ← s.range_orderEmbOfFin rfl] at hi
    obtain ⟨k, rfl⟩ := hi
    refine ⟨k, θ / (2 * Real.pi), Subtype.ext ?_⟩
    rw [band_zero, div_mul_cancel₀ _ Real.two_pi_pos.ne', hθ]
  · rintro ⟨k, r, rfl⟩
    exact ⟨_, s.orderEmbOfFin_mem rfl k, _, (band_zero T _ r).symm⟩

/-- A meridian of a chosen component lies on the framed link. -/
theorem meridian_mem (T : Knot.Tube L) {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    {x : L.complement} {θ : ℝ} (hx : T.meridian i 0 θ = x) : x ∈ meridians T s :=
  ⟨i, hi, 0, _, by simp, Complex.norm_exp_ofReal_mul_I θ, hx⟩

/-- The framed link lies on the boundary tori of the chosen components. -/
theorem mem_boundaryTorus (T : Knot.Tube L) {s : Finset (Fin n)} {x : L.complement}
    (hx : x ∈ meridians T s) : ∃ i ∈ s, (x : M) ∈ T.boundaryTorus i := by
  obtain ⟨i, hi, t, w, -, hw, hx⟩ := hx
  exact ⟨i, hi, (t, w), ⟨trivial, mem_sphere_zero_iff_norm.2 hw⟩, hx⟩

/-- The framed link is not the whole boundary torus: it misses the other side of the component. -/
theorem notMem_meridians (T : Knot.Tube L) {s : Finset (Fin n)} {i : Fin n} {w : ℂ}
    {x : L.complement} (hx : T i (Real.pi, w) = x) : x ∉ meridians T s := by
  rintro ⟨j, -, t, w', ht, -, hx'⟩
  obtain ⟨-, -, k, hk⟩ := T.injective (hx'.trans hx.symm)
  have h1 : t = (2 * k + 1 : ℤ) * Real.pi := by
    push_cast
    linear_combination hk
  have h2 : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega)
  rw [h1, abs_mul, abs_of_pos Real.pi_pos] at ht
  nlinarith [Real.two_le_pi]

/-- Without components there are no meridians. -/
theorem notMem_meridians_empty (T : Knot.Tube L) (x : L.complement) : x ∉ meridians T ∅ :=
  fun ⟨i, hi, _⟩ => Finset.notMem_empty i hi

end

/-! ### Links in space -/

section

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The components are the meridians of the library. -/
theorem component_framedMeridians (T : Knot.Tube L) (e : Fin m ↪ Fin n) (j : Fin m) (θ : ℝ) :
    (framedMeridians T e).toFun j θ = T.meridian (e j) 0 θ :=
  rfl

/-- The framing is the velocity with which the annulus of `meridians` leaves the meridian. -/
theorem hasDerivAt_framing (T : Knot.Tube L) (e : Fin m ↪ Fin n) (j : Fin m) (θ : ℝ) :
    HasDerivAt (fun t => T (e j) (t, Complex.exp (θ * Complex.I))) ((framedMeridians T e).framing j θ)
      0 := by
  have h := T.contMDiff (e j)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (Complex.exp (θ * Complex.I))))

end

/-- The tube `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)` of the unit circle in the plane
`z = 0` of `ℝ³`. -/
noncomputable def unknotTube : Knot.Tube Knot.unknot where
  toFun _ := Knot.ExpTube.tubeFun
  contMDiff' _ := Knot.ExpTube.contMDiff_tubeFun
  periodic' _ := Knot.ExpTube.tubeFun_add_two_pi
  mfderiv_injective' _ := Knot.ExpTube.mfderiv_tubeFun_injective
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, Knot.ExpTube.tubeFun_injective h⟩
  core' _ := Knot.ExpTube.tubeFun_zero

/-- The meridian of the unit circle. -/
theorem framedMeridians_unknot (θ : ℝ) :
    (framedMeridians unknotTube (.refl _)).toFun 0 θ = !₂[Real.exp (Real.cos θ), 0, Real.sin θ] := by
  show Knot.ExpTube.tubeFun (0, Complex.exp (θ * Complex.I)) = _
  simp [Knot.ExpTube.tubeFun, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The framing of the meridian of the unit circle is parallel to the circle. -/
theorem framing_framedMeridians_unknot (θ : ℝ) :
    (framedMeridians unknotTube (.refl _)).framing 0 θ = !₂[0, Real.exp (Real.cos θ), 0] := by
  refine (hasDerivAt_framing unknotTube (.refl _) 0 θ).unique ?_
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (Real.cos θ) * Real.cos t) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_mul (Real.exp (Real.cos θ))
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (Real.cos θ) * Real.sin t) (Real.exp (Real.cos θ)) 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul (Real.exp (Real.cos θ))
  have h3 : (fun t : ℝ => unknotTube 0 (t, Complex.exp (θ * Complex.I))) = fun t =>
      !₂[Real.exp (Real.cos θ) * Real.cos t, Real.exp (Real.cos θ) * Real.sin t, Real.sin θ] := by
    funext t
    show Knot.ExpTube.tubeFun _ = _
    simp [Knot.ExpTube.tubeFun, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  show HasDerivAt (fun t : ℝ => unknotTube 0 (t, Complex.exp (θ * Complex.I))) _ 0
  have h4 : HasDerivAt (fun t : ℝ => ![Real.exp (Real.cos θ) * Real.cos t,
      Real.exp (Real.cos θ) * Real.sin t, Real.sin θ]) ![0, Real.exp (Real.cos θ), 0] 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [h1, h2, hasDerivAt_const _ _]
  rw [h3]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 h4

end Published2.MeridianBand.Sanity
