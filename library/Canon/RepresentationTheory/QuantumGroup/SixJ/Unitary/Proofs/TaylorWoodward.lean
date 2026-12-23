/-
Proof of the formula of Taylor and Woodward.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary.Statements
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Geometry
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.RacahAsymptotic

/-!
# The formula of Taylor and Woodward

Racah's sum at a level is an imaginary part of a contour integral of an analytic continuation of
its summand; the path through the saddle gives the asymptotics, and the value at the saddle is
`i (∑ a θ + V / π)` for the spherical tetrahedron.
-/

noncomputable section

open Filter Real Tetrahedron QuantumGroup.SixJAsymptotic
open scoped Topology

namespace QuantumGroup

/-- At large levels the phase of the symbol is read off the tetrahedron. -/
theorem action_im_mul_eq {r : ℕ} (hr : 0 < r) {j : Fin 6 → ℚ}
    {p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : IsShape (scaledShape r j))
    (hp : IsSphericalWith p fun i => 2 * π * ((j i : ℝ) + 1 / 2) / r) :
    (r : ℝ) * (action (scaledShape r j)).im =
      ∑ i, ((j i : ℝ) + 1 / 2) * sphericalExteriorAngle p i + (r : ℝ) / π * sphericalVolume p := by
  have e : (fun i => 2 * π * ((j i : ℝ) + 1 / 2) / r) = fun i => 2 * π * scaledShape r j i := by
    funext i; simp [scaledShape]; ring
  rw [e] at hp
  rw [hb.action_eq, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_add, Finset.mul_sum,
    sphericalVolume_eq hp]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sphericalExteriorAngle_eq hb hp, scaledShape]
    field_simp
  · rw [shapeGram]; ring

/-- **Taylor–Woodward formula**.

Route: the page quotes the theorem from Taylor and Woodward. By their proof the symbols and the
formula both solve the recursion of Schulten and Gordon up to small errors, and for small labels
they agree by the theorem of Roberts on the symbols at `q = 1`. Departure: the recursion, the
Euclidean limits, the theorem of Roberts and the comparison of solutions of difference equations are
not used. The alternating sum is a contour integral of sines and of an analytic continuation of the
quantum factorial (`QuantumGroup.SixJAsymptotic.IsLevelSums.sum_eq_upperBoundary`), evaluated by
Stirling's formula and the saddle point method
(`QuantumGroup.SixJAsymptotic.IsShape.tendsto_unitarySixJ`). The value at the saddle is matched with
the tetrahedron (`QuantumGroup.action_im_mul_eq`) by Schläfli's differential formula, as in their
proof, here for the Gaussian integral of the cone
(`QuantumGroup.SixJAsymptotic.IsShape.hasDerivAt_gaussVolume_shapePath`). Tetrahedra are found from
their Gram matrices (`QuantumGroup.SixJAsymptotic.exists_isSphericalWith`,
`QuantumGroup.SixJAsymptotic.exists_isometry`). -/
theorem unitarySixJ_taylorWoodward_proved :
    (∀ l : Fin 6 → ℝ, (∀ i, l i ∈ Set.Ioo 0 π) →
      ((∃ p, IsSphericalWith p l) ↔ (edgeGram l).PosDef) ∧
      ∀ p p', IsSphericalWith p l → IsSphericalWith p' l →
        ∃ Φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
          ∀ i, Φ (p i) = p' i) ∧
    ∀ (a : Fin 6 → ℝ) (j : ℕ → Fin 6 → ℚ), (∀ i, a i ∈ Set.Ioo 0 (1 / 2)) →
      (edgeGram fun i => 2 * π * a i).PosDef →
      (∀ r, 3 ≤ r → TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (j r 0) (j r 1) (j r 2) (j r 3) (j r 4) (j r 5)) →
      (∀ i, Tendsto (fun r : ℕ => (j r i : ℝ) / r) atTop (𝓝 (a i))) →
      (∀ᶠ r : ℕ in atTop, (edgeGram fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r).PosDef) ∧
      ∀ p : ℕ → Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ᶠ r : ℕ in atTop,
          IsSphericalWith (p r) (fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r)) →
        Tendsto (fun r : ℕ => (r : ℝ) ^ (3 / 2 : ℝ) * |unitarySixJ r (j r) -
            2 * π * (r : ℝ) ^ (-3 / 2 : ℝ) *
              (edgeGram fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r).det ^ (-1 / 4 : ℝ) *
              cos (∑ i, ((j r i : ℝ) + 1 / 2) * sphericalExteriorAngle (p r) i +
                (r : ℝ) / π * sphericalVolume (p r) + π / 4)|)
          atTop (𝓝 0) := by
  refine ⟨fun l hl => ⟨⟨fun ⟨p, hp⟩ => posDef_edgeGram hp, exists_isSphericalWith hl⟩,
    fun p p' hp hp' => exists_isometry hp hp'⟩, ?_⟩
  intro a j ha hG hadm hlim
  have hshape : IsShape a := ⟨fun i => (ha i).1, fun i => (ha i).2, hG⟩
  set b := fun r : ℕ => scaledShape r (j r)
  have hb : Tendsto b atTop (𝓝 a) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    simp only [b, scaledShape, add_div]
    simpa using (hlim i).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hgram : ∀ r : ℕ, (edgeGram fun i => 2 * π * ((j r i : ℝ) + 1 / 2) / r) = shapeGram (b r) :=
    fun r => by
      unfold shapeGram
      congr 1
      funext i
      simp only [b, scaledShape]
      ring
  have hbs : ∀ᶠ r in atTop, IsShape (b r) := hb.eventually (isOpen_setOf_isShape.mem_nhds hshape)
  refine ⟨hbs.mono fun r h => hgram r ▸ h.posDef, fun p hp => ?_⟩
  have hex : ∀ r, ∃ T Q : Fin 4 → ℕ, 3 ≤ r → IsLevelSums r (j r) T Q := fun r => by
    by_cases hr : 3 ≤ r
    · obtain ⟨T, Q, h⟩ := exists_isLevelSums (hadm r hr)
      exact ⟨T, Q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hr⟩
  choose T Q hTQ using hex
  have hmain := hshape.tendsto_unitarySixJ (T := T) (Q := Q)
    ((eventually_ge_atTop 3).mono fun r hr => hTQ r hr) hb
  have hdet : Tendsto (fun r => (shapeGram (b r)).det ^ (-1 / 4 : ℝ)) atTop
      (𝓝 ((shapeGram a).det ^ (-1 / 4 : ℝ))) :=
    (((continuous_shapeGram.matrix_det).tendsto a).comp hb).rpow_const (Or.inl hshape.det_pos.ne')
  have hbound : Tendsto (fun r : ℕ =>
      |(r : ℝ) ^ (3 / 2 : ℝ) * unitarySixJ r (j r) - 2 * π * (shapeGram a).det ^ (-1 / 4 : ℝ) *
        cos (r * (action (b r)).im + π / 4)| +
      2 * π * |(shapeGram a).det ^ (-1 / 4 : ℝ) - (shapeGram (b r)).det ^ (-1 / 4 : ℝ)|) atTop
      (𝓝 0) := by
    simpa [b] using hmain.abs.add
      (((hdet.const_sub ((shapeGram a).det ^ (-1 / 4 : ℝ))).abs).const_mul (2 * π))
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ hbound
  filter_upwards [hbs, hp, eventually_gt_atTop 0] with r hr hpr hr0
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr0
  rw [hgram r, ← action_im_mul_eq hr0 hr hpr]
  set c := cos (r * (action (b r)).im + π / 4)
  set d := (shapeGram a).det ^ (-1 / 4 : ℝ)
  set d' := (shapeGram (b r)).det ^ (-1 / 4 : ℝ)
  set x := (r : ℝ) ^ (3 / 2 : ℝ)
  have hx : 0 < x := rpow_pos_of_pos hrp _
  have hinv : x * (r : ℝ) ^ (-3 / 2 : ℝ) = 1 := by
    rw [← rpow_add hrp]; norm_num
  calc x * |unitarySixJ r (j r) - 2 * π * (r : ℝ) ^ (-3 / 2 : ℝ) * d' * c|
      = |x * unitarySixJ r (j r) - 2 * π * d' * c| := by
        rw [← abs_of_pos hx, ← abs_mul, abs_of_pos hx, mul_sub,
          show x * (2 * π * (r : ℝ) ^ (-3 / 2 : ℝ) * d' * c) =
            x * (r : ℝ) ^ (-3 / 2 : ℝ) * (2 * π * d' * c) by ring, hinv, one_mul]
    _ = |(x * unitarySixJ r (j r) - 2 * π * d * c) + 2 * π * (d - d') * c| := by
        congr 1; ring
    _ ≤ |x * unitarySixJ r (j r) - 2 * π * d * c| + |2 * π * (d - d') * c| := abs_add_le _ _
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        rw [abs_mul, abs_mul, abs_of_pos two_pi_pos]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

end QuantumGroup
