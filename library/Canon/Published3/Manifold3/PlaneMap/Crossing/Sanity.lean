/-
Tests of the crossings of the graphic of a map to the plane.
-/
import Canon.Lemmas.Links3.Manifold3.PlaneMapCrossing
import Canon.Published3.Manifold3.PlaneMap.Crossing
import Canon.Published3.Manifold3.PlaneMap.Sanity

/-!
# Tests of the crossings of the graphic

* At a crossing the images of two lines of fold points have linearly independent tangents.
* A crossing stays one after a diffeomorphism of the plane.
* Two lines of extrema of the slopes `m` and `n` cross exactly if `m ≠ n`.
* A fold point and a cusp with the same value are no crossing, nor are three fold points.
-/

namespace Published3.PlaneMap

open Filter Set
open scoped Manifold ContDiff Topology

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ} {x : M} {U : Set M} {p : ℝ × ℝ}

variable [IsManifold (𝓡 3) ∞ M]

/-- A crossing is a point of the graphic of the map. -/
theorem IsCrossing.mem_graphic (h : IsCrossing F U p) :
    p ∈ Manifold.graphic (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F := by
  obtain ⟨x, y, hxy, -⟩ := h.exists_folds
  have h1 : x ∈ singularPoints F U ∩ F ⁻¹' {p} := hxy ▸ Or.inl rfl
  exact ⟨x, h1.1.2, h1.2⟩

/-- All singular points over a crossing are fold points. -/
theorem IsCrossing.isFold (h : IsCrossing F U p) (hx : x ∈ singularPoints F U ∩ F ⁻¹' {p}) :
    IsDefiniteFold F x ∨ IsIndefiniteFold F x := by
  obtain ⟨y, z, hyz, hy, hz, -⟩ := h.exists_folds
  rw [hyz] at hx
  rcases hx with rfl | rfl
  exacts [hy, hz]

/-- **Two lines of fold points cross**: the images of the lines pass through the crossing in two
linearly independent directions. -/
theorem IsCrossing.exists_lines (h : IsCrossing F U p) :
    ∃ (c : Fin 2 → ℝ → M) (w : Fin 2 → ℝ × ℝ), c 0 0 ≠ c 1 0 ∧ LinearIndependent ℝ w ∧
      ∀ i, c i 0 ∈ U ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) 0 ∧
        (∀ᶠ t in 𝓝 0, IsDefiniteFold F (c i t) ∨ IsIndefiniteFold F (c i t)) ∧
        F (c i 0) = p ∧ HasDerivAt (F ∘ c i) (w i) 0 := by
  obtain ⟨x, y, hxy, hx, hy, hne⟩ := h.exists_folds
  obtain ⟨c, v, rfl, hc, hcf, hv0, hv, hvr⟩ := exists_line_of_isFold hx
  obtain ⟨d, w, rfl, hd, hdf, hw0, hw, hwr⟩ := exists_line_of_isFold hy
  have h1 : c 0 ∈ singularPoints F U ∩ F ⁻¹' {p} := hxy ▸ Or.inl rfl
  have h2 : d 0 ∈ singularPoints F U ∩ F ⁻¹' {p} := hxy ▸ Or.inr rfl
  refine ⟨![c, d], ![v, w], fun h3 => hne (by rw [show c 0 = d 0 from h3]), ?_,
    Fin.forall_fin_two.2 ⟨⟨h1.1.1, hc, hcf, h1.2, hv⟩, h2.1.1, hd, hdf, h2.2, hw⟩⟩
  rw [LinearIndependent.pair_iff' hv0]
  rintro a rfl
  rw [hvr, hwr] at hne
  have ha : a ≠ 0 := fun ha => hw0 (by rw [ha, zero_smul])
  refine hne (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨t, rfl⟩
    exact ⟨t / a, by simp [smul_smul, ha]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * a, by simp [smul_smul]⟩

/-- A crossing stays one after a diffeomorphism `φ` of the plane. -/
theorem IsCrossing.comp (φ : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ) (h : IsCrossing F U p) :
    IsCrossing (φ ∘ F) U (φ p) := by
  have hform : ∀ {G : ℝ × ℝ × ℝ → ℝ × ℝ} {z : M}, HasForm F z G → HasForm (φ ∘ F) z G := by
    rintro G z ⟨κ, η, hκ, rfl, hη, hη0, he⟩
    exact ⟨κ, φ ∘ η, hκ, rfl, IsLocalDiffeomorphAt.comp (hf := hη) (hg := φ.isLocalDiffeomorph _),
      congrArg φ hη0, he.mono fun p hp => congrArg φ hp⟩
  have hd : ∀ z ∈ U, ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (φ ∘ F) z v =
      (φ.mfderivToContinuousLinearEquiv (by simp) (F z)) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F z v) :=
    fun z hz v => by
      rw [mfderiv_comp z (φ.mdifferentiable (by simp) _)
        ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))]
      rfl
  have hs : singularPoints (φ ∘ F) U ∩ (φ ∘ F) ⁻¹' {φ p} = singularPoints F U ∩ F ⁻¹' {p} := by
    ext z
    refine and_congr (and_congr_right fun hz => not_congr ?_) φ.injective.eq_iff
    have h1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (φ ∘ F) z : _ → ℝ × ℝ) =
        φ.mfderivToContinuousLinearEquiv (by simp) (F z) ∘ mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F z :=
      funext (hd z hz)
    rw [h1]
    exact Function.Surjective.of_comp_iff'
      (φ.mfderivToContinuousLinearEquiv (by simp) (F z)).bijective _
  obtain ⟨x, y, hxy, hx, hy, hne⟩ := h.exists_folds
  have hp : ∀ z, z = x ∨ z = y → z ∈ U ∧ F z = p := fun z hz => by
    have h1 : z ∈ singularPoints F U ∩ F ⁻¹' {p} := hxy ▸ hz
    exact ⟨h1.1.1, h1.2⟩
  have hr : ∀ z, z = x ∨ z = y → range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (φ ∘ F) z) =
      φ.mfderivToContinuousLinearEquiv (by simp) p '' range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F z) :=
    fun z hz => by
      obtain ⟨h1, rfl⟩ := hp z hz
      rw [← range_comp]
      exact congrArg range (funext (hd z h1))
  refine ⟨h.isOpen, φ.contMDiff.comp_contMDiffOn h.contMDiffOn, x, y, hs.trans hxy,
    hx.imp hform hform, hy.imp hform hform, fun he => hne ?_⟩
  rw [hr x (Or.inl rfl), hr y (Or.inr rfl)] at he
  exact (φ.mfderivToContinuousLinearEquiv (by simp) p).injective.image_injective he

end General

section Examples

/-- **Two lines of extrema** of the slopes `m` and `n`, minima or maxima, cross exactly if the
slopes are different. -/
theorem isCrossing_parabolas_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (m n : ℝ) :
    IsCrossing (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) {q | q 1 ≠ 0} 0 ↔ m ≠ n := by
  obtain ⟨hr1, hr2⟩ := range_mfderiv_twoParabolas a b m n
  constructor
  · rintro h rfl
    obtain ⟨x, y, hxy, -, -, hne⟩ := h.exists_folds
    have h1 : ∀ z, z = x ∨ z = y → range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (twoFamilies (parabolas 1 a m) (parabolas (-1) b m)) z) = {w : ℝ × ℝ | w.2 = m * w.1} :=
      fun z hz => by
        have h2 : z ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) := hz
        rw [← hxy, singularPoints_twoParabolas ha hb] at h2
        rcases h2 with rfl | rfl
        exacts [hr1, hr2]
    exact hne ((h1 x (Or.inl rfl)).trans (h1 y (Or.inr rfl)).symm)
  · intro hmn
    obtain ⟨h1, h2⟩ := isFold_twoParabolas ha hb m n
    refine ⟨?_, contMDiffOn_twoFamilies (contDiff_parabolas _ _ _) (contDiff_parabolas _ _ _), _, _,
      singularPoints_twoParabolas ha hb m n, h1, h2, ?_⟩
    · exact isOpen_ne_fun (by fun_prop) continuous_const
    · rw [hr1, hr2]
      intro h
      have h1 : ((1, m) : ℝ × ℝ) ∈ {w : ℝ × ℝ | w.2 = n * w.1} := h ▸ (mul_one m).symm
      exact hmn (h1.trans (mul_one n))

/-- **Only the points of `U` count**: on the half-space `y > 0` one of the two lines is missing. -/
theorem not_isCrossing_parabolas_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (m n : ℝ) :
    ¬ IsCrossing (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) {q | 0 < q 1} 0 := by
  intro h
  obtain ⟨x, y, hxy, -, -, hne⟩ := h.exists_folds
  have h1 : ∀ z, z = x ∨ z = y → z = !₂[0, 1, 0] := fun z hz => by
    have h2 : z ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) := hz
    rw [← hxy] at h2
    have h3 : z ∈ ({!₂[0, 1, 0], !₂[0, -1, 0]} : Set (EuclideanSpace ℝ (Fin 3))) :=
      singularPoints_twoParabolas ha hb m n ▸ ⟨⟨ne_of_gt h2.1.1, h2.1.2⟩, h2.2⟩
    refine h3.resolve_right fun h4 => ?_
    have h5 : 0 < z 1 := h2.1.1
    rw [h4] at h5
    exact absurd h5 (by simp)
  exact hne (by rw [h1 x (Or.inl rfl), h1 y (Or.inr rfl)])

/-- **The map is defined near the two points**: on the set of these points alone there is no
crossing. -/
theorem not_isCrossing_pair (a b m n : ℝ) :
    ¬ IsCrossing (twoFamilies (parabolas 1 a m) (parabolas (-1) b n))
      {!₂[0, 1, 0], !₂[0, -1, 0]} 0 := fun h =>
  infinite_of_mem_nhds !₂[0, 1, 0] (h.isOpen.mem_nhds (Or.inl rfl)) (toFinite _)

/-- **A line of fold points that passes through the value of a cusp** is no crossing. -/
theorem not_isCrossing_cusp :
    ¬ IsCrossing (twoFamilies (fun p => (p.2 - 1) ^ 3 - 3 * p.1 * (p.2 - 1)) (parabolas (-1) 1 1))
      {q | q 1 ≠ 0} 0 := by
  intro h
  have h1 : IsCusp (familyMap fun p => (p.2 - 1) ^ 3 - 3 * p.1 * (p.2 - 1)) !₂[0, 1, 0] :=
    hasForm_familyMap_cusp (g := fun y => y - 1) (c := 1) (by fun_prop) (by simp)
      ((hasDerivAt_id 1).sub_const 1) one_ne_zero
  have h2 := HasForm.congr h1 (twoFamilies_of_pos _ (parabolas (-1) 1 1) (by simp))
  rcases h.isFold (mem_singularPoints_twoFamilies_iff.2 (Or.inl ⟨by simp,
    mem_criticalSet_of_fold_or_cusp (Or.inr (Or.inr h1)), by simp [familyMap]⟩)) with h3 | h3
  exacts [not_and_of_fold_or_cusp.2.1 ⟨h3, h2⟩, not_and_of_fold_or_cusp.2.2 ⟨h3, h2⟩]

/-- **Three lines of fold points** through one value are no crossing. -/
theorem not_isCrossing_threeFolds :
    ¬ IsCrossing (twoFamilies (fun p => ((p.2 - 1) * (p.2 - 2)) ^ 2) (parabolas (-1) 1 1))
      {q | q 1 ≠ 0} 0 := by
  intro h
  obtain ⟨x, y, hxy, -, -, -⟩ := h.exists_folds
  have h2 : ∀ s : ℝ, s = 1 ∨ s = 2 → !₂[0, s, 0] = x ∨ !₂[0, s, 0] = y := fun s hs => by
    show _ ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 3)))
    have h3 : HasDerivAt (fun t : ℝ => ((t - 1) * (t - 2)) ^ 2) 0 s := by
      have h4 := (((hasDerivAt_id s).sub_const 1).fun_mul ((hasDerivAt_id s).sub_const 2)).fun_pow 2
      refine h4.congr_deriv ?_
      rcases hs with rfl | rfl <;> simp
    rw [← hxy, mem_singularPoints_twoFamilies_iff, mem_criticalSet_familyMap_iff (by fun_prop) h3]
    rcases hs with rfl | rfl <;> simp [familyMap]
  have h3 : !₂[0, -1, 0] = x ∨ !₂[0, -1, 0] = y := by
    show _ ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 3)))
    rw [← hxy, mem_singularPoints_twoFamilies_iff, mem_criticalSet_parabolas_iff one_ne_zero]
    exact Or.inr ⟨by simp, rfl⟩
  have h4 : ∀ {s t : ℝ}, (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[0, t, 0] → s = t :=
    fun {s t} h => by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  rcases h2 1 (Or.inl rfl) with e1 | e1 <;> rcases h2 2 (Or.inr rfl) with e2 | e2 <;>
    rcases h3 with e3 | e3 <;> first
      | exact absurd (h4 (e1.trans e2.symm)) (by norm_num)
      | exact absurd (h4 (e1.trans e3.symm)) (by norm_num)
      | exact absurd (h4 (e2.trans e3.symm)) (by norm_num)

end Examples

end Published3.PlaneMap
