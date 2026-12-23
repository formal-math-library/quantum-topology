/-
Tests of the folds and the cusps of maps of 3-manifolds to the plane.
-/
import Canon.Lemmas.Links3.Manifold3.PlaneMapExamples
import Canon.Published3.Manifold3.PlaneMap

/-!
# Tests of maps of 3-manifolds to the plane

The examples are the maps `familyMap H`, that is `(x, y, z) ↦ (x, H (x, y) + z²)`, of `ℝ³`.

* Folds and cusps are singular points; the three kinds exclude each other.
* For `H = c y²` the origin is a definite fold point if `c > 0` and an indefinite one if `c < 0`.
* For `H = y³ - 3 x y` two critical points are born at `x = 0`: there is one cusp.
* With the first component as a coordinate a fold is `(s, v, w) ↦ (s, ψ s + r (v² + w²))` or
  `(s, v, w) ↦ (s, ψ s + r v w)`.
* The family `y³ - 3 x y` has only folds and cusps.  Points at which the differential vanishes are
  excluded; three fold points with one value and two cusps with one value are not.
-/

namespace Published3.PlaneMap

open Filter Set
open scoped Manifold ContDiff Topology

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ} {x : M}

/-- Folds and cusps are singular points of the map. -/
theorem mem_criticalSet_of_fold_or_cusp
    (h : IsDefiniteFold F x ∨ IsIndefiniteFold F x ∨ IsCusp F x) :
    x ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F := by
  rcases h with h | h | h
  · exact HasForm.mem_criticalSet h (by fun_prop) (by simp) ((not_surjective_definite_iff 0).2 rfl)
  · exact HasForm.mem_criticalSet h (by fun_prop) (by simp)
      ((not_surjective_indefinite_iff 0).2 rfl)
  · exact HasForm.mem_criticalSet h (by fun_prop) (by simp)
      ((not_surjective_cusp_iff 0).2 ⟨by simp, rfl⟩)

/-- **Near a definite fold point the map does not take all values near its value**, and it takes
this value only at the point. -/
theorem IsDefiniteFold.not_nhds_le (h : IsDefiniteFold F x) :
    ¬ 𝓝 (F x) ≤ map F (𝓝 x) ∧ ∀ᶠ y in 𝓝 x, F y = F x → y = x := by
  refine ⟨fun h' => not_nhds_le_map_of_nonneg (fun p => add_nonneg (sq_nonneg p.2.1)
      (sq_nonneg p.2.2))
      ((HasForm.nhds_le_map_iff h (by fun_prop) (by simp)).1 h'),
    HasForm.eventually_eq h (by fun_prop) fun p => ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩⟩
  have h1 : p.1 = 0 := congrArg Prod.fst h0
  have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 = 0 := congrArg Prod.snd h0
  exact Prod.ext h1 (Prod.ext (by simp; nlinarith) (by simp; nlinarith))

/-- Near an indefinite fold point the map takes all values near its value. -/
theorem IsIndefiniteFold.nhds_le (h : IsIndefiniteFold F x) : 𝓝 (F x) ≤ map F (𝓝 x) :=
  (HasForm.nhds_le_map_iff h (by fun_prop) (by simp)).2 nhds_le_map_indefinite

/-- Near a cusp the map takes all values near its value. -/
theorem IsCusp.nhds_le (h : IsCusp F x) : 𝓝 (F x) ≤ map F (𝓝 x) :=
  (HasForm.nhds_le_map_iff h (by fun_prop) (by simp)).2 nhds_le_map_cusp

/-- **The three kinds of singular points exclude each other.** -/
theorem not_and_of_fold_or_cusp :
    ¬ (IsDefiniteFold F x ∧ IsIndefiniteFold F x) ∧ ¬ (IsDefiniteFold F x ∧ IsCusp F x) ∧
      ¬ (IsIndefiniteFold F x ∧ IsCusp F x) :=
  ⟨fun h => h.1.not_nhds_le.1 h.2.nhds_le, fun h => h.1.not_nhds_le.1 h.2.nhds_le, fun h =>
    HasForm.not_isCusp (Q := fun p => p.1 * p.2) h.1 (by fun_prop) (by simp)
      (fun p => (not_surjective_indefinite_iff p).1) h.2⟩

/-- **A definite fold whose first component is regular**: with the first component as a coordinate
the map is `(s, v, w) ↦ (s, ψ s + r (v² + w²))`, for some factor `r ≠ 0`. -/
theorem isDefiniteFold_iff_exists_graph
    (hF : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) x ≠ 0) :
    IsDefiniteFold F x ↔ ∃ r : ℝ, r ≠ 0 ∧ ∃ (κ : ℝ × ℝ × ℝ → M) (ψ : ℝ → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ ((F x).1, 0) ∧ κ ((F x).1, 0) = x ∧
      ContDiff ℝ ∞ ψ ∧
      ∀ᶠ p in 𝓝 ((F x).1, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + r * (p.2.1 ^ 2 + p.2.2 ^ 2)) :=
  hasForm_sq_add_sq_iff_exists_graph hF

/-- **An indefinite fold whose first component is regular**: with the first component as a
coordinate the map is `(s, v, w) ↦ (s, ψ s + r v w)`, for any given factor `r ≠ 0`. -/
theorem isIndefiniteFold_iff_exists_graph {r : ℝ} (hr : r ≠ 0)
    (hF : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) x ≠ 0) :
    IsIndefiniteFold F x ↔ ∃ (κ : ℝ × ℝ × ℝ → M) (ψ : ℝ → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ ((F x).1, 0) ∧ κ ((F x).1, 0) = x ∧
      ContDiff ℝ ∞ ψ ∧
      ∀ᶠ p in 𝓝 ((F x).1, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + r * (p.2.1 * p.2.2)) :=
  hasForm_mul_iff_exists_graph hr hF

end General

section Examples

/-- **A minimum of the functions `c y²` gives a definite fold point, a maximum an indefinite one.**
-/
theorem isFold_familyMap_iff (c : ℝ) :
    (IsDefiniteFold (familyMap fun p => c * p.2 ^ 2) 0 ↔ 0 < c) ∧
      (IsIndefiniteFold (familyMap fun p => c * p.2 ^ 2) 0 ↔ c < 0) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => c * p.2 ^ 2 := by fun_prop
  have h1 : ∀ s t : ℝ, HasDerivAt (fun t => c * t ^ 2) ((fun p : ℝ × ℝ => 2 * c * p.2) (s, t)) t :=
    fun s t => by
      refine ((hasDerivAt_pow 2 t).const_mul c).congr_deriv ?_
      simp
      ring
  have h2 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
  have hpos : 0 < c → IsDefiniteFold (familyMap fun p => c * p.2 ^ 2) 0 := fun hc =>
    hasForm_familyMap_of_pos (H' := fun p => 2 * c * p.2) hs h1 (by simp) h2 (by linarith) rfl
  have hneg : c < 0 → IsIndefiniteFold (familyMap fun p => c * p.2 ^ 2) 0 := fun hc =>
    hasForm_familyMap_of_neg (H' := fun p => 2 * c * p.2) hs h1 (by simp) h2 (by linarith) rfl
  have h0 : familyMap (fun p => c * p.2 ^ 2) 0 = 0 := by simp [familyMap]
  refine ⟨⟨fun h => ?_, hpos⟩, ⟨fun h => ?_, hneg⟩⟩
  · by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with hc | hc
    · exact not_and_of_fold_or_cusp.1 ⟨h, hneg hc⟩
    · have h3 : Tendsto (fun t : ℝ => space (0, t, 0)) (𝓝 0) (𝓝 0) := by
        have h4 : Continuous fun t : ℝ => space (0, t, 0) := space.continuous.comp (by fun_prop)
        have h5 := h4.tendsto 0
        rwa [show space ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from map_zero space] at h5
      obtain ⟨t, ht, ht0⟩ := (((h3.eventually h.not_nhds_le.2).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), _).exists
      have h4 := ht (by rw [h0, hc, familyMap_space]; simp)
      exact ht0 (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h4)
  · by_contra hc
    have h3 := h.nhds_le
    rw [h0] at h3
    refine not_nhds_le_map_of_nonneg (fun p => ?_) h3
    exact add_nonneg (mul_nonneg (not_lt.1 hc) (sq_nonneg _)) (sq_nonneg _)

/-- **Two critical points are born.**  The functions `y³ - 3 x y` of `y` have no critical point for
`x < 0` and two for `x > 0`.  So the singular points of the map are the points `(t², t, 0)`: the
minima `t > 0` are definite fold points, the maxima `t < 0` indefinite ones, and the origin is a
cusp. -/
theorem isFold_birth_iff (t : ℝ) :
    (IsDefiniteFold (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) !₂[t ^ 2, t, 0] ↔ 0 < t) ∧
      (IsIndefiniteFold (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) !₂[t ^ 2, t, 0] ↔ t < 0) ∧
      (IsCusp (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) !₂[t ^ 2, t, 0] ↔ t = 0) := by
  obtain ⟨hpos, hneg, hzero⟩ := hasForm_birth t
  obtain ⟨e1, e2, e3⟩ := not_and_of_fold_or_cusp (F := familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2)
    (x := !₂[t ^ 2, t, 0])
  refine ⟨⟨fun h => ?_, hpos⟩, ⟨fun h => ?_, hneg⟩, fun h => ?_, hzero⟩
  · rcases lt_trichotomy t 0 with ht | ht | ht
    exacts [(e1 ⟨h, hneg ht⟩).elim, (e2 ⟨h, hzero ht⟩).elim, ht]
  · rcases lt_trichotomy t 0 with ht | ht | ht
    exacts [ht, (e3 ⟨h, hzero ht⟩).elim, (e1 ⟨hpos ht, h⟩).elim]
  · rcases lt_trichotomy t 0 with ht | ht | ht
    exacts [(e3 ⟨hneg ht, h⟩).elim, ht, (e2 ⟨hpos ht, h⟩).elim]

/-- **A map with one cusp**: the family `y³ - 3 x y` has only folds and cusps. -/
theorem hasFoldsAndCusps_birth :
    HasFoldsAndCusps (familyMap fun p => p.2 ^ 3 - 3 * p.1 * p.2) univ univ := by
  refine ⟨isOpen_univ, (contMDiff_familyMap (by fun_prop)).contMDiffOn, ?_⟩
  rw [singularPoints_birth]
  rintro _ ⟨t, rfl⟩ -
  obtain ⟨h1, h2, h3⟩ := isFold_birth_iff t
  rcases lt_trichotomy t 0 with ht | ht | ht
  exacts [Or.inr (Or.inl (h2.2 ht)), Or.inr (Or.inr (h3.2 ht)), Or.inl (h1.2 ht)]

/-- Over the empty set only the smoothness on an open set is left. -/
theorem hasFoldsAndCusps_empty_iff (F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    HasFoldsAndCusps F U ∅ ↔ IsOpen U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ F U :=
  ⟨fun h => ⟨h.isOpen, h.contMDiffOn⟩, fun h => ⟨h.1, h.2, fun _ _ h => h.elim⟩⟩

/-- **A degenerate singular point**: the differential of the map does not vanish at folds and
cusps. -/
theorem not_hasFoldsAndCusps_normSq :
    ¬ HasFoldsAndCusps (fun q : EuclideanSpace ℝ (Fin 3) => (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2, 0))
      univ {0} := by
  intro h
  have h1 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ singularPoints
      (fun q : EuclideanSpace ℝ (Fin 3) => (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2, (0 : ℝ))) univ := by
    refine ⟨mem_univ _, fun hs => ?_⟩
    rw [mfderiv_normSq] at hs
    obtain ⟨v, hv⟩ := hs ((1, 0) : ℝ × ℝ)
    exact zero_ne_one (congrArg (fun p : ℝ × ℝ => p.1) hv)
  rcases h.fold_or_cusp 0 h1 (by simp) with h | h | h
  · exact HasForm.mfderiv_ne_zero (g := fun p => p.2.1 ^ 2 + p.2.2 ^ 2) h (by fun_prop) (by simp)
      mfderiv_normSq
  · exact HasForm.mfderiv_ne_zero (g := fun p => p.2.1 * p.2.2) h (by fun_prop) (by simp)
      mfderiv_normSq
  · exact HasForm.mfderiv_ne_zero (g := fun p => p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2) h
      (by fun_prop) (by simp) mfderiv_normSq

/-- Only the singular points in `U` count: the map of the last example has no other point with the
value zero. -/
theorem hasFoldsAndCusps_normSq_compl :
    HasFoldsAndCusps (fun q : EuclideanSpace ℝ (Fin 3) => (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2, 0))
      {0}ᶜ {0} := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := contDiff_piLp_apply 2
  refine ⟨isOpen_compl_singleton, (((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).prodMk
    contDiff_const).contMDiff.contMDiffOn, fun q hq h0 => (hq.1 ?_).elim⟩
  have h1 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 0 := congrArg Prod.fst h0
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]

/-- **Three fold points may have the same value**: here all functions of the family have three
minima of the height zero. -/
theorem hasFoldsAndCusps_threeMinima :
    HasFoldsAndCusps (familyMap fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) univ {0} := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 * (p.2 ^ 2 - 1)) ^ 2 := by fun_prop
  have h1 : ∀ s t : ℝ, HasDerivAt (fun t => (t * (t ^ 2 - 1)) ^ 2)
      ((fun p : ℝ × ℝ => 6 * p.2 ^ 5 - 8 * p.2 ^ 3 + 2 * p.2) (s, t)) t := fun s t => by
    refine (((hasDerivAt_id t).fun_mul ((hasDerivAt_pow 2 t).sub_const 1)).fun_pow 2).congr_deriv ?_
    simp
    ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 6 * t ^ 5 - 8 * t ^ 3 + 2 * t)
      (30 * t ^ 4 - 24 * t ^ 2 + 2) t := fun t => by
    refine ((((hasDerivAt_pow 5 t).const_mul 6).fun_sub ((hasDerivAt_pow 3 t).const_mul 8)).fun_add
      ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
    simp
    ring
  have hfold : ∀ q : EuclideanSpace ℝ (Fin 3),
      q ∈ singularPoints (familyMap fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) univ →
      familyMap (fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) q ∈ ({0} : Set (ℝ × ℝ)) →
      IsDefiniteFold (familyMap fun p => (p.2 * (p.2 ^ 2 - 1)) ^ 2) q := fun q h3 h4 => by
    rcases (mem_singularPoints_threeMinima_iff q).1 ⟨h3, h4⟩ with rfl | rfl | rfl
    · exact hasForm_familyMap_of_pos (q := !₂[0, 0, 0]) (H' := fun p => 6 * p.2 ^ 5 - 8 * p.2 ^ 3 +
        2 * p.2) hs h1 (by simp) (h2 0) (by norm_num) rfl
    · exact hasForm_familyMap_of_pos (q := !₂[0, 1, 0]) (H' := fun p => 6 * p.2 ^ 5 - 8 * p.2 ^ 3 +
        2 * p.2) hs h1 (by simp; norm_num) (h2 1) (by norm_num) rfl
    · exact hasForm_familyMap_of_pos (q := !₂[0, -1, 0]) (H' := fun p => 6 * p.2 ^ 5 - 8 * p.2 ^ 3 +
        2 * p.2) hs h1 (by simp; norm_num) (h2 (-1)) (by norm_num) rfl
  exact ⟨isOpen_univ, (contMDiff_familyMap hs).contMDiffOn, fun q h3 h4 => Or.inl (hfold q h3 h4)⟩

/-- **Two cusps may have the same value.** -/
theorem hasFoldsAndCusps_twoCusps :
    HasFoldsAndCusps (familyMap fun p => (p.2 ^ 2 - 1) ^ 3 - 3 * p.1 * (p.2 ^ 2 - 1))
      univ {0} := by
  have hcusp : ∀ {e : ℝ}, e = 1 ∨ e = -1 → IsCusp
      (familyMap fun p => (p.2 ^ 2 - 1) ^ 3 - 3 * p.1 * (p.2 ^ 2 - 1)) !₂[0, e, 0] := fun {e} he =>
    hasForm_familyMap_cusp (g := fun y => y ^ 2 - 1) (c := 2 * e) (by fun_prop)
      (by rcases he with rfl | rfl <;> norm_num) (by simpa using (hasDerivAt_pow 2 e).sub_const 1)
      (by rcases he with rfl | rfl <;> norm_num)
  refine ⟨isOpen_univ, (contMDiff_familyMap (by fun_prop)).contMDiffOn, fun q h3 h4 => ?_⟩
  rcases (mem_singularPoints_twoCusps_iff q).1 ⟨h3, h4⟩ with rfl | rfl
  exacts [Or.inr (Or.inr (hcusp (Or.inl rfl))), Or.inr (Or.inr (hcusp (Or.inr rfl)))]

end Examples

end Published3.PlaneMap
