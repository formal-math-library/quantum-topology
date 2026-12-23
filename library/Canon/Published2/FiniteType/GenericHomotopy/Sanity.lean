import Canon.Lemmas.Links2.FiniteType.CrossingSegments
import Canon.Published2.FiniteType.GenericHomotopy

/-!
# Tests for generic homotopies of curves

A segment that moves through another one, and a figure-eight whose strands pass through each other, are
generic homotopies exactly if the height `u` of the one strand over the other is a smooth function of the
time with finitely many zeros, all of them simple. In a manifold without boundary the members of a generic
homotopy of closed curves are links except at finitely many times, when they are singular links with one
double point.
-/

namespace Published2.GenericHomotopySanity

open scoped Manifold ContDiff
open Clasper Set Published2.FiniteType Published2.FiniteType.FigureEightPath
  Published2.FiniteType.CrossingSegments

/-- The closed curves `(cos s, sin 2s, u(t) sin s)` form a generic homotopy exactly if the function `u` is
smooth and has finitely many zeros, all of them simple. -/
theorem isGenericHomotopy_path_iff {u : ℝ → ℝ} {T : Set ℝ} :
    IsGenericHomotopy (𝓡 3) T (path u) ↔
      ContDiff ℝ ∞ u ∧ {t ∈ T | u t = 0}.Finite ∧ ∀ t ∈ T, u t = 0 → deriv u t ≠ 0 := by
  have hAB : ∀ t, u t = 0 → path u t (figureEightA 0) = path u t (figureEightB 0) := fun t ht =>
    (path_eq_iff not_sameParam_figureEight).2 ⟨ht, .inl ⟨.refl _, .refl _⟩⟩
  refine ⟨fun h => ?_, fun ⟨hu, h₁, h₂⟩ => ?_⟩
  · have hu := contMDiff_path_iff.1 h.circle_contMDiff
    exact ⟨hu, h.finite_crossings.subset fun t ht =>
      ⟨ht.1, _, _, not_sameParam_figureEight, hAB t ht.2⟩, fun t ht ht' =>
      (FigureEightPath.linearIndependent_iff hu not_sameParam_figureEight (hAB t ht')).1
        (h.linearIndependent t ht _ _ not_sameParam_figureEight (hAB t ht'))⟩
  refine ⟨fun i => i.elim0, contMDiff_path_iff.2 hu, fun _ _ _ => path_eq_of_sameParam,
    fun t _ x => velocity_figureEightFamily_ne_zero _ x, h₁.subset ?_, ?_, ?_⟩
  · rintro t ⟨ht, x, y, hxy, h'⟩
    exact ⟨ht, ((path_eq_iff hxy).1 h').1⟩
  · intro t _ x y x' y' hxy h₁ hxy' h₂
    rcases ((path_eq_iff hxy).1 h₁).2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases ((path_eq_iff hxy').1 h₂).2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact .inl ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩
    · exact .inr ⟨hx.trans hy'.symm, hy.trans hx'.symm⟩
    · exact .inr ⟨hx.trans hy'.symm, hy.trans hx'.symm⟩
    · exact .inl ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩
  · exact fun t ht x y hxy h' =>
      (FigureEightPath.linearIndependent_iff hu hxy h').2 (h₂ t ht ((path_eq_iff hxy).1 h').1)

/-- The two segments `(2s - 1, 0, u(t))` and `(0, 2s - 1, 0)` form a generic homotopy exactly if the
function `u` is smooth and has finitely many zeros, all of them simple. -/
theorem isGenericHomotopy_segments_iff {u : ℝ → ℝ} {T : Set ℝ} :
    IsGenericHomotopy (𝓡 3) T (segments u) ↔
      ContDiff ℝ ∞ u ∧ {t ∈ T | u t = 0}.Finite ∧ ∀ t ∈ T, u t = 0 → deriv u t ≠ 0 := by
  have h₀ : centre 0 ≠ centre 1 := by simp [centre]
  have h₀' : ¬ SameParam (centre 0) (centre 1) := sameParam_iff.not.2 h₀
  have hAB : ∀ t, u t = 0 → segments u t (centre 0) = segments u t (centre 1) := fun t ht =>
    (segments_eq_iff h₀).2 ⟨ht, .inl ⟨rfl, rfl⟩⟩
  refine ⟨fun h => ?_, fun ⟨hu, h₁, h₂⟩ => ?_⟩
  · have hu := contMDiff_segments_iff.1 h.arc_contMDiff
    exact ⟨hu, h.finite_crossings.subset fun t ht => ⟨ht.1, _, _, h₀', hAB t ht.2⟩,
      fun t ht ht' => (CrossingSegments.linearIndependent_iff (hu.differentiable (by simp) t) h₀
        (hAB t ht')).1 (h.linearIndependent t ht _ _ h₀' (hAB t ht'))⟩
  refine ⟨contMDiff_segments_iff.2 hu, fun j => j.elim0, fun t x y h => by rw [sameParam_iff.1 h],
    fun t _ => velocity_segments_ne_zero, h₁.subset ?_, ?_, ?_⟩
  · rintro t ⟨ht, x, y, hxy, h'⟩
    exact ⟨ht, ((segments_eq_iff (sameParam_iff.not.1 hxy)).1 h').1⟩
  · intro t _ x y x' y' hxy h₁ hxy' h₂
    simp only [sameParam_iff] at hxy hxy' ⊢
    rcases ((segments_eq_iff hxy).1 h₁).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ((segments_eq_iff hxy').1 h₂).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro t ht x y hxy h'
    rw [sameParam_iff] at hxy
    exact (CrossingSegments.linearIndependent_iff (hu.differentiable (by simp) t) hxy h').2
      (h₂ t ht ((segments_eq_iff hxy).1 h').1)

/-- A curve passes through itself once: the curves `(cos s, sin 2s, t sin s)` for `-1 ≤ t ≤ 1`. -/
theorem isGenericHomotopy_crossing : IsGenericHomotopy (𝓡 3) (Icc (-1) 1) (path id) := by
  refine isGenericHomotopy_path_iff.2 ⟨contDiff_id, (finite_singleton 0).subset fun t ht => ht.2,
    fun t _ _ => ?_⟩
  rw [deriv_id]
  exact one_ne_zero

/-- If the strands only touch, as for the curves `(cos s, sin 2s, t² sin s)`, the homotopy is not
generic. -/
theorem not_isGenericHomotopy_touching :
    ¬ IsGenericHomotopy (𝓡 3) (Icc (-1) 1) (path fun t => t ^ 2) := fun h =>
  (isGenericHomotopy_path_iff.1 h).2.2 0 (by simp) (by simp) (by simp)

section Members

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] {c : ℕ} {T : Set ℝ}
  {F : ℝ → CurveParam 0 c → M} {P : Fin 0 × Bool → M}

/-- In a manifold without boundary the members of a generic homotopy of closed curves are singular links
with at most one double point. -/
theorem exists_singularLink (h : IsGenericHomotopy I T F) {t : ℝ} (ht : t ∈ T) :
    ∃ γ : SingularLink I M P c, γ.curves = F t ∧ γ.doublePoints.card ≤ 1 := by
  classical
  have hD : {p | ∃ x y, ¬ SameParam x y ∧ F t x = p ∧ F t y = p}.Subsingleton := by
    rintro p ⟨x, y, hxy, rfl, hy⟩ q ⟨x', y', hxy', rfl, hy'⟩
    rcases h.pair_unique t ht x y x' y' hxy hy.symm hxy' hy'.symm with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact h.apply_eq_of_sameParam t _ _ h₁
    · exact (h.apply_eq_of_sameParam t _ _ h₁).trans hy'
  refine ⟨{ curves := F t
            doublePoints := hD.finite.toFinset
            curves_eq_of_sameParam := h.apply_eq_of_sameParam t
            arc_contMDiff := fun i => i.elim0
            circle_contMDiff := fun j => (h.circle_contMDiff j).comp
              (contMDiff_const.prodMk contMDiff_id)
            velocity_ne_zero := h.velocity_ne_zero t ht
            isProper := isProper_of_boundaryless _
            arc_zero := fun i => i.elim0
            arc_one := fun i => i.elim0
            pattern_injective := fun e => e.1.elim0
            mem_doublePoints := fun p => by simp
            sameParam_of_eq := fun x y z hxy hyz => ?_
            linearIndependent_velocity := fun x y hxy hxy' => ?_ }, rfl, ?_⟩
  · by_contra! h'
    rcases h.pair_unique t ht x y y z h'.1 hxy h'.2.1 hyz with h₁ | h₁
    · exact h'.1 h₁.1
    · exact h'.2.2 h₁.1
  · have h₁ := (h.linearIndependent t ht x y hxy hxy').comp ![0, 1] (by decide)
    convert h₁ using 1
    funext i
    fin_cases i <;> rfl
  · rw [Finset.card_le_one]
    exact fun p hp q hq => hD (by simpa using hp) (by simpa using hq)

/-- In a manifold without boundary the members of a generic homotopy of closed curves are links at all
times except finitely many. -/
theorem finite_not_link (h : IsGenericHomotopy I T F) :
    {t ∈ T | ¬ ∃ γ : Link I M P c, γ.curves = F t}.Finite := by
  refine h.finite_crossings.subset fun t ⟨ht, h'⟩ => ⟨ht, ?_⟩
  contrapose! h'
  exact Link.exists_curves_eq (fun i => i.elim0)
    (fun j => (h.circle_contMDiff j).comp (contMDiff_const.prodMk contMDiff_id))
    (h.velocity_ne_zero t ht) (isProper_of_boundaryless _)
    (fun x y => ⟨fun hxy => not_not.1 fun hn => h' x y hn hxy, h.apply_eq_of_sameParam t x y⟩)
    fun i => i.elim0

end Members

end Published2.GenericHomotopySanity
