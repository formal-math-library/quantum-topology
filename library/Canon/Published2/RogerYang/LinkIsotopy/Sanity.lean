/-
Tests for isotopies of generalized framed links.
-/
import Canon.Lemmas.Links2.RogerYang.VerticalLines
import Canon.Lemmas.Skein.MullerInclusion
import Canon.Lemmas.Skein.RogerYang.CrossinglessExamples
import Canon.Published2.RogerYang.LinkIsotopy

/-!
# Tests for isotopies of generalized framed links

Two links are isotopic exactly when an isotopy leads from one to the other.  An ambient isotopy of
the thickened surface that keeps the lines over the punctures moves links by isotopies.  In the
plane with one puncture, a growing ring round the puncture is an isotopy, and a ring that grows
across a puncture is not, although it is a framed knot at the beginning and at the end.
-/

namespace Published2.RogerYang.LinkIsotopySanity

open Skein Skein.RogerYang Skein.RogerYang.Plane
open scoped Manifold ContDiff

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- Two links are isotopic when they are the beginning and the end of an isotopy. -/
theorem isotopicB_iff [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} (L L' : Link V) :
    L.IsotopicB L' ↔ ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkIsotopy V c a ∧
        L.1 = bandSystemSet (c 0) (a 0) ∧ L'.1 = bandSystemSet (c 1) (a 1) := by
  simp only [Link.IsotopicB, IsLinkIsotopy, and_assoc]

/-- The points of the link move continuously. -/
theorem continuous_knot {V : Set Sbar} {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkIsotopy V c a) (i : Fin n) (p : ℝ × ℝ) :
    Continuous fun u => c u i p :=
  (h.1.1 i).continuous.comp (continuous_id.prodMk continuous_const)

/-- Two ends over one puncture stay over it and keep their order of heights. -/
theorem height_lt_height [T2Space Sbar] {V : Set Sbar} (hV : V.Finite) {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ} {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkIsotopy V c a) {j j' : Fin m} {t t' : ℝ} (ht : t = 0 ∨ t = 1) (ht' : t' = 0 ∨ t' = 1)
    (h0 : (a 0 j (t, 0)).1 = (a 0 j' (t', 0)).1) (hlt : (a 0 j (t, 0)).2 < (a 0 j' (t', 0)).2) :
    (a 1 j (t, 0)).1 = (a 1 j' (t', 0)).1 ∧ (a 1 j (t, 0)).2 < (a 1 j' (t', 0)).2 := by
  have hmem : ∀ {t : ℝ}, t = 0 ∨ t = 1 → (t, (0 : ℝ)) ∈ bandRect := by
    rintro t (rfl | rfl) <;> simp [bandRect]
  have hc : ∀ (j : Fin m) {t : ℝ}, t = 0 ∨ t = 1 → Continuous fun u => a u j (t, 0) := fun j t ht =>
    (h.1.2 j).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨trivial, hmem ht⟩
  have hfst : ∀ (j : Fin m) {t : ℝ}, t = 0 ∨ t = 1 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (a u j (t, 0)).1 = (a 0 j (t, 0)).1 := fun j t ht u hu =>
    isPreconnected_Icc.constant_of_mapsTo (T := V) hV.isDiscrete (hc j ht).fst.continuousOn
      (fun u hu => ((h.2 u hu).2.2.2.2.2.1 j _ (hmem ht)).2 ht) hu (by simp)
  refine ⟨by rw [hfst j ht 1 (by simp), h0, hfst j' ht' 1 (by simp)], not_le.1 fun hle => ?_⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one
    ((hc j ht).snd.sub (hc j' ht').snd).continuousOn ⟨(sub_neg.2 hlt).le, sub_nonneg.2 hle⟩
  obtain ⟨rfl, h1⟩ := (h.2 u hu).2.2.2.2.1 j j' _ (hmem ht) _ (hmem ht')
    (Prod.ext (by rw [hfst j ht u hu, h0, hfst j' ht' u hu]) (sub_eq_zero.1 he))
  exact hlt.ne (by rw [h1])

/-- **An ambient isotopy of the thickened surface** that maps the line over each puncture to itself
moves every generalized framed link by an isotopy. -/
theorem isLinkIsotopy_stage {V : Set Sbar} {F : AmbientIsotopy ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ)}
    (hF : ∀ v ∈ V, F.Preserves ({v} ×ˢ Set.univ)) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) :
    IsLinkIsotopy V (fun t i => F.stage t ∘ c i) fun t j => F.stage t ∘ a j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, fun t _ => ?_⟩
  · exact contMDiff_snd.comp (F.track.contMDiff.comp
      ((contMDiff_iff_contDiff.2 contDiff_fst).prodMk ((h1.1 i).comp
        (contMDiff_iff_contDiff.2 contDiff_snd))))
  · exact contMDiff_snd.comp_contMDiffOn (F.track.contMDiff.comp_contMDiffOn
      ((contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn.prodMk ((h3 j).comp
        (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn fun _ h => h.2)))
  have hd (x : Sbar × ℝ) : Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F.stage t) x) :=
    ((F.stage t).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hV (j : Fin m) (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      a j (r, s) = ((a j (r, 0)).1, (a j (r, s)).2) ∧ (a j (r, 0)).1 ∈ V := by
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> simp
    exact ⟨Prod.ext (h7 j r hr s hs) rfl, (h6 j (r, 0) ⟨hr', by simp⟩).2 hr⟩
  refine ⟨h1.comp_of_injOn (F.stage t).contMDiff (F.stage t).injective.injOn (fun x _ => hd x)
    fun _ _ => BoundarylessManifold.isInteriorPoint, ?_,
    fun j => (F.stage t).contMDiff.comp_contMDiffOn (h3 j), fun j p hp => ?_,
    fun j j' p hp p' hp' he => h5 j j' p hp p' hp' ((F.stage t).injective he),
    fun j p hp => (fst_stage_mem_iff hF t _).trans (h6 j p hp), fun j r hr s hs => ?_,
    fun j r hr => ?_, ?_⟩
  · rintro _ ⟨i, s, r, hr, rfl⟩ h
    exact h2 _ ⟨i, s, r, hr, rfl⟩ ((fst_stage_mem_iff hF t _).1 h)
  · rw [mfderiv_comp_mfderivWithin p ((F.stage t).contMDiff.mdifferentiableAt (by simp))
      (((h3 j).mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hd _).comp (h4 j p hp)
  · obtain ⟨he, hv⟩ := hV j r hr s hs
    change (F.stage t (a j (r, s))).1 = (F.stage t ((a j (r, 0)).1, (a j (r, 0)).2)).1
    rw [he, fst_stage (hF _ hv), fst_stage (hF _ hv)]
  · intro s hs s' hs' hss
    obtain ⟨he, hv⟩ := hV j r hr s hs
    change (F.stage t (a j (r, s))).2 < (F.stage t (a j (r, s'))).2
    rw [he, (hV j r hr s' hs').1]
    exact strictMono_stage (hF _ hv) t (h8 j r hr hs hs' hss)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (Set.disjoint_image_iff (F.stage t).injective).2 h9

/-- A ring of radius `r ≠ b` round the origin is a framed knot of the plane punctured at `(b, 0)`.
-/
private theorem isLinkParam_ring {r b : ℝ} (hr : 0 < r) (hb : b ^ 2 ≠ r ^ 2) :
    IsLinkParam ({point b 0} : Set E2) (fun _ : Fin 1 => ringBand fun _ => r)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  obtain ⟨h1, -, h3⟩ := isLinkParam_ringBand (r := fun _ => r) contDiff_const fun _ => hr
  refine ⟨h1, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩
  rintro p ⟨i, s, t, -, rfl⟩ h
  obtain ⟨hc, hs⟩ := point_eq_iff.1 (Set.mem_singleton_iff.1 h)
  refine hb ?_
  rw [← hc]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s) -
    r * Real.sin (2 * Real.pi * s) * hs

/-- A growing ring round the puncture is an isotopy. -/
theorem isLinkIsotopy_ring : IsLinkIsotopy ({point 0 0} : Set E2)
    (fun u (_ : Fin 1) => ringBand fun _ => 2 + u) fun _ (j : Fin 0) => j.elim0 := by
  refine ⟨⟨fun _ => ?_, fun j => j.elim0⟩, fun u hu => ?_⟩
  · refine ContMDiff.prodMk (contMDiff_iff_contDiff.2 (contDiff_point ?_ ?_))
      (contMDiff_iff_contDiff.2 ?_) <;> fun_prop
  · exact isLinkParam_ring (by linarith [hu.1]) (by nlinarith [hu.1])

/-- A ring that grows from the radius `2` to the radius `3` passes the puncture `(5 / 2, 0)`. -/
theorem not_isLinkIsotopy_ring : ¬ IsLinkIsotopy ({point (5 / 2) 0} : Set E2)
    (fun u (_ : Fin 1) => ringBand fun _ => 2 + u) fun _ (j : Fin 0) => j.elim0 := by
  intro h
  refine (h.2 (1 / 2) (by norm_num)).2.1 (ringBand (fun _ => 2 + 1 / 2) (0, 0))
    ⟨0, 0, 0, by simp, rfl⟩ (Set.mem_singleton_iff.2 ?_)
  simp [ringBand]
  norm_num

end Published2.RogerYang.LinkIsotopySanity
