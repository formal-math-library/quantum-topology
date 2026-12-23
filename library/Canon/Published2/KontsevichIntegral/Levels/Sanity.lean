import Canon.Published2.KontsevichIntegral.Levels
import Canon.Kontsevich.Integral.Sanity
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Analysis.RegularLevel
import Canon.Lemmas.Kontsevich.Integrand

/-!
# Tests for the domain of integration of the Kontsevich integral

* Examples: the levels of the round unknot, of the hump and of the Hopf link of two vertical
  circles; the horizontal circle, on which every point is critical, has none.
* Properties: the levels form an open set; for a Morse link all but finitely many of the heights
  reached by the link are levels.
* The domain: one point in degree zero, the simplex for the round unknot; for the hump the domain
  in degree two is cut by the critical value `1/2` into three convex open pieces.
* Comparison with the ingredients of `Kontsevich.integral`: for a knot the levels are its regular
  levels and the domains agree; for a link the levels are the regular levels reached by the link.
-/

namespace Published2.KontsevichIntegral.LevelsSanity

open scoped Manifold
open Kontsevich (integral roundUnknot morseHopf hump)
open Kontsevich.IntegralSanity (isRegularLevel_roundUnknot_iff isRegularLevel_hump_iff)

variable {n : ℕ}

/-! ### Comparison with the regular levels of `Kontsevich.integral` -/

/-- The levels of a link are the regular levels of its Kontsevich integral at which there is a
point of the link. -/
theorem mem_levels_iff_isRegularLevel
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t : ℝ) :
    t ∈ levels L ↔ integral.IsRegularLevel L t ∧ ∃ i s, L.height i s = t := by
  refine ⟨fun ⟨⟨i, s, hs⟩, h⟩ => ⟨⟨?_, h⟩, i, s, hs⟩, fun h => ⟨h.2, h.1.2⟩⟩
  obtain ⟨a, -, ha⟩ := L.exists_forall_coord_ge i 2
  obtain ⟨b, -, hb⟩ := L.exists_forall_coord_le i 2
  have ha0 : deriv (L.height i) a = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall ha)
  have hb0 : deriv (L.height i) b = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hb)
  have hat : L.height i a ≤ t := hs ▸ ha s
  have hbt : t ≤ L.height i b := hs ▸ hb s
  exact ⟨(i, a), (i, b), lt_of_le_of_ne hat fun e => h i a e ha0,
    lt_of_le_of_ne hbt fun e => h i b e.symm hb0⟩

/-- The levels of a knot are the noncritical heights strictly between the least and the greatest
height of the knot. -/
theorem levels_knot (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    levels K = {t | ((∃ a, K.height 0 a < t) ∧ ∃ b, t < K.height 0 b) ∧
      ∀ s, K.height 0 s = t → deriv (K.height 0) s ≠ 0} := by
  ext t
  rw [mem_levels_iff_isRegularLevel]
  constructor
  · rintro ⟨⟨⟨p, q, hp, hq⟩, h⟩, -⟩
    have e (i : Fin 1) : i = 0 := Subsingleton.elim i 0
    exact ⟨⟨⟨p.2, e p.1 ▸ hp⟩, q.2, e q.1 ▸ hq⟩, h 0⟩
  · rintro ⟨⟨⟨a, ha⟩, b, hb⟩, h⟩
    refine ⟨⟨⟨(0, a), (0, b), ha, hb⟩, fun i => Subsingleton.elim 0 i ▸ h⟩, 0, ?_⟩
    exact mem_range_of_exists_le_of_exists_ge (K.contDiff_coord 0 2).continuous ⟨a, ha.le⟩
      ⟨b, hb.le⟩

/-- The levels of a knot are the regular levels of its Kontsevich integral. -/
theorem levels_knot_eq_isRegularLevel
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    levels K = {t | integral.IsRegularLevel K t} := by
  ext t
  refine ⟨fun h => ((mem_levels_iff_isRegularLevel K t).1 h).1, fun h => ?_⟩
  obtain ⟨⟨p, q, hp, hq⟩, h⟩ := h
  have e (i : Fin 1) : i = 0 := Subsingleton.elim i 0
  rw [levels_knot]
  exact ⟨⟨⟨p.2, e p.1 ▸ hp⟩, q.2, e q.1 ▸ hq⟩, h 0⟩

/-- The domain of integration of a knot is that of `Kontsevich.integral`. -/
theorem domain_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    domain K m = integral.levels K m := by
  unfold domain integral.levels
  rw [levels_knot_eq_isRegularLevel]
  rfl

/-! ### The levels of some links -/

/-- Value. The levels of the round unknot `s ↦ (cos s, 0, sin s)` are the heights strictly between
`-1` and `1`. -/
theorem levels_roundUnknot : levels roundUnknot = Set.Ioo (-1) 1 := by
  rw [levels_knot_eq_isRegularLevel]
  ext t
  exact isRegularLevel_roundUnknot_iff t

/-- Value. The levels of the hump lie between its minimum `-3/2` and its maxima `3/4`, and its
local minimum `1/2` is left out. -/
theorem levels_hump : levels hump = Set.Ioo (-3 / 2) (3 / 4) \ {1 / 2} := by
  rw [levels_knot_eq_isRegularLevel]
  ext t
  refine (isRegularLevel_hump_iff t).trans ?_
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, and_assoc]

/-- Value. The levels of the Hopf link of two vertical circles, of heights from `-1` to `1` and
from `0` to `2`, are the heights between `-1` and `2` except `0` and `1`. -/
theorem levels_morseHopf : levels morseHopf = Set.Ioo (-1) 2 \ {0, 1} := by
  ext t
  rw [mem_levels_iff_isRegularLevel,
    show integral.IsRegularLevel morseHopf t ↔ _ from Kontsevich.hopf_regular_iff t]
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases le_or_gt t 1 with h1 | h1
  · exact ⟨0, Real.arcsin t, Real.sin_arcsin h.1.1.le h1⟩
  · refine ⟨1, Real.arcsin (t - 1), ?_⟩
    change 1 + Real.sin (Real.arcsin (t - 1)) = t
    rw [Real.sin_arcsin (by linarith) (by linarith [h.1.2])]
    ring

/-- The circle of the horizontal plane, which is no Morse knot, has no level: all its points are
critical. -/
theorem levels_unknot : levels Knot.unknot = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun t ⟨⟨i, s, hs⟩, h⟩ => h i s hs ?_
  have e : Knot.unknot.height i = fun _ => 0 := rfl
  rw [e, deriv_const]

/-! ### Properties of the levels -/

/-- The critical values of the height on a link are taken at the critical parameters of one
period. -/
theorem exists_critical_mem_Icc
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i : Fin n}
    {s : ℝ} (h : deriv (L.height i) s = 0) :
    L.height i s ∈ L.height i '' {u ∈ Set.Icc 0 (2 * Real.pi) | deriv (L.height i) u = 0} := by
  have hp : Function.Periodic (L.height i) (2 * Real.pi) := L.periodic_coord i 2
  have hd : Function.Periodic (deriv (L.height i)) (2 * Real.pi) := fun u => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f u) (funext hp)
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  rw [zero_add] at hmem
  exact ⟨toIcoMod Real.two_pi_pos 0 s, ⟨⟨hmem.1, hmem.2.le⟩, (hd.sub_zsmul_eq _).trans h⟩,
    hp.sub_zsmul_eq _⟩

/-- The levels of a link form an open set. -/
theorem isOpen_levels
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsOpen (levels L) := by
  have hd (i : Fin n) : ContDiff ℝ 1 (L.height i) := (L.contDiff_coord i 2).of_le (by norm_cast)
  have hcrit : IsClosed (⋃ i, L.height i ''
      {s ∈ Set.Icc 0 (2 * Real.pi) | deriv (L.height i) s = 0}) := by
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    refine (isCompact_Icc.inter_right ?_).image (hd i).continuous
    exact isClosed_eq ((hd i).continuous_deriv le_rfl) continuous_const
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨⟨i, s, hs⟩, h⟩
  have h1 : Set.range (L.height i) ∈ nhds t := by
    have hst := ((hd i).contDiffAt (x := s)).hasStrictDerivAt (by norm_num)
    rw [← hs, ← hst.map_nhds_eq (h i s hs)]
    exact Filter.range_mem_map
  have h2 := hcrit.isOpen_compl.mem_nhds fun hmem : t ∈ _ => by
    obtain ⟨j, u, ⟨-, hu⟩, hut⟩ := Set.mem_iUnion.1 hmem
    exact h j u hut hu
  filter_upwards [h1, h2] with u ⟨v, hv⟩ hu
  exact ⟨⟨i, v, hv⟩, fun j w hw hw0 =>
    hu (Set.mem_iUnion.2 ⟨j, hw ▸ exists_critical_mem_Icc L hw0⟩)⟩

/-- All but finitely many of the heights that a Morse link reaches are levels. -/
theorem finite_diff_levels
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsMorse) : ((⋃ i, Set.range (L.height i)) \ levels L).Finite := by
  refine (Set.finite_iUnion fun i => ((NondegenerateCritical.finite_level
    ?_ (hL i) 0 (2 * Real.pi)).image (L.height i))).subset ?_
  · exact ((L.contDiff_coord i 2).of_le (m := 2) (by norm_cast)).differentiable_deriv_two
  · rintro t ⟨ht, hmem⟩
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 ht
    by_contra hcrit
    refine hmem ⟨⟨i, s, hs⟩, fun j w hw hw0 => hcrit (Set.mem_iUnion.2 ⟨j, ?_⟩)⟩
    exact hw ▸ exists_critical_mem_Icc L hw0

/-! ### The domain of integration -/

/-- In degree zero the domain is a single point. -/
theorem domain_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    domain L 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- In degree one the domain is the set of levels. -/
theorem mem_domain_one
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t : Fin 1 → ℝ) :
    t ∈ domain L 1 ↔ t 0 ∈ levels L :=
  ⟨fun h => h.2 0, fun h => ⟨Subsingleton.strictAnti t, fun j => Subsingleton.elim 0 j ▸ h⟩⟩

/-- In degree two the domain consists of the pairs of levels with the greater one first. -/
theorem mem_domain_two
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t₁ t₂ : ℝ) :
    ![t₁, t₂] ∈ domain L 2 ↔ t₂ < t₁ ∧ t₁ ∈ levels L ∧ t₂ ∈ levels L := by
  change StrictAnti ![t₁, t₂] ∧ (∀ j, ![t₁, t₂] j ∈ levels L) ↔ _
  rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one, Fin.forall_fin_two]
  rfl

/-- Value. In degree two the domain of the round unknot is the triangle `-1 < t₂ < t₁ < 1`. -/
theorem mem_domain_roundUnknot_two (t₁ t₂ : ℝ) :
    ![t₁, t₂] ∈ domain roundUnknot 2 ↔ -1 < t₂ ∧ t₂ < t₁ ∧ t₁ < 1 := by
  rw [mem_domain_two, levels_roundUnknot, Set.mem_Ioo, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.2.2.1, h.1, h.2.1.2⟩,
    fun h => ⟨h.2.1, ⟨h.1.trans h.2.1, h.2.2⟩, h.1, h.2.1.trans h.2.2⟩⟩

/-- Value. In degree two the critical value `1/2` cuts the domain of the hump into three pieces, a
triangle where both heights lie below it, a rectangle, and a triangle where both lie above. -/
theorem mem_domain_hump_two (t₁ t₂ : ℝ) :
    ![t₁, t₂] ∈ domain hump 2 ↔ (-3 / 2 < t₂ ∧ t₂ < t₁ ∧ t₁ < 1 / 2) ∨
      ((-3 / 2 < t₂ ∧ t₂ < 1 / 2) ∧ 1 / 2 < t₁ ∧ t₁ < 3 / 4) ∨
        (1 / 2 < t₂ ∧ t₂ < t₁ ∧ t₁ < 3 / 4) := by
  rw [mem_domain_two, levels_hump]
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · exact .inl ⟨h4, h, h3⟩
    · rcases lt_or_gt_of_ne h6 with h6 | h6
      · exact .inr (.inl ⟨⟨h4, h6⟩, h3, h2⟩)
      · exact .inr (.inr ⟨h6, h, h2⟩)
  · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h2, ⟨⟨by linarith, by linarith⟩, by linarith⟩, ⟨h1, by linarith⟩, by linarith⟩
    · exact ⟨by linarith, ⟨⟨by linarith, h4⟩, h3.ne'⟩, ⟨h1, by linarith⟩, h2.ne⟩
    · exact ⟨h2, ⟨⟨by linarith, h3⟩, by linarith⟩, ⟨by linarith, by linarith⟩, h1.ne'⟩

end Published2.KontsevichIntegral.LevelsSanity
