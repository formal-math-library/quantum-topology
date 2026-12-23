import Canon.Published2.KontsevichIntegral.MorseIsotopy
import Canon.Lemmas.Kontsevich.FinalKnotInvariant
import Canon.Lemmas.Kontsevich.Link.BirthCount
import Canon.Lemmas.Knot.RaiseMaximum

/-!
# Tests for isotopy in the class of Morse links

* It is an equivalence relation on Morse links, stronger than isotopy.
* It preserves the number of critical points of each component, and the Kontsevich integral of a
  knot.
* Examples: the circles and ellipses of the vertical plane are isotopic in the class of Morse
  knots. The round unknot and the hump, which has one maximum and one minimum more, are isotopic,
  but not in the class of Morse knots.
-/

namespace Published2.KontsevichIntegral.MorseIsotopySanity

open scoped Manifold ContDiff
open Kontsevich (integral numCritical roundUnknot hump finalIntegral)
open Kontsevich.Invariance (isMorse_hump)

variable {n : ℕ}
  {L L' L'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- In a vector space a family of links is smooth in the sense of manifolds exactly when it is
smooth in the sense of calculus. -/
theorem isSmoothFamily_iff
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.Link.IsSmoothFamily F ↔ ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := by
  refine forall_congr' fun i => ?_
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-! ### An equivalence relation -/

/-- Links that are isotopic in the class of Morse links are isotopic. -/
theorem isotopicB_of_morseIsotopic (h : MorseIsotopic L L') : L.IsotopicB L' := by
  obtain ⟨F, hF, -, h0, h1⟩ := h
  exact ⟨F, (isSmoothFamily_iff F).2 hF, h0, h1⟩

/-- The two links of an isotopy in the class of Morse links are Morse links. -/
theorem isMorse_of_morseIsotopic (h : MorseIsotopic L L') : L.IsMorse ∧ L'.IsMorse := by
  obtain ⟨F, -, hM, rfl, rfl⟩ := h
  exact ⟨hM 0, hM 1⟩

/-- A link is isotopic to itself in the class of Morse links exactly when it is a Morse link. -/
theorem morseIsotopic_self_iff : MorseIsotopic L L ↔ L.IsMorse :=
  ⟨fun h => (isMorse_of_morseIsotopic h).1, fun h => ⟨fun _ => L,
    (isSmoothFamily_iff _).1 (Knot.Link.isSmoothFamily_const L), fun _ => h, rfl, rfl⟩⟩

/-- It is enough that the link is a Morse link at the times between zero and one. -/
theorem morseIsotopic_iff_Icc : MorseIsotopic L L' ↔
    ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      Knot.Link.IsSmoothFamily F ∧ (∀ u ∈ Set.Icc 0 1, (F u).IsMorse) ∧ F 0 = L ∧ F 1 = L' := by
  refine ⟨fun ⟨F, hF, hM, h⟩ => ⟨F, (isSmoothFamily_iff F).2 hF, fun u _ => hM u, h⟩,
    fun ⟨F, hF, hM, h0, h1⟩ => ⟨fun u => F (Real.smoothTransition u),
      (isSmoothFamily_iff _).1 (hF.comp Real.smoothTransition.contDiff),
      fun u => hM _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, ?_, ?_⟩⟩
  · exact (congrArg F Real.smoothTransition.zero).trans h0
  · exact (congrArg F Real.smoothTransition.one).trans h1

/-- Isotopy in the class of Morse links is symmetric. -/
theorem morseIsotopic_symm (h : MorseIsotopic L L') : MorseIsotopic L' L := by
  obtain ⟨F, hF, hM, h0, h1⟩ := h
  refine ⟨fun u => F (1 - u), (isSmoothFamily_iff _).1 (((isSmoothFamily_iff F).2 hF).comp
    (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id)), fun u => hM (1 - u), ?_, ?_⟩
  · exact (congrArg F (sub_zero 1)).trans h1
  · exact (congrArg F (sub_self 1)).trans h0

/-- Isotopy in the class of Morse links is transitive. -/
theorem morseIsotopic_trans (h : MorseIsotopic L L') (h' : MorseIsotopic L' L'') :
    MorseIsotopic L L'' := by
  obtain ⟨F, hF, hFM, hF0, hF1⟩ := h
  obtain ⟨G, hG, hGM, hG0, hG1⟩ := h'
  have hF' : Knot.Link.IsSmoothFamily fun u => F (Real.smoothTransition (3 * u)) :=
    ((isSmoothFamily_iff F).2 hF).comp (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : Knot.Link.IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    ((isSmoothFamily_iff G).2 hG).comp (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    (isSmoothFamily_iff _).1 (hF'.glue hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num)
      (by norm_num) fun u hu hu' => ?_), fun u => ?_, ?_, ?_⟩
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), hF1, hG0]
  · change (ite _ _ _ : Knot.Link _ _ _).IsMorse
    split_ifs
    · exact hFM _
    · exact hGM _
  · simp [hF0]
  · change ite _ _ _ = L''
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num), hG1]

/-! ### Invariants -/

/-- Links that are isotopic in the class of Morse links have the same number of critical points of
the height on each component. -/
theorem numCritical_eq_of_morseIsotopic (h : MorseIsotopic L L') (i : Fin n) :
    numCritical L i = numCritical L' i := by
  obtain ⟨F, hF, hM, rfl, rfl⟩ := h
  exact Kontsevich.LinkInvariance.numCritical_eq_of_isMorse_family hF zero_le_one (fun u _ => hM u) i

/-- The Kontsevich integral takes the same value on knots that are isotopic in the class of Morse
knots. -/
theorem integral_eq_of_morseIsotopic
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : MorseIsotopic K K') : integral K = integral K' := by
  obtain ⟨hK, hK'⟩ := isMorse_of_morseIsotopic h
  have h1 := Kontsevich.Invariance.finalIntegral_eq_of_isotopic hK hK' (isotopicB_of_morseIsotopic h)
  rw [Kontsevich.Invariance.finalIntegral_knot hK, Kontsevich.Invariance.finalIntegral_knot hK',
    numCritical_eq_of_morseIsotopic h] at h1
  exact ((Kontsevich.isUnit_integral hump).ringInverse.pow _).mul_left_injective h1

/-! ### Examples -/

/-- A Morse link is isotopic in the class of Morse links to each of its translates. -/
theorem morseIsotopic_translate (h : L.IsMorse) (v : EuclideanSpace ℝ (Fin 3)) :
    MorseIsotopic L (L.translate v) := by
  refine ⟨fun u => L.translate (u • v),
    (isSmoothFamily_iff _).1 (L.isSmoothFamily_translate_smul contDiff_id v), fun u i => ?_, ?_, ?_⟩
  · rw [Knot.Link.deriv_height_translate]
    exact h i
  · exact Knot.Link.ext fun i t => by simp
  · exact Knot.Link.ext fun i t => by simp

/-- The round unknot and the hump, which has one maximum and one minimum more, are isotopic, but not
in the class of Morse knots. -/
theorem not_morseIsotopic_roundUnknot_hump :
    roundUnknot.IsotopicB hump ∧ ¬ MorseIsotopic roundUnknot hump := by
  refine ⟨Kontsevich.Invariance.isotopic_roundUnknot_hump, fun h => ?_⟩
  have h1 := numCritical_eq_of_morseIsotopic h 0
  rw [Kontsevich.numCritical_roundUnknot, Kontsevich.Invariance.numCritical_hump] at h1
  omega

end Published2.KontsevichIntegral.MorseIsotopySanity
