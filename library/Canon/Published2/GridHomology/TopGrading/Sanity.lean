/-
Tests for the top total Alexander grading.
-/
import Canon.Grid.Homology.Witnesses.TrefoilFive
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Grid.UnlinkFour
import Canon.Published2.GridHomology.TopGrading

/-!
# Tests for the top total Alexander grading

It is the genus `0` of the unknot and `1` of the trefoil, and for the Hopf link it is `1`, the sum
of the two gradings `1 / 2`.
-/

namespace Published2.GridHomology.TopGradingSanity

open Grid Grid.Diagram

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Example. The top grading of the unknot is zero. -/
theorem isTopTotalGrading_unknot (S : SignAssignment 2) :
    IsTopTotalGrading unknotTwo k S.sign {0} 0 := by
  simp only [IsTopTotalGrading, gridHomology_eq _ k _ _ (S.isSignFunction k)]
  obtain ⟨e⟩ := unknotTwo_blockedHomology_hat k S.sign
  refine ⟨⟨0, fun _ => 0, by simp, e.toEquiv.nontrivial⟩, ?_⟩
  rintro _ ⟨d, s, rfl, h⟩
  by_contra hs
  have := unknotTwo_blockedHomology_hat_subsingleton k S.sign d s fun h => hs (by
    obtain ⟨-, rfl⟩ := Prod.mk.inj h; simp)
  exact not_subsingleton _ this

/-- Example. The top grading of the trefoil is one, its genus. -/
theorem isTopTotalGrading_trefoil (S : SignAssignment 5) :
    IsTopTotalGrading trefoilFive k S.sign {0} 1 := by
  simp only [IsTopTotalGrading, gridHomology_eq _ k _ _ (S.isSignFunction k)]
  obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 (by decide +kernel :
    Fintype.card trefoilFive.Component = 1)
  have hsum : ∀ s : trefoilFive.Component → ℚ, ∑ c, s c = s c₀ := fun s =>
    Fintype.sum_eq_single c₀ fun c h => absurd (hc₀ c) h
  obtain ⟨e⟩ := trefoilFive_blockedHomology_two_one k S.sign
  refine ⟨⟨2, fun _ => 1, hsum _, e.toEquiv.nontrivial⟩, ?_⟩
  rintro _ ⟨d, s, rfl, h⟩
  by_contra hs
  have := trefoilFive_blockedHomology_subsingleton_of_lt k S.sign d s fun c => by
    rw [hc₀ c, ← hsum s]
    exact not_le.1 hs
  exact not_subsingleton _ this

/-- Example. The top total grading of the Hopf link is one, the sum of the gradings `1 / 2` of the
two components, whichever variables are set to zero. -/
theorem isTopTotalGrading_hopf (S : SignAssignment 4) (Z : Finset (Fin 4)) :
    IsTopTotalGrading hopfFour k S.sign Z 1 := by
  simp only [IsTopTotalGrading, gridHomology_eq _ k _ _ (S.isSignFunction k)]
  have hs : ∑ _c : hopfFour.Component, (1 / 2 : ℚ) = 1 := by simp [hopfFour_card_component]
  obtain ⟨e⟩ := hopfFour_blockedHomology_top k S.sign Z
  refine ⟨⟨1, fun _ => 1 / 2, hs, e.toEquiv.nontrivial⟩, ?_⟩
  rintro _ ⟨d, s, rfl, h⟩
  by_contra hlt
  have := hopfFour_blockedHomology_subsingleton k S.sign Z d s (not_le.1 hlt).le fun h => hlt (by
    obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hs.le)
  exact not_subsingleton _ this

/-- Example. The top total grading of the unlink of two components is zero. -/
theorem isTopTotalGrading_unlink (S : SignAssignment 4) (Z : Finset (Fin 4)) :
    IsTopTotalGrading unlinkFour k S.sign Z 0 := by
  simp only [IsTopTotalGrading, gridHomology_eq _ k _ _ (S.isSignFunction k)]
  obtain ⟨e⟩ := unlinkFour_blockedHomology_zero k Z S
  refine ⟨⟨0, fun _ => 0, by simp, e.toEquiv.nontrivial⟩, ?_⟩
  rintro _ ⟨d, s, rfl, h⟩
  by_contra hlt
  have hs : s ≠ fun _ => 0 := fun h => hlt (by simp [h])
  have := unlinkFour_blockedHomology_subsingleton k Z S.sign d s (not_le.1 hlt).le
    (fun h => hs (Prod.mk.inj h).2) fun h => hs (Prod.mk.inj h).2
  exact not_subsingleton _ this

/-- Non-example. The top grading of the trefoil is not zero. -/
theorem not_isTopTotalGrading_trefoil (S : SignAssignment 5) :
    ¬ IsTopTotalGrading trefoilFive k S.sign {0} 0 := fun h =>
  zero_ne_one (h.unique (isTopTotalGrading_trefoil k S))

omit [Nontrivial k] in
/-- Property. When a variable of every component is set to zero, there is a top grading as soon as
the homology is not zero. -/
theorem exists_isTopTotalGrading {n : ℕ} (G : Diagram n) (S : SignAssignment n)
    (Z : Finset (Fin n)) (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) {d : ℤ}
    {s : G.Component → ℚ} (h : Nontrivial (G.gridHomology k S.sign Z d s)) :
    ∃ g, IsTopTotalGrading G k S.sign Z g := by
  simp only [IsTopTotalGrading, gridHomology_eq _ k _ _ (S.isSignFunction k)] at h ⊢
  have hfin := (G.finite_setOf_nontrivial_blockedHomology_of_isSignFunction k (S.isSignFunction k) Z
    hZ).image fun p => ∑ c, p.2 c
  have heq : {a | ∃ (d : ℤ) (s : G.Component → ℚ),
      ∑ c, s c = a ∧ Nontrivial (G.blockedHomology k S.sign Z d s)} =
      (fun p : ℤ × (G.Component → ℚ) => ∑ c, p.2 c) ''
        {p | Nontrivial (G.blockedHomology k S.sign Z p.1 p.2)} := by
    ext a
    exact ⟨fun ⟨d, s, h, h'⟩ => ⟨(d, s), h', h⟩, fun ⟨p, h', h⟩ => ⟨p.1, p.2, h, h'⟩⟩
  rw [← heq] at hfin
  exact (hfin.exists_maximal ⟨_, d, s, rfl, h⟩).imp fun g hg =>
    ⟨hg.prop, fun b hb => le_of_not_gt fun hlt => hg.not_prop_of_gt hlt hb⟩

end Published2.GridHomology.TopGradingSanity
