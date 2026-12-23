import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DoubleFork
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedOpen
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedStates
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.TwoEvenVertices

/-!
# Index up to `21 / 4`: the finished states are settled

The survivors behind two and three chain edges are one of the seven shapes, the double fork or a
closed state with two even vertices, but for one state behind two edges; the finished states
behind four and five chain edges are impossible.

## Main results

* `FarTopology.Subfactor.settles_fiveQuarterFinishedTwo`
* `FarTopology.Subfactor.settles_fiveQuarterFinishedThree`
* `FarTopology.Subfactor.settles_fiveQuarterFinishedFour`
* `FarTopology.Subfactor.settles_fiveQuarterFinishedFive`
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration Subfactor.Gap

universe u

namespace FarTopology.Subfactor

/-- **The finished states behind two chain edges are settled**, given the one at position `29`. -/
theorem settles_fiveQuarterFinishedTwo
    (h29 : Settles.{u} 2 (chainState 2 ++ Subf.fiveQuarterFinishedTwo.getD 29 []))
    {t : List LevelUnits} (ht : t ∈ Subf.fiveQuarterFinishedTwo)
    (hshape : fiveQuarterShape (chainState 2 ++ t) = false) :
    Settles.{u} 2 (chainState 2 ++ t) := by
  have hall : ∀ p ∈ finishedSurvivorsTwo, fiveQuarterShape (chainState 2 ++ p.2) = true ∨
      twoEvenDead 2 (chainState 2 ++ p.2) = true ∨
      p.2 = Subf.fiveQuarterFinishedTwo.getD 29 [] := by decide +kernel
  intro 𝔄 _ _ _ _ L hst hR h01 h5 h21 m c c' lv lv' hm hmr hc hc' hn hs
  obtain rfl : m = 0 := hmr.resolve_right (by norm_num)
  rcases hall _ (mem_of_fiveQuarterFinishedTwo hst hR h5 h21 (by simpa using hc)
    (by simpa using hc') ht hs) with h | h | h
  · simp [hshape] at h
  · exact settles_of_twoEvenDead h 𝔄 L hst hR h01 h5 h21 0 c c' lv lv' hm hmr hc hc' hn hs
  · simp only at h
    subst h
    exact h29 𝔄 L hst hR h01 h5 h21 0 c c' lv lv' hm hmr hc hc' hn hs

/-- **The finished states behind three chain edges are settled.** -/
theorem settles_fiveQuarterFinishedThree {t : List LevelUnits}
    (ht : t ∈ Subf.fiveQuarterFinishedThree)
    (hshape : fiveQuarterShape (chainState 3 ++ t) = false) :
    Settles.{u} 3 (chainState 3 ++ t) := by
  have hall : ∀ p ∈ finishedSurvivorsThree, fiveQuarterShape (chainState 3 ++ p.2) = true ∨
      doubleForkLeaf (chainState 3 ++ p.2) = true := by decide +kernel
  intro 𝔄 _ _ _ _ L hst hR h01 h5 h21 m c c' lv lv' hm hmr hc hc' hn hs
  obtain rfl : m = 0 := hmr.resolve_right (by norm_num)
  rcases hall _ (mem_of_fiveQuarterFinishedThree hst hR h5 h21 (by simpa using hc)
    (by simpa using hc') ht hs) with h | h
  · simp [hshape] at h
  · exact settles_doubleFork (by norm_num) h 𝔄 L hst hR h01 h5 h21 0 c c' lv lv' hm hmr hc hc'
      hn hs

/-- **The finished states behind four chain edges are settled.** -/
theorem settles_fiveQuarterFinishedFour {t : List LevelUnits}
    (ht : t ∈ Subf.fiveQuarterFinishedFour) : Settles.{u} 4 (chainState 4 ++ t) :=
  settles_of_false fun _ _ _ _ _ _ hst hR h5 h21 _ _ _ _ _ hm _ hc hc' _ hs =>
    false_of_mem_finishedOpenFour hst hc hc' hs
      (mem_of_fiveQuarterFinishedFour hst hR h5 h21 hm hc hc' ht hs)

/-- **The finished states behind five chain edges are settled.** -/
theorem settles_fiveQuarterFinishedFive {t : List LevelUnits}
    (ht : t ∈ Subf.fiveQuarterFinishedFive) : Settles.{u} 5 (chainState 5 ++ t) :=
  settles_of_false fun _ _ _ _ _ _ hst hR h5 h21 _ _ _ _ _ hm _ hc hc' _ hs =>
    false_of_mem_finishedOpenFive hst h5 h21 hc hc' hs
      (mem_of_fiveQuarterFinishedFive hst hR h5 h21 hm hc hc' ht hs)

end FarTopology.Subfactor
