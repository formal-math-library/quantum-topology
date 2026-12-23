import Canon.Topology.Knot.Kontsevich.Tangle

namespace Tangle

variable {X : TangleSkeleton} (T : Tangle X)

/-- If the height has nonzero derivative at both ends of every arc, `T.IsMorse` agrees with the
reading that does not test the arc ends `s = 0, 1`.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem isMorse_readings_agree_of_transverse_due2
    (h : ∀ j, ∀ s ∈ ({0,1} : Set ℝ), deriv (fun s => T.arc j s 2) s ≠ 0) :
    T.IsMorse ↔ IsMorseCurveFamily
      (fun c => X.paramDomain c \ Sum.elim (fun _ => ∅) (fun _ => {0,1}) c) T.curve := by
  constructor
  · intro hM c s hs
    exact hM c s hs.1
  · intro hM c s hs hd
    by_cases hend : s ∈ Sum.elim (fun _ => (∅ : Set ℝ)) (fun _ => ({0,1} : Set ℝ)) c
    · exfalso
      cases c with
      | inl i => exact hend
      | inr j => exact h j s hend hd
    · exact hM c s ⟨hs, hend⟩ hd

/-- If the height has nonzero derivative at both ends of every arc, `T.IsStrictMorse` agrees
with the reading that does not test the arc ends `s = 0, 1`.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem isStrictMorse_readings_agree_of_transverse_due2
    (h : ∀ j, ∀ s ∈ ({0,1} : Set ℝ), deriv (fun s => T.arc j s 2) s ≠ 0) :
    T.IsStrictMorse ↔ IsStrictMorseCurveFamily
      (fun c => X.paramDomain c \ Sum.elim (fun _ => ∅) (fun _ => {0,1}) c) T.curve := by
  have hnot : ∀ c s, deriv (fun s => T.curve c s 2) s = 0 →
      s ∉ Sum.elim (fun _ => (∅ : Set ℝ)) (fun _ => ({0,1} : Set ℝ)) c := by
    intro c s hd hend
    cases c with
    | inl i => exact hend
    | inr j => exact h j s hend hd
  constructor
  · intro hS
    exact ⟨(T.isMorse_readings_agree_of_transverse_due2 h).1 hS.1,
      fun c s hs c' s' hs' hd hd' heq => hS.2 c s hs.1 c' s' hs'.1 hd hd' heq⟩
  · intro hS
    exact ⟨(T.isMorse_readings_agree_of_transverse_due2 h).2 hS.1,
      fun c s hs c' s' hs' hd hd' heq =>
        hS.2 c s ⟨hs, hnot c s hd⟩ c' s' ⟨hs', hnot c' s' hd'⟩ hd hd' heq⟩

end Tangle
