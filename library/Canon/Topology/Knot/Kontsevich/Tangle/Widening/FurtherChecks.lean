import Canon.Topology.Knot.Kontsevich.Tangle

noncomputable section

namespace Tangle

open Set Real

variable {X : TangleSkeleton}

/-- A parameter in the open reading of the domains (`[0, 2π)` on a circle, `(0, 1)` on an
arc) lies in `X.paramDomain`.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem FurtherChecks.mem_paramDomain_of_mem_open {c : X.Component} {s : ℝ}
    (hs : s ∈ Sum.elim (fun _ => Ico 0 (2 * π)) (fun _ => Ioo 0 1) c) :
    s ∈ X.paramDomain c := by
  rcases c with i | j
  · exact hs
  · exact Ioo_subset_Icc_self hs

/-- On a tangle transverse to the top and bottom faces, a critical point of the height
lies in the open reading of the domains: never at an end of an arc.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem FurtherChecks.mem_open_of_deriv_eq_zero (T : Tangle X)
    (hT : ∀ j, deriv (fun s => T.arc j s 2) 0 ≠ 0 ∧ deriv (fun s => T.arc j s 2) 1 ≠ 0)
    {c : X.Component} {s : ℝ} (hs : s ∈ X.paramDomain c)
    (hd : deriv (fun s => T.curve c s 2) s = 0) :
    s ∈ Sum.elim (fun _ => Ico 0 (2 * π)) (fun _ => Ioo 0 1) c := by
  rcases c with i | j
  · exact hs
  · obtain ⟨h0, h1⟩ := hs
    refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩
    · rintro rfl
      exact (hT j).1 hd
    · rintro rfl
      exact (hT j).2 hd

/-- The three readings of the arc ends agree for a Morse tangle transverse to the top and bottom
faces: `T.IsMorse` (ends tested, a critical end must be nondegenerate) holds exactly when the
Morse condition holds with the ends left out, and exactly when it holds with no end critical.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem isMorse_readings_agree_of_transverse (T : Tangle X)
    (hT : ∀ j, deriv (fun s => T.arc j s 2) 0 ≠ 0 ∧ deriv (fun s => T.arc j s 2) 1 ≠ 0) :
    (T.IsMorse ↔
      IsMorseCurveFamily (fun c => Sum.elim (fun _ => Ico 0 (2 * π)) (fun _ => Ioo 0 1) c)
        T.curve) ∧
    (T.IsMorse ↔ T.IsMorse ∧
      ∀ j, deriv (fun s => T.arc j s 2) 0 ≠ 0 ∧ deriv (fun s => T.arc j s 2) 1 ≠ 0) :=
  ⟨⟨fun h c s hs => h c s (FurtherChecks.mem_paramDomain_of_mem_open hs),
    fun h c s hs hd => h c s (FurtherChecks.mem_open_of_deriv_eq_zero T hT hs hd) hd⟩,
    ⟨fun h => ⟨h, hT⟩, And.left⟩⟩

/-- The three readings of the arc ends agree for a strict Morse tangle transverse to the top and
bottom faces: `T.IsStrictMorse` (ends tested; distinct critical values across all components,
circles and arcs) holds exactly when strict Morse holds with the ends left out, and exactly when
it holds with no end critical.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem isStrictMorse_readings_agree_of_transverse (T : Tangle X)
    (hT : ∀ j, deriv (fun s => T.arc j s 2) 0 ≠ 0 ∧ deriv (fun s => T.arc j s 2) 1 ≠ 0) :
    (T.IsStrictMorse ↔
      IsStrictMorseCurveFamily (fun c => Sum.elim (fun _ => Ico 0 (2 * π)) (fun _ => Ioo 0 1) c)
        T.curve) ∧
    (T.IsStrictMorse ↔ T.IsStrictMorse ∧
      ∀ j, deriv (fun s => T.arc j s 2) 0 ≠ 0 ∧ deriv (fun s => T.arc j s 2) 1 ≠ 0) :=
  ⟨⟨fun h => ⟨(T.isMorse_readings_agree_of_transverse hT).1.1 h.1,
      fun c s hs c' s' hs' => h.2 c s (FurtherChecks.mem_paramDomain_of_mem_open hs) c' s'
        (FurtherChecks.mem_paramDomain_of_mem_open hs')⟩,
    fun h => ⟨(T.isMorse_readings_agree_of_transverse hT).1.2 h.1,
      fun c s hs c' s' hs' hd hd' => h.2 c s (FurtherChecks.mem_open_of_deriv_eq_zero T hT hs hd) c' s'
        (FurtherChecks.mem_open_of_deriv_eq_zero T hT hs' hd') hd hd'⟩⟩,
    ⟨fun h => ⟨h, hT⟩, And.left⟩⟩

end Tangle

namespace ParametrizedLink

open Set Real

/-- A strict Morse link is Morse.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem IsStrictMorse.isMorse {n : ℕ} {L : ParametrizedLink n} (h : L.IsStrictMorse) :
    L.IsMorse :=
  h.1

/-- The empty link (`n = 0`) is Morse, vacuously: it has no component.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem isMorse_of_zero (L : ParametrizedLink 0) : L.IsMorse :=
  fun i => i.elim0

/-- The empty link (`n = 0`) is strict Morse, vacuously: it has no component.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem isStrictMorse_of_zero (L : ParametrizedLink 0) : L.IsStrictMorse :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- Two points `γ c s`, `γ c' s'` of a link (`γ i θ = L (i, e^{iθ})`) are equal exactly when
`c = c'` and `e^{is} = e^{is'}` (by `injective'`).
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem toFun_exp_eq_toFun_exp_iff {n : ℕ} (L : ParametrizedLink n) (c c' : Fin n) (s s' : ℝ) :
    L.toFun (c, Circle.exp s) = L.toFun (c', Circle.exp s') ↔
      c = c' ∧ Circle.exp s = Circle.exp s' :=
  ⟨fun h => Prod.ext_iff.1 (L.injective' h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Two points `γ c s`, `γ c' s'` of a link are equal exactly when `c = c'` and `s, s'` differ by
a multiple of `2π`: the same-point conclusion of strict Morse handles `2π`-periodicity.
See more: cdm-vassiliev-book, §8.1.2, Definition, p. 228.
Catalogue: qt-def-morse-link. -/
theorem toFun_exp_eq_toFun_exp_iff_exists_int {n : ℕ} (L : ParametrizedLink n) (c c' : Fin n)
    (s s' : ℝ) :
    L.toFun (c, Circle.exp s) = L.toFun (c', Circle.exp s') ↔
      c = c' ∧ ∃ m : ℤ, s = s' + m * (2 * π) := by
  rw [L.toFun_exp_eq_toFun_exp_iff, Circle.exp_eq_exp]

end ParametrizedLink
