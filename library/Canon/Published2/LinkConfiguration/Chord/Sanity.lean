/-
Tests for the Jacobi diagrams with one chord on a link.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordTangle
import Canon.Jacobi.DiagramEquivalence
import Canon.Kontsevich.SliceSpace.Sanity
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.LowDegree
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.FurtherNotions.StuRelations
import Canon.Lemmas.StrandChord.Chords
import Canon.Published2.LinkConfiguration.Chord
import Canon.Published2.LinkIntegral.Integral.Sanity

/-!
# Tests for `Canon.Published2.LinkConfiguration.Chord`

The diagram has degree one.  On circles every diagram of two legs without trivalent vertices is one
of these diagrams, given by the pair of the components of its legs.  The chord is isolated when both
ends are on one component; between two components of a link its configuration space integral is the
linking number.  On strands it is the diagram of the chord diagram with one chord.
-/

namespace Published2.LinkConfiguration.ChordSanity

open FiniteTypeFoundations Jacobi Jacobi.Diagram
open scoped Manifold

variable {S : Type} [DecidableEq S]

/-- Value: the diagram has degree one. -/
theorem degree_chord (i j : S) : (chord i j).degree = 1 := by
  have hV : Fintype.card (chord i j).V = 0 := Fintype.card_empty
  have hL : Fintype.card (chord i j).L = 2 := Fintype.card_fin 2
  rw [TangleDiagram.degree, hV, hL]

/-- Property: the legs are on the components `i` and `j`. -/
theorem site_chord (i j : S) :
    (chord i j).site (0 : Fin 2) = i ∧ (chord i j).site (1 : Fin 2) = j := by
  constructor
  · refine (chord i j).site_eq_of_mem ?_
    show (0 : Fin 2) ∈ (if i = i then [0] else []) ++ if i = j then [1] else []
    rw [if_pos rfl]
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  · refine (chord i j).site_eq_of_mem ?_
    show (1 : Fin 2) ∈ (if j = i then [0] else []) ++ if j = j then [1] else []
    rw [if_pos (rfl : j = j)]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- On three strands, the chord from the first strand to the third one. -/
theorem numLegs_chord_three :
    (List.finRange 3).map (chord (0 : Fin 3) 2).numLegs = [1, 0, 1] := by
  decide

/-- The chord has one leg on each of its two strands, and no other. -/
theorem numLegs_chord (i j s : S) :
    (chord i j).numLegs s = (if s = i then 1 else 0) + if s = j then 1 else 0 := by
  change ((if s = i then ([0] : List (Fin 2)) else []) ++ if s = j then [1] else []).length = _
  split_ifs <;> rfl

/-- The end points of the chord in the chord diagrams on strands: the first one lies on the strand
`i`, the second one on the strand `j`. -/
def place (i j : S) : Fin 2 → S × ℕ :=
  ![(i, 0), (j, 1)]

omit [DecidableEq S] in
theorem place_injective (i j : S) : Function.Injective (place i j) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [place]

/-- The diagram is the one of the official chord diagram with one chord between the two strands. -/
theorem iso_chordTangle (i j : S) (κ : S → SiteKind) :
    TangleDiagram.Iso κ (chord i j) (chordTangle (StrandChord.Diagram.chord i j)) := by
  have hinv : Function.Involutive (Equiv.swap (0 : Fin 2) 1) := Equiv.swap_apply_self 0 1
  have hne : ∀ l, Equiv.swap (0 : Fin 2) 1 l ≠ l := by decide
  have hmem : ∀ a, s(place i j a, place i j (Equiv.swap (0 : Fin 2) 1 a)) ∈
      ({s((i, 0), (j, 1))} : Finset (Sym2 (S × ℕ))) := by
    intro a
    fin_cases a <;> simp [place, Sym2.eq_swap]
  have hvalid : StrandChord.Raw.IsValid ({s((i, 0), (j, 1))} : Finset (Sym2 (S × ℕ))) :=
    StrandChord.Raw.isValid_singleton (by simp)
  refine TangleDiagram.Iso.trans (E := placedTangle (place i j) _ hinv hne) ?_
    (chordTangle_ofRaw_iso hinv hne (place_injective i j) hvalid hmem ?_ κ)
  · refine TangleDiagram.Iso.of_pair (D := chord i j)
      (E := placedTangle (place i j) _ hinv hne) (Equiv.equivOfIsEmpty Empty (Fin 0))
      (Equiv.refl (Fin 2)) ?_ ?_
    · rintro (⟨v, _⟩ | a)
      · exact v.elim
      · rfl
    · intro x
      refine SiteKind.SameLegs.of_eq _ ?_
      change sortByHeight (place i j) x =
        ((if x = i then ([0] : List (Fin 2)) else []) ++ if x = j then [1] else []).map
          (Equiv.refl _)
      refine eq_of_increasing (pairwise_sortByHeight (place_injective i j) x) ?_ ?_
      · split_ifs <;> simp [place]
      · intro a
        rw [mem_sortByHeight]
        fin_cases a <;> split_ifs <;> simp_all [place, eq_comm]
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := StrandChord.Raw.mem_points.mp hz
    rw [Finset.mem_singleton] at hc
    subst hc
    rcases Sym2.mem_iff.mp hzc with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- A bijection of at most two legs keeps them in cyclic order. -/
theorem equivalent_of_iso {T : Type} {D E : TangleDiagram T} (hL : Fintype.card D.L ≤ 2)
    (h : TangleDiagram.Iso (fun _ => SiteKind.asterisk) D E) :
    TangleDiagram.Equivalent (fun _ => true) D E := by
  obtain ⟨f, g, r, he, hl⟩ := FurtherNotions.Stu.equivalentAt_of_iso h
  refine ⟨f, g, r, he, fun s =>
    TangleDiagram.isRotated_of_perm_of_length_le_two (hl s) ?_⟩
  rw [List.length_map]
  exact ((D.legs_nodup s).length_le_card).trans hL

/-- Property: every diagram on circles with two legs and no trivalent vertex is such a diagram. -/
theorem exists_equivalent_chord (D : TangleDiagram S) (hV : Fintype.card D.V = 0)
    (hL : Fintype.card D.L = 2) :
    ∃ i j, TangleDiagram.Equivalent (fun _ => true) (chord i j) D := by
  obtain ⟨i, j, h⟩ :=
    D.exists_iso_strandChord (κ := fun _ => SiteKind.asterisk) (fun _ => rfl) hV hL
  exact ⟨i, j, equivalent_of_iso (Fintype.card_fin 2).le h⟩

/-- Property: two such diagrams are equivalent exactly when they join the same components. -/
theorem equivalent_chord_iff (i j k l : S) :
    TangleDiagram.Equivalent (fun _ => true) (chord i j) (chord k l) ↔ s(i, j) = s(k, l) := by
  constructor
  · rintro ⟨-, g, -, -, hl⟩
    have h0 := TangleDiagram.site_of_iso g hl (0 : Fin 2)
    have h1 := TangleDiagram.site_of_iso g hl (1 : Fin 2)
    rw [(site_chord i j).1] at h0
    rw [(site_chord i j).2] at h1
    have hg : ∀ g : Equiv.Perm (Fin 2), g 0 = 0 ∧ g 1 = 1 ∨ g 0 = 1 ∧ g 1 = 0 := by decide
    rcases hg g with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · have h0' : k = i := ((site_chord k l).1.symm.trans (congrArg _ e0.symm)).trans h0
      have h1' : l = j := ((site_chord k l).2.symm.trans (congrArg _ e1.symm)).trans h1
      rw [h0', h1']
    · have h0' : l = i := ((site_chord k l).2.symm.trans (congrArg _ e0.symm)).trans h0
      have h1' : k = j := ((site_chord k l).1.symm.trans (congrArg _ e1.symm)).trans h1
      rw [h0', h1', Sym2.eq_swap]
  · intro h
    refine equivalent_of_iso (Fintype.card_fin 2).le ?_
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact TangleDiagram.Iso.refl _ _
    · exact SmallDiagram.iso_strandChord_comm (fun _ => rfl) _ _

/-- Property: the chord is isolated exactly when both ends are on one component. -/
theorem hasIsolatedChord_chord_iff (i j : S) :
    Kontsevich.SliceSpace.HasIsolatedChord (chord i j) ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    exact Kontsevich.SliceSpaceSanity.not_hasIsolatedChord_strandChord hij h
  · rintro rfl
    exact Kontsevich.SliceSpaceSanity.hasIsolatedChord_strandChord_self i

/-- Property: the configuration space integral of the chord between two components of a link is
their linking number. -/
theorem integral_chord {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {i j : Fin m}
    (hij : i ≠ j) :
    LinkIntegral.integral LinkIntegral.gaussForm (chord i j) {Sum.inr (0 : Fin 2)} L =
      L.linkingNumber i j := by
  have hiso : TangleDiagram.Iso (fun _ => SiteKind.circle)
      (LinkIntegral.IntegralSanity.chordBetween i j) (chord i j) := by
    refine TangleDiagram.Iso.of_pair (Equiv.equivOfIsEmpty (Fin 0) Empty) (Equiv.refl (Fin 2))
      (fun x => ?_) fun s => ?_
    · rcases x with ⟨v, -⟩ | l
      · exact v.elim0
      · change Fin 2 at l
        fin_cases l <;> rfl
    · exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm
  have hdir : ∀ {V : Type} (G : Diagram V (Fin 2)), IsEmpty V →
      G.IsEdgeDirection {Sum.inr (0 : Fin 2)} := by
    rintro V G hV (⟨v, -⟩ | l)
    · exact hV.elim v
    · have h2 : ∀ a b : Fin 2, a ≠ b → (a = 0 ↔ b ≠ 0) := by decide
      rcases hp : G.pair (Sum.inr l) with ⟨v, -⟩ | l'
      · exact hV.elim v
      · have hne : l ≠ l' := fun e => G.pair_ne (Sum.inr l) (by rw [hp, e])
        simpa [Sum.inr_injective.eq_iff] using h2 l l' hne
  rw [← LinkIntegral.IntegralSanity.integral_chordBetween_eq_linkingNumber L hij]
  exact LinkIntegral.IntegralSanity.integral_iso LinkIntegral.IntegralSanity.gaussForm_swap hiso
    (hdir singleChord inferInstance) (hdir SmallDiagram.chordGraph inferInstance) L

end Published2.LinkConfiguration.ChordSanity
