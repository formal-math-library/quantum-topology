import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.CurlDiagramOf
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Code
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MinimalDiagram
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MoveSound
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The words of the diagrams of a knot

* `VolumeConjecture.Expansion.SignedWord.exists_isCodeOf`: a knot has a word with as many
  crossings as its crossing number.
* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.crossingNumber_le`: no word has fewer.
* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.word_succ_div_ne`: in such a least word no
  crossing is met twice in a row, as it would be a curl.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

open Canon Knot Diagram

variable {W W' : SignedWord}

/-- The visits of a word given by a list of visits. -/
theorem visits_eq {l : List (Fin W.size × Bool)} (h : W.word = l.map visitCode) : W.visits = l := by
  rw [visits, h, List.filterMap_map]
  refine (List.filterMap_congr fun v _ => ?_).trans l.filterMap_some
  simp only [Function.comp_apply, visitCode_div_two, Fin.is_lt, dite_true, visitCode_mod_two,
    Fin.eta]
  cases v with
  | mk a b => cases b <;> rfl

/-- A list of all the visits without repetition makes a valid word. -/
theorem valid_of_word {l : List (Fin W.size × Bool)} (h : W.word = l.map visitCode)
    (hl : l.Nodup) (hall : ∀ v, v ∈ l) : W.Valid := by
  refine (List.perm_ext_iff_of_nodup (h ▸ hl.map visitCode_injective) List.nodup_range).2
    fun x => ?_
  rw [h, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, -, rfl⟩
    cases b <;> simp [visitCode]
    omega
  · intro hx
    obtain ⟨v, rfl⟩ := exists_visitCode_eq hx
    exact ⟨v, hall _, rfl⟩

/-- The circle of a valid word runs from each position to the next one. -/
theorem Valid.gauss_next (h : W.Valid) {k : ℕ} (hk : k < W.visits.length) :
    W.gauss.next W.visits[k] =
      W.visits[(k + 1) % W.visits.length]'(Nat.mod_lt _ (by omega)) :=
  List.formPerm_apply_getElem _ h.visits_nodup k hk

/-- A Gauss diagram read along its circle is the diagram of the word. -/
theorem isIso_gauss {G : GaussDiagram} {l : List (Fin G.numArrows × Bool)}
    (hs : W.size = G.numArrows) (hw : W.word = l.map visitCode)
    (hsign : ∀ a : Fin G.numArrows, W.signs.getD a false = G.isPositive a)
    (hl : l.formPerm = G.next) (he : G.numEmptyCircles = if G.numArrows = 0 then 1 else 0) :
    G.IsIso W.gauss := by
  obtain ⟨n, k, next, pos⟩ := G
  dsimp only at *
  subst hs
  refine ⟨he, Equiv.refl _, fun a => ?_, fun x => ?_⟩
  · show W.signs[(a : ℕ)] = pos a
    rw [← hsign a, List.getD_eq_getElem]
  · show W.visits.formPerm x = next x
    rw [visits_eq hw, hl]

/-- **A Gauss diagram of one circle is the diagram of a word.** -/
theorem exists_isIso_gauss {G : GaussDiagram} (hG : G.numCircles = 1) :
    ∃ W : SignedWord, W.Valid ∧ W.size = G.numArrows ∧ G.IsIso W.gauss := by
  have mk : ∀ l : List (Fin G.numArrows × Bool), l.Nodup → (∀ v, v ∈ l) → l.formPerm = G.next →
      (G.numEmptyCircles = if G.numArrows = 0 then 1 else 0) →
      ∃ W : SignedWord, W.Valid ∧ W.size = G.numArrows ∧ G.IsIso W.gauss := by
    intro l hnd hall hl he
    let W : SignedWord := ⟨l.map visitCode, List.ofFn G.isPositive⟩
    have hs : W.size = G.numArrows := List.length_ofFn
    have hi : G.IsIso W.gauss := isIso_gauss (l := l) hs rfl
      (fun a => by rw [List.getD_eq_getElem _ _ (by simp [W]), List.getElem_ofFn]) hl he
    let c : Fin G.numArrows × Bool ≃ Fin W.size × Bool :=
      (finCongr hs.symm).prodCongr (Equiv.refl Bool)
    refine ⟨W, valid_of_word (l := l.map c) ?_ (hnd.map c.injective)
      (fun v => List.mem_map.2 ⟨c.symm v, hall _, c.apply_symm_apply v⟩), hs, hi⟩
    rw [List.map_map]
    rfl
  rw [GaussDiagram.numCircles_eq_card_quotient] at hG
  rcases Nat.eq_zero_or_pos G.numArrows with h0 | hpos
  · have hempty : IsEmpty (Fin G.numArrows × Bool) := ⟨fun v => absurd v.1.isLt (by omega)⟩
    have hq : Nat.card (Quotient G.circleSetoid) = 0 := by
      have : IsEmpty (Quotient G.circleSetoid) := ⟨fun q => q.inductionOn hempty.false⟩
      exact Nat.card_of_isEmpty
    refine mk [] List.nodup_nil (fun v => (hempty.false v).elim)
      (Equiv.ext fun v => (hempty.false v).elim) ?_
    rw [if_pos h0]
    omega
  · let x₀ : Fin G.numArrows × Bool := (⟨0, hpos⟩, true)
    have : Nonempty (Quotient G.circleSetoid) := ⟨Quotient.mk _ x₀⟩
    have hq : 0 < Nat.card (Quotient G.circleSetoid) := Nat.card_pos
    have hsub : Subsingleton (Quotient G.circleSetoid) :=
      (Nat.card_eq_one_iff_unique.1 (by omega)).1
    have hrel : ∀ y, G.next.SameCycle x₀ y := fun y => by
      obtain ⟨k, hk⟩ := GaussDiagram.circleSetoid_iff.1
        (Quotient.exact (Subsingleton.elim (Quotient.mk G.circleSetoid x₀) (Quotient.mk _ y)))
      exact ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow, hk]⟩
    have hx₀ : x₀ ∈ G.next.support := by
      rw [Equiv.Perm.mem_support]
      intro hfix
      obtain ⟨k, hk⟩ := hrel (⟨0, hpos⟩, false)
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hk
      simp [x₀] at hk
    refine mk (G.next.toList x₀) (G.next.nodup_toList x₀)
      (fun v => Equiv.Perm.mem_toList_iff.2 ⟨hrel v, hx₀⟩)
      (Equiv.ext fun y => ?_) (by rw [if_neg hpos.ne']; omega)
    rw [Equiv.Perm.formPerm_toList, (hrel y).cycleOf_apply]

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **A knot has a word with as many crossings as its crossing number.** -/
theorem exists_isCodeOf (h₀ : K₀.toSphere.IsotopicB K) :
    ∃ W : SignedWord, W.IsCodeOf K ∧ W.size = crossingNumber K₀ := by
  obtain ⟨P, o, hP, hc⟩ := PD.exists_isDiagramOf_numCrossings_eq K₀
  have hR := PD.isDiagramOf_iff_represents.1 hP
  have hG : (P.toLinkDiagram o).gaussDiagram.numCircles = 1 :=
    (P.toLinkDiagram o).numCircles_gaussDiagram.trans hR.numComponents_eq
  obtain ⟨W, hv, hs, hi⟩ := exists_isIso_gauss hG
  refine ⟨W, ⟨hv, K₀, hR.of_isIso (LinkDiagram.isIso_of_gaussDiagram ?_), .inl h₀⟩, hs.trans hc⟩
  rwa [W.gaussDiagram_diagram]

/-- A code of a knot that has a curl has more crossings than the crossing number of the knot. -/
theorem crossingNumber_lt_of_curl {P : PD} {o : P.Orientation} (h : P.IsDiagramOf o K₀)
    {d : P.Dart} (hd : P.edge d = P.rot d) : crossingNumber K₀ < P.numCrossings := by
  obtain ⟨X, he, -⟩ := P.isPlanar.exists_erases_curl hd
  obtain ⟨o₁, ho⟩ := he.exists_erasesCarrying o
  obtain ⟨M, hM⟩ := LinkDiagram.IsPlanar.exists_represents (X.toLinkDiagram_isPlanar o₁)
  have hM' : X.IsDiagramOf o₁ (Link.ofPeriodOne M (Equiv.refl _)) := by
    rw [PD.isDiagramOf_iff_represents, Link.toPeriodOne_ofPeriodOne]
    exact hM
  have hn : M.numComponents = 1 :=
    hM'.numComponents_eq.symm.trans ((he.numComponents_eq (List.nodup_singleton _)).trans
      h.numComponents_eq)
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, X.IsDiagramOf o₁ L₁ := by
    revert hM'
    generalize Link.ofPeriodOne M (Equiv.refl _) = L₂
    revert L₂
    rw [hn]
    exact fun L₂ hL₂ => ⟨L₂, hL₂⟩
  obtain ⟨σ, hσ⟩ := (hL₁.of_erasesCarrying_curl hd ho).equivalent h
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [Link.reindex_one] at hσ
  refine (crossingNumber_le (hL₁.of_isotopic hσ)).trans_lt ?_
  obtain ⟨f, r, hf, -⟩ := ho
  have hcard := Fintype.card_lt_of_injective_of_notMem f hf.2.1 (b := d.1)
    (fun ⟨x, hx⟩ => (hf.2.2.1 d.1).1 (List.mem_singleton_self _) x hx)
  simpa using hcard

/-- The word of a knot is that of a code of one of the two knots in space. -/
theorem IsCodeOf.exists_represents (h : W.IsCodeOf K) (h₀ : K₀.toSphere.IsotopicB K) :
    ∃ (D : LinkDiagram) (K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      D.numCrossings = W.size ∧ (D = W.diagram ∨ D = W.diagram.reverse) ∧
      K₁.IsotopicB K₀ ∧ D.Represents K₁.toPeriodOne := by
  obtain ⟨-, L, hL, hK | hK⟩ := h
  · exact ⟨W.diagram, L, rfl, .inl rfl, Link.isotopic_of_isotopic_toSphere (hK.trans h₀.symm), hL⟩
  · refine ⟨W.diagram.reverse, L.reverse, rfl, .inr rfl,
      Link.isotopic_of_isotopic_toSphere (hK.trans h₀.symm), ?_⟩
    rw [Link.toPeriodOne_reverse]
    exact hL.reverse

/-- **No word of a knot has fewer crossings than the crossing number.** -/
theorem IsCodeOf.crossingNumber_le (h : W.IsCodeOf K) (h₀ : K₀.toSphere.IsotopicB K) :
    crossingNumber K₀ ≤ W.size := by
  obtain ⟨D, K₁, hn, -, hiso, hR⟩ := h.exists_represents h₀
  obtain ⟨P, o, hi⟩ := PD.exists_toLinkDiagram_isIso_of_represents hR
  have hP : P.IsDiagramOf o K₀ :=
    (PD.isDiagramOf_iff_represents.2 (hR.of_isIso hi.symm)).of_isotopic hiso
  obtain ⟨-, e, -⟩ := hi
  have he : P.numCrossings = D.numCrossings := Fin.equiv_iff_eq.1 ⟨e⟩
  exact hn ▸ he ▸ Expansion.crossingNumber_le hP

/-- An edge of a code between two neighbouring slots of one crossing is a curl. -/
theorem exists_curl_of_isIso {P : PD} {o : P.Orientation} {D : LinkDiagram}
    (hi : (P.toLinkDiagram o).IsIso D) {c : Fin D.numCrossings} {s : Fin 4}
    (hs : D.edge (c, s) = (c, s + 1)) : ∃ d : P.Dart, P.edge d = P.rot d := by
  obtain ⟨-, e, -, he⟩ := hi
  refine ⟨P.slotDart o (e.symm c, s), ?_⟩
  have h := he (e.symm c, s)
  rw [show Prod.map e id (e.symm c, s) = (c, s) from Prod.ext (e.apply_symm_apply c) rfl, hs] at h
  have h1 : (P.toLinkDiagram o).edge (e.symm c, s) = (e.symm c, s + 1) :=
    e.injective.prodMap Function.injective_id
      (h.trans (Prod.ext (e.apply_symm_apply c).symm rfl))
  refine (P.slotDart_toLinkDiagram_edge o (e.symm c, s)).symm.trans
    ((congrArg (P.slotDart o) h1).trans (Prod.ext rfl ?_))
  show P.underInPos o (e.symm c) + (ZMod.finEquiv 4) (s + 1) =
    P.underInPos o (e.symm c) + (ZMod.finEquiv 4) s + 1
  rw [add_assoc, map_add, map_one]

/-- **In a least word no crossing is met twice in a row.** -/
theorem IsCodeOf.word_succ_div_ne (h : W.IsCodeOf K) (h₀ : K₀.toSphere.IsotopicB K)
    (hmin : W.size = crossingNumber K₀) {k : ℕ} (hk : k < W.word.length) :
    W.word.getD ((k + 1) % W.word.length) 0 / 2 ≠ W.word.getD k 0 / 2 := by
  intro heq
  obtain ⟨D, K₁, hn, hD, hiso, hR⟩ := h.exists_represents h₀
  have hv := h.1
  have hlen : W.visits.length = W.word.length := by rw [← hv.map_visits, List.length_map]
  have hk' : k < W.visits.length := hlen ▸ hk
  have hnext := hv.gauss_next hk'
  have hget : ∀ (i : ℕ) (hi : i < W.visits.length),
      W.word.getD i 0 = visitCode W.visits[i] := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi)]
    simp only [← hv.map_visits, List.getElem_map]
  have hm : (k + 1) % W.word.length < W.visits.length := hlen.symm ▸ Nat.mod_lt _ (by omega)
  rw [hget k hk', hget _ hm, visitCode_div_two, visitCode_div_two, Fin.val_inj] at heq
  simp only [← hlen] at heq
  generalize hx : W.visits[k] = x at hnext heq
  generalize hy : W.visits[(k + 1) % W.visits.length]'(Nat.mod_lt _ (by omega)) = y at hnext heq
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  dsimp only at heq
  subst heq
  have hb : b' = !b := by
    by_contra hne
    have hb' : b' = b := by
      revert hne
      cases b <;> cases b' <;> simp
    subst hb'
    have hi := hv.visits_nodup.getElem_inj_iff.1 (hy.trans hx.symm)
    have := hv.length_word
    rcases (show k + 1 ≤ W.visits.length by omega).lt_or_eq with hlt | hlast
    · rw [Nat.mod_eq_of_lt hlt] at hi
      omega
    rw [hlast, Nat.mod_self] at hi
    omega
  subst hb
  have hedge := LinkDiagram.edge_of_next (D := W.diagram) (v := (a', b)) (w := (a', !b))
    ((W.gauss.gaussDiagram_toLinkDiagram_next (a', b)).trans hnext)
  have adj : ∀ p b : Bool,
      let out : Fin 4 := if b then (if p then 1 else 3) else 2
      let inn : Fin 4 := if !b then (if p then 3 else 1) else 0
      inn = out + 1 ∨ out = inn + 1 := by decide
  obtain ⟨s, hs⟩ : ∃ s, W.diagram.edge (a', s) = (a', s + 1) := by
    rcases adj (W.diagram.isPositive a') b with h1 | h1
    · exact ⟨_, hedge.1.trans (Prod.ext rfl h1)⟩
    · exact ⟨_, hedge.2.trans (Prod.ext rfl h1)⟩
  obtain ⟨c', s', hs'⟩ : ∃ c s, D.edge (c, s) = (c, s + 1) := by
    rcases hD with rfl | rfl
    · exact ⟨a', s, hs⟩
    · refine ⟨a', s + 2, ?_⟩
      show (W.diagram.rotate fun _ => 2).edge (a', s + 2) = _
      erw [UnorientedDiagram.rotate_edge]
      rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero, hs]
      exact Prod.ext rfl ((by decide : ∀ u : Fin 4, u + 1 - 2 = u + 2 + 1) s)
  obtain ⟨P, o, hi⟩ := PD.exists_toLinkDiagram_isIso_of_represents hR
  obtain ⟨d, hd⟩ := exists_curl_of_isIso hi hs'
  have hP : P.IsDiagramOf o K₀ :=
    (PD.isDiagramOf_iff_represents.2 (hR.of_isIso hi.symm)).of_isotopic hiso
  have hlt := crossingNumber_lt_of_curl hP hd
  obtain ⟨-, e, -⟩ := hi
  have he : P.numCrossings = D.numCrossings := Fin.equiv_iff_eq.1 ⟨e⟩
  omega

end VolumeConjecture.Expansion.SignedWord
