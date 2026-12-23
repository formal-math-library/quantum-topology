/-
Tests for the Adams operations on Jacobi diagrams.
-/
import Canon.Jacobi.SupportReversal
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Links2.AdamsComposition
import Canon.Published2.Adams
import Canon.Published2.ChordCabling.Sanity
import Canon.Published2.JacobiDiagram.CircleChord

/-!
# Tests for `Published2.Adams.operation`

* `ψ^1` is the identity, `ψ^0` keeps the empty diagram and kills the diagrams with a leg, and
  `ψ^p ∘ ψ^q = ψ^(pq)`.
* `ψ^(-1)` is the reversal of the orientation of the circle.
* `ψ^q` of one chord is `q ^ 2` times one chord.
* On chord diagrams, `ψ^p` for `p ≥ 0` is connected cabling.
* The value of `ψ^2` on two chords that the source computes.
-/

namespace Published2.AdamsSanity

open Jacobi TangleDiagram Published2.Adams Published2.ChordCabling

variable (k : Type*) [CommRing k]

/-- The value on the class of a diagram. -/
theorem apply_of (q : ℤ) (D : TangleDiagram Unit) :
    operation k q (TangleSpace.of k _ D) =
      (q.sign : k) ^ Fintype.card D.V • ∑ s, TangleSpace.of k _ (lift D q s) :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- A trip around a covering with one sheet. -/
theorem sheetWord_one {α : Type*} {p : ℕ} (hp : p = 1) (T : List α) (s : α → Fin p) :
    sheetWord (T.map fun x => (x, s x)) = T := by
  subst hp
  rw [sheetWord_map_mk]
  simp [List.range_succ, Fin.val_eq_zero]

/-- `ψ^1` is the identity. -/
theorem one : operation k 1 = LinearMap.id := by
  refine TangleSpace.hom_ext fun D => ?_
  have h : ∀ s : D.L → Fin (1 : ℤ).natAbs, lift D 1 s = D := fun s => by
    have : liftedLegs D 1 s = D.legs () := sheetWord_one rfl _ s
    rw [lift_eq_setLegs, this, setLegs_self]
  have hc : Fintype.card (D.L → Fin (1 : ℤ).natAbs) = 1 := by simp
  rw [apply_of, Finset.sum_congr rfl fun s _ => by rw [h s], Finset.sum_const, Finset.card_univ, hc]
  simp

/-- Every operation keeps the class of the empty diagram. -/
theorem empty (q : ℤ) : operation k q (TangleSpace.of k _ (TangleDiagram.empty Unit)) =
    TangleSpace.of k _ (TangleDiagram.empty Unit) := by
  have hL : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
  have hV : Fintype.card (TangleDiagram.empty Unit).V = 0 := Fintype.card_eq_zero_iff.2
    (inferInstanceAs (IsEmpty Empty))
  have h : ∀ s, lift (TangleDiagram.empty Unit) q s = TangleDiagram.empty Unit := fun s => by
    have : liftedLegs (TangleDiagram.empty Unit) q s = (TangleDiagram.empty Unit).legs () :=
      List.eq_nil_iff_forall_not_mem.2 fun a => isEmptyElim a
    rw [lift_eq_setLegs, this, setLegs_self]
  rw [apply_of, hV, pow_zero, one_smul, Finset.sum_congr rfl fun s _ => by rw [h s],
    Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]

/-- `ψ^0` kills the diagrams with a leg. -/
theorem zero {D : TangleDiagram Unit} (a : D.L) : operation k 0 (TangleSpace.of k _ D) = 0 := by
  have : IsEmpty (D.L → Fin (0 : ℤ).natAbs) := ⟨fun s => (s a).elim0⟩
  rw [apply_of, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]

/-- `ψ^q` of one chord. -/
theorem chord (q : ℤ) : operation k q (JacobiDiagram.circleChord k) =
    (q ^ 2 : k) • JacobiDiagram.circleChord k := by
  have h : ∀ s, TangleSpace.of k (fun _ => SiteKind.circle) (lift SmallDiagram.strut q s) =
      JacobiDiagram.circleChord k := fun s => by
    rw [lift_eq_setLegs, of_setLegs_of_isRotated k _ (isRotated_of_perm_of_length_le_two
      (perm_liftedLegs SmallDiagram.strut q s) (by decide)), setLegs_self]
    rfl
  have hV : Fintype.card SmallDiagram.strut.V = 0 := rfl
  have hL : Fintype.card SmallDiagram.strut.L = 2 := rfl
  rw [JacobiDiagram.circleChord, apply_of, hV, pow_zero, one_smul,
    Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hL,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k]
  refine congrArg (· • JacobiDiagram.circleChord k) ?_
  rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
  push_cast
  rfl

/-- `ψ^(-1)` is the map that reverses the orientation of the circle. -/
theorem neg_one : SupportSpace.ofClosedSpace k ∘ₗ operation k (-1) =
    SupportSpace.reversal k (fun _ => true) () ∘ₗ SupportSpace.ofClosedSpace k := by
  refine TangleSpace.hom_ext fun D => ?_
  have hcongr : ∀ (l l' : Unit → List D.L) (h h'), l = l' →
      D.toSupport.withLegs l h = D.toSupport.withLegs l' h' := by
    rintro l - h h' rfl
    rfl
  have hlegs : ∀ s, liftedLegs D (-1) s = (D.legs ()).reverse := fun s =>
    congrArg List.reverse (sheetWord_one rfl (D.legs ()) s)
  have h : ∀ s : D.L → Fin (-1 : ℤ).natAbs, (lift D (-1) s).toSupport = D.toSupport.reverseAt () :=
    fun s => hcongr _ _ (fun _ => perm_liftedLegs D (-1) s) _ (funext fun _ => hlegs s)
  have hsign : (((-1 : ℤ).sign : ℤ) : k) ^ Fintype.card D.V = (-1) ^ (D.legs ()).length := by
    have hL : (D.legs ()).length = Fintype.card D.L := by
      rw [← List.toFinset_card_of_nodup (D.legs_nodup ()), Finset.card_eq_iff_eq_univ]
      exact Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (mem_legs D a)
    have he : Even (Fintype.card D.V + Fintype.card D.L) := D.toSupport.even_card_add_card
    rw [hL, show (((-1 : ℤ).sign : ℤ) : k) = -1 by simp]
    exact neg_one_pow_congr (Nat.even_add.1 he)
  have hc : Fintype.card (D.L → Fin (-1 : ℤ).natAbs) = 1 := by simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SupportSpace.ofClosedSpace_of, apply_of,
    map_smul, map_sum, Finset.sum_congr rfl fun s _ => by
      rw [SupportSpace.ofClosedSpace_of, h s], Finset.sum_const, Finset.card_univ, hc, one_smul,
    hsign, SupportSpace.reversal, SupportSpace.lift_of]
  rfl

/-- `ψ^p ∘ ψ^q = ψ^(p * q)`. -/
theorem comp (p q : ℤ) : operation k p ∘ₗ operation k q = operation k (p * q) :=
  operation_comp k p q

/-- The lifting of the diagram of a word of chords is the diagram of the lifted word. -/
theorem lift_chordTangle {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) (p : ℕ)
    (s : Fin w.length → Fin p) (h' : ∀ a ∈ coverWord w s, (coverWord w s).count a = 2) :
    TangleSpace.of k (fun _ => SiteKind.circle) (lift (chordTangle w h) p s) =
      TangleSpace.of k _ (chordTangle (coverWord w s) h') := by
  set l := sheetWord ((List.finRange w.length).map fun t => (t, s t)) with hl
  have hp : l.Perm (List.finRange w.length) := by
    refine (perm_sheetWord _).trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    exact List.map_id _
  have hw : l.map w.get = coverWord w s := by
    rw [coverWord_eq, hl, ← sheetWord_map, List.map_map, List.ofFn_eq_map]
    rfl
  have hnd : l.Nodup := hp.nodup_iff.2 (List.nodup_finRange _)
  have hmem : ∀ x, x ∈ l := fun x => hp.mem_iff.2 (List.mem_finRange x)
  have h₁ : Iso (fun _ => SiteKind.circle) (lift (chordTangle w h) p s)
      (pairingTangle (chordPartner w) (chordPartner_involutive h) (chordPartner_ne h) l hnd
        hmem) := by
    refine Iso.of_pair (D := lift (chordTangle w h) p s) (Equiv.refl (Fin 0))
      (Equiv.refl (Fin w.length)) ?_ ?_
    · rintro (⟨v, _⟩ | i)
      · exact v.elim0
      · rfl
    · intro _
      exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm
  have h₂ := pairingTangle_iso_chordTangle (chordPartner_involutive h) (chordPartner_ne h) l hnd
    hmem w.get (fun x => ((chordPartner_spec h x _).1 rfl).2) (hw ▸ h')
  rw [← TangleSpace.of_iso h₁, ← TangleSpace.of_iso h₂]
  congr 2

/-- On chord diagrams, `ψ^p` is connected cabling. -/
theorem chords (p : ℕ) : operation k p ∘ₗ ofChordSpace k = ofChordSpace k ∘ₗ
    connectedCabling k 0 p := by
  refine ChordDiagram.Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hV : Fintype.card (chordTangle (w 0) (count_eq_two_of_isCode hw)).V = 0 := rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, connectedCabling_of, ofChordSpace_of_mk,
    apply_of, hV, pow_zero, one_smul, coverSum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc := isCode_update 0 hw (perm_coverWord (w 0) s)
  have hu : Function.update w 0 (coverWord (w 0) s) 0 = coverWord (w 0) s := Function.update_self ..
  rw [ChordDiagram.Space.ofWords_of_isCode k hc, ofChordSpace_of_mk]
  refine (lift_chordTangle k (count_eq_two_of_isCode hw) p s
    (hu ▸ count_eq_two_of_isCode hc)).trans ?_
  congr 2

/-- `ψ^2` of two chords that do not cross. -/
theorem two_parallel : operation k 2 (TangleSpace.of k _ SmallDiagram.parallelChords) =
    12 • TangleSpace.of k _ SmallDiagram.parallelChords +
      4 • TangleSpace.of k _ SmallDiagram.crossedChords := by
  have h₁ : ofChordSpace k (ChordDiagram.Space.of k ChordCablingSanity.parallel) =
      TangleSpace.of k _ SmallDiagram.parallelChords :=
    (ofChordSpace_of_mk k _).trans (of_chordTangle_parallel k _)
  have h₂ : ofChordSpace k (ChordDiagram.Space.of k ChordCablingSanity.crossed) =
      TangleSpace.of k _ SmallDiagram.crossedChords :=
    (ofChordSpace_of_mk k _).trans (of_chordTangle_cross k _)
  rw [← h₁, ← h₂]
  refine (LinearMap.congr_fun (chords k 2) _).trans ?_
  rw [LinearMap.comp_apply, ChordCablingSanity.two_parallel, map_add, map_nsmul, map_nsmul]

end Published2.AdamsSanity
