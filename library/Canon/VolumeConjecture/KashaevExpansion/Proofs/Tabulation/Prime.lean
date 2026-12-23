import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Diagram.Prime
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Planar

/-!
# The shadow of a word with a prime code is prime

A code with the diagram of a valid word has its darts numbered by the positions of the word, and
then the walks round the faces of the code are the walks round the faces of the shadow.

* `VolumeConjecture.Expansion.SignedWord.isPrimeShadow_of_isIso`: a prime code gives a prime
  shadow.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- The least point found on a cycle is a point of the cycle. -/
theorem exists_cycleLeast_eq (f : ℕ → ℕ) (x fuel y acc : ℕ) (hy : ∃ i, f^[i] x = y)
    (hacc : ∃ i, f^[i] x = acc) : ∃ i, f^[i] x = cycleLeast f x fuel y acc := by
  induction fuel generalizing y acc with
  | zero => exact hacc
  | succ fuel ih =>
    rw [cycleLeast]
    split_ifs
    · exact hacc
    · obtain ⟨i, hi⟩ := hy
      refine ih _ _ ⟨i + 1, by rw [Function.iterate_succ_apply', hi]⟩ ?_
      rcases min_choice acc y with h | h <;> rw [h]
      exacts [hacc, ⟨i, hi⟩]

/-- Equal labels are found on one cycle. -/
theorem exists_iterate_eq_of_faceLabels {p : List ℕ} {t : List Bool} {x y : ℕ}
    (hx : x < 2 * p.length) (hy : y < 2 * p.length)
    (h : (faceLabels p t).getD x 0 = (faceLabels p t).getD y 0) :
    ∃ i j, (faceStep p t)^[i] x = (faceStep p t)^[j] y := by
  simp only [faceLabels, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hx, List.getElem?_range hy, Option.map_some, Option.getD_some] at h
  obtain ⟨i, hi⟩ := exists_cycleLeast_eq (faceStep p t) x (2 * p.length) (faceStep p t x) x
    ⟨1, rfl⟩ ⟨0, rfl⟩
  obtain ⟨j, hj⟩ := exists_cycleLeast_eq (faceStep p t) y (2 * p.length) (faceStep p t y) y
    ⟨1, rfl⟩ ⟨0, rfl⟩
  exact ⟨i, j, hi.trans (h.trans hj.symm)⟩

/-- **A prime code gives a prime shadow.** -/
theorem isPrimeShadow_of_isIso {W : SignedWord} (h : W.Valid) {P : Diagram.PD}
    {o : P.Orientation} (hiso : (P.toLinkDiagram o).IsIso W.diagram) (hP : P.IsPrime) :
    IsPrimeShadow W.pairing W.senses := by
  obtain ⟨-, e, -, he⟩ := hiso
  change Fin P.numCrossings ≃ Fin W.size at e
  let r : P.Dart → ℕ := fun d =>
    W.endNumber (Prod.map e id ((P.slotDart o).symm d) : Fin W.size × Fin 4)
  have hlen : W.pairing.length = 2 * W.size := by simp [pairing, h.length_word]
  have hinj : Function.Injective r := fun d d' hd => (P.slotDart o).symm.injective
    ((e.injective.prodMap Function.injective_id) (h.endNumber_injective hd))
  have hedge : ∀ d, r (P.edge d) = shadowArc (2 * W.size) (r d) := by
    intro d
    refine (congrArg W.endNumber ?_).trans (h.endNumber_edge _)
    refine Eq.trans ?_ (he ((P.slotDart o).symm d))
    congr 1
    show _ = (P.slotDart o).symm (P.edge (P.slotDart o ((P.slotDart o).symm d)))
    rw [Equiv.apply_symm_apply]
  have hrot : ∀ d, r (P.rot d) = shadowTurn W.pairing W.senses (r d) := by
    intro d
    refine (congrArg W.endNumber ?_).trans (h.endNumber_turn _)
    have hs : (P.slotDart o).symm (P.rot d) =
        (((P.slotDart o).symm d).1, ((P.slotDart o).symm d).2 + 1) := by
      rw [Equiv.symm_apply_eq]
      obtain ⟨⟨c, s⟩, rfl⟩ := (P.slotDart o).surjective d
      rw [Equiv.symm_apply_apply]
      refine Prod.ext rfl ?_
      show _ + _ + (1 : ZMod 4) = _ + _
      rw [add_assoc, map_add, map_one]
    rw [hs]
    rfl
  have hstep : ∀ (i : ℕ) d, r ((P.nextCorner ^ i) d) =
      (faceStep W.pairing W.senses)^[i] (r d) := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      show r (P.rot (P.edge _)) = _
      rw [hrot, hedge, faceStep, hlen]
  have hlt : ∀ d, r d < 4 * W.size := fun d => h.endNumber_lt _
  have hsurj : ∀ x < 4 * W.size, ∃ d, r d = x := by
    intro x hx
    have hb : Function.Bijective fun d => (⟨r d, hlt d⟩ : Fin (4 * W.size)) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun a b hab => hinj (congrArg Fin.val hab), by
          simp [Fintype.card_prod, ZMod.card, Fintype.card_congr e, Nat.mul_comm]⟩
    obtain ⟨d, hd⟩ := hb.2 ⟨x, hx⟩
    exact ⟨d, congrArg Fin.val hd⟩
  have hcycle : ∀ {d d'}, (faceLabels W.pairing W.senses).getD (r d) 0 =
      (faceLabels W.pairing W.senses).getD (r d') 0 → P.nextCorner.SameCycle d d' := by
    intro d d' hl
    obtain ⟨i, j, hij⟩ := exists_iterate_eq_of_faceLabels
      (by have := hlt d; omega) (by have := hlt d'; omega) hl
    rw [← hstep, ← hstep] at hij
    have hd : P.nextCorner.SameCycle d ((P.nextCorner ^ i) d) := ⟨i, by simp⟩
    have hd' : P.nextCorner.SameCycle d' ((P.nextCorner ^ j) d') := ⟨j, by simp⟩
    exact hd.trans ((hinj hij).symm ▸ hd'.symm)
  rw [IsPrimeShadow, primeCheck, List.all_eq_true]
  intro x hx
  rw [List.all_eq_true]
  intro y hy
  rw [List.mem_range] at hx hy
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_contra hxy
  simp only [not_or, not_not] at hxy
  obtain ⟨d, rfl⟩ := hsurj x (by omega)
  obtain ⟨d', rfl⟩ := hsurj y (by omega)
  rw [hlen, ← hedge, ← hedge] at hxy
  have := hP.2 d d' (hcycle hxy.1) (hcycle hxy.2)
  exact absurd (congrArg r this) hy.ne

end VolumeConjecture.Expansion.SignedWord
