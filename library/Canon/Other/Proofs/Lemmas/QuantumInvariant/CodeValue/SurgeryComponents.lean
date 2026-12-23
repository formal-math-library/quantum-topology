import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryPlaces

/-!
# The components of a closed braid in the code of surgery

The strand through a place at the bottom of a word read from the other side comes back to the
bottom at the place to which the permutation of the braid carries it. So when each colour is one
cycle of that permutation, each colour of the places is one cycle of the closed braid.

## Main results

* `Canon.BraidSurgery.sameCycle_of_colourAt_eq`
-/

namespace Canon.BraidSurgery

variable {n m : ℕ} {v : BraidWord (n + 1)}

/-- The strand from a bottom place, one turn later. -/
theorem exists_iterate_flow_length (h0 : 0 < v.length) (q : Fin (n + 1)) :
    ∃ p, (flow v)^[v.length] (⟨0, h0⟩, q) = (⟨0, h0⟩, p) ∧ BraidWord.topColours id v p = q := by
  have hne : NeZero v.length := ⟨h0.ne'⟩
  have key : ∀ t (ht : t < v.length), ∃ p, (flow v)^[t] (⟨0, h0⟩, q) = (⟨t, ht⟩, p) ∧
      BraidWord.topColours id (v.take t) p = q ∧
      BraidWord.topColours id (v.take (t + 1)) (exchange v ⟨t, ht⟩ p) = q := by
    have step : ∀ t (ht : t < v.length) p,
        BraidWord.topColours id (v.take (t + 1)) (exchange v ⟨t, ht⟩ p) =
          BraidWord.topColours id (v.take t) p := fun t ht p => by
      rw [← List.take_append_getElem ht]
      erw [BraidWord.topColours_concat]
      simp [BraidWord.coloursAbove, exchange]
    intro t
    induction t with
    | zero => exact fun ht => ⟨q, rfl, rfl, step 0 ht q⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, -, hp'⟩ := ih (by omega)
      refine ⟨exchange v ⟨t, by omega⟩ p, ?_, hp', (step _ ht _).trans hp'⟩
      rw [Function.iterate_succ_apply', hp]
      refine Prod.ext (Fin.ext ?_) rfl
      show ((finRotate _ (⟨t, _⟩ : Fin v.length) : Fin v.length) : ℕ) = t + 1
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt ht]
  obtain ⟨M, hM⟩ : ∃ M, v.length = M + 1 := Nat.exists_eq_succ_of_ne_zero h0.ne'
  obtain ⟨p, hp, -, hp'⟩ := key M (by omega)
  refine ⟨exchange v ⟨M, by omega⟩ p, ?_, ?_⟩
  · rw [show (flow v)^[v.length] (⟨0, h0⟩, q) = flow v ((flow v)^[M] (⟨0, h0⟩, q)) by
      rw [← Function.iterate_succ_apply' (f := flow v)]; congr 1, hp]
    refine Prod.ext (Fin.ext ?_) rfl
    show ((finRotate _ (⟨M, _⟩ : Fin v.length) : Fin v.length) : ℕ) = 0
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hM, Nat.mod_self]
  · rwa [← hM, List.take_length] at hp'

/-- **Colours that are cycles of the permutation of a braid are components of its closure**, for
the word read from the other side. -/
theorem sameCycle_of_colourAt_eq {w : BraidWord (n + 1)}
    (hw : v = w.map (Prod.map Fin.rev _root_.id)) {f : Fin (n + 1) → Fin m}
    (hc : BraidWord.topColours (f ∘ Fin.rev) v = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = f q → (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q)
    (x y : Place v) (hxy : colourAt v (f ∘ Fin.rev) x = colourAt v (f ∘ Fin.rev) y) :
    (flow v).SameCycle x y := by
  set π := BraidGroup.toPerm (BraidGroup.ofWord w) with hπ
  obtain ⟨⟨s, a⟩, hs, hsx⟩ := exists_bottom_sameCycle x
  obtain ⟨⟨t, b⟩, ht, hty⟩ := exists_bottom_sameCycle y
  have h0 : 0 < v.length := hs ▸ s.isLt
  obtain rfl : s = ⟨0, h0⟩ := Fin.ext hs
  obtain rfl : t = ⟨0, h0⟩ := Fin.ext ht
  rw [← colourAt_eq_of_sameCycle hc hsx, ← colourAt_eq_of_sameCycle hc hty] at hxy
  have hab : f a.rev = f b.rev := hxy
  have step : ∀ r : Fin (n + 1), (flow v).SameCycle (⟨0, h0⟩, (π r).rev) (⟨0, h0⟩, r.rev) := by
    intro r
    obtain ⟨p, hp, hp'⟩ := exists_iterate_flow_length h0 (π r).rev
    have hr : p = r.rev := by
      have h := BraidWord.topColours_map_rev w id p.rev
      rw [Fin.rev_rev, ← hw, hp', id_eq, ← hπ] at h
      have := π.injective (Fin.rev_injective h)
      rw [this, Fin.rev_rev]
    rw [← hr, ← hp, Equiv.Perm.iterate_eq_pow]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  refine hsx.symm.trans (Equiv.Perm.SameCycle.trans ?_ hty)
  obtain ⟨i, -, -, hi⟩ := (hcyc _ _ hab).exists_pow_eq''
  rw [← Fin.rev_rev a, ← Fin.rev_rev b, ← hi]
  generalize a.rev = r
  clear hi hab hxy hty hsx hcyc
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (step _).symm

end Canon.BraidSurgery
