import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Interchange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Moves

/-!
# The value of a closed diagram in the bead calculus is invariant under Turaev moves

For a cyclic functional on the circles, equivalent sliced diagrams that end on the empty line give
every state the same value.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BeadCalculus

open SlicedTangle BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) (μ : H →ₗ[k] k) {κ : Type u}

/-- A line over the ends `l ++ (s ++ r)` splits in three. -/
private lemma exists_split₃ {L : NamedLine} {l s r : List (TangleEnd κ)}
    (h : L.map Prod.snd = (l ++ (s ++ r)).map Prod.snd) :
    ∃ A S B : NamedLine, L = A ++ (S ++ B) ∧ A.map Prod.snd = l.map Prod.snd ∧
      S.map Prod.snd = s.map Prod.snd ∧ B.map Prod.snd = r.map Prod.snd := by
  rw [List.map_append, List.map_append, List.map_eq_append_iff] at h
  obtain ⟨A, C, rfl, hA, hC⟩ := h
  obtain ⟨S, B, rfl, hS, hB⟩ := List.map_eq_append_iff.1 hC
  exact ⟨A, S, B, rfl, hA, hS, hB⟩

variable {μ} (hμ : ∀ a b : H, μ (a * b) = μ (b * a))

include hμ

/-- A Turaev move with strands on both sides does not change the value. -/
theorem value_move {w w' : List (Slice κ (NoCoupon κ))} (hm : Move w w')
    (l r : List (TangleEnd κ)) (w₀ : List (Slice κ (NoCoupon κ))) {t : List (TangleEnd κ)}
    (hp : IsPath t (w.map (Slice.whisker · l r) ++ w₀) []) {L : NamedLine} {st : BeadState k H}
    (hL : L.map Prod.snd = t.map Prod.snd) (hw : IsWellFormed L st) :
    value hv μ (w.map (Slice.whisker · l r) ++ w₀) L st =
      value hv μ (w'.map (Slice.whisker · l r) ++ w₀) L st := by
  have len : ∀ {X : NamedLine} {x : List (TangleEnd κ)}, X.map Prod.snd = x.map Prod.snd →
      X.length = x.length := fun e => by simpa using congrArg List.length e
  cases hm with
  | interchange g h m =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    simp only [Slice.src] at hL
    obtain ⟨A, S, C, rfl, hA, hS, hC⟩ := exists_split₃ hL
    rw [List.append_assoc] at hC
    obtain ⟨M, K, B, rfl, hM, hK, -⟩ := exists_split₃ hC
    refine value_interchange μ hv hμ g h w₀ (len hA) hS hK ?_ ?_ hw <;>
      simp [len hM, add_assoc]
  | curl a o =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    simp only [Slice.src, Generator.src, List.nil_append, List.append_assoc,
      List.singleton_append] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨z, _, rfl, hz, rfl⟩ := hS
    exact value_curl hv μ hμ a o hp.2.2.2 (len hA)
      (by simp [Slice.tgt, Generator.tgt, hA, hB, hz]) hz hw
  | crossingPair a b o =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a, b]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hS
    exact value_crossingPair hv μ a b o hp.2.2 (len hA)
      (by simp [Slice.tgt, Generator.tgt, hA, hB, hx, hy]) hw
  | triangle a b c =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a, b, c]) (r := r) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, z, _, rfl, hz, rfl⟩ := hS
    exact value_triangle hv μ a b c hp.2.2.2 (len hA)
      (by simp [Slice.tgt, Generator.tgt, hA, hB, hx, hy, hz]) hw
  | zigzagLeft a =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    simp only [Slice.src, Generator.src, List.nil_append, List.append_assoc,
      List.singleton_append] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨z, _, rfl, hz, rfl⟩ := hS
    exact value_zigzagLeft hv μ a (len hA) hz hw
  | zigzagRight a =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    simp only [Slice.src, Generator.src, List.nil_append] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨z, _, rfl, hz, rfl⟩ := hS
    exact value_zigzagRight hv μ a (len hA) hz hw
  | slideCup x a o =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    simp only [Slice.src, Generator.src, List.nil_append, List.append_assoc,
      List.singleton_append] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [x]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨z, _, rfl, hz, rfl⟩ := hS
    exact value_slideCup hv μ x a o hp.2.2.2 (len hA)
      (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip, hA, hB, hz]) hw
  | slideCap x a o =>
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append] at hp ⊢
    rw [← hp.1] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [x, a, a.flip]) (r := r) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨z, _, rfl, hz, p, _, rfl, hp', q, _, rfl, hq, rfl⟩ := hS
    exact value_slideCap hv μ hμ x a o hp.2.2 (len hA)
      (by simp [Slice.tgt, Generator.tgt, hA, hB, hz, hp', hq]) hp' hq hw

omit hμ in
variable (μ) in
/-- Words that give every state above a word the same value do so below it. -/
lemma value_append_congr {u : List (TangleEnd κ)} {w₁ w₂ : List (Slice κ (NoCoupon κ))}
    (H' : ∀ (L : NamedLine) (st : BeadState k H), L.map Prod.snd = u.map Prod.snd →
      IsWellFormed L st → value hv μ w₁ L st = value hv μ w₂ L st) :
    ∀ (w : List (Slice κ (NoCoupon κ))) {t : List (TangleEnd κ)}, IsPath t w u →
      ∀ (L : NamedLine) (st : BeadState k H), L.map Prod.snd = t.map Prod.snd →
        IsWellFormed L st → value hv μ (w ++ w₁) L st = value hv μ (w ++ w₂) L st
  | [], _, h, L, st, hL, hw => H' L st (hL.trans (congrArg (List.map Prod.snd) h)) hw
  | ⟨l, .crossing a b o, r⟩ :: w, _, h, L, st, hL, hw => by
    rw [← h.1] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a, b]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hS
    simp only [List.cons_append, List.nil_append,
      value_crossing hv μ a b o _ (show A.length = l.length by simpa using congrArg List.length hA)]
    refine Finset.sum_congr rfl fun e _ => value_append_congr H' w h.2 _ _ ?_
      ((hw.crossState o x y e).of_perm ((List.Perm.swap _ _ _).append_left _))
    simp [Slice.tgt, Generator.tgt, hA, hB, hx, hy]
  | ⟨l, .cup a, r⟩ :: w, _, h, L, st, hL, hw => by
    rw [← h.1] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := []) hL
    simp only [List.map_nil, List.map_eq_nil_iff] at hS
    subst hS
    simp only [List.nil_append] at hw ⊢
    obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ B)
    have hA' : A.length = l.length := by simpa using congrArg List.length hA
    simp only [List.cons_append, value_cup hv μ a _ hA' hw n₁ n₂ (by omega)]
    exact value_append_congr H' w h.2 _ _
        (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip, hA, hB])
      (hw.cupState hv n₁ n₂ (by omega) a.2)
  | ⟨l, .cap a, r⟩ :: w, _, h, L, st, hL, hw => by
    rw [← h.1] at hL
    obtain ⟨A, S, B, rfl, hA, hS, hB⟩ := exists_split₃ (s := [a, a.flip]) hL
    simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff] at hS
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hS
    have hxy : y.2 = !x.2 := by simp [hx, hy, TangleEnd.flip]
    simp only [List.cons_append, List.nil_append,
      value_cap hv μ a _ (show A.length = l.length by simpa using congrArg List.length hA) hxy]
    exact value_append_congr H' w h.2 _ _ (by simp [Slice.tgt, Generator.tgt, hA, hB])
      (IsWellFormed.capState hv hw hxy)
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _, _ => nomatch box

/-- Diagrams without coupons that are joined by Turaev moves give every state the same value. -/
theorem value_eq_of_equivalent {s : List (TangleEnd κ)}
    {d d' : SlicedTangle κ (NoCoupon κ) s []} (h : Equivalent d d') {L : NamedLine}
    {st : BeadState k H} (hL : L.map Prod.snd = s.map Prod.snd) (hw : IsWellFormed L st) :
    value hv μ d.slices L st = value hv μ d'.slices L st := by
  induction h with
  | rel x y hxy =>
    obtain ⟨b, a, w, w', l, r, hR, hx, hy⟩ := hxy
    have hm : Move w w' := hR.resolve_right fun hc => by cases hc <;> rename_i box <;> nomatch box
    have hp := x.isPath
    rw [hx] at hp
    obtain ⟨u, h₁, h₂⟩ := isPath_append_iff.1 hp
    rw [hx, hy]
    exact value_append_congr hv μ (fun L st => value_move hv hμ hm l r a h₂) b h₁ L st hL hw
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end Canon.BeadCalculus

end
