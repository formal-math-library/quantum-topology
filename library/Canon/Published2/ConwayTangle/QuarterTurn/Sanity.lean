/-
Tests for the quarter turn of a tangle diagram.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Tangle.BracketReindex
import Canon.Published2.ConwayTangle.QuarterTurn
import Canon.Tangle.KauffmanBracket.Sanity

/-!
# Tests for the quarter turn of a tangle diagram

* The quarter turn exchanges the two tangles without crossings, and four quarter turns do nothing.
* It makes a crossing whose overcrossing strand has positive slope into one of negative slope.
* It exchanges the two closures of a tangle diagram, and the two coefficients of its Kauffman
  bracket.
-/

namespace Published2.ConwayTangle.QuarterTurnSanity

open Diagram TangleB TangleB.PD

/-- The corner that follows a corner of the square counterclockwise. -/
def corner : Equiv.Perm (Fin 2 ⊕ Fin 2) where
  toFun := Sum.elim ![endSE, endNE] ![endSW, endNW]
  invFun := Sum.elim ![endNW, endSW] ![endNE, endSE]
  left_inv := by decide
  right_inv := by decide

/-- The turned diagram is the diagram with its four end points renamed. -/
theorem toRaw_quarterTurn (T : PD 2 2) : (quarterTurn T).toRaw = T.toRaw.reindex corner := rfl

/-- Two tangle diagrams with the same crossings are equal if their arcs, their strands in front and
the numbers of their free circles are. -/
theorem tangle_ext {n : ℕ}
    {e e' : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    {h₁ h₁' h₂ h₂' o o' l l' p p'} (he : ∀ d, e d = e' d) (ho : ∀ c, o c = o' c) (hl : l = l') :
    (⟨n, e, h₁, h₂, o, l, p⟩ : PD 2 2) = ⟨n, e', h₁', h₂', o', l', p'⟩ := by
  obtain rfl := funext he
  obtain rfl := funext ho
  subst hl
  rfl

/-- Two link diagrams with the same crossings are equal if their arcs and the numbers of their free
circles are. -/
theorem link_ext {n : ℕ} {e e' : Fin n × ZMod 4 → Fin n × ZMod 4} {h₁ h₁' h₂ h₂' o h₃ h₃' l l' p p'}
    (he : ∀ d, e d = e' d) (hl : l = l') :
    @Diagram.PD.mk n e h₁ h₂ o h₃ l p = @Diagram.PD.mk n e' h₁' h₂' o h₃' l' p' := by
  obtain rfl := funext he
  subst hl
  rfl

/-! ### Examples -/

/-- The quarter turn exchanges the two tangles without crossings. -/
theorem quarterTurn_zeroTangle : quarterTurn zeroTangle = inftyTangle ∧
    quarterTurn inftyTangle = zeroTangle := by
  constructor <;> refine tangle_ext ?_ (fun c => c.elim0) rfl <;> rintro (⟨c, -⟩ | k | k) <;>
    first | exact c.elim0 | (fin_cases k <;> rfl)

/-- The quarter turn of the crossing whose overcrossing strand has positive slope is the crossing
whose overcrossing strand has negative slope.  The ends of strands at the crossing have moved on by
one. -/
theorem quarterTurn_one :
    (∀ d : (Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      Sum.map (Prod.map Fin.val id) id ((quarterTurn (rationalTangle [1])).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) (· - 1)) id d)) =
      Sum.map (Prod.map Fin.val (· - 1)) id ((rationalTangle [-1]).edge
        (Sum.map (Prod.map (Fin.cast (by decide)) id) id d))) ∧
    ∀ i : ZMod 4, (quarterTurn (rationalTangle [1])).isOver (⟨0, by decide⟩, i - 1) =
      (rationalTangle [-1]).isOver (⟨0, by decide⟩, i) := by
  decide

/-- Four quarter turns are a full turn, which changes nothing. -/
theorem quarterTurn_four (T : PD 2 2) : quarterTurn^[4] T = T := by
  refine tangle_ext (fun d => ?_) (fun _ => rfl) rfl
  have h : ∀ p, corner (corner (corner (corner p))) = p := by decide
  have h' : ∀ p, corner.symm (corner.symm (corner.symm (corner.symm p))) = p := by decide
  have h1 : ∀ d : T.Dart, Sum.map id corner (Sum.map id corner (Sum.map id corner
      (Sum.map id corner d))) = d := by
    rintro (x | p)
    · rfl
    · exact congrArg Sum.inr (h p)
  have h2 : ∀ d : T.Dart, Sum.map id corner.symm (Sum.map id corner.symm (Sum.map id corner.symm
      (Sum.map id corner.symm d))) = d := by
    rintro (x | p)
    · rfl
    · exact congrArg Sum.inr (h' p)
  exact (h1 _).trans (congrArg T.edge (h2 d))

/-! ### Closures -/

/-- Cutting a pair out of a pairing commutes with a bijection of the points. -/
theorem detach_conj {α β : Type*} [DecidableEq α] [DecidableEq β] (θ : α ≃ β) (e : α → α)
    (a b : α) :
    detach (fun d => θ (e (θ.symm d))) (θ a) (θ b) = fun d => θ (detach e a b (θ.symm d)) := by
  have h : ∀ x y z, Equiv.swap (θ x) (θ y) z = θ (Equiv.swap x y (θ.symm z)) := fun x y z => by
    obtain ⟨z, rfl⟩ := θ.surjective z
    simp only [Equiv.swap_apply_def, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> rfl
  funext d
  simp [detach, h]

/-- The number of circles that appear when two pairs of ends are joined does not depend on the order
of the pairs. -/
theorem detach_count {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x)
    (hne : ∀ x, e x ≠ x) {a b c d : α} (h : [a, b, c, d].Nodup) :
    ((if e a = b then 1 else 0) + if detach e a b c = d then 1 else 0 : ℕ) =
      (if e c = d then 1 else 0) + if detach e c d a = b then 1 else 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := h
  rw [detach_apply_eq_ite he hne hab, detach_apply_eq_ite he hne hcd, if_neg hac, if_neg had,
    if_neg (Ne.symm hac), if_neg (Ne.symm hbc)]
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  grind

/-- The numerator closure of the turned diagram is the denominator closure of the diagram. -/
theorem numerator_quarterTurn (T : PD 2 2) : numerator (quarterTurn T) = denominator T := by
  have h1 : detach (quarterTurn T).edge (Sum.inr endNW) (Sum.inr endNE) =
      fun d => RawPD.reindexDart T.numCrossings corner (detach T.edge (Sum.inr endNE)
        (Sum.inr endSE) ((RawPD.reindexDart T.numCrossings corner).symm d)) :=
    detach_conj _ T.edge (Sum.inr endNE) (Sum.inr endSE)
  have h2 : detach (detach (quarterTurn T).edge (Sum.inr endNW) (Sum.inr endNE)) (Sum.inr endSW)
      (Sum.inr endSE) = fun d => RawPD.reindexDart T.numCrossings corner
        (detach (detach T.edge (Sum.inr endNW) (Sum.inr endSW)) (Sum.inr endNE) (Sum.inr endSE)
          ((RawPD.reindexDart T.numCrossings corner).symm d)) := by
    rw [h1, ← detach_detach_comm T.edge_edge T.edge_ne (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]
    exact detach_conj _ _ (Sum.inr endNW) (Sum.inr endSW)
  refine link_ext (fun b => ?_) ?_
  · have h3 := congrFun h2 (Sum.inl b)
    change _ = RawPD.reindexDart T.numCrossings corner (detach (detach T.edge (Sum.inr endNW)
      (Sum.inr endSW)) (Sum.inr endNE) (Sum.inr endSE) (Sum.inl b)) at h3
    unfold pull
    rw [h3]
    generalize detach (detach T.edge (Sum.inr endNW) (Sum.inr endSW)) (Sum.inr endNE)
      (Sum.inr endSE) (Sum.inl b) = y
    rcases y with y | y <;> rfl
  · have a1 : (quarterTurn T).edge (Sum.inr endNW) = Sum.inr endNE ↔
        T.edge (Sum.inr endNE) = Sum.inr endSE :=
      (RawPD.reindexDart T.numCrossings corner).apply_eq_iff_eq (y := Sum.inr endSE)
    have a2 : detach (quarterTurn T).edge (Sum.inr endNW) (Sum.inr endNE) (Sum.inr endSW) =
          Sum.inr endSE ↔
        detach T.edge (Sum.inr endNE) (Sum.inr endSE) (Sum.inr endNW) = Sum.inr endSW := by
      rw [h1]
      exact (RawPD.reindexDart T.numCrossings corner).apply_eq_iff_eq (y := Sum.inr endSW)
    rw [add_assoc, add_assoc]
    exact congrArg (T.loops + ·) ((congrArg₂ (· + ·) (if_congr a1 rfl rfl)
      (if_congr a2 rfl rfl)).trans (detach_count T.edge_edge T.edge_ne (by simp)))

/-! ### The Kauffman bracket -/

/-- The curves of a resolution of the turned diagram join the renamed end points. -/
theorem partner_quarterTurn (T : PD 2 2) (s : T.State) (p : Fin 2 ⊕ Fin 2) :
    (quarterTurn T).partner s (corner p) = corner (T.partner s p) := by
  refine (RawPD.reindex_partner T.toRaw corner s (corner p)).trans ?_
  rw [Equiv.symm_apply_apply]
  rfl

/-- The quarter turn exchanges the two coefficients of the Kauffman bracket. -/
theorem bracket_quarterTurn (T : PD 2 2) :
    (quarterTurn T).bracket cupCap = T.bracket one22 ∧
    (quarterTurn T).bracket one22 = T.bracket cupCap := by
  have key : ∀ τ τ' : TemperleyLiebB.Diagram 2 2, (∀ p, τ'.1 (corner p) = corner (τ.1 p)) →
      (quarterTurn T).bracket τ' = T.bracket τ := by
    intro τ τ' h
    have e : ∀ s : T.State, (quarterTurn T).partner s = τ'.1 ↔ T.partner s = τ.1 := by
      refine fun s => ⟨fun hs => funext fun p => ?_, fun hs => funext fun p => ?_⟩
      · have := partner_quarterTurn T s p
        rw [hs, h] at this
        exact (corner.injective this).symm
      · obtain ⟨p, rfl⟩ := corner.surjective p
        rw [partner_quarterTurn, hs, h]
    have e' : ∀ s : T.State, (quarterTurn T).numCircles s = T.numCircles s :=
      RawPD.reindex_numCircles T.toRaw corner
    rw [bracket_apply, bracket_apply, Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ =>
      if_congr (e s) (congrArg₂ (· * ·) rfl (congrArg _ (e' s))) rfl
  exact ⟨key _ _ (by decide), key _ _ (by decide)⟩

end Published2.ConwayTangle.QuarterTurnSanity
