import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Overturn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Steps
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StateWeight

/-!
# Evaluation in modules and beads on the diagram turned over

The morphism of a word of slices that ends at the empty line, coloured by modules, gives a pure
tensor a sum over states of beads below the word turned over: the traces of the products on the
closed circles, each in the colour of its circle, times the number of the state. The states are
the same for all modules. Points at the two ends of an arc of the states lie on one piece of
strand; every finer colouring of the arcs and circles is one of the word, and a word whose pieces
all reach the bottom closes no circle.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace BeadState FinDimModule

universe u v

/-- Pieces joined by arcs between points with the given names and pieces. -/
def Linked {n : ℕ} (C : List (ℕ × Fin n)) (π : ℕ → ℕ) : Fin n → Fin n → Prop :=
  Relation.EqvGen fun x y => ∃ a b, (a, x) ∈ C ∧ (b, y) ∈ C ∧ π a = b

/-- A map of pieces that takes each arc to joined pieces takes joined pieces to joined ones. -/
theorem Linked.map {n n' : ℕ} {C : List (ℕ × Fin n)} {C' : List (ℕ × Fin n')} {π π' : ℕ → ℕ}
    (r : Fin n' → Fin n)
    (h : ∀ a b x y, (a, x) ∈ C' → (b, y) ∈ C' → π' a = b → Linked C π (r x) (r y))
    {x y : Fin n'} (hxy : Linked C' π' x y) : Linked C π (r x) (r y) := by
  induction hxy with
  | rel x y e =>
    obtain ⟨a, b, ha, hb, e⟩ := e
    exact h a b x y ha hb e
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A name goes with one piece only. -/
theorem eq_of_mem_zip {α β : Type*} : ∀ {l : List α} {m : List β} {a : α} {x y : β}, l.Nodup →
    (a, x) ∈ l.zip m → (a, y) ∈ l.zip m → x = y
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | b :: l, c :: m, a, x, y, hn, hx, hy => by
    obtain ⟨hb, hn⟩ := List.nodup_cons.1 hn
    rw [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hx hy
    rcases hx with ⟨rfl, rfl⟩ | hx <;> rcases hy with ⟨e, rfl⟩ | hy
    · rfl
    · exact absurd (List.of_mem_zip hy).1 hb
    · exact absurd (e ▸ (List.of_mem_zip hx).1) hb
    · exact eq_of_mem_zip hn hx hy

/-- Every entry of the first of two lists of one length has a partner in the second. -/
theorem exists_mem_zip {α β : Type*} : ∀ {l : List α} {m : List β}, l.length = m.length →
    ∀ {a : α}, a ∈ l → ∃ x, (a, x) ∈ l.zip m
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | b :: l, c :: m, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨c, by simp⟩
    · obtain ⟨x, hx⟩ := exists_mem_zip (by simpa using h) ha
      exact ⟨x, List.mem_cons_of_mem _ hx⟩

/-- A sum over a list of lists indexed by a finite set, taken set first. -/
theorem sum_map_flatMap_toList {α β γ M : Type*} [AddCommMonoid M] (s : Finset β) (g : α → β → γ)
    (f : γ → M) : ∀ S : List α, ((S.flatMap fun a => s.toList.map (g a)).map f).sum =
      ∑ e ∈ s, (S.map fun a => f (g a e)).sum
  | [] => by simp
  | a :: S => by
    simp [sum_map_flatMap_toList s g f S, Finset.sum_add_distrib, Finset.sum_map_toList,
      Function.comp_def]

/-- Finite sums pass through the sum of a list. -/
theorem sum_map_sum {α β M : Type*} [AddCommMonoid M] (s : Finset β) (f : α → β → M) :
    ∀ S : List α, ∑ e ∈ s, (S.map fun a => f a e).sum = (S.map fun a => ∑ e ∈ s, f a e).sum
  | [] => by simp
  | a :: S => by simp [Finset.sum_add_distrib, sum_map_sum s f S]

section Trace

variable {κ : Type*} {s : List (TangleEnd κ)}

/-- A maximum maps the pieces below it to those above, two joined pieces at most to one. -/
theorem exists_addCap_map (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    ∀ p : StrandTrace s (l ++ ([a, a.flip] ++ r)),
      ∃ (G : Fin p.numPieces → Fin (p.addCap l r a).numPieces)
        (g : Fin (p.addCap l r a).numPieces → Fin p.numPieces),
        (p.addCap l r a).bottom = G ∘ p.bottom ∧
        (lineEnds (p.addCap l r a)).map Prod.fst =
          (((lineEnds p).take l.length ++ (lineEnds p).drop (l.length + 2)).map Prod.fst).map G ∧
        ∀ x, g (G x) = x ∨ (x = p.top (middle l [a, a.flip] r ⟨1, by simp⟩) ∧
          g (G x) = p.top (middle l [a, a.flip] r ⟨0, by simp⟩)) := by
  rintro ⟨_ | n, top, bot⟩
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  by_cases h : top (middle l [a, a.flip] r ⟨0, by simp⟩) =
      top (middle l [a, a.flip] r ⟨1, by simp⟩)
  · rw [StrandTrace.addCap, dif_pos h]
    refine ⟨_root_.id, _root_.id, rfl, ?_, fun x => .inl rfl⟩
    rw [← ofFn_beside_eq]
    simp [lineEnds, StrandTrace.top, List.map_ofFn, Function.comp_def]
  · rw [StrandTrace.addCap, dif_neg h]
    refine ⟨absorb _ _ h, Fin.succAbove (top (middle l [a, a.flip] r ⟨1, by simp⟩)), rfl, ?_,
      fun x => ?_⟩
    · rw [← ofFn_beside_eq]
      simp [lineEnds, StrandTrace.top, List.map_ofFn, Function.comp_def]
    · by_cases hx : x = top (middle l [a, a.flip] r ⟨1, by simp⟩)
      · subst hx
        exact .inr ⟨rfl, by rw [absorb_self, absorb_of_ne _ _ h h]⟩
      · exact .inl (absorb_of_ne _ _ h hx)

end Trace

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v)

omit [HopfAlgebra k H] in
/-- States with the same arcs are well formed together. -/
theorem isWellFormed_of_partner {L : NamedLine} {st : BeadState k H} {π : ℕ → ℕ}
    (hw : IsWellFormed L (⟨π, fun _ => 1, 1⟩ : BeadState k H))
    (h : ∀ p ∈ L, st.partner p.1 = π p.1) : IsWellFormed L st :=
  ⟨hw.nodup, fun p hp => by rw [h p hp]; exact hw.mem p hp, fun p hp => by
    have hq := h _ (hw.mem p hp)
    simp only at hq
    rw [h p hp, hq]
    exact hw.partner_partner p hp⟩

/-- The arcs after a maximum that closes no circle: the two far ends are joined. -/
theorem capState_partner {st : BeadState k H} {x y : ℕ × Bool} (μ : H →ₗ[k] k)
    (hπ : st.partner x.1 ≠ y.1) (hπ' : st.partner y.1 ≠ x.1)
    (hne : st.partner x.1 ≠ st.partner y.1) :
    (capState hv μ x y st).partner =
      update (update st.partner (st.partner x.1) (st.partner y.1)) (st.partner y.1)
        (st.partner x.1) := by
  rcases x with ⟨x, _ | _⟩
  · simp only [capState, Bool.false_eq_true, if_false, BeadState.join, if_neg hπ']
    exact update_comm hne.symm _ _ _
  · simp [capState, BeadState.join, hπ]

/-- A maximum that closes no circle does not see the functional. -/
theorem capState_eq {st : BeadState k H} {x y : ℕ × Bool} (μ μ' : H →ₗ[k] k)
    (hπ : st.partner x.1 ≠ y.1) (hπ' : st.partner y.1 ≠ x.1) :
    capState hv μ x y st = capState hv μ' x y st := by
  rcases x with ⟨x, _ | _⟩ <;> simp_all [capState, BeadState.join]

/-- A circle closed by a maximum takes the value of its product. -/
theorem capState_circle {st : BeadState k H} {x y : ℕ × Bool} (μ : H →ₗ[k] k)
    (hπ : st.partner x.1 = y.1) (hπ' : st.partner y.1 = x.1) :
    capState hv μ x y st =
      { st with scalar := μ (st.word (if x.2 then y.1 else x.1) * capValue hv x.2) * st.scalar } :=
  by rcases x with ⟨x, _ | _⟩ <;> simp_all [capState, BeadState.join, mul_comm]

omit [HopfAlgebra k H] in
/-- A line of distinct names can be given the colours of a line of ends with its directions. -/
theorem exists_lineColouring {κ : Type*} (c₀ : κ) : ∀ {L : NamedLine} {t : List (TangleEnd κ)},
    (L.map Prod.fst).Nodup → L.map Prod.snd = t.map (fun a => !a.2) →
    ∃ g : ℕ → κ, L.map (fun p => (g p.1, !p.2)) = t
  | [], [], _, _ => ⟨fun _ => c₀, rfl⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: L, a :: t, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.cons.injEq] at hn h
    obtain ⟨g, hg⟩ := exists_lineColouring c₀ hn.2 h.2
    refine ⟨update g p.1 a.1, ?_⟩
    have hL : L.map (fun q => (update g p.1 a.1 q.1, !q.2)) = t := by
      rw [← hg]
      refine List.map_congr_left fun q hq => ?_
      have hne : q.1 ≠ p.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hq)
      rw [update_of_ne hne]
    simp only [List.map_cons, update_self, hL]
    rw [h.1, Bool.not_not]

omit [HopfAlgebra k H] in
/-- The colours of a line split at two neighbouring points. -/
theorem of_map_eq {α : Type*} {φ : ℕ × Bool → α} {A B : NamedLine} {u w : ℕ × Bool}
    {l r : List α} {a b : α} (hAl : A.length = l.length)
    (h : (A ++ u :: w :: B).map φ = l ++ ([a, b] ++ r)) :
    A.map φ = l ∧ φ u = a ∧ φ w = b ∧ B.map φ = r := by
  simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simpa using hAl)
  simp only [List.cons.injEq] at h₂
  exact ⟨h₁, h₂.1, h₂.2.1, h₂.2.2⟩

omit [HopfAlgebra k H] in
/-- The colours of a line split at a gap. -/
theorem of_map_eq₀ {α : Type*} {φ : ℕ × Bool → α} {A B : NamedLine}
    {l r : List α} (hAl : A.length = l.length) (h : (A ++ B).map φ = l ++ ([] ++ r)) :
    A.map φ = l ∧ B.map φ = r := by
  simp only [List.map_append, List.nil_append] at h
  exact List.append_inj h (by simpa using hAl)

/-- The trace in the module `X` of the action of an element. -/
def moduleTrace (X : FinDimModule k H) : H →ₗ[k] k :=
  LinearMap.trace k X ∘ₗ X.action.toLinearMap

/-- The states below a word turned over, from the empty line: their line, its arcs, the labels of
the circles closed on the way, the states with the products on those circles, their value under
every functional, and their numbers in all modules, which make the morphism of the word. Colours
agree along arcs, every colour of a strand is that of an end or of a circle, and colours finer
than these on the arcs and the circles are those of a finer colouring of the word. -/
structure IsOverturnedStates {κ : Type} {t : List (TangleEnd κ)}
    (w : List (Slice κ (NoCoupon κ))) (hp : IsPath t w []) (L : NamedLine) (π : ℕ → ℕ)
    (C : List κ) (S : List (BeadState k H × List H)) : Prop where
  dirs : L.map Prod.snd = t.map fun a => !a.2
  wellFormed : IsWellFormed L (⟨π, fun _ => 1, 1⟩ : BeadState k H)
  partner : ∀ m ∈ S, ∀ p ∈ L, m.1.partner p.1 = π p.1
  length : ∀ m ∈ S, m.2.length = C.length
  value_eq : ∀ (μ : H →ₗ[k] k) (after : List (Slice κ (NoCoupon κ))),
    value hv μ (overturnWord w ++ after) [] ⟨_root_.id, fun _ => 1, 1⟩ =
      (S.map fun m => (m.2.map μ).prod * value hv μ after L m.1).sum
  colour : ∀ g : ℕ → κ, L.map (fun p => (g p.1, !p.2)) = t → ∀ p ∈ L, g (π p.1) = g p.1
  covers : ∀ x ∈ w, ∀ a ∈ x.src ++ x.tgt, a.1 ∈ C ∨ a.1 ∈ t.map Prod.fst
  lifts : ∀ {κ₁ : Type} (f : κ₁ → κ) (g : ℕ → κ₁) (cs : List κ₁),
    L.map (fun p => (f (g p.1), !p.2)) = t → cs.map f = C → (∀ p ∈ L, g (π p.1) = g p.1) →
    ∃ v : List (Slice κ₁ (NoCoupon κ₁)), IsPath (L.map fun p => (g p.1, !p.2)) v [] ∧
      recolour f v = w ∧ ∀ c ∈ cs, ∃ x ∈ v, ∃ a ∈ x.tgt, a.1 = c
  eval_eq : letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ∀ (X : κ → FinDimModule k H) (g : ℕ → κ), L.map (fun p => (g p.1, !p.2)) = t →
      ∀ P : ℕ → ∀ c, X c × Module.Dual k (X c),
        ((evalPath X (noCouponMap _) w hp).hom.hom.hom (endsVector P t (L.map Prod.fst)) : k) =
          (S.map fun m =>
            (List.zipWith (fun c u => moduleTrace (X c) u) C m.2).prod * m.1.weight L g P).sum

namespace IsOverturnedStates

variable {hv} {κ : Type} {l r : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
  {A B : NamedLine} {π : ℕ → ℕ} {C : List κ} {S : List (BeadState k H × List H)}

/-- The states below a crossing under a word. -/
theorem crossing {a b : TangleEnd κ} {o : Bool} {h₂ : IsPath (l ++ ([b, a] ++ r)) w []} {n m : ℕ}
    (hS : IsOverturnedStates hv w h₂ (A ++ (m, !b.2) :: (n, !a.2) :: B) π C S)
    (hAl : A.length = l.length)
    {hp : IsPath (l ++ ([a, b] ++ r)) (⟨l, .crossing a b o, r⟩ :: w) []} :
    IsOverturnedStates hv (⟨l, .crossing a b o, r⟩ :: w) hp
      (A ++ (n, !a.2) :: (m, !b.2) :: B) π C (S.flatMap fun st =>
        (crossingLegs hv o).toList.map fun e =>
          (crossState o (m, !b.2) (n, !a.2) e st.1, st.2)) := by
  obtain ⟨hA, -, -, hB⟩ := of_map_eq (by simpa using hAl) (by
    simpa only [List.map_append, List.map_cons, List.map_nil] using hS.dirs :
      (A ++ (m, !b.2) :: (n, !a.2) :: B).map Prod.snd =
        l.map (fun c => !c.2) ++ ([!b.2, !a.2] ++ r.map fun c => !c.2))
  have hperm : (A ++ (m, !b.2) :: (n, !a.2) :: B).Perm (A ++ (n, !a.2) :: (m, !b.2) :: B) :=
    (List.Perm.swap _ _ _).append_left _
  have hnd := hS.wellFormed.nodup
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
    List.mem_cons, not_or] at hnd
  have hmn : n ≠ m := fun e => hnd.2.1.1.1 e.symm
  refine ⟨by simp [hA, hB], hS.wellFormed.of_perm hperm, ?_, ?_, fun μ after => ?_,
    fun g hg => ?_, fun x hx c hc => ?_, fun f g cs hg hcs hgπ => ?_, fun X g hg P => ?_⟩
  · intro st hst q hq
    obtain ⟨st', hst', hst⟩ := List.mem_flatMap.1 hst
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hst
    have := hS.partner st' hst' q (hperm.mem_iff.2 hq)
    cases o <;> exact this
  · intro st hst
    obtain ⟨st', hst', hst⟩ := List.mem_flatMap.1 hst
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hst
    exact hS.length st' hst'
  · rw [overturnWord_cons, List.append_assoc, hS.value_eq, sum_map_flatMap_toList, sum_map_sum]
    refine congrArg List.sum (List.map_congr_left fun st _ => ?_)
    refine Eq.trans ?_ (Finset.mul_sum _ _ (st.2.map μ).prod)
    exact congrArg _ (value_crossing hv μ (TangleEnd.flip b) (TangleEnd.flip a) o after
      (by simp [hAl]) (m, !b.2) (n, !a.2) st.1)
  · obtain ⟨hgA, hgn, hgm, hgB⟩ := of_map_eq hAl hg
    simp only [Bool.not_not] at hgn hgm
    intro q hq
    exact hS.colour g (by simp [hgA, hgn, hgm, hgB]) q (hperm.mem_iff.2 hq)
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine .inr (List.mem_map_of_mem ?_)
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
    · refine (hS.covers x hx c hc).imp_right fun h => ?_
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h ⊢
      tauto
  · obtain ⟨hgA, hgn, hgm, hgB⟩ := of_map_eq hAl hg
    simp only [Bool.not_not] at hgn hgm
    obtain ⟨v, hv', hrec, hocc⟩ := hS.lifts f g cs (by simp [hgA, hgn, hgm, hgB]) hcs
      fun q hq => hgπ q (hperm.mem_iff.1 hq)
    refine ⟨⟨A.map (fun p => (g p.1, !p.2)), .crossing (g n, a.2) (g m, b.2) o,
        B.map fun p => (g p.1, !p.2)⟩ :: v,
      ⟨by simp [Slice.src, Generator.src],
        by simpa [Slice.tgt, Generator.tgt] using hv'⟩, ?_, fun c hc => ?_⟩
    · have e₁ : (f (g n), a.2) = a := by simpa using hgn
      have e₂ : (f (g m), b.2) = b := by simpa using hgm
      simp [recolour, Slice.colourStrands, Generator.colourStrands, ← hrec, ← hgA, ← hgB, e₁, e₂,
        Function.comp_def]
    · obtain ⟨x, hx, h⟩ := hocc c hc
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  · let := braidedCategory hv.isUniversalRMatrix
    let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    let := ribbonCategory hv
    show (evalPath X (noCouponMap _) w h₂).hom.hom.hom
      ((padEnds X l r ((Generator.crossing a b o).eval X (noCouponMap _))).hom.hom.hom
          (endsVector P _ ((A ++ (n, !a.2) :: (m, !b.2) :: B).map Prod.fst))) = _
    have hout : ∀ e ∈ crossingLegs hv o, ∀ z ∈ A.map Prod.fst ++ B.map Prod.fst,
        crossPairs o n m e P z = P z := fun e _ z hz => by
      obtain ⟨-, ⟨hm, hn', -⟩, hdis⟩ := hnd
      have hzm : z ≠ m ∧ z ≠ n := by
        rcases List.mem_append.1 hz with hz | hz
        · exact ⟨hdis z hz m (by simp), hdis z hz n (by simp)⟩
        · exact ⟨fun e => hm.2 (e ▸ hz), fun e => hn' (e ▸ hz)⟩
      simp [crossPairs, hzm]
    rw [show (A ++ (n, !a.2) :: (m, !b.2) :: B).map Prod.fst =
      A.map Prod.fst ++ ([n, m] ++ B.map Prod.fst) by simp]
    refine (congrArg _ (padEnds_endsVector l r _ (N' := [m, n]) (by simp [hAl]) rfl rfl _ _ _
      (eval_crossing_endsVector hv a b o hmn P) hout)).trans ?_
    refine (map_sum _ _ _).trans ?_
    rw [sum_map_flatMap_toList]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [one_smul, show A.map Prod.fst ++ ([m, n] ++ B.map Prod.fst) =
      (A ++ (m, !b.2) :: (n, !a.2) :: B).map Prod.fst by simp]
    obtain ⟨hgA, hgn, hgm, hgB⟩ := of_map_eq hAl hg
    simp only [Bool.not_not] at hgn hgm
    refine (hS.eval_eq X g (by simp [hgA, hgn, hgm, hgB]) _).trans
      (congrArg List.sum (List.map_congr_left fun st hst => congrArg _ ?_))
    refine Eq.trans (weight_crossState
      (isWellFormed_of_partner hS.wellFormed (hS.partner st hst))
      (x := (m, !b.2)) (y := (n, !a.2)) (by simp) (by simp) hmn.symm o e P).symm ?_
    unfold BeadState.weight
    rw [starts_perm hperm]

/-- The states below a maximum under a word. -/
theorem cap {a : TangleEnd κ} {h₂ : IsPath (l ++ ([] ++ r)) w []}
    (hS : IsOverturnedStates hv w h₂ (A ++ B) π C S) (hAl : A.length = l.length) {q : ℕ}
    (n₁ : q ∉ (A ++ B).map Prod.fst) (n₂ : q + 1 ∉ (A ++ B).map Prod.fst)
    {hp : IsPath (l ++ ([a, a.flip] ++ r)) (⟨l, .cap a, r⟩ :: w) []} :
    IsOverturnedStates hv (⟨l, .cap a, r⟩ :: w) hp
      (A ++ (q, !a.2) :: (q + 1, a.2) :: B)
      (cupState hv (!a.2) q (q + 1) (⟨π, fun _ => 1, 1⟩ : BeadState k H)).partner C
      (S.map fun st => (cupState hv (!a.2) q (q + 1) st.1, st.2)) := by
  obtain ⟨hA, hB⟩ := of_map_eq₀ (by simpa using hAl) (by
    simpa only [List.map_append, List.map_nil] using hS.dirs :
      (A ++ B).map Prod.snd = l.map (fun c => !c.2) ++ ([] ++ r.map fun c => !c.2))
  have hwf : ∀ st : BeadState k H, IsWellFormed (A ++ B) st →
      IsWellFormed (A ++ (q, !a.2) :: (q + 1, a.2) :: B) (cupState hv (!a.2) q (q + 1) st) :=
    fun st hst => by
      have := hst.cupState hv n₁ n₂ (Nat.lt_succ_self q).ne (!a.2)
      rwa [Bool.not_not] at this
  have hne : ∀ z ∈ A ++ B, z.1 ≠ q ∧ z.1 ≠ q + 1 := fun z hz =>
    ⟨fun e => n₁ (e ▸ List.mem_map_of_mem hz), fun e => n₂ (e ▸ List.mem_map_of_mem hz)⟩
  have hπ : ∀ st : BeadState k H, ∀ z ∈ A ++ B,
      (cupState hv (!a.2) q (q + 1) st).partner z.1 = st.partner z.1 := fun st z hz => by
    obtain ⟨z₁, z₂⟩ := hne z hz
    cases a.2 <;> simp [cupState, BeadState.cup, z₁, z₂]
  have hπq : ∀ st : BeadState k H, (cupState hv (!a.2) q (q + 1) st).partner q = q + 1 ∧
      (cupState hv (!a.2) q (q + 1) st).partner (q + 1) = q := fun st => by
    cases a.2 <;> simp [cupState, BeadState.cup]
  have hmem : ∀ z ∈ A ++ (q, !a.2) :: (q + 1, a.2) :: B,
      z = (q, !a.2) ∨ z = (q + 1, a.2) ∨ z ∈ A ++ B := fun z hz => by
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  have hsub : ∀ z ∈ A ++ B, z ∈ A ++ (q, !a.2) :: (q + 1, a.2) :: B := fun z hz => by
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  refine ⟨by simp [TangleEnd.flip, hA, hB],
    ⟨(hwf _ hS.wellFormed).nodup, (hwf _ hS.wellFormed).mem,
      (hwf _ hS.wellFormed).partner_partner⟩, ?_, ?_, fun μ after => ?_, fun g hg z hz => ?_,
    fun x hx c hc => ?_, fun f g cs hg hcs hgπ => ?_, fun X g hg P => ?_⟩
  · intro st hst z hz
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    rcases hmem z hz with rfl | rfl | hz
    · rw [(hπq _).1, (hπq _).1]
    · rw [(hπq _).2, (hπq _).2]
    · rw [hπ _ z hz, hπ _ z hz]
      exact hS.partner st' hst' z hz
  · intro st hst
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    exact hS.length st' hst'
  · rw [overturnWord_cons, List.append_assoc, hS.value_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun st hst => congrArg _ ?_)
    have := value_cup hv μ (l := l.map TangleEnd.flip) (r := r.map TangleEnd.flip)
      (TangleEnd.flip a) after (by simp [hAl])
      (isWellFormed_of_partner hS.wellFormed (hS.partner st hst)) n₁ n₂ (Nat.lt_succ_self q).ne
    simpa [Slice.overturn, Generator.overturn, TangleEnd.flip] using this
  · obtain ⟨hgA, hgq, hgq', hgB⟩ := of_map_eq hAl hg
    have e₁ : g q = a.1 := congrArg Prod.fst hgq
    have e₂ : g (q + 1) = a.1 := congrArg Prod.fst hgq'
    rcases hmem z hz with rfl | rfl | hz
    · rw [(hπq _).1, e₁, e₂]
    · rw [(hπq _).2, e₁, e₂]
    · rw [hπ _ z hz]
      exact hS.colour g (by simp [hgA, hgB]) z hz
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine .inr (List.mem_map_of_mem ?_)
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, false_or] at hc ⊢
      tauto
    · refine (hS.covers x hx c hc).imp_right fun h => ?_
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, false_or] at h ⊢
      tauto
  · obtain ⟨hgA, hgq, hgq', hgB⟩ := of_map_eq hAl hg
    have hflip : g (q + 1) = g q := by simpa [(hπq _).1] using hgπ (q, !a.2) (by simp)
    obtain ⟨v, hv', hrec, hocc⟩ := hS.lifts f g cs (by simp [hgA, hgB]) hcs fun z hz => by
      simpa [hπ _ z hz] using hgπ z (hsub z hz)
    refine ⟨⟨A.map (fun p => (g p.1, !p.2)), .cap (g q, a.2),
        B.map fun p => (g p.1, !p.2)⟩ :: v,
      ⟨by simp [Slice.src, Generator.src, TangleEnd.flip, hflip],
        by simpa [Slice.tgt, Generator.tgt] using hv'⟩, ?_, fun c hc => ?_⟩
    · have e : (f (g q), a.2) = a := by simpa using hgq
      simp [recolour, Slice.colourStrands, Generator.colourStrands, ← hrec, ← hgA, ← hgB, e,
        Function.comp_def]
    · obtain ⟨x, hx, h⟩ := hocc c hc
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  · let := braidedCategory hv.isUniversalRMatrix
    let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    let := ribbonCategory hv
    show (evalPath X (noCouponMap _) w h₂).hom.hom.hom
      ((padEnds X l r ((Generator.cap a).eval X (noCouponMap _))).hom.hom.hom
          (endsVector P _ ((A ++ (q, !a.2) :: (q + 1, a.2) :: B).map Prod.fst))) = _
    rw [show (A ++ (q, !a.2) :: (q + 1, a.2) :: B).map Prod.fst =
      A.map Prod.fst ++ ([q, q + 1] ++ B.map Prod.fst) by simp]
    refine (congrArg _ (padEnds_endsVector l r _ (N' := []) (ι := Unit) (by simp [hAl]) rfl rfl
      {()} (fun _ => (P (if a.2 then q + 1 else q) a.1).2
        ((X a.1).action (cupValue hv (!a.2)) (P (if a.2 then q else q + 1) a.1).1)) (fun _ => P)
      ((eval_cap_endsVector hv a q (q + 1) P).trans
        (Finset.sum_singleton (fun _ : Unit => _) ()).symm) fun _ _ _ _ => rfl)).trans ?_
    refine (map_sum _ _ _).trans ((Finset.sum_singleton _ ()).trans ((map_smul _ _ _).trans ?_))
    rw [show A.map Prod.fst ++ ([] ++ B.map Prod.fst) = (A ++ B).map Prod.fst by simp]
    obtain ⟨hgA, hgq, hgq', hgB⟩ := of_map_eq hAl hg
    refine (congrArg _ (hS.eval_eq X g (by simp [hgA, hgB]) P)).trans ?_
    show (_ : k) * _ = _
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun st _ => ?_)
    refine (mul_left_comm _ _ _).trans (congrArg _ ?_)
    have hc : g (if (!a.2) then q + 1 else q) = a.1 := by
      cases a.2
      · exact congrArg Prod.fst hgq'
      · exact congrArg Prod.fst hgq
    refine Eq.trans ?_ (weight_cupState hv (st := st.1) n₁ n₂ (!a.2) hc P).symm |>.trans ?_
    · cases a.2 <;> rfl
    · rw [Bool.not_not]

section Cup

variable {a : TangleEnd κ} {h₂ : IsPath (l ++ ([a, a.flip] ++ r)) w []} {q q' : ℕ}
  (hS : IsOverturnedStates hv w h₂ (A ++ (q, !a.2) :: (q', a.2) :: B) π C S)
  (hAl : A.length = l.length) {hp : IsPath (l ++ ([] ++ r)) (⟨l, .cup a, r⟩ :: w) []}

include hS in
/-- The two points of a minimum have names of their own. -/
theorem names_ne : q ≠ q' ∧ ∀ z ∈ A ++ B, z.1 ≠ q ∧ z.1 ≠ q' := by
  have hnd := (hS.wellFormed.of_perm (List.perm_middle.trans (List.perm_middle.cons _))).nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons, List.mem_cons] at hnd
  obtain ⟨hqq, hqL⟩ := not_or.1 hnd.1
  have hmem : ∀ z ∈ A ++ B, z.1 ∈ (A ++ B).map Prod.fst := fun z hz => List.mem_map_of_mem hz
  exact ⟨hqq, fun z hz => ⟨fun e => hqL (e ▸ hmem z hz), fun e => hnd.2.1 (e ▸ hmem z hz)⟩⟩

include hS in
/-- Colours of the line below a minimum, extended to its two points. -/
theorem map_update {α : Type} (g : ℕ → α) (c : α) :
    (A ++ (q, !a.2) :: (q', a.2) :: B).map (fun p => (update (update g q c) q' c p.1, !p.2)) =
      A.map (fun p => (g p.1, !p.2)) ++
        (c, a.2) :: (c, !a.2) :: B.map fun p => (g p.1, !p.2) := by
  obtain ⟨hqq, hne⟩ := hS.names_ne
  have h : ∀ z ∈ A ++ B, update (update g q c) q' c z.1 = g z.1 := fun z hz => by
    simp [hne z hz]
  simp only [List.map_append, List.map_cons, update_self, update_of_ne hqq, Bool.not_not]
  rw [List.map_congr_left fun z hz => by rw [h z (List.mem_append_left _ hz)],
    List.map_congr_left (l := B) fun z hz => by rw [h z (List.mem_append_right _ hz)]]

include hS hAl in
/-- Colours of the line below a minimum extend to the line above it. -/
theorem map_update_eq {g : ℕ → κ}
    (hg : (A ++ B).map (fun p => (g p.1, !p.2)) = l ++ ([] ++ r)) :
    (A ++ (q, !a.2) :: (q', a.2) :: B).map
      (fun p => (update (update g q a.1) q' a.1 p.1, !p.2)) = l ++ ([a, a.flip] ++ r) := by
  obtain ⟨hgA, hgB⟩ := of_map_eq₀ hAl hg
  simp [hS.map_update, hgA, hgB, TangleEnd.flip]

include hS hAl in
/-- The morphism of a minimum sums the numbers of the states over a basis at its two points. -/
theorem eval_cup_eq [DecidableEq κ] (X : κ → FinDimModule k H) (g : ℕ → κ)
    (hg : (A ++ B).map (fun p => (g p.1, !p.2)) = l ++ ([] ++ r))
    (P : ℕ → ∀ c, X c × Module.Dual k (X c)) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ((evalPath X (noCouponMap _) (⟨l, .cup a, r⟩ :: w) hp).hom.hom.hom
        (endsVector P (l ++ ([] ++ r)) ((A ++ B).map Prod.fst)) : k) =
      (S.map fun m => (List.zipWith (fun c u => moduleTrace (X c) u) C m.2).prod *
        ∑ i, m.1.weight (A ++ (q, !a.2) :: (q', a.2) :: B) (update (update g q a.1) q' a.1)
          (update (update P q (update (P q) a.1
              ((X a.1).action (capValue hv (!a.2)) (Module.Basis.ofVectorSpace k (X a.1) i),
                (Module.Basis.ofVectorSpace k (X a.1)).coord i))) q'
            (update (P q') a.1
              ((X a.1).action (capValue hv (!a.2)) (Module.Basis.ofVectorSpace k (X a.1) i),
                (Module.Basis.ofVectorSpace k (X a.1)).coord i)))).sum := by
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  show (evalPath X (noCouponMap _) w h₂).hom.hom.hom
    ((padEnds X l r ((Generator.cup a).eval X (noCouponMap _))).hom.hom.hom
      (endsVector P _ ((A ++ B).map Prod.fst))) = _
  rw [show (A ++ B).map Prod.fst = A.map Prod.fst ++ ([] ++ B.map Prod.fst) by simp]
  refine (congrArg _ (padEnds_endsVector l r _ (N' := [q, q']) (by simp [hAl]) rfl rfl _ _ _
    (eval_cup_endsVector hv a P) fun i _ z hz => ?_)).trans ?_
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 ((List.map_append ..).symm ▸ hz :
      z ∈ (A ++ B).map Prod.fst)
    simp [hS.names_ne.2 p hp']
  refine (map_sum _ _ _).trans ?_
  simp only [one_smul]
  rw [show A.map Prod.fst ++ ([q, q'] ++ B.map Prod.fst) =
    (A ++ (q, !a.2) :: (q', a.2) :: B).map Prod.fst by simp]
  refine (Finset.sum_congr rfl fun i _ => hS.eval_eq X _ (hS.map_update_eq hAl hg) _).trans ?_
  refine (sum_map_sum _ _ S).trans ?_
  exact congrArg List.sum (List.map_congr_left fun st _ => (Finset.mul_sum (R := k) _ _ _).symm)

include hS hAl in
/-- The states below a minimum that closes a circle. -/
theorem cupCircle (hπ : π q = q') :
    IsOverturnedStates hv (⟨l, .cup a, r⟩ :: w) hp (A ++ B) π (a.1 :: C)
      (S.map fun st =>
        (st.1, st.1.word (if (!a.2) then q' else q) * capValue hv (!a.2) :: st.2)) := by
  obtain ⟨hA, -, -, hB⟩ := of_map_eq (by simpa using hAl) (by
    simpa only [List.map_append, List.map_cons, List.map_nil] using hS.dirs :
      (A ++ (q, !a.2) :: (q', a.2) :: B).map Prod.snd =
        l.map (fun c => !c.2) ++ ([!a.2, !a.flip.2] ++ r.map fun c => !c.2))
  obtain ⟨hqq, hne⟩ := hS.names_ne
  have hw := hS.wellFormed
  have hperm : (A ++ (q, !a.2) :: (q', a.2) :: B).Perm ((q, !a.2) :: (q', a.2) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hsub : ∀ z ∈ A ++ B, z ∈ A ++ (q, !a.2) :: (q', a.2) :: B := fun z hz =>
    hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  have hqm : (q, !a.2) ∈ A ++ (q, !a.2) :: (q', a.2) :: B := by simp
  have hqm' : (q', a.2) ∈ A ++ (q, !a.2) :: (q', a.2) :: B := by simp
  have hπ' : π q' = q := hπ ▸ hw.partner_partner _ hqm
  have hfar : ∀ z ∈ A ++ B, π z.1 ≠ q ∧ π z.1 ≠ q' := fun z hz => by
    have hm : π (π z.1) = z.1 := hw.partner_partner z (hsub z hz)
    exact ⟨fun e => (hne z hz).2 (by rw [← hm, e, hπ]),
      fun e => (hne z hz).1 (by rw [← hm, e, hπ'])⟩
  refine ⟨by simp [hA, hB], ?_, ?_, ?_, fun μ after => ?_, fun g hg z hz => ?_,
    fun x hx c hc => ?_, fun f g cs hg hcs hgπ => ?_, fun X g hg P => ?_⟩
  · refine ⟨?_, fun z hz => ?_, fun z hz => hw.partner_partner z (hsub z hz)⟩
    · have := (hw.of_perm hperm).nodup
      rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at this
      exact this.2.2
    · have := hperm.mem_iff.1 (hw.mem z (hsub z hz))
      simpa [hfar z hz] using this
  · intro st hst z hz
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    exact hS.partner st' hst' z (hsub z hz)
  · intro st hst
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    simp [hS.length st' hst']
  · rw [overturnWord_cons, List.append_assoc, hS.value_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun st hst => ?_)
    have := value_cap hv μ (l := l.map TangleEnd.flip) (r := r.map TangleEnd.flip)
      (B := B) (TangleEnd.flip a) after (A := A) (by simp [hAl])
      (x := (q, !a.2)) (y := (q', a.2)) (by simp) st.1
    refine (congrArg _ this).trans ?_
    rw [capState_circle hv μ (x := (q, !a.2)) (y := (q', a.2))
      ((hS.partner st hst _ hqm).trans hπ) ((hS.partner st hst _ hqm').trans hπ'),
      value_smul_scalar]
    simp only [Function.comp_apply, List.map_cons, List.prod_cons]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  · have h := hS.colour _ (hS.map_update_eq hAl hg) z (hsub z hz)
    simpa [hfar z hz, hne z hz] using h
  · rcases List.mem_cons.1 hx with rfl | hx
    · simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_append,
        List.nil_append] at hc ⊢
      rcases hc with (hc | hc) | hc | (rfl | rfl) | hc <;>
        first | simp [List.mem_map_of_mem, hc] | simp
    · rcases hS.covers x hx c hc with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · simp only [TangleEnd.flip, List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, false_or] at h ⊢
        tauto
  · obtain ⟨c₀, cs, rfl, hc₀, hcs⟩ := List.map_eq_cons_iff.1 hcs
    obtain ⟨hgA, hgB⟩ := of_map_eq₀ hAl hg
    obtain ⟨v, hv', hrec, hocc⟩ := hS.lifts f (update (update g q c₀) q' c₀) cs
      (by
        rw [show (fun p : ℕ × Bool => (f (update (update g q c₀) q' c₀ p.1), !p.2)) =
          Prod.map f _root_.id ∘ fun p => (update (update g q c₀) q' c₀ p.1, !p.2) from rfl,
          ← List.map_map, hS.map_update]
        simp [TangleEnd.flip, hgA, hgB, hc₀, Function.comp_def])
      hcs fun z hz => by
        rcases List.mem_cons.1 (hperm.mem_iff.1 hz) with rfl | hz
        · simp [hπ, hqq]
        rcases List.mem_cons.1 hz with rfl | hz
        · simp [hπ', hqq]
        simpa [hfar z hz, hne z hz] using hgπ z hz
    refine ⟨⟨A.map (fun p => (g p.1, !p.2)), .cup (c₀, a.2),
        B.map fun p => (g p.1, !p.2)⟩ :: v,
      ⟨by simp [Slice.src, Generator.src], ?_⟩, ?_, fun c hc => ?_⟩
    · rw [hS.map_update] at hv'
      simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using hv'
    · simp [recolour, Slice.colourStrands, Generator.colourStrands, ← hrec, ← hgA, ← hgB,
        hc₀, Function.comp_def]
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨_, List.mem_cons_self, (c, a.2), by simp [Slice.tgt, Generator.tgt], rfl⟩
      · obtain ⟨x, hx, h⟩ := hocc c hc
        exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  · classical
    refine (hS.eval_cup_eq hAl X g hg P).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun st hst => ?_)
    rw [weight_capState_circle hv (x := (q, !a.2)) (y := (q', a.2)) _
      (isWellFormed_of_partner hw (hS.partner st hst)) (by simp)
      ((hS.partner st hst _ hqm).trans hπ) (by simp [hqq]) (by simp),
      weight_congr_colour (col' := g) (fun z hz => by simp [hne (z, false) (mem_starts.1 hz)])]
    simp only [Function.comp_apply, List.zipWith_cons_cons, List.prod_cons]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

include hS hAl in
/-- The states below a minimum that joins two arcs. -/
theorem cupJoin (hπ : π q ≠ q') :
    IsOverturnedStates hv (⟨l, .cup a, r⟩ :: w) hp (A ++ B)
      (update (update π (π q) (π q')) (π q') (π q)) C
      (S.map fun st => (capState hv 0 (q, !a.2) (q', a.2) st.1, st.2)) := by
  obtain ⟨hA, -, -, hB⟩ := of_map_eq (by simpa using hAl) (by
    simpa only [List.map_append, List.map_cons, List.map_nil] using hS.dirs :
      (A ++ (q, !a.2) :: (q', a.2) :: B).map Prod.snd =
        l.map (fun c => !c.2) ++ ([!a.2, !a.flip.2] ++ r.map fun c => !c.2))
  obtain ⟨hqq, hnames⟩ := hS.names_ne
  have hw := hS.wellFormed
  have hperm : (A ++ (q, !a.2) :: (q', a.2) :: B).Perm ((q, !a.2) :: (q', a.2) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hsub : ∀ z ∈ A ++ B, z ∈ A ++ (q, !a.2) :: (q', a.2) :: B := fun z hz =>
    hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  have hqm : (q, !a.2) ∈ A ++ (q, !a.2) :: (q', a.2) :: B := by simp
  have hqm' : (q', a.2) ∈ A ++ (q, !a.2) :: (q', a.2) :: B := by simp
  have hpp : π (π q) = q := hw.partner_partner _ hqm
  have hpp' : π (π q') = q' := hw.partner_partner _ hqm'
  have hopen' : π q' ≠ q := fun e => hπ (by rw [← e, hpp'])
  have hne : π q ≠ π q' := fun e => hqq (by rw [← hpp, e, hpp'])
  have hfq : π q ≠ q := hw.partner_ne hqm
  have hfq' : π q' ≠ q' := hw.partner_ne hqm'
  have hwst : ∀ st ∈ S, IsWellFormed (A ++ (q, !a.2) :: (q', a.2) :: B) st.1 ∧
      st.1.partner q = π q ∧ st.1.partner q' = π q' := fun st hst =>
    ⟨isWellFormed_of_partner hw (hS.partner st hst), hS.partner st hst _ hqm,
      hS.partner st hst _ hqm'⟩
  have hπnew : ∀ st : BeadState k H, st.partner q = π q → st.partner q' = π q' →
      ∀ μ : H →ₗ[k] k, (capState hv μ (q, !a.2) (q', a.2) st).partner =
        update (update st.partner (π q) (π q')) (π q') (π q) := fun st e e' μ => by
    rw [capState_partner hv μ (by rw [e]; exact hπ) (by rw [e']; exact hopen')
      (by rw [e, e']; exact hne), e, e']
  have hend : ∀ {z d}, (z, d) ∈ A ++ (q, !a.2) :: (q', a.2) :: B → π z ≠ q → π z ≠ q' →
      (π z, !d) ∈ A ++ B := fun hz h₁ h₂ => by
    have := hperm.mem_iff.1 (hw.mem _ hz)
    simpa only [List.mem_cons, Prod.mk.injEq, h₁, h₂, false_and, false_or] using this
  -- the two far ends have the colour of the minimum
  have hpair : ∀ g : ℕ → κ, (A ++ B).map (fun p => (g p.1, !p.2)) = l ++ ([] ++ r) →
      g (π q) = a.1 ∧ g (π q') = a.1 := fun g hg => by
    have h := hS.colour _ (hS.map_update_eq hAl hg) _ hqm
    have h' := hS.colour _ (hS.map_update_eq hAl hg) _ hqm'
    simp [hqq, hπ, hfq] at h
    simp [hopen', hfq'] at h'
    exact ⟨h, h'⟩
  refine ⟨by simp [hA, hB], ?_, ?_, ?_, fun μ after => ?_, fun g hg z hz => ?_,
    fun x hx c hc => ?_, fun f g cs hg hcs hgπ => ?_, fun X g hg P => ?_⟩
  · have hw' : IsWellFormed (A ++ B)
        (capState hv (0 : H →ₗ[k] k) (q, !a.2) (q', a.2) ⟨π, fun _ => 1, 1⟩) :=
      hw.capState hv (x := (q, !a.2)) (y := (q', a.2)) (by simp)
    have e := hπnew (⟨π, fun _ => 1, 1⟩ : BeadState k H) rfl rfl 0
    exact ⟨hw'.nodup, fun z hz => e ▸ hw'.mem z hz, fun z hz => e ▸ hw'.partner_partner z hz⟩
  · intro st hst z hz
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    obtain ⟨-, e, e'⟩ := hwst st' hst'
    rw [hπnew st'.1 e e']
    simp only [update_apply]
    split_ifs <;> try rfl
    exact hS.partner st' hst' z (hsub z hz)
  · intro st hst
    obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hst
    exact hS.length st' hst'
  · rw [overturnWord_cons, List.append_assoc, hS.value_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun st hst => congrArg _ ?_)
    obtain ⟨-, e, e'⟩ := hwst st hst
    have := value_cap hv μ (l := l.map TangleEnd.flip) (r := r.map TangleEnd.flip)
      (B := B) (TangleEnd.flip a) after (A := A) (by simp [hAl])
      (x := (q, !a.2)) (y := (q', a.2)) (by simp) st.1
    rw [capState_eq hv μ 0 (by rw [e]; exact hπ) (by rw [e']; exact hopen')] at this
    exact this
  · obtain ⟨hgq, hgq'⟩ := hpair g hg
    simp only [update_apply]
    split_ifs with h₁ h₂
    · rw [h₁, hgq, hgq']
    · rw [h₂, hgq, hgq']
    · have h := hS.colour _ (hS.map_update_eq hAl hg) z (hsub z hz)
      have hm : π (π z.1) = z.1 := hw.partner_partner z (hsub z hz)
      have e₁ : π z.1 ≠ q := fun e => h₂ (by rw [← hm, e])
      have e₂ : π z.1 ≠ q' := fun e => h₁ (by rw [← hm, e])
      simpa [e₁, e₂, hnames z hz] using h
  · obtain ⟨g, hg⟩ := exists_lineColouring a.1 (L := A ++ B) (t := l ++ ([] ++ r))
      (by
        have := (hw.of_perm hperm).nodup
        rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at this
        exact this.2.2) (by simp [hA, hB])
    have ha : a.1 ∈ (l ++ ([] ++ r)).map Prod.fst := by
      rw [← hg, ← (hpair g hg).1]
      exact List.mem_map.2 ⟨_, List.mem_map_of_mem (hend hqm hfq hπ), rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine .inr ?_
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_append,
        List.nil_append] at hc ha ⊢
      rcases hc with (hc | hc) | hc | (rfl | rfl) | hc <;>
        first
        | exact .inl (List.mem_map_of_mem hc)
        | exact .inr (List.mem_map_of_mem hc)
        | exact ha
    · refine (hS.covers x hx c hc).imp_right fun h => ?_
      simp only [TangleEnd.flip, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h ha ⊢
      rcases h with h | (h | h) | h <;> first | exact .inl h | exact .inr h | exact h ▸ ha
  · obtain ⟨hgA, hgB⟩ := of_map_eq₀ hAl hg
    have hfg : f (g (π q)) = a.1 := (hpair (f ∘ g) hg).1
    have hgqq : g (π q') = g (π q) := by
      simpa [hne] using hgπ _ (hend hqm hfq hπ)
    obtain ⟨v, hv', hrec, hocc⟩ := hS.lifts f (update (update g q (g (π q))) q' (g (π q))) cs
      (by
        rw [show (fun p : ℕ × Bool =>
            (f (update (update g q (g (π q))) q' (g (π q)) p.1), !p.2)) =
          Prod.map f _root_.id ∘ fun p =>
            (update (update g q (g (π q))) q' (g (π q)) p.1, !p.2) from rfl,
          ← List.map_map, hS.map_update]
        simp [TangleEnd.flip, hgA, hgB, hfg, Function.comp_def])
      hcs fun z hz => by
        rcases List.mem_cons.1 (hperm.mem_iff.1 hz) with rfl | hz
        · simp [hqq, hπ, hfq]
        rcases List.mem_cons.1 hz with rfl | hz
        · simp [hopen', hfq', hgqq]
        have h := hgπ z hz
        have hm : π (π z.1) = z.1 := hw.partner_partner z (hsub z hz)
        by_cases e₁ : π z.1 = q
        · simp [hqq, hpp, hfq, hπ, show z.1 = π q by rw [← hm, e₁]]
        by_cases e₂ : π z.1 = q'
        · simp [hpp', hfq', hopen', show z.1 = π q' by rw [← hm, e₂], hgqq]
        have h₁ : z.1 ≠ π q := fun e => e₁ (by rw [e, hpp])
        have h₂ : z.1 ≠ π q' := fun e => e₂ (by rw [e, hpp'])
        simpa [hnames z hz, e₁, e₂, h₁, h₂] using h
    refine ⟨⟨A.map (fun p => (g p.1, !p.2)), .cup (g (π q), a.2),
        B.map fun p => (g p.1, !p.2)⟩ :: v,
      ⟨by simp [Slice.src, Generator.src], ?_⟩, ?_, fun c hc => ?_⟩
    · rw [hS.map_update] at hv'
      simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using hv'
    · simp [recolour, Slice.colourStrands, Generator.colourStrands, ← hrec, ← hgA, ← hgB,
        hfg, Function.comp_def]
    · obtain ⟨x, hx, h⟩ := hocc c hc
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  · classical
    refine (hS.eval_cup_eq hAl X g hg P).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun st hst => ?_)
    obtain ⟨hwst', e, e'⟩ := hwst st hst
    obtain ⟨hgq, hgq'⟩ := hpair g hg
    rw [weight_capState hv _ 0 hwst' (by simp) (by rw [e]; exact hπ)
      (by simp [hqq]) (by simp) (by simp [e, hπ, hfq, hgq]) (by simp [e', hopen', hfq', hgq']),
      weight_congr_colour (col' := g) (fun z hz => by simp [hnames (z, false) (mem_starts.1 hz)])]
    rfl

end Cup

end IsOverturnedStates

/-- Every word to the empty line has states turned over: pieces that meet in it are joined by
their arcs, and it closes no circle if all its pieces reach the bottom. -/
theorem exists_overturnedStates {κ : Type} : ∀ (w : List (Slice κ (NoCoupon κ)))
    {t : List (TangleEnd κ)} (hp : IsPath t w []) {s : List (TangleEnd κ)}
    (p : StrandTrace s t),
    ∃ L π C S, IsOverturnedStates hv w hp L π C S ∧
      (Surjective (StrandTrace.addWord w hp p).bottom → C = []) ∧
      ∃ F : Fin p.numPieces → Fin (StrandTrace.addWord w hp p).numPieces,
        (StrandTrace.addWord w hp p).bottom = F ∘ p.bottom ∧ ∀ x y, F x = F y →
          Linked ((L.map Prod.fst).zip ((lineEnds p).map Prod.fst)) π x y
  | [], t, hp, s, p => by
    obtain rfl : t = [] := hp
    refine ⟨[], _root_.id, [], [(⟨_root_.id, fun _ => 1, 1⟩, [])],
      ⟨rfl, ⟨by simp, by simp, by simp⟩, by simp, by simp, fun μ after => by simp,
        by simp, by simp, fun f g cs _ hcs _ => ⟨[], rfl, rfl, ?_⟩, fun X g _ P => ?_⟩,
      fun _ => rfl, _root_.id, rfl, fun x y e => by cases (show x = y from e); exact .refl x⟩
    · simp [List.map_eq_nil_iff.1 hcs]
    · simp [BeadState.weight, starts]
      rfl
  | ⟨l, .crossing a b o, r⟩ :: w, t, hp, s, p => by
    obtain ⟨h₁, h₂⟩ := hp
    cases h₁
    change StrandTrace s (l ++ ([a, b] ++ r)) at p
    obtain ⟨L', π, C₀, S', hS, hnil, F, hF, hlink⟩ :=
      exists_overturnedStates w h₂ (p.addCrossing l r a b)
    have hd := hS.dirs
    simp only [Slice.tgt, Generator.tgt, List.map_append, List.map_cons, List.map_nil] at hd
    obtain ⟨A, L₁, rfl, hA, hd⟩ := List.map_eq_append_iff.1 hd
    obtain ⟨M, L₂, rfl, hM, hd⟩ := List.map_eq_cons_iff.1 hd
    obtain ⟨N, B, rfl, hN, hB⟩ := List.map_eq_cons_iff.1 hd
    obtain ⟨m, dm⟩ := M
    obtain ⟨n, dn⟩ := N
    simp only at hM hN
    subst hM hN
    have hAl : A.length = l.length := by simpa using congrArg List.length hA
    refine ⟨_, _, _, _, hS.crossing hAl, hnil, F, hF, fun x y e => ?_⟩
    have hle : (A.map Prod.fst).length = (((lineEnds p).take l.length).map Prod.fst).length := by
      simp [hAl, length_lineEnds]
    have hnew := congrArg (fun T : List (Fin p.numPieces × Bool) =>
      ((A ++ (m, !b.2) :: (n, !a.2) :: B).map Prod.fst).zip (T.map Prod.fst))
      (lineEnds_addCrossing l r a b p)
    have hold := congrArg (fun T : List (Fin p.numPieces × Bool) =>
      ((A ++ (n, !a.2) :: (m, !b.2) :: B).map Prod.fst).zip (T.map Prod.fst))
      (lineEnds_eq_cons_cons l r a b p)
    simp only [List.map_append, List.map_cons, List.zip_append hle, List.zip_cons_cons]
      at hnew hold
    have hsame : ∀ z : ℕ × Fin p.numPieces,
        z ∈ ((A ++ (m, !b.2) :: (n, !a.2) :: B).map Prod.fst).zip
          ((lineEnds (p.addCrossing l r a b)).map Prod.fst : List (Fin p.numPieces)) →
        z ∈ ((A ++ (n, !a.2) :: (m, !b.2) :: B).map Prod.fst).zip
          ((lineEnds p).map Prod.fst) := fun z hz => by
      simp only [List.map_append, List.map_cons] at hz ⊢
      rw [hnew] at hz
      rw [hold]
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    exact Linked.map _root_.id
      (fun c d x y hc hd' e' => .rel _ _ ⟨c, d, hsame _ hc, hsame _ hd', e'⟩) (hlink x y e)
  | ⟨l, .cap a, r⟩ :: w, t, hp, s, p => by
    obtain ⟨h₁, h₂⟩ := hp
    cases h₁
    change StrandTrace s (l ++ ([a, a.flip] ++ r)) at p
    obtain ⟨L', π, C₀, S', hS, hnil, F, hF, hlink⟩ :=
      exists_overturnedStates w h₂ (p.addCap l r a)
    have hd := hS.dirs
    simp only [Slice.tgt, Generator.tgt, List.map_append, List.nil_append] at hd
    obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.1 hd
    have hAl : A.length = l.length := by simpa using congrArg List.length hA
    obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ B)
    set q := freshName (A ++ B)
    obtain ⟨G, g, hG, hGl, hg⟩ := exists_addCap_map l r a p
    refine ⟨_, _, _, _, hS.cap hAl n₁ n₂, hnil, F ∘ G, hF.trans (congrArg (F ∘ ·) hG),
      fun x y e => ?_⟩
    set π' := (cupState hv (!a.2) q (q + 1) (⟨π, fun _ => 1, 1⟩ : BeadState k H)).partner
      with hπ'
    set C := ((A ++ (q, !a.2) :: (q + 1, a.2) :: B).map Prod.fst).zip
      ((lineEnds p).map Prod.fst) with hC
    have hCeq : C = (A.map Prod.fst).zip (((lineEnds p).take l.length).map Prod.fst) ++
        (q, p.top (middle l [a, a.flip] r ⟨0, by simp⟩)) ::
          (q + 1, p.top (middle l [a, a.flip] r ⟨1, by simp⟩)) ::
            (B.map Prod.fst).zip (((lineEnds p).drop (l.length + 2)).map Prod.fst) := by
      rw [hC]
      conv_lhs => rw [lineEnds_eq_cons_cons l r a a.flip p]
      simp only [List.map_append, List.map_cons]
      rw [List.zip_append (by simp [hAl, length_lineEnds])]
      rfl
    have hback : ∀ z, Linked C π' (g (G z)) z := fun z => by
      rcases hg z with e | ⟨rfl, e⟩
      · rw [e]; exact .refl _
      · rw [e]
        refine .rel _ _ ⟨q, q + 1, by simp [hCeq], by simp [hCeq], ?_⟩
        rcases hb : a.2 <;> simp [hπ', hb, cupState, BeadState.cup]
    refine (hback x).symm.trans _ _ _ (Relation.EqvGen.trans _ _ _
      (Linked.map g (fun c d x y hc hd' e' => ?_) (hlink _ _ e)) (hback y))
    replace hc₀ := (congrArg (fun T => (c, x) ∈ ((A ++ B).map Prod.fst).zip T) hGl).mp hc
    replace hd₀ := (congrArg (fun T => (d, y) ∈ ((A ++ B).map Prod.fst).zip T) hGl).mp hd'
    rw [List.zip_map_right] at hc₀ hd₀
    obtain ⟨⟨c', x'⟩, hc₁, ec⟩ := List.mem_map.1 hc₀
    obtain ⟨⟨d', y'⟩, hd₁, ed⟩ := List.mem_map.1 hd₀
    clear hc hd' hc₀ hd₀
    rename' hc₁ => hc, hd₁ => hd'
    simp only [Prod.map, _root_.id, Prod.mk.injEq] at ec ed
    obtain ⟨rfl, rfl⟩ := ec
    obtain ⟨rfl, rfl⟩ := ed
    have hcq : c' ≠ q ∧ c' ≠ q + 1 :=
      ⟨fun e => n₁ (e ▸ (List.of_mem_zip hc).1), fun e => n₂ (e ▸ (List.of_mem_zip hc).1)⟩
    rw [List.map_append, List.map_append,
      List.zip_append (by simp [hAl, length_lineEnds])] at hc hd'
    refine (hback x').trans _ _ _ (Relation.EqvGen.trans _ _ _
      (.rel _ _ ⟨c', d', ?_, ?_, ?_⟩) (hback y').symm)
    · simp only [hCeq, List.mem_append, List.mem_cons] at hc ⊢
      tauto
    · simp only [hCeq, List.mem_append, List.mem_cons] at hd' ⊢
      tauto
    · rcases hb : a.2 <;> simp [hπ', hb, cupState, BeadState.cup, hcq, e']
  | ⟨l, .cup a, r⟩ :: w, t, hp, s, p => by
    obtain ⟨h₁, h₂⟩ := hp
    cases h₁
    change StrandTrace s (l ++ ([] ++ r)) at p
    obtain ⟨L', π, C₀, S', hS, hnil, F, hF, hlink⟩ :=
      exists_overturnedStates w h₂ (p.addCup l r a)
    have hd := hS.dirs
    simp only [Slice.tgt, Generator.tgt, List.map_append, List.map_cons, List.map_nil] at hd
    obtain ⟨A, L₁, rfl, hA, hd⟩ := List.map_eq_append_iff.1 hd
    obtain ⟨M, L₂, rfl, hM, hd⟩ := List.map_eq_cons_iff.1 hd
    obtain ⟨N, B, rfl, hN, hB⟩ := List.map_eq_cons_iff.1 hd
    obtain ⟨q, dq⟩ := M
    obtain ⟨q', dq'⟩ := N
    simp only [TangleEnd.flip, Bool.not_not] at hM hN
    subst hM hN
    have hAl : A.length = l.length := by simpa using congrArg List.length hA
    have hw := hS.wellFormed
    have hperm : (A ++ (q, !a.2) :: (q', a.2) :: B).Perm ((q, !a.2) :: (q', a.2) :: (A ++ B)) :=
      List.perm_middle.trans (List.perm_middle.cons _)
    have hnd := (hw.of_perm hperm).nodup
    rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨hqq, hqL⟩ := not_or.1 hnd.1
    have hold : ∀ z ∈ (A ++ B).map Prod.fst, z ≠ q ∧ z ≠ q' := fun z hz =>
      ⟨fun e => hqL (e ▸ hz), fun e => hnd.2.1 (e ▸ hz)⟩
    have hqm : (q, !a.2) ∈ A ++ (q, !a.2) :: (q', a.2) :: B := by simp
    have hqm' : (q', a.2) ∈ A ++ (q, !a.2) :: (q', a.2) :: B := by simp
    have hpp : π (π q) = q := hw.partner_partner _ hqm
    have hpp' : π (π q') = q' := hw.partner_partner _ hqm'
    set C' := ((A ++ (q, !a.2) :: (q', a.2) :: B).map Prod.fst).zip
      ((lineEnds (p.addCup l r a)).map Prod.fst) with hC'
    set C := ((A ++ B).map Prod.fst).zip ((lineEnds p).map Prod.fst) with hC
    have hsplit : ∀ c x, (c, x) ∈ C' → (c = q ∧ x = Fin.last _) ∨ (c = q' ∧ x = Fin.last _) ∨
        ∃ z, x = Fin.castSucc z ∧ (c, z) ∈ C := fun c x hcx => by
      rw [hC'] at hcx
      replace hcx := (congrArg (fun T : List (Fin (p.numPieces + 1) × Bool) =>
        (c, x) ∈ ((A ++ (q, !a.2) :: (q', a.2) :: B).map Prod.fst).zip (T.map Prod.fst))
        (lineEnds_addCup l r a p)).mp hcx
      simp only [List.map_append, List.map_cons, List.map_map] at hcx
      rw [List.zip_append (by simp [hAl, length_lineEnds]), List.zip_cons_cons,
        List.zip_cons_cons] at hcx
      rw [hC]
      conv => enter [2, 2, 1, z, 2]; rw [← List.take_append_drop l.length (lineEnds p)]
      simp only [List.map_append]
      rw [List.zip_append (by simp [hAl, length_lineEnds])]
      have hmap : ∀ (N : List ℕ) (T : List (Fin p.numPieces × Bool)),
          (c, x) ∈ N.zip (T.map (Prod.fst ∘ Prod.map Fin.castSucc _root_.id)) →
          ∃ z, x = Fin.castSucc z ∧ (c, z) ∈ N.zip (T.map Prod.fst) := fun N T hm => by
        rw [show T.map (Prod.fst ∘ Prod.map Fin.castSucc _root_.id) =
          (T.map Prod.fst).map Fin.castSucc by simp [List.map_map, Function.comp_def],
          List.zip_map_right] at hm
        obtain ⟨⟨c', z⟩, hz, e⟩ := List.mem_map.1 hm
        cases e
        exact ⟨z, rfl, hz⟩
      obtain hcx | hcx := List.mem_append.1 hcx
      rotate_left
      obtain hcx | hcx := List.mem_cons.1 hcx
      rotate_left
      obtain hcx | hcx := List.mem_cons.1 hcx
      rotate_right 2
      · obtain ⟨z, e, hz⟩ := hmap _ _ hcx
        exact .inr (.inr ⟨z, e, List.mem_append_left _ hz⟩)
      · exact .inl (Prod.ext_iff.1 hcx)
      · exact .inr (.inl (Prod.ext_iff.1 hcx))
      · obtain ⟨z, e, hz⟩ := hmap _ _ hcx
        exact .inr (.inr ⟨z, e, List.mem_append_right _ hz⟩)
    by_cases hc : π q = q'
    · -- a circle is a piece of its own, off the bottom
      have hiff : ∀ {x y}, Linked C' π x y → (x = Fin.last _ ↔ y = Fin.last _) := by
        intro x y hxy
        induction hxy with
        | rel x y e =>
          obtain ⟨c, d, hc', hd', rfl⟩ := e
          have hlast : ∀ c x, (c, x) ∈ C' → ((c = q ∨ c = q') ↔ x = Fin.last _) := fun c x h => by
            rcases hsplit c x h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨z, rfl, hz⟩
            · exact iff_of_true (.inl rfl) rfl
            · exact iff_of_true (.inr rfl) rfl
            · exact iff_of_false (not_or.2 (hold c (List.of_mem_zip hz).1))
                (Fin.castSucc_ne_last z)
          rw [← hlast _ _ hc', ← hlast _ _ hd']
          have hc'm : c ∈ (A ++ (q, !a.2) :: (q', a.2) :: B).map Prod.fst :=
            (List.of_mem_zip hc').1
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc'm
          have hzz : π (π z.1) = z.1 := hw.partner_partner z hz
          constructor
          · rintro (e | e)
            · exact .inr (by rw [e, hc])
            · exact .inl (by rw [e, ← hc, hpp])
          · rintro (e | e)
            · exact .inr (by rw [← hzz, e, hc])
            · exact .inl (by rw [← hzz, e, ← hc, hpp])
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      refine ⟨_, _, _, _, hS.cupCircle hAl hc, fun hs => False.elim ?_,
        F ∘ Fin.castSucc, hF, fun x y e => ?_⟩
      · obtain ⟨i, hi⟩ := hs (F (Fin.last _))
        have hi' : (StrandTrace.addWord w h₂ (p.addCup l r a)).bottom i = F (Fin.last _) := hi
        rw [hF, Function.comp_apply] at hi'
        exact Fin.castSucc_ne_last (p.bottom i) ((hiff (hlink _ _ hi')).2 rfl)
      have := Linked.map (Fin.lastCases x _root_.id) (C := C) (π := π)
        (fun c d u z hcu hdz e' => ?_) (hlink _ _ e)
      · simp only [Fin.lastCases_castSucc, _root_.id] at this
        exact this
      by_cases hu : u = Fin.last _
      · rw [(hiff (.rel _ _ ⟨c, d, hcu, hdz, e'⟩)).1 hu, hu]
        exact .refl _
      obtain ⟨u', rfl⟩ := Fin.eq_castSucc_of_ne_last hu
      obtain ⟨z', rfl⟩ := Fin.eq_castSucc_of_ne_last
        fun h => hu ((hiff (.rel _ _ ⟨c, d, hcu, hdz, e'⟩)).2 h)
      simp only [Fin.lastCases_castSucc, _root_.id]
      refine .rel _ _ ⟨c, d, ?_, ?_, e'⟩
      · rcases hsplit c _ hcu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨w', h, hw'⟩
        · exact absurd h (Fin.castSucc_ne_last _)
        · exact absurd h (Fin.castSucc_ne_last _)
        · rwa [Fin.castSucc_inj.1 h]
      · rcases hsplit d _ hdz with ⟨-, h⟩ | ⟨-, h⟩ | ⟨w', h, hw'⟩
        · exact absurd h (Fin.castSucc_ne_last _)
        · exact absurd h (Fin.castSucc_ne_last _)
        · rwa [Fin.castSucc_inj.1 h]
    · have hπq := hc
      have hπ'q : π q' ≠ q := fun e => hc (by rw [← e, hpp'])
      have hne : π q ≠ π q' := fun e => hqq (by rw [← hpp, e, hpp'])
      have hfar : ∀ {z : ℕ} {d : Bool}, (z, d) ∈ A ++ (q, !a.2) :: (q', a.2) :: B →
          π z ≠ z := fun hz => hw.partner_ne hz
      refine ⟨_, _, _, _, hS.cupJoin hAl hc, hnil, F ∘ Fin.castSucc, hF, fun x y e => ?_⟩
      -- the new piece is sent to the piece at the far end of one of its halves
      have hlen : ((A ++ B).map Prod.fst).length = ((lineEnds p).map Prod.fst).length := by
        have := congrArg List.length hB
        simp [length_lineEnds, hAl] at this ⊢
        omega
      have hmem : ∀ {z d}, (z, d) ∈ A ++ (q, !a.2) :: (q', a.2) :: B → π z ≠ q → π z ≠ q' →
          π z ∈ (A ++ B).map Prod.fst := fun hz h₁ h₂ => by
        have := hperm.mem_iff.1 (hw.mem _ hz)
        simp only [List.mem_cons, Prod.mk.injEq, h₁, h₂, false_and, false_or] at this
        exact fst_mem this
      obtain ⟨z₀, hz₀⟩ := exists_mem_zip hlen (hmem hqm (hfar hqm) hπq)
      obtain ⟨z₁, hz₁⟩ := exists_mem_zip hlen (hmem hqm' hπ'q (hfar hqm'))
      have huniq : ∀ {c x y}, (c, x) ∈ C → (c, y) ∈ C → x = y := fun hx hy =>
        eq_of_mem_zip (by
          rw [List.map_append]
          have := hnd.2.2
          rwa [List.map_append] at this) hx hy
      set π' := update (update π (π q) (π q')) (π q') (π q) with hπ'
      have hedge : Linked C π' z₀ z₁ :=
        .rel _ _ ⟨π q, π q', hz₀, hz₁, by simp [hπ', hne]⟩
      let g : Fin (p.numPieces + 1) → Fin p.numPieces := Fin.lastCases z₀ _root_.id
      have key : ∀ c x d y, (c, x) ∈ C' → (d, y) ∈ C' → π c = d → (c = q ∨ c = q') →
          Linked C π' (g x) (g y) := by
        intro c x d y hcx hdy e hc
        have hx : x = Fin.last _ := by
          rcases hsplit c x hcx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨z, -, hz⟩
          · rfl
          · rfl
          · exact absurd hc (not_or.2 (hold c (List.of_mem_zip hz).1))
        subst e hx
        rcases hc with rfl | rfl <;> rcases hsplit _ y hdy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨z, rfl, hz⟩
        · exact absurd e (hfar hqm)
        · exact absurd e hπq
        · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, _root_.id]
          rw [huniq hz₀ hz]
          exact .refl _
        · exact absurd e hπ'q
        · exact absurd e (hfar hqm')
        · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, _root_.id]
          rw [← huniq hz₁ hz]
          exact hedge
      have := Linked.map g (C := C) (π := π') (fun c d x y hcx hdy e' => ?_) (hlink _ _ e)
      · simp only [g, Fin.lastCases_castSucc, _root_.id] at this
        rw [hC] at this
        exact this
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.of_mem_zip hcx).1
        have hzz : π (π z.1) = z.1 := hw.partner_partner z hz
        by_cases hc : z.1 = q ∨ z.1 = q'
        · exact key _ _ _ _ hcx hdy e' hc
        by_cases hd' : d = q ∨ d = q'
        · exact (key _ _ _ _ hdy hcx (e' ▸ hzz) hd').symm
        rcases hsplit _ x hcx with ⟨e, -⟩ | ⟨e, -⟩ | ⟨x', rfl, hx'⟩
        · exact absurd (.inl e) hc
        · exact absurd (.inr e) hc
        rcases hsplit _ y hdy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨y', rfl, hy'⟩
        · exact absurd (.inl e) hd'
        · exact absurd (.inr e) hd'
        simp only [g, Fin.lastCases_castSucc, _root_.id]
        refine .rel _ _ ⟨_, _, hx', hy', ?_⟩
        have h₁ : z.1 ≠ π q := fun e => hd' (.inl (by rw [← e', e, hpp]))
        have h₂ : z.1 ≠ π q' := fun e => hd' (.inr (by rw [← e', e, hpp']))
        simp [hπ', h₁, h₂, e']
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _ => nomatch box

end Canon.BeadCalculus

end
