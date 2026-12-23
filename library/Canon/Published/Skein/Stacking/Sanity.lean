/-
Tests for the stacking product of relative graphs.
-/
import Canon.Published.Skein.Stacking
import Canon.Skein.Graph.SkeinAlgebra.Sanity

/-!
# Tests for the stacking product of relative graphs

The stacking of two relative graphs is a stacking product in the sense of the relative graph
algebra, so that the stacking product of classes is the product of this algebra.  It is associative,
with the edge `{x₀} × [0, 1]` as its unit.  On the edges along loops it is the product of the
fundamental group.  It is not commutative.
-/

namespace Published.Skein.StackingSanity

open _root_.Skein _root_.Skein.SikoraGraph _root_.Skein.RelGraphSanity unitInterval

noncomputable section

section Strands

variable {D D' : SikoraGraph} {t : D.V} {s : D'.V} (ht : D.IsSink 1 t) (hs : D'.IsSource 1 s)

open Classical in
/-- The edge of the stacking that contains a given edge of one of the two graphs. -/
def strand : D.E ⊕ D'.E → StackEdge t s :=
  Sum.elim (fun e ↦ if h : D.tgt e = t then none else some (.inl ⟨e, h⟩))
    fun e ↦ if h : D'.src e = s then none else some (.inr ⟨e, h⟩)

open Classical in
/-- The part of this edge that the given edge covers. -/
def param (t : D.V) (s : D'.V) : D.E ⊕ D'.E → I → I :=
  Sum.elim (fun e ↦ if D.tgt e = t then lowerHalf else id)
    fun e ↦ if D'.src e = s then upperHalf else id

/-- The edges of the two graphs: the last edge and the other edges of the first, the first edge and
the other edges of the second. -/
theorem edge_cases {P : D.E ⊕ D'.E → Prop} (last : P (.inl (lastEdge ht)))
    (first : P (.inr (firstEdge hs))) (inl : ∀ e, D.tgt e ≠ t → P (.inl e))
    (inr : ∀ e, D'.src e ≠ s → P (.inr e)) (x : D.E ⊕ D'.E) : P x := by
  rcases x with e | e
  · by_cases h : D.tgt e = t
    · exact (tgt_eq_iff ht e).1 h ▸ last
    · exact inl e h
  · by_cases h : D'.src e = s
    · exact (src_eq_iff hs e).1 h ▸ first
    · exact inr e h

/-- The last edge is in the joined edge. -/
theorem strand_last : strand (s := s) (.inl (lastEdge ht)) = (none : StackEdge t s) :=
  dif_pos ((tgt_eq_iff ht _).2 rfl)

/-- The first edge is in the joined edge. -/
theorem strand_first : strand (t := t) (.inr (firstEdge hs)) = (none : StackEdge t s) :=
  dif_pos ((src_eq_iff hs _).2 rfl)

/-- The other edges of the first graph are kept. -/
theorem strand_inl {e : D.E} (h : D.tgt e ≠ t) :
    strand (.inl e) = (some (.inl ⟨e, h⟩) : StackEdge t s) :=
  dif_neg h

/-- The other edges of the second graph are kept. -/
theorem strand_inr {e : D'.E} (h : D'.src e ≠ s) :
    strand (.inr e) = (some (.inr ⟨e, h⟩) : StackEdge t s) :=
  dif_neg h

/-- The last edge is the first half of the joined edge. -/
theorem param_last : param t s (.inl (lastEdge ht)) = lowerHalf :=
  if_pos ((tgt_eq_iff ht _).2 rfl)

/-- The first edge is the second half of the joined edge. -/
theorem param_first : param t s (.inr (firstEdge hs)) = upperHalf :=
  if_pos ((src_eq_iff hs _).2 rfl)

/-- The other edges of the first graph keep their parameter. -/
theorem param_inl {e : D.E} (h : D.tgt e ≠ t) : param t s (.inl e) = id := if_neg h

/-- The other edges of the second graph keep their parameter. -/
theorem param_inr {e : D'.E} (h : D'.src e ≠ s) : param t s (.inr e) = id := if_neg h

/-- The vertices of the stacking, as vertices of the disjoint sum. -/
def vert : StackVertex t s ≃ {u : D.V ⊕ D'.V // u ∉ ({.inl t, .inr s} : Set (D.V ⊕ D'.V))} where
  toFun := Sum.elim (fun v ↦ ⟨.inl v, by simpa using v.2⟩) fun v ↦ ⟨.inr v, by simpa using v.2⟩
  invFun u := match u with
    | ⟨.inl v, h⟩ => .inl ⟨v, by simpa using h⟩
    | ⟨.inr v, h⟩ => .inr ⟨v, by simpa using h⟩
  left_inv := by rintro (v | v) <;> rfl
  right_inv := by rintro ⟨v | v, h⟩ <;> rfl

include ht hs in
/-- The parameters are strictly increasing and continuous. -/
theorem strictMono_param (x : D.E ⊕ D'.E) :
    StrictMono (param t s x) ∧ Continuous (param t s x) := by
  induction x using edge_cases ht hs with
  | last => rw [param_last ht]; exact ⟨strictMono_lowerHalf, continuous_lowerHalf⟩
  | first => rw [param_first hs]; exact ⟨strictMono_upperHalf, continuous_upperHalf⟩
  | inl e h => rw [param_inl h]; exact ⟨strictMono_id, continuous_id⟩
  | inr e h => rw [param_inr h]; exact ⟨strictMono_id, continuous_id⟩

include ht hs in
/-- The edges of the two graphs cover the edges of the stacking. -/
theorem exists_strand_eq (a : StackEdge t s) (τ : I) :
    ∃ x τ', strand x = a ∧ param t s x τ' = τ := by
  rcases a with _ | e | e
  · rcases le_total (τ : ℝ) (1 / 2) with h | h
    · obtain ⟨τ, rfl⟩ := exists_lowerHalf_eq h
      exact ⟨.inl (lastEdge ht), τ, strand_last ht, by rw [param_last ht]⟩
    · obtain ⟨τ, rfl⟩ := exists_upperHalf_eq h
      exact ⟨.inr (firstEdge hs), τ, strand_first hs, by rw [param_first hs]⟩
  · exact ⟨.inl e, τ, strand_inl e.2, by rw [param_inl e.2, id]⟩
  · exact ⟨.inr e, τ, strand_inr e.2, by rw [param_inr e.2, id]⟩

include ht hs in
/-- The edges of the two graphs overlap only at their ends. -/
theorem eq_of_strand_eq {x x' : D.E ⊕ D'.E} {τ τ' : I}
    (h : strand x = (strand x' : StackEdge t s)) (hp : param t s x τ = param t s x' τ') (h0 : 0 < τ)
    (h1 : τ < 1) : x = x' ∧ τ = τ' := by
  induction x using edge_cases ht hs with
  | last =>
    rw [strand_last ht, param_last ht] at *
    induction x' using edge_cases ht hs with
    | last => rw [param_last ht] at hp; exact ⟨rfl, strictMono_lowerHalf.injective hp⟩
    | first => rw [param_first hs] at hp; exact absurd (lowerHalf_eq_upperHalf hp).1 h1.ne
    | inl e he => rw [strand_inl he] at h; cases h
    | inr e he => rw [strand_inr he] at h; cases h
  | first =>
    rw [strand_first hs, param_first hs] at *
    induction x' using edge_cases ht hs with
    | last => rw [param_last ht] at hp; exact absurd (lowerHalf_eq_upperHalf hp.symm).2 h0.ne'
    | first => rw [param_first hs] at hp; exact ⟨rfl, strictMono_upperHalf.injective hp⟩
    | inl e he => rw [strand_inl he] at h; cases h
    | inr e he => rw [strand_inr he] at h; cases h
  | inl e he =>
    rw [strand_inl he, param_inl he] at *
    induction x' using edge_cases ht hs with
    | last => rw [strand_last ht] at h; cases h
    | first => rw [strand_first hs] at h; cases h
    | inl e' he' => rw [strand_inl he'] at h; rw [param_inl he'] at hp; cases h; exact ⟨rfl, hp⟩
    | inr e' he' => rw [strand_inr he'] at h; cases h
  | inr e he =>
    rw [strand_inr he, param_inr he] at *
    induction x' using edge_cases ht hs with
    | last => rw [strand_last ht] at h; cases h
    | first => rw [strand_first hs] at h; cases h
    | inl e' he' => rw [strand_inl he'] at h; cases h
    | inr e' he' => rw [strand_inr he'] at h; rw [param_inr he'] at hp; cases h; exact ⟨rfl, hp⟩

/-- The last edge of the first graph and the first edge of the second are joined, and no others. -/
theorem joined_iff (x x' : D.E ⊕ D'.E) :
    (Sum.map D.tgt D'.tgt x = .inl t ∧ Sum.map D.src D'.src x' = .inr s) ↔
      x = .inl (lastEdge ht) ∧ x' = .inr (firstEdge hs) := by
  refine and_congr ?_ ?_
  · rcases x with e | e
    · exact Sum.inl_injective.eq_iff.trans ((tgt_eq_iff ht e).trans Sum.inl_injective.eq_iff.symm)
    · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
  · rcases x' with e | e
    · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
    · exact Sum.inr_injective.eq_iff.trans ((src_eq_iff hs e).trans Sum.inr_injective.eq_iff.symm)

include ht hs in
/-- Two edges lie on one edge of the stacking only if they are equal or joined. -/
theorem eqvGen_of_strand_eq {x x' : D.E ⊕ D'.E} (h : strand x = (strand x' : StackEdge t s)) :
    Relation.EqvGen (fun x x' ↦ Sum.map D.tgt D'.tgt x = .inl t ∧ Sum.map D.src D'.src x' = .inr s)
      x x' := by
  have key := (joined_iff ht hs (.inl (lastEdge ht)) (.inr (firstEdge hs))).2 ⟨rfl, rfl⟩
  induction x using edge_cases ht hs with
  | last =>
    rw [strand_last ht] at h
    induction x' using edge_cases ht hs with
    | last => exact .refl _
    | first => exact .rel _ _ key
    | inl e he => rw [strand_inl he] at h; cases h
    | inr e he => rw [strand_inr he] at h; cases h
  | first =>
    rw [strand_first hs] at h
    induction x' using edge_cases ht hs with
    | last => exact .symm _ _ (.rel _ _ key)
    | first => exact .refl _
    | inl e he => rw [strand_inl he] at h; cases h
    | inr e he => rw [strand_inr he] at h; cases h
  | inl e he =>
    rw [strand_inl he] at h
    induction x' using edge_cases ht hs with
    | last => rw [strand_last ht] at h; cases h
    | first => rw [strand_first hs] at h; cases h
    | inl e' he' => rw [strand_inl he'] at h; cases h; exact .refl _
    | inr e' he' => rw [strand_inr he'] at h; cases h
  | inr e he =>
    rw [strand_inr he] at h
    induction x' using edge_cases ht hs with
    | last => rw [strand_last ht] at h; cases h
    | first => rw [strand_first hs] at h; cases h
    | inl e' he' => rw [strand_inl he'] at h; cases h
    | inr e' he' => rw [strand_inr he'] at h; cases h; exact .refl _

/-- The beginnings of the edges. -/
theorem src_strand {x : D.E ⊕ D'.E}
    (h : Sum.map D.src D'.src x ∉ ({.inl t, .inr s} : Set (D.V ⊕ D'.V))) :
    param t s x 0 = 0 ∧ (vert (stackEnd ht hs false (strand x))).1 = Sum.map D.src D'.src x ∧
      stackIndex ht hs (strand x, false) = Sum.elim (fun e ↦ D.incidenceIndex (e, false))
        (fun e ↦ D'.incidenceIndex (e, false)) x := by
  induction x using edge_cases ht hs with
  | last => rw [param_last ht, strand_last ht]; exact ⟨lowerHalf_zero, rfl, rfl⟩
  | first => exact absurd (Or.inr (congrArg Sum.inr ((src_eq_iff hs _).2 rfl))) h
  | inl e he => rw [param_inl he, strand_inl he]; exact ⟨rfl, rfl, rfl⟩
  | inr e he => rw [param_inr he, strand_inr he]; exact ⟨rfl, rfl, rfl⟩

/-- The ends of the edges. -/
theorem tgt_strand {x : D.E ⊕ D'.E}
    (h : Sum.map D.tgt D'.tgt x ∉ ({.inl t, .inr s} : Set (D.V ⊕ D'.V))) :
    param t s x 1 = 1 ∧ (vert (stackEnd ht hs true (strand x))).1 = Sum.map D.tgt D'.tgt x ∧
      stackIndex ht hs (strand x, true) = Sum.elim (fun e ↦ D.incidenceIndex (e, true))
        (fun e ↦ D'.incidenceIndex (e, true)) x := by
  induction x using edge_cases ht hs with
  | last => exact absurd (Or.inl (congrArg Sum.inl ((tgt_eq_iff ht _).2 rfl))) h
  | first => rw [param_first hs, strand_first hs]; exact ⟨upperHalf_one, rfl, rfl⟩
  | inl e he => rw [param_inl he, strand_inl he]; exact ⟨rfl, rfl, rfl⟩
  | inr e he => rw [param_inr he, strand_inr he]; exact ⟨rfl, rfl, rfl⟩

/-- The map of the stacking on the edges. -/
theorem stackEdgePath_strand {Y : Type*} [TopologicalSpace Y] (F : C(D.Realization, Y))
    (G : C(D'.Realization, Y)) (h : F (D.vertex t) = G (D'.vertex s)) (x : D.E ⊕ D'.E) (τ : I) :
    stackEdgePath ht hs F G h (strand x) (param t s x τ) =
      Sum.elim (fun e ↦ edgePath F e τ) (fun e ↦ edgePath G e τ) x := by
  induction x using edge_cases ht hs with
  | last => rw [param_last ht, strand_last ht]; exact trans_lowerHalf _ _ τ
  | first => rw [param_first hs, strand_first hs]; exact trans_upperHalf _ _ τ
  | inl e he => rw [param_inl he, strand_inl he]; rfl
  | inr e he => rw [param_inr he, strand_inr he]; rfl

end Strands

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The vertices of `f` lie in the lower half. -/
theorem snd_stackRep_map_inl (f g : RelGraphRep X x₀ n) (v : {v // v ≠ f.t}) :
    ((stackRep f g).map ((stackRep f g).graph.vertex (.inl v))).2.1 =
      (f.map (f.graph.vertex v)).2.1 / 2 :=
  coe_lowerHalf _

/-- The vertices of `g` lie in the upper half. -/
theorem snd_stackRep_map_inr (f g : RelGraphRep X x₀ n) (v : {v // v ≠ g.s}) :
    ((stackRep f g).map ((stackRep f g).graph.vertex (.inr v))).2.1 =
      (g.map (g.graph.vertex v)).2.1 / 2 + 1 / 2 :=
  coe_upperHalf _

/-- The number of the end of the first edge of a relative graph. -/
def firstNumber : RelGraphIn X x₀ n → ℕ :=
  Quot.lift (fun f ↦ f.graph.incidenceIndex (firstEdge f.isGnPrime.source, true)) <| by
    rintro f g ⟨φ, -⟩
    have hs : φ.V f.s = g.s := g.isGnPrime.source_unique _ (isSource_map φ f.isGnPrime.source)
    rw [← map_firstEdge f.isGnPrime.source g.isGnPrime.source φ hs, φ.index_comm (_, true)]

/-- The stacking product begins with the first factor. -/
theorem firstNumber_stack (f g : RelGraphRep X x₀ n)
    (h : f.graph.tgt (firstEdge f.isGnPrime.source) ≠ f.t) :
    firstNumber (stack (Quot.mk _ f) (Quot.mk _ g)) = firstNumber (Quot.mk _ f) := by
  have h' : (some (.inl ⟨_, h⟩) : StackEdge f.t g.s) =
      firstEdge (stackRep f g).isGnPrime.source := by
    refine (src_eq_iff (stackRep f g).isGnPrime.source _).1 ?_
    exact congrArg Sum.inl (Subtype.ext ((src_eq_iff f.isGnPrime.source _).2 rfl))
  exact (congrArg (fun e ↦ (stackRep f g).graph.incidenceIndex (e, true)) h').symm

/-- The stacking is a stacking product in the sense of the relative graph algebra. -/
theorem isStackingOf_stackRep (f g : RelGraphRep X x₀ n) : IsStackingOf f g (stackRep f g) := by
  have ht := f.isGnPrime.sink
  have hs := g.isGnPrime.source
  refine ⟨vert, fun x ↦ .inl (strand x), param f.t g.s, id, strictMono_param ht hs,
    Function.injective_id, fun _ _ ↦ Sum.inl_ne_inr, ?_, fun x x' τ τ' h ↦
      eq_of_strand_eq ht hs (Sum.inl.inj h), fun x x' h ↦ eqvGen_of_strand_eq ht hs (Sum.inl.inj h),
      ?_, ?_, ?_, ?_, fun x τ ↦ ?_, ?_⟩
  · rintro (a | l) τ
    · obtain ⟨x, τ', h, h'⟩ := exists_strand_eq ht hs a τ
      exact .inl ⟨x, τ', congrArg Sum.inl h, h'⟩
    · exact .inr ⟨l, rfl⟩
  · intro x x' h
    obtain ⟨rfl, rfl⟩ := (joined_iff ht hs x x').1 h
    exact ⟨congrArg Sum.inl ((strand_last ht).trans (strand_first hs).symm),
      .inl ((congrFun (param_last ht) 1).trans
        (lowerHalf_one.trans (congrFun (param_first hs) 0).symm))⟩
  · intro x hx
    exact ⟨_, rfl, src_strand ht hs hx⟩
  · intro x hx
    exact ⟨_, rfl, tgt_strand ht hs hx⟩
  · rintro (v | v) <;> rfl
  · refine (stackEdgePath_strand ht hs _ _ (compressLower_map_t f g) x τ).trans ?_
    rcases x with e | e <;> rfl
  · rintro (l | l) τ <;> rfl

/-- The stacking product is the product of the relative graph algebra. -/
theorem relGraphAlgebra_of_stack (R : Type*) [CommRing R] (c d : RelGraphIn X x₀ n) :
    RelGraphAlgebra.of X R n x₀ (stack c d) =
      RelGraphAlgebra.of X R n x₀ c * RelGraphAlgebra.of X R n x₀ d := by
  induction c using Quot.ind with
  | mk f =>
    induction d using Quot.ind with
    | mk g => exact relGraphAlgebra_of_stacking R (isStackingOf_stackRep f g)

/-- The stacking product is associative. -/
theorem stack_assoc (a b c : RelGraphIn X x₀ n) : stack (stack a b) c = stack a (stack b c) := by
  apply relGraphAlgebra_of_injective ℤ n x₀
  rw [relGraphAlgebra_of_stack, relGraphAlgebra_of_stack, relGraphAlgebra_of_stack,
    relGraphAlgebra_of_stack, mul_assoc]

/-- The edge `{x₀} × [0, 1]` is a unit on the left. -/
theorem edgeGraph_one_stack (a : RelGraphIn X x₀ n) : stack (edgeGraph n 1) a = a := by
  apply relGraphAlgebra_of_injective ℤ n x₀
  rw [relGraphAlgebra_of_stack, relGraphAlgebra_of_edgeGraph_one, one_mul]

/-- The edge `{x₀} × [0, 1]` is a unit on the right. -/
theorem stack_edgeGraph_one (a : RelGraphIn X x₀ n) : stack a (edgeGraph n 1) = a := by
  apply relGraphAlgebra_of_injective ℤ n x₀
  rw [relGraphAlgebra_of_stack, relGraphAlgebra_of_edgeGraph_one, mul_one]

/-- The edges along two loops are stacked to the edge along the first loop, then the second. -/
theorem stack_edgeGraph (γ γ' : FundamentalGroup.Concat X x₀) :
    stack (edgeGraph n γ) (edgeGraph n γ') = edgeGraph n (γ * γ') := by
  apply relGraphAlgebra_of_injective ℤ n x₀
  rw [relGraphAlgebra_of_stack, relGraphAlgebra_of_edgeGraph_mul]

/-- The stacking product is not commutative: the order of two zigzags matters. -/
theorem stack_zigzag_ne (x₀ : X) :
    stack (Quot.mk _ (RelGraphRep.zigzag x₀ true)) (Quot.mk _ (RelGraphRep.zigzag x₀ false)) ≠
      stack (Quot.mk _ (RelGraphRep.zigzag x₀ false)) (Quot.mk _ (RelGraphRep.zigzag x₀ true)) := by
  intro h
  exact relGraphAlgebra_of_zigzag_mul_ne ℤ x₀ ((relGraphAlgebra_of_stack ℤ _ _).symm.trans
    ((congrArg (RelGraphAlgebra.of X ℤ 2 x₀) h).trans (relGraphAlgebra_of_stack ℤ _ _)))

/-- The stacking product of the edges along two loops that do not commute depends on the order. -/
theorem stack_edgeGraph_ne {γ γ' : FundamentalGroup.Concat X x₀} (h : γ * γ' ≠ γ' * γ) :
    stack (edgeGraph n γ) (edgeGraph n γ') ≠ stack (edgeGraph n γ') (edgeGraph n γ) := by
  rw [stack_edgeGraph, stack_edgeGraph]
  exact fun h' ↦ h (relGraphAlgebra_of_edgeGraph_injective ℤ n x₀ (congrArg _ h'))

end

end Published.Skein.StackingSanity
