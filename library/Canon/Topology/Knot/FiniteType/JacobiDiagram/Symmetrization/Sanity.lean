import Canon.Topology.Knot.FiniteType.JacobiDiagram.Symmetrization

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram.SymmetrizationSanity

open JacobiDiagram

variable {X X' : TangleSkeleton} {Y Y' : Type*}

theorem pair_mem (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra hn
  have h1 := (D.pair_eq_self (D.pair e)).2 hn
  rw [D.pair_pair] at h1
  exact (D.pair_eq_self e).1 h1.symm he

theorem ofPairing_eq (R : Type*) [CommRing R] (E : Finset (HalfEdge X Y))
    (p : HalfEdge X Y → HalfEdge X Y) (D : JacobiDiagram X Y) (hE : D.ends = E)
    (hp : ∀ e ∈ E, D.pair e = p e) : ofPairing R E p = .single D 1 := by
  have h : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e := ⟨D, hE, hp⟩
  unfold ofPairing
  rw [dif_pos h]
  congr 1
  obtain ⟨h1, h2⟩ := h.choose_spec
  apply JacobiDiagram.ext
  · rw [h1, hE]
  · funext e
    by_cases he : e ∈ E
    · rw [h2 e he, hp e he]
    · rw [(h.choose.pair_eq_self e).2 (by rw [h1]; exact he),
        (D.pair_eq_self e).2 (by rw [hE]; exact he)]

theorem transport_eq (R : Type*) [CommRing R] (f : HalfEdge X Y → HalfEdge X' Y')
    (D : JacobiDiagram X Y) (D' : JacobiDiagram X' Y') (hf : Set.InjOn f D.ends)
    (hE : ∀ e, e ∈ D'.ends ↔ ∃ a ∈ D.ends, f a = e)
    (hp : ∀ e ∈ D.ends, D'.pair (f e) = f (D.pair e)) : transport R f D = .single D' 1 := by
  classical
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  unfold transport
  refine ofPairing_eq R _ _ D' (Finset.ext fun e => by rw [Finset.mem_image]; exact hE e)
    fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  have h := Function.invFunOn_pos (f := f) (s := (D.ends : Set (HalfEdge X Y))) ⟨a, ha, rfl⟩
  rw [hf h.1 ha h.2]
  exact hp a ha

/-- Two univalent half-edges `a ≠ b` joined by an edge. -/
def edge [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair e := Equiv.swap_apply_self a b e
  pair_eq_self e := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases h1 : e = a
    · subst h1; simp only [Equiv.swap_apply_left, Ne.symm hab, not_true_eq_false, false_and]
    · by_cases h2 : e = b
      · subst h2; simp only [Equiv.swap_apply_right, hab, not_true_eq_false, and_false]
      · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, not_false_eq_true, h2, and_self]
  inner_mem v k k' h := by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · rw [← h] at ha; simp only [HalfEdge.isInner, Bool.true_eq_false] at ha
    · rw [← h] at hb; simp only [HalfEdge.isInner, Bool.true_eq_false] at hb

/-- The empty diagram. -/
def emptyDiagram : JacobiDiagram X Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self e := by simp only [id_eq, Finset.notMem_empty, not_false_eq_true]
  inner_mem _ _ _ h := by simp only [Finset.notMem_empty] at h

theorem inner_ne {a : HalfEdge X Y} (ha : a.isInner = false) (k : Fin 3) : a ≠ .inner 0 k := by
  rintro rfl; simp only [HalfEdge.isInner, Bool.true_eq_false] at ha

/-- The tadpole: `a` joined to slot `0` of the vertex `0`, slots `1` and `2` joined. -/
def tadpole [DecidableEq Y] (a : HalfEdge X Y) (ha : a.isInner = false) : JacobiDiagram X Y where
  ends := {a, .inner 0 0, .inner 0 1, .inner 0 2}
  pair e := if e = a then .inner 0 0 else if e = .inner 0 0 then a else
    if e = .inner 0 1 then .inner 0 2 else if e = .inner 0 2 then .inner 0 1 else e
  pair_pair e := by
    have h0 := inner_ne ha 0; have h1 := inner_ne ha 1; have h2 := inner_ne ha 2
    by_cases e1 : e = a
    · subst e1; simp only [↓reduceIte, Fin.isValue, h0.symm]
    by_cases e2 : e = .inner 0 0
    · subst e2; simp only [Fin.isValue, h0.symm, ↓reduceIte]
    by_cases e3 : e = .inner 0 1
    · subst e3; simp only [Fin.isValue, h1.symm, ↓reduceIte, HalfEdge.inner.injEq, one_ne_zero,
        and_false, h2.symm, Fin.reduceEq]
    by_cases e4 : e = .inner 0 2
    · subst e4; simp only [Fin.isValue, h2.symm, ↓reduceIte, HalfEdge.inner.injEq, Fin.reduceEq,
        and_false, h1.symm, one_ne_zero]
    simp only [e1, ↓reduceIte, Fin.isValue, e2, e3, e4]
  pair_eq_self e := by
    have h0 := inner_ne ha 0; have h1 := inner_ne ha 1; have h2 := inner_ne ha 2
    by_cases e1 : e = a
    · subst e1; simp only [↓reduceIte, Fin.isValue, h0.symm, Finset.mem_insert, h0, h1,
        Finset.mem_singleton, h2, or_self, or_false, not_true_eq_false]
    by_cases e2 : e = .inner 0 0
    · subst e2; simp only [Fin.isValue, h0.symm, ↓reduceIte, h0, Finset.mem_insert,
        HalfEdge.inner.injEq, zero_ne_one, and_false, Finset.mem_singleton, Fin.reduceEq, or_self,
        or_false, or_true, not_true_eq_false]
    by_cases e3 : e = .inner 0 1
    · subst e3; simp only [Fin.isValue, h1.symm, ↓reduceIte, HalfEdge.inner.injEq, one_ne_zero,
        and_false, Fin.reduceEq, Finset.mem_insert, Finset.mem_singleton, or_false, or_true,
        not_true_eq_false]
    by_cases e4 : e = .inner 0 2
    · subst e4; simp only [Fin.isValue, h2.symm, ↓reduceIte, HalfEdge.inner.injEq, Fin.reduceEq,
        and_false, Finset.mem_insert, Finset.mem_singleton, or_true, not_true_eq_false]
    simp only [e1, ↓reduceIte, Fin.isValue, e2, e3, e4, Finset.mem_insert, Finset.mem_singleton,
        or_self, not_false_eq_true]
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq] at h ⊢
    rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [← h] at ha; simp only [HalfEdge.isInner, Bool.true_eq_false] at ha
    all_goals (right; fin_cases k' <;> simp only [Fin.zero_eta, Fin.isValue, and_self, zero_ne_one,
        and_false, Fin.reduceEq, or_self, or_false, Fin.mk_one, one_ne_zero, or_true,
        Fin.reduceFinMk])

/-- The diagram with half-edges `E` paired by `f` (an involution of `E` without fixed points). -/
def ofInvolution [DecidableEq Y] (E : Finset (HalfEdge X Y)) (f : HalfEdge X Y → HalfEdge X Y)
    (hf : ∀ e ∈ E, f e ∈ E ∧ f (f e) = e ∧ f e ≠ e)
    (hE : ∀ v k k', HalfEdge.inner v k ∈ E → HalfEdge.inner v k' ∈ E) :
    JacobiDiagram X Y where
  ends := E
  pair e := if e ∈ E then f e else e
  pair_pair e := by
    by_cases he : e ∈ E
    · simp only [he, ↓reduceIte, (hf e he).1, (hf e he).2.1]
    · simp only [he, ↓reduceIte]
  pair_eq_self e := by
    by_cases he : e ∈ E
    · simp only [he, ↓reduceIte, (hf e he).2.2, not_true_eq_false]
    · simp only [he, ↓reduceIte, not_false_eq_true]
  inner_mem := hE

/-- Two diagrams on the same two half-edges are equal. -/
theorem eq_of_ends_two [DecidableEq Y] (D D' : JacobiDiagram X Y) {p q : HalfEdge X Y}
    (h : D.ends = D'.ends) (h' : D'.ends = {p, q}) (hpq : p ≠ q) : D = D' := by
  have other : ∀ E : JacobiDiagram X Y, E.ends = {p, q} →
      E.pair p = q ∧ E.pair q = p := fun E hE => by
    have mp : p ∈ E.ends := by simp only [hE, Finset.mem_insert, Finset.mem_singleton, true_or]
    have mq : q ∈ E.ends := by simp only [hE, Finset.mem_insert, Finset.mem_singleton, or_true]
    have a := pair_mem E mp; have b := pair_mem E mq
    have na := mt (E.pair_eq_self p).1 (not_not.2 mp)
    have nb := mt (E.pair_eq_self q).1 (not_not.2 mq)
    rw [hE, Finset.mem_insert, Finset.mem_singleton] at a b
    tauto
  obtain ⟨d1, d2⟩ := other D (h.trans h')
  obtain ⟨d1', d2'⟩ := other D' h'
  refine JacobiDiagram.ext h (funext fun e => ?_)
  by_cases he : e ∈ D'.ends
  · rw [h', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [d1, d1']
    · rw [d2, d2']
  · rw [(D.pair_eq_self e).2 (h ▸ he), (D'.pair_eq_self e).2 he]

/-- Relabelling an edge. -/
theorem isRelabel_edge [DecidableEq Y] (σ : Equiv.Perm (HalfEdge X Y)) {p q p' q' : HalfEdge X Y}
    (hpq : p ≠ q) (hp : p.isInner = false) (hq : q.isInner = false) (hpq' : p' ≠ q')
    (hp' : p'.isInner = false) (hq' : q'.isInner = false) (h1 : σ p = p') (h2 : σ q = q') :
    IsRelabel σ (edge p q hpq hp hq) (edge p' q' hpq' hp' hq') := fun e => by
  subst h1 h2; exact σ.injective.swap_apply p q e

/-- Exchanging two leg indices is a renaming. -/
theorem isIso_of_swap_legs [DecidableEq Y] {D D' : JacobiDiagram X Y} (y : Y) (m n : ℕ)
    (h : IsRelabel (Equiv.swap (.leg y m) (.leg y n)) D D') : IsIso D D' := by
  refine ⟨_, h, fun v => ⟨v, 0, fun k => ?_⟩, fun y' k => ?_, fun _ t => t, fun j t => ?_,
    fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  · rw [add_zero]; exact Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, reduceCtorEq,
      not_false_eq_true]) (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
  · rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · cases h1; exact ⟨n, rfl⟩
    · cases h2; exact ⟨m, rfl⟩
    · exact ⟨k, rfl⟩
  · exact Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, reduceCtorEq,
      not_false_eq_true]) (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])

theorem mk_eq_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') :
    (Submodule.Quotient.mk (.single D 1) : JacobiSpace ℚ X Y) = Submodule.Quotient.mk
      (.single D' 1) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Relator.iso h))

theorem isAS_tadpole [DecidableEq Y] (a : HalfEdge X Y) (ha : a.isInner = false) :
    IsAS (tadpole a ha) (tadpole a ha) := by
  have h0 := inner_ne ha 0; have h1 := inner_ne ha 1; have h2 := inner_ne ha 2
  refine ⟨0, by simp only [tadpole, Fin.isValue, Finset.mem_insert, HalfEdge.inner.injEq,
      zero_ne_one, and_false, Finset.mem_singleton, Fin.reduceEq, or_self, or_false, or_true],
      fun e => ?_⟩
  simp only [Equiv.swap_apply_def]
  by_cases e1 : e = a
  · subst e1; simp only [tadpole, Fin.isValue, h1, ↓reduceIte, h2, HalfEdge.inner.injEq,
      zero_ne_one, and_false, Fin.reduceEq]
  by_cases e2 : e = .inner 0 0
  · subst e2; simp only [tadpole, Fin.isValue, HalfEdge.inner.injEq, zero_ne_one, and_false,
      ↓reduceIte, Fin.reduceEq, h0.symm, h1, h2]
  by_cases e3 : e = .inner 0 1
  · subst e3; simp only [tadpole, Fin.isValue, ↓reduceIte, h2.symm, HalfEdge.inner.injEq,
      Fin.reduceEq, and_false, h1.symm, one_ne_zero]
  by_cases e4 : e = .inner 0 2
  · subst e4; simp only [tadpole, Fin.isValue, HalfEdge.inner.injEq, Fin.reduceEq, and_false,
      ↓reduceIte, h1.symm, one_ne_zero, h2.symm]
  simp only [tadpole, Fin.isValue, e3, ↓reduceIte, e4, e1, e2]

/-- The strut: the legs `0` and `1` joined. -/
def strut : JacobiDiagram (.twist 0) Unit := edge (.leg () 0) (.leg () 1) (by simp only [ne_eq,
    HalfEdge.leg.injEq, zero_ne_one, and_false, not_false_eq_true]) rfl rfl

/-- The chord on the component `j`: the feet at `0` and `1` joined. -/
def chord (j : Fin X.circles ⊕ Fin X.arcs) : JacobiDiagram X Empty :=
  edge (.foot j 0) (.foot j 1) (by simp only [ne_eq, HalfEdge.foot.injEq, zero_ne_one, and_false,
      not_false_eq_true]) rfl rfl

/-- The circle of `A(○)`. -/
abbrev circ : Fin ((TangleSkeleton.twist 0).withCircles 1).circles ⊕
    Fin ((TangleSkeleton.twist 0).withCircles 1).arcs := .inl ⟨0, Nat.one_pos⟩

/-- The tadpole on the circle (one external vertex). -/
abbrev tadpoleC : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty :=
  tadpole (.foot circ 0) rfl

theorem tadpoleC_externalCount : tadpoleC.externalCount = 1 := by
  simp only [externalCount, HalfEdge.isInner, Bool.not_eq_eq_eq_not, Bool.not_true, tadpoleC,
      tadpole, Fin.isValue, Finset.filter_insert, ↓reduceIte, Bool.true_eq_false,
      Finset.filter_singleton, insert_empty_eq, Finset.card_singleton]

theorem strut_ends : strut.ends = {.leg () 0, .leg () 1} := rfl

theorem strut_pair : strut.pair = Equiv.swap (.leg () 0) (.leg () 1) := rfl

theorem strut_legIndices : strut.legIndices () = {0, 1} := by
  ext n; simp only [legIndices, strut, edge, Finset.mem_preimage, Finset.mem_insert,
      HalfEdge.leg.injEq, true_and, Finset.mem_singleton]

theorem strut_externalCount : strut.externalCount = 2 := by
  simp only [externalCount, HalfEdge.isInner, Bool.not_eq_eq_eq_not, Bool.not_true, strut, edge,
      Finset.filter_insert, ↓reduceIte, Finset.filter_singleton, Finset.mem_singleton,
      HalfEdge.leg.injEq, zero_ne_one, and_false, not_false_eq_true, Finset.card_insert_of_notMem,
      Finset.card_singleton, Nat.reduceAdd]

/-- `A = D / I_∞`: the union of the `I_k` is the span of all the relators. -/
theorem iSup_boundedRelations (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) :
    ⨆ k, boundedRelations R X Y k = Submodule.span R {r | Relator R true r} := by
  apply le_antisymm
  · refine iSup_le fun k => Submodule.span_le.2 ?_
    rintro r
      ⟨D₁, D₂, D₃, -, -, -, ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact Submodule.subset_span (Relator.iso h)
    · exact Submodule.subset_span (Relator.as rfl h)
    · exact Submodule.subset_span (Relator.ihx rfl h)
    · exact Submodule.subset_span (Relator.stu h)
  · refine Submodule.span_le.2 fun r hr => ?_
    have key : ∀ (D₁ D₂ D₃ : JacobiDiagram X Y) (r : JacobiDiagram X Y →₀ R),
        (IsIso D₁ D₂ ∧ r = .single D₁ 1 - .single D₂ 1 ∨
          IsAS D₁ D₂ ∧ r = .single D₁ 1 + .single D₂ 1 ∨
          IsIHX D₁ D₂ D₃ ∧ r = .single D₁ 1 + .single D₂ 1 + .single D₃ 1 ∨
          IsSTU D₁ D₂ D₃ ∧ r = .single D₁ 1 - .single D₂ 1 + .single D₃ 1) →
        r ∈ ⨆ k, boundedRelations R X Y k := fun D₁ D₂ D₃ r h =>
      Submodule.mem_iSup_of_mem (max D₁.externalCount (max D₂.externalCount D₃.externalCount))
        (Submodule.subset_span ⟨D₁, D₂, D₃, by omega, by omega, by omega, h⟩)
    have hr' : Relator R true r := hr
    cases hr' with
    | @iso D D' h => exact key D D' D _ (Or.inl ⟨h, rfl⟩)
    | @as D D' _ h => exact key D D' D _ (Or.inr (Or.inl ⟨h, rfl⟩))
    | @ihx D₁ D₂ D₃ _ h => exact key D₁ D₂ D₃ _ (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
    | @stu S T U h => exact key S T U _ (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))

/-- `I_k ⊆ I_{k+1}`: an increasing family. -/
theorem boundedRelations_mono (R : Type*) [CommRing R] (k : ℕ) :
    boundedRelations R X Y k ≤ boundedRelations R X Y (k + 1) :=
  Submodule.span_mono fun _ ⟨D₁, D₂, D₃, h1, h2, h3, h⟩ =>
    ⟨D₁, D₂, D₃, by omega, by omega, by omega, h⟩

/-- AS is counted in `I_k`: the tadpole (one foot) lies in `I_1`, as `tadpole + tadpole` is an
AS relator at its vertex (an STU-only `I_1` would be `0`). -/
theorem tadpole_mem_boundedRelations_one :
    Finsupp.single tadpoleC (1 : ℚ) ∈ boundedRelations ℚ _ _ 1 := by
  have h : Finsupp.single tadpoleC (1 : ℚ) + Finsupp.single tadpoleC 1 ∈
      boundedRelations ℚ _ _ 1 :=
    Submodule.subset_span ⟨tadpoleC, tadpoleC, tadpoleC, tadpoleC_externalCount.le,
      tadpoleC_externalCount.le, tadpoleC_externalCount.le,
      Or.inr (Or.inl ⟨isAS_tadpole _ _, rfl⟩)⟩
  have := Submodule.smul_mem _ (1 / 2 : ℚ) h
  rwa [← two_smul ℚ, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at this

/-- The fork on the circle: the feet `0` and `1` joined to the legs `0` and `1`. -/
def fork : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Unit :=
  ofInvolution {.foot circ 0, .foot circ 1, .leg () 0, .leg () 1}
    (fun e => if e = .foot circ 0 then .leg () 0 else if e = .leg () 0 then .foot circ 0 else
      if e = .foot circ 1 then .leg () 1 else if e = .leg () 1 then .foot circ 1 else e)
    (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte, Finset.mem_insert,
          reduceCtorEq, Finset.mem_singleton, HalfEdge.leg.injEq, zero_ne_one, and_false, or_false,
          or_true, ne_eq, not_false_eq_true, and_self, HalfEdge.foot.injEq, one_ne_zero, or_self])
    (by intro v k k' h; simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton,
        or_self] at h)

/-- The fork with its feet crossed: foot `0` to leg `1`, foot `1` to leg `0`. -/
def forkCrossed : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Unit :=
  ofInvolution {.foot circ 1, .foot circ 0, .leg () 0, .leg () 1}
    (fun e => if e = .foot circ 1 then .leg () 0 else if e = .leg () 0 then .foot circ 1 else
      if e = .foot circ 0 then .leg () 1 else if e = .leg () 1 then .foot circ 0 else e)
    (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte, Finset.mem_insert,
          reduceCtorEq, Finset.mem_singleton, HalfEdge.leg.injEq, zero_ne_one, and_false, or_false,
          or_true, ne_eq, not_false_eq_true, and_self, HalfEdge.foot.injEq, one_ne_zero, or_self])
    (by intro v k k' h; simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton,
        or_self] at h)

/-- The tripod: vertex `0` with slot `0` at the foot `0`, slot `2` to leg `0`, slot `1` to
leg `1`. -/
def tripod : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Unit :=
  ofInvolution {.inner 0 0, .inner 0 1, .inner 0 2, .foot circ 0, .leg () 0, .leg () 1}
    (fun e => if e = .foot circ 0 then .inner 0 0 else if e = .inner 0 0 then .foot circ 0 else
      if e = .inner 0 2 then .leg () 0 else if e = .leg () 0 then .inner 0 2 else
      if e = .inner 0 1 then .leg () 1 else if e = .leg () 1 then .inner 0 1 else e)
    (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.isValue, reduceCtorEq,
          ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, or_self, or_false, or_true, ne_eq,
          not_false_eq_true, and_self, HalfEdge.inner.injEq, one_ne_zero, and_false, Fin.reduceEq,
          HalfEdge.leg.injEq, zero_ne_one])
    (by
      intro v k k' h
      simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq] at h ⊢
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h | h | h
      all_goals first | simp only [reduceCtorEq] at h | (fin_cases k' <;> simp only [Fin.zero_eta,
          Fin.isValue, and_self, zero_ne_one, and_false, Fin.reduceEq, reduceCtorEq, or_self,
          or_false, Fin.mk_one, one_ne_zero, or_true, Fin.reduceFinMk]))

/-- The tripod, the fork and the crossed fork form an STU triple. -/
theorem isSTU_tripod_fork : IsSTU tripod fork forkCrossed := by
  refine ⟨0, circ, 0, 1, Nat.one_pos, by simp only [tripod, ofInvolution, Fin.isValue,
      Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq, zero_ne_one, and_false,
      Fin.reduceEq, reduceCtorEq, or_self, or_false, ↓reduceIte], ?_, fun e => ?_,
    fun e => ?_⟩
  · intro s h1 h2
    simp only [tripod, ofInvolution, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, HalfEdge.foot.injEq, true_and, or_self, or_false, false_or]; omega
  · simp only [Equiv.swap_apply_def]
    by_cases e1 : e = .foot circ 0
    · subst e1; simp only [forkCrossed, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        ↓reduceIte, HalfEdge.foot.injEq, one_ne_zero, and_false, reduceCtorEq, or_self, or_false,
        fork, zero_ne_one]
    by_cases e2 : e = .foot circ 1
    · subst e2; simp only [forkCrossed, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        HalfEdge.foot.injEq, one_ne_zero, and_false, ↓reduceIte, zero_ne_one, reduceCtorEq,
        or_self, or_false, or_true, fork]
    by_cases e3 : e = .leg () 0
    · subst e3; simp only [forkCrossed, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, ↓reduceIte, HalfEdge.leg.injEq, zero_ne_one, and_false, or_false, or_true,
        fork]
    by_cases e4 : e = .leg () 1
    · subst e4; simp only [forkCrossed, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, ↓reduceIte, HalfEdge.leg.injEq, one_ne_zero, and_false, or_true, fork,
        HalfEdge.foot.injEq]
    simp only [forkCrossed, ofInvolution, Finset.mem_insert, Finset.mem_singleton, e1, ↓reduceIte,
        e2, e3, e4, or_self, fork]
  · by_cases e1 : e = .foot circ 0
    · subst e1; simp only [fork, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        HalfEdge.foot.injEq, zero_ne_one, and_false, reduceCtorEq, or_self, or_false, ↓reduceIte,
        tripod, Fin.isValue, HalfEdge.inner.injEq, one_ne_zero, Fin.reduceEq, or_true]
    by_cases e2 : e = .foot circ 1
    · subst e2; simp only [fork, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        HalfEdge.foot.injEq, one_ne_zero, and_false, reduceCtorEq, or_self, or_false, or_true,
        ↓reduceIte, tripod, Fin.isValue, HalfEdge.inner.injEq, Fin.reduceEq]
    by_cases e3 : e = .leg () 0
    · subst e3; simp only [fork, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, HalfEdge.leg.injEq, zero_ne_one, and_false, or_false, or_true, ↓reduceIte,
        exists_const, tripod, Fin.isValue, HalfEdge.inner.injEq, one_ne_zero, Fin.reduceEq, or_self]
    by_cases e4 : e = .leg () 1
    · subst e4; simp only [fork, ofInvolution, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, HalfEdge.leg.injEq, one_ne_zero, and_false, or_true, ↓reduceIte,
        exists_const, tripod, Fin.isValue, HalfEdge.inner.injEq, Fin.reduceEq, or_self, or_false]
    by_cases e5 : ∃ k, e = .inner 0 k
    · obtain ⟨k, rfl⟩ := e5; simp only [fork, ofInvolution, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, ↓reduceIte, HalfEdge.inner.injEq, true_and,
        exists_eq']
    push_neg at e5
    simp only [fork, ofInvolution, Finset.mem_insert, Finset.mem_singleton, e1, e2, e3, e4, or_self,
        ↓reduceIte, e5, exists_const, tripod, Fin.isValue, HalfEdge.inner.injEq, one_ne_zero,
        and_false, Fin.reduceEq, reduceCtorEq, or_false, or_true]

theorem chord_externalCount : (chord circ).externalCount = 1 + 1 := by
  simp only [externalCount, HalfEdge.isInner, Bool.not_eq_eq_eq_not, Bool.not_true, chord, edge,
      Finset.filter_insert, ↓reduceIte, Finset.filter_singleton, Finset.mem_singleton,
      HalfEdge.foot.injEq, zero_ne_one, and_false, not_false_eq_true, Finset.card_insert_of_notMem,
      Finset.card_singleton, Nat.reduceAdd]

/-- The tadpole vanishes in `B` (AS at its vertex). -/
theorem mk_tadpole_eq_zero :
    (Submodule.Quotient.mk (.single (tadpole (.leg () 0) rfl) 1) :
      JacobiSpace ℚ (.twist 0) Unit) = 0 := by
  have hm : Finsupp.single (tadpole (.leg () 0) rfl) (1 : ℚ) + .single (tadpole (.leg () 0) rfl) 1
      ∈ Submodule.span ℚ {r : JacobiDiagram (.twist 0) Unit →₀ ℚ | Relator ℚ true r} :=
    Submodule.subset_span (Relator.as rfl (isAS_tadpole _ _))
  have h : (Submodule.Quotient.mk (Finsupp.single (tadpole (.leg () 0) rfl) (1 : ℚ) +
      .single (tadpole (.leg () 0) rfl) 1) : JacobiSpace ℚ (.twist 0) Unit) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hm
  rw [Submodule.Quotient.mk_add, ← two_smul ℚ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- There is no way to sew along one leg when there are no legs. -/
theorem higherProduct_one_empty :
    higherProduct ℚ 1 (.single emptyDiagram 1) (.single emptyDiagram 1) = 0 := by
  simp only [higherProduct, sew, legIndices, emptyDiagram, Finsupp.linearCombination_single,
      Finset.preimage_empty, Finset.empty_product, Finset.powerset_empty, Finset.filter_singleton,
      Finset.card_empty, zero_ne_one, Finset.coe_empty, Set.injOn_empty, and_self, and_true,
      ↓reduceIte, Finset.sum_empty, one_smul, smul_zero]

/-- `m_0` of two empty characters is the empty character (the empty sewing). -/
theorem higherProduct_zero_empty :
    higherProduct ℚ 0 (.single emptyDiagram 1) (.single emptyDiagram 1) =
      .single emptyDiagram 1 := by
  have hF : IsSewing emptyDiagram emptyDiagram ∅ emptyDiagram := by
    refine ⟨?_, ?_⟩ <;> simp only [emptyDiagram, Finset.notMem_empty, ne_eq, IsEmpty.forall_iff,
        implies_true, Finset.filter_true, Finset.image_empty, Finset.union_idempotent, id_eq,
        false_and, exists_false, exists_const, or_self]
  simp only [higherProduct, Finsupp.linearCombination_single, one_smul, sew]
  rw [Finset.sum_eq_single ∅]
  · rw [dif_pos ⟨_, hF⟩]
    congr 1
    obtain ⟨h1, -⟩ :=
      (⟨_, hF⟩ : ∃ F, IsSewing emptyDiagram emptyDiagram ∅ F).choose_spec
    apply JacobiDiagram.ext
    · rw [h1]; simp only [Finset.notMem_empty, ne_eq, IsEmpty.forall_iff, implies_true,
        Finset.filter_true, emptyDiagram, Finset.image_empty, Finset.union_idempotent]
    · funext e
      refine ((JacobiDiagram.pair_eq_self _ e).2 ?_).trans rfl
      rw [h1]; simp only [Finset.notMem_empty, ne_eq, IsEmpty.forall_iff, implies_true,
          Finset.filter_true, emptyDiagram, Finset.image_empty, Finset.union_idempotent,
          not_false_eq_true]
  · intro b hb hne
    simp only [Finset.card_eq_zero, legIndices, emptyDiagram, Finset.preimage_empty,
        Finset.product_empty, Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton,
        and_self_left] at hb
    exact absurd hb.1 hne
  · intro h
    exact absurd (by simp only [Finset.card_eq_zero, legIndices, emptyDiagram,
        Finset.preimage_empty, Finset.product_empty, Finset.powerset_empty, Finset.mem_filter,
        Finset.mem_singleton, Finset.coe_empty, Set.injOn_empty, and_self]) h

/-- The edge between the legs `m ≠ n`. -/
def legEdge (m n : ℕ) (h : m ≠ n) : JacobiDiagram (.twist 0) Unit :=
  edge (.leg () m) (.leg () n) (by simpa only [ne_eq, HalfEdge.leg.injEq, true_and] using h) rfl rfl

theorem strut_pair_leg (a : ℕ) (ha : a ≤ 1) : strut.pair (.leg () a) = .leg () (1 - a) := by
  interval_cases a <;> simp only [strut_pair, Equiv.swap_apply_left, tsub_zero,
      Equiv.swap_apply_right, tsub_self]

theorem leg_mem_strut (a : ℕ) (ha : a ≤ 1) : HalfEdge.leg () a ∈ strut.ends := by
  interval_cases a <;> simp only [strut_ends, Finset.mem_insert, Finset.mem_singleton,
      HalfEdge.leg.injEq, zero_ne_one, and_false, or_false, one_ne_zero, or_true]

/-- Sewing the strut to itself along leg `a` of the first and leg `b` of the second copy. -/
theorem isSewing_strut (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    IsSewing strut strut {(a, b)} (legEdge (2 * (1 - a)) (2 * (1 - b) + 1) (by omega)) := by
  refine ⟨?_, fun e he => ?_⟩
  · interval_cases a <;> interval_cases b <;>
      (ext e; simp only [legEdge, edge, tsub_zero, mul_one, Nat.reduceAdd, Finset.mem_insert,
          Finset.mem_singleton, ne_eq, forall_eq, strut_ends, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, or_and_right, and_not_self, false_or, sewName, Bool.toNat_false,
          add_zero, ↓existsAndEq, HalfEdge.leg.injEq, one_ne_zero, and_false, not_false_eq_true,
          and_self, true_and, Bool.toNat_true, tsub_self, mul_zero, zero_add, or_false,
          zero_ne_one]; tauto)
  · simp only [legEdge, edge, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [show (legEdge (2 * (1 - a)) (2 * (1 - b) + 1) (by omega)).pair (.leg () (2 * (1 - a))) =
          .leg () (2 * (1 - b) + 1) from Equiv.swap_apply_left _ _]
      refine .head (b := .leg () (2 * a)) (Or.inl ⟨.leg () (1 - a), leg_mem_strut _ (by omega),
        rfl, by rw [strut_pair_leg _ (by omega), Nat.sub_sub_self ha]; rfl⟩) ?_
      refine .head (b := .leg () (2 * b + 1)) (Or.inr (Or.inr ⟨(a, b),
          by simp only [Finset.mem_singleton],
        Or.inl ⟨rfl, rfl⟩⟩)) ?_
      exact .head (Or.inr (Or.inl ⟨.leg () b, leg_mem_strut _ hb, rfl,
        by rw [strut_pair_leg _ hb]; rfl⟩)) .refl
    · rw [show (legEdge (2 * (1 - a)) (2 * (1 - b) + 1) (by omega)).pair
          (.leg () (2 * (1 - b) + 1)) =
          .leg () (2 * (1 - a)) from Equiv.swap_apply_right _ _]
      refine .head (b := .leg () (2 * b + 1)) (Or.inr (Or.inl ⟨.leg () (1 - b),
        leg_mem_strut _ (by omega), rfl,
        by rw [strut_pair_leg _ (by omega), Nat.sub_sub_self hb]; rfl⟩)) ?_
      refine .head (b := .leg () (2 * a)) (Or.inr (Or.inr ⟨(a, b),
          by simp only [Finset.mem_singleton],
        Or.inr ⟨rfl, rfl⟩⟩)) ?_
      exact .head (Or.inl ⟨.leg () a, leg_mem_strut _ ha, rfl,
        by rw [strut_pair_leg _ ha]; rfl⟩) .refl

theorem choose_sewing_strut (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : ∃ F, IsSewing strut strut {(a, b)} F) :
    h.choose = legEdge (2 * (1 - a)) (2 * (1 - b) + 1) (by omega) :=
  eq_of_ends_two _ _ (h.choose_spec.1.trans (isSewing_strut a b ha hb).1.symm) rfl
    (by simp only [ne_eq, HalfEdge.leg.injEq, true_and]; omega)

/-- `m₁(strut, strut)` on `C`: the four ways of sewing one leg of each copy. -/
theorem higherProduct_one_strut :
    higherProduct ℚ 1 (.single strut 1) (.single strut 1) =
      .single (legEdge 2 3 (by omega)) 1 + .single (legEdge 2 1 (by omega)) 1 +
        .single (legEdge 0 3 (by omega)) 1 + .single strut 1 := by
  have hF : ((strut.legIndices () ×ˢ strut.legIndices ()).powerset.filter
      (fun M : Finset (ℕ × ℕ) => M.card = 1 ∧ Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))
          ∧
        Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))) =
      {{(0, 0)}, {(0, 1)}, {(1, 0)}, {(1, 1)}} := by
    rw [strut_legIndices]
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_one, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hM, ⟨p, rfl⟩, -⟩
      have := hM (Finset.mem_singleton_self p)
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at this
      obtain ⟨p1, p2⟩ := p
      rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> simp only [Finset.singleton_inj,
          Prod.mk.injEq, zero_ne_one, and_false, and_true, and_self, or_self, or_false, one_ne_zero,
          or_true]
    · rintro (rfl | rfl | rfl | rfl) <;> simp only [Finset.subset_iff, Finset.mem_singleton,
        Finset.mem_product, Finset.mem_insert, forall_eq, zero_ne_one, or_false, and_self,
        Finset.singleton_inj, exists_eq', Finset.coe_singleton, Set.injOn_singleton, one_ne_zero,
        or_true]
  simp only [higherProduct, Finsupp.linearCombination_single, one_smul, sew]
  rw [hF, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.singleton_inj, Prod.mk.injEq,
      zero_ne_one, and_false, and_true, Finset.mem_singleton, and_self, or_self,
      not_false_eq_true]), Finset.sum_insert (by simp only [Finset.mem_insert, Finset.singleton_inj,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, Finset.mem_singleton, and_true, or_self,
      not_false_eq_true]), Finset.sum_insert (by simp only [Finset.mem_singleton,
      Finset.singleton_inj, Prod.mk.injEq, zero_ne_one, and_false, not_false_eq_true]),
    Finset.sum_singleton,
    dif_pos ⟨_, isSewing_strut 0 0 (by omega) (by omega)⟩,
    dif_pos ⟨_, isSewing_strut 0 1 (by omega) (by omega)⟩,
    dif_pos ⟨_, isSewing_strut 1 0 (by omega) (by omega)⟩,
    dif_pos ⟨_, isSewing_strut 1 1 (by omega) (by omega)⟩,
    choose_sewing_strut 0 0 (by omega) (by omega), choose_sewing_strut 0 1 (by omega) (by omega),
    choose_sewing_strut 1 0 (by omega) (by omega), choose_sewing_strut 1 1 (by omega) (by omega)]
  rw [add_assoc, add_assoc]
  rfl

/-- Transport along a permutation `σ` that fixes every trivalent slot is the basis vector of the
diagram with half-edges `σ '' D.ends` into which `σ` relabels `D`. -/
theorem transport_perm_eq_single (R : Type*) [CommRing R] (D : JacobiDiagram X Y)
    (σ : Equiv.Perm (HalfEdge X Y)) (hσ : ∀ v k, σ (.inner v k) = .inner v k) :
    ∃ U : JacobiDiagram X Y, IsRelabel σ D U ∧ U.ends = D.ends.map σ.toEmbedding ∧
      transport R σ D = .single U 1 := by
  let U : JacobiDiagram X Y :=
    { ends := D.ends.map σ.toEmbedding
      pair := fun e => σ (D.pair (σ.symm e))
      pair_pair := fun e => by
        simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
      pair_eq_self := fun e => by
        rw [Finset.mem_map_equiv, ← D.pair_eq_self, ← Equiv.eq_symm_apply]
      inner_mem := fun v k k' h => by
        rw [Finset.mem_map_equiv] at h ⊢
        rw [(Equiv.symm_apply_eq σ).2 (hσ v k).symm] at h
        rw [(Equiv.symm_apply_eq σ).2 (hσ v k').symm]
        exact D.inner_mem v k k' h }
  refine ⟨U, fun e => ?_, rfl, transport_eq R _ _ _ σ.injective.injOn (fun e => ?_)
    (fun e _ => ?_)⟩
  · show σ (D.pair (σ.symm (σ e))) = σ (D.pair e)
    rw [Equiv.symm_apply_apply]
  · show e ∈ D.ends.map σ.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    exact ⟨fun h => ⟨_, h, σ.apply_symm_apply e⟩,
      fun ⟨a, ha, hae⟩ => by rw [← hae, Equiv.symm_apply_apply]; exact ha⟩
  · show σ (D.pair (σ.symm (σ e))) = σ (D.pair e)
    rw [Equiv.symm_apply_apply]

/-- The branch of `ofPairing` that returns `0`: one end alone cannot be paired, whatever the
pairing function, so no diagram is described. -/
theorem ofPairing_singleton_eq_zero (R : Type*) [CommRing R] (a : HalfEdge X Y)
    (p : HalfEdge X Y → HalfEdge X Y) : ofPairing R {a} p = 0 := by
  unfold ofPairing
  rw [dif_neg]
  rintro ⟨D, hE, -⟩
  have ha : a ∈ D.ends := by rw [hE]; exact Finset.mem_singleton_self a
  have hpa : D.pair a = a := by
    have := pair_mem D ha
    rwa [hE, Finset.mem_singleton] at this
  exact (D.pair_eq_self a).1 hpa ha

/-- The branch of `ofPairing` that returns `0`: the identity pairs no end with another, so on a
nonempty set of ends it describes no diagram. -/
theorem ofPairing_id_eq_zero (R : Type*) [CommRing R] (E : Finset (HalfEdge X Y))
    (hE : E.Nonempty) : ofPairing R E id = 0 := by
  unfold ofPairing
  rw [dif_neg]
  rintro ⟨D, rfl, hp⟩
  obtain ⟨e, he⟩ := hE
  exact (D.pair_eq_self e).1 (hp e he) he

/-- `ofPairing` reads the pairing function on the given ends only. -/
theorem ofPairing_congr (R : Type*) [CommRing R] (E : Finset (HalfEdge X Y))
    {p p' : HalfEdge X Y → HalfEdge X Y} (h : ∀ e ∈ E, p e = p' e) :
    ofPairing R E p = ofPairing R E p' := by
  unfold ofPairing
  have hiff : (∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e) ↔
      ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p' e :=
    exists_congr fun D => and_congr_right fun _ => forall₂_congr fun e he => by rw [h e he]
  by_cases hD : ∃ D : JacobiDiagram X Y, D.ends = E ∧ ∀ e ∈ E, D.pair e = p e
  · obtain ⟨D, hE, hp⟩ := hD
    exact (ofPairing_eq R E p D hE hp).trans
      (ofPairing_eq R E p' D hE fun e he => (hp e he).trans (h e he)).symm
  · rw [dif_neg hD, dif_neg (hiff.not.1 hD)]

/-- A diagram is given back by a pairing function that differs from its own pairing away from its
ends: here the empty diagram, from a function that moves two legs. -/
theorem exists_ofPairing_eq_single_of_ne :
    ∃ (D : JacobiDiagram (.twist 0) Unit) (p : HalfEdge (.twist 0) Unit → HalfEdge (.twist 0) Unit),
      p ≠ D.pair ∧ ofPairing ℚ D.ends p = .single D 1 := by
  refine ⟨emptyDiagram, Equiv.swap (.leg () 0) (.leg () 1), fun h => ?_,
    ofPairing_eq ℚ _ _ emptyDiagram rfl fun e he => absurd he (Finset.notMem_empty e)⟩
  have := congrFun h (.leg () 0)
  simp [emptyDiagram] at this

/-- Transport along the identity gives the diagram back. -/
theorem transport_id (R : Type*) [CommRing R] (D : JacobiDiagram X Y) :
    transport R id D = .single D 1 :=
  transport_eq R id D D (Set.injOn_id _) (fun e => by simp) fun _ _ => rfl

/-- Transport keeps the edges of a diagram: along the identity a nonempty diagram (the strut)
comes back with coefficient `1`, not as `0`. -/
theorem exists_transport_id_eq_single :
    ∃ D : JacobiDiagram (.twist 0) Unit, D.ends.Nonempty ∧ transport ℚ id D = .single D 1 :=
  ⟨strut, ⟨.leg () 0, by simp [strut_ends]⟩, transport_id ℚ strut⟩

/-- Transport along a function that is not injective on the ends is `0` in the simplest case:
both legs of the strut sent to one leg leave a single end, which no diagram has. -/
theorem transport_const_strut :
    transport ℚ (fun _ => (.leg () 0 : HalfEdge (.twist 0) Unit)) strut = 0 := by
  unfold transport
  convert ofPairing_singleton_eq_zero ℚ (.leg () 0 : HalfEdge (.twist 0) Unit) _ using 2
  ext e
  simp [strut_ends, eq_comm]

/-- The strut joining a leg labelled `true` (index `0`) to a leg labelled `false` (index `5`). -/
def mixedStrut : JacobiDiagram (.twist 0) Bool :=
  edge (.leg true 0) (.leg false 5) (by simp) rfl rfl

/-- `legIndices` depends on the label: the mixed strut has the leg `0` with label `true` and the
leg `5` with label `false`, and nothing else. -/
theorem mixedStrut_legIndices :
    mixedStrut.legIndices true = {0} ∧ mixedStrut.legIndices false = {5} := by
  constructor <;> ext n <;> simp [legIndices, mixedStrut, edge]

/-- The legs with one label are not the legs with another. -/
theorem exists_legIndices_ne :
    ∃ D : JacobiDiagram (.twist 0) Bool, D.legIndices true ≠ D.legIndices false :=
  ⟨mixedStrut, by
    rw [mixedStrut_legIndices.1, mixedStrut_legIndices.2]
    decide⟩

end JacobiDiagram.SymmetrizationSanity
