import Canon.Other.Proofs.DiagramAlgebra.PlanarMatching
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Crossingless tangles in a strip and their components

A compact subset of a strip of the plane realises a planar matching with some circles when it is
the disjoint union of compact connected pieces, one through the two ends of each arc and one for
each circle. Stacking two such sets realises the stacked matching, the new circles being the
closed loops of the stack.
-/

noncomputable section

open Set Function Sum
open scoped Topology

namespace Canon.Skein

open PlanarMatching

variable {m n k : ℕ}

/-- The ends of a tangle in the strip between the levels `a` and `b`, at the positions `x` below
and `y` above. -/
def stripEnd (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) : Fin m ⊕ Fin n → ℝ × ℝ :=
  Sum.elim (fun i => (x i, a)) fun j => (y j, b)

/-- The set consists of compact connected pieces in the strip between the levels `a` and `b`, one
for each arc of the matching and `c` others, pairwise disjoint, the piece of an arc meeting the
sides exactly in the ends of the arc and the others not at all. -/
structure IsPlanarTangle (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) (T : Set (ℝ × ℝ))
    (D : PlanarMatching m n) (c : ℕ) : Prop where
  exists_pieces : ∃ (K : Fin m ⊕ Fin n → Set (ℝ × ℝ)) (O : Fin c → Set (ℝ × ℝ)),
    T = (⋃ z, K z) ∪ ⋃ i, O i ∧
    (∀ z, IsCompact (K z) ∧ IsConnected (K z) ∧ stripEnd x y a b z ∈ K z ∧
      K (D.partner z) = K z ∧ ∀ p ∈ K z, p.2 ∈ Icc a b ∧ (p.2 = a ∨ p.2 = b →
        p = stripEnd x y a b z ∨ p = stripEnd x y a b (D.partner z))) ∧
    (∀ i, IsCompact (O i) ∧ IsConnected (O i) ∧ ∀ p ∈ O i, p.2 ∈ Ioo a b) ∧
    (∀ z w, w ≠ z → w ≠ D.partner z → Disjoint (K z) (K w)) ∧
    (∀ z i, Disjoint (K z) (O i)) ∧ Pairwise fun i j => Disjoint (O i) (O j)

variable {D₁ : PlanarMatching n m} {D₂ : PlanarMatching m k}

/-- The empty set realises the matching of no points. -/
theorem isPlanarTangle_empty (x y : Fin 0 → ℝ) (a b : ℝ) (D : PlanarMatching 0 0) :
    IsPlanarTangle x y a b ∅ D 0 :=
  ⟨⟨fun z => (z.elim Fin.elim0 Fin.elim0 : Empty).elim, fun i => i.elim0, by simp,
    fun z => (z.elim Fin.elim0 Fin.elim0 : Empty).elim, fun i => i.elim0,
    fun z => (z.elim Fin.elim0 Fin.elim0 : Empty).elim,
    fun z => (z.elim Fin.elim0 Fin.elim0 : Empty).elim, fun i => i.elim0⟩⟩

/-- A map that is continuous and injective on a tangle and carries it into a strip, with ends to
ends and no other points to the sides, carries it to a tangle of the same matching. -/
theorem IsPlanarTangle.imageOn {x x' : Fin m → ℝ} {y y' : Fin n → ℝ} {a b a' b' : ℝ}
    {T : Set (ℝ × ℝ)} {D : PlanarMatching m n} {c : ℕ} (h : IsPlanarTangle x y a b T D c)
    {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f T) (hinj : InjOn f T)
    (hlow : ∀ i, f (x i, a) = (x' i, a')) (hup : ∀ j, f (y j, b) = (y' j, b'))
    (hstrip : ∀ p ∈ T,
      (f p).2 ∈ Icc a' b' ∧ ((f p).2 = a' → p.2 = a) ∧ ((f p).2 = b' → p.2 = b)) :
    IsPlanarTangle x' y' a' b' (f '' T) D c := by
  obtain ⟨K, O, hT, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  have hKT : ∀ z, K z ⊆ T := fun z => hT ▸ (subset_iUnion K z).trans subset_union_left
  have hOT : ∀ i, O i ⊆ T := fun i => hT ▸ (subset_iUnion O i).trans subset_union_right
  have hdis : ∀ {u v : Set (ℝ × ℝ)}, u ⊆ T → v ⊆ T → Disjoint u v → Disjoint (f '' u) (f '' v) :=
    fun {u v} hu hv huv => Set.disjoint_left.2 fun w ⟨p, hp, e⟩ ⟨q, hq, e'⟩ =>
      huv.notMem_of_mem_left hp (hinj (hu hp) (hv hq) (e.trans e'.symm) ▸ hq)
  have hend : ∀ z, f (stripEnd x y a b z) = stripEnd x' y' a' b' z := by
    rintro (i | j)
    exacts [hlow i, hup j]
  refine ⟨⟨fun z => f '' K z, fun i => f '' O i, ?_, fun z => ?_, fun i => ?_,
    fun z w h₁ h₂ => hdis (hKT z) (hKT w) (hKK z w h₁ h₂),
    fun z i => hdis (hKT z) (hOT i) (hKO z i),
    fun i j hij => hdis (hOT i) (hOT j) (hOO hij)⟩⟩
  · rw [hT, image_union, image_iUnion, image_iUnion]
  · obtain ⟨hc, hcon, he, hp, hside⟩ := hK z
    refine ⟨hc.image_of_continuousOn (hf.mono (hKT z)), hcon.image f (hf.mono (hKT z)),
        ⟨_, he, hend z⟩, congrArg (f '' ·) hp, ?_⟩
    rintro _ ⟨p, hpK, rfl⟩
    obtain ⟨hI, hs⟩ := hside p hpK
    obtain ⟨hI', ha, hb⟩ := hstrip p (hKT z hpK)
    refine ⟨hI', fun h => ?_⟩
    rcases hs (h.imp ha hb) with e | e <;> rw [e, hend]
    exacts [.inl rfl, .inr rfl]
  · refine ⟨(hO i).1.image_of_continuousOn (hf.mono (hOT i)),
      (hO i).2.1.image f (hf.mono (hOT i)), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp' := (hO i).2.2 p hp
    obtain ⟨⟨h₁, h₂⟩, ha, hb⟩ := hstrip p (hOT i hp)
    exact ⟨lt_of_le_of_ne h₁ fun e => hp'.1.ne' (ha e.symm),
      lt_of_le_of_ne h₂ fun e => hp'.2.ne (hb e)⟩

/-- An injective continuous map of the plane that carries a strip into a strip, sides to sides and
ends to ends, carries a tangle to one of the same matching. -/
theorem IsPlanarTangle.image {x x' : Fin m → ℝ} {y y' : Fin n → ℝ} {a b a' b' : ℝ}
    {T : Set (ℝ × ℝ)} {D : PlanarMatching m n} {c : ℕ} (h : IsPlanarTangle x y a b T D c)
    {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) (hinj : Injective f)
    (hlow : ∀ i, f (x i, a) = (x' i, a')) (hup : ∀ j, f (y j, b) = (y' j, b'))
    (hstrip : ∀ p, p.2 ∈ Icc a b →
      (f p).2 ∈ Icc a' b' ∧ ((f p).2 = a' → p.2 = a) ∧ ((f p).2 = b' → p.2 = b)) :
    IsPlanarTangle x' y' a' b' (f '' T) D c := by
  refine h.imageOn hf.continuousOn hinj.injOn hlow hup fun p hp => hstrip p ?_
  obtain ⟨K, O, rfl, hK, hO, -⟩ := h.exists_pieces
  rcases hp with hp | hp <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
  exacts [((hK z).2.2.2.2 p hz).1, Ioo_subset_Icc_self ((hO z).2.2 p hz)]

/-- The points of the lower tangle among those of the three lines. -/
private def lowerPoint : Fin n ⊕ Fin m → Fin n ⊕ (Fin m ⊕ Fin k) := Sum.map id inl

private lemma lowerStep_lowerPoint (z : Fin n ⊕ Fin m) :
    D₁.lowerStep (lowerPoint (k := k) z) = lowerPoint (D₁.partner z) := by
  rcases z with i | j <;> rfl

private lemma stack_lower (D₂ : PlanarMatching m k) (z : Fin n ⊕ Fin m) :
    (stackSetoid D₁ D₂).r (lowerPoint z) (lowerPoint (D₁.partner z)) :=
  .rel _ _ (.inl (lowerStep_lowerPoint z))

private lemma stack_upper (D₁ : PlanarMatching n m) (z : Fin m ⊕ Fin k) :
    (stackSetoid D₁ D₂).r (inr z) (inr (D₂.partner z)) :=
  .rel _ _ (.inr rfl)

/-- Stacking two tangles realises the stacked matching with the loops of the stack added to the
circles. -/
theorem IsPlanarTangle.stack {x : Fin n → ℝ} {y : Fin m → ℝ} {z : Fin k → ℝ} {a b e : ℝ}
    {T₁ T₂ : Set (ℝ × ℝ)} {c₁ c₂ : ℕ} (hab : a < b) (hbe : b < e) (hy : Injective y)
    (h₁ : IsPlanarTangle x y a b T₁ D₁ c₁) (h₂ : IsPlanarTangle y z b e T₂ D₂ c₂) :
    IsPlanarTangle x z a e (T₁ ∪ T₂) (D₁.comp D₂) (c₁ + c₂ + loopCount D₁ D₂) := by
  classical
  obtain ⟨K, O, hT₁, hK, hO, hKK, hKO, hOO⟩ := h₁.exists_pieces
  obtain ⟨K', O', hT₂, hK', hO', hKK', hKO', hOO'⟩ := h₂.exists_pieces
  let r := (stackSetoid D₁ D₂).r
  have hr : Equivalence r := (stackSetoid D₁ D₂).iseqv
  let P : Fin n ⊕ (Fin m ⊕ Fin k) → Set (ℝ × ℝ) :=
    Sum.elim (fun i => K (inl i))
      (Sum.elim (fun j => K (inr j) ∪ K' (inl j)) fun l => K' (inr l))
  have hPK : ∀ u, K u ⊆ P (lowerPoint u) := by
    rintro (i | j)
    exacts [subset_rfl, subset_union_left]
  have hPK' : ∀ u, K' u ⊆ P (inr u) := by
    rintro (j | l)
    exacts [subset_union_right, subset_rfl]
  have hPw : ∀ w, ∀ p ∈ P w,
      (∃ u, p ∈ K u ∧ r w (lowerPoint u)) ∨ ∃ u, p ∈ K' u ∧ r w (inr u) := by
    rintro (i | j | l) p hp
    · exact .inl ⟨inl i, hp, hr.refl _⟩
    · exact hp.elim (fun h => .inl ⟨inr j, h, hr.refl _⟩) fun h => .inr ⟨inl j, h, hr.refl _⟩
    · exact .inr ⟨inr l, hp, hr.refl _⟩
  have hPconn : ∀ w, IsConnected (P w) ∧ IsCompact (P w) := by
    rintro (i | j | l)
    · exact ⟨(hK _).2.1, (hK _).1⟩
    · exact ⟨(hK _).2.1.union ⟨_, (hK (inr j)).2.2.1, (hK' (inl j)).2.2.1⟩ (hK' _).2.1,
        (hK _).1.union (hK' _).1⟩
    · exact ⟨(hK' _).2.1, (hK' _).1⟩
  have hstep : ∀ w w', D₁.lowerStep w = w' ∨ D₂.upperStep w = w' → (P w ∩ P w').Nonempty := by
    intro w w' h
    rcases h with rfl | rfl
    · have key : ∀ u, (P (lowerPoint u) ∩ P (D₁.lowerStep (lowerPoint u))).Nonempty := fun u => by
        rw [lowerStep_lowerPoint]
        exact ⟨_, hPK u (hK u).2.2.1, hPK _ ((hK u).2.2.2.1.symm ▸ (hK u).2.2.1)⟩
      rcases w with i | j | l
      exacts [key (inl i), key (inr j), ⟨(hPconn (inr (inr l))).1.nonempty.choose,
        (hPconn (inr (inr l))).1.nonempty.choose_spec,
        (hPconn (inr (inr l))).1.nonempty.choose_spec⟩]
    · have key : ∀ u, (P (inr u) ∩ P (inr (D₂.partner u))).Nonempty := fun u =>
        ⟨_, hPK' u (hK' u).2.2.1, hPK' _ ((hK' u).2.2.2.1.symm ▸ (hK' u).2.2.1)⟩
      rcases w with i | u
      exacts [⟨_, (hK (inl i)).2.2.1, (hK (inl i)).2.2.1⟩, key u]
  have hmeet : ∀ w w', (P w ∩ P w').Nonempty → r w w' := by
    have mixed : ∀ u u', (K u ∩ K' u').Nonempty → r (lowerPoint u) (inr u') := by
      rintro u u' ⟨p, hp, hp'⟩
      have hpb : p.2 = b := le_antisymm ((hK u).2.2.2.2 p hp).1.2 ((hK' u').2.2.2.2 p hp').1.1
      obtain ⟨v, hv, ev⟩ : ∃ v, r (lowerPoint u) (lowerPoint v) ∧ p = stripEnd x y a b v :=
        ((hK u).2.2.2.2 p hp).2 (.inr hpb) |>.elim (fun e => ⟨u, hr.refl _, e⟩)
          fun e => ⟨_, stack_lower D₂ u, e⟩
      obtain ⟨v', hv', ev'⟩ : ∃ v', r (inr u') (inr v') ∧ p = stripEnd y z b e v' :=
        ((hK' u').2.2.2.2 p hp').2 (.inl hpb) |>.elim (fun e => ⟨u', hr.refl _, e⟩)
          fun e => ⟨_, stack_upper D₁ u', e⟩
      rcases v with i | j
      · exact absurd (show a = b by simpa [ev, stripEnd] using hpb) hab.ne
      rcases v' with j' | l
      · have : j = j' := hy (by simpa [stripEnd] using congrArg Prod.fst (ev.symm.trans ev'))
        subst this
        exact hr.trans hv (hr.symm hv')
      · exact absurd (show e = b by simpa [ev', stripEnd] using hpb) hbe.ne'
    rintro w w' ⟨p, hp, hp'⟩
    rcases hPw w p hp with ⟨u, hu, hwu⟩ | ⟨u, hu, hwu⟩ <;>
      rcases hPw w' p hp' with ⟨u', hu', hwu'⟩ | ⟨u', hu', hwu'⟩
    · refine hr.trans hwu (hr.trans ?_ (hr.symm hwu'))
      by_contra hne
      exact (hKK u u' (fun h => hne (h ▸ hr.refl _))
        fun h => hne (h ▸ stack_lower D₂ u)).notMem_of_mem_left hu hu'
    · exact hr.trans hwu (hr.trans (mixed u u' ⟨p, hu, hu'⟩) (hr.symm hwu'))
    · exact hr.trans hwu (hr.trans (hr.symm (mixed u' u ⟨p, hu', hu⟩)) (hr.symm hwu'))
    · refine hr.trans hwu (hr.trans ?_ (hr.symm hwu'))
      by_contra hne
      exact (hKK' u u' (fun h => hne (h ▸ hr.refl _))
        fun h => hne (h ▸ stack_upper D₁ u)).notMem_of_mem_left hu hu'
  -- the pieces through the three lines
  let Q : Quotient (stackSetoid D₁ D₂) → Set (ℝ × ℝ) := fun q =>
    ⋃ w ∈ {w | Quotient.mk _ w = q}, P w
  have hQ : ∀ q, IsCompact (Q q) ∧ IsConnected (Q q) := fun q => by
    refine ⟨(toFinite _).isCompact_biUnion fun w _ => (hPconn w).2, ?_⟩
    refine IsConnected.biUnion_of_reflTransGen ⟨q.out, q.out_eq⟩ (fun w _ => (hPconn w).1)
      fun w hw w' hw' => ?_
    have aux : ∀ u v, r u v → Quotient.mk (stackSetoid D₁ D₂) u = q →
        Relation.ReflTransGen (fun i j => (P i ∩ P j).Nonempty ∧
          i ∈ {w | Quotient.mk _ w = q}) u v ∧
        Relation.ReflTransGen (fun i j => (P i ∩ P j).Nonempty ∧
          i ∈ {w | Quotient.mk _ w = q}) v u := by
      intro u v huv
      induction huv with
      | refl => exact fun _ => ⟨.refl, .refl⟩
      | rel u v h =>
        exact fun hu => ⟨.single ⟨hstep u v h, hu⟩, .single ⟨inter_comm (P u) (P v) ▸ hstep u v h,
          (Quotient.sound (hmeet u v (hstep u v h))).symm.trans hu⟩⟩
      | symm u v h ih => exact fun hv => (ih ((Quotient.sound h).trans hv)).symm
      | trans u v w huv _ ih₁ ih₂ =>
        intro hu
        obtain ⟨h₁, h₁'⟩ := ih₁ hu
        obtain ⟨h₂, h₂'⟩ := ih₂ ((Quotient.sound huv).symm.trans hu)
        exact ⟨h₁.trans h₂, h₂'.trans h₁'⟩
    exact (aux w w' (Quotient.exact (hw.trans hw'.symm)) hw).1
  have hQdisj : ∀ q q', q ≠ q' → Disjoint (Q q) (Q q') := fun q q' hne => by
    refine disjoint_left.2 fun p hp hp' => hne ?_
    simp only [Q, mem_iUnion, mem_ofPred_eq] at hp hp'
    obtain ⟨w, rfl, hw⟩ := hp
    obtain ⟨w', rfl, hw'⟩ := hp'
    exact Quotient.sound (hmeet w w' ⟨p, hw, hw'⟩)
  have hQside : ∀ q, ∀ p ∈ Q q, p.2 ∈ Icc a e ∧ (p.2 = a ∨ p.2 = e →
      ∃ u, Quotient.mk _ (outer u) = q ∧ p = stripEnd x z a e u) := by
    intro q p hp
    simp only [Q, mem_iUnion, mem_ofPred_eq] at hp
    obtain ⟨w, rfl, hw⟩ := hp
    rcases hPw w p hw with ⟨u, hu, hwu⟩ | ⟨u, hu, hwu⟩
    · obtain ⟨hI, hend⟩ := (hK u).2.2.2.2 p hu
      refine ⟨⟨hI.1, hI.2.trans hbe.le⟩, fun h => ?_⟩
      have ha : p.2 = a := h.resolve_right (by linarith [hI.2])
      obtain ⟨v, hv, ev⟩ : ∃ v, r (lowerPoint u) (lowerPoint v) ∧ p = stripEnd x y a b v :=
        (hend (.inl ha)).elim (fun e => ⟨u, hr.refl _, e⟩) fun e => ⟨_, stack_lower D₂ u, e⟩
      rcases v with i | j
      · exact ⟨inl i, Quotient.sound (hr.symm (hr.trans hwu hv)), ev⟩
      · exact absurd (show b = a by simpa [ev, stripEnd] using ha) hab.ne'
    · obtain ⟨hI, hend⟩ := (hK' u).2.2.2.2 p hu
      refine ⟨⟨hab.le.trans hI.1, hI.2⟩, fun h => ?_⟩
      have he : p.2 = e := h.resolve_left (by linarith [hI.1])
      obtain ⟨v, hv, ev⟩ : ∃ v, r (inr u) (inr v) ∧ p = stripEnd y z b e v :=
        (hend (.inr he)).elim (fun e => ⟨u, hr.refl _, e⟩) fun e => ⟨_, stack_upper D₁ u, e⟩
      rcases v with j | l
      · exact absurd (show b = e by simpa [ev, stripEnd] using he) hbe.ne
      · exact ⟨inr l, Quotient.sound (hr.symm (hr.trans hwu hv)), ev⟩
  -- all pieces
  let S := {q : Quotient (stackSetoid D₁ D₂) //
    ∀ u : Fin n ⊕ Fin k, Quotient.mk (stackSetoid D₁ D₂) (outer u) ≠ q}
  let f : Fin (c₁ + c₂ + loopCount D₁ D₂) ≃ (Fin c₁ ⊕ Fin c₂) ⊕ S :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm
      ((Finite.equivFin S).symm : Fin (Nat.card S) ≃ S))
  let N : (Fin c₁ ⊕ Fin c₂) ⊕ S → Set (ℝ × ℝ) := Sum.elim (Sum.elim O O') fun q => Q q.1
  have hOK : ∀ i q, Disjoint (O i) (Q q) := fun i q => by
    refine disjoint_left.2 fun p hi hq => ?_
    simp only [Q, mem_iUnion, mem_ofPred_eq] at hq
    obtain ⟨w, -, hw⟩ := hq
    rcases hPw w p hw with ⟨u, hu, -⟩ | ⟨u, hu, -⟩
    · exact (hKO u i).notMem_of_mem_left hu hi
    · linarith [((hO i).2.2 p hi).2, ((hK' u).2.2.2.2 p hu).1.1]
  have hOK' : ∀ i q, Disjoint (O' i) (Q q) := fun i q => by
    refine disjoint_left.2 fun p hi hq => ?_
    simp only [Q, mem_iUnion, mem_ofPred_eq] at hq
    obtain ⟨w, -, hw⟩ := hq
    rcases hPw w p hw with ⟨u, hu, -⟩ | ⟨u, hu, -⟩
    · linarith [((hO' i).2.2 p hi).1, ((hK u).2.2.2.2 p hu).1.2]
    · exact (hKO' u i).notMem_of_mem_left hu hi
  refine ⟨⟨fun u => Q (Quotient.mk _ (outer u)), fun i => N (f i), ?_, fun u => ?_, fun i => ?_,
    fun u v hvu hvp => hQdisj _ _ fun h => ?_, fun u i => ?_, fun i j hij => ?_⟩⟩
  · rw [hT₁, hT₂]
    refine subset_antisymm ?_ ?_
    · have hin : ∀ w, P w ⊆ (⋃ u, Q (Quotient.mk _ (outer u))) ∪ ⋃ i, N (f i) := fun w => by
        by_cases h : ∃ u, Quotient.mk (stackSetoid D₁ D₂) (outer u) = Quotient.mk _ w
        · obtain ⟨u, hu⟩ := h
          exact fun p hp => .inl (mem_iUnion.2 ⟨u, mem_biUnion hu.symm hp⟩)
        · refine fun p hp => .inr (mem_iUnion.2 ⟨f.symm (inr ⟨_, not_exists.1 h⟩), ?_⟩)
          simp only [Equiv.apply_symm_apply, N, Sum.elim_inr]
          exact mem_biUnion (show Quotient.mk _ w = Quotient.mk _ w from rfl) hp
      rintro p ((hp | hp) | (hp | hp)) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      · exact hin _ (hPK i hi)
      · exact .inr (mem_iUnion.2 ⟨f.symm (inl (inl i)), by simpa [N] using hi⟩)
      · exact hin _ (hPK' i hi)
      · exact .inr (mem_iUnion.2 ⟨f.symm (inl (inr i)), by simpa [N] using hi⟩)
    · have hQin : ∀ q, Q q ⊆ ((⋃ u, K u) ∪ ⋃ i, O i) ∪ ((⋃ u, K' u) ∪ ⋃ i, O' i) := fun q p hp => by
        simp only [Q, mem_iUnion, mem_ofPred_eq] at hp
        obtain ⟨w, -, hw⟩ := hp
        rcases hPw w p hw with ⟨u, hu, -⟩ | ⟨u, hu, -⟩
        exacts [.inl (.inl (mem_iUnion.2 ⟨u, hu⟩)), .inr (.inl (mem_iUnion.2 ⟨u, hu⟩))]
      refine union_subset (iUnion_subset fun u => hQin _) (iUnion_subset fun i => ?_)
      rcases f i with (i' | i') | q
      exacts [fun p hp => .inl (.inr (mem_iUnion.2 ⟨i', hp⟩)),
        fun p hp => .inr (.inr (mem_iUnion.2 ⟨i', hp⟩)), hQin _]
  · refine ⟨(hQ _).1, (hQ _).2, ?_, congrArg Q (Quotient.sound ?_), fun p hp => ?_⟩
    · rcases u with i | l
      exacts [mem_biUnion (show Quotient.mk _ (outer (inl i)) = _ from rfl) (hK (inl i)).2.2.1,
        mem_biUnion (show Quotient.mk _ (outer (inr l)) = _ from rfl) (hK' (inr l)).2.2.1]
    · exact hr.symm (stackPartner_spec D₁ D₂ u).2
    · obtain ⟨hI, hend⟩ := hQside _ p hp
      refine ⟨hI, fun h => ?_⟩
      obtain ⟨v, hv, hpv⟩ := hend h
      by_cases hvu : v = u
      · exact .inl (hvu ▸ hpv)
      · refine .inr ?_
        rw [show (D₁.comp D₂).partner u = v from (stackPartner_eq_iff D₁ D₂).2
          ⟨hvu, Quotient.exact hv.symm⟩]
        exact hpv
  · show IsCompact (N (f i)) ∧ IsConnected (N (f i)) ∧ ∀ p ∈ N (f i), p.2 ∈ Ioo a e
    rcases f i with (i' | i') | q
    · exact ⟨(hO i').1, (hO i').2.1, fun p hp =>
        ⟨((hO i').2.2 p hp).1, ((hO i').2.2 p hp).2.trans hbe⟩⟩
    · exact ⟨(hO' i').1, (hO' i').2.1, fun p hp =>
        ⟨hab.trans ((hO' i').2.2 p hp).1, ((hO' i').2.2 p hp).2⟩⟩
    · refine ⟨(hQ _).1, (hQ _).2, fun p hp => ?_⟩
      obtain ⟨hI, hend⟩ := hQside _ p hp
      have hne : ¬(p.2 = a ∨ p.2 = e) := fun h => by
        obtain ⟨v, hv, -⟩ := hend h
        exact q.2 v hv
      push Not at hne
      exact ⟨lt_of_le_of_ne hI.1 hne.1.symm, lt_of_le_of_ne hI.2 hne.2⟩
  · exact hvp ((stackPartner_eq_iff D₁ D₂).2 ⟨hvu, Quotient.exact h⟩).symm
  · show Disjoint _ (N (f i))
    rcases f i with (i' | i') | q
    exacts [(hOK i' _).symm, (hOK' i' _).symm, hQdisj _ _ (q.2 u)]
  · have hne := f.injective.ne hij
    show Disjoint (N (f i)) (N (f j))
    obtain ⟨u, hi⟩ : ∃ u, f i = u := ⟨_, rfl⟩
    obtain ⟨v, hj⟩ : ∃ v, f j = v := ⟨_, rfl⟩
    rw [hi, hj]
    rcases u with (i' | i') | q <;> rcases v with (j' | j') | q'
    · exact hOO fun h => hne (by rw [hi, hj, h])
    · exact disjoint_left.2 fun p hp hp' =>
          by linarith [((hO i').2.2 p hp).2, ((hO' j').2.2 p hp').1]
    · exact hOK _ _
    · exact disjoint_left.2 fun p hp hp' =>
          by linarith [((hO' i').2.2 p hp).1, ((hO j').2.2 p hp').2]
    · exact hOO' fun h => hne (by rw [hi, hj, h])
    · exact hOK' _ _
    · exact (hOK _ _).symm
    · exact (hOK' _ _).symm
    · exact hQdisj _ _ fun h => hne (by rw [hi, hj, Subtype.ext h])

end Canon.Skein

end
