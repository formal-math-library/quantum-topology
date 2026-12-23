import Canon.Other.Proofs.Lemmas.Skein.StatedSign.Pairing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyFinite

/-!
# Sets cut into pieces with marked ends

A set is the disjoint union of finitely many closed connected pieces, some carrying two marked
points and some none. With ranks and signs at the marked points it gets the value of the pairing
times `-2` to the number of pieces without marks. This value does not depend on the pieces, and
adding a connected set between two marked points contracts it.
-/

noncomputable section

open Set Function

namespace Canon.Skein.StatedSign

variable {M : Type*} [TopologicalSpace M]

/-- A closed connected set inside a finite disjoint union of closed sets lies in one of them. -/
lemma exists_subset_of_iUnion {ι : Type*} [Finite ι] {C : ι → Set M} (hC : ∀ i, IsClosed (C i))
    (hd : Pairwise (Disjoint on C)) {S : Set M} (hS : IsPreconnected S) (hne : S.Nonempty)
    (hsub : S ⊆ ⋃ i, C i) : ∃ i, S ⊆ C i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, (isPreconnected_iff_subset_of_disjoint_closed.1 hS (C i) (⋃ j : {j // j ≠ i}, C j)
    (hC i) (isClosed_iUnion_of_finite fun j => hC j) (fun y hy => ?_) ?_).resolve_right
      fun h => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    rcases eq_or_ne j i with rfl | h
    · exact .inl hj
    · exact .inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
  · refine eq_empty_of_forall_notMem fun y ⟨_, hy, hy'⟩ => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    exact Set.disjoint_left.1 (hd j.2.symm) hy hj
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
    exact Set.disjoint_left.1 (hd j.2.symm) hi hj

/-- A set cut into closed connected pieces, the arcs with two marked points each. -/
structure Pieces (X : Set M) where
  /-- The pieces without marked points. -/
  Loop : Type
  /-- The pieces with two marked points. -/
  Arc : Type
  finLoop : Finite Loop
  finArc : Finite Arc
  /-- The set of a piece. -/
  piece : Loop ⊕ Arc → Set M
  /-- The marked points. -/
  endAt : Arc × Bool → M
  isClosed : ∀ c, IsClosed (piece c)
  isPreconnected : ∀ c, IsPreconnected (piece c)
  nonempty : ∀ c, (piece c).Nonempty
  disjoint : Pairwise (Disjoint on piece)
  iUnion_piece : ⋃ c, piece c = X
  endAt_mem : ∀ p, endAt p ∈ piece (.inr p.1)
  endAt_injective : Injective endAt

instance {X : Set M} (P : Pieces X) : Finite P.Loop := P.finLoop

instance {X : Set M} (P : Pieces X) : Finite P.Arc := P.finArc

namespace Pieces

variable {R : Type*} [CommRing R] {X K S : Set M}

/-- The value of the pieces for ranks and signs of the points. -/
def value (P : Pieces X) (u : R) (rk : M → ℝ) (s : M → ℤˣ) : R :=
  haveI := Fintype.ofFinite P.Arc
  (-2) ^ Nat.card P.Loop * pairingValue u (rk ∘ P.endAt) (s ∘ P.endAt)

lemma value_eq (P : Pieces X) [Fintype P.Arc] (u : R) (rk : M → ℝ) (s : M → ℤˣ) :
    P.value u rk s = (-2) ^ Nat.card P.Loop * pairingValue u (rk ∘ P.endAt) (s ∘ P.endAt) := by
  unfold value
  congr! 3

lemma value_congr (P : Pieces X) (u : R) {rk rk' : M → ℝ} {s s' : M → ℤˣ}
    (hr : EqOn rk rk' (range P.endAt)) (hs : EqOn s s' (range P.endAt)) :
    P.value u rk s = P.value u rk' s' := by
  have := Fintype.ofFinite P.Arc
  rw [P.value_eq, P.value_eq, show rk ∘ P.endAt = rk' ∘ P.endAt from
    funext fun p => hr (mem_range_self p), show s ∘ P.endAt = s' ∘ P.endAt from
    funext fun p => hs (mem_range_self p)]

lemma endAt_mem_set (P : Pieces X) (p) : P.endAt p ∈ X :=
  P.iUnion_piece.subset (mem_iUnion.2 ⟨_, P.endAt_mem p⟩)

lemma piece_subset (P : Pieces X) (c) : P.piece c ⊆ X :=
  (subset_iUnion P.piece c).trans P.iUnion_piece.subset

lemma eq_of_mem (P : Pieces X) {x : M} {c d : P.Loop ⊕ P.Arc} (hc : x ∈ P.piece c)
    (hd : x ∈ P.piece d) : c = d := by
  by_contra h
  exact Set.disjoint_left.1 (P.disjoint h) hc hd

lemma exists_subset (P Q : Pieces X) (c : P.Loop ⊕ P.Arc) : ∃ d, P.piece c ⊆ Q.piece d :=
  exists_subset_of_iUnion Q.isClosed Q.disjoint (P.isPreconnected c) (P.nonempty c)
    ((P.piece_subset c).trans Q.iUnion_piece.symm.subset)

/-- The value is the same for any two ways to cut a set with the same marked points. -/
theorem value_unique (P Q : Pieces X) (he : range P.endAt = range Q.endAt) (u : R) (rk : M → ℝ)
    (s : M → ℤˣ) : P.value u rk s = Q.value u rk s := by
  classical
  have key : ∀ (P Q : Pieces X) c, ∀ d, P.piece c ⊆ Q.piece d → P.piece c = Q.piece d := by
    intro P Q c d h
    refine h.antisymm fun x hx => ?_
    obtain ⟨c', hc'⟩ := Q.exists_subset P d
    obtain ⟨y, hy⟩ := P.nonempty c
    obtain rfl := P.eq_of_mem hy (hc' (h hy))
    exact hc' hx
  have hex : ∀ (P Q : Pieces X) c, ∃ d, P.piece c = Q.piece d := fun P Q c =>
    let ⟨d, hd⟩ := P.exists_subset Q c
    ⟨d, key P Q c d hd⟩
  choose φ hφ using hex P Q
  choose ψ hψ using hex Q P
  have inj : ∀ (P : Pieces X) {c c'}, P.piece c = P.piece c' → c = c' := fun P c c' h =>
    let ⟨x, hx⟩ := P.nonempty c
    P.eq_of_mem hx (h ▸ hx)
  have hψφ : ∀ c, ψ (φ c) = c := fun c => inj P ((hψ (φ c)).symm.trans (hφ c).symm)
  have hφψ : ∀ d, φ (ψ d) = d := fun d => inj Q ((hφ (ψ d)).symm.trans (hψ d).symm)
  let e : P.Loop ⊕ P.Arc ≃ Q.Loop ⊕ Q.Arc := ⟨φ, ψ, hψφ, hφψ⟩
  have harc : ∀ i, ∃ j, φ (.inr i) = .inr j := fun i => by
    obtain ⟨q, hq⟩ : P.endAt (i, false) ∈ range Q.endAt := he ▸ mem_range_self _
    exact ⟨q.1, Q.eq_of_mem ((hφ _).subset (P.endAt_mem (i, false))) (hq ▸ Q.endAt_mem q)⟩
  have harc' : ∀ j, ∃ i, ψ (.inr j) = .inr i := fun j => by
    obtain ⟨q, hq⟩ : Q.endAt (j, false) ∈ range P.endAt := he ▸ mem_range_self _
    exact ⟨q.1, P.eq_of_mem ((hψ _).subset (Q.endAt_mem (j, false))) (hq ▸ P.endAt_mem q)⟩
  choose a ha using harc
  choose b hb using harc'
  let eA : P.Arc ≃ Q.Arc := ⟨a, b, fun i => Sum.inr.inj
    ((hb _).symm.trans ((congrArg ψ (ha i)).symm.trans (hψφ _))), fun j => Sum.inr.inj
    ((ha _).symm.trans ((congrArg φ (hb j)).symm.trans (hφψ _)))⟩
  have hl : ∀ l, ∃ m, φ (.inl l) = .inl m := fun l => by
    rcases h : φ (.inl l) with m | j
    · exact ⟨m, rfl⟩
    · exact absurd ((congrArg ψ h).symm.trans (hψφ _) ▸ hb j) (by simp)
  choose c hc using hl
  have hl' : ∀ m, ∃ l, c l = m := fun m => by
    rcases h : ψ (.inl m) with l | i
    · exact ⟨l, Sum.inl.inj ((hc l).symm.trans ((congrArg φ h).symm.trans (hφψ _)))⟩
    · exact absurd ((congrArg φ h).symm.trans (hφψ _)) (by simp [ha i])
  have hcard : Nat.card P.Loop = Nat.card Q.Loop :=
    Nat.card_eq_of_bijective c ⟨fun l l' h => Sum.inl.inj
      (e.injective ((hc l).trans ((congrArg Sum.inl h).trans (hc l').symm))), hl'⟩
  have hflip : ∀ i, ∃ f : Bool, ∀ b, P.endAt (i, b) = Q.endAt (a i, xor f b) := by
    intro i
    have hmem : ∀ b, ∃ b', P.endAt (i, b) = Q.endAt (a i, b') := fun b => by
      obtain ⟨⟨j, b'⟩, hq⟩ : P.endAt (i, b) ∈ range Q.endAt := he ▸ mem_range_self _
      have := Q.eq_of_mem ((ha i ▸ hφ (.inr i)).subset (P.endAt_mem (i, b))) (hq ▸ Q.endAt_mem _)
      exact ⟨b', by rw [Sum.inr.inj this]; exact hq.symm⟩
    obtain ⟨b₀, h₀⟩ := hmem false
    obtain ⟨b₁, h₁⟩ := hmem true
    refine ⟨b₀, fun b => ?_⟩
    cases b
    · rw [h₀, Bool.xor_false]
    · rw [h₁, Bool.xor_true]
      rcases Bool.eq_false_or_eq_true b₀ with h | h <;>
        rcases Bool.eq_false_or_eq_true b₁ with h' | h' <;> subst h h' <;>
        first | rfl | simpa using P.endAt_injective (h₀.trans h₁.symm)
  choose f hf using hflip
  have := Fintype.ofFinite P.Arc
  have := Fintype.ofFinite Q.Arc
  rw [P.value_eq, Q.value_eq, hcard]
  congr 1
  exact pairingValue_congr u eA f (fun i b j b' => by simp [hf, eA]) fun i b => by simp [hf, eA]

/-! ### Adding a piece -/

/-- A further piece without marks. -/
def addLoop (P : Pieces K) (hS : IsClosed S) (hp : IsPreconnected S) (hne : S.Nonempty)
    (hd : Disjoint K S) : Pieces (K ∪ S) where
  Loop := Option P.Loop
  Arc := P.Arc
  finLoop := inferInstance
  finArc := inferInstance
  piece := Sum.elim (fun o => o.elim S fun l => P.piece (.inl l)) fun i => P.piece (.inr i)
  endAt := P.endAt
  isClosed := by rintro ((_ | l) | i); exacts [hS, P.isClosed _, P.isClosed _]
  isPreconnected := by rintro ((_ | l) | i); exacts [hp, P.isPreconnected _, P.isPreconnected _]
  nonempty := by rintro ((_ | l) | i); exacts [hne, P.nonempty _, P.nonempty _]
  disjoint := by
    have h : ∀ c, Disjoint (P.piece c) S := fun c => hd.mono_left (P.piece_subset c)
    rintro ((_ | l) | i) ((_ | m) | j) hne
    · exact absurd rfl hne
    · exact (h _).symm
    · exact (h _).symm
    · exact h _
    · exact P.disjoint (by simpa using hne)
    · exact P.disjoint (by simp)
    · exact h _
    · exact P.disjoint (by simp)
    · exact P.disjoint (by simpa using hne)
  iUnion_piece := by
    refine Eq.trans ?_ (congrArg (· ∪ S) P.iUnion_piece)
    rw [iUnion_sum, iUnion_sum, iUnion_option]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
    ac_rfl
  endAt_mem := P.endAt_mem
  endAt_injective := P.endAt_injective

lemma value_addLoop (P : Pieces K) (hS : IsClosed S) (hp : IsPreconnected S) (hne : S.Nonempty)
    (hd : Disjoint K S) (u : R) (rk : M → ℝ) (s : M → ℤˣ) :
    (P.addLoop hS hp hne hd).value u rk s = -2 * P.value u rk s := by
  have := Fintype.ofFinite P.Loop
  simp only [value, addLoop, Nat.card_eq_fintype_card, Fintype.card_option, pow_succ]
  ring_nf
  rfl

/-- A further piece with the marked points `a` and `b`. -/
def addArc (P : Pieces K) {a b : M} (hS : IsClosed S) (hp : IsPreconnected S) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) (hd : Disjoint K S) : Pieces (K ∪ S) where
  Loop := P.Loop
  Arc := Option P.Arc
  finLoop := inferInstance
  finArc := inferInstance
  piece := Sum.elim (fun l => P.piece (.inl l)) fun o => o.elim S fun i => P.piece (.inr i)
  endAt p := p.1.elim (cond p.2 b a) fun i => P.endAt (i, p.2)
  isClosed := by rintro (l | (_ | i)); exacts [P.isClosed _, hS, P.isClosed _]
  isPreconnected := by rintro (l | (_ | i)); exacts [P.isPreconnected _, hp, P.isPreconnected _]
  nonempty := by rintro (l | (_ | i)); exacts [P.nonempty _, ⟨a, ha⟩, P.nonempty _]
  disjoint := by
    have h : ∀ c, Disjoint (P.piece c) S := fun c => hd.mono_left (P.piece_subset c)
    rintro (l | (_ | i)) (m | (_ | j)) hne
    · exact P.disjoint (by simpa using hne)
    · exact h _
    · exact P.disjoint (by simp)
    · exact (h _).symm
    · exact absurd rfl hne
    · exact (h _).symm
    · exact P.disjoint (by simp)
    · exact h _
    · exact P.disjoint (by simpa using hne)
  iUnion_piece := by
    refine Eq.trans ?_ (congrArg (· ∪ S) P.iUnion_piece)
    rw [iUnion_sum, iUnion_sum, iUnion_option]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
    ac_rfl
  endAt_mem := by
    rintro ⟨_ | i, c⟩
    · cases c <;> assumption
    · exact P.endAt_mem (i, c)
  endAt_injective := by
    have h : ∀ p, P.endAt p ≠ a ∧ P.endAt p ≠ b := fun p =>
      ⟨fun e => Set.disjoint_left.1 hd (P.endAt_mem_set p) (e ▸ ha),
        fun e => Set.disjoint_left.1 hd (P.endAt_mem_set p) (e ▸ hb)⟩
    rintro ⟨_ | i, c⟩ ⟨_ | j, d⟩ e
    · cases c <;> cases d <;> simp_all [eq_comm (a := b)]
    · cases c <;> simp only [Option.elim_none, Option.elim_some, cond_false, cond_true] at e
      exacts [absurd e.symm (h _).1, absurd e.symm (h _).2]
    · cases d <;> simp only [Option.elim_none, Option.elim_some, cond_false, cond_true] at e
      exacts [absurd e (h _).1, absurd e (h _).2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (P.endAt_injective e)
      rfl

lemma value_addArc (P : Pieces K) {a b : M} (hS : IsClosed S) (hp : IsPreconnected S) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) (hd : Disjoint K S) (u : R) {rk : M → ℝ} (s : M → ℤˣ)
    (hlt : rk a < rk b)
    (hadj : ∀ p, (rk (P.endAt p) < rk a ↔ rk (P.endAt p) < rk b) ∧
      rk (P.endAt p) ≠ rk a ∧ rk (P.endAt p) ≠ rk b) :
    (P.addArc hS hp ha hb hab hd).value u rk s = signForm u (s a) (s b) * P.value u rk s := by
  let Q := P.addArc hS hp ha hb hab hd
  have := Fintype.ofFinite P.Arc
  let : Fintype Q.Arc := (inferInstance : Fintype (Option P.Arc))
  show Q.value u rk s = _
  rw [Q.value_eq, P.value_eq]
  show (-2 : R) ^ Nat.card P.Loop *
    pairingValue (ι := Option P.Arc) u (rk ∘ Q.endAt) (s ∘ Q.endAt) = _
  have hw : pairWeight (ι := Option P.Arc) u (rk ∘ Q.endAt) (s ∘ Q.endAt) none =
      signForm u (s a) (s b) := by
    show orderSign R (rk a) (rk b) * signForm u (s a) (s b) = _
    rw [orderSign, if_pos hlt, one_mul]
  have hc : ∀ j, crossSign (ι := Option P.Arc) R (rk ∘ Q.endAt) none (some j) = 1 := fun j => by
    rw [crossSign, if_neg (Option.some_ne_none j).symm]
    show orderSign R (rk a) (rk (P.endAt (j, false))) *
        orderSign R (rk a) (rk (P.endAt (j, true))) *
      (orderSign R (rk b) (rk (P.endAt (j, false))) *
        orderSign R (rk b) (rk (P.endAt (j, true)))) = 1
    have e : ∀ c, orderSign R (rk b) (rk (P.endAt (j, c))) =
        orderSign R (rk a) (rk (P.endAt (j, c))) := fun c => by
      obtain ⟨h, h1, h2⟩ := hadj (j, c)
      refine orderSign_congr ⟨hlt.trans, fun e => ?_⟩ h.symm
      rcases lt_or_gt_of_ne h2 with e' | e'
      · exact absurd (h.2 e') (not_lt_of_gt e)
      · exact e'
    rw [e, e, mul_mul_mul_comm, orderSign_sq (hadj (j, false)).2.1.symm,
      orderSign_sq (hadj (j, true)).2.1.symm, one_mul]
  rw [pairingValue_option, hw]
  simp only [hc, Finset.prod_const_one, mul_one]
  show (-2 : R) ^ Nat.card P.Loop *
    (signForm u (s a) (s b) * pairingValue u (rk ∘ P.endAt) (s ∘ P.endAt)) = _
  ring

/-- An end moved along a connected set that meets the pieces only there. -/
theorem exists_attach (P : Pieces K) {p₀ : P.Arc × Bool} {z : M} (hS : IsClosed S)
    (hp : IsPreconnected S) (ha : P.endAt p₀ ∈ S) (hz : z ∈ S) (hzK : z ∉ K)
    (hd : S ∩ K ⊆ {P.endAt p₀}) :
    ∃ Q : Pieces (K ∪ S), range Q.endAt = insert z (range P.endAt \ {P.endAt p₀}) ∧
      ∀ (u : R) (rk : M → ℝ) (s : M → ℤˣ), Q.value u rk s =
        P.value u (open scoped Classical in update rk (P.endAt p₀) (rk z))
          (open scoped Classical in update s (P.endAt p₀) (s z)) := by
  classical
  have hoff : ∀ c, c ≠ Sum.inr p₀.1 → Disjoint (P.piece c) S := fun c hc =>
    Set.disjoint_left.2 fun x hx hxS => hc (P.eq_of_mem hx
      (by rw [(hd ⟨hxS, P.piece_subset c hx⟩ : x = P.endAt p₀)]; exact P.endAt_mem p₀))
  let piece : P.Loop ⊕ P.Arc → Set M :=
    fun c => if c = .inr p₀.1 then P.piece c ∪ S else P.piece c
  let Q : Pieces (K ∪ S) :=
    { Loop := P.Loop
      Arc := P.Arc
      finLoop := inferInstance
      finArc := inferInstance
      piece := piece
      endAt := update P.endAt p₀ z
      isClosed := fun c => by
        simp only [piece]; split_ifs
        exacts [(P.isClosed c).union hS, P.isClosed c]
      isPreconnected := fun c => by
        simp only [piece]; split_ifs with h
        exacts [(P.isPreconnected c).union _ (by rw [h]; exact P.endAt_mem p₀) ha hp,
          P.isPreconnected c]
      nonempty := fun c => by
        simp only [piece]; split_ifs
        exacts [(P.nonempty c).inl, P.nonempty c]
      disjoint := fun c d hne => by
        simp only [onFun, piece]
        split_ifs with hc hdd hdd
        · exact absurd (hc.trans hdd.symm) hne
        · exact disjoint_union_left.2 ⟨P.disjoint hne, (hoff d hdd).symm⟩
        · exact disjoint_union_right.2 ⟨P.disjoint hne, hoff c hc⟩
        · exact P.disjoint hne
      iUnion_piece := by
        refine subset_antisymm (iUnion_subset fun c => ?_) (union_subset ?_ ?_)
        · simp only [piece]; split_ifs
          exacts [union_subset_union_left _ (P.piece_subset c),
            (P.piece_subset c).trans subset_union_left]
        · refine P.iUnion_piece.symm.subset.trans (iUnion_mono fun c => ?_)
          simp only [piece]; split_ifs
          exacts [subset_union_left, subset_rfl]
        · exact subset_iUnion_of_subset (.inr p₀.1) (by simp [piece])
      endAt_mem := fun p => by
        rcases eq_or_ne p p₀ with rfl | h
        · simp [piece, hz]
        · rw [update_of_ne h]
          simp only [piece]; split_ifs
          exacts [.inl (P.endAt_mem p), P.endAt_mem p]
      endAt_injective := fun p q e => by
        simp only [update_apply] at e
        split_ifs at e with h1 h2 h2
        · exact h1.trans h2.symm
        · exact absurd (e ▸ P.endAt_mem_set q) hzK
        · exact absurd (e.symm ▸ P.endAt_mem_set p) hzK
        · exact P.endAt_injective e }
  refine ⟨Q, ?_, fun u rk s => ?_⟩
  · show range (update P.endAt p₀ z) = _
    ext x
    simp only [mem_range, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      rcases eq_or_ne p p₀ with rfl | h
      · exact .inl (update_self ..)
      · rw [update_of_ne h]
        exact .inr ⟨⟨p, rfl⟩, P.endAt_injective.ne h⟩
    · rintro (rfl | ⟨⟨p, rfl⟩, hp⟩)
      · exact ⟨p₀, update_self ..⟩
      · exact ⟨p, update_of_ne (fun e => hp (congrArg P.endAt e)) ..⟩
  have := Fintype.ofFinite P.Arc
  let : Fintype Q.Arc := ‹Fintype P.Arc›
  rw [Q.value_eq, P.value_eq]
  show (-2 : R) ^ Nat.card P.Loop * pairingValue u (rk ∘ update P.endAt p₀ z)
    (s ∘ update P.endAt p₀ z) = _
  rw [comp_update, comp_update, update_comp_eq_of_injective _ P.endAt_injective,
    update_comp_eq_of_injective _ P.endAt_injective]

/-- A connected set between two marked points joins their pieces, which contracts the value. -/
theorem exists_join (P : Pieces K) {p₀ p₁ : P.Arc × Bool} (h01 : p₀ ≠ p₁) (hS : IsClosed S)
    (hp : IsPreconnected S) (ha : P.endAt p₀ ∈ S) (hb : P.endAt p₁ ∈ S)
    (hd : S ∩ K ⊆ {P.endAt p₀, P.endAt p₁}) :
    ∃ Q : Pieces (K ∪ S), range Q.endAt = range P.endAt \ {P.endAt p₀, P.endAt p₁} ∧
      ∀ (u : R) (rk : M → ℝ) (s : M → ℤˣ), u * u = -1 → InjOn rk (range P.endAt) →
        rk (P.endAt p₀) < rk (P.endAt p₁) →
        (∀ p, p ≠ p₀ → p ≠ p₁ →
          (rk (P.endAt p) < rk (P.endAt p₀) ↔ rk (P.endAt p) < rk (P.endAt p₁))) →
        Q.value u rk s = contract u fun x y =>
          P.value u rk
            (open scoped Classical in update (update s (P.endAt p₀) x) (P.endAt p₁) y) := by
  classical
  obtain ⟨i₀, b₀⟩ := p₀
  obtain ⟨i₁, b₁⟩ := p₁
  set a := P.endAt (i₀, b₀) with hadef
  set b := P.endAt (i₁, b₁) with hbdef
  have hoff : ∀ c, c ≠ Sum.inr i₀ → c ≠ Sum.inr i₁ → Disjoint (P.piece c) S := fun c h h' =>
    Set.disjoint_left.2 fun x hx hxS => by
      rcases (hd ⟨hxS, P.piece_subset c hx⟩ : x = a ∨ x = b) with rfl | rfl
      exacts [h (P.eq_of_mem hx (P.endAt_mem (i₀, b₀))), h' (P.eq_of_mem hx (P.endAt_mem (i₁, b₁)))]
  have := Fintype.ofFinite P.Arc
  have hupd : ∀ (s : M → ℤˣ) x y (p : P.Arc × Bool),
      update (update s a x) b y (P.endAt p) =
        if p = (i₁, b₁) then y else if p = (i₀, b₀) then x else s (P.endAt p) := fun s x y p => by
    simp only [update_apply, hadef, hbdef, P.endAt_injective.eq_iff]
  rcases eq_or_ne i₀ i₁ with rfl | hi
  · -- both ends on one piece, which closes
    have hb₁ : b₁ = !b₀ := by
      rcases Bool.eq_false_or_eq_true b₀ with rfl | rfl <;>
        rcases Bool.eq_false_or_eq_true b₁ with rfl | rfl <;> simp_all
    subst hb₁
    let piece : Option P.Loop ⊕ {i // i ≠ i₀} → Set M :=
      Sum.elim (fun o => o.elim (P.piece (.inr i₀) ∪ S) fun l => P.piece (.inl l))
        fun i => P.piece (.inr i.1)
    let Q : Pieces (K ∪ S) :=
      { Loop := Option P.Loop
        Arc := {i // i ≠ i₀}
        finLoop := inferInstance
        finArc := inferInstance
        piece := piece
        endAt := fun p => P.endAt (p.1.1, p.2)
        isClosed := by
          rintro ((_ | l) | i)
          exacts [(P.isClosed _).union hS, P.isClosed _, P.isClosed _]
        isPreconnected := by
          rintro ((_ | l) | i)
          exacts [(P.isPreconnected _).union _ (P.endAt_mem (i₀, b₀)) ha hp,
            P.isPreconnected _, P.isPreconnected _]
        nonempty := by
          rintro ((_ | l) | i)
          exacts [(P.nonempty _).inl, P.nonempty _, P.nonempty _]
        disjoint := by
          have h : ∀ c, c ≠ Sum.inr i₀ → Disjoint (P.piece (.inr i₀) ∪ S) (P.piece c) := fun c hc =>
            disjoint_union_left.2 ⟨P.disjoint hc.symm, (hoff c hc hc).symm⟩
          rintro ((_ | l) | i) ((_ | m) | j) hne
          · exact absurd rfl hne
          · exact h _ (by simp)
          · exact h _ (by simpa using j.2)
          · exact (h _ (by simp)).symm
          · exact P.disjoint (by simpa using hne)
          · exact P.disjoint (by simp)
          · exact (h _ (by simpa using i.2)).symm
          · exact P.disjoint (by simp)
          · exact P.disjoint (by simpa [Subtype.ext_iff] using hne)
        iUnion_piece := by
          refine subset_antisymm (iUnion_subset ?_) (union_subset ?_ ?_)
          · rintro ((_ | l) | i)
            exacts [union_subset_union_left _ (P.piece_subset _),
              (P.piece_subset _).trans subset_union_left,
              (P.piece_subset _).trans subset_union_left]
          · refine P.iUnion_piece.symm.subset.trans (iUnion_subset ?_)
            rintro (l | i)
            · exact subset_iUnion_of_subset (.inl (some l)) subset_rfl
            · rcases eq_or_ne i i₀ with rfl | h
              · exact subset_iUnion_of_subset (.inl none) subset_union_left
              · exact subset_iUnion_of_subset (.inr ⟨i, h⟩) subset_rfl
          · exact subset_iUnion_of_subset (.inl none) subset_union_right
        endAt_mem := fun p => P.endAt_mem (p.1.1, p.2)
        endAt_injective := fun p q e => by
          obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (P.endAt_injective e)
          exact Prod.ext (Subtype.ext h1) h2 }
    refine ⟨Q, ?_, fun u rk s hu hinj hlt hadj => ?_⟩
    · show range (fun p : {i // i ≠ i₀} × Bool => P.endAt (p.1.1, p.2)) = _
      ext x
      simp only [mem_range, mem_sdiff, mem_insert_iff, mem_singleton_iff, hadef, hbdef]
      constructor
      · rintro ⟨⟨⟨i, hii⟩, c⟩, rfl⟩
        exact ⟨⟨_, rfl⟩, by simp [P.endAt_injective.eq_iff, hii]⟩
      · rintro ⟨⟨⟨i, c⟩, rfl⟩, hx⟩
        refine ⟨(⟨i, fun h => hx ?_⟩, c), rfl⟩
        subst h
        rcases Bool.eq_false_or_eq_true c with rfl | rfl <;>
          rcases Bool.eq_false_or_eq_true b₀ with rfl | rfl <;> simp
    let : Fintype Q.Arc := (inferInstance : Fintype {i // i ≠ i₀})
    let eA : Option {i // i ≠ i₀} ≃ P.Arc := Equiv.optionSubtypeNe i₀
    have hcard : (-2 : R) ^ Nat.card Q.Loop = -2 * (-2) ^ Nat.card P.Loop := by
      show (-2 : R) ^ Nat.card (Option P.Loop) = _
      have := Fintype.ofFinite P.Loop
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option, pow_succ,
        mul_comm]
    let r : Option {i // i ≠ i₀} × Bool → ℝ := fun p =>
      rk (p.1.elim (cond p.2 b a) fun i => P.endAt (i.1, p.2))
    have hP : ∀ x y, P.value u rk (update (update s a x) b y) =
        (-2) ^ Nat.card P.Loop * pairingValue u r fun p =>
          p.1.elim (cond p.2 y x) fun i => s (P.endAt (i.1, p.2)) := by
      intro x y
      rw [P.value_eq]
      congr 1
      refine (pairingValue_congr u eA (fun o => o.elim b₀ fun _ => false) ?_ ?_).symm
      · rintro (_ | i) c (_ | j) d <;> cases c <;> (try cases d) <;>
          simp [r, eA, hadef, hbdef]
      · rintro (_ | i) c
        · cases c <;> simp [eA, hupd, h01]
        · simp [eA, hupd, i.2]
    simp only [hP]
    rw [Q.value_eq, hcard]
    have hr : Injective r := by
      have : ∀ p, (p : Option {i // i ≠ i₀} × Bool).1.elim (cond p.2 b a)
          (fun i => P.endAt (i.1, p.2)) =
            P.endAt (eA p.1, xor (p.1.elim b₀ fun _ => false) p.2) := by
        rintro ⟨_ | i, c⟩ <;> cases c <;> simp [eA, hadef, hbdef]
      intro p q e
      simp only [r, this] at e
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (P.endAt_injective
        (hinj (mem_range_self _) (mem_range_self _) e))
      obtain ⟨o, c⟩ := p
      obtain ⟨o', c'⟩ := q
      obtain rfl : o = o' := eA.injective h1
      exact Prod.ext rfl (Bool.xor_right_inj.1 h2)
    have key := contract_self (κ := {i // i ≠ i₀}) hu hr (fun p => s (P.endAt (p.1.1, p.2)))
      (show r (none, false) < r (none, true) from hlt) fun q => hadj _
        (fun e => q.1.2 (congrArg Prod.fst e)) fun e => q.1.2 (congrArg Prod.fst e)
    simp only [contract] at key ⊢
    show -2 * (-2) ^ Nat.card P.Loop *
      pairingValue u (fun p : {i // i ≠ i₀} × Bool => r (some p.1, p.2))
        (fun p => s (P.endAt (p.1.1, p.2))) = _
    linear_combination -((-2 : R) ^ Nat.card P.Loop) * key
  · -- two pieces become one
    let piece : P.Loop ⊕ Option {i // i ≠ i₀ ∧ i ≠ i₁} → Set M :=
      Sum.elim (fun l => P.piece (.inl l)) fun o =>
        o.elim (P.piece (.inr i₀) ∪ S ∪ P.piece (.inr i₁)) fun i => P.piece (.inr i.1)
    let x₀ := P.endAt (i₀, !b₀)
    let x₁ := P.endAt (i₁, !b₁)
    let Q : Pieces (K ∪ S) :=
      { Loop := P.Loop
        Arc := Option {i // i ≠ i₀ ∧ i ≠ i₁}
        finLoop := inferInstance
        finArc := inferInstance
        piece := piece
        endAt := fun p => p.1.elim (cond p.2 x₁ x₀) fun i => P.endAt (i.1, p.2)
        isClosed := by
          rintro (l | (_ | i))
          exacts [P.isClosed _, ((P.isClosed _).union hS).union (P.isClosed _), P.isClosed _]
        isPreconnected := by
          rintro (l | (_ | i))
          exacts [P.isPreconnected _,
            ((P.isPreconnected _).union _ (P.endAt_mem (i₀, b₀)) ha hp).union b (.inr hb)
              (P.endAt_mem (i₁, b₁)) (P.isPreconnected _), P.isPreconnected _]
        nonempty := by
          rintro (l | (_ | i))
          exacts [P.nonempty _, (P.nonempty _).inl.inl, P.nonempty _]
        disjoint := by
          have h : ∀ c, c ≠ Sum.inr i₀ → c ≠ Sum.inr i₁ →
              Disjoint (P.piece (.inr i₀) ∪ S ∪ P.piece (.inr i₁)) (P.piece c) := fun c h h' =>
            disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨P.disjoint h.symm, (hoff c h h').symm⟩,
              P.disjoint h'.symm⟩
          rintro (l | (_ | i)) (m | (_ | j)) hne
          · exact P.disjoint (by simpa using hne)
          · exact (h _ (by simp) (by simp)).symm
          · exact P.disjoint (by simp)
          · exact h _ (by simp) (by simp)
          · exact absurd rfl hne
          · exact h _ (by simpa using j.2.1) (by simpa using j.2.2)
          · exact P.disjoint (by simp)
          · exact (h _ (by simpa using i.2.1) (by simpa using i.2.2)).symm
          · exact P.disjoint (by simpa [Subtype.ext_iff] using hne)
        iUnion_piece := by
          refine subset_antisymm (iUnion_subset ?_) (union_subset ?_ ?_)
          · rintro (l | (_ | i))
            exacts [(P.piece_subset _).trans subset_union_left,
              union_subset (union_subset_union_left _ (P.piece_subset _))
                ((P.piece_subset _).trans subset_union_left),
              (P.piece_subset _).trans subset_union_left]
          · refine P.iUnion_piece.symm.subset.trans (iUnion_subset ?_)
            rintro (l | i)
            · exact subset_iUnion_of_subset (.inl l) subset_rfl
            · rcases eq_or_ne i i₀ with rfl | h
              · exact subset_iUnion_of_subset (.inr none)
                  (subset_union_left.trans subset_union_left)
              rcases eq_or_ne i i₁ with rfl | h'
              · exact subset_iUnion_of_subset (.inr none) subset_union_right
              · exact subset_iUnion_of_subset (.inr (some ⟨i, h, h'⟩)) subset_rfl
          · exact subset_iUnion_of_subset (.inr none) (subset_union_right.trans subset_union_left)
        endAt_mem := by
          rintro ⟨_ | i, c⟩
          · cases c
            exacts [.inl (.inl (P.endAt_mem (i₀, !b₀))), .inr (P.endAt_mem (i₁, !b₁))]
          · exact P.endAt_mem (i.1, c)
        endAt_injective := by
          rintro ⟨_ | ⟨i, h, h'⟩, c⟩ ⟨_ | ⟨j, k, k'⟩, d⟩ e <;> cases c <;> cases d <;>
            simp only [Option.elim_none, Option.elim_some, cond_true, cond_false, x₀, x₁,
              P.endAt_injective.eq_iff, Prod.mk.injEq] at e ⊢ <;>
            first
            | exact ⟨rfl, rfl⟩
            | exact absurd e.1 hi
            | exact absurd e.1 hi.symm
            | exact absurd e.1 k.symm
            | exact absurd e.1 k'.symm
            | exact absurd e.1 h
            | exact absurd e.1 h'
            | (obtain ⟨rfl, hb⟩ := e; first | exact ⟨rfl, rfl⟩ | simp at hb ⊢) }
    refine ⟨Q, ?_, fun u rk s hu hinj hlt hadj => ?_⟩
    · show range (fun p : Option {i // i ≠ i₀ ∧ i ≠ i₁} × Bool =>
        p.1.elim (cond p.2 x₁ x₀) fun i => P.endAt (i.1, p.2)) = _
      ext x
      simp only [mem_range, mem_sdiff, mem_insert_iff, mem_singleton_iff, hadef, hbdef]
      constructor
      · rintro ⟨⟨_ | ⟨i, h, h'⟩, c⟩, rfl⟩
        · cases c <;> simp [x₀, x₁, P.endAt_injective.eq_iff, hi, hi.symm]
        · simp [P.endAt_injective.eq_iff, h, h']
      · rintro ⟨⟨⟨i, c⟩, rfl⟩, hx⟩
        rcases eq_or_ne i i₀ with rfl | h
        · refine ⟨(none, false), ?_⟩
          rcases eq_or_ne c b₀ with rfl | hc
          · simp at hx
          · simp [x₀, Bool.eq_not.2 hc]
        rcases eq_or_ne i i₁ with rfl | h'
        · refine ⟨(none, true), ?_⟩
          rcases eq_or_ne c b₁ with rfl | hc
          · simp at hx
          · simp [x₁, Bool.eq_not.2 hc]
        exact ⟨(some ⟨i, h, h'⟩, c), rfl⟩
    let : Fintype Q.Arc := (inferInstance : Fintype (Option {i // i ≠ i₀ ∧ i ≠ i₁}))
    let g : Option (Option {i // i ≠ i₀ ∧ i ≠ i₁}) → P.Arc :=
      fun o => o.elim i₀ fun o' => o'.elim i₁ Subtype.val
    have hg : Bijective g := by
      refine ⟨?_, fun i => ?_⟩
      · rintro (_ | _ | ⟨i, h, h'⟩) (_ | _ | ⟨j, k, k'⟩) e <;>
          simp only [g, Option.elim_none, Option.elim_some] at e <;>
          first
          | rfl
          | exact absurd e hi
          | exact absurd e hi.symm
          | exact absurd e k.symm
          | exact absurd e k'.symm
          | exact absurd e h
          | exact absurd e h'
          | (subst e; rfl)
      · rcases eq_or_ne i i₀ with rfl | h
        · exact ⟨none, rfl⟩
        rcases eq_or_ne i i₁ with rfl | h'
        · exact ⟨some none, rfl⟩
        exact ⟨some (some ⟨i, h, h'⟩), rfl⟩
    let fl : Option (Option {i // i ≠ i₀ ∧ i ≠ i₁}) → Bool :=
      fun o => o.elim (!b₀) fun o' => o'.elim (!b₁) fun _ => false
    let r : Option (Option {i // i ≠ i₀ ∧ i ≠ i₁}) × Bool → ℝ :=
      fun p => rk (P.endAt (g p.1, xor (fl p.1) p.2))
    have hP : ∀ x y, P.value u rk (update (update s a x) b y) =
        (-2) ^ Nat.card P.Loop * pairingValue u r fun p =>
          p.1.elim (cond p.2 x (s x₀)) fun o => o.elim (cond p.2 y (s x₁))
            fun i => s (P.endAt (i.1, p.2)) := by
      intro x y
      rw [P.value_eq]
      congr 1
      refine (pairingValue_congr u (Equiv.ofBijective g hg) fl ?_ ?_).symm
      · intros; rfl
      · rintro (_ | _ | ⟨i, h, h'⟩) c <;> rw [comp_apply, hupd] <;> cases c <;>
          simp [g, fl, x₀, x₁, hi.symm, *]
    simp only [hP]
    rw [Q.value_eq]
    have hr : Injective r := by
      intro p q e
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (P.endAt_injective
        (hinj (mem_range_self _) (mem_range_self _) e))
      obtain ⟨o, c⟩ := p
      obtain ⟨o', c'⟩ := q
      obtain rfl : o = o' := hg.1 h1
      exact Prod.ext rfl (Bool.xor_right_inj.1 h2)
    have e0 : r (none, true) = rk a := by simp [r, g, fl, hadef]
    have e1 : r (some none, true) = rk b := by simp [r, g, fl, hbdef]
    have key := contract_join (κ := {i // i ≠ i₀ ∧ i ≠ i₁}) hu hr (s x₀) (s x₁)
      (fun p => s (P.endAt (p.1.1, p.2))) (by rw [e0, e1]; exact hlt) fun q h h' => by
        rw [e0, e1]
        refine hadj _ (fun e => h ?_) fun e => h' ?_ <;>
        · obtain ⟨o, c⟩ := q
          obtain ⟨he, hc⟩ := Prod.mk_inj.1 e
          rcases o with _ | _ | ⟨i, k, k'⟩ <;> cases c <;>
            simp only [g, fl, Option.elim_none, Option.elim_some, Bool.xor_false,
              Bool.xor_true, Bool.not_not] at he hc ⊢ <;>
            first
            | exact absurd he hi
            | exact absurd he hi.symm
            | exact absurd he k
            | exact absurd he k'
            | exact absurd hc (by simp)
    simp only [contract] at key ⊢
    show (-2 : R) ^ Nat.card P.Loop *
      pairingValue u (rk ∘ fun p : Option {i // i ≠ i₀ ∧ i ≠ i₁} × Bool =>
          p.1.elim (cond p.2 x₁ x₀) fun i => P.endAt (i.1, p.2))
        (s ∘ fun p : Option {i // i ≠ i₀ ∧ i ≠ i₁} × Bool =>
          p.1.elim (cond p.2 x₁ x₀) fun i => P.endAt (i.1, p.2)) = _
    have hcomp : ∀ {α : Type} (f : M → α), (f ∘ fun p : Option {i // i ≠ i₀ ∧ i ≠ i₁} × Bool =>
        p.1.elim (cond p.2 x₁ x₀) fun i => P.endAt (i.1, p.2)) =
        fun p => p.1.elim (cond p.2 (f x₁) (f x₀)) fun i => f (P.endAt (i.1, p.2)) := by
      intro α f
      funext ⟨o, c⟩
      cases o <;> cases c <;> rfl
    rw [hcomp, hcomp]
    have hr' : (fun p : Option {i // i ≠ i₀ ∧ i ≠ i₁} × Bool =>
        p.1.elim (cond p.2 (r (some none, false)) (r (none, false))) fun j =>
          r (some (some j), p.2)) =
        fun p => p.1.elim (cond p.2 (rk x₁) (rk x₀)) fun i => rk (P.endAt (i.1, p.2)) := by
      funext ⟨o, c⟩
      cases o <;> cases c <;> simp [r, g, fl, x₀, x₁]
    rw [hr'] at key
    linear_combination -((-2 : R) ^ Nat.card P.Loop) * key

end Pieces

end Canon.Skein.StatedSign

end
