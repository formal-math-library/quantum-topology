import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteType
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Finiteness over the centre in the chord calculus

Let an algebra be spanned by the skeins of chord diagrams on a disc with finitely many bands, and
suppose that the skein of every connected crossingless diagram without turns is integral over
the centre.
If the count of a diagram contains `n` times the count `x` of a crossingless diagram `a` whose
skein satisfies a monic central equation of degree `n`, then its skein is, up to lower weight, a
combination over the centre of diagrams of lower weight. By Dickson's lemma only finitely many
counts escape this, so the algebra is a finite module over its centre. The same proof works
for any subalgebra in place of the centre, and for images of the algebra. As a minimal count is
that of a connected diagram, integrality is only needed for connected diagrams, which are the
diagrams of simple closed curves.
-/

namespace Canon.ChordCalculus

variable {β : Type*}

/-- A diagram is connected when it is not empty and none of its proper non-empty parts is a
diagram by itself. -/
def IsConnected (disc : β × Bool → ℕ) (l : List (Port β × Port β)) : Prop :=
  l ≠ [] ∧ ∀ l', List.Sublist l' l → IsState disc l' → l' = [] ∨ l' = l

/-- The sum with a balanced count is balanced exactly when the other summand is. -/
lemma IsBalanced.of_add {x y : Multiset (Sym2 (β × Bool))} (hx : IsBalanced x)
    (h : IsBalanced (x + y)) : IsBalanced y := fun b => by
  have := h b
  rw [sideDegree_add, sideDegree_add, hx b] at this
  exact Nat.add_left_cancel this

/-- The empty count is balanced. -/
lemma isBalanced_zero : IsBalanced (0 : Multiset (Sym2 (β × Bool))) := fun b => by
  simp [sideDegree]

/-- A multiple of a balanced count is balanced. -/
lemma IsBalanced.nsmul {x : Multiset (Sym2 (β × Bool))} (hx : IsBalanced x) (n : ℕ) :
    IsBalanced (n • x) := by
  induction n with
  | zero => rw [zero_nsmul]; exact isBalanced_zero
  | succ n ih =>
    intro b
    rw [succ_nsmul, sideDegree_add, sideDegree_add, ih b, hx b]

/-- A good count is realisable when some crossingless diagram has it. -/
def IsRealisable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)
    (m : Multiset (Sym2 (β × Bool))) : Prop :=
  C.IsGood m ∧ ∃ l, IsState C.disc l ∧ IsCrossingless C.pos l ∧ sidePairs l = m

/-- In a finite set of numbers, the place of a member is strictly monotone. -/
lemma strictMonoOn_place (T : Finset ℕ) :
    StrictMonoOn (fun j => (T.filter (· < j)).card) (T : Set ℕ) := by
  intro i hi j _ hij
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
    ⟨i, Finset.mem_filter.2 ⟨hi, hij⟩, fun h => lt_irrefl i (Finset.mem_filter.1 h).2⟩)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨h1, h2.trans hij⟩

/-- The places of the members of a finite set of numbers are the first numbers. -/
lemma image_place (T : Finset ℕ) :
    T.image (fun j => (T.filter (· < j)).card) = Finset.range T.card := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (Finset.card_lt_card
      (Finset.filter_ssubset.2 ⟨j, hj, lt_irrefl j⟩))
  · rw [Finset.card_range, Finset.card_image_of_injOn (strictMonoOn_place T).injOn]

open Classical in
/-- Chords with distinct ends and a balanced count become a state when the ends on each side are
renumbered in their order there; this creates no crossing. -/
lemma exists_renumber {pos disc : β × Bool → ℕ} (hpos : Function.Injective pos)
    {l : List (Port β × Port β)} (hnd : (ends l).Nodup) (hne : ∀ c ∈ l, side c.1 ≠ side c.2)
    (hb : IsBalanced (sidePairs l)) (hc : IsCrossingless pos l)
    (hd : ∀ c ∈ l, disc (side c.1) = disc (side c.2)) :
    ∃ l', IsState disc l' ∧ IsCrossingless pos l' ∧ sidePairs l' = sidePairs l := by
  obtain ⟨S, hSdef⟩ : ∃ S : β × Bool → Finset ℕ, ∀ s, S s =
      ((ends l).filter fun p => side p = s).toFinset.image fun p => p.1.2 := ⟨_, fun _ => rfl⟩
  obtain ⟨rk, hmono, himage⟩ : ∃ rk : β × Bool → ℕ → ℕ,
      (∀ s, StrictMonoOn (rk s) (S s : Set ℕ)) ∧
        ∀ s, (S s).image (rk s) = Finset.range (S s).card :=
    ⟨_, fun s => strictMonoOn_place (S s), fun s => image_place (S s)⟩
  let g : Port β → Port β := fun p => ((p.1.1, rk (side p) p.1.2), p.2)
  have hS : ∀ p ∈ ends l, p.1.2 ∈ S (side p) := fun p hp => by
    rw [hSdef]
    exact Finset.mem_image.2 ⟨p, by simp [hp], rfl⟩
  have hcard : ∀ s, (S s).card = sideDegree (sidePairs l) s := fun s => by
    rw [hSdef, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (hnd.filter _),
      ← List.countP_eq_length_filter, countP_side hne]
    rintro ⟨⟨b, i⟩, e⟩ hp ⟨⟨b', j⟩, e'⟩ hq (hpq : i = j)
    simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq] at hp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hp.2.trans hq.2.symm : (b, e) = (b', e'))
    subst hpq
    rfl
  have hends : ends (l.map (Prod.map g g)) = (ends l).map g := by
    simp [ends, List.map_flatMap, List.flatMap_map]
  have hkey : ∀ p ∈ ends l, ∀ q ∈ ends l,
      key pos (g p) < key pos (g q) ↔ key pos p < key pos q := by
    intro p hp q hq
    show key pos ((p.1.1, rk (side p) p.1.2), p.2) < key pos ((q.1.1, rk (side q) q.1.2), q.2) ↔ _
    have hp' := hS p hp
    have hq' := hS q hq
    revert hp' hq'
    clear hp hq
    obtain ⟨⟨b, i⟩, e⟩ := p
    obtain ⟨⟨b', j⟩, e'⟩ := q
    intro hp' hq'
    simp only [key, side, Prod.Lex.toLex_lt_toLex] at hp' hq' ⊢
    refine or_congr Iff.rfl (and_congr_right fun h => ?_)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpos h)
    have h1 := (hmono (b, e)).lt_iff_lt hp' hq'
    have h2 := (hmono (b, e)).lt_iff_lt hq' hp'
    cases e <;> simp [h1, h2]
  refine ⟨l.map (Prod.map g g), ⟨?_, fun p hp => ?_, fun c hc' => ?_⟩, ?_, ?_⟩
  · rw [hends]
    refine hnd.map_on fun p hp q hq h => ?_
    rcases lt_trichotomy (key pos p) (key pos q) with h' | h' | h'
    · exact absurd ((hkey p hp q hq).2 h') (by rw [h]; exact lt_irrefl _)
    · exact key_injective hpos h'
    · exact absurd ((hkey q hq p hp).2 h') (by rw [h]; exact lt_irrefl _)
  · rw [hends, List.mem_map] at hp ⊢
    obtain ⟨⟨⟨b, j⟩, e⟩, hq, rfl⟩ := hp
    have hlt : rk (b, e) j ∈ Finset.range (S (b, !e)).card := by
      rw [show (S (b, !e)).card = (S (b, e)).card by
        rw [hcard, hcard]; cases e <;> simp [hb b], ← himage]
      exact Finset.mem_image_of_mem _ (hS _ hq)
    rw [← himage, Finset.mem_image] at hlt
    obtain ⟨i, hi, heq⟩ := hlt
    rw [hSdef] at hi
    obtain ⟨⟨⟨b', i'⟩, e'⟩, hr, hri⟩ := Finset.mem_image.1 hi
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, side, Prod.mk.injEq] at hr
    obtain ⟨hr, rfl, rfl⟩ := hr
    simp only at hri
    subst hri
    exact ⟨_, hr, by simp [g, partner, side, heq]⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
    exact hd x hx
  · intro x' hx' y' hy' hxy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    have mem : ∀ c ∈ l, c.1 ∈ ends l ∧ c.2 ∈ ends l := fun c h =>
      ⟨List.mem_flatMap.2 ⟨c, h, by simp⟩, List.mem_flatMap.2 ⟨c, h, by simp⟩⟩
    obtain ⟨x1, x2⟩ := mem x hx
    obtain ⟨y1, y2⟩ := mem y hy
    refine hc x hx y hy ?_
    simp only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd] at hxy ⊢
    rw [hkey _ x1 _ y1, hkey _ y1 _ x2, hkey _ x2 _ y1, hkey _ y1 _ x1, hkey _ x1 _ y2,
      hkey _ y2 _ x2, hkey _ x2 _ y2, hkey _ y2 _ x1] at hxy
    exact hxy
  · simp only [sidePairs, List.map_map]
    rfl

/-- A balanced part of a realisable count is realisable. -/
lemma IsRealisable.mono {R K : Type*} [CommRing R] [Ring K] [Algebra R K] {C : Rules β R K}
    {m m' : Multiset (Sym2 (β × Bool))} (hm : IsRealisable C m) (hle : m' ≤ m)
    (hb : IsBalanced m') : IsRealisable C m' := by
  classical
  refine ⟨hm.1.mono hle hb, ?_⟩
  obtain ⟨⟨-, hnc, -⟩, l, hl, hc, rfl⟩ := hm
  obtain ⟨l', hsub, hl'⟩ : ∃ l', List.Sublist l' l ∧ sidePairs l' = m' := by
    clear hnc hl hc hb
    induction l generalizing m' with
    | nil => exact ⟨[], List.Sublist.refl _, (Multiset.le_zero.1 hle).symm⟩
    | cons c l ih =>
      by_cases hmem : sidePair c ∈ m'
      · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
        obtain ⟨l', h1, h2⟩ := ih ((Multiset.cons_le_cons_iff _).1 hle)
        refine ⟨c :: l', h1.cons_cons c, ?_⟩
        rw [← h2]
        rfl
      · obtain ⟨l', h1, h2⟩ := ih ((Multiset.le_cons_of_notMem hmem).1 hle)
        exact ⟨l', h1.cons c, h2⟩
  have hnd : (ends l').Nodup := by
    refine hl.nodup.sublist ?_
    clear * - hsub
    induction hsub with
    | slnil => exact List.Sublist.refl _
    | cons a _ ih => rw [ends_cons]; exact (ih.cons _).cons _
    | cons_cons a _ ih => rw [ends_cons, ends_cons]; exact (ih.cons_cons _).cons_cons _
  obtain ⟨l'', h1, h2, h3⟩ := exists_renumber C.pos_injective hnd
    (fun c h e => hnc.1 _ (mem_sidePairs (hsub.subset h)) e) (hl' ▸ hb)
    (fun x hx y hy => hc x (hsub.subset hx) y (hsub.subset hy))
    fun c h => hl.disc_eq c (hsub.subset h)
  exact ⟨l'', h1, h2, h3.trans hl'⟩

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] {C : Rules β R K}

/-- A diagram times a power of another is, up to a unit, the skein of a diagram with the
corresponding count. -/
theorem exists_val_pow_mul {a b : List (Port β × Port β)} (ha : IsState C.disc a)
    (hb : IsState C.disc b) : ∀ j : ℕ, ∃ l, IsState C.disc l ∧
      sidePairs l = j • sidePairs a + sidePairs b ∧
        UnitMultiple R (C.val l) (C.val a ^ j * C.val b) := by
  intro j
  induction j with
  | zero => exact ⟨b, hb, by simp, 1, by simp⟩
  | succ j ih =>
    obtain ⟨l, hl, hp, hv⟩ := ih
    obtain ⟨l', hl', hv', hp', -⟩ := C.exists_mul ha hl
    obtain ⟨u, hu⟩ := hv
    obtain ⟨v, hv⟩ := hv'
    exact ⟨l', hl', by rw [hp', hp, succ_nsmul', add_assoc], v * u,
      by rw [hv, hu, mul_smul_comm, smul_smul, pow_succ', mul_assoc, Units.val_mul]⟩

/-- An algebra spanned by chord diagrams in which the skein of every connected crossingless
diagram without turns satisfies a monic equation over a subalgebra, coefficients on the left, is
finite over that subalgebra. -/
theorem moduleFinite_subalgebra [Finite β] (Z : Subalgebra R K)
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤)
    (hint : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
      ∃ n, C.val l ^ n ∈ Submodule.span Z ((fun j => C.val l ^ j) '' Set.Iio n)) :
    Module.Finite Z K := by
  classical
  have := Fintype.ofFinite β
  -- the minimal realisable counts
  set P : Multiset (Sym2 (β × Bool)) → Prop := fun m => m ≠ 0 ∧ IsRealisable C m
  have hmin : {m | Minimal P m}.Finite := by
    let F : Multiset (Sym2 (β × Bool)) → Sym2 (β × Bool) → ℕ := fun m z => m.count z
    refine Set.Finite.of_finite_image ?_ (f := F)
      fun m _ m' _ h => Multiset.ext.2 (congrFun h)
    refine WellQuasiOrderedLE.finite_of_isAntichain ?_
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ hne hle
    exact hne (congrArg F (hm'.eq_of_le hm.prop (Multiset.le_iff_count.2 hle)))
  have : Finite {m // Minimal P m} := hmin.to_subtype
  have := Fintype.ofFinite {m // Minimal P m}
  choose a ha hac hap using fun x : {m // Minimal P m} => x.2.prop.2.2
  have hturn : ∀ x, ¬HasTurn (a x) := fun x ⟨c, hc, he⟩ =>
    x.2.prop.2.1.2.1.1 (sidePair c) (hap x ▸ mem_sidePairs hc) he
  -- a diagram with minimal count is connected
  have hconn : ∀ x, IsConnected C.disc (a x) := by
    refine fun x => ⟨fun h => x.2.prop.1 (by rw [← hap x, h]; rfl), fun l' hsub hl' => ?_⟩
    refine or_iff_not_imp_left.2 fun hne => hsub.eq_of_length ?_
    have hle : sidePairs l' ≤ x.1 := hap x ▸ Multiset.coe_le.2 (hsub.map _).subperm
    have hne0 : sidePairs l' ≠ 0 := by
      simpa [sidePairs] using hne
    have hb := hl'.isBalanced fun c hc he => hturn x ⟨c, hsub.subset hc, he⟩
    rw [Rules.length_eq_card, Rules.length_eq_card (a x), hap x,
      x.2.eq_of_le (y := sidePairs l') ⟨hne0, x.2.prop.2.mono hle hb⟩ hle]
  choose n hn using fun x : {m // Minimal P m} =>
    hint (a x) (ha x) (hac x) (hturn x) (hconn x)
  -- the counts that contain no such multiple
  set B : Set (Multiset (Sym2 (β × Bool))) :=
    {m | IsRealisable C m ∧ ∀ x : {m // Minimal P m}, ¬n x • x.1 ≤ m}
  have hB : B.Finite := by
    have hdec : ∀ k m, IsRealisable C m → Multiset.card m ≤ k →
        ∃ c : {m // Minimal P m} → ℕ, ∑ x, c x • x.1 = m := by
      intro k
      induction k with
      | zero =>
        intro m _ hk
        exact ⟨0, by simp [Multiset.card_eq_zero.1 (Nat.le_zero.1 hk)]⟩
      | succ k ih =>
        intro m hm hk
        by_cases h0 : m = 0
        · exact ⟨0, by simp [h0]⟩
        obtain ⟨x, hxm, hx⟩ := exists_minimal_le_of_wellFoundedLT P m ⟨h0, hm⟩
        obtain ⟨y, hy⟩ := Multiset.le_iff_exists_add.1 hxm
        have hxpos := Multiset.card_pos.2 hx.prop.1
        have hycard : Multiset.card y ≤ k := by
          rw [hy, Multiset.card_add] at hk
          omega
        obtain ⟨c, hc⟩ := ih y (hm.mono (hy ▸ Multiset.le_add_left _ _)
          (hx.prop.2.1.1.of_add (hy ▸ hm.1.1))) hycard
        refine ⟨c + Pi.single ⟨x, hx⟩ 1, ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc]
        rw [Finset.sum_eq_single ⟨x, hx⟩ (fun z _ hz => by simp [hz]) (by simp)]
        simp [hy, add_comm]
    refine ((Set.finite_range fun c : ∀ x : {m // Minimal P m}, Fin (n x + 1) =>
      ∑ x, (c x : ℕ) • x.1)).subset ?_
    rintro m ⟨hm, hno⟩
    obtain ⟨c, hc⟩ := hdec _ m hm le_rfl
    have hlt : ∀ x, c x < n x + 1 := fun x => by
      by_contra h
      refine hno x (le_trans ?_
          (hc ▸ Finset.single_le_sum (f := fun x => c x • x.1) (fun z _ => zero_le)
        (Finset.mem_univ x) : c x • x.1 ≤ m))
      exact nsmul_le_nsmul_left (zero_le) (by omega)
    exact ⟨fun x => ⟨c x, hlt x⟩, hc⟩
  choose rp hrep using fun m : B => m.2.1.2
  set G : Set K := insert 1 ((fun m : B => C.val (rp m)) '' Set.univ)
  have hGfin : G.Finite := by
    have := hB.to_subtype
    exact (Set.finite_univ.image _).insert _
  set M : Submodule Z K := Submodule.span Z G
  have hsmul : ∀ (r : R) x, x ∈ M → r • x ∈ M := fun r x hx => by
    have := M.smul_mem (algebraMap R Z r) hx
    rwa [algebraMap_smul] at this
  have hall : ∀ N, ∀ l, IsState C.disc l → l.length = N → C.val l ∈ M := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro l hl hN
    have hlow : ∀ x ∈ C.lower N, x ∈ M := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨l', ⟨hl', hlt⟩, rfl⟩ := hx; exact ih _ hlt l' hl' rfl
      | zero => exact M.zero_mem
      | add _ _ _ _ h h' => exact M.add_mem h h'
      | smul r x _ h => exact hsmul r x h
    -- reduce to one crossingless diagram without turns
    suffices hcl : ∀ l₀, IsState C.disc l₀ → l₀.length = N → IsCrossingless C.pos l₀ →
        C.val l₀ ∈ M by
      refine Submodule.span_induction (p := fun x _ => x ∈ M) ?_ M.zero_mem
        (fun _ _ _ _ h h' => M.add_mem h h') (fun r x _ h => hsmul r x h)
        (C.val_mem_resolved hl)
      rintro _ ⟨l₀, ⟨hl₀, hlen, hc, -⟩, rfl⟩
      exact hcl l₀ hl₀ (hlen.trans hN) hc
    intro l₀ hl₀ hlen hc
    by_cases ht : HasTurn l₀
    · exact hlow _ (hlen ▸ C.val_mem_lower_of_hasTurn hl₀ ht)
    have hnc := isNoncrossing_sidePairs C.pos_injective hc ht
    have hreal : IsRealisable C (sidePairs l₀) :=
      ⟨⟨hl₀.isBalanced fun c hcm he => ht ⟨c, hcm, he⟩, hnc, fun s t hst => by
        obtain ⟨c, hcm, e⟩ := List.mem_map.1 (show s(s, t) ∈ l₀.map sidePair from hst)
        have := hl₀.disc_eq c hcm
        simp only [sidePair, Sym2.eq_iff] at e
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [this, this.symm]⟩, l₀, hl₀, hc, rfl⟩
    have main : ∀ {l'}, IsState C.disc l' → sidePairs l' = sidePairs l₀ → C.val l' ∈ M →
        C.val l₀ ∈ M := by
      intro l' hl' hp hv
      have h' := C.agree_rep hl' hp hreal.1
      rw [Rules.length_eq_card, hp, ← Rules.length_eq_card] at h'
      obtain ⟨u, hu⟩ := (C.agree_rep hl₀ rfl hreal.1).trans h'.symm
      have h := M.add_mem (hlow _ (hlen ▸ hu)) (hsmul (u : R) _ hv)
      convert h using 1
      exact (sub_add_cancel _ _).symm
    by_cases hmB : sidePairs l₀ ∈ B
    · exact main (hrep ⟨_, hmB⟩).1 (hrep ⟨_, hmB⟩).2.2
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨_, hmB⟩, trivial, rfl⟩))
    obtain ⟨x, hx⟩ : ∃ x : {m // Minimal P m}, n x • x.1 ≤ sidePairs l₀ := by
      by_contra h
      exact hmB ⟨hreal, fun x hx => h ⟨x, hx⟩⟩
    obtain ⟨y, hy⟩ := Multiset.le_iff_exists_add.1 hx
    obtain ⟨-, b, hb, -, hbp⟩ := hreal.mono
      (hy ▸ Multiset.le_add_left _ _) ((x.2.prop.2.1.1.nsmul (n x)).of_add (hy ▸ hreal.1.1))
    obtain ⟨l', hl', hp', hv'⟩ := exists_val_pow_mul (ha x) hb (n x)
    refine main hl' (by rw [hp', hap, hbp, hy]) ?_
    obtain ⟨u, hu⟩ := hv'
    rw [hu]
    refine hsmul (u : R) _ ?_
    refine Submodule.span_induction (p := fun z _ => z * C.val b ∈ M) ?_
      (by simp) (fun _ _ _ _ h h' => by rw [add_mul]; exact M.add_mem h h')
      (fun c z _ h => by
        rw [show c • z * C.val b = c • (z * C.val b) from mul_assoc (c : K) z (C.val b)]
        exact M.smul_mem c h)
      (hn x)
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨l'', hl'', hp'', hv''⟩ := exists_val_pow_mul (ha x) hb j
    obtain ⟨v, hv⟩ := hv''
    suffices hl : C.val l'' ∈ M by
      have := hsmul (↑v⁻¹ : R) _ hl
      rwa [hv, smul_smul, Units.inv_mul, one_smul] at this
    refine ih _ ?_ l'' hl'' rfl
    have hapos : 0 < Multiset.card x.1 := Multiset.card_pos.2 x.2.prop.1
    have h1 := congrArg Multiset.card hp''
    have h2 := congrArg Multiset.card hy
    simp only [Multiset.card_add, Multiset.card_nsmul, ← Rules.length_eq_card] at h1 h2
    rw [Rules.length_eq_card (a x), hap, Rules.length_eq_card b, hbp] at h1
    have : j * Multiset.card x.1 < n x * Multiset.card x.1 :=
      Nat.mul_lt_mul_of_pos_right hj hapos
    omega
  refine ⟨⟨hGfin.toFinset, ?_⟩⟩
  rw [hGfin.coe_toFinset]
  refine Submodule.eq_top_iff'.2 fun z => ?_
  refine Submodule.span_induction (p := fun z _ => z ∈ M) ?_ M.zero_mem
    (fun _ _ _ _ h h' => M.add_mem h h') (fun r x _ h => hsmul r x h)
    (hspan.symm ▸ Submodule.mem_top : z ∈ Submodule.span R (C.val '' {l | IsState C.disc l}))
  rintro _ ⟨l, hl, rfl⟩
  exact hall _ l hl rfl

/-- An algebra spanned by chord diagrams in which the skein of every connected crossingless
diagram without turns satisfies a monic equation with central coefficients is finite over its
centre. -/
theorem moduleFinite_center [Finite β]
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤)
    (hint : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
      ∃ n, C.val l ^ n ∈ Submodule.span (Subalgebra.center R K)
        ((fun j => C.val l ^ j) '' Set.Iio n)) :
    Module.Finite (Subalgebra.center R K) K :=
  moduleFinite_subalgebra _ hspan hint

/-- An algebra spanned by chord diagrams is finite over a subalgebra when the skein of every
connected crossingless diagram without turns is a unit multiple of an element at which some monic
polynomial, not constant, takes a value in the subalgebra. -/
theorem moduleFinite_subalgebra_of_aeval_mem [Finite β] (Z : Subalgebra R K)
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤)
    (hint : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l → ∃ x, UnitMultiple R (C.val l) x ∧ ∃ P : Polynomial R,
        P.Monic ∧ 0 < P.natDegree ∧ Polynomial.aeval x P ∈ Z) :
    Module.Finite Z K := by
  refine moduleFinite_subalgebra Z hspan fun l hl hc ht hcn => ?_
  obtain ⟨x, ⟨u, hu⟩, P, hP, hdeg, hz⟩ := hint l hl hc ht hcn
  set n := P.natDegree
  refine ⟨n, ?_⟩
  set S := Submodule.span Z ((fun j => C.val l ^ j) '' Set.Iio n)
  have hS : ∀ (r : R) (j : ℕ), j < n → r • C.val l ^ j ∈ S := fun r j hj => by
    have := S.smul_mem (algebraMap R Z r)
      (Submodule.subset_span (Set.mem_image_of_mem _ hj))
    rwa [algebraMap_smul] at this
  have hone : ∀ z ∈ Z, z ∈ S := fun z hz => by
    simpa [Subalgebra.smul_def] using
      S.smul_mem (⟨z, hz⟩ : Z) (Submodule.subset_span ⟨0, hdeg, rfl⟩)
  have e : x ^ n = Polynomial.aeval x P - ∑ j ∈ Finset.range n, P.coeff j • x ^ j := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_smul,
      add_sub_cancel_left]
  rw [hu, smul_pow, e, smul_sub, Finset.smul_sum]
  refine S.sub_mem (hone _ (Subalgebra.smul_mem _ hz _)) (S.sum_mem fun j hj => ?_)
  have hxj : x ^ j = (↑(u⁻¹ ^ j) : R) • C.val l ^ j := by
    rw [hu, smul_pow, smul_smul, Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow,
      one_smul]
  rw [hxj, smul_smul, smul_smul]
  exact hS _ j (Finset.mem_range.1 hj)

/-- The rules pass to the image under a homomorphism of algebras. -/
def mapAlgHom (C : Rules β R K) {K' : Type*} [Ring K'] [Algebra R K'] (f : K →ₐ[R] K') :
    Rules β R K' where
  pos := C.pos
  pos_injective := C.pos_injective
  disc := C.disc
  disc_mono := C.disc_mono
  val l := f (C.val l)
  val_nil := by rw [C.val_nil, map_one]
  val_flip pre a b post h := (C.val_flip pre a b post h).imp fun u hu => by rw [hu, map_smul]
  val_comm pre x y post h h' :=
    (C.val_comm pre x y post h h').imp fun u hu => by rw [hu, map_smul]
  val_skein pre a c b d post h h' := by
    obtain ⟨u, v, u', v', h₁, h₂⟩ := C.val_skein pre a c b d post h h'
    exact ⟨u, v, u', v', by rw [h₁, map_add, map_smul, map_smul],
      by rw [h₂, map_add, map_smul, map_smul]⟩
  val_turn a b rest h h₁ h₂ h₃ := by
    obtain ⟨l', hl', hlen, hends, hcut, r, hr⟩ := C.val_turn a b rest h h₁ h₂ h₃
    exact ⟨l', hl', hlen, hends, hcut, r, by rw [hr, map_smul]⟩
  val_append l l' h h' h'' :=
    (C.val_append l l' h h' h'').imp fun u hu => by rw [hu, map_smul, map_mul]
  val_relabel l g h h' := (C.val_relabel l g h h').imp fun u hu => by rw [hu, map_smul]

/-- An image of an algebra spanned by chord diagrams is a finite module as soon as there the
skein of every connected crossingless diagram without turns is integral. -/
theorem moduleFinite_of_isIntegral [Finite β] {K' : Type*} [Ring K'] [Algebra R K']
    (f : K →ₐ[R] K') (hf : Function.Surjective f)
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤)
    (hint : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
      IsIntegral R (f (C.val l))) :
    Module.Finite R K' := by
  have hspan' : Submodule.span R ((C.mapAlgHom f).val '' {l | IsState C.disc l}) = ⊤ := by
    rw [show (C.mapAlgHom f).val = f.toLinearMap ∘ C.val from rfl, Set.image_comp,
      ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.2 hf]
  have key : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
      ∃ n, f (C.val l) ^ n ∈ Submodule.span (⊥ : Subalgebra R K')
        ((fun j => f (C.val l) ^ j) '' Set.Iio n) := by
    intro l hl hc ht hne
    obtain ⟨P, hP, hP0⟩ := hint l hl hc ht hne
    refine ⟨P.natDegree, ?_⟩
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
      one_mul, add_eq_zero_iff_eq_neg'] at hP0
    rw [hP0]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    refine Submodule.smul_mem _ (algebraMap R (⊥ : Subalgebra R K') (P.coeff j))
      (Submodule.subset_span ⟨j, Finset.mem_range.1 hj, rfl⟩)
  have := moduleFinite_subalgebra (C := C.mapAlgHom f) ⊥ hspan' key
  have : Module.Finite R (⊥ : Subalgebra R K') :=
    Module.Finite.of_surjective (Algebra.linearMap R (⊥ : Subalgebra R K')) fun ⟨_, hx⟩ => by
      obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
      exact ⟨r, rfl⟩
  exact Module.Finite.trans (⊥ : Subalgebra R K') K'

end Rules

end Canon.ChordCalculus
