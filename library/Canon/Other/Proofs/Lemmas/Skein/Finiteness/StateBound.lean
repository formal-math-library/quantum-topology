import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMatchings
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Orientation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card

/-!
# Spanning states of chord diagrams, counted

In the chord calculus of discs with bands, the diagrams with at most `W` chords are combinations
of crossingless diagrams without turns, and up to units such a diagram is determined by the number
of strands in each band and a crossingless matching without returns at each disc. So the diagrams
with at most `W` chords are spanned by no more diagrams than the graph has states at level `W`.
-/

noncomputable section

open Function Finset Sum

namespace Canon.ChordCalculus

variable {β : Type*}

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- A unit multiple of a unit multiple is a unit multiple. -/
private lemma unitMultiple_trans {x y z : K} (h : UnitMultiple R x y) (h' : UnitMultiple R y z) :
    UnitMultiple R x z := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u * v, by rw [Units.val_mul, mul_smul]⟩

/-- Being a unit multiple is symmetric. -/
private lemma unitMultiple_symm {x y : K} (h : UnitMultiple R x y) : UnitMultiple R y x := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [smul_smul, Units.inv_mul, one_smul]⟩

/-- Turning chords round changes a diagram by a unit. -/
private lemma unitMultiple_map_flip (σ : Port β × Port β → Port β × Port β)
    (hσ : ∀ c, σ c = c ∨ σ c = c.swap) : ∀ (post pre : List (Port β × Port β)),
    IsState C.disc (pre ++ post) →
      UnitMultiple R (C.val (pre ++ post.map σ)) (C.val (pre ++ post))
  | [], pre, _ => ⟨1, by simp⟩
  | c :: post, pre, h => by
    have hc : UnitMultiple R (C.val (pre ++ σ c :: post)) (C.val (pre ++ c :: post)) ∧
        IsState C.disc (pre ++ σ c :: post) := by
      rcases hσ c with e | e <;> rw [e]
      · exact ⟨⟨1, by simp⟩, h⟩
      · refine ⟨C.val_flip pre c.1 c.2 post h, h.of_ends_perm ?_ fun d hd => ?_⟩
        · simpa using (List.Perm.swap c.2 c.1 (ends post)).append_left (ends pre)
        · simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with hd | rfl | hd
          · exact h.disc_eq d (by simp [hd])
          · exact (h.disc_eq c (by simp)).symm
          · exact h.disc_eq d (by simp [hd])
    have := unitMultiple_map_flip σ hσ post (pre ++ [σ c]) (by simpa using hc.2)
    simpa using unitMultiple_trans (by simpa using this) hc.1

/-- Crossingless diagrams with the same strands and the same chords, in any order and directions,
are unit multiples of each other. -/
theorem unitMultiple_of_mate_eq {l l' : List (Port β × Port β)} (hl : IsState C.disc l)
    (hl' : IsState C.disc l') (hc : IsCrossingless C.pos l)
    (he : ∀ p, p ∈ ends l' ↔ p ∈ ends l) (hm : ∀ p ∈ ends l, mate l' p = mate l p) :
    UnitMultiple R (C.val l') (C.val l) := by
  classical
  let σ : Port β × Port β → Port β × Port β := fun c => if c ∈ l then c else c.swap
  have hσ : ∀ c, σ c = c ∨ σ c = c.swap := fun c => by simp only [σ]; split <;> simp
  have hmem : ∀ c ∈ l', σ c ∈ l ∧ (c ∈ l ∨ c.swap ∈ l) := by
    intro c hc'
    have hp : c.1 ∈ ends l := (he _).1 (mem_ends_of_mem hc').1
    have h2 : mate l c.1 = c.2 := (hm _ hp).symm.trans (mate_of_mem hl'.nodup hc').1
    obtain ⟨d, hd, hd'⟩ := exists_chord hl.nodup hp
    rw [h2] at hd'
    rcases hd' with rfl | rfl
    · exact ⟨by simp [σ, hd], .inl hd⟩
    · have : c.swap ∈ l := hd
      refine ⟨?_, .inr this⟩
      simp only [σ]
      split <;> assumption
  have hnd' : l'.Nodup := by
    refine List.nodup_iff_sublist.2 fun c hs => ?_
    have := (hl'.nodup).sublist (hs.flatMap (fun c => [c.1, c.2]))
    simp at this
  have hnd : l.Nodup := by
    refine List.nodup_iff_sublist.2 fun c hs => ?_
    have := (hl.nodup).sublist (hs.flatMap (fun c => [c.1, c.2]))
    simp at this
  have hperm : l.Perm (l'.map σ) := by
    refine (List.perm_ext_iff_of_nodup hnd (hnd'.map_on fun x hx y hy hxy => ?_)).2 fun d => ?_
    · refine eq_of_mem_of_mem hl'.nodup hx hy (p := (σ x).1) ?_ ?_
      · rcases hσ x with e | e <;> simp [e]
      · rw [hxy]; rcases hσ y with e | e <;> simp [e]
    · rw [List.mem_map]
      refine ⟨fun hd => ?_, ?_⟩
      · obtain ⟨c, hc', hdc⟩ := exists_chord hl'.nodup ((he d.1).2 (mem_ends_of_mem hd).1)
        refine ⟨c, hc', eq_of_mem_of_mem hl.nodup (hmem c hc').1 hd (p := d.1) ?_ (.inl rfl)⟩
        rcases hdc with e | e <;> rcases hσ c with e' | e' <;> rw [e', e] <;> simp
      · rintro ⟨c, hc', rfl⟩
        exact (hmem c hc').1
  refine unitMultiple_trans (unitMultiple_symm (C.unitMultiple_map_flip σ hσ l' [] (by simpa)))
    ?_
  refine perm_invariant (Q := fun m => l.Perm m)
    (P := fun m => UnitMultiple R (C.val m) (C.val l)) (fun _ _ h h' => h'.trans h) ?_ hperm []
    (List.Perm.refl l) ⟨1, by simp⟩
  intro pre x y post hp h
  exact unitMultiple_trans (C.val_comm pre x y post (hl.perm hp)
    (hc x (hp.mem_iff.2 (by simp)) y (hp.mem_iff.2 (by simp)))) h

end Rules

/-- In the row of blocks the points of an earlier block come first. -/
private lemma finSigmaFinEquiv_lt {m : ℕ} {n : Fin m → ℕ} {z z' : Σ i, Fin (n i)}
    (h : z.1 < z'.1 ∨ (z.1 = z'.1 ∧ (z.2 : ℕ) < z'.2)) :
    (finSigmaFinEquiv z : ℕ) < finSigmaFinEquiv z' := by
  classical
  have hsum : ∀ i : Fin m, ∑ j : Fin (i : ℕ), n (Fin.castLE i.isLt.le j) = ∑ j ∈ Finset.Iio i, n j
      :=
    fun i => by
      refine Finset.sum_bij (fun j _ => Fin.castLE i.isLt.le j)
        (fun j _ => Finset.mem_Iio.2 (Fin.lt_def.2 j.isLt))
        (fun j _ k _ e => Fin.castLE_injective _ e)
        (fun j hj => ⟨⟨j, Fin.lt_def.1 (Finset.mem_Iio.1 hj)⟩, Finset.mem_univ _, rfl⟩)
        fun j _ => rfl
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hsum, hsum]
  rcases h with h | ⟨h₁, h₂⟩
  · have := Finset.sum_le_sum_of_subset (f := n)
      (show insert z.1 (Finset.Iio z.1) ⊆ Finset.Iio z'.1 from
        Finset.insert_subset (Finset.mem_Iio.2 h) fun j hj =>
          Finset.mem_Iio.2 ((Finset.mem_Iio.1 hj).trans h))
    rw [Finset.sum_insert (by simp)] at this
    have := z.2.isLt
    omega
  · have : ∑ j ∈ Finset.Iio z.1, n j = ∑ j ∈ Finset.Iio z'.1, n j := by rw [h₁]
    omega

variable {d : ℕ}

/-- The port with a given block and place in it. -/
private def blockPort (sides : Fin d → β × Bool) (n : β → ℕ) (z : Σ i, Fin (n (sides i).1)) :
    Port β :=
  (((sides z.1).1, if (sides z.1).2 then n (sides z.1).1 - 1 - (z.2 : ℕ) else (z.2 : ℕ)),
    (sides z.1).2)

/-- The port at a place of the row of a vertex, for the given sides in their order on the boundary
and numbers of strands of the bands. -/
private def rowPort (sides : Fin d → β × Bool) (n : β → ℕ) (x : Fin (∑ i, n (sides i).1)) :
    Port β :=
  blockPort sides n (finSigmaFinEquiv.symm x)

/-- The side of the port at a place is that of its block. -/
private lemma side_rowPort (sides : Fin d → β × Bool) (n : β → ℕ)
    (x : Fin (∑ i, n (sides i).1)) :
    side (rowPort sides n x) = sides (finSigmaFinEquiv.symm x).1 := rfl

/-- The strand of the port at a place exists. -/
private lemma rowPort_lt (sides : Fin d → β × Bool) (n : β → ℕ)
    (x : Fin (∑ i, n (sides i).1)) :
    (rowPort sides n x).1.2 < n (rowPort sides n x).1.1 := by
  simp only [rowPort, blockPort]
  have := (finSigmaFinEquiv.symm x).2.isLt
  split <;> omega

/-- Every strand end on one of the sides has a place. -/
private lemma exists_rowPort_eq (sides : Fin d → β × Bool) (n : β → ℕ) (p : Port β)
    (hp : side p ∈ Set.range sides) (hlt : p.1.2 < n p.1.1) : ∃ x, rowPort sides n x = p := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨⟨b, j⟩, t⟩ := p
  simp only [side] at hi
  have hn : n (sides i).1 = n b := by rw [hi]
  refine ⟨finSigmaFinEquiv ⟨i, ⟨if t then n b - 1 - j else j,
    by simp only at hlt; split <;> omega⟩⟩, ?_⟩
  rw [rowPort, Equiv.symm_apply_apply, blockPort]
  simp only at hlt
  cases t <;> simp [hi]
  omega

/-- The places follow each other as the ports on the boundary. -/
private lemma strictMono_key_rowPort {pos : β × Bool → ℕ} {sides : Fin d → β × Bool}
    (hs : StrictMono fun i => pos (sides i)) (n : β → ℕ) :
    StrictMono fun x => key pos (rowPort sides n x) := by
  intro x y hxy
  obtain ⟨⟨i, t⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, u⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  simp only [rowPort, Equiv.symm_apply_apply]
  simp only [blockPort, key, side, Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inl (hs h)
  · refine .inr ⟨rfl, ?_⟩
    have htu : (t : ℕ) < u := by
      rcases lt_trichotomy (t : ℕ) u with h | h | h
      · exact h
      · rw [Fin.ext h] at hxy
        exact absurd hxy (lt_irrefl _)
      · exact absurd hxy (not_lt.2 (Fin.le_def.2 (finSigmaFinEquiv_lt
          (n := fun i => n (sides i).1) (z := ⟨i, u⟩) (z' := ⟨i, t⟩) (.inr ⟨rfl, h⟩)).le))
    have := t.isLt
    have := u.isLt
    split <;> omega
  · exact absurd hxy (not_lt.2 (Fin.le_def.2 (finSigmaFinEquiv_lt
      (n := fun i => n (sides i).1) (z := ⟨j, u⟩) (z' := ⟨i, t⟩) (.inl h)).le))

/-- In a crossingless diagram without turns the chords at a vertex make a matching without
returns of the row of the vertex. -/
private lemma exists_rowMatching {disc pos : β × Bool → ℕ} {l : List (Port β × Port β)}
    (hl : IsState disc l) (hc : IsCrossingless pos l) (ht : ¬HasTurn l) {n : β → ℕ}
    (he : ∀ p, p ∈ ends l ↔ p.1.2 < n p.1.1) {sides : Fin d → β × Bool}
    (hs : StrictMono fun i => pos (sides i))
    (hclosed : ∀ s, ∀ i, disc s = disc (sides i) → s ∈ Set.range sides) :
    ∃ D : TL.NoReturnMatching fun i => n (sides i).1,
      ∀ x y, D.1.partner (inr x) = inr y →
        rowPort sides n y = mate l (rowPort sides n x) := by
  have hx : ∀ x, rowPort sides n x ∈ ends l := fun x => (he _).2 (rowPort_lt sides n x)
  have hinj : Injective (rowPort sides n) := fun x y h =>
    (strictMono_key_rowPort hs n).injective (congrArg (key pos) h)
  choose r hr using fun x => exists_rowPort_eq sides n (mate l (rowPort sides n x))
    (hclosed _ _ (hl.mate_spec (hx x)).2.2.2) ((he _).1 (hl.mate_spec (hx x)).1)
  have hr2 : ∀ x, r (r x) = x ∧ r x ≠ x := fun x =>
    ⟨hinj (by rw [hr, hr, (hl.mate_spec (hx x)).2.1]),
      fun h => (hl.mate_spec (hx x)).2.2.1 (by rw [← hr, h])⟩
  have hchord : ∀ x, ∃ c ∈ l, c = (rowPort sides n x, rowPort sides n (r x)) ∨
      c = (rowPort sides n (r x), rowPort sides n x) := fun x => by
    rw [hr]
    exact exists_chord hl.nodup (hx x)
  refine ⟨⟨⟨Sum.elim (fun i => i.elim0) fun x => inr (r x), ?_, ?_, ?_⟩, ?_⟩,
    fun x y h => by rw [← inr_injective h]; exact hr x⟩
  · rintro (i | x)
    exacts [i.elim0, congrArg inr (hr2 x).1]
  · rintro (i | x)
    exacts [i.elim0, fun h => (hr2 x).2 (inr_injective h)]
  · rintro (i | x) (j | y)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    simp only [Sum.elim_inr, PlanarMatching.boundaryPosition_inr]
    rintro ⟨h1, h2, h3⟩
    have hlt : y < x ∧ r x < y ∧ r y < r x := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [Fin.lt_def] <;> omega
    have k1 := strictMono_key_rowPort hs n hlt.1
    have k2 := strictMono_key_rowPort hs n hlt.2.1
    have k3 := strictMono_key_rowPort hs n hlt.2.2
    simp only at k1 k2 k3
    have hcr : Cross pos (rowPort sides n x, rowPort sides n (r x))
        (rowPort sides n y, rowPort sides n (r y)) := by
      intro hiff
      have hy₁ : Between (key pos (rowPort sides n x), key pos (rowPort sides n (r x)))
          (key pos (rowPort sides n y)) := .inr ⟨k2, k1⟩
      rcases hiff.1 hy₁ with ⟨h, -⟩ | ⟨h, -⟩
      · exact lt_asymm h (k3.trans (k2.trans k1))
      · exact lt_asymm h k3
    obtain ⟨c, hc', hcx⟩ := hchord x
    obtain ⟨c', hc'', hcy⟩ := hchord y
    apply hc c hc' c' hc''
    rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl <;>
      simpa only [cross_flip_left, cross_flip_right] using hcr
  · intro x y hxy hblock
    have hxy' : r x = y := inr_injective hxy
    obtain ⟨c, hc', hcx⟩ := hchord x
    have hs' : side (rowPort sides n x) = side (rowPort sides n (r x)) := by
      rw [hxy', side_rowPort, side_rowPort]
      exact congrArg sides hblock
    exact ht ⟨c, hc', by rcases hcx with rfl | rfl; exacts [hs', hs'.symm]⟩

/-- Relabelling that keeps the order of the strands in each band creates no crossing. -/
theorem IsCrossingless.map_relabel {disc pos : β × Bool → ℕ} (hpos : Injective pos)
    {l : List (Port β × Port β)} (hc : IsCrossingless pos l) (hl : IsState disc l)
    {f : β → ℕ → ℕ} (hf : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l}) :
    IsCrossingless pos (l.map (Prod.map (relabel f) (relabel f))) := by
  have hmate : ∀ p ∈ ends l, ∀ q ∈ ends l, key pos p < key pos q →
      key pos (relabel f p) < key pos (relabel f q) := by
    intro p hp q hq hpq
    simp only [key, relabel, side, Prod.Lex.toLex_lt_toLex] at hpq ⊢
    refine hpq.imp id fun ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
    obtain ⟨hb, hs⟩ := Prod.mk.inj (hpos h₁)
    obtain ⟨⟨b, i⟩, s⟩ := p
    obtain ⟨⟨b', j⟩, s'⟩ := q
    simp only at hb hs h₂ ⊢
    subst hb hs
    have hi : ((b, i), false) ∈ ends l := by
      cases s
      exacts [hp, hl.partner_mem _ hp]
    have hj : ((b, j), false) ∈ ends l := by
      cases s
      exacts [hq, hl.partner_mem _ hq]
    cases s
    · simp only [Bool.false_eq_true, if_false, Int.ofNat_lt] at h₂ ⊢
      exact hf b hi hj h₂
    · simp only [if_true, neg_lt_neg_iff, Int.ofNat_lt] at h₂ ⊢
      exact hf b hj hi h₂
  have hiff : ∀ p ∈ ends l, ∀ q ∈ ends l,
      (key pos (relabel f p) < key pos (relabel f q) ↔ key pos p < key pos q) :=
    fun p hp q hq => ⟨fun h => by
      rcases lt_trichotomy (key pos p) (key pos q) with h' | h' | h'
      · exact h'
      · rw [key_injective hpos h'] at h
        exact absurd h (lt_irrefl _)
      · exact absurd h (lt_asymm (hmate q hq p hp h')), hmate p hp q hq⟩
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  obtain ⟨a1, a2⟩ := mem_ends_of_mem hx'
  obtain ⟨b1, b2⟩ := mem_ends_of_mem hy'
  apply hc x' hx' y' hy'
  simpa only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd, hiff _ a1 _ b1,
    hiff _ a1 _ b2, hiff _ a2 _ b1, hiff _ a2 _ b2, hiff _ b1 _ a1, hiff _ b1 _ a2,
    hiff _ b2 _ a1, hiff _ b2 _ a2] using hxy

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- At most as many diagrams as the graph has states at level `W` give, up to units, all
crossingless diagrams without turns with at most `W` chords. Their strands are numbered below
`W`. -/
theorem exists_states [Fintype β] [DecidableEq β] {V : Type*} [Fintype V] [DecidableEq V]
    (endPoint : β × Bool → V) (hdisc : ∀ s t, C.disc s = C.disc t → endPoint s = endPoint t)
    (W : ℕ) :
    ∃ S : Set (List (Port β × Port β)), S.Finite ∧ (S.ncard : ℤ) ≤ TL.stateCount endPoint W ∧
      (∀ l ∈ S, IsState C.disc l ∧ IsCrossingless C.pos l ∧ ¬HasTurn l ∧ l.length ≤ W ∧
        ∀ p ∈ ends l, p.1.2 < W) ∧
      ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l → l.length ≤ W →
        ∃ l' ∈ S, UnitMultiple R (C.val l) (C.val l') := by
  classical
  let e₀ : ∀ v, Fin (Fintype.card {x // endPoint x = v}) ≃ {x // endPoint x = v} :=
    fun v => (Fintype.equivFin _).symm
  let ports : ∀ v, Fin (Fintype.card {x // endPoint x = v}) ≃ {x // endPoint x = v} :=
    fun v => (Tuple.sort fun i => C.pos (e₀ v i).1).trans (e₀ v)
  have hports : ∀ v, StrictMono fun i => C.pos (ports v i).1 := fun v =>
    (Tuple.monotone_sort fun i => C.pos (e₀ v i).1).strictMono_of_injective fun i j h =>
      (ports v).injective (Subtype.ext (C.pos_injective h))
  have hrange : ∀ v s, endPoint s = v → s ∈ Set.range fun i => (ports v i).1 := fun v s hs => by
    obtain ⟨i, hi⟩ := (ports v).surjective ⟨s, hs⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let T : Set (List (Port β × Port β)) := {l | IsState C.disc l ∧ IsCrossingless C.pos l ∧
    ¬HasTurn l ∧ l.length ≤ W ∧ ∃ n : β → ℕ, (∀ b, n b ≤ W) ∧ HasStrands l (fun _ => 0) n}
  let Rep : TL.GraphState endPoint ports W → List (Port β × Port β) → Prop := fun σ l =>
    (∀ p, p ∈ ends l ↔ p.1.2 < (σ.1 p.1.1 : ℕ)) ∧
      ∀ v x y, (σ.2 v).1.partner (inr x) = inr y →
        rowPort (fun i => (ports v i).1) (fun b => σ.1 b) y =
          mate l (rowPort (fun i => (ports v i).1) (fun b => σ.1 b) x)
  have hex : ∀ l ∈ T, ∃ σ, Rep σ l := by
    rintro l ⟨hl, hcl, hturn, hlen, n, hnW, hn⟩
    let c : β → Fin (W + 1) := fun b => ⟨n b, by have := hnW b; omega⟩
    have he : ∀ p, p ∈ ends l ↔ p.1.2 < (c p.1.1 : ℕ) := fun p => by simp [hn p, c]
    choose D hD using fun v => exists_rowMatching hl hcl hturn (n := fun b => (c b : ℕ)) he
      (hports v) fun s i h => hrange v s ((hdisc _ _ h).trans (ports v i).2)
    exact ⟨⟨c, D⟩, he, hD⟩
  have hsame : ∀ σ l l', l ∈ T → l' ∈ T → Rep σ l → Rep σ l' →
      UnitMultiple R (C.val l') (C.val l) := by
    intro σ l l' hl hl' hσ hσ'
    refine C.unitMultiple_of_mate_eq hl.1 hl'.1 hl.2.1 (fun p => (hσ'.1 p).trans (hσ.1 p).symm)
      fun p hp => ?_
    obtain ⟨v, hv⟩ : ∃ v, endPoint (side p) = v := ⟨_, rfl⟩
    obtain ⟨x, rfl⟩ := exists_rowPort_eq (fun i => (ports v i).1) (fun b => (σ.1 b : ℕ)) p
      (hrange v _ hv) ((hσ.1 p).1 hp)
    obtain ⟨y, hy⟩ : ∃ y, (σ.2 _).1.partner (inr x) = inr y := by
      rcases (σ.2 _).1.partner (inr x) with i | y
      exacts [i.elim0, ⟨y, rfl⟩]
    rw [← hσ.2 _ x y hy, ← hσ'.2 _ x y hy]
  -- one diagram for each state that occurs
  have : ∀ σ : {σ // ∃ l ∈ T, Rep σ l}, ∃ l ∈ T, Rep σ.1 l := fun σ => σ.2
  choose pick hpick hpickR using this
  refine ⟨Set.range pick, Set.finite_range _, ?_, ?_, ?_⟩
  · rw [← TL.card_graphState endPoint ports W]
    refine Nat.cast_le.2 (le_trans (le_trans (Set.ncard_le_ncard (t := Set.range pick) subset_rfl)
      ?_) (Fintype.card_subtype_le fun σ => ∃ l ∈ T, Rep σ l))
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Finite.card_range_le pick
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨h1, h2, h3, h4, n, hn, hn'⟩ := hpick σ
    exact ⟨h1, h2, h3, h4, fun p hp => lt_of_lt_of_le ((hn' p).1 hp).2 (by simpa using hn p.1.1)⟩
  · intro l hl hc ht hlen
    have hside : ∀ c ∈ l, side c.1 ≠ side c.2 := fun c hc' e => ht ⟨c, hc', e⟩
    obtain ⟨f, hf, hst, hsp, hfill⟩ := hl.exists_relabel hside
    set l₁ := l.map (Prod.map (relabel f) (relabel f))
    have hT : l₁ ∈ T := by
      refine ⟨hst, hc.map_relabel C.pos_injective hl hf, ?_, by simpa [l₁] using hlen,
        fun b => sideDegree (sidePairs l) (b, false), fun b => ?_, hfill⟩
      · rintro ⟨c, hc', e⟩
        obtain ⟨c', hc'', rfl⟩ := List.mem_map.1 hc'
        exact hside c' hc'' e
      · refine Nat.le_trans ?_ hlen
        rw [length_eq_card l]
        simp only [sideDegree]
        convert Multiset.countP_le_card (p := fun z => (b, false) ∈ z) (sidePairs l)
    obtain ⟨σ, hσ⟩ := hex l₁ hT
    refine ⟨_, ⟨⟨σ, l₁, hT, hσ⟩, rfl⟩, unitMultiple_trans ?_
      (hsame σ _ _ (hpick _) hT (hpickR _) hσ)⟩
    exact unitMultiple_symm (C.val_relabel l f hl hf)

/-- The diagrams with at most `W` chords are spanned by at most as many crossingless diagrams
without turns as the graph has states at level `W`, with strands numbered below `W`. -/
theorem exists_spanning_states [Fintype β] [DecidableEq β] {V : Type*} [Fintype V] [DecidableEq V]
    (endPoint : β × Bool → V) (hdisc : ∀ s t, C.disc s = C.disc t → endPoint s = endPoint t)
    (W : ℕ) :
    ∃ S : Set (List (Port β × Port β)), S.Finite ∧ (S.ncard : ℤ) ≤ TL.stateCount endPoint W ∧
      (∀ l ∈ S, IsState C.disc l ∧ IsCrossingless C.pos l ∧ ¬HasTurn l ∧ l.length ≤ W ∧
        ∀ p ∈ ends l, p.1.2 < W) ∧
      ∀ l, IsState C.disc l → l.length ≤ W → C.val l ∈ Submodule.span R (C.val '' S) := by
  obtain ⟨S, hS, hcard, hmem, hspan⟩ := C.exists_states endPoint hdisc W
  refine ⟨S, hS, hcard, hmem, fun l => ?_⟩
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    intro hl hlen
    refine Submodule.span_le.2 ?_ (C.val_mem_resolved hl)
    rintro _ ⟨m, ⟨hm, hml, hc, -⟩, rfl⟩
    by_cases ht : HasTurn m
    · refine Submodule.span_le.2 ?_ (C.val_mem_lower_of_hasTurn hm ht)
      rintro _ ⟨m', ⟨hm', hlt⟩, rfl⟩
      exact ih _ (hml ▸ hlt) m' rfl hm' (by omega)
    · obtain ⟨m', hm', u, hu⟩ := hspan m hm hc ht (by omega)
      rw [hu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m', hm', rfl⟩)

end Rules

end Canon.ChordCalculus
