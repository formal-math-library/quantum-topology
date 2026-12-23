import Canon.Topology.Knot.Polynomial.Existence.LocalErase
import Canon.Topology.Knot.Polynomial.Existence.TangencyParity

/-!
# The three arcs of a triangle in a disc

A diagram that is a triangle in `K` with layers has there three arcs with six different ends, each
two meeting over exactly one point, the higher indexed arc over the lower one
(`exists_triangleArcs`). The meetings cut out six passes, indexed by the ordered pairs of different
arcs: the pass `(k, l)` is the one of arc `k` at the crossing with arc `l`. On each arc the two
passes follow one another.

The layered arcs are the arcs of the triangle, because two time intervals of one component that
cross `K` from rim to rim and share an inner time are equal (`eq_of_exits`).
-/

open Set Function

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram} {K : Set (ℝ × ℝ)}

/-- A component takes the same value a whole number of turns later. -/
lemma toFun_add_turns (i : Fin D.n) (t : ℝ) (n : ℤ) : D.toFun i (t + n) = D.toFun i t := by
  simpa using (D.periodic i).int_mul n t

/-- Two time intervals with ends on the rim and insides in the interior are equal once they
share an inner time. -/
lemma eq_of_exits {i : Fin D.n} {a b a' b' t : ℝ} (ha : (D.toFun i a).1 ∈ frontier K)
    (hb : (D.toFun i b).1 ∈ frontier K) (ha' : (D.toFun i a').1 ∈ frontier K)
    (hb' : (D.toFun i b').1 ∈ frontier K)
    (hin : ∀ v ∈ Ioo a b, (D.toFun i v).1 ∈ interior K)
    (hin' : ∀ v ∈ Ioo a' b', (D.toFun i v).1 ∈ interior K) (ht : t ∈ Ioo a b)
    (ht' : t ∈ Ioo a' b') : a = a' ∧ b = b' :=
  ⟨le_antisymm (not_lt.1 fun h => ha.2 (hin' a ⟨h, ht.1.trans ht'.2⟩))
      (not_lt.1 fun h => ha'.2 (hin a' ⟨h, ht'.1.trans ht.2⟩)),
    le_antisymm (not_lt.1 fun h => hb'.2 (hin b' ⟨ht.1.trans ht'.2, h⟩))
      (not_lt.1 fun h => hb.2 (hin' b ⟨ht'.1.trans ht.2, h⟩))⟩

variable (D) in
/-- The end over the rim of the arc `e.1`: the last one if `e.2`, else the first. -/
def arcEnd (c : Fin 3 → Fin D.n) (a b : Fin 3 → ℝ) (e : Fin 3 × Bool) : ℝ × ℝ :=
  (D.toFun (c e.1) (bif e.2 then b e.1 else a e.1)).1

/-- Three arcs across `K` with different ends that carry all of the picture there, each two
meeting once, the higher indexed one over the lower. -/
structure TriangleArcs (K : Set (ℝ × ℝ)) (D : PlaneDiagram) where
  /-- The component of each arc. -/
  c : Fin 3 → Fin D.n
  /-- The first time of each arc. -/
  a : Fin 3 → ℝ
  /-- The last time of each arc. -/
  b : Fin 3 → ℝ
  arc : ∀ k, D.IsArcIn K (c k) (a k) (b k)
  ends : Injective (arcEnd D c a b)
  cover : ∀ i t, (D.toFun i t).1 ∈ K →
    ∃ k, ∃ u ∈ Icc (a k) (b k), D.toFun (c k) u = D.toFun i t
  /-- The time on arc `k` of its meeting with arc `l`. -/
  meet : Fin 3 → Fin 3 → ℝ
  meet_mem : ∀ k l, k ≠ l → meet k l ∈ Ioo (a k) (b k)
  meet_eq : ∀ k l, k ≠ l →
    (D.toFun (c k) (meet k l)).1 = (D.toFun (c l) (meet l k)).1
  eq_meet : ∀ k l, k ≠ l → ∀ s ∈ Icc (a k) (b k), ∀ t ∈ Icc (a l) (b l),
    (D.toFun (c k) s).1 = (D.toFun (c l) t).1 → s = meet k l
  lower : ∀ k l, l < k →
    (D.toFun (c l) (meet l k)).2 < (D.toFun (c k) (meet k l)).2

/-- An arc of an interval can only be at the rim at one of its ends. -/
lemma exists_arcEnd_eq {c : Fin 3 → Fin D.n} {a b : Fin 3 → ℝ} {k : Fin 3}
    (harc : D.IsArcIn K (c k) (a k) (b k)) {t : ℝ} (ht : t ∈ Icc (a k) (b k))
    (hf : (D.toFun (c k) t).1 ∈ frontier K) :
    ∃ e, arcEnd D c a b (k, e) = (D.toFun (c k) t).1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · exact absurd (harc.2.2.2.2.1 t h) hf.2

/-- Six points on the rim covered by three arcs are their six ends. -/
lemma arcEnd_injective (hK : IsClosed K) {c : Fin 3 → Fin D.n} {a b : Fin 3 → ℝ}
    (harc : ∀ k, D.IsArcIn K (c k) (a k) (b k))
    (hcov : D.image ∩ K = ⋃ k, (fun t => (D.toFun (c k) t).1) '' Icc (a k) (b k))
    (h6 : (D.image ∩ frontier K).ncard = 6) : Injective (arcEnd D c a b) := by
  have himage : arcEnd D c a b '' univ = D.image ∩ frontier K := by
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨⟨k, e⟩, -, rfl⟩
      refine ⟨mem_iUnion_of_mem (c k) ⟨_, rfl⟩, ?_⟩
      cases e
      exacts [(harc k).2.2.1, (harc k).2.2.2.1]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov.subset ⟨hz.1, hK.frontier_subset hz.2⟩)
      obtain ⟨t, ht, rfl⟩ := hk
      obtain ⟨e, he⟩ := exists_arcEnd_eq (harc k) ht hz.2
      exact ⟨_, mem_univ _, he⟩
  refine injOn_univ.1 (Set.injOn_of_ncard_image_eq ?_ finite_univ)
  rw [himage, h6, ncard_univ, Nat.card_eq_fintype_card]
  rfl

/-- Two arcs with different ends share no point of the link. -/
lemma toFun_ne_of_ends {c : Fin 3 → Fin D.n} {a b : Fin 3 → ℝ}
    (harc : ∀ k, D.IsArcIn K (c k) (a k) (b k)) (hends : Injective (arcEnd D c a b))
    {k l : Fin 3} (hkl : k ≠ l) {s t : ℝ} (hs : s ∈ Icc (a k) (b k))
    (ht : t ∈ Icc (a l) (b l)) : D.toFun (c k) s ≠ D.toFun (c l) t := by
  intro he
  by_cases hrim : (D.toFun (c k) s).1 ∈ frontier K
  · obtain ⟨e, h⟩ := exists_arcEnd_eq (harc k) hs hrim
    obtain ⟨e', h'⟩ := exists_arcEnd_eq (harc l) ht (he ▸ hrim)
    exact hkl (congrArg Prod.fst (hends (h.trans ((congrArg Prod.fst he).trans h'.symm))))
  have hs' : s ∈ Ioo (a k) (b k) :=
    ⟨lt_of_le_of_ne hs.1 fun h => hrim (h ▸ (harc k).2.2.1),
      lt_of_le_of_ne hs.2 fun h => hrim (h ▸ (harc k).2.2.2.1)⟩
  rw [he] at hrim
  have ht' : t ∈ Ioo (a l) (b l) :=
    ⟨lt_of_le_of_ne ht.1 fun h => hrim (h ▸ (harc l).2.2.1),
      lt_of_le_of_ne ht.2 fun h => hrim (h ▸ (harc l).2.2.2.1)⟩
  obtain ⟨hc, n, hn⟩ := D.eq _ _ _ _ he
  have hsh : ∀ v, D.toFun (c k) (v - n) = D.toFun (c l) v := fun v => by
    rw [hc, ← toFun_add_turns (c l) (v - n) n, sub_add_cancel]
  have hab := eq_of_exits (harc k).2.2.1 (harc k).2.2.2.1 (a' := a l - n) (b' := b l - n)
    (t := s) (by rw [hsh]; exact (harc l).2.2.1) (by rw [hsh]; exact (harc l).2.2.2.1)
    (harc k).2.2.2.2.1
    (fun v hv => by
      have := (harc l).2.2.2.2.1 (v + n) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rwa [← hsh, add_sub_cancel_right] at this)
    hs' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  exact hkl (congrArg Prod.fst (@hends (k, false) (l, false)
    (by simp only [arcEnd, cond_false]; rw [hab.1, hsh])))

/-- A triangle with layers in a closed `K` gives three arcs meeting each other once. -/
theorem exists_triangleArcs (hK : IsClosed K) {c : Fin 3 → Fin D.n} {a b : Fin 3 → ℝ}
    (hT : D.IsTriangleIn K) (hL : D.HasLayersIn K c a b) :
    ∃ Y : TriangleArcs K D, Y.c = c ∧ Y.a = a ∧ Y.b = b := by
  obtain ⟨harc, hcov, hlay⟩ := hL
  obtain ⟨cT, aT, bT, hcovT, -, h6, harcT, hdisjT, hrimT, x, -, hx⟩ := hT
  have hends := arcEnd_injective hK harc hcov h6
  -- every point of the link over `K` is on one of the arcs
  have hcover : ∀ i t, (D.toFun i t).1 ∈ K →
      ∃ k, ∃ u ∈ Icc (a k) (b k), D.toFun (c k) u = D.toFun i t := by
    intro i t ht
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov.subset ⟨mem_iUnion_of_mem i ⟨t, rfl⟩, ht⟩)
    obtain ⟨u, hu, he⟩ := hk
    by_cases hsp : D.toFun (c k) u = D.toFun i t
    · exact ⟨k, u, hu, hsp⟩
    obtain ⟨k', l', hlk, p, hp, q, hq, h₁, h₂, h₃⟩ :=
      hlay _ ⟨⟨c k, i, u, t, he, rfl, hsp⟩, ht⟩
    rcases D.no_triple _ _ _ t p q h₁.symm h₂.symm with h | h | h
    · exact ⟨k', p, hp, h.symm⟩
    · exact ⟨l', q, hq, h.symm⟩
    · exact absurd h (toFun_ne_of_ends harc hends hlk.ne' hp hq)
  -- each arc of the triangle is one of the layered arcs
  have hfrT : ∀ j, (D.toFun (cT j) (aT j)).1 ∈ frontier K ∧
      (D.toFun (cT j) (bT j)).1 ∈ frontier K := fun j =>
    ⟨(hrimT.superset (mem_iUnion_of_mem j (mem_insert _ _))).2,
      (hrimT.superset (mem_iUnion_of_mem j (mem_insert_of_mem _ rfl))).2⟩
  have hmatch : ∀ j, ∃ k,
      D.toFun (cT j) '' Icc (aT j) (bT j) = D.toFun (c k) '' Icc (a k) (b k) := by
    intro j
    obtain ⟨hab, -, hinT⟩ := harcT j
    obtain ⟨t, ht⟩ := exists_between hab
    have htint := hinT t ht
    obtain ⟨k, u, hu, he⟩ := hcover (cT j) t (interior_subset htint)
    rw [← he] at htint
    have hu' : u ∈ Ioo (a k) (b k) :=
      ⟨lt_of_le_of_ne hu.1 fun h => (harc k).2.2.1.2 (h ▸ htint),
        lt_of_le_of_ne hu.2 fun h => (harc k).2.2.2.1.2 (h ▸ htint)⟩
    obtain ⟨hc, n, hn⟩ := D.eq _ _ _ _ he.symm
    obtain ⟨hfa, hfb⟩ := hfrT j
    rw [hc] at hfa hfb hinT
    have hsh : ∀ v, D.toFun (cT j) v = D.toFun (c k) (v + n) := fun v => by
      rw [hc, toFun_add_turns]
    have hI := eq_of_exits (a := aT j + n) (b := bT j + n) (t := u)
      (by rwa [toFun_add_turns]) (by rwa [toFun_add_turns]) (harc k).2.2.1 (harc k).2.2.2.1
      (fun v hv => by
        have := hinT (v - n) ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rwa [← toFun_add_turns (c k) (v - n) n, sub_add_cancel] at this)
      (harc k).2.2.2.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩ hu'
    refine ⟨k, ?_⟩
    rw [← hI.1, ← hI.2, ← image_add_const_Icc, image_image]
    exact image_congr fun v _ => hsh v
  choose κ hκ using hmatch
  have hκinj : Injective κ := by
    intro j j' hjj
    by_contra hne
    have hd := hdisjT j j' hne
    rw [hκ j, hκ j', hjj] at hd
    exact ((nonempty_Icc.2 (harc (κ j')).1.le).image _).ne_empty (disjoint_self.1 hd)
  -- each two arcs meet over one point, and not on the rim
  have hone : ∀ k l, k ≠ l → ∃ z, (fun t => (D.toFun (c k) t).1) '' Icc (a k) (b k) ∩
      (fun t => (D.toFun (c l) t).1) '' Icc (a l) (b l) = {z} := by
    intro k l hkl
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hκinj) k
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hκinj) l
    have hij : i ≠ j := fun h => hkl (congrArg κ h)
    obtain ⟨m, him, hjm⟩ : ∃ m, i ≠ m ∧ j ≠ m :=
      (by decide : ∀ i j : Fin 3, ∃ m, i ≠ m ∧ j ≠ m) i j
    refine ⟨x m, ?_⟩
    rw [← image_image Prod.fst, ← hκ i, ← image_image Prod.fst (D.toFun (c (κ j))), ← hκ j,
      image_image, image_image]
    exact hx i j m hij him hjm
  have hmeet : ∀ k l, ∃ s, k ≠ l → s ∈ Ioo (a k) (b k) ∧
      (∃ t ∈ Icc (a l) (b l), (D.toFun (c k) s).1 = (D.toFun (c l) t).1) ∧
      ∀ s' ∈ Icc (a k) (b k), ∀ t' ∈ Icc (a l) (b l),
        (D.toFun (c k) s').1 = (D.toFun (c l) t').1 → s' = s := by
    intro k l
    by_cases hkl : k = l
    · exact ⟨0, fun h => absurd hkl h⟩
    obtain ⟨z, hz⟩ := hone k l hkl
    obtain ⟨⟨s, hs, rfl⟩, t, ht, hts⟩ := hz.superset rfl
    refine ⟨s, fun _ => ⟨?_, ⟨t, ht, hts.symm⟩, fun s' hs' t' ht' he => ?_⟩⟩
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with h | h | h
      iterate 2
        exfalso
        have hf : (D.toFun (c k) s).1 ∈ frontier K := by
          rw [h]
          first | exact (harc k).2.2.1 | exact (harc k).2.2.2.1
        obtain ⟨e, he⟩ := exists_arcEnd_eq (harc k) hs hf
        obtain ⟨e', he'⟩ := exists_arcEnd_eq (harc l) ht (show (D.toFun (c l) t).1 ∈ frontier K by
          rw [show (D.toFun (c l) t).1 = (D.toFun (c k) s).1 from hts]; exact hf)
        exact hkl (congrArg Prod.fst (hends (he.trans (hts.symm.trans he'.symm))))
      exact h
    · exact (harc k).2.2.2.2.2 hs' hs
        (hz.subset ⟨⟨s', hs', rfl⟩, t', ht', he.symm⟩)
  choose meet hmeet using hmeet
  have hmem : ∀ k l, k ≠ l → meet k l ∈ Icc (a k) (b k) := fun k l h =>
    Ioo_subset_Icc_self (hmeet k l h).1
  have heq : ∀ k l, k ≠ l →
      (D.toFun (c k) (meet k l)).1 = (D.toFun (c l) (meet l k)).1 := by
    intro k l h
    obtain ⟨t, ht, he⟩ := (hmeet k l h).2.1
    rwa [(hmeet l k h.symm).2.2 t ht (meet k l) (hmem k l h) he.symm] at he
  refine ⟨⟨c, a, b, harc, hends, hcover, meet, fun k l h => (hmeet k l h).1, heq,
    fun k l h s hs t ht => (hmeet k l h).2.2 s hs t ht, fun k l hlk => ?_⟩, rfl, rfl, rfl⟩
  -- the layering decides which arc is over
  have hne : k ≠ l := hlk.ne'
  obtain ⟨k', l', hlk', p, hp, q, hq, h₁, h₂, h₃⟩ :=
    hlay (D.toFun (c k) (meet k l)).1
      ⟨⟨c k, c l, meet k l, meet l k, rfl, (heq k l hne).symm,
        toFun_ne_of_ends harc hends hne (hmem k l hne) (hmem l k hne.symm)⟩,
        interior_subset ((harc k).2.2.2.2.1 _ (hmeet k l hne).1)⟩
  have hkl' : ∀ m, ∀ u ∈ Icc (a m) (b m),
      (D.toFun (c m) u).1 = (D.toFun (c k) (meet k l)).1 → m = k ∨ m = l := by
    intro m u hu he
    by_contra hm
    push Not at hm
    rcases D.no_triple _ _ _ u (meet k l) (meet l k) he (he.trans (heq k l hne)) with h | h | h
    · exact toFun_ne_of_ends harc hends hm.1 hu (hmem k l hne) h
    · exact toFun_ne_of_ends harc hends hm.2 hu (hmem l k hne.symm) h
    · exact toFun_ne_of_ends harc hends hne (hmem k l hne) (hmem l k hne.symm) h
  obtain ⟨rfl, rfl⟩ : k' = k ∧ l' = l := by
    rcases hkl' k' p hp h₁ with rfl | rfl <;> rcases hkl' l' q hq h₂ with rfl | rfl
    exacts [absurd hlk' (lt_irrefl _), ⟨rfl, rfl⟩, absurd hlk' hlk.not_gt,
      absurd hlk' (lt_irrefl _)]
  rwa [(hmeet k' l' hne).2.2 p hp q hq (h₁.trans h₂.symm),
    (hmeet l' k' hne.symm).2.2 q hq p hp (h₂.trans h₁.symm)] at h₃

/-- An ordered pair of different arcs. -/
abbrev Slot : Type := {kl : Fin 3 × Fin 3 // kl.1 ≠ kl.2}

/-- The same two arcs in the other order. -/
def Slot.swap (s : Slot) : Slot := ⟨s.1.swap, s.2.symm⟩

/-- The same first arc with the third arc second. -/
def Slot.other (s : Slot) : Slot :=
  ⟨(s.1.1, -(s.1.1 + s.1.2)), (by decide : ∀ k l : Fin 3, k ≠ l → k ≠ -(k + l)) _ _ s.2⟩

/-- Taking the third arc twice gives the second one back. -/
lemma Slot.other_other (s : Slot) : s.other.other = s :=
  (by decide : ∀ s : Slot, s.other.other = s) s

/-- Two slots on one arc are equal or exchanged by `other`. -/
lemma Slot.eq_or_eq_other {s s' : Slot} (h : s.1.1 = s'.1.1) : s' = s ∨ s' = s.other :=
  (by decide : ∀ s s' : Slot, s.1.1 = s'.1.1 → s' = s ∨ s' = s.other) s s' h

namespace TriangleArcs

variable (Y : TriangleArcs K D)

/-- Points of different arcs are different in space. -/
lemma toFun_ne {k l : Fin 3} (h : k ≠ l) {s t : ℝ} (hs : s ∈ Icc (Y.a k) (Y.b k))
    (ht : t ∈ Icc (Y.a l) (Y.b l)) : D.toFun (Y.c k) s ≠ D.toFun (Y.c l) t :=
  toFun_ne_of_ends Y.arc Y.ends h hs ht

/-- A time interval on an arc, moved by whole turns, lies over `K`. -/
lemma toFun_mem (hK : IsClosed K) {k : Fin 3} {v : ℝ} {n : ℤ}
    (hv : v ∈ Icc (Y.a k + n) (Y.b k + n)) : (D.toFun (Y.c k) v).1 ∈ K := by
  rw [← sub_add_cancel v (n : ℝ), toFun_add_turns]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
      (show v - n ∈ Icc (Y.a k) (Y.b k) from ⟨by linarith [hv.1], by linarith [hv.2]⟩) with
    h | h | h
  · exact h ▸ hK.frontier_subset (Y.arc k).2.2.1
  · exact h ▸ hK.frontier_subset (Y.arc k).2.2.2.1
  · exact interior_subset ((Y.arc k).2.2.2.2.1 _ h)

/-- The translates of the arcs on a component do not overlap. -/
lemma eq_of_common {k l : Fin 3} {n n' : ℤ} (hc : Y.c k = Y.c l) {v : ℝ}
    (h : v ∈ Icc (Y.a k + n) (Y.b k + n)) (h' : v ∈ Icc (Y.a l + n') (Y.b l + n')) :
    k = l ∧ n = n' := by
  have e : D.toFun (Y.c k) (v - n) = D.toFun (Y.c l) (v - n') := by
    rw [← toFun_add_turns (Y.c k) (v - n) n, sub_add_cancel, hc,
      ← toFun_add_turns (Y.c l) (v - n') n', sub_add_cancel]
  have hm : v - n ∈ Icc (Y.a k) (Y.b k) := ⟨by linarith [h.1], by linarith [h.2]⟩
  have hm' : v - n' ∈ Icc (Y.a l) (Y.b l) := ⟨by linarith [h'.1], by linarith [h'.2]⟩
  obtain rfl : k = l := by_contra fun hkl => Y.toFun_ne hkl hm hm' e
  have := TangencyArcs.eq_of_toFun_eq (Y.arc k).2.1 hm hm' e
  exact ⟨rfl, by exact_mod_cast sub_right_inj.1 this⟩

/-- The meetings are crossings. -/
lemma meet_mem_crossings (s : Slot) :
    (D.toFun (Y.c s.1.1) (Y.meet s.1.1 s.1.2)).1 ∈ D.crossings :=
  ⟨_, _, _, _, rfl, (Y.meet_eq _ _ s.2).symm, Y.toFun_ne s.2
    (Ioo_subset_Icc_self (Y.meet_mem _ _ s.2))
    (Ioo_subset_Icc_self (Y.meet_mem _ _ s.2.symm))⟩

/-- The pass of the first arc of a slot at the crossing with the second. -/
noncomputable def pass (s : Slot) : Pass D :=
  Pass.mk' (Y.c s.1.1) (Y.meet s.1.1 s.1.2) (Y.meet_mem_crossings s)

/-- Where the pass of a slot is. -/
lemma pt_pass (s : Slot) : (Y.pass s).pt = D.toFun (Y.c s.1.1) (Y.meet s.1.1 s.1.2) :=
  Pass.pt_mk' _ _ _

/-- The pass of a slot is inside `K`. -/
lemma pass_mem (s : Slot) : (Y.pass s).pt.1 ∈ K := by
  rw [pt_pass]
  exact interior_subset ((Y.arc _).2.2.2.2.1 _ (Y.meet_mem _ _ s.2))

/-- The meetings along one arc are at different times. -/
lemma meet_ne {k l m : Fin 3} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    Y.meet k l ≠ Y.meet k m := by
  intro h
  have he : (D.toFun (Y.c k) (Y.meet k l)).1 = (D.toFun (Y.c m) (Y.meet m k)).1 :=
    h ▸ Y.meet_eq k m hkm
  have hk := Ioo_subset_Icc_self (Y.meet_mem k l hkl)
  have hl := Ioo_subset_Icc_self (Y.meet_mem l k hkl.symm)
  have hm := Ioo_subset_Icc_self (Y.meet_mem m k hkm.symm)
  rcases D.no_triple _ _ _ _ _ _ (Y.meet_eq k l hkl) he with e | e | e
  exacts [Y.toFun_ne hkl hk hl e, Y.toFun_ne hkm hk hm e, Y.toFun_ne hlm hl hm e]

/-- Different slots give different passes. -/
lemma pass_injective : Injective Y.pass := by
  intro s s' h
  have he := congrArg Pass.pt h
  rw [pt_pass, pt_pass] at he
  have hk : s.1.1 = s'.1.1 := by_contra fun hne => Y.toFun_ne hne
    (Ioo_subset_Icc_self (Y.meet_mem _ _ s.2)) (Ioo_subset_Icc_self (Y.meet_mem _ _ s'.2)) he
  rcases Slot.eq_or_eq_other hk with rfl | rfl
  · rfl
  · exact absurd (TangencyArcs.eq_of_toFun_eq (Y.arc _).2.1
      (Ioo_subset_Icc_self (Y.meet_mem _ _ s.2))
      (Ioo_subset_Icc_self (Y.meet_mem _ _ s.other.2)) he)
      (Y.meet_ne s.2 s.other.2
        ((by decide : ∀ s : Slot, s.1.2 ≠ s.other.1.2) s))

/-- Every pass inside `K` belongs to a slot. -/
lemma exists_pass_eq {r : Pass D} (hr : r.pt.1 ∈ K) : ∃ s, Y.pass s = r := by
  obtain ⟨k, u, hu, he⟩ := Y.cover r.comp r.t hr
  obtain ⟨l, v, hv, he'⟩ := Y.cover (partner D r).comp (partner D r).t
    (show (partner D r).pt.1 ∈ K by rwa [Pass.cross_eq_iff.1 (cross_partner r)])
  have hfst : (D.toFun (Y.c k) u).1 = (D.toFun (Y.c l) v).1 := by
    rw [he, he']
    exact (Pass.cross_eq_iff.1 (cross_partner r)).symm
  have hkl : k ≠ l := by
    rintro rfl
    refine Pass.pt_ne_of_ne (partner_ne r).symm ?_
    show D.toFun _ _ = D.toFun _ _
    rw [← he, ← he', (Y.arc k).2.2.2.2.2 hu hv hfst]
  refine ⟨⟨(k, l), hkl⟩, Pass.eq_of_pt_eq ?_⟩
  rw [pt_pass, ← Y.eq_meet k l hkl u hu v hv hfst]
  exact he

/-- The six slots are the passes inside `K`. -/
noncomputable def inPasses : Slot ≃ {r : Pass D // r.pt.1 ∈ K} :=
  Equiv.ofBijective (fun s => ⟨Y.pass s, Y.pass_mem s⟩)
    ⟨fun _ _ h => Y.pass_injective (congrArg Subtype.val h),
      fun r => (Y.exists_pass_eq r.2).imp fun _ => Subtype.ext⟩

/-- The slots of one crossing are exchanged by `swap`. -/
lemma partner_pass (s : Slot) : partner D (Y.pass s) = Y.pass s.swap := by
  refine (eq_partner_of_cross_eq ?_ fun h => s.2 ?_).symm
  · rw [Pass.cross_eq_iff, pt_pass, pt_pass]
    exact (Y.meet_eq _ _ s.2).symm
  · exact (congrArg (fun x : Slot => x.1.1) (Y.pass_injective h)).symm

/-- A slot is over exactly if its first arc has the larger index. -/
lemma over_pass (s : Slot) : (Y.pass s).over = decide (s.1.2 < s.1.1) := by
  rw [Pass.over, partner_pass, pt_pass, pt_pass]
  rcases lt_or_gt_of_ne s.2 with h | h
  · simp only [h.not_gt, decide_false, decide_eq_false_iff_not, not_lt]
    exact (Y.lower _ _ h).le
  · simp only [h, decide_true, decide_eq_true_eq]
    exact Y.lower _ _ h

/-- Whether a slot is the first of the two on its arc. -/
noncomputable def first (s : Slot) : Bool :=
  decide (Y.meet s.1.1 s.1.2 < Y.meet s.other.1.1 s.other.1.2)

/-- One of the two slots on an arc is first. -/
lemma first_other (s : Slot) : Y.first s.other = !Y.first s := by
  have hne := Y.meet_ne s.2 s.other.2 ((by decide : ∀ s : Slot, s.1.2 ≠ s.other.1.2) s)
  rw [first, first, Slot.other_other, ← decide_not, decide_eq_decide, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne hne.symm⟩

/-- The first slot on an arc is followed by the other one. -/
lemma succ_pass {s : Slot} (h : Y.first s = true) :
    succ D (Y.pass s) = Y.pass s.other := by
  have hs := Y.meet_mem _ _ s.2
  have hs' : Y.meet s.1.1 s.other.1.2 ∈ Ioo (Y.a s.1.1) (Y.b s.1.1) :=
    Y.meet_mem _ _ s.other.2
  refine succ_eq_of_no_crossing (Y.pt_pass s).symm (Y.pt_pass s.other).symm
    (by simpa [first] using h)
    (by
      change Y.meet s.1.1 s.other.1.2 ≤ _
      linarith [hs.1, hs'.2, (Y.arc s.1.1).2.1])
    fun v hv hvc => ?_
  have hv' : v ∈ Ioo (Y.a s.1.1) (Y.b s.1.1) := ⟨hs.1.trans hv.1, hv.2.trans hs'.2⟩
  obtain ⟨s', hs''⟩ := Y.exists_pass_eq (r := Pass.mk' (Y.c s.1.1) v hvc)
    (by rw [Pass.pt_mk']; exact interior_subset ((Y.arc _).2.2.2.2.1 v hv'))
  have he := congrArg Pass.pt hs''
  rw [pt_pass, Pass.pt_mk'] at he
  have hk : s.1.1 = s'.1.1 := by_contra fun hne => Y.toFun_ne hne
    (Ioo_subset_Icc_self hv') (Ioo_subset_Icc_self (Y.meet_mem _ _ s'.2)) he.symm
  rcases Slot.eq_or_eq_other hk with rfl | rfl
  · exact hv.1.ne (TangencyArcs.eq_of_toFun_eq (Y.arc _).2.1
      (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hv') he)
  · exact hv.2.ne' (TangencyArcs.eq_of_toFun_eq (Y.arc _).2.1
      (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self hv') he)

/-- An arc as an arc of the disc. -/
noncomputable def discArc (k : Fin 3) : A3.Arc K where
  f t := (D.toFun (Y.c k) t).1
  a := Y.a k
  b := Y.b k
  lt := (Y.arc k).1
  smooth := (D.smooth (Y.c k)).fst.of_le (by simp)
  start := (Y.arc k).2.2.1
  stop := (Y.arc k).2.2.2.1
  inside := (Y.arc k).2.2.2.2.1

/-- The three arcs as three arcs of the disc meeting pairwise once. -/
noncomputable def three : A3.Three' K where
  A := Y.discArc
  apart i j h := by
    rw [A3.EndsApart, disjoint_left]
    intro z hz hz'
    obtain ⟨e, rfl⟩ : ∃ e, arcEnd D Y.c Y.a Y.b (i, e) = z := by
      rcases hz with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨e', he⟩ : ∃ e', arcEnd D Y.c Y.a Y.b (j, e') = arcEnd D Y.c Y.a Y.b (i, e) := by
      rcases hz' with h' | h'
      exacts [⟨false, h'.symm⟩, ⟨true, h'.symm⟩]
    exact h (congrArg Prod.fst (Y.ends he)).symm
  transverse i j h := fun st hst =>
    D.transverse _ _ _ _ hst.2.2 (Y.toFun_ne h hst.1 hst.2.1)
  p i j := (Y.meet i j, Y.meet j i)
  single i j hij := eq_singleton_iff_unique_mem.2
    ⟨⟨Ioo_subset_Icc_self (Y.meet_mem i j hij.ne), Ioo_subset_Icc_self (Y.meet_mem j i hij.ne'),
        Y.meet_eq i j hij.ne⟩,
      fun st ⟨hs, ht, he⟩ => Prod.ext (Y.eq_meet i j hij.ne _ hs _ ht he)
        (Y.eq_meet j i hij.ne' _ ht _ hs he.symm)⟩
  no_triple i j k hij hki hkj := by
    rintro ⟨u, hu, he⟩
    have hi := Ioo_subset_Icc_self (Y.meet_mem i j hij.ne)
    have hj := Ioo_subset_Icc_self (Y.meet_mem j i hij.ne')
    rcases D.no_triple _ _ _ _ _ _ (Y.meet_eq i j hij.ne) (show _ = _ from he.symm) with e | e | e
    exacts [Y.toFun_ne hij.ne hi hj e, Y.toFun_ne hki.symm hi hu e, Y.toFun_ne hkj.symm hj hu e]

/-- The sign of a crossing is opposite to the planar sign of the lower arc against the upper. -/
lemma ε_pass {s : Slot} (h : s.1.1 < s.1.2) :
    ((ε (Y.pass s).cross : ℤˣ) : ℤ) = -Y.three.σ s.1.1 s.1.2 := by
  have hu : underPass (Y.pass s).cross = Y.pass s :=
    (eq_underPass (by rw [over_pass]; simp [h.not_gt])).symm
  have ho : overPass (Y.pass s).cross = Y.pass s.swap := by
    rw [← partner_pass, ← partner_partner (overPass (Y.pass s).cross)]
    exact congrArg (partner D) hu
  rw [ε_coe, sgn, ho, hu]
  show ((D.crossingSign (Y.c s.1.2) (Int.fract (Y.meet s.1.2 s.1.1)) (Y.c s.1.1)
    (Int.fract (Y.meet s.1.1 s.1.2)) : SignType) : ℤ) = _
  rw [crossingSign_fract, crossingSign_swap, SignType.coe_neg]
  rfl

end TriangleArcs

end Khovanov.PlaneDiagram
