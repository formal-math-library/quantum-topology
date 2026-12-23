import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The compatibility of the seed of a triangulation

When no corner comes back to itself on turning anticlockwise, that is when all vertices are on the
boundary, the product of the orientation matrix and the exchange matrix is four times the
inclusion of the interior edges.

For a corner `c` and an edge `i` let `D c` be the number of ends of `i` before `c` about its
vertex less the number after it. The entry of the orientation matrix at `i` and the edge on a side
`x` is `D x + D x'`, with `x'` the corner at the other end of that side; in the product the corners
off the edge cancel and the two steps across it give `2` each.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- A side lies on at most one other side. -/
theorem eq_of_side_eq [Finite F] {a b c : F × Fin 3} (hb : G.side b.1 b.2 = G.side a.1 a.2)
    (hc : G.side c.1 c.2 = G.side a.1 a.2) (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_contra hbc
  have hsub : {a, b, c} ⊆ {p : F × Fin 3 | G.side p.1 p.2 = G.side a.1 a.2} := by
    rintro p (rfl | rfl | rfl)
    exacts [rfl, hb, hc]
  have h3 : ({a, b, c} : Set (F × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, hba.symm, hca.symm, hbc, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rcases G.ncard_incidences (G.side a.1 a.2) with h | h <;> omega

theorem nextCorner_rightUnique [Finite F] {c d d' : F × Fin 3} (h : G.NextCorner c d)
    (h' : G.NextCorner c d') : d = d' := by
  have := G.eq_of_side_eq (a := c) (b := (d.1, d.2 + 1)) (c := (d'.1, d'.2 + 1)) h.1 h'.1 h.2 h'.2
  simpa [Prod.ext_iff] using this

theorem nextCorner_leftUnique [Finite F] {c c' d : F × Fin 3} (h : G.NextCorner c d)
    (h' : G.NextCorner c' d) : c = c' :=
  G.eq_of_side_eq (a := (d.1, d.2 + 1)) h.1.symm h'.1.symm h.2.symm h'.2.symm

section Count

variable [Fintype F]

open scoped Classical in
/-- The corners before `c` about its vertex that begin with `i`. -/
noncomputable def endsBefore (i : E) (c : F × Fin 3) : Finset (F × Fin 3) :=
  Finset.univ.filter fun p => Relation.ReflTransGen G.NextCorner p c ∧ G.side p.1 (p.2 + 1) = i

open scoped Classical in
/-- The corners after `c` about its vertex that end with `i`. -/
noncomputable def endsAfter (i : E) (c : F × Fin 3) : Finset (F × Fin 3) :=
  Finset.univ.filter fun q => Relation.ReflTransGen G.NextCorner c q ∧ G.side q.1 q.2 = i

variable (h : ∀ c, ¬ Relation.TransGen G.NextCorner c c)

open scoped Classical in
include h in
theorem card_endsBefore_next {i : E} {c d : F × Fin 3} (hcd : G.NextCorner c d) :
    (G.endsBefore i d).card =
      (G.endsBefore i c).card + if G.side c.1 c.2 = i then 1 else 0 := by
  have hne : ∀ p, Relation.ReflTransGen G.NextCorner p c → p ≠ d := by
    rintro p hp rfl
    exact h _ (Relation.TransGen.tail' hp hcd)
  have key : ∀ p, Relation.ReflTransGen G.NextCorner p d ↔
      p = d ∨ Relation.ReflTransGen G.NextCorner p c := fun p => by
    refine ⟨fun hp => ?_, ?_⟩
    · rcases hp.cases_tail with rfl | ⟨b, hb, hbd⟩
      · exact Or.inl rfl
      · exact Or.inr (G.nextCorner_leftUnique hbd hcd ▸ hb)
    · rintro (rfl | hp)
      exacts [.refl, hp.tail hcd]
  split_ifs with hi
  · rw [← Finset.card_insert_of_notMem (a := d) (s := G.endsBefore i c)
      (by simp only [endsBefore, Finset.mem_filter, not_and]; exact fun _ hp => absurd rfl (hne d hp))]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [endsBefore, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, key]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hp, hs⟩
      exacts [Or.inl rfl, Or.inr ⟨hp, hs⟩]
    · rintro (rfl | ⟨hp, hs⟩)
      exacts [⟨Or.inl rfl, hcd.1.trans hi⟩, ⟨Or.inr hp, hs⟩]
  · rw [add_zero]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [endsBefore, Finset.mem_filter, Finset.mem_univ, true_and, key]
    refine and_congr_left fun hs => or_iff_right ?_
    rintro rfl
    exact hi (hcd.1.symm.trans hs)

open scoped Classical in
include h in
theorem card_endsAfter_next {i : E} {c d : F × Fin 3} (hcd : G.NextCorner c d) :
    (G.endsAfter i c).card =
      (G.endsAfter i d).card + if G.side c.1 c.2 = i then 1 else 0 := by
  have hne : ∀ q, Relation.ReflTransGen G.NextCorner d q → q ≠ c := by
    rintro q hq rfl
    exact h _ (Relation.TransGen.head' hcd hq)
  have key : ∀ q, Relation.ReflTransGen G.NextCorner c q ↔
      q = c ∨ Relation.ReflTransGen G.NextCorner d q := fun q => by
    refine ⟨fun hq => ?_, ?_⟩
    · rcases hq.cases_head with rfl | ⟨b, hcb, hb⟩
      · exact Or.inl rfl
      · exact Or.inr (G.nextCorner_rightUnique hcb hcd ▸ hb)
    · rintro (rfl | hq)
      exacts [.refl, hq.head hcd]
  split_ifs with hi
  · rw [← Finset.card_insert_of_notMem (a := c) (s := G.endsAfter i d)
      (by simp only [endsAfter, Finset.mem_filter, not_and]; exact fun _ hq => absurd rfl (hne c hq))]
    refine congrArg Finset.card (Finset.ext fun q => ?_)
    simp only [endsAfter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, key]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hq, hs⟩
      exacts [Or.inl rfl, Or.inr ⟨hq, hs⟩]
    · rintro (rfl | ⟨hq, hs⟩)
      exacts [⟨Or.inl rfl, hi⟩, ⟨Or.inr hq, hs⟩]
  · rw [add_zero]
    refine congrArg Finset.card (Finset.ext fun q => ?_)
    simp only [endsAfter, Finset.mem_filter, Finset.mem_univ, true_and, key]
    refine and_congr_left fun hs => or_iff_right ?_
    rintro rfl
    exact hi hs

open scoped Classical in
theorem fanCount_eq_sum_endsBefore (i k : E) :
    G.fanCount i k =
      ∑ q ∈ Finset.univ.filter (fun q => G.side q.1 q.2 = k), (G.endsBefore i q).card := by
  rw [fanCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Finset.card_sigma]
  refine Finset.card_nbij' (fun p : (F × Fin 3) × (F × Fin 3) => ⟨p.2, p.1⟩)
    (fun x : (_ : F × Fin 3) × (F × Fin 3) => (x.2, x.1)) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp
    simp [endsBefore, hp.1, hp.2.1, hp.2.2]
  · rintro ⟨q, p⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, endsBefore,
      Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx
    simp [hx.1, hx.2.1, hx.2.2]

open scoped Classical in
theorem fanCount_eq_sum_endsAfter (k i : E) :
    G.fanCount k i =
      ∑ q ∈ Finset.univ.filter (fun q : F × Fin 3 => G.side q.1 q.2 = k),
        (G.endsAfter i (q.1, q.2 - 1)).card := by
  rw [fanCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Finset.card_sigma]
  refine Finset.card_nbij' (fun p : (F × Fin 3) × (F × Fin 3) => ⟨(p.1.1, p.1.2 + 1), p.2⟩)
    (fun x : (_ : F × Fin 3) × (F × Fin 3) => ((x.1.1, x.1.2 - 1), x.2)) ?_ ?_
    (fun p _ => by simp) (fun x _ => by simp)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp
    simp [endsAfter, hp.1, hp.2.1, hp.2.2]
  · rintro ⟨q, p⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, endsAfter,
      Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx
    simp [hx.1, hx.2.1, hx.2.2]

/-- The ends of `i` before a corner less those after it. -/
noncomputable def endsBalance (i : E) (c : F × Fin 3) : ℤ :=
  (G.endsBefore i c).card - (G.endsAfter i c).card

include h in
/-- The entry of the orientation matrix at the edge on a side is read at the two corners of the
side. -/
theorem orientationMatrix_side (i : E) (x : F × Fin 3) :
    G.orientationMatrix i (G.side x.1 x.2) =
      G.endsBalance i x + G.endsBalance i (x.1, x.2 - 1) := by
  classical
  rw [orientationMatrix, Matrix.of_apply, G.fanCount_eq_sum_endsBefore,
    G.fanCount_eq_sum_endsAfter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  by_cases hy : ∃ y, y ≠ x ∧ G.side y.1 y.2 = G.side x.1 x.2
  · obtain ⟨y, hyx, hy⟩ := hy
    have hS : Finset.univ.filter (fun q => G.side q.1 q.2 = G.side x.1 x.2) = {x, y} :=
      Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hq => or_iff_not_imp_left.2 fun hqx => G.eq_of_side_eq hq hy hqx hyx, ?_⟩
        rintro (rfl | rfl)
        exacts [rfl, hy]
    rw [hS, Finset.sum_pair hyx.symm]
    have hxy : G.NextCorner x (y.1, y.2 - 1) := ⟨by simpa using hy, by simpa using hyx⟩
    have hyx' : G.NextCorner y (x.1, x.2 - 1) :=
      ⟨by simpa using hy.symm, by simpa using hyx.symm⟩
    have e₁ := G.card_endsAfter_next h (i := i) hxy
    have e₂ := G.card_endsBefore_next h (i := i) hyx'
    rw [hy] at e₂
    simp only [endsBalance]
    push_cast [e₁, e₂]
    ring
  · push Not at hy
    have hS : Finset.univ.filter (fun q => G.side q.1 q.2 = G.side x.1 x.2) = {x} :=
      Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hq => by_contra fun hqx => hy q hqx hq, fun hq => by rw [hq]⟩
    have hA : G.endsAfter i x = if G.side x.1 x.2 = i then {x} else ∅ :=
      Finset.ext fun q => by
        simp only [endsAfter, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hq, hs⟩ => ?_, ?_⟩
        · rcases hq.cases_head with rfl | ⟨b, hb, -⟩
          · simp [hs]
          · exact absurd hb.1 (hy _ hb.2)
        · split_ifs with hi <;> simp only [Finset.mem_singleton, Finset.notMem_empty,
            IsEmpty.forall_iff]
          rintro rfl
          exact ⟨.refl, hi⟩
    have hB : G.endsBefore i (x.1, x.2 - 1) =
        if G.side x.1 x.2 = i then {(x.1, x.2 - 1)} else ∅ :=
      Finset.ext fun p => by
        simp only [endsBefore, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hp, hs⟩ => ?_, ?_⟩
        · rcases hp.cases_tail with e | ⟨b, -, hb⟩
          · subst e
            simp only [sub_add_cancel] at hs
            simp [hs]
          · obtain ⟨hb₁, hb₂⟩ := hb
            simp only [sub_add_cancel, Prod.mk.eta] at hb₁ hb₂
            exact absurd hb₁.symm (hy b (Ne.symm hb₂))
        · split_ifs with hi <;> simp only [Finset.mem_singleton, Finset.notMem_empty,
            IsEmpty.forall_iff]
          rintro rfl
          exact ⟨.refl, by simpa using hi⟩
    rw [hS, Finset.sum_singleton]
    simp only [endsBalance, hA, hB]
    (split_ifs <;> simp); ring

end Count

/-- The compatibility `Λ B = 4` when all vertices are on the boundary. -/
theorem orientationMatrix_mul_clusterExchangeMatrix [Fintype E] [Finite F] [DecidableEq E]
    (h : ∀ c, ¬ Relation.TransGen G.NextCorner c c) (i : E) (j : G.interiorEdges) :
    (G.orientationMatrix * G.clusterExchangeMatrix) i j = if i = (j : E) then 4 else 0 := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨j, hj⟩ := j
  have hj' : G.IsInteriorEdge j := by simpa [interiorEdges] using hj
  obtain ⟨x, y, hne, hxy⟩ := Set.ncard_eq_two.1 hj'
  have hmem : ∀ q, G.side q.1 q.2 = j ↔ q = x ∨ q = y := fun q => by
    have := Set.ext_iff.1 hxy q
    simpa [incidences] using this
  set Λ := G.orientationMatrix i
  set D := G.endsBalance i
  have hΛ : ∀ c, Λ (G.side c.1 c.2) = D c + D (c.1, c.2 - 1) := G.orientationMatrix_side h i
  -- each term of the product is a sum over the two sides on `j`
  have hsum : ∀ P : (F × Fin 3) → E, ∀ T : Finset (F × Fin 3),
      (∑ k, Λ k * ((T.filter fun c => P c = k).card : ℤ)) = ∑ c ∈ T, Λ (P c) := fun P T => by
    simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp
  have ha : ∀ k, (G.cornerCount j k : ℤ) =
      (((({x, y} : Finset (F × Fin 3)).filter fun c => G.side c.1 (c.2 - 1) = k).card : ℕ) : ℤ) :=
    fun k => by
      rw [cornerCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Nat.cast_inj]
      refine Finset.card_nbij' (fun p => (p.1, p.2 + 1)) (fun c => (c.1, c.2 - 1)) ?_ ?_
        (fun p _ => by simp) (fun c _ => by simp)
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp
        have := (hmem (p.1, p.2 + 1)).1 hp.1
        simp [this, hp.2]
      · intro c hc
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_insert,
          Finset.mem_singleton] at hc
        simp [(hmem c).2 hc.1, hc.2]
  have hb : ∀ k, (G.cornerCount k j : ℤ) =
      (((({x, y} : Finset (F × Fin 3)).filter fun c => G.side c.1 (c.2 + 1) = k).card : ℕ) : ℤ) :=
    fun k => by
      rw [cornerCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Nat.cast_inj]
      refine congrArg Finset.card (Finset.ext fun c => ?_)
      simp [hmem c, and_comm]
  have hprod : (G.orientationMatrix * G.clusterExchangeMatrix) i ⟨j, hj⟩ =
      ∑ c ∈ ({x, y} : Finset (F × Fin 3)),
        (Λ (G.side c.1 (c.2 - 1)) - Λ (G.side c.1 (c.2 + 1))) := by
    rw [Finset.sum_sub_distrib, ← hsum (fun c => G.side c.1 (c.2 - 1)),
      ← hsum (fun c => G.side c.1 (c.2 + 1)), Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [clusterExchangeMatrix, skewAdjacency, Matrix.of_apply, ← ha, ← hb]
    ring
  have hface : ∀ c : F × Fin 3, Λ (G.side c.1 (c.2 - 1)) - Λ (G.side c.1 (c.2 + 1)) =
      D (c.1, c.2 - 1) - D c := fun c => by
    have h₁ := hΛ (c.1, c.2 - 1)
    have h₂ := hΛ (c.1, c.2 + 1)
    simp only [sub_sub, add_sub_cancel_right] at h₁ h₂
    have e : ∀ n : Fin 3, n - (1 + 1) = n + 1 := by decide
    rw [e] at h₁
    rw [h₁, h₂]
    ring
  have hstep : ∀ u w, u ≠ w → G.side u.1 u.2 = j → G.side w.1 w.2 = j →
      D (w.1, w.2 - 1) - D u = 2 * if i = j then 1 else 0 := fun u w huw hu hw => by
    have hn : G.NextCorner u (w.1, w.2 - 1) :=
      ⟨by simp [hu, hw], by simpa using huw.symm⟩
    simp only [D, endsBalance, G.card_endsBefore_next h hn, G.card_endsAfter_next h hn, hu,
      eq_comm (a := j)]
    push_cast
    ring
  rw [hprod, Finset.sum_pair hne, hface, hface]
  have e₁ := hstep x y hne ((hmem x).2 (Or.inl rfl)) ((hmem y).2 (Or.inr rfl))
  have e₂ := hstep y x hne.symm ((hmem y).2 (Or.inr rfl)) ((hmem x).2 (Or.inl rfl))
  have : D (x.1, x.2 - 1) - D x + (D (y.1, y.2 - 1) - D y) =
      4 * if i = j then 1 else 0 := by omega
  rw [this]
  split_ifs <;> simp

end Canon.TriangleGluing
