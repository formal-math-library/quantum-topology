import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.OuterStrand
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors
import Mathlib.Data.Nat.Find

/-!
# States isolating a class of parallel strands

Weights on the spots of a colouring that are constant along strands give a second colouring. Its
exponent pairs with the spots of a glue-closed set by a weight for each strand of which just one
end is in the set: that of the strand and twice that of the strands further from the vertex.

In a class of closed strands that contains every strand parallel to one of its own, some stretch of
a strand runs from a near end to a far end with no strand of another class further from the
vertices of the two turns that bound it; otherwise a strand of another class would follow one of
them for ever. The spots of this stretch pair to zero with every weight that vanishes on the class
and negatively with every weight that is positive on it and nowhere negative.

## Main results

* `Canon.TriangleGluing.two_mul_sum_edgeCoordinate_mul_card`
* `Canon.TriangleGluing.exists_isolatingState`
-/

noncomputable section

open Finset Function

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}

section Pairing

variable [Fintype F]

/-- The corner colours of a weight on spots. -/
def weightCorner (f : Spot c → ℤ) (k : F × Fin 3) : ℤ :=
  ∑ j : Fin (c k), f (strandEnd c (⟨k, j⟩, true))

/-- The weight of a strand as seen from further out: its own and twice that of the strands of its
corner further from the vertex. -/
def outerWeight (f : Spot c → ℤ) (l : Strand c) : ℤ :=
  ∑ j : Fin (c l.1), f (strandEnd c (⟨l.1, j⟩, true)) * (1 + Int.sign ((j : ℤ) - l.2))

omit [Fintype F] in
/-- The outer weight of a strand for a nowhere negative weight is at least its own. -/
theorem le_outerWeight {f : Spot c → ℤ} (hf : ∀ q, 0 ≤ f q) (l : Strand c) :
    f (strandEnd c (l, true)) ≤ outerWeight f l := by
  have h : ∀ j ∈ (univ : Finset (Fin (c l.1))),
      0 ≤ f (strandEnd c (⟨l.1, j⟩, true)) * (1 + Int.sign ((j : ℤ) - l.2)) := fun j _ => by
    refine mul_nonneg (hf _) ?_
    rcases lt_trichotomy ((j : ℤ) - (l.2 : ℕ)) 0 with hj | hj | hj
    · simp [Int.sign_eq_neg_one_of_neg hj]
    · simp [hj]
    · simp [Int.sign_eq_one_of_pos hj]
  simpa [outerWeight] using single_le_sum h (mem_univ l.2)

open scoped Classical in
/-- A sum over the spots of a side, by the strands of its two corners. -/
theorem sum_spot_side (h : F × Fin 3) (g : Spot c → ℤ) :
    ∑ p : Spot c, (if p.1 = h then g p else 0) =
      ∑ j : Fin (c (prevSide h)), g (strandEnd c (⟨prevSide h, j⟩, true)) +
        ∑ j : Fin (c h), g (strandEnd c (⟨h, j⟩, false)) := by
  rw [← (strandEndEquiv c).sum_comp, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fintype.sum_bool, strandEndEquiv, Equiv.ofBijective_apply]
  simp only [strandEnd, cond_true, cond_false, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (prevSide h)]
    · simp [nextSide_prevSide]
    · exact fun k _ hk => sum_eq_zero fun j _ => if_neg fun e => hk (by rw [← e, prevSide_nextSide])
    · simp
  · rw [Finset.sum_eq_single h]
    · simp
    · exact fun k _ hk => sum_eq_zero fun j _ => if_neg hk
    · simp

open scoped Classical in
/-- The place of a spot among the weighted spots of its side: those above less those below. -/
def weightPlace (f : Spot c → ℤ) (q : Spot c) : ℤ :=
  ∑ p : Spot c, if p.1 = q.1 then f p * Int.sign (((p.2 : ℕ) : ℤ) - (q.2 : ℕ)) else 0

variable (hc : G.IsCornerData fun k => (c k : ℤ)) {f : Spot c → ℤ}
  (hglue : ∀ q, f (glueSpot hc q) = f q) (hend : ∀ q, f (otherEnd c q) = f q)

include hend in
omit [Fintype F] in
/-- An invariant weight has one value at the two ends of a strand. -/
theorem weight_false_eq (l : Strand c) :
    f (strandEnd c (l, false)) = f (strandEnd c (l, true)) := by
  simpa [otherEnd_strandEnd] using hend (strandEnd c (l, true))

include hglue hend in
/-- The corner colours of an invariant weight are corner data. -/
theorem isCornerData_weightCorner : G.IsCornerData (weightCorner f) := fun h h' e => by
  classical
  have key : ∀ h, weightCorner f h + weightCorner f (prevSide h) =
      ∑ p : Spot c, if p.1 = h then f p else 0 := fun h => by
    simp only [sum_spot_side, weightCorner, weight_false_eq hend, add_comm]
  rw [key, key]
  rcases eq_or_ne h h' with rfl | hne
  · rfl
  refine Fintype.sum_equiv (involutive_glueSpot hc).toPerm _ _ fun p => ?_
  have hg := glueSide_eq_of_side_eq hne.symm e.symm
  simp only [Involutive.coe_toPerm, glueSpot_fst, hglue]
  refine if_congr ⟨fun hp => by rw [hp, hg], fun hp => ?_⟩ rfl rfl
  rw [← involutive_glueSide (G := G) p.1, hp, ← hg, involutive_glueSide]

include hglue in
/-- Seen from the glued side the place is the opposite one. -/
theorem weightPlace_glueSpot {q : Spot c} (hq : ¬G.IsBoundarySide q.1) :
    weightPlace f (glueSpot hc q) = -weightPlace f q := by
  classical
  have hne : G.glueSide q.1 ≠ q.1 := fun e => hq (glueSide_eq_self_iff.1 e)
  rw [weightPlace, weightPlace, ← Finset.sum_neg_distrib]
  symm
  refine Fintype.sum_equiv (involutive_glueSpot hc).toPerm _ _ fun p => ?_
  simp only [Involutive.coe_toPerm, glueSpot_fst, hglue]
  by_cases hp : p.1 = q.1
  · have hp' : G.glueSide p.1 ≠ p.1 := hp ▸ hne
    rw [if_pos hp, if_pos (by rw [hp]), glueSpot_val hc hp', glueSpot_val hc hne, ← mul_neg,
      ← Int.sign_neg]
    have := p.2.2
    have := q.2.2
    have hrow : c p.1 + c (prevSide p.1) = c q.1 + c (prevSide q.1) := by rw [hp]
    congr 2
    omega
  · rw [if_neg hp, neg_zero, if_neg fun e => hp (G.involutive_glueSide.injective e)]

include hend in
/-- The weight of a spot in the pairing: that of its strand at the near end, its negative at the
far one. -/
theorem weight_pairing (l : Strand c) (b : Bool) :
    weightCorner f (prevSide (strandEnd c (l, b)).1) - weightCorner f (strandEnd c (l, b)).1 +
        weightPlace f (strandEnd c (l, b)) =
      if b then outerWeight f l else -outerWeight f l := by
  classical
  obtain ⟨k, j⟩ := l
  have hj := j.2
  cases b
  · show weightCorner f (prevSide k) - weightCorner f k + ∑ p : Spot c, (if p.1 = k then
      f p * Int.sign (((p.2 : ℕ) : ℤ) - ((c k + c (prevSide k) - 1 - j : ℕ) : ℕ)) else 0) =
        -outerWeight f ⟨k, j⟩
    rw [sum_spot_side,
      sum_congr rfl fun (i : Fin (c (prevSide k))) _ => show _ =
          -f (strandEnd c (⟨prevSide k, i⟩, true)) by
        rw [Int.sign_eq_neg_one_of_neg (by
          have := i.2
          simp only [strandEnd, cond_true]
          omega), mul_neg_one],
      sum_congr rfl fun (i : Fin (c k)) _ => show _ =
          -(f (strandEnd c (⟨k, i⟩, true)) * Int.sign ((i : ℤ) - (j : ℕ))) by
        rw [weight_false_eq hend, ← mul_neg, ← Int.sign_neg]
        congr 2
        have := i.2
        simp only [strandEnd, cond_false]
        omega]
    simp only [weightCorner, outerWeight, mul_add, mul_one, sum_neg_distrib, sum_add_distrib]
    ring
  · show weightCorner f (prevSide (nextSide k)) - weightCorner f (nextSide k) +
      ∑ p : Spot c, (if p.1 = nextSide k then
        f p * Int.sign (((p.2 : ℕ) : ℤ) - (j : ℕ)) else 0) = outerWeight f ⟨k, j⟩
    rw [sum_spot_side,
      sum_congr rfl fun (i : Fin (c (nextSide k))) _ => show _ =
          f (strandEnd c (⟨nextSide k, i⟩, true)) by
        rw [weight_false_eq hend, Int.sign_eq_one_of_pos (by
          have := i.2
          simp only [strandEnd, cond_false, prevSide_nextSide]
          omega), mul_one],
      prevSide_nextSide]
    simp only [strandEnd, cond_true, weightCorner, outerWeight, mul_add, mul_one, sum_add_distrib]
    ring

variable [Fintype E] (S : Finset (Spot c))

include hglue hend in
open scoped Classical in
/-- Twice the pairing of the exponent of a weight with a glue-closed set of interior spots: a
weight for each strand, by its ends in the set. -/
theorem two_mul_sum_edgeCoordinate_mul_card (hS : ∀ q ∈ S, glueSpot hc q ∈ S)
    (hint : ∀ q ∈ S, ¬G.IsBoundarySide q.1) (k : E → ℕ)
    (hk : ∀ h, k (G.side h.1 h.2) = (S.filter fun q => q.1 = h).card) :
    2 * ∑ e, G.edgeCoordinate (G.edgeSum (weightCorner f)) e * k e =
      ∑ l : Strand c, outerWeight f l *
        ((if strandEnd c (l, true) ∈ S then 1 else 0) -
          if strandEnd c (l, false) ∈ S then 1 else 0) := by
  have hd := isCornerData_weightCorner hc hglue hend
  set x := G.edgeSum (weightCorner f) with hx
  have hbal : G.IsBalanced x := isBalanced_edgeSum hd
  have h1 : 2 * ∑ e, G.edgeCoordinate x e * k e =
      ∑ q ∈ S, (weightCorner f (prevSide q.1) - weightCorner f q.1) := by
    rw [← sum_fiberwise S (fun q => q.1)
      (fun q => weightCorner f (prevSide q.1) - weightCorner f q.1), mul_sum,
      ← sum_fiberwise univ (fun h : F × Fin 3 => G.side h.1 h.2) fun h =>
        ∑ q ∈ S with q.1 = h, (weightCorner f (prevSide q.1) - weightCorner f q.1)]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, G.two_mul_edgeCoordinate hbal, add_mul]
    have hzero : (if G.IsBoundaryEdge e then x e else 0) * (k e : ℤ) = 0 := by
      split_ifs with hb
      · obtain ⟨a, rfl⟩ := G.exists_side_eq e
        rw [hk a, filter_eq_empty_iff.2 fun q hq (e : q.1 = a) => hint q hq (by rw [e]; exact hb)]
        simp
      · simp
    rw [hzero, add_zero, G.skewAdjacency_mulVec hbal, sum_mul]
    refine sum_congr rfl fun h hh => ?_
    rw [hx, corner_edgeSum hd, corner_edgeSum hd, ← (mem_filter.1 hh).2, hk h, mul_comm,
      ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
  have h2 : ∑ q ∈ S, weightPlace f q = 0 := by
    have e : ∑ q ∈ S, weightPlace f q = ∑ q ∈ S, -weightPlace f q :=
      sum_nbij' (glueSpot hc) (glueSpot hc) hS hS (fun q _ => involutive_glueSpot hc q)
        (fun q _ => involutive_glueSpot hc q) fun q hq => by
          rw [weightPlace_glueSpot hc hglue (hint q hq), neg_neg]
    rw [Finset.sum_neg_distrib] at e
    omega
  have h3 : ∑ q ∈ S, (weightCorner f (prevSide q.1) - weightCorner f q.1) =
      ∑ q ∈ S, (weightCorner f (prevSide q.1) - weightCorner f q.1 + weightPlace f q) := by
    rw [sum_add_distrib, h2, add_zero]
  rw [h1, h3, ← Fintype.sum_ite_mem,
    ← (strandEndEquiv c).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_bool, strandEndEquiv, Equiv.ofBijective_apply, weight_pairing hend,
    if_true, Bool.false_eq_true, if_false]
  split_ifs <;> ring

end Pairing

section Walk

variable [Finite F] (hc : G.IsCornerData fun k => (c k : ℤ))
  {A : Spot c → Prop} (hAg : ∀ q, A q → A (glueSpot hc q))
  (hAe : ∀ q, A q → A (otherEnd c q)) (hAint : ∀ q, A q → ¬G.IsBoundarySide q.1)

include hAg hAe in
omit [Finite F] in
/-- A class is invariant under walking. -/
theorem mem_iterate_iff (n : ℕ) (q : Spot c) :
    A ((strandStep hc)^[n] q) ↔ A q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', strandStep, ← ih]
    refine ⟨fun h => ?_, fun h => hAg _ (hAe _ h)⟩
    simpa [involutive_glueSpot hc _, involutive_otherEnd c _] using hAe _ (hAg _ h)

include hAg hAe hAint in
/-- A walk never comes back to the other end of its start. -/
theorem iterate_ne_otherEnd :
    ∀ (n : ℕ) {x : Spot c}, A x → (strandStep hc)^[n] x ≠ otherEnd c x
  | 0, x, _ => (otherEnd_ne c x).symm
  | 1, x, hx => fun e => by
    refine hAint _ (hAe _ hx) (glueSide_eq_self_iff.1 ?_)
    rw [← glueSpot_fst hc]
    exact congrArg Sigma.fst e
  | n + 2, x, hx => fun e => by
    rw [iterate_succ_apply' _ (n + 1), iterate_succ_apply, strandStep] at e
    refine iterate_ne_otherEnd n (hAg _ (hAe _ hx)) ?_
    have := congrArg (otherEnd c ∘ glueSpot hc) e
    simpa [strandStep, involutive_glueSpot hc _, involutive_otherEnd c _] using this

omit [Finite F] in
/-- The near end of a strand takes the turn to the side before, the far one that to the side after;
the strands outside it are those further from the vertex of its corner. -/
theorem turnPlace_strandEnd (l : Strand c) (b : Bool) :
    turnPlace (!b) (strandEnd c (l, b)) = (c l.1 : ℤ) - 1 - (l.2 : ℕ) ∧
      turnPlace b (strandEnd c (l, b)) = (l.2 : ℕ) - (c l.1 : ℤ) := by
  obtain ⟨k, j⟩ := l
  have : (j : ℕ) < c k := j.2
  cases b <;> constructor <;>
    simp only [turnPlace, shearPlace, strandEnd, Bool.not_false, Bool.not_true, cond_true,
      cond_false, prevSide_nextSide] <;> omega

include hAg hAe hAint in
/-- The periodic walk of a spot in a class reaches either kind of end with only strands of the
class further from the vertex of the turn. -/
theorem exists_iterate_eq_strandEnd_outer (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k)
    (hApar : ∀ p q, A q → (∀ n, ((strandStep hc)^[n] p).1 = ((strandStep hc)^[n] q).1) → A p)
    {x : Spot c} (hx : A x) {P : ℕ} (hP : 0 < P) (hper : (strandStep hc)^[P] x = x) (b : Bool) :
    ∃ (n : ℕ) (l : Strand c), (strandStep hc)^[n] x = strandEnd c (l, b) ∧
      ∀ j, l.2 < j → A (strandEnd c (⟨l.1, j⟩, true)) := by
  obtain ⟨n, hn, hout⟩ := exists_turn_outer hc hG (!b) A
    (fun r => mem_iterate_iff hc hAg hAe 1 r) hP hper
    (fun i => by
      rw [show shearExit _ = _ from
        (congrArg Prod.fst (shearPlace_otherEnd c ((strandStep hc)^[i] x))).symm]
      exact hAint _ (hAe _ ((mem_iterate_iff hc hAg hAe i x).2 hx)))
    fun r hr => hApar r x hx hr
  obtain ⟨⟨l, b'⟩, hl⟩ := (bijective_strandEnd c).2 ((strandStep hc)^[n] x)
  rw [← hl] at hn hout
  have hlt := l.2.2
  obtain rfl : b' = b := by
    by_contra hb
    obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
    rw [(turnPlace_strandEnd l _).2] at hn
    omega
  refine ⟨n, l, hl.symm, fun j hj => ?_⟩
  have hj : (l.2 : ℕ) < j := hj
  have := j.2
  have h := hout (strandEnd c (⟨l.1, j⟩, b')) (by cases b' <;> rfl)
    (by rw [(turnPlace_strandEnd _ b').1]; dsimp only; omega)
    (by rw [(turnPlace_strandEnd _ b').1, (turnPlace_strandEnd l b').1]; dsimp only; omega)
  cases b'
  · simpa [otherEnd_strandEnd] using hAe _ h
  · exact h

include hAg hAe hAint in
/-- A segment of a walk in a class that starts and stops at turns with only strands of the class
further from their vertices, the first at a near end and the last at a far one. -/
theorem exists_isolatingSegment (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k)
    (hApar : ∀ p q, A q → (∀ n, ((strandStep hc)^[n] p).1 =
      ((strandStep hc)^[n] q).1) → A p)
    (hne : ∃ q, A q) :
    ∃ S : Finset (Spot c), (∀ q ∈ S, A q ∧ glueSpot hc q ∈ S) ∧
      (∀ l, strandEnd c (l, true) ∈ S → strandEnd c (l, false) ∈ S) ∧
      (∀ l, strandEnd c (l, false) ∈ S → strandEnd c (l, true) ∉ S →
        ∀ j, l.2 < j → A (strandEnd c (⟨l.1, j⟩, true))) ∧
      ∃ l, strandEnd c (l, false) ∈ S ∧ strandEnd c (l, true) ∉ S := by
  classical
  set σ := strandStep hc with hσ
  have hinj : Injective σ :=
    (involutive_glueSpot hc).injective.comp (involutive_otherEnd c).injective
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨P, hP, hper₀⟩ : ∃ P, 0 < P ∧ σ^[P] q₀ = q₀ := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => σ^[i] q₀
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm (by omega)
    exact ⟨j - i, by omega, hinj.iterate i (by
      rw [← iterate_add_apply, show i + (j - i) = j by omega]; exact e.symm)⟩
  obtain ⟨n₁, a, ha, haout⟩ :=
    exists_iterate_eq_strandEnd_outer hc hAg hAe hAint hG hApar hq₀ hP hper₀ true
  set x := strandEnd c (a, true) with hxdef
  have hx : A x := ha ▸ (mem_iterate_iff hc hAg hAe n₁ q₀).2 hq₀
  have hper : σ^[P] x = x := by
    rw [← ha, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, hper₀]
  -- a far end later on
  have hfar : ∃ m, 0 < m ∧ ∃ l, σ^[m] x = strandEnd c (l, false) ∧
      ∀ j, l.2 < j → A (strandEnd c (⟨l.1, j⟩, true)) := by
    obtain ⟨n, l, hl, hlout⟩ :=
      exists_iterate_eq_strandEnd_outer hc hAg hAe hAint hG hApar hx hP hper false
    exact ⟨n + P, by omega, l, by rw [iterate_add_apply, hper, hl], hlout⟩
  obtain ⟨hm, b, hb, hbout⟩ := Nat.find_spec hfar
  set m := Nat.find hfar with hmdef
  let S : Finset (Spot c) := (Finset.range m).biUnion fun n => {otherEnd c (σ^[n] x), σ^[n + 1] x}
  have hS : ∀ q, q ∈ S ↔ ∃ n < m, q = otherEnd c (σ^[n] x) ∨ q = σ^[n + 1] x := fun q => by
    simp [S]
  have hmid : ∀ n, 0 < n → n < m → otherEnd c (σ^[n] x) ∈ S ∧ σ^[n] x ∈ S := fun n hn hn' =>
    ⟨(hS _).2 ⟨n, hn', .inl rfl⟩,
      (hS _).2 ⟨n - 1, by omega, .inr (by rw [Nat.sub_add_cancel hn])⟩⟩
  -- an end in the set whose other end is not starts or stops the walk
  have hcut : ∀ q ∈ S, otherEnd c q ∈ S ∨
      q = strandEnd c (a, false) ∨ q = strandEnd c (b, false) := by
    intro q hq
    obtain ⟨n, hn, rfl | rfl⟩ := (hS q).1 hq
    · rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact .inr (.inl (by simp [hxdef, otherEnd_strandEnd]))
      · exact .inl (by rw [involutive_otherEnd c _]; exact (hmid n hn' hn).2)
    · rcases (show n + 1 < m ∨ n + 1 = m by omega) with h | h
      · exact .inl (hmid _ n.succ_pos h).1
      · exact .inr (.inr (h ▸ hb))
  refine ⟨S, fun q hq => ?_, fun l hl => ?_, fun l hl hl' => ?_, a, ?_, fun hl => ?_⟩
  · obtain ⟨n, hn, rfl | rfl⟩ := (hS q).1 hq
    · exact ⟨hAe _ ((mem_iterate_iff hc hAg hAe n x).2 hx),
        (hS _).2 ⟨n, hn, .inr (iterate_succ_apply' σ n x).symm⟩⟩
    · refine ⟨(mem_iterate_iff hc hAg hAe _ x).2 hx, (hS _).2 ⟨n, hn, .inl ?_⟩⟩
      rw [iterate_succ_apply', hσ, strandStep]
      exact involutive_glueSpot hc _
  · rcases hcut _ hl with h | h | h
    · rwa [otherEnd_strandEnd] at h
    all_goals exact absurd (congrArg Prod.snd ((bijective_strandEnd c).1 h)) (by simp)
  · rcases hcut _ hl with h | h | h
    · rw [otherEnd_strandEnd] at h
      exact absurd h hl'
    all_goals obtain ⟨rfl, -⟩ := Prod.mk.injEq _ _ _ _ ▸ (bijective_strandEnd c).1 h
    exacts [haout, hbout]
  · exact (hS _).2 ⟨0, hm, .inl (by simp [hxdef, otherEnd_strandEnd])⟩
  · obtain ⟨n, hn, h | h⟩ := (hS _).1 hl
    · exact iterate_ne_otherEnd hc hAg hAe hAint n hx
        (by rw [← involutive_otherEnd c (σ^[n] x), ← h])
    · rcases (show n + 1 = m ∨ n + 1 < m by omega) with e | e
      · rw [e, hb] at h
        simpa using congrArg Prod.snd ((bijective_strandEnd c).1 h)
      · refine Nat.find_min hfar (m := m - (n + 1)) (by omega) ⟨by omega, b, ?_, hbout⟩
        rw [← hb]
        conv_rhs => rw [show m = m - (n + 1) + (n + 1) by omega, iterate_add_apply, ← h]

end Walk

section Isolating

variable [Fintype E] [Fintype F] (hc : G.IsCornerData fun k => (c k : ℤ))

open scoped Classical in
/-- **An isolating state.** A class of closed strands that contains every strand parallel to one
of its own has a glue-closed set of spots, containing the far end of each strand whose near end it
contains, that pairs to zero with the weights vanishing on the class and negatively with those
positive on it and nowhere negative. -/
theorem exists_isolatingState (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k) {A : Spot c → Prop}
    (hAg : ∀ q, A q → A (glueSpot hc q)) (hAe : ∀ q, A q → A (otherEnd c q))
    (hAint : ∀ q, A q → ¬G.IsBoundarySide q.1)
    (hApar : ∀ p q, A q → (∀ n, ((strandStep hc)^[n] p).1 =
      ((strandStep hc)^[n] q).1) → A p)
    (hne : ∃ q, A q) :
    ∃ S : Finset (Spot c), (∀ q ∈ S, A q ∧ glueSpot hc q ∈ S) ∧
      (∀ l, strandEnd c (l, true) ∈ S → strandEnd c (l, false) ∈ S) ∧
      ∀ (f : Spot c → ℤ), (∀ q, f (glueSpot hc q) = f q) → (∀ q, f (otherEnd c q) = f q) →
        ∀ k : E → ℕ, (∀ h, k (G.side h.1 h.2) = (S.filter fun q => q.1 = h).card) →
          ((∀ q, A q → f q = 0) →
            ∑ e, G.edgeCoordinate (G.edgeSum (weightCorner f)) e * k e = 0) ∧
          ((∀ q, 0 ≤ f q) → (∀ q, A q → 0 < f q) →
            ∑ e, G.edgeCoordinate (G.edgeSum (weightCorner f)) e * k e < 0) := by
  obtain ⟨S, hS, hsign, hout, a, haS, haS'⟩ :=
    exists_isolatingSegment hc hAg hAe hAint hG hApar hne
  refine ⟨S, hS, hsign, fun f hglue hend k hk => ?_⟩
  have h := two_mul_sum_edgeCoordinate_mul_card hc hglue hend S (fun q hq => (hS q hq).2)
    (fun q hq => hAint q (hS q hq).1) k hk
  have hmem : ∀ l, strandEnd c (l, false) ∈ S → A (strandEnd c (l, true)) := fun l hl => by
    simpa [otherEnd_strandEnd] using hAe _ (hS _ hl).1
  constructor
  · intro h0
    suffices h' : ∀ l : Strand c, outerWeight f l * ((if strandEnd c (l, true) ∈ S then 1 else 0) -
        if strandEnd c (l, false) ∈ S then 1 else 0) = 0 by
      rw [Finset.sum_eq_zero fun l _ => h' l] at h
      omega
    intro l
    by_cases hf : strandEnd c (l, false) ∈ S
    · by_cases ht : strandEnd c (l, true) ∈ S
      · simp [hf, ht]
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun j _ => ?_) _
      rcases lt_trichotomy (j : ℕ) l.2 with hj | hj | hj
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        ring
      · rw [show (⟨l.1, j⟩ : Strand c) = l from Sigma.ext rfl (heq_of_eq (Fin.ext hj)),
          h0 _ (hmem l hf), zero_mul]
      · rw [h0 _ (hout l hf ht j hj), zero_mul]
    · simp [hf, mt (hsign l) hf]
  · intro hnn hpos
    have hterm : ∀ l ∈ (univ : Finset (Strand c)), outerWeight f l *
        ((if strandEnd c (l, true) ∈ S then 1 else 0) -
          if strandEnd c (l, false) ∈ S then 1 else 0) ≤ 0 := fun l _ => by
      refine mul_nonpos_of_nonneg_of_nonpos ((hnn _).trans (le_outerWeight hnn l)) ?_
      by_cases ht : strandEnd c (l, true) ∈ S
      · simp [ht, hsign l ht]
      · simp only [ht, if_false]
        split_ifs <;> norm_num
    have hlt : outerWeight f a * ((if strandEnd c (a, true) ∈ S then 1 else 0) -
          if strandEnd c (a, false) ∈ S then 1 else 0) < 0 := by
      have := (hpos _ (hmem a haS)).trans_le (le_outerWeight hnn a)
      simp only [haS, haS', if_true, if_false]
      omega
    have := Finset.sum_lt_sum hterm ⟨a, mem_univ _, hlt⟩
    rw [sum_const_zero, ← h] at this
    omega

end Isolating

end Canon.TriangleGluing

end
