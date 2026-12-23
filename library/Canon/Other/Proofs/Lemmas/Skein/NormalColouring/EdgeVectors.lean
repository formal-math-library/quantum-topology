import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.CornerData
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The exponents of the shifted edges

When all marked points lie on the boundary, each edge is moved off them by sweeping both its ends
anticlockwise to the last edge of their fans. The resulting arc passes the corners after the two
ends, so its corner coordinates are `endsBefore` and its exponents are the fan counts of the edge
plus one at the edge itself.

These vectors are a basis of the balanced exponents, with coordinates given by half of
`skewAdjacency *ᵥ x` plus the exponents on the boundary, and the skew adjacency matrix pairs them
by the orientation matrix.

## Main results

* `Canon.TriangleGluing.edgeVector_linearIndependent`
* `Canon.TriangleGluing.edgeVector_dotProduct_skewAdjacency`
-/

noncomputable section

open Matrix

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

open Classical in
/-- The exponents of the edge `i` with both ends swept anticlockwise to the boundary. -/
def edgeVector (i : E) : E → ℤ := fun e => (G.fanCount i e : ℤ) + if i = e then 1 else 0

open Classical in
/-- The coefficients of a balanced vector in the shifted edges. -/
def edgeCoordinate [Fintype E] (x : E → ℤ) (e : E) : ℤ :=
  ((G.skewAdjacency *ᵥ x) e + if G.IsBoundaryEdge e then x e else 0) / 2

variable [Fintype F] (hc : ∀ c, ¬Relation.TransGen G.NextCorner c c)

omit [Fintype F] in
/-- The side across `y` gives the corner before the next one. -/
theorem nextCorner_prevSide {x y : F × Fin 3} (he : G.side x.1 x.2 = G.side y.1 y.2)
    (hne : x ≠ y) : G.NextCorner y (prevSide x) := by
  have hx : ((prevSide x).1, (prevSide x).2 + 1) = x := nextSide_prevSide x
  refine ⟨?_, fun h => hne (hx.symm.trans h)⟩
  rw [show G.side (prevSide x).1 ((prevSide x).2 + 1) = G.side x.1 x.2 from
    congrArg (fun p : F × Fin 3 => G.side p.1 p.2) hx, he]

open Classical in
/-- At the first corner of a fan only the edge it begins with has an end before it. -/
theorem card_endsBefore_first (i : E) {c : F × Fin 3} (h : ∀ p, ¬G.NextCorner p c) :
    (G.endsBefore i c).card = if G.side c.1 (c.2 + 1) = i then 1 else 0 := by
  have key : ∀ p, Relation.ReflTransGen G.NextCorner p c ↔ p = c := fun p => by
    refine ⟨fun hp => ?_, fun hp => hp ▸ .refl⟩
    rcases hp.cases_tail with rfl | ⟨b, -, hb⟩
    exacts [rfl, absurd hb (h b)]
  have : G.endsBefore i c = if G.side c.1 (c.2 + 1) = i then {c} else ∅ := by
    ext p
    simp only [endsBefore, Finset.mem_filter, Finset.mem_univ, true_and, key]
    split_ifs with hi <;> simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    · exact and_iff_left_of_imp fun hp => hp ▸ hi
    · rintro ⟨rfl, hp⟩
      exact hi hp
  rw [this]
  split_ifs <;> simp

include hc in
/-- The corners after the two ends of an edge form a corner datum. -/
theorem isCornerData_endsBefore (i : E) :
    G.IsCornerData fun c => ((G.endsBefore i c).card : ℤ) := fun h h' e => by
  rcases eq_or_ne h h' with rfl | hne
  · rfl
  have h₁ := G.card_endsBefore_next hc (i := i) (G.nextCorner_prevSide e hne)
  have h₂ := G.card_endsBefore_next hc (i := i) (G.nextCorner_prevSide e.symm hne.symm)
  rw [← e] at h₁
  dsimp only
  omega

include hc in
/-- The exponent of a shifted edge on the edge of a side, from the two corners of the side. -/
theorem edgeVector_side (i : E) (x : F × Fin 3) :
    G.edgeVector i (G.side x.1 x.2) =
      (G.endsBefore i x).card + (G.endsBefore i (prevSide x)).card := by
  classical
  rw [edgeVector, G.fanCount_eq_sum_endsBefore]
  by_cases hy : ∃ y, y ≠ x ∧ G.side y.1 y.2 = G.side x.1 x.2
  · obtain ⟨y, hyx, hy⟩ := hy
    have hS : Finset.univ.filter (fun q => G.side q.1 q.2 = G.side x.1 x.2) = {x, y} :=
      Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hq => or_iff_not_imp_left.2 fun hqx => G.eq_of_side_eq hq hy hqx hyx, ?_⟩
        rintro (rfl | rfl)
        exacts [rfl, hy]
    rw [hS, Finset.sum_pair hyx.symm,
      G.card_endsBefore_next hc (i := i) (G.nextCorner_prevSide hy.symm hyx.symm), hy]
    simp only [eq_comm (a := i)]
    push_cast
    ring
  · push Not at hy
    have hS : Finset.univ.filter (fun q => G.side q.1 q.2 = G.side x.1 x.2) = {x} :=
      Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hq => by_contra fun hqx => hy q hqx hq, fun hq => by rw [hq]⟩
    have hx : ((prevSide x).1, (prevSide x).2 + 1) = x := nextSide_prevSide x
    have hs : G.side (prevSide x).1 ((prevSide x).2 + 1) = G.side x.1 x.2 :=
      congrArg (fun p : F × Fin 3 => G.side p.1 p.2) hx
    rw [hS, Finset.sum_singleton, G.card_endsBefore_first i (c := prevSide x) fun p hp =>
      hy p (fun e => hp.2 (hx.trans e.symm)) (hp.1.symm.trans hs), hs]
    simp [eq_comm]

include hc in
/-- A shifted edge is the vector of sums of the corners after its ends. -/
theorem edgeVector_eq_edgeSum (i : E) :
    G.edgeVector i = G.edgeSum fun c => ((G.endsBefore i c).card : ℤ) := funext fun e => by
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  rw [G.edgeVector_side hc, edgeSum_side (G.isCornerData_endsBefore hc i)]

include hc in
/-- The exponents of a shifted edge are balanced. -/
theorem isBalanced_edgeVector (i : E) : G.IsBalanced (G.edgeVector i) := by
  rw [G.edgeVector_eq_edgeSum hc]
  exact isBalanced_edgeSum (G.isCornerData_endsBefore hc i)

include hc in
/-- The corner coordinates of a shifted edge. -/
theorem corner_edgeVector (i : E) (c : F × Fin 3) :
    G.corner (G.edgeVector i) c = (G.endsBefore i c).card := by
  rw [G.edgeVector_eq_edgeSum hc]
  exact corner_edgeSum (G.isCornerData_endsBefore hc i) c

variable [Fintype E]

open Classical in
/-- The matrix product at an edge sums, over its sides, the jumps of the corners. -/
theorem skewAdjacency_mulVec {x : E → ℤ} (hx : G.IsBalanced x) (e : E) :
    (G.skewAdjacency *ᵥ x) e = ∑ h ∈ Finset.univ.filter (fun h => G.side h.1 h.2 = e),
      (G.corner x (prevSide h) - G.corner x h) := by
  classical
  let r : Equiv.Perm (F × Fin 3) := ⟨nextSide, prevSide, prevSide_nextSide, nextSide_prevSide⟩
  have h1 : ∑ h : F × Fin 3,
      (Pi.single e (1 : ℤ) : E → ℤ) (G.side h.1 (h.2 + 1)) * x (G.side h.1 h.2) =
      ∑ h, (Pi.single e (1 : ℤ) : E → ℤ) (G.side h.1 h.2) *
        x (G.side (prevSide h).1 (prevSide h).2) := by
    rw [← Equiv.sum_comp r fun h =>
      (Pi.single e (1 : ℤ) : E → ℤ) (G.side h.1 h.2) * x (G.side (prevSide h).1 (prevSide h).2)]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [r, Equiv.coe_fn_mk, prevSide_nextSide]
    rfl
  have h2 := dotProduct_mulVec_eq_sum_nextSide (G := G) (Pi.single e (1 : ℤ) : E → ℤ) x
  rw [single_dotProduct, one_mul, Finset.sum_sub_distrib, h1, ← Finset.sum_sub_distrib] at h2
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e₁ := two_mul_corner hx h
  have e₂ := two_mul_corner hx (prevSide h)
  have h₃ : prevSide (prevSide h) = nextSide h := by
    simp only [prevSide, nextSide, add_assoc, show (2 : Fin 3) + 2 = 1 by decide]
  rw [nextSide_prevSide, h₃] at e₂
  rw [show G.side h.1 (h.2 + 1) = G.side (nextSide h).1 (nextSide h).2 from rfl, Pi.single_apply]
  split_ifs
  · omega
  · simp

/-- The coefficient at an interior edge is the jump between the corners on its two sides, at a
boundary edge the corner where it begins a fan. -/
theorem edgeCoordinate_eq {x : E → ℤ} (hx : G.IsBalanced x) :
    (∀ c d, G.NextCorner c d →
      G.edgeCoordinate x (G.side c.1 c.2) = G.corner x d - G.corner x c) ∧
    ∀ c, (∀ p, ¬G.NextCorner p c) →
      G.edgeCoordinate x (G.side c.1 (c.2 + 1)) = G.corner x c := by
  classical
  constructor
  · intro c d hcd
    set y : F × Fin 3 := (d.1, d.2 + 1)
    have hy : G.side y.1 y.2 = G.side c.1 c.2 := hcd.1
    have hyc : y ≠ c := hcd.2
    have hS : Finset.univ.filter (fun q => G.side q.1 q.2 = G.side c.1 c.2) = {c, y} :=
      Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hq => or_iff_not_imp_left.2 fun hqx => G.eq_of_side_eq hq hy hqx hyc, ?_⟩
        rintro (rfl | rfl)
        exacts [rfl, hy]
    have hb : ¬G.IsBoundaryEdge (G.side c.1 c.2) := fun h => by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
      exact hyc ((ha.subset (show y ∈ G.incidences _ from hy)).trans
        (ha.subset (show c ∈ G.incidences (G.side c.1 c.2) from rfl)).symm)
    have hd : prevSide y = d := prevSide_nextSide d
    have hflip := isCornerData_corner hx y c hy
    rw [edgeCoordinate, G.skewAdjacency_mulVec hx, if_neg hb, hS, Finset.sum_pair hyc.symm, hd]
    rw [hd] at hflip
    omega
  · intro c hfirst
    set y : F × Fin 3 := (c.1, c.2 + 1)
    have hone : ∀ q, G.side q.1 q.2 = G.side c.1 (c.2 + 1) ↔ q = y := fun q => by
      refine ⟨fun hq => by_contra fun hne => hfirst q ⟨hq.symm, Ne.symm hne⟩, ?_⟩
      rintro rfl
      rfl
    have hb : G.IsBoundaryEdge (G.side c.1 (c.2 + 1)) :=
      Set.ncard_eq_one.2 ⟨y, Set.ext fun q => hone q⟩
    have hd : prevSide y = c := prevSide_nextSide c
    have hsum := corner_add_corner_prevSide hx y
    rw [hd] at hsum
    rw [edgeCoordinate, G.skewAdjacency_mulVec hx, if_pos hb,
      show Finset.univ.filter (fun q => G.side q.1 q.2 = G.side c.1 (c.2 + 1)) = {y} from
        Finset.ext fun q => by simp [hone q], Finset.sum_singleton, hd]
    simp only [y] at hsum ⊢
    omega

include hc in
open Classical in
/-- The coefficients of a shifted edge are those of one edge. -/
theorem edgeCoordinate_edgeVector (i e : E) :
    G.edgeCoordinate (G.edgeVector i) e = if i = e then 1 else 0 := by
  classical
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  obtain ⟨hstep, hfirst⟩ := G.edgeCoordinate_eq (G.isBalanced_edgeVector hc i)
  by_cases hp : ∃ p, G.NextCorner p (prevSide h)
  · obtain ⟨p, hp⟩ := hp
    have hs : G.side p.1 p.2 = G.side h.1 h.2 := hp.1.symm.trans
      (congrArg (fun q : F × Fin 3 => G.side q.1 q.2) (nextSide_prevSide h))
    rw [← hs, hstep p _ hp, G.corner_edgeVector hc, G.corner_edgeVector hc,
      G.card_endsBefore_next hc (i := i) hp]
    simp only [eq_comm (a := i)]
    push_cast
    ring
  · push Not at hp
    have hs : G.side (prevSide h).1 ((prevSide h).2 + 1) = G.side h.1 h.2 :=
      congrArg (fun q : F × Fin 3 => G.side q.1 q.2) (nextSide_prevSide h)
    rw [← hs, hfirst _ hp, G.corner_edgeVector hc, G.card_endsBefore_first i hp]
    simp [eq_comm]

include hc in
/-- The coefficients of a balanced vector rebuild its corner coordinates. -/
theorem sum_edgeCoordinate_mul_endsBefore {x : E → ℤ} (hx : G.IsBalanced x) (c : F × Fin 3) :
    ∑ i, G.edgeCoordinate x i * (G.endsBefore i c).card = G.corner x c := by
  classical
  obtain ⟨hstep, hfirst⟩ := G.edgeCoordinate_eq hx
  have : IsTrans (F × Fin 3) (Relation.TransGen G.NextCorner) :=
    ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen G.NextCorner) := ⟨hc⟩
  induction c using (Finite.wellFounded_of_trans_of_irrefl
    (Relation.TransGen G.NextCorner)).induction with
  | h c ih =>
    by_cases hp : ∃ p, G.NextCorner p c
    · obtain ⟨p, hp⟩ := hp
      simp only [G.card_endsBefore_next hc hp, Nat.cast_add, mul_add, Finset.sum_add_distrib,
        ih p (.single hp), Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, hstep p c hp]
      ring
    · push Not at hp
      simp only [G.card_endsBefore_first _ hp, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hfirst c hp]

include hc in
/-- A balanced vector is the combination of the shifted edges with its coefficients. -/
theorem sum_edgeCoordinate_smul_edgeVector {x : E → ℤ} (hx : G.IsBalanced x) :
    ∑ i, G.edgeCoordinate x i • G.edgeVector i = x := funext fun e => by
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G.edgeVector_side hc, mul_add,
    Finset.sum_add_distrib, G.sum_edgeCoordinate_mul_endsBefore hc hx,
    corner_add_corner_prevSide hx]

include hc in
/-- The shifted edges are linearly independent. -/
theorem edgeVector_linearIndependent : LinearIndependent ℤ G.edgeVector := by
  classical
  refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
  have hb := G.isBalanced_edgeVector hc
  have key : ∀ c, ∑ j, a j * ((G.endsBefore j c).card : ℤ) = 0 := fun c => by
    have h₁ := fun d : F × Fin 3 => congrFun ha (G.side d.1 d.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      ← corner_add_corner_prevSide (hb _), G.corner_edgeVector hc, mul_add,
      Finset.sum_add_distrib] at h₁
    have h₂ := h₁ c
    have h₃ := h₁ (prevSide c)
    have h₄ := h₁ (nextSide c)
    have h₅ : prevSide (prevSide c) = nextSide c := by
      simp only [prevSide, nextSide, add_assoc, show (2 : Fin 3) + 2 = 1 by decide]
    rw [h₅] at h₃
    rw [prevSide_nextSide] at h₄
    omega
  obtain ⟨h, rfl⟩ := G.exists_side_eq i
  by_cases hp : ∃ p, G.NextCorner p (prevSide h)
  · obtain ⟨p, hp⟩ := hp
    have hs : G.side p.1 p.2 = G.side h.1 h.2 := hp.1.symm.trans
      (congrArg (fun q : F × Fin 3 => G.side q.1 q.2) (nextSide_prevSide h))
    have := key (prevSide h)
    simp only [G.card_endsBefore_next hc hp, Nat.cast_add, mul_add, Finset.sum_add_distrib,
      key p, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add, hs] at this
    exact this
  · push Not at hp
    have := key (prevSide h)
    have hs : G.side (prevSide h).1 ((prevSide h).2 + 1) = G.side h.1 h.2 :=
      congrArg (fun q : F × Fin 3 => G.side q.1 q.2) (nextSide_prevSide h)
    simp only [G.card_endsBefore_first _ hp, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hs] at this
    exact this

open Classical in
/-- Twice the coefficients: the skew adjacency matrix plus the exponents on the boundary. -/
theorem two_mul_edgeCoordinate {x : E → ℤ} (hx : G.IsBalanced x) (e : E) :
    2 * G.edgeCoordinate x e =
      (G.skewAdjacency *ᵥ x) e + if G.IsBoundaryEdge e then x e else 0 := by
  obtain ⟨hstep, hfirst⟩ := G.edgeCoordinate_eq hx
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  rw [G.skewAdjacency_mulVec hx]
  by_cases hy : ∃ y, y ≠ h ∧ G.side y.1 y.2 = G.side h.1 h.2
  · obtain ⟨y, hyh, hy⟩ := hy
    have hS : Finset.univ.filter (fun q => G.side q.1 q.2 = G.side h.1 h.2) = {h, y} :=
      Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hq => or_iff_not_imp_left.2 fun hqx => G.eq_of_side_eq hq hy hqx hyh, ?_⟩
        rintro (rfl | rfl)
        exacts [rfl, hy]
    have hb : ¬G.IsBoundaryEdge (G.side h.1 h.2) := fun hb => by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hb
      exact hyh ((ha.subset (show y ∈ G.incidences _ from hy)).trans
        (ha.subset (show h ∈ G.incidences (G.side h.1 h.2) from rfl)).symm)
    have h₁ := hstep y _ (G.nextCorner_prevSide hy.symm hyh.symm)
    have h₂ := isCornerData_corner hx y h hy
    rw [hy] at h₁
    rw [hS, Finset.sum_pair hyh.symm, if_neg hb, h₁]
    omega
  · push Not at hy
    have hb : G.IsBoundaryEdge (G.side h.1 h.2) :=
      Set.ncard_eq_one.2 ⟨h, Set.ext fun q =>
        ⟨fun hq => by_contra fun hne => hy q hne hq, fun hq => by rw [hq]; rfl⟩⟩
    have hs : G.side (prevSide h).1 ((prevSide h).2 + 1) = G.side h.1 h.2 :=
      congrArg (fun q : F × Fin 3 => G.side q.1 q.2) (nextSide_prevSide h)
    have h₁ := hfirst (prevSide h) fun p hp =>
      hy p (fun e => hp.2 ((nextSide_prevSide h).trans e.symm)) (hp.1.symm.trans hs)
    rw [hs] at h₁
    rw [show Finset.univ.filter (fun q => G.side q.1 q.2 = G.side h.1 h.2) = {h} from
        Finset.ext fun q => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hq => by_contra fun hne => hy q hne hq, fun hq => by rw [hq]⟩,
      Finset.sum_singleton, if_pos hb, h₁, ← corner_add_corner_prevSide hx h]
    ring

include hc in
/-- The skew adjacency matrix pairs the shifted edges by the orientation matrix. -/
theorem edgeVector_dotProduct_skewAdjacency (i j : E) :
    G.edgeVector i ⬝ᵥ G.skewAdjacency *ᵥ G.edgeVector j = G.orientationMatrix i j := by
  classical
  have key : ∀ a b, G.edgeVector a ⬝ᵥ G.skewAdjacency *ᵥ G.edgeVector b =
      2 * G.edgeVector a b -
        ∑ e, if G.IsBoundaryEdge e then G.edgeVector a e * G.edgeVector b e else 0 := fun a b => by
    have h2 := fun e => G.two_mul_edgeCoordinate (G.isBalanced_edgeVector hc b) e
    simp only [G.edgeCoordinate_edgeVector hc] at h2
    rw [dotProduct, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
      Finset.sum_eq_single b (fun e _ hne => ?_) fun h => absurd (Finset.mem_univ b) h]
    · have h := h2 b
      rw [if_pos rfl] at h
      split_ifs with hb <;> simp only [hb, if_true, if_false] at h <;>
        linear_combination -(G.edgeVector a b) * h
    · have h := h2 e
      rw [if_neg (Ne.symm hne)] at h
      split_ifs with hb <;> simp only [hb, if_true, if_false] at h <;>
        linear_combination -(G.edgeVector a e) * h
  have hskew : G.edgeVector j ⬝ᵥ G.skewAdjacency *ᵥ G.edgeVector i =
      -(G.edgeVector i ⬝ᵥ G.skewAdjacency *ᵥ G.edgeVector j) := by
    simp only [dotProduct_mulVec_eq_sum_nextSide, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsym : (∑ e, if G.IsBoundaryEdge e then G.edgeVector j e * G.edgeVector i e else 0) =
      ∑ e, if G.IsBoundaryEdge e then G.edgeVector i e * G.edgeVector j e else 0 :=
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hij := key i j
  have hji := key j i
  rw [hskew, hsym] at hji
  simp only [orientationMatrix, Matrix.of_apply]
  simp only [edgeVector, eq_comm (a := j)] at hij hji ⊢
  omega

include hc in
/-- The pairing of two combinations of shifted edges is that of their coefficients by the
orientation matrix. -/
theorem sum_smul_edgeVector_dotProduct_skewAdjacency (a b : E → ℤ) :
    (∑ i, a i • G.edgeVector i) ⬝ᵥ G.skewAdjacency *ᵥ ∑ j, b j • G.edgeVector j =
      a ⬝ᵥ G.orientationMatrix *ᵥ b := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, G.edgeVector_dotProduct_skewAdjacency hc]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Canon.TriangleGluing
