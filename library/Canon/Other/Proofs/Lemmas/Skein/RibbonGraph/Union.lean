import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Disjoint unions of ribbon graphs

Two ribbon graphs that do not meet form one, with the pieces of the first numbered first.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The points of a closed strand are covered. -/
lemma loop_mem_image (T : EmbeddedRibbonGraph κ Coupon I M) (i : Fin T.numLoops) (t : ℝ) :
    (T.loop i t).proj ∈ T.image :=
  .inl (mem_iUnion.2 ⟨.inl i, t, mem_univ _, rfl⟩)

/-- The points of an arc are covered. -/
lemma edge_mem_image (T : EmbeddedRibbonGraph κ Coupon I M) (i : Fin T.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (T.edge i t).proj ∈ T.image :=
  .inl (mem_iUnion.2 ⟨.inr i, t, ht, rfl⟩)

/-- The points of a coupon are covered. -/
lemma coupon_mem_image (T : EmbeddedRibbonGraph κ Coupon I M) (c : Fin T.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : T.coupon c p ∈ T.image :=
  .inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)

section Union

variable (T S : EmbeddedRibbonGraph κ Coupon I M)

/-- The places on the coupons and the free ends of two graphs, as those of their union. -/
def unionPorts :
    (Σ c : Fin (T.numCoupons + S.numCoupons),
        (Sum.elim T.label S.label (finSumFinEquiv.symm c)).Port) ⊕ Fin (T.numEnds + S.numEnds) ≃
      ((Σ c, (T.label c).Port) ⊕ Fin T.numEnds) ⊕ ((Σ c, (S.label c).Port) ⊕ Fin S.numEnds) :=
  (((Equiv.sigmaCongrLeft (β := fun d => (Sum.elim T.label S.label d).Port)
    finSumFinEquiv.symm).trans (Equiv.sumSigmaDistrib _)).sumCongr finSumFinEquiv.symm).trans
      (Equiv.sumSumSumComm _ _ _ _)

/-- Where the ends of the arcs of the union lie. -/
def unionEndpoint :
    Fin (T.numEdges + S.numEdges) × Fin 2 ≃
      (Σ c : Fin (T.numCoupons + S.numCoupons),
        (Sum.elim T.label S.label (finSumFinEquiv.symm c)).Port) ⊕
          Fin (T.numEnds + S.numEnds) :=
  ((finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans (T.endpoint.sumCongr S.endpoint))).trans
      (unionPorts T S).symm

/-- An end of an arc of the union at a place of a coupon is an end in one of the two graphs at
the place of its coupon. -/
lemma unionEndpoint_eq_inl {i : Fin (T.numEdges + S.numEdges)} {b : Fin 2}
    {c : Fin (T.numCoupons + S.numCoupons)}
    {p : (Sum.elim T.label S.label (finSumFinEquiv.symm c)).Port}
    (h : unionEndpoint T S (i, b) = Sum.inl ⟨c, p⟩) :
    Sum.map T.endpoint S.endpoint (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm i, b)) =
      Equiv.sumSumSumComm _ _ _ _
        (Sum.inl (Equiv.sumSigmaDistrib (fun d => (Sum.elim T.label S.label d).Port)
          ⟨finSumFinEquiv.symm c, p⟩)) :=
  ((unionPorts T S).apply_symm_apply _).symm.trans (congrArg (unionPorts T S) h)

/-- A free end of the union is a free end of one of the two graphs. -/
lemma unionEndpoint_eq_inr {i : Fin (T.numEdges + S.numEdges)} {b : Fin 2}
    {e : Fin (T.numEnds + S.numEnds)} (h : unionEndpoint T S (i, b) = Sum.inr e) :
    Sum.map T.endpoint S.endpoint (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm i, b)) =
      Equiv.sumSumSumComm _ _ _ _ (Sum.inr (finSumFinEquiv.symm e)) :=
  ((unionPorts T S).apply_symm_apply _).symm.trans (congrArg (unionPorts T S) h)

/-- The union of two ribbon graphs that do not meet, the pieces of the first numbered first. -/
protected def union (h : Disjoint T.image S.image) : EmbeddedRibbonGraph κ Coupon I M where
  numLoops := T.numLoops + S.numLoops
  numEdges := T.numEdges + S.numEdges
  numCoupons := T.numCoupons + S.numCoupons
  numEnds := T.numEnds + S.numEnds
  loop := Fin.append T.loop S.loop
  edge i := Sum.elim T.edge S.edge (finSumFinEquiv.symm i)
  coupon c := Sum.elim T.coupon S.coupon (finSumFinEquiv.symm c)
  loopColour := Fin.append T.loopColour S.loopColour
  edgeColour i := Sum.elim T.edgeColour S.edgeColour (finSumFinEquiv.symm i)
  label c := Sum.elim T.label S.label (finSumFinEquiv.symm c)
  endpoint := unionEndpoint T S
  isFramedLinkBand := T.isFramedLinkBand.append S.isFramedLinkBand fun i j s t e =>
    h.ne_of_mem (T.loop_mem_image i s) (S.loop_mem_image j t) e
  smooth_edge i := by
    rcases finSumFinEquiv.symm i with j | j
    exacts [T.smooth_edge j, S.smooth_edge j]
  independent_edge i := by
    rcases finSumFinEquiv.symm i with j | j
    exacts [T.independent_edge j, S.independent_edge j]
  smooth_coupon c := by
    rcases finSumFinEquiv.symm c with j | j
    exacts [T.smooth_coupon j, S.smooth_coupon j]
  immersed_coupon c := by
    rcases finSumFinEquiv.symm c with j | j
    exacts [T.immersed_coupon j, S.immersed_coupon j]
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht e
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply] at e
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · simp only [Prod.ext_iff] at *
      have := T.injOn_edge (x₁ := (i, s)) (x₂ := (j, t)) hs ht e
      simpa using this
    · exact absurd e (h.ne_of_mem (T.edge_mem_image i hs) (S.edge_mem_image j ht))
    · exact absurd e.symm (h.ne_of_mem (T.edge_mem_image j ht) (S.edge_mem_image i hs))
    · simp only [Prod.ext_iff] at *
      have := S.injOn_edge (x₁ := (i, s)) (x₂ := (j, t)) hs ht e
      simpa using this
  injOn_coupon := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht e
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply] at e
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have := T.injOn_coupon (x₁ := (i, s)) (x₂ := (j, t)) hs ht e
      simpa using this
    · exact absurd e (h.ne_of_mem (T.coupon_mem_image i hs) (S.coupon_mem_image j ht))
    · exact absurd e.symm (h.ne_of_mem (T.coupon_mem_image j ht) (S.coupon_mem_image i hs))
    · have := S.injOn_coupon (x₁ := (i, s)) (x₂ := (j, t)) hs ht e
      simpa using this
  loop_ne_edge i j := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rw [Equiv.symm_apply_apply]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rcases j with j | j
      exacts [T.loop_ne_edge i j,
        fun s t ht => h.ne_of_mem (T.loop_mem_image i s) (S.edge_mem_image j ht)]
    | right i =>
      rw [Fin.append_right]
      rcases j with j | j
      exacts [fun s t ht => (h.ne_of_mem (T.edge_mem_image j ht) (S.loop_mem_image i s)).symm,
        S.loop_ne_edge i j]
  loop_notMem_coupon i s c := by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rcases finSumFinEquiv.symm c with j | j
      exacts [T.loop_notMem_coupon i s j, fun ⟨p, hp, e⟩ =>
        h.ne_of_mem (T.loop_mem_image i s) (S.coupon_mem_image j hp) e.symm]
    | right i =>
      rw [Fin.append_right]
      rcases finSumFinEquiv.symm c with j | j
      exacts [fun ⟨p, hp, e⟩ => h.ne_of_mem (T.coupon_mem_image j hp) (S.loop_mem_image i s) e,
        S.loop_notMem_coupon i s j]
  edge_notMem_coupon i t ht c := by
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm c with j | j
    exacts [T.edge_notMem_coupon i t ht j, fun ⟨p, hp, e⟩ =>
      h.ne_of_mem (T.edge_mem_image i (Ioo_subset_Icc_self ht)) (S.coupon_mem_image j hp) e.symm,
      fun ⟨p, hp, e⟩ =>
      h.ne_of_mem (T.coupon_mem_image j hp) (S.edge_mem_image i (Ioo_subset_Icc_self ht)) e,
      S.edge_notMem_coupon i t ht j]
  end_notMem_coupon i b e he c := by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hq := unionEndpoint_eq_inr T S he
    revert hq
    generalize finSumFinEquiv.symm i = i', finSumFinEquiv.symm e = e',
      finSumFinEquiv.symm c = c'
    rcases i' with i | i <;> rcases e' with e | e <;> rcases c' with j | j <;> intro hq
    exacts [T.end_notMem_coupon i b e (Sum.inl_injective hq) j, fun ⟨p, hp, e⟩ =>
      h.ne_of_mem (T.edge_mem_image i hb) (S.coupon_mem_image j hp) e.symm,
      absurd hq Sum.inl_ne_inr, absurd hq Sum.inl_ne_inr,
      absurd hq Sum.inr_ne_inl, absurd hq Sum.inr_ne_inl,
      fun ⟨p, hp, e⟩ => h.ne_of_mem (T.coupon_mem_image j hp) (S.edge_mem_image i hb) e,
      S.end_notMem_coupon i b e (Sum.inr_injective hq) j]
  attached i b c p hp := by
    have hq := unionEndpoint_eq_inl T S hp
    clear hp
    revert p
    generalize finSumFinEquiv.symm i = i', finSumFinEquiv.symm c = c'
    rcases i' with i | i <;> rcases c' with d | d <;> intro p hq
    exacts [T.attached i b d p (Sum.inl_injective hq), absurd hq Sum.inl_ne_inr,
      absurd hq Sum.inr_ne_inl, S.attached i b d p (Sum.inr_injective hq)]

end Union

end Canon.EmbeddedRibbonGraph

end
