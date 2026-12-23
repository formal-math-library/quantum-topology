import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Ribbon graphs from their pieces

A ribbon graph is determined, up to the numbering of its free ends, by its circles, arcs, squares,
colours and labels: an end of an arc is attached to a place exactly when it lies there. Hence
pieces that meet as those of a ribbon graph do make up a ribbon graph.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A place on a side divided into `n + 1` equal parts lies on the side. -/
private lemma succ_div_mem_Icc {n : ℕ} (j : Fin n) :
    ((j : ℕ) + 1 : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ j.2.le)⟩

/-- The places of a coupon lie on the unit square. -/
lemma CouponLabel.portPoint_mem (a : CouponLabel κ Coupon) (p : a.Port) :
    a.portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := by
  rcases p with j | j <;> simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨⟨(succ_div_mem_Icc j).1, by simp⟩, ⟨(succ_div_mem_Icc j).2, by simp⟩⟩

/-- Different places of a coupon are different points of the unit square. -/
lemma CouponLabel.portPoint_injective (a : CouponLabel κ Coupon) : Injective a.portPoint := by
  have hd : ∀ {n : ℕ} (j j' : Fin n),
      ((j : ℕ) + 1 : ℝ) / (n + 1) = ((j' : ℕ) + 1 : ℝ) / (n + 1) → j = j' := fun {n} j j' h => by
    rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  rintro (j | j) (j' | j') h <;>
    simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (hd j j' h.1)
  · exact absurd h.2 zero_ne_one
  · exact absurd h.2 one_ne_zero
  · exact congrArg Sum.inr (hd j j' h.1)

/-- The end `b` of an arc is at a parameter in the unit interval. -/
lemma arcEnd_mem_Icc (b : Fin 2) : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  fin_cases b <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type w) [TopologicalSpace M] [ChartedSpace H M]

variable (κ Coupon) in
/-- What a ribbon graph consists of: circles, arcs, squares, colours and labels. -/
structure RibbonPieces where
  /-- The number of circles. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numEdges : ℕ
  /-- The number of squares. -/
  numCoupons : ℕ
  /-- The circles. -/
  loop : Fin numLoops → ℝ → TangentBundle I M
  /-- The arcs. -/
  edge : Fin numEdges → ℝ → TangentBundle I M
  /-- The squares. -/
  coupon : Fin numCoupons → ℝ × ℝ → M
  /-- The colours of the circles. -/
  loopColour : Fin numLoops → κ
  /-- The colours of the arcs. -/
  edgeColour : Fin numEdges → κ
  /-- What the squares carry. -/
  label : Fin numCoupons → CouponLabel κ Coupon

variable {I M}

namespace RibbonPieces

variable (P : RibbonPieces κ Coupon I M)

/-- The point of an end of an arc. -/
def endPoint (q : Fin P.numEdges × Fin 2) : M := (P.edge q.1 ((q.2 : ℕ) : ℝ)).proj

/-- The point of a place on a square. -/
def portAt (x : Σ c, (P.label c).Port) : M := P.coupon x.1 ((P.label x.1).portPoint x.2)

/-- An end of an arc is attached when it lies at a place of a square. -/
def IsAttached (q : Fin P.numEdges × Fin 2) : Prop := ∃ x, P.endPoint q = P.portAt x

variable [IsManifold I ∞ M]

/-- The pieces meet as those of a ribbon graph: they are disjoint but for ends of arcs at places
of squares, every place has such an end, and there the colour, the direction and the framing are
those of the place. -/
structure IsValid : Prop where
  isFramedLinkBand : IsFramedLinkBand P.loop
  smooth_edge : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (P.edge i) (Icc 0 1)
  independent_edge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ) I (fun u => (P.edge i u).proj) (Icc 0 1) t (1 : ℝ) : E),
      (P.edge i t).2]
  smooth_coupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (P.coupon c)
  immersed_coupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    Injective (differential 𝓘(ℝ, ℝ × ℝ) I (P.coupon c) p)
  injOn_edge : InjOn (fun p : Fin P.numEdges × ℝ => (P.edge p.1 p.2).proj)
    {p | p.2 ∈ Icc (0 : ℝ) 1}
  injOn_coupon : InjOn (fun p : Fin P.numCoupons × (ℝ × ℝ) => P.coupon p.1 p.2)
    {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1}
  loop_ne_edge : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (P.loop i s).proj ≠ (P.edge j t).proj
  loop_notMem_coupon : ∀ i s c, (P.loop i s).proj ∉ P.coupon c '' Icc (0 : ℝ × ℝ) 1
  edge_notMem_coupon : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c,
    (P.edge i t).proj ∉ P.coupon c '' Icc (0 : ℝ × ℝ) 1
  free_notMem : ∀ q, ¬P.IsAttached q → ∀ c, P.endPoint q ∉ P.coupon c '' Icc (0 : ℝ × ℝ) 1
  port_used : ∀ x, ∃ q, P.endPoint q = P.portAt x
  attached : ∀ i b c (p : (P.label c).Port), P.endPoint (i, b) = P.portAt ⟨c, p⟩ →
    P.edgeColour i = ((P.label c).portEnd p).1 ∧ decide (b = 1) = (P.label c).arrives p ∧
      ∃ a e : ℝ, 0 < (if ((P.label c).portEnd p).2 then a else -a) ∧ a * e < 0 ∧
        (mfderivWithin 𝓘(ℝ) I (fun u => (P.edge i u).proj) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : E) =
          a • differential 𝓘(ℝ, ℝ × ℝ) I (P.coupon c) ((P.label c).portPoint p) (0, 1) ∧
        ((P.edge i ((b : ℕ) : ℝ)).2 : E) =
          e • differential 𝓘(ℝ, ℝ × ℝ) I (P.coupon c) ((P.label c).portPoint p) (1, 0)

namespace IsValid

variable {P} (hP : P.IsValid)
include hP

/-- Different ends of arcs are different points. -/
lemma endPoint_injective : Injective P.endPoint := by
  intro q q' h
  have := hP.injOn_edge (x₁ := (q.1, ((q.2 : ℕ) : ℝ))) (x₂ := (q'.1, ((q'.2 : ℕ) : ℝ)))
    (arcEnd_mem_Icc _) (arcEnd_mem_Icc _) h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  exact Prod.ext h1 (Fin.ext (Nat.cast_injective h2))

/-- Different places are different points. -/
lemma portAt_injective : Injective P.portAt := by
  rintro ⟨c, p⟩ ⟨c', p'⟩ h
  have := hP.injOn_coupon (x₁ := (c, (P.label c).portPoint p))
    (x₂ := (c', (P.label c').portPoint p')) ((P.label c).portPoint_mem p)
    ((P.label c').portPoint_mem p') h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  dsimp only at h1
  subst h1
  exact congrArg (Sigma.mk c) ((P.label c).portPoint_injective h2)

/-- The attached ends, one for each place. -/
def attachedEquiv : {q // P.IsAttached q} ≃ Σ c, (P.label c).Port :=
  Equiv.ofBijective (fun q => q.2.choose)
    ⟨fun q q' (h : q.2.choose = q'.2.choose) => Subtype.ext (hP.endPoint_injective
      (q.2.choose_spec.trans ((congrArg P.portAt h).trans q'.2.choose_spec.symm))),
    fun x => by
      obtain ⟨q, hq⟩ := hP.port_used x
      have h : P.IsAttached q := ⟨x, hq⟩
      exact ⟨⟨q, h⟩, hP.portAt_injective (h.choose_spec.symm.trans hq)⟩⟩

open scoped Classical in
/-- Where the ends of the arcs are. -/
def endpointEquiv :
    Fin P.numEdges × Fin 2 ≃
      (Σ c, (P.label c).Port) ⊕ Fin (Nat.card {q // ¬P.IsAttached q}) :=
  (Equiv.sumCompl P.IsAttached).symm.trans (hP.attachedEquiv.sumCongr (Finite.equivFin _))

open scoped Classical in
/-- An end put at a place lies there. -/
lemma endPoint_eq_portAt {q x} (h : hP.endpointEquiv q = Sum.inl x) :
    P.endPoint q = P.portAt x := by
  have hq : q = (hP.attachedEquiv.symm x).1 := hP.endpointEquiv.eq_symm_apply.2 h
  rw [hq]
  have := (hP.attachedEquiv.symm x).2.choose_spec
  rwa [show (hP.attachedEquiv.symm x).2.choose = x from hP.attachedEquiv.apply_symm_apply x]
    at this

open scoped Classical in
/-- An end declared free is not attached. -/
lemma not_isAttached {q k} (h : hP.endpointEquiv q = Sum.inr k) : ¬P.IsAttached q := by
  rw [hP.endpointEquiv.eq_symm_apply.2 h]
  exact ((Finite.equivFin {q // ¬P.IsAttached q}).symm k).2

/-- The ribbon graph made of valid pieces. -/
def toGraph : EmbeddedRibbonGraph κ Coupon I M where
  numLoops := P.numLoops
  numEdges := P.numEdges
  numCoupons := P.numCoupons
  numEnds := Nat.card {q // ¬P.IsAttached q}
  loop := P.loop
  edge := P.edge
  coupon := P.coupon
  loopColour := P.loopColour
  edgeColour := P.edgeColour
  label := P.label
  endpoint := hP.endpointEquiv
  isFramedLinkBand := hP.isFramedLinkBand
  smooth_edge := hP.smooth_edge
  independent_edge := hP.independent_edge
  smooth_coupon := hP.smooth_coupon
  immersed_coupon := hP.immersed_coupon
  injOn_edge := hP.injOn_edge
  injOn_coupon := hP.injOn_coupon
  loop_ne_edge := hP.loop_ne_edge
  loop_notMem_coupon := hP.loop_notMem_coupon
  edge_notMem_coupon := hP.edge_notMem_coupon
  end_notMem_coupon i b _ h := hP.free_notMem (i, b) (hP.not_isAttached h)
  attached i b c p h := by
    obtain ⟨h1, h2, h3⟩ := hP.attached i b c p (hP.endPoint_eq_portAt h)
    exact ⟨h1, h2, hP.endPoint_eq_portAt h, h3⟩

/-- When every end is attached the graph has no free ends. -/
lemma numEnds_toGraph (h : ∀ q, P.IsAttached q) : hP.toGraph.numEnds = 0 :=
  Nat.card_eq_zero.2 (.inl ⟨fun q => q.2 (h q.1)⟩)

/-- The closed graph made of valid pieces all whose ends are attached. -/
def toClosed (h : ∀ q, P.IsAttached q) : ClosedEmbeddedRibbonGraph κ Coupon I M :=
  ⟨hP.toGraph, hP.numEnds_toGraph h⟩

end IsValid

end RibbonPieces

variable [IsManifold I ∞ M]

namespace EmbeddedRibbonGraph

/-- The unit square has unique derivatives. -/
lemma uniqueMDiffOn_unitSquare : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ × ℝ) 1) := by
  rw [uniqueMDiffOn_iff_uniqueDiffOn]
  show UniqueDiffOn ℝ (Icc ((0, 0) : ℝ × ℝ) (1, 1))
  rw [← Icc_prod_Icc]
  exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

variable (S : EmbeddedRibbonGraph κ Coupon I M) {P : RibbonPieces κ Coupon I M}
  (eL : Fin P.numLoops ≃ Fin S.numLoops) (eE : Fin P.numEdges ≃ Fin S.numEdges)
  (eC : Fin P.numCoupons ≃ Fin S.numCoupons)
  (hlab : ∀ c, S.label (eC c) = P.label c)
  (hl : ∀ i t, S.loop (eL i) t = P.loop i t)
  (he : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.edge (eE i) t = P.edge i t)
  (hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon (eC c) p = P.coupon c p)

include hlab he hc in
/-- Ends of pieces of a graph lie at places of squares only if they are attached there. -/
lemma exists_port_of_endPoint_eq {i b c} {p : (P.label c).Port}
    (h : P.endPoint (i, b) = P.portAt ⟨c, p⟩) :
    ∃ q : (S.label (eC c)).Port, S.endpoint (eE i, b) = Sum.inl ⟨eC c, q⟩ ∧
      (P.label c).portEnd p = (S.label (eC c)).portEnd q ∧
      (P.label c).arrives p = (S.label (eC c)).arrives q ∧
      (P.label c).portPoint p = (S.label (eC c)).portPoint q := by
  have hb := arcEnd_mem_Icc b
  have hmem := (P.label c).portPoint_mem p
  have h' : (S.edge (eE i) ((b : ℕ) : ℝ)).proj = S.coupon (eC c) ((P.label c).portPoint p) := by
    rw [he i _ hb, hc c _ hmem]; exact h
  obtain ⟨q, hq⟩ : ∃ q : (S.label (eC c)).Port,
      (P.label c).portEnd p = (S.label (eC c)).portEnd q ∧
        (P.label c).arrives p = (S.label (eC c)).arrives q ∧
        (P.label c).portPoint p = (S.label (eC c)).portPoint q :=
    (by rintro a rfl p; exact ⟨p, rfl, rfl, rfl⟩ : ∀ a, S.label (eC c) = a →
      ∀ p : a.Port, ∃ q : (S.label (eC c)).Port,
        a.portEnd p = (S.label (eC c)).portEnd q ∧ a.arrives p = (S.label (eC c)).arrives q ∧
          a.portPoint p = (S.label (eC c)).portPoint q) _ (hlab c) p
  refine ⟨q, ?_, hq⟩
  rw [hq.2.2] at h' hmem
  rcases hx : S.endpoint (eE i, b) with ⟨c', p'⟩ | k
  · obtain ⟨-, -, hat, -⟩ := S.attached _ _ c' p' hx
    have := S.injOn_coupon (x₁ := (c', (S.label c').portPoint p'))
      (x₂ := (eC c, (S.label (eC c)).portPoint q)) ((S.label c').portPoint_mem p') hmem
      (hat.symm.trans h')
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    dsimp only at h1
    subst h1
    rw [(S.label (eC c)).portPoint_injective h2]
  · exact absurd ⟨_, hmem, h'.symm⟩ (S.end_notMem_coupon _ _ _ hx (eC c))

include hlab he hc in
/-- An end of the pieces of a graph is attached exactly when it is not free. -/
lemma not_isAttached_iff (i : Fin P.numEdges) (b : Fin 2) :
    ¬P.IsAttached (i, b) ↔ ∃ k, S.endpoint (eE i, b) = Sum.inr k := by
  constructor
  · intro h
    rcases hx : S.endpoint (eE i, b) with ⟨c', p'⟩ | k
    · refine absurd ?_ h
      obtain ⟨c, rfl⟩ := eC.surjective c'
      obtain ⟨-, -, hat, -⟩ := S.attached _ _ _ p' hx
      obtain ⟨p, hp⟩ :=
        (by rintro a rfl; exact ⟨p', rfl⟩ : ∀ a, S.label (eC c) = a →
          ∃ p : a.Port, a.portPoint p = (S.label (eC c)).portPoint p') _ (hlab c)
      exact ⟨⟨c, p⟩, (congrArg Bundle.TotalSpace.proj (he i _ (arcEnd_mem_Icc b))).symm.trans
        (hat.trans ((congrArg _ hp.symm).trans (hc c _ ((P.label c).portPoint_mem p))))⟩
    · exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩ ⟨⟨c, p⟩, h⟩
    obtain ⟨q, hq, -⟩ := S.exists_port_of_endPoint_eq eE eC hlab he hc h
    simp [hk] at hq

include hlab hl he hc in
/-- The pieces of a ribbon graph are valid, whatever their numbering. -/
lemma isValid_pieces (hlc : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (P.coupon c))
    (hκ : ∀ i, S.edgeColour (eE i) = P.edgeColour i) : P.IsValid := by
  have hproj : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (S.edge (eE i) t).proj = (P.edge i t).proj :=
    fun i t ht => congrArg Bundle.TotalSpace.proj (he i t ht)
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ) I (fun u => (S.edge (eE i) u).proj) (Icc 0 1) t (1 : ℝ) : E) =
        mfderivWithin 𝓘(ℝ) I (fun u => (P.edge i u).proj) (Icc 0 1) t (1 : ℝ) := fun i t ht => by
    have h := mfderivWithin_congr (I := 𝓘(ℝ)) (I' := I) (hproj i) (hproj i t ht)
    exact DFunLike.congr_fun h (1 : ℝ)
  have hdc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ w,
      (differential 𝓘(ℝ, ℝ × ℝ) I (S.coupon (eC c)) p w : E) =
        differential 𝓘(ℝ, ℝ × ℝ) I (P.coupon c) p w := fun c p hp w => by
    have hu := uniqueMDiffOn_unitSquare p hp
    have h1 := mfderivWithin_eq_mfderiv hu
      ((S.smooth_coupon (eC c)).mdifferentiableAt (x := p) (by simp))
    have h2 := mfderivWithin_eq_mfderiv hu ((hlc c).mdifferentiableAt (x := p) (by simp))
    exact DFunLike.congr_fun
      (h1.symm.trans ((mfderivWithin_congr (hc c) (hc c p hp)).trans h2)) w
  have him : ∀ c, P.coupon c '' Icc (0 : ℝ × ℝ) 1 = S.coupon (eC c) '' Icc (0 : ℝ × ℝ) 1 :=
    fun c => image_congr fun p hp => (hc c p hp).symm
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (P.edge i t).proj = (S.edge (eE i) t).proj :=
    fun i t ht => (hproj i t ht).symm
  refine {
    isFramedLinkBand := ?_
    smooth_edge := fun i => (S.smooth_edge (eE i)).congr fun t ht => (he i t ht).symm
    independent_edge := fun i t ht => ?_
    smooth_coupon := hlc
    immersed_coupon := fun c p hp x y hxy => S.immersed_coupon (eC c) p hp ?_
    injOn_edge := fun x hx y hy hxy => ?_
    injOn_coupon := fun x hx y hy hxy => ?_
    loop_ne_edge := fun i j s t ht => ?_
    loop_notMem_coupon := fun i s c => ?_
    edge_notMem_coupon := fun i t ht c => ?_
    free_notMem := ?_
    port_used := ?_
    attached := ?_ }
  · have hfun : P.loop = fun i => S.loop (eL i) := funext fun i => funext fun t => (hl i t).symm
    rw [hfun]
    exact ⟨fun i => S.isFramedLinkBand.smooth _, fun i => S.isFramedLinkBand.periodic _,
      fun i j s t h => ⟨eL.injective (S.isFramedLinkBand.injective _ _ s t h).1,
        (S.isFramedLinkBand.injective _ _ s t h).2⟩,
      fun i t => S.isFramedLinkBand.independent _ t⟩
  · have := S.independent_edge (eE i) t ht
    rw [hd i t ht, he i t ht] at this
    exact this
  · exact (hdc c p hp x).trans (hxy.trans (hdc c p hp y).symm)
  · have := S.injOn_edge (x₁ := (eE x.1, x.2)) (x₂ := (eE y.1, y.2)) hx hy
      ((hcurve _ _ hx).symm.trans (hxy.trans (hcurve _ _ hy)))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Prod.ext (eE.injective h1) h2
  · have := S.injOn_coupon (x₁ := (eC x.1, x.2)) (x₂ := (eC y.1, y.2)) hx hy
      ((hc _ _ hx).trans (hxy.trans (hc _ _ hy).symm))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Prod.ext (eC.injective h1) h2
  · rw [← hl, hcurve j t ht]
    exact S.loop_ne_edge _ _ s t ht
  · rw [him, ← hl]
    exact S.loop_notMem_coupon _ s _
  · rw [him, hcurve i t (Ioo_subset_Icc_self ht)]
    exact S.edge_notMem_coupon _ t ht _
  · rintro ⟨i, b⟩ h c
    obtain ⟨k, hk⟩ := (S.not_isAttached_iff eE eC hlab he hc i b).1 h
    rw [him, RibbonPieces.endPoint, hcurve i _ (arcEnd_mem_Icc b)]
    exact S.end_notMem_coupon _ _ k hk _
  · rintro ⟨c, p'⟩
    obtain ⟨p, hp⟩ :=
      (by rintro a rfl p'; exact ⟨p', rfl⟩ : ∀ a, S.label (eC c) = a → ∀ p' : a.Port,
        ∃ p : (S.label (eC c)).Port, (S.label (eC c)).portPoint p = a.portPoint p') _ (hlab c) p'
    obtain ⟨⟨j, b⟩, hq⟩ := S.endpoint.surjective (Sum.inl ⟨eC c, p⟩)
    obtain ⟨i, rfl⟩ := eE.surjective j
    obtain ⟨-, -, hat, -⟩ := S.attached _ _ _ p hq
    refine ⟨(i, b), ?_⟩
    show (P.edge i _).proj = P.coupon c _
    rw [hcurve i _ (arcEnd_mem_Icc b), hat, hp]
    exact hc c _ ((P.label c).portPoint_mem p')
  · intro i b c p h
    obtain ⟨q, hq, h1, h2, h3⟩ := S.exists_port_of_endPoint_eq eE eC hlab he hc h
    obtain ⟨hcol, hdir, -, a, e, hsgn, hae, hv, hfr⟩ := S.attached _ _ _ q hq
    have hmem := (S.label (eC c)).portPoint_mem q
    rw [h1, h2, h3]
    refine ⟨(hκ i).symm.trans hcol, hdir, a, e, hsgn, hae, ?_, ?_⟩
    · rw [← hd i _ (arcEnd_mem_Icc b), hv, hdc c _ hmem]
    · rw [← he i _ (arcEnd_mem_Icc b), hfr, hdc c _ hmem]

end EmbeddedRibbonGraph

end Canon

end
