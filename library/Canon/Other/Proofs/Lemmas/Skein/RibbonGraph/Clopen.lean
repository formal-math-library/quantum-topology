import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# The parts of a closed ribbon graph in clopen sets

The strands and the coupons of a ribbon graph are connected, and in a closed graph every end of an
arc lies on a coupon. So a closed graph is, up to numbering, the union of its parts in a clopen set
and in the complement, and these are closed graphs.

## Main statements

* `ClosedEmbeddedRibbonGraph.exists_hasPieces_union`: splitting at a clopen set.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

/-- An enumeration of those numbers below `n` with a property and one of the others enumerate
all. -/
private lemma exists_enum {n a b : ℕ} {p : Fin n → Prop} (f : Fin a ≃ {i // p i})
    (f' : Fin b ≃ {i // ¬p i}) :
    ∃ e : Fin n ≃ Fin a ⊕ Fin b, ∀ i, Sum.elim (fun x => (f x).1) (fun y => (f' y).1) (e i) = i :=
        by
  classical
  refine ⟨((f.sumCongr f').trans (Equiv.sumCompl p)).symm, fun i => ?_⟩
  obtain ⟨x, rfl⟩ := ((f.sumCongr f').trans (Equiv.sumCompl p)).surjective i
  rw [Equiv.symm_apply_apply]
  rcases x with x | y <;> rfl

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M) {U : Set M}

/-- A closed strand that starts in a clopen set stays in it. -/
lemma loop_proj_mem_iff (hU : IsClopen U) (i : Fin T.numLoops) (t : ℝ) :
    (T.loop i t).proj ∈ U ↔ (T.loop i 0).proj ∈ U := by
  have h : IsPreconnected (range fun s => (T.loop i s).proj) :=
    isPreconnected_range (T.isFramedLinkBand.contMDiff_proj i).continuous
  constructor <;> intro hm <;>
    exact h.subset_isClopen hU ⟨_, ⟨_, rfl⟩, hm⟩ ⟨_, rfl⟩

/-- An arc that starts in a clopen set stays in it. -/
lemma edge_proj_mem_iff (hU : IsClopen U) (i : Fin T.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.edge i t).proj ∈ U ↔ (T.edge i 0).proj ∈ U := by
  have h : IsPreconnected ((fun s => (T.edge i s).proj) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (T.contMDiffOn_curve (.inr i)).continuousOn
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact ⟨fun hm => h.subset_isClopen hU ⟨_, ⟨t, ht, rfl⟩, hm⟩ ⟨0, h₀, rfl⟩,
    fun hm => h.subset_isClopen hU ⟨_, ⟨0, h₀, rfl⟩, hm⟩ ⟨t, ht, rfl⟩⟩

/-- A coupon that has its corner in a clopen set lies in it. -/
lemma coupon_apply_mem_iff (hU : IsClopen U) (c : Fin T.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : T.coupon c p ∈ U ↔ T.coupon c 0 ∈ U := by
  have h : IsPreconnected (T.coupon c '' Icc (0 : ℝ × ℝ) 1) :=
    (Icc_prod_eq (0 : ℝ × ℝ) 1 ▸
      isPreconnected_Icc.prod isPreconnected_Icc).image _
          (T.smooth_coupon c).continuous.continuousOn
  have h₀ : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact ⟨fun hm => h.subset_isClopen hU ⟨_, ⟨p, hp, rfl⟩, hm⟩ ⟨0, h₀, rfl⟩,
    fun hm => h.subset_isClopen hU ⟨_, ⟨0, h₀, rfl⟩, hm⟩ ⟨p, hp, rfl⟩⟩

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

variable (L : ClosedEmbeddedRibbonGraph κ Coupon I M) {U : Set M}

/-- The pieces of a closed graph in a clopen set form a closed graph. -/
lemma exists_part (hU : IsClopen U) :
    ∃ (P : ClosedEmbeddedRibbonGraph κ Coupon I M)
      (fL : Fin P.1.numLoops ≃ {i // (L.1.loop i 0).proj ∈ U})
      (fE : Fin P.1.numEdges ≃ {i // (L.1.edge i 0).proj ∈ U})
      (fC : Fin P.1.numCoupons ≃ {c // L.1.coupon c 0 ∈ U}),
      P.1.image ⊆ U ∧ (∀ i, P.1.loop i = L.1.loop (fL i)) ∧ (∀ i, P.1.edge i = L.1.edge (fE i)) ∧
        (∀ c, P.1.coupon c = L.1.coupon (fC c)) ∧
        (∀ i, P.1.loopColour i = L.1.loopColour (fL i)) ∧
        (∀ i, P.1.edgeColour i = L.1.edgeColour (fE i)) ∧
        ∀ c, P.1.label c = L.1.label (fC c) := by
  set fL := (Finite.equivFin {i // (L.1.loop i 0).proj ∈ U}).symm
  set fE := (Finite.equivFin {i // (L.1.edge i 0).proj ∈ U}).symm
  set fC := (Finite.equivFin {c // L.1.coupon c 0 ∈ U}).symm
  let P₀ : RibbonPieces κ Coupon I M :=
    { numLoops := L.1.numLoops, numEdges := L.1.numEdges, numCoupons := L.1.numCoupons
      loop := L.1.loop, edge := L.1.edge, coupon := L.1.coupon
      loopColour := L.1.loopColour, edgeColour := L.1.edgeColour, label := L.1.label }
  have h₀ : P₀.IsValid := L.1.isValid_pieces (P := P₀) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    L.1.smooth_coupon fun _ => rfl
  let P : RibbonPieces κ Coupon I M :=
    { numLoops := _, numEdges := _, numCoupons := _
      loop := fun i => L.1.loop (fL i), edge := fun i => L.1.edge (fE i)
      coupon := fun c => L.1.coupon (fC c)
      loopColour := fun i => L.1.loopColour (fL i), edgeColour := fun i => L.1.edgeColour (fE i)
      label := fun c => L.1.label (fC c) }
  have hinjE : Injective fun i => (fE i).1 := Subtype.val_injective.comp fE.injective
  have hinjC : Injective fun c => (fC c).1 := Subtype.val_injective.comp fC.injective
  have hatt : ∀ q, P.IsAttached q := fun q => by
    obtain ⟨⟨c, p⟩, hx⟩ := L.1.exists_endpoint_eq_inl L.2 ((fE q.1).1, q.2)
    obtain ⟨-, -, hat, -⟩ := L.1.attached _ _ c p hx
    have hc : L.1.coupon c 0 ∈ U := by
      rw [← L.1.coupon_apply_mem_iff hU c ((L.1.label c).portPoint_mem p), ← hat,
        L.1.edge_proj_mem_iff hU _ (arcEnd_mem_Icc q.2)]
      exact (fE q.1).2
    obtain ⟨c', hc'⟩ := fC.surjective ⟨c, hc⟩
    obtain rfl : (fC c').1 = c := congrArg Subtype.val hc'
    exact ⟨⟨c', p⟩, hat⟩
  have hP : P.IsValid :=
    { isFramedLinkBand := ⟨fun i => L.1.isFramedLinkBand.smooth _,
        fun i => L.1.isFramedLinkBand.periodic _,
        fun i j s t h => ⟨(Subtype.val_injective.comp fL.injective)
          (L.1.isFramedLinkBand.injective _ _ s t h).1,
          (L.1.isFramedLinkBand.injective _ _ s t h).2⟩,
        fun i t => L.1.isFramedLinkBand.independent _ t⟩
      smooth_edge := fun i => L.1.smooth_edge _
      independent_edge := fun i => L.1.independent_edge _
      smooth_coupon := fun c => L.1.smooth_coupon _
      immersed_coupon := fun c => L.1.immersed_coupon _
      injOn_edge := fun x hx y hy h => by
        have := L.1.injOn_edge (x₁ := ((fE x.1).1, x.2)) (x₂ := ((fE y.1).1, y.2)) hx hy h
        exact Prod.ext (hinjE (congrArg Prod.fst this)) (congrArg Prod.snd this : _)
      injOn_coupon := fun x hx y hy h => by
        have := L.1.injOn_coupon (x₁ := ((fC x.1).1, x.2)) (x₂ := ((fC y.1).1, y.2)) hx hy h
        exact Prod.ext (hinjC (congrArg Prod.fst this)) (congrArg Prod.snd this : _)
      loop_ne_edge := fun i j => L.1.loop_ne_edge _ _
      loop_notMem_coupon := fun i s c => L.1.loop_notMem_coupon _ s _
      edge_notMem_coupon := fun i t ht c => L.1.edge_notMem_coupon _ t ht _
      free_notMem := fun q h => absurd (hatt q) h
      port_used := fun ⟨c, p⟩ => by
        obtain ⟨⟨i, b⟩, hq⟩ := h₀.port_used ⟨(fC c).1, p⟩
        have hi : (L.1.edge i 0).proj ∈ U := by
          rw [← L.1.edge_proj_mem_iff hU i (arcEnd_mem_Icc b)]
          show P₀.endPoint (i, b) ∈ U
          rw [hq]
          exact (L.1.coupon_apply_mem_iff hU _ ((L.1.label _).portPoint_mem p)).2 (fC c).2
        obtain ⟨i', hi'⟩ := fE.surjective ⟨i, hi⟩
        obtain rfl : (fE i').1 = i := congrArg Subtype.val hi'
        exact ⟨(i', b), hq⟩
      attached := fun i b c p h => h₀.attached _ b _ p h }
  refine ⟨hP.toClosed hatt, fL, fE, fC, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rintro _ (h | h)
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
    rcases e with i | i
    exacts [(L.1.loop_proj_mem_iff hU _ t).2 (fL i).2, (L.1.edge_proj_mem_iff hU _ ht).2 (fE i).2]
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
    exact (L.1.coupon_apply_mem_iff hU _ hp).2 (fC c).2

/-- A closed graph has the pieces of the union of a closed graph in a clopen set and one outside
it. -/
theorem exists_hasPieces_union (hU : IsClopen U) :
    ∃ (P Q : ClosedEmbeddedRibbonGraph κ Coupon I M) (h : Disjoint P.1.image Q.1.image),
      P.1.image ⊆ U ∧ Q.1.image ⊆ Uᶜ ∧
        (P.union Q h).1.HasPieces L.1 L.1.loop L.1.edge L.1.coupon := by
  obtain ⟨P, fL, fE, fC, hPU, hl, he, hc, hlc, hec, hcl⟩ := L.exists_part hU
  obtain ⟨Q, gL, gE, gC, hQU, hl', he', hc', hlc', hec', hcl'⟩ := L.exists_part hU.compl
  obtain ⟨eL, heL⟩ := exists_enum fL gL
  obtain ⟨eE, heE⟩ := exists_enum fE gE
  obtain ⟨eC, heC⟩ := exists_enum fC gC
  refine ⟨P, Q, disjoint_compl_right.mono hPU hQU, hPU, hQU, eL.trans finSumFinEquiv,
    eE.trans finSumFinEquiv, eC.trans finSumFinEquiv, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · show Fin.append P.1.loopColour Q.1.loopColour (finSumFinEquiv (eL i)) = _
    conv_rhs => rw [← heL i]
    rcases eL i with x | x <;> simp [hlc, hlc']
  · show Sum.elim P.1.edgeColour Q.1.edgeColour (finSumFinEquiv.symm (finSumFinEquiv (eE i))) = _
    conv_rhs => rw [← heE i]
    rcases eE i with x | x <;> simp [hec, hec']
  · show Sum.elim P.1.label Q.1.label (finSumFinEquiv.symm (finSumFinEquiv (eC i))) = _
    conv_rhs => rw [← heC i]
    rcases eC i with x | x <;> simp [hcl, hcl']
  · show Fin.append P.1.loop Q.1.loop (finSumFinEquiv (eL i)) t = _
    conv_rhs => rw [← heL i]
    rcases eL i with x | x <;> simp [hl, hl']
  · show Sum.elim P.1.edge Q.1.edge (finSumFinEquiv.symm (finSumFinEquiv (eE i))) t = _
    conv_rhs => rw [← heE i]
    rcases eE i with x | x <;> simp [he, he']
  · show Sum.elim P.1.coupon Q.1.coupon (finSumFinEquiv.symm (finSumFinEquiv (eC i))) p = _
    conv_rhs => rw [← heC i]
    rcases eC i with x | x <;> simp [hc, hc']

end ClosedEmbeddedRibbonGraph

end Canon

end
