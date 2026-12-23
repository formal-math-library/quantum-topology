import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union

/-!
# Isotopies of images and unions of closed ribbon graphs

Graphs with the same pieces are isotopic, a family of injective immersions moves a graph by
isotopy, and an isotopy inside the range of an embedding may be carried out beside a graph outside
it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

namespace EmbeddedRibbonGraph

section Numbering

variable {α : Type*} {a b c a' b' : ℕ}

/-- Cases on the sum numbering are appended tuples. -/
lemma sumElim_symm_eq_append (g : Fin a → α) (h : Fin b → α) (i : Fin (a + b)) :
    Sum.elim g h (finSumFinEquiv.symm i) = Fin.append g h i := by
  induction i using Fin.addCases <;> simp

/-- Two cases of functions agree at two points when both functions do. -/
lemma sumElim_apply_congr {X Y : Type*} {g : Fin a → X → α} {h : Fin b → X → α}
    {g' : Fin a → Y → α} {h' : Fin b → Y → α} {x : X} {y : Y} (hg : ∀ j, g j x = g' j y)
    (hh : ∀ j, h j x = h' j y) (i : Fin (a + b)) :
    Sum.elim g h (finSumFinEquiv.symm i) x = Sum.elim g' h' (finSumFinEquiv.symm i) y := by
  rcases finSumFinEquiv.symm i with j | j
  exacts [hg j, hh j]

/-- Two cases of functions agree at two points with the appended functions when both do. -/
lemma sumElim_apply_eq_append {X Y : Type*} {g : Fin a → X → α} {h : Fin b → X → α}
    {g' : Fin a → Y → α} {h' : Fin b → Y → α} {x : X} {y : Y} (hg : ∀ j, g j x = g' j y)
    (hh : ∀ j, h j x = h' j y) (i : Fin (a + b)) :
    Sum.elim g h (finSumFinEquiv.symm i) x = Fin.append g' h' i y :=
  (sumElim_apply_congr hg hh i).trans (congrFun (sumElim_symm_eq_append g' h' i) y)

/-- Appended tuples under a sum of two renumberings. -/
lemma append_sumCongr {g : Fin a' → α} {h : Fin b' → α} {u : Fin a → α} {v : Fin b → α}
    (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') (hu : ∀ i, g (e i) = u i) (hv : ∀ i, h (f i) = v i)
    (i : Fin (a + b)) :
    Fin.append g h (finSumFinEquiv.symm.trans ((e.sumCongr f).trans finSumFinEquiv) i) =
      Fin.append u v i := by
  induction i using Fin.addCases <;> simp [hu, hv]

/-- Appended tuples in the other order. -/
lemma append_finAddFlip (g : Fin a → α) (h : Fin b → α) (i : Fin (a + b)) :
    Fin.append h g (finAddFlip i) = Fin.append g h i := by
  induction i using Fin.addCases <;> simp

/-- Appending is associative. -/
lemma append_append (g : Fin a → α) (h : Fin b → α) (k : Fin c → α) (i : Fin (a + b + c)) :
    Fin.append g (Fin.append h k) (finCongr (Nat.add_assoc a b c) i) =
      Fin.append (Fin.append g h) k i := by
  rw [Fin.append_assoc]
  rfl

/-- The associativity of appending, for cases on the sum numberings. -/
lemma sumElim_sumElim (g : Fin a → α) (h : Fin b → α) (k : Fin c → α) (i : Fin (a + b + c)) :
    Sum.elim g (fun j => Sum.elim h k (finSumFinEquiv.symm j))
        (finSumFinEquiv.symm (finCongr (Nat.add_assoc a b c) i)) =
      Sum.elim (fun j => Sum.elim g h (finSumFinEquiv.symm j)) k (finSumFinEquiv.symm i) := by
  simp only [sumElim_symm_eq_append]
  exact append_append g h k i

/-- Appending to the empty tuple. -/
lemma append_zero_add (g : Fin 0 → α) (h : Fin a → α) (i : Fin a) :
    Fin.append g h ((finCongr (Nat.zero_add a)).symm i) = h i := by
  rw [show (finCongr (Nat.zero_add a)).symm i = Fin.natAdd 0 i from Fin.ext (Nat.zero_add _).symm,
    Fin.append_right]

end Numbering

variable {S T S' T' : EmbeddedRibbonGraph κ Coupon I M}
  {l : Fin T.numLoops → ℝ → TangentBundle I M} {e : Fin T.numEdges → ℝ → TangentBundle I M}
  {c : Fin T.numCoupons → ℝ × ℝ → M} {l' : Fin T'.numLoops → ℝ → TangentBundle I M}
  {e' : Fin T'.numEdges → ℝ → TangentBundle I M} {c' : Fin T'.numCoupons → ℝ × ℝ → M}

/-- A graph has its own pieces. -/
lemma hasPieces_self (T : EmbeddedRibbonGraph κ Coupon I M) :
    T.HasPieces T T.loop T.edge T.coupon :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A graph with the pieces of a graph that has given pieces has these pieces. -/
lemma HasPieces.trans (h : S.HasPieces T l e c) (h' : S'.HasPieces S S.loop S.edge S.coupon) :
    S'.HasPieces T l e c := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  obtain ⟨fL, fE, fC, hl', he', hc', hL', hE', hC'⟩ := h'
  exact ⟨eL.trans fL, eE.trans fE, eC.trans fC, fun i => (hl' _).trans (hl i),
    fun i => (he' _).trans (he i), fun i => (hc' _).trans (hc i),
    fun i t => (hL' _ t).trans (hL i t), fun i t ht => (hE' _ t ht).trans (hE i t ht),
    fun i p hp => (hC' _ p hp).trans (hC i p hp)⟩

/-- Having given pieces depends only on their values. -/
lemma HasPieces.congr (h : S.HasPieces T l e c) {l₂ : Fin T.numLoops → ℝ → TangentBundle I M}
    {e₂ : Fin T.numEdges → ℝ → TangentBundle I M} {c₂ : Fin T.numCoupons → ℝ × ℝ → M}
    (hl₂ : ∀ i t, l i t = l₂ i t) (he₂ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, e i t = e₂ i t)
    (hc₂ : ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, c i p = c₂ i p) : S.HasPieces T l₂ e₂ c₂ := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  exact ⟨eL, eE, eC, hl, he, hc, fun i t => (hL i t).trans (hl₂ i t),
    fun i t ht => (hE i t ht).trans (he₂ i t ht), fun i p hp => (hC i p hp).trans (hc₂ i p hp)⟩

/-- Having the same pieces is symmetric. -/
lemma HasPieces.symm (h : S.HasPieces T T.loop T.edge T.coupon) :
    T.HasPieces S S.loop S.edge S.coupon := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  refine ⟨eL.symm, eE.symm, eC.symm, fun i => ?_, fun i => ?_, fun i => ?_, fun i t => ?_,
    fun i t ht => ?_, fun i p hp => ?_⟩
  · simpa using (hl (eL.symm i)).symm
  · simpa using (he (eE.symm i)).symm
  · simpa using (hc (eC.symm i)).symm
  · simpa using (hL (eL.symm i) t).symm
  · simpa using (hE (eE.symm i) t ht).symm
  · simpa using (hC (eC.symm i) p hp).symm

/-- A graph with given pieces covers what these cover. -/
lemma HasPieces.image_eq (h : S.HasPieces T l e c) :
    S.image = ((⋃ i, range fun t => (l i t).proj) ∪
      ⋃ i, (fun t => (e i t).proj) '' Icc (0 : ℝ) 1) ∪ ⋃ i, c i '' Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨eL, eE, eC, -, -, -, hL, hE, hC⟩ := h
  refine congrArg₂ (· ∪ ·) (iUnion_sum.trans (congrArg₂ (· ∪ ·) ?_ ?_)) ?_
  · refine ((eL.surjective.iUnion_comp _).symm).trans (iUnion_congr fun i => ?_)
    show (fun t => (S.loop (eL i) t).proj) '' univ = _
    simp only [image_univ, hL]
  · refine ((eE.surjective.iUnion_comp _).symm).trans (iUnion_congr fun i => ?_)
    exact image_congr fun t ht => congrArg (fun q => q.proj) (hE i t ht)
  · exact ((eC.surjective.iUnion_comp _).symm).trans
      (iUnion_congr fun i => image_congr (hC i))

/-- Graphs with the same pieces cover the same points. -/
lemma HasPieces.image_eq_image (h : S.HasPieces T T.loop T.edge T.coupon) : S.image = T.image :=
  h.image_eq.trans (hasPieces_self T).image_eq.symm

/-- The image of a graph with given pieces has their images as pieces. -/
lemma HasPieces.map (h : S.HasPieces T l e c) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) :
    (S.map hf hinj himm).HasPieces (T.map hf hinj himm) (fun i t => tangentMap I J f (l i t))
      (fun i t => tangentMap I J f (e i t)) fun i p => f (c i p) := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  exact ⟨eL, eE, eC, hl, he, hc, fun i t => congrArg (tangentMap I J f) (hL i t),
    fun i t ht => congrArg (tangentMap I J f) (hE i t ht),
    fun i p hp => congrArg f (hC i p hp)⟩

/-- A union of graphs with given pieces has all these pieces. -/
lemma HasPieces.union (h : S.HasPieces T l e c) (h' : S'.HasPieces T' l' e' c')
    (hS : Disjoint S.image S'.image) (hT : Disjoint T.image T'.image) :
    (S.union S' hS).HasPieces (T.union T' hT) (Fin.append l l')
      (fun i => Sum.elim e e' (finSumFinEquiv.symm i))
      fun i => Sum.elim c c' (finSumFinEquiv.symm i) := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  obtain ⟨fL, fE, fC, hl', he', hc', hL', hE', hC'⟩ := h'
  refine ⟨finSumFinEquiv.symm.trans ((eL.sumCongr fL).trans finSumFinEquiv),
    finSumFinEquiv.symm.trans ((eE.sumCongr fE).trans finSumFinEquiv),
    finSumFinEquiv.symm.trans ((eC.sumCongr fC).trans finSumFinEquiv),
    append_sumCongr eL fL hl hl', fun i => ?_, fun i => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_⟩
  · exact (sumElim_symm_eq_append _ _ _).trans ((append_sumCongr eE fE he he' i).trans
      (sumElim_symm_eq_append _ _ _).symm)
  · exact (sumElim_symm_eq_append _ _ _).trans ((append_sumCongr eC fC hc hc' i).trans
      (sumElim_symm_eq_append _ _ _).symm)
  · exact congrFun (append_sumCongr eL fL (fun i => funext (hL i)) (fun i => funext (hL' i)) i) t
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    show Sum.elim S.edge S'.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.map eE fE
      (finSumFinEquiv.symm (finSumFinEquiv i))))) t =
      Sum.elim e e' (finSumFinEquiv.symm (finSumFinEquiv i)) t
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with i | i
    exacts [hE i t ht, hE' i t ht]
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    show Sum.elim S.coupon S'.coupon (finSumFinEquiv.symm (finSumFinEquiv (Sum.map eC fC
      (finSumFinEquiv.symm (finSumFinEquiv i))))) p =
      Sum.elim c c' (finSumFinEquiv.symm (finSumFinEquiv i)) p
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with i | i
    exacts [hC i p hp, hC' i p hp]

/-- The union in the other order has the same pieces. -/
lemma hasPieces_union_comm (T S : EmbeddedRibbonGraph κ Coupon I M)
    (h : Disjoint T.image S.image) :
    (S.union T h.symm).HasPieces (T.union S h) (T.union S h).loop (T.union S h).edge
      (T.union S h).coupon := by
  refine ⟨finAddFlip, finAddFlip, finAddFlip,
    append_finAddFlip _ _, fun i => ?_, fun i => ?_,
    fun i t => congrFun (append_finAddFlip _ _ i) t, fun i t _ => congrFun ?_ t,
    fun i p _ => congrFun ?_ p⟩ <;>
    exact (sumElim_symm_eq_append _ _ _).trans ((append_finAddFlip _ _ i).trans
      (sumElim_symm_eq_append _ _ _).symm)

/-- The union covers what the two graphs cover. -/
lemma image_union (T S : EmbeddedRibbonGraph κ Coupon I M) (h : Disjoint T.image S.image) :
    (T.union S h).image = T.image ∪ S.image := by
  rw [(hasPieces_self _).image_eq, (hasPieces_self T).image_eq, (hasPieces_self S).image_eq]
  dsimp only [EmbeddedRibbonGraph.union]
  simp only [← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.append_left, Fin.append_right]
  ac_rfl

/-- Unions are associative up to numbering. -/
lemma hasPieces_union_assoc (A B C : EmbeddedRibbonGraph κ Coupon I M)
    (hAB : Disjoint A.image B.image) (h : Disjoint (A.union B hAB).image C.image)
    (hBC : Disjoint B.image C.image) (h' : Disjoint A.image (B.union C hBC).image) :
    (A.union (B.union C hBC) h').HasPieces ((A.union B hAB).union C h)
      ((A.union B hAB).union C h).loop ((A.union B hAB).union C h).edge
      ((A.union B hAB).union C h).coupon := by
  refine ⟨finCongr (Nat.add_assoc _ _ _), finCongr (Nat.add_assoc _ _ _),
    finCongr (Nat.add_assoc _ _ _),
    append_append _ _ _, sumElim_sumElim _ _ _, sumElim_sumElim _ _ _,
    fun i t => congrFun (append_append _ _ _ i) t,
    fun i t _ => congrFun (sumElim_sumElim _ _ _ i) t,
    fun i p _ => congrFun (sumElim_sumElim _ _ _ i) p⟩

/-- A union with a graph without pieces has the pieces of the other graph. -/
lemma hasPieces_empty_union (T : EmbeddedRibbonGraph κ Coupon I M)
    (h : Disjoint (ClosedEmbeddedRibbonGraph.empty κ Coupon I M).1.image T.image) :
    ((ClosedEmbeddedRibbonGraph.empty κ Coupon I M).1.union T h).HasPieces T T.loop T.edge
      T.coupon := by
  refine ⟨(finCongr (Nat.zero_add _)).symm, (finCongr (Nat.zero_add _)).symm,
    (finCongr (Nat.zero_add _)).symm,
    append_zero_add (ClosedEmbeddedRibbonGraph.empty κ Coupon I M).1.loopColour _,
    fun i => ?_, fun i => ?_,
    fun i t => congrFun
      (append_zero_add (ClosedEmbeddedRibbonGraph.empty κ Coupon I M).1.loop _ i) t, fun i t _ =>
          congrFun ?_ t,
    fun i p _ => congrFun ?_ p⟩ <;>
    exact (sumElim_symm_eq_append _ _ _).trans (append_zero_add _ _ i)

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

/-- The union of two closed ribbon graphs that do not meet. -/
protected def union (T S : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (h : Disjoint T.1.image S.1.image) : ClosedEmbeddedRibbonGraph κ Coupon I M :=
  ⟨T.1.union S.1 h, congrArg₂ (· + ·) T.2 S.2⟩

/-- The image of a closed graph is disjoint from a graph outside the range of the map. -/
lemma disjoint_image_map (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    {C : ClosedEmbeddedRibbonGraph κ Coupon J N} (hC : Disjoint C.1.image (range f)) :
    Disjoint (T.map hf hinj himm).1.image C.1.image := by
  rw [map, EmbeddedRibbonGraph.image_map]
  exact (hC.mono_right (image_subset_range f _)).symm

/-- Closed graphs with the same pieces are isotopic. -/
lemma IsotopyStep.of_hasPieces {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon) : IsotopyStep T T' :=
  ⟨fun i p => T.1.loop i p.2, fun i p => T.1.edge i p.2, fun c p => T.1.coupon c p.2,
    fun i => (T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun i => (T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun c => (T.1.smooth_coupon c).comp contDiff_snd.contMDiff,
    fun _ => ⟨T, EmbeddedRibbonGraph.hasPieces_self T.1⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, h⟩

/-- An isotopy inside the range of an embedding may be carried out beside a graph outside it. -/
lemma IsotopyStep.map_union {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : IsotopyStep T T') {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) (C : ClosedEmbeddedRibbonGraph κ Coupon J N)
    (hC : Disjoint C.1.image (range f)) :
    IsotopyStep ((T.map hf hinj himm).union C (T.disjoint_image_map hf hinj himm hC))
      ((T'.map hf hinj himm).union C (T'.disjoint_image_map hf hinj himm hC)) := by
  obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, h1⟩ := h
  have hC' := EmbeddedRibbonGraph.hasPieces_self C.1
  refine ⟨fun i => Sum.elim (fun i p => tangentMap I J f (loop i p)) (fun i p => C.1.loop i p.2)
      (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun i p => tangentMap I J f (edge i p)) (fun i p => C.1.edge i p.2)
      (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun i p => f (coupon i p)) (fun i p => C.1.coupon i p.2)
      (finSumFinEquiv.symm i),
    fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, ?_⟩
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [(hf.contMDiff_tangentMap (by simp)).comp (hl j),
      (C.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff]
  · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
    rcases finSumFinEquiv.symm i with j | j
    exacts [(hf.contMDiff_tangentMap (by simp)).comp_contMDiffOn (he j),
      (C.1.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2]
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [hf.comp (hc j), (C.1.smooth_coupon j).comp contDiff_snd.contMDiff]
  · obtain ⟨S, hS⟩ := hS s
    exact ⟨(S.map hf hinj himm).union C (S.disjoint_image_map hf hinj himm hC),
      ((hS.map hf hinj himm).union hC' (S.disjoint_image_map hf hinj himm hC)
        (T.disjoint_image_map hf hinj himm hC)).congr
        (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl)
          i).symm)
        (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
          i).symm)
        fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
          i).symm⟩
  · exact EmbeddedRibbonGraph.sumElim_apply_eq_append
      (fun j => by exact congrArg (tangentMap I J f) (hl0 j t)) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr
      (fun j => by exact congrArg (tangentMap I J f) (he0 j t ht)) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr
      (fun j => by exact congrArg f (hc0 j p hp)) (fun _ => by rfl) i
  · exact ((h1.map hf hinj himm).union hC' (T'.disjoint_image_map hf hinj himm hC)
      (T.disjoint_image_map hf hinj himm hC)).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr
          (fun _ => by rfl) (fun _ => by rfl) i).symm

/-- Isotopic graphs have isotopic unions with a graph outside the range of a map. -/
lemma IsIsotopic.map_union {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : IsIsotopic T T') {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) (C : ClosedEmbeddedRibbonGraph κ Coupon J N)
    (hC : Disjoint C.1.image (range f)) :
    IsIsotopic ((T.map hf hinj himm).union C (T.disjoint_image_map hf hinj himm hC))
      ((T'.map hf hinj himm).union C (T'.disjoint_image_map hf hinj himm hC)) := by
  induction h with
  | rel x y hxy => exact .rel _ _ (hxy.map_union hf hinj himm C hC)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A graph moved by a family of injective immersions that keeps it apart from a second graph has
isotopic unions with that graph. -/
lemma isotopyStep_map_family_union (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (C : ClosedEmbeddedRibbonGraph κ Coupon J N) {g : ℝ → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × M => g p.1 p.2) (hinj : ∀ s, Injective (g s))
    (himm : ∀ s x, Injective (mfderiv I J (g s) x))
    (hd : ∀ s, Disjoint (g s '' T.1.image) C.1.image) {f₀ f₁ : M → N} (h0 : g 0 = f₀)
    (h1 : g 1 = f₁) {hf₀ : ContMDiff I J ∞ f₀} {hi₀ : Injective f₀}
    {hd₀ : ∀ x, Injective (mfderiv I J f₀ x)} {hf₁ : ContMDiff I J ∞ f₁} {hi₁ : Injective f₁}
    {hd₁ : ∀ x, Injective (mfderiv I J f₁ x)}
    (e₀ : Disjoint (T.map hf₀ hi₀ hd₀).1.image C.1.image)
    (e₁ : Disjoint (T.map hf₁ hi₁ hd₁).1.image C.1.image) :
    IsotopyStep ((T.map hf₀ hi₀ hd₀).union C e₀) ((T.map hf₁ hi₁ hd₁).union C e₁) := by
  subst h0 h1
  have hsm : ∀ s, ContMDiff I J ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hF := contMDiff_tangentMap_family hg
  have hC' := EmbeddedRibbonGraph.hasPieces_self C.1
  have hT : ∀ s, (T.1.map (hsm s) (hinj s) (himm s)).HasPieces (T.map hf₀ hi₀ hd₀).1
      (fun i t => tangentMap I J (g s) (T.1.loop i t))
      (fun i t => tangentMap I J (g s) (T.1.edge i t)) fun i p => g s (T.1.coupon i p) := fun s =>
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨fun i => Sum.elim (fun i p => tangentMap I J (g p.1) (T.1.loop i p.2))
      (fun i p => C.1.loop i p.2) (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun i p => tangentMap I J (g p.1) (T.1.edge i p.2))
      (fun i p => C.1.edge i p.2) (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun i p => g p.1 (T.1.coupon i p.2)) (fun i p => C.1.coupon i p.2)
      (finSumFinEquiv.symm i),
    fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, ?_⟩
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff)),
      (C.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff]
  · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
    rcases finSumFinEquiv.symm i with j | j
    exacts [hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.1.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2)),
      (C.1.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2]
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [hg.comp (contDiff_fst.contMDiff.prodMk
      ((T.1.smooth_coupon j).comp contDiff_snd.contMDiff)),
      (C.1.smooth_coupon j).comp contDiff_snd.contMDiff]
  · have hs : Disjoint (T.map (hsm s) (hinj s) (himm s)).1.image C.1.image := by
      rw [map, EmbeddedRibbonGraph.image_map]
      exact hd s
    exact ⟨(T.map (hsm s) (hinj s) (himm s)).union C hs,
      ((hT s).union hC' hs e₀).congr
        (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
          (fun _ => by rfl) i).symm)
        (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
          i).symm)
        fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
          i).symm⟩
  · exact EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl) i
  · exact ((hT 1).union hC' e₁ e₀).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
        (fun _ => by rfl) i).symm)
      (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm

/-- An embedding sends isotopic graphs to isotopic graphs. -/
lemma IsIsotopic.map {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M} (h : IsIsotopic T T')
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    IsIsotopic (T.map hf hinj himm) (T'.map hf hinj himm) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, h1⟩ := hxy
    exact .rel _ _ ⟨fun i p => tangentMap I J f (loop i p),
      fun i p => tangentMap I J f (edge i p), fun i p => f (coupon i p),
      fun i => (hf.contMDiff_tangentMap (by simp)).comp (hl i),
      fun i => (hf.contMDiff_tangentMap (by simp)).comp_contMDiffOn (he i),
      fun i => hf.comp (hc i),
      fun s => (hS s).elim fun S hS => ⟨S.map hf hinj himm, hS.map hf hinj himm⟩,
      fun i t => congrArg (tangentMap I J f) (hl0 i t),
      fun i t ht => congrArg (tangentMap I J f) (he0 i t ht),
      fun i p hp => congrArg f (hc0 i p hp), h1.map hf hinj himm⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end ClosedEmbeddedRibbonGraph

end Canon

end
