import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Numbering
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar

/-!
# Families of ribbon diagrams

A family of pieces that form a diagram at every time has at every time a member with the numbering
of the family. A step of isotopy is such a family, and it can be run backwards.

## Main definitions

* `Canon.SkeinDiagram.IsDiagramFamily`, `Canon.SkeinDiagram.IsDiagramFamily.member`.

## Main results

* `Canon.SkeinDiagram.IsotopyStep.symm`: the reversed step of isotopy.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

/-- Smooth families of circles, arcs and squares, one for each piece of `T`, that form a diagram
at every time. -/
structure IsDiagramFamily (T : SkeinDiagram X Y)
    (loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ) : Prop where
  smooth_loop : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (loop i)
  smooth_edge : ∀ i,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (edge i) (univ ×ˢ Icc (0 : ℝ) 1)
  smooth_coupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (I.prod 𝓘(ℝ)) ∞ (coupon c)
  exists_diagram : ∀ s, ∃ U : SkeinDiagram X Y,
    U.graph.HasPieces T.graph (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
      fun c p => coupon c (s, p)

namespace IsDiagramFamily

variable {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ}
  (hf : IsDiagramFamily T loop edge coupon)

/-- The pieces of a family at a time. -/
abbrev pieces (T : SkeinDiagram X Y)
    (loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ) (s : ℝ) :
    RibbonPieces V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
  ⟨T.graph.numLoops, T.graph.numEdges, T.graph.numCoupons, fun i t => loop i (s, t),
    fun i t => edge i (s, t), fun c p => coupon c (s, p), T.graph.loopColour, T.graph.edgeColour,
    T.graph.label⟩

include hf

omit [FiniteDimensional ℝ E] in
/-- At every time the pieces are valid. -/
lemma isValid (s : ℝ) : (pieces T loop edge coupon s).IsValid := by
  obtain ⟨U, eL, eE, eC, -, he, hc, hL, hE, hC⟩ := hf.exists_diagram s
  exact U.graph.isValid_pieces eL eE eC hc hL hE hC
    (fun c => (hf.smooth_coupon c).comp (contDiff_prodMk_right s).contMDiff) he

omit [FiniteDimensional ℝ E] in
/-- The diagram at a time has the pieces of that time. -/
lemma exists_same_picture (s : ℝ) : ∃ U : SkeinDiagram X Y,
    U.picture = RibbonPicture.ofGraph (hf.isValid s).toGraph ∧
      ∀ i b e, (hf.isValid s).toGraph.endpoint (i, b) = Sum.inr e →
        (edge i (s, ((b : ℕ) : ℝ))).proj.2 = 0 ∨ (edge i (s, ((b : ℕ) : ℝ))).proj.2 = 1 := by
  obtain ⟨U, hU⟩ := hf.exists_diagram s
  refine ⟨U, EmbeddedRibbonGraph.HasPieces.ofGraph_eq (T := (hf.isValid s).toGraph) hU,
    fun i b e h => ?_⟩
  obtain ⟨eL, eE, eC, -, -, hc, -, hE, hC⟩ := hU
  obtain ⟨k, hk⟩ := (U.graph.not_isAttached_iff (P := pieces T loop edge coupon s) eE eC hc hE hC
    i b).1 ((hf.isValid s).not_isAttached h)
  have hfree := U.free_end _ _ _ hk
  rwa [hE i _ (arcEnd_mem_Icc b)] at hfree

/-- The diagram at a time, numbered as the family. -/
def member (s : ℝ) : SkeinDiagram X Y where
  graph := (hf.isValid s).toGraph
  free_end i b e h := (hf.exists_same_picture s).choose_spec.2 i b e h
  collar := (hf.exists_same_picture s).choose_spec.1 ▸ (hf.exists_same_picture s).choose.collar

omit [FiniteDimensional ℝ E] in
/-- The member has the pieces of its time. -/
lemma hasPieces_member (s : ℝ) :
    (hf.member s).graph.HasPieces T.graph (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
      fun c p => coupon c (s, p) :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A diagram with the pieces of a time has the picture of the member. -/
lemma picture_eq {U : SkeinDiagram X Y} {s : ℝ}
    (h : U.graph.HasPieces T.graph (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
      fun c p => coupon c (s, p)) : U.picture = (hf.member s).picture :=
  EmbeddedRibbonGraph.HasPieces.ofGraph_eq (T := (hf.member s).graph) h

omit [FiniteDimensional ℝ E] in
/-- A family that begins with `T` has the picture of `T` at first. -/
lemma picture_member_zero (hl : ∀ i t, loop i (0, t) = T.graph.loop i t)
    (he : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i (0, t) = T.graph.edge i t)
    (hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon c (0, p) = T.graph.coupon c p) :
    (hf.member 0).picture = T.picture :=
  EmbeddedRibbonGraph.HasPieces.ofGraph_eq ((hf.hasPieces_member 0).congr hl he hc)

end IsDiagramFamily

omit [FiniteDimensional ℝ E] in
/-- A step of isotopy is given by a family. -/
lemma IsotopyStep.exists_family {T T' : SkeinDiagram X Y} (h : T.IsotopyStep T') :
    ∃ loop edge coupon, IsDiagramFamily T loop edge coupon ∧
      (∀ i t, loop i (0, t) = T.graph.loop i t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i (0, t) = T.graph.edge i t) ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon c (0, p) = T.graph.coupon c p) ∧
      T'.graph.HasPieces T.graph (fun i t => loop i (1, t)) (fun i t => edge i (1, t))
        fun c p => coupon c (1, p) := by
  obtain ⟨l, e, c, h1, h2, h3, h4, h5⟩ := h
  exact ⟨l, e, c, ⟨h1, h2, h3, h4⟩, h5⟩

omit [FiniteDimensional ℝ E] in
/-- A step of isotopy can be run backwards. -/
theorem IsotopyStep.symm {T T' : SkeinDiagram X Y} (h : T.IsotopyStep T') :
    T'.IsotopyStep T := by
  obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, eL, eE, eC, kL, kE, kC, hL, hE, hC⟩ :=
    h
  have hflip : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ContDiff ℝ ∞ fun p : ℝ × F => (1 - p.1, p.2) := fun {F} _ _ =>
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun i p => loop (eL.symm i) (1 - p.1, p.2), fun i p => edge (eE.symm i) (1 - p.1, p.2),
    fun c p => coupon (eC.symm c) (1 - p.1, p.2), fun i => (hl _).comp hflip.contMDiff,
    fun i => (he _).comp hflip.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
    fun c => (hc _).comp hflip.contMDiff, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun c p hp => ?_, eL.symm, eE.symm, eC.symm, fun i => ?_, fun i => ?_, fun c => ?_,
    fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_⟩
  · obtain ⟨U, fL, fE, fC, l₁, e₁, c₁, l₂, e₂, c₂⟩ := hS (1 - s)
    exact ⟨U, eL.symm.trans fL, eE.symm.trans fE, eC.symm.trans fC,
      fun i => (l₁ _).trans (by simpa using (kL (eL.symm i)).symm),
      fun i => (e₁ _).trans (by simpa using (kE (eE.symm i)).symm),
      fun c => (c₁ _).trans (by simpa using (kC (eC.symm c)).symm),
      fun i t => l₂ _ t, fun i t ht => e₂ _ t ht, fun c p hp => c₂ _ p hp⟩
  · show loop (eL.symm i) (1 - 0, t) = _
    simpa using (hL (eL.symm i) t).symm
  · show edge (eE.symm i) (1 - 0, t) = _
    simpa using (hE (eE.symm i) t ht).symm
  · show coupon (eC.symm c) (1 - 0, p) = _
    simpa using (hC (eC.symm c) p hp).symm
  · simpa using (kL (eL.symm i)).symm
  · simpa using (kE (eE.symm i)).symm
  · simpa using (kC (eC.symm c)).symm
  · show T.graph.loop _ t = loop (eL.symm i) (1 - 1, t)
    rw [sub_self]
    exact (hl0 _ t).symm
  · show T.graph.edge _ t = edge (eE.symm i) (1 - 1, t)
    rw [sub_self]
    exact (he0 _ t ht).symm
  · show T.graph.coupon _ p = coupon (eC.symm c) (1 - 1, p)
    rw [sub_self]
    exact (hc0 _ p hp).symm

end Canon.SkeinDiagram

end
