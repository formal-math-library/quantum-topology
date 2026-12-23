import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Family
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Join
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureIsotopy

/-!
# Smooth families of pictures of ribbon diagrams

Diagrams with one picture are isotopic, so an isotopy is given by the pictures it runs through: a
family of pictures is smooth when a smooth family of diagrams has them. Constant families, images
of one diagram under a smooth family of maps and images of a smooth family under one map are
smooth, and two smooth families that never meet form one.

## Main definitions

* `Canon.SkeinDiagram.IsPictureFamily`: a smooth family of diagrams has the given pictures.

## Main results

* `Canon.SkeinDiagram.IsPictureFamily.isIsotopic`: the diagrams at times `0` and `1` are isotopic.
* `Canon.SkeinDiagram.IsPictureFamily.union`: two families that never meet form one.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Y' Z W : SkeinObject V I S}

/-- A smooth family of diagrams from `X` to `Y` has at each time `s` the picture `P s`. -/
def IsPictureFamily (X Y : SkeinObject V I S)
    (P : ℝ → RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)) : Prop :=
  ∃ (T : SkeinDiagram X Y)
    (loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ),
    IsDiagramFamily T loop edge coupon ∧ ∀ s (U : SkeinDiagram X Y),
      U.graph.HasPieces T.graph (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
        (fun c p => coupon c (s, p)) → U.picture = P s

omit [FiniteDimensional ℝ E] in
/-- A constant family is smooth. -/
lemma isPictureFamily_const (T : SkeinDiagram X Y) : IsPictureFamily X Y fun _ => T.picture :=
  ⟨T, fun i p => T.graph.loop i p.2, fun i p => T.graph.edge i p.2,
    fun c p => T.graph.coupon c p.2,
    ⟨fun i => (T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
      fun i => (T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
      fun c => (T.graph.smooth_coupon c).comp contDiff_snd.contMDiff,
      fun _ => ⟨T, EmbeddedRibbonGraph.hasPieces_self _⟩⟩,
    fun _ _ h => EmbeddedRibbonGraph.HasPieces.ofGraph_eq h⟩

omit [FiniteDimensional ℝ E] in
/-- The images of a diagram under a smooth family of maps form a smooth family. -/
lemma isPictureFamily_map (T : SkeinDiagram X Y) {g : ℝ → S × ℝ → S × ℝ}
    (hg : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (S × ℝ) => g p.1 p.2)
    (hinj : ∀ s, Injective (g s))
    (himm : ∀ s x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (g s) x))
    (hh : ∀ s x, (g s x).2 = x.2) (he : ∀ s, SkeinObject.MapsEnds (g s) X Y X' Y') :
    IsPictureFamily X' Y' fun s => T.picture.map (g s) := by
  have hsm : ∀ s, ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hF := contMDiff_tangentMap_family hg
  refine ⟨T.mapTo (hsm 0) (hinj 0) (himm 0) (hh 0) (he 0),
    fun i p => tangentMap _ _ (g p.1) (T.graph.loop i p.2),
    fun i p => tangentMap _ _ (g p.1) (T.graph.edge i p.2),
    fun c p => g p.1 (T.graph.coupon c p.2), ⟨fun i => ?_, fun i => ?_, fun c => ?_,
    fun s => ⟨T.mapTo (hsm s) (hinj s) (himm s) (hh s) (he s), Equiv.refl _, Equiv.refl _,
      Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩⟩, fun s U hU => ?_⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
  · exact hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · exact hg.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.smooth_coupon c).comp contDiff_snd.contMDiff))
  · exact (EmbeddedRibbonGraph.HasPieces.ofGraph_eq
      (T := (T.mapTo (hsm s) (hinj s) (himm s) (hh s) (he s)).graph) hU).trans
      (T.graph.ofGraph_map (hsm s) (hinj s) (himm s))

omit [FiniteDimensional ℝ E] in
/-- A step of isotopy gives a smooth family from the picture of the first diagram to that of the
second. -/
lemma IsotopyStep.exists_isPictureFamily {T T' : SkeinDiagram X Y} (h : T.IsotopyStep T') :
    ∃ P, IsPictureFamily X Y P ∧ P 0 = T.picture ∧ P 1 = T'.picture := by
  obtain ⟨loop, edge, coupon, hf, hl, he, hc, h1⟩ := h.exists_family
  exact ⟨fun s => (hf.member s).picture,
    ⟨T, loop, edge, coupon, hf, fun s U hU => hf.picture_eq hU⟩,
    hf.picture_member_zero hl he hc, (hf.picture_eq h1).symm⟩

namespace IsPictureFamily

variable {P Q : ℝ → RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] in
/-- The family has a diagram at every time. -/
lemma exists_diagram (h : IsPictureFamily X Y P) (s : ℝ) :
    ∃ U : SkeinDiagram X Y, U.picture = P s := by
  obtain ⟨T, loop, edge, coupon, hf, hP⟩ := h
  obtain ⟨U, hU⟩ := hf.exists_diagram s
  exact ⟨U, hP s U hU⟩

omit [FiniteDimensional ℝ E] in
/-- A smooth change of time. -/
lemma reparam (h : IsPictureFamily X Y P) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsPictureFamily X Y fun s => P (θ s) := by
  obtain ⟨T, loop, edge, coupon, hf, hP⟩ := h
  have hr : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ContDiff ℝ ∞ fun p : ℝ × F => (θ p.1, p.2) := fun {F} _ _ =>
    (hθ.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨T, fun i p => loop i (θ p.1, p.2), fun i p => edge i (θ p.1, p.2),
    fun c p => coupon c (θ p.1, p.2),
    ⟨fun i => (hf.smooth_loop i).comp hr.contMDiff,
      fun i => (hf.smooth_edge i).comp hr.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
      fun c => (hf.smooth_coupon c).comp hr.contMDiff, fun s => hf.exists_diagram (θ s)⟩,
    fun s U hU => hP (θ s) U hU⟩

omit [FiniteDimensional ℝ E] in
/-- The images of a family under one map form a smooth family. -/
lemma map (h : IsPictureFamily X Y P) {g : S × ℝ → S × ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x))
    (hh : ∀ x, (g x).2 = x.2) (he : SkeinObject.MapsEnds g X Y X' Y') :
    IsPictureFamily X' Y' fun s => (P s).map g := by
  obtain ⟨T, loop, edge, coupon, hf, hP⟩ := h
  have hT := hg.contMDiff_tangentMap (m := ∞) (by simp)
  have hmem : ∀ s, ((hf.member s).mapTo hg hinj himm hh he).graph.HasPieces
      (T.mapTo hg hinj himm hh he).graph
      (fun i t => tangentMap _ _ g (loop i (s, t))) (fun i t => tangentMap _ _ g (edge i (s, t)))
      fun c p => g (coupon c (s, p)) := fun s => (hf.hasPieces_member s).map hg hinj himm
  have hfam : IsDiagramFamily (T.mapTo hg hinj himm hh he)
      (fun i p => tangentMap _ _ g (loop i p)) (fun i p => tangentMap _ _ g (edge i p))
      (fun c p => g (coupon c p)) :=
    ⟨fun i => hT.comp (hf.smooth_loop i), fun i => hT.comp_contMDiffOn (hf.smooth_edge i),
      fun c => hg.comp (hf.smooth_coupon c), fun s => ⟨_, hmem s⟩⟩
  refine ⟨T.mapTo hg hinj himm hh he, _, _, _, hfam, fun s U hU => ?_⟩
  show U.picture = (P s).map g
  rw [hfam.picture_eq hU, ← hfam.picture_eq (hmem s), ← hP s _ (hf.hasPieces_member s)]
  exact (hf.member s).graph.ofGraph_map hg hinj himm

omit [FiniteDimensional ℝ E] in
/-- The diagrams at the times `0` and `1` are isotopic. -/
theorem isIsotopic [T2Space S] (h : IsPictureFamily X Y P) {U U' : SkeinDiagram X Y}
    (hU : U.picture = P 0) (hU' : U'.picture = P 1) : U.IsIsotopic U' := by
  obtain ⟨T, loop, edge, coupon, hf, hP⟩ := h
  have hm : ∀ s, (hf.member s).picture = P s := fun s => hP s _ (hf.hasPieces_member s)
  refine .trans _ (hf.member 0) _ (isIsotopic_of_picture_eq (hU.trans (hm 0).symm))
    (.trans _ (hf.member 1) _ ?_ (isIsotopic_of_picture_eq ((hm 1).trans hU'.symm)))
  exact .rel _ _ ⟨fun i p => loop i p, fun i p => edge i p, fun c p => coupon c p,
    hf.smooth_loop, hf.smooth_edge, hf.smooth_coupon,
    fun s => ⟨hf.member s, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Two families that never meet form one between the joined objects. -/
theorem union (h : IsPictureFamily X Y P) (h' : IsPictureFamily X' Y' Q) (hZ : Z.IsJoin X X')
    (hW : W.IsJoin Y Y') (hd : ∀ s, Disjoint (P s).points (Q s).points) :
    IsPictureFamily Z W fun s => (P s).union (Q s) := by
  obtain ⟨T, l, e, c, hf, hP⟩ := h
  obtain ⟨T', l', e', c', hf', hQ⟩ := h'
  have hd' : ∀ s, Disjoint (hf.member s).graph.image (hf'.member s).graph.image := fun s => by
    rw [← RibbonPicture.points_ofGraph, ← RibbonPicture.points_ofGraph]
    show Disjoint (hf.member s).picture.points (hf'.member s).picture.points
    rw [hP s _ (hf.hasPieces_member s), hQ s _ (hf'.hasPieces_member s)]
    exact hd s
  refine ⟨(hf.member 0).join (hf'.member 0) hZ hW (hd' 0),
    fun i => Sum.elim l l' (finSumFinEquiv.symm i), fun i => Sum.elim e e' (finSumFinEquiv.symm i),
    fun i => Sum.elim c c' (finSumFinEquiv.symm i), ?_⟩
  have hmem : ∀ s, ((hf.member s).join (hf'.member s) hZ hW (hd' s)).graph.HasPieces
      ((hf.member 0).join (hf'.member 0) hZ hW (hd' 0)).graph
      (fun i t => Sum.elim l l' (finSumFinEquiv.symm i) (s, t))
      (fun i t => Sum.elim e e' (finSumFinEquiv.symm i) (s, t))
      fun i p => Sum.elim c c' (finSumFinEquiv.symm i) (s, p) := fun s => by
    have hs : (hf.member s).graph.HasPieces (hf.member 0).graph (fun i t => l i (s, t))
        (fun i t => e i (s, t)) fun i p => c i (s, p) :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have hs' : (hf'.member s).graph.HasPieces (hf'.member 0).graph (fun i t => l' i (s, t))
        (fun i t => e' i (s, t)) fun i p => c' i (s, p) :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    exact (hs.union hs' (hd' s) (hd' 0)).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
        (fun _ => by rfl) i).symm)
      (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl)
        (fun _ => by rfl) i).symm)
      fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl)
        (fun _ => by rfl) i).symm
  have hfam : IsDiagramFamily ((hf.member 0).join (hf'.member 0) hZ hW (hd' 0))
      (fun i => Sum.elim l l' (finSumFinEquiv.symm i))
      (fun i => Sum.elim e e' (finSumFinEquiv.symm i))
      (fun i => Sum.elim c c' (finSumFinEquiv.symm i)) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun s => ⟨_, hmem s⟩⟩
    · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
      rcases finSumFinEquiv.symm i with j | j
      exacts [hf.smooth_loop j, hf'.smooth_loop j]
    · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
      rcases finSumFinEquiv.symm i with j | j
      exacts [hf.smooth_edge j, hf'.smooth_edge j]
    · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
      rcases finSumFinEquiv.symm i with j | j
      exacts [hf.smooth_coupon j, hf'.smooth_coupon j]
  refine ⟨hfam, fun s U hU => ?_⟩
  rw [hfam.picture_eq hU, ← hfam.picture_eq (hmem s), picture_join,
    hP s _ (hf.hasPieces_member s), hQ s _ (hf'.hasPieces_member s)]

end IsPictureFamily

end Canon.SkeinDiagram

end
