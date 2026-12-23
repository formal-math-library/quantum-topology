import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Motion

/-!
# Ribbon diagrams side by side

Two ribbon diagrams of a surface that do not meet form one diagram between objects whose points
are those of both. Its picture is the union of the two pictures, and an isotopy of the first that
stays away from the second is an isotopy of the whole.

## Main definitions

* `Canon.SkeinObject.IsJoin`: an object has the points of two others.
* `Canon.SkeinDiagram.join`: the two diagrams as one.

## Main results

* `Canon.SkeinDiagram.IsIsotopic.map_join`: isotopic diagrams, moved away from a third, have
  isotopic joins with it.
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Y' Z W : SkeinObject V I S}

/-- The lines over the points of `Z` are those over the points of `X` and of `X'`. -/
def SkeinObject.IsJoin (Z X X' : SkeinObject V I S) : Prop :=
  ∀ J : Set ℝ, Z.column (CouponColour V) J =
    (X.column (CouponColour V) J).union (X'.column (CouponColour V) J)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The order of the two objects does not matter. -/
lemma SkeinObject.IsJoin.symm (h : Z.IsJoin X X') : Z.IsJoin X' X := fun J =>
  (h J).trans (Prod.ext (union_comm _ _) (union_comm _ _))

namespace SkeinDiagram

/-- Two diagrams that do not meet, as one diagram. -/
def join (T : SkeinDiagram X Y) (T' : SkeinDiagram X' Y') (hZ : Z.IsJoin X X')
    (hW : W.IsJoin Y Y') (hd : Disjoint T.graph.image T'.graph.image) : SkeinDiagram Z W where
  graph := T.graph.union T'.graph hd
  free_end i b e he := by
    have hq := EmbeddedRibbonGraph.unionEndpoint_eq_inr _ _ he
    show ((Sum.elim T.graph.edge T'.graph.edge (finSumFinEquiv.symm i)) _).proj.2 = 0 ∨
      ((Sum.elim T.graph.edge T'.graph.edge (finSumFinEquiv.symm i)) _).proj.2 = 1
    clear he
    revert hq
    generalize finSumFinEquiv.symm i = i', finSumFinEquiv.symm e = e'
    rcases i' with i | i <;> rcases e' with e | e <;> intro hq
    exacts [T.free_end i b e (Sum.inl_injective hq), absurd hq Sum.inl_ne_inr,
      absurd hq Sum.inr_ne_inl, T'.free_end i b e (Sum.inr_injective hq)]
  collar := by
    obtain ⟨η₀, h0, h1, hT⟩ := T.collar
    obtain ⟨η₁, h0', h1', hT'⟩ := T'.collar
    refine ⟨min η₀ η₁, lt_min h0 h0', (min_le_left _ _).trans_lt h1, ?_⟩
    have hr : ∀ (P Q : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ))
        (U : Set (S × ℝ)), (P.union Q).restrict U = (P.restrict U).union (Q.restrict U) :=
      fun P Q U => Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)
    rw [RibbonPicture.ofGraph_union _ _ hd, hr, T.restrict_eq_of_le (min_le_left _ _) h1 hT,
      T'.restrict_eq_of_le (min_le_right _ _) h1' hT', hZ, hW]
    exact Prod.ext (union_union_union_comm _ _ _ _) (union_union_union_comm _ _ _ _)

variable {T T₁ : SkeinDiagram X Y} {T' T₁' : SkeinDiagram X' Y'}

omit [FiniteDimensional ℝ E] in
/-- The picture of the join. -/
lemma picture_join (hZ : Z.IsJoin X X') (hW : W.IsJoin Y Y')
    (hd : Disjoint T.graph.image T'.graph.image) :
    (T.join T' hZ hW hd).picture = T.picture.union T'.picture :=
  RibbonPicture.ofGraph_union _ _ hd

omit [FiniteDimensional ℝ E] in
/-- Joins of diagrams with the same pieces are isotopic. -/
lemma isIsotopic_join (hZ : Z.IsJoin X X') (hW : W.IsJoin Y Y')
    (hd : Disjoint T.graph.image T'.graph.image) (hd₁ : Disjoint T₁.graph.image T₁'.graph.image)
    (h : T₁.graph.HasPieces T.graph T.graph.loop T.graph.edge T.graph.coupon)
    (h' : T₁'.graph.HasPieces T'.graph T'.graph.loop T'.graph.edge T'.graph.coupon) :
    (T.join T' hZ hW hd).IsIsotopic (T₁.join T₁' hZ hW hd₁) :=
  isIsotopic_of_hasPieces (h.union h' hd₁ hd)

omit [FiniteDimensional ℝ E] in
/-- The join in the other order is isotopic. -/
lemma isIsotopic_join_comm (hZ : Z.IsJoin X X') (hW : W.IsJoin Y Y')
    (hd : Disjoint T.graph.image T'.graph.image) :
    (T.join T' hZ hW hd).IsIsotopic (T'.join T hZ.symm hW.symm hd.symm) :=
  isIsotopic_of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm _ _ hd)

omit [FiniteDimensional ℝ E] in
/-- An image lies in the range of the map. -/
lemma disjoint_image_mapTo {X'' Y'' : SkeinObject V I S} {g : S × ℝ → S × ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x))
    (hh : ∀ x, (g x).2 = x.2) (he : SkeinObject.MapsEnds g X Y X'' Y'')
    {A : Set (S × ℝ)} (hA : Disjoint A (range g)) :
    Disjoint (T.mapTo hg hinj himm hh he).graph.image A := by
  show Disjoint (T.graph.map hg hinj himm).image A
  rw [EmbeddedRibbonGraph.image_map]
  exact (hA.mono_right (image_subset_range g _)).symm

omit [FiniteDimensional ℝ E] in
/-- Isotopic diagrams, moved into a region that a third avoids, have isotopic joins with it. -/
theorem IsIsotopic.map_join (h : T.IsIsotopic T₁) {g : S × ℝ → S × ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x))
    (hh : ∀ x, (g x).2 = x.2) {X'' Y'' : SkeinObject V I S}
    (he : SkeinObject.MapsEnds g X Y X'' Y'') (C : SkeinDiagram X' Y') (hZ : Z.IsJoin X'' X')
    (hW : W.IsJoin Y'' Y') (hC : Disjoint C.graph.image (range g)) :
    ((T.mapTo hg hinj himm hh he).join C hZ hW
        (disjoint_image_mapTo hg hinj himm hh he hC)).IsIsotopic
      ((T₁.mapTo hg hinj himm hh he).join C hZ hW
        (disjoint_image_mapTo hg hinj himm hh he hC)) := by
  induction h with
  | rel A B hAB =>
    obtain ⟨l, e, c, hl, hsme, hsmc, hU, hl0, he0, hc0, h1⟩ := hAB
    have hT := hg.contMDiff_tangentMap (m := ∞) (by simp)
    have hC' := EmbeddedRibbonGraph.hasPieces_self C.graph
    refine .rel _ _ ⟨fun i => Sum.elim (fun i p => tangentMap _ _ g (l i p))
        (fun i p => C.graph.loop i p.2) (finSumFinEquiv.symm i),
      fun i => Sum.elim (fun i p => tangentMap _ _ g (e i p))
        (fun i p => C.graph.edge i p.2) (finSumFinEquiv.symm i),
      fun i => Sum.elim (fun i p => g (c i p)) (fun i p => C.graph.coupon i p.2)
        (finSumFinEquiv.symm i),
      fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
      fun i p hp => ?_, ?_⟩
    · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
      rcases finSumFinEquiv.symm i with j | j
      exacts [hT.comp (hl j), (C.graph.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff]
    · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
      rcases finSumFinEquiv.symm i with j | j
      exacts [hT.comp_contMDiffOn (hsme j),
        (C.graph.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2]
    · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
      rcases finSumFinEquiv.symm i with j | j
      exacts [hg.comp (hsmc j), (C.graph.smooth_coupon j).comp contDiff_snd.contMDiff]
    · obtain ⟨U, hU'⟩ := hU s
      exact ⟨(U.mapTo hg hinj himm hh he).join C hZ hW
          (disjoint_image_mapTo hg hinj himm hh he hC),
        ((hU'.map hg hinj himm).union hC' (disjoint_image_mapTo (T := U) hg hinj himm hh he hC)
          (disjoint_image_mapTo (T := A) hg hinj himm hh he hC)).congr
          (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
            (fun _ => by rfl) i).symm)
          (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl)
            (fun _ => by rfl) i).symm)
          fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl)
            (fun _ => by rfl) i).symm⟩
    · exact EmbeddedRibbonGraph.sumElim_apply_eq_append
        (fun j => by exact congrArg (tangentMap _ _ g) (hl0 j t)) (fun _ => by rfl) i
    · exact EmbeddedRibbonGraph.sumElim_apply_congr
        (fun j => by exact congrArg (tangentMap _ _ g) (he0 j t ht)) (fun _ => by rfl) i
    · exact EmbeddedRibbonGraph.sumElim_apply_congr
        (fun j => by exact congrArg g (hc0 j p hp)) (fun _ => by rfl) i
    · exact ((h1.map hg hinj himm).union hC'
        (disjoint_image_mapTo (T := B) hg hinj himm hh he hC)
        (disjoint_image_mapTo (T := A) hg hinj himm hh he hC)).congr
        (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
          (fun _ => by rfl) i).symm)
        (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl)
          (fun _ => by rfl) i).symm)
        fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl)
          (fun _ => by rfl) i).symm
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

end SkeinDiagram

end Canon

end
