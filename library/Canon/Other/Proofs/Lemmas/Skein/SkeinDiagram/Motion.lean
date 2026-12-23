import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Drawing

/-!
# Moving ribbon diagrams of a surface

An injective immersion of the thickened surface that keeps heights and carries the lines near the
faces over two objects to those over two others carries a diagram to a diagram and isotopic
diagrams to isotopic ones; so, when it is the identity near the lines, to a diagram between the
same objects. Smooth families of these give isotopies between the images. Diagrams with the same
pieces are isotopic.

## Main results

* `Canon.SkeinDiagram.mapTo`, `Canon.SkeinDiagram.map`: the image of a diagram;
* `Canon.SkeinDiagram.isIsotopic_map`: the isotopy of a diagram to its image.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u}

/-- The map is the identity near the lines over the points of the object. -/
def SkeinObject.IsFixedBy (Z : SkeinObject V I S) (g : S × ℝ → S × ℝ) : Prop :=
  ∀ i h, g =ᶠ[𝓝 ((Z.point i).proj, h)] id

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Such a map moves nothing of a column. -/
lemma SkeinObject.IsFixedBy.column_map {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
    {Z : SkeinObject V I S} {g : S × ℝ → S × ℝ} (hg : Z.IsFixedBy g) (J : Set ℝ) :
    (Z.column Coupon J).map g = Z.column Coupon J := by
  refine Prod.ext ?_ (image_empty _)
  have key : ∀ d ∈ (Z.column Coupon J).ribbons,
      ((tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g d.framed,
        tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g d.direction, d.colour) :
          RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) = d := by
    rintro _ ⟨i, h, -, r, -, rfl⟩
    have hb : ∀ b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ), b.proj = ((Z.point i).proj, h) →
        tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g b = b := by
      rintro ⟨x, v⟩ (rfl : x = _)
      refine Bundle.TotalSpace.ext (hg i h).self_of_nhds (heq_of_eq ?_)
      show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g _ v = v
      rw [(hg i h).mfderiv_eq, mfderiv_id]
      rfl
    exact Prod.ext (hb _ rfl) (Prod.ext (hb _ rfl) rfl)
  exact (image_congr key).trans (image_id' _)

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Y' : SkeinObject V I S}

/-- The map carries the vertical ribbons over `X` near the lower face to those over `X'` and the
ribbons over `Y` near the upper face to those over `Y'`. -/
def SkeinObject.MapsEnds (g : S × ℝ → S × ℝ) (X Y X' Y' : SkeinObject V I S) : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∀ J ⊆ Icc 0 η, (X.column (CouponColour V) J).map g = X'.column (CouponColour V) J) ∧
    ∀ J ⊆ Icc (1 - η) 1, (Y.column (CouponColour V) J).map g = Y'.column (CouponColour V) J

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A map that is the identity near the lines over two objects carries them to themselves. -/
lemma SkeinObject.IsFixedBy.mapsEnds {g : S × ℝ → S × ℝ} (hX : X.IsFixedBy g)
    (hY : Y.IsFixedBy g) : SkeinObject.MapsEnds g X Y X Y :=
  ⟨1, one_pos, fun J _ => hX.column_map J, fun J _ => hY.column_map J⟩

namespace SkeinDiagram

omit [FiniteDimensional ℝ E] in
/-- A diagram that is vertical up to one height is so up to every smaller one. -/
lemma restrict_eq_of_le (T : SkeinDiagram X Y) {η η' : ℝ} (hle : η' ≤ η) (h1 : η < 1 / 2)
    (h : T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)} =
      (X.column (CouponColour V) (Icc 0 η)).union (Y.column (CouponColour V) (Icc (1 - η) 1))) :
    T.picture.restrict {z | z.2 ∉ Ioo η' (1 - η')} =
      (X.column (CouponColour V) (Icc 0 η')).union
        (Y.column (CouponColour V) (Icc (1 - η') 1)) := by
  have hsub : {z : S × ℝ | z.2 ∉ Ioo η' (1 - η')} ⊆ {z | z.2 ∉ Ioo η (1 - η)} :=
    fun z hz hm => hz ⟨hle.trans_lt hm.1, hm.2.trans_le (by linarith)⟩
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, ?_⟩) ?_
  · have hd' : d ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons := ⟨hd.1, hsub hd.2⟩
    rw [h] at hd'
    have hout : d.framed.proj.2 ∉ Ioo η' (1 - η') := hd.2
    rcases hd' with ⟨i, a, ha, r, hr, rfl⟩ | ⟨i, a, ha, r, hr, rfl⟩
    · refine .inl ⟨i, a, ⟨ha.1, not_lt.1 fun hlt => hout ⟨hlt, ?_⟩⟩, r, hr, rfl⟩
      show a < 1 - η'
      linarith [ha.2]
    · refine .inr ⟨i, a, ⟨not_lt.1 fun hlt => hout ⟨?_, hlt⟩, ha.2⟩, r, hr, rfl⟩
      show η' < a
      linarith [ha.1]
  · rintro (⟨i, a, ha, r, hr, rfl⟩ | ⟨i, a, ha, r, hr, rfl⟩) <;>
      refine ⟨?_, show a ∉ Ioo η' (1 - η') from fun hm => by linarith [ha.1, ha.2, hm.1, hm.2]⟩
    · exact ((Set.ext_iff.1 (congrArg Prod.fst h) _).2
        (.inl ⟨i, a, ⟨ha.1, ha.2.trans hle⟩, r, hr, rfl⟩)).1
    · exact ((Set.ext_iff.1 (congrArg Prod.fst h) _).2
        (.inr ⟨i, a, ⟨le_trans (by linarith) ha.1, ha.2⟩, r, hr, rfl⟩)).1
  · refine Set.ext fun c => ⟨fun hc => ?_, fun hc => hc.elim id id |>.elim⟩
    obtain ⟨hc', p, hp⟩ := hc
    exact (Set.ext_iff.1 (congrArg Prod.snd h) c).1 ⟨hc', p, hsub hp⟩

/-- The image of a diagram under an injective immersion that keeps heights and carries the lines
near the faces to lines over other objects. -/
def mapTo (T : SkeinDiagram X Y) {g : S × ℝ → S × ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x))
    (hh : ∀ x, (g x).2 = x.2) (he : SkeinObject.MapsEnds g X Y X' Y') :
    SkeinDiagram X' Y' where
  graph := T.graph.map hg hinj himm
  free_end i b e h := by
    show (g (T.graph.edge i ((b : ℕ) : ℝ)).proj).2 = 0 ∨
      (g (T.graph.edge i ((b : ℕ) : ℝ)).proj).2 = 1
    rw [hh]
    exact T.free_end i b e h
  collar := by
    obtain ⟨η₀, h0, h1, hcol⟩ := T.collar
    obtain ⟨η₁, h0', hX, hY⟩ := he
    refine ⟨min η₀ η₁, lt_min h0 h0', (min_le_left _ _).trans_lt h1, ?_⟩
    rw [EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.restrict_map,
      show g ⁻¹' {z | z.2 ∉ Ioo (min η₀ η₁) (1 - min η₀ η₁)} =
        {z | z.2 ∉ Ioo (min η₀ η₁) (1 - min η₀ η₁)} by ext x; simp [hh],
      T.restrict_eq_of_le (min_le_left _ _) h1 hcol, RibbonPicture.union, RibbonPicture.map,
      RibbonPicture.ribbons, RibbonPicture.coupons, image_union, image_union]
    refine Prod.ext (congrArg₂ (· ∪ ·) ?_ ?_)
      (by simp [SkeinObject.column, RibbonPicture.coupons, RibbonPicture.union])
    exacts [congrArg Prod.fst (hX _ (Icc_subset_Icc_right (min_le_right _ _))),
      congrArg Prod.fst (hY _ (Icc_subset_Icc_left (by linarith [min_le_right η₀ η₁])))]

/-- The image of a diagram under an injective immersion that keeps heights and is the identity
near the lines over the points of its objects. -/
def map (T : SkeinDiagram X Y) {g : S × ℝ → S × ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x))
    (hh : ∀ x, (g x).2 = x.2) (hX : X.IsFixedBy g) (hY : Y.IsFixedBy g) :
    SkeinDiagram X Y :=
  T.mapTo hg hinj himm hh (hX.mapsEnds hY)

omit [FiniteDimensional ℝ E] in
/-- Diagrams with the same pieces are isotopic. -/
lemma isIsotopic_of_hasPieces {T T' : SkeinDiagram X Y}
    (h : T'.graph.HasPieces T.graph T.graph.loop T.graph.edge T.graph.coupon) :
    T.IsIsotopic T' :=
  .rel _ _ ⟨fun i p => T.graph.loop i p.2, fun i p => T.graph.edge i p.2,
    fun c p => T.graph.coupon c p.2,
    fun i => (T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun i => (T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun c => (T.graph.smooth_coupon c).comp contDiff_snd.contMDiff,
    fun _ => ⟨T, EmbeddedRibbonGraph.hasPieces_self _⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, h⟩

omit [FiniteDimensional ℝ E] in
/-- The images of a diagram under the members of a smooth family of such maps are isotopic. -/
theorem isIsotopic_mapTo (T : SkeinDiagram X Y) {g : ℝ → S × ℝ → S × ℝ}
    (hg : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (S × ℝ) => g p.1 p.2)
    (hinj : ∀ s, Injective (g s))
    (himm : ∀ s x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (g s) x))
    (hh : ∀ s x, (g s x).2 = x.2) (he : ∀ s, SkeinObject.MapsEnds (g s) X Y X' Y') :
    (T.mapTo (hg.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)) (hinj 0) (himm 0)
      (hh 0) (he 0)).IsIsotopic
      (T.mapTo (hg.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id)) (hinj 1) (himm 1)
        (hh 1) (he 1)) := by
  have hsm : ∀ s, ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hF := contMDiff_tangentMap_family hg
  refine .rel _ _ ⟨fun i p => tangentMap _ _ (g p.1) (T.graph.loop i p.2),
    fun i p => tangentMap _ _ (g p.1) (T.graph.edge i p.2),
    fun c p => g p.1 (T.graph.coupon c p.2), fun i => ?_, fun i => ?_, fun c => ?_,
    fun s => ⟨T.mapTo (hsm s) (hinj s) (himm s) (hh s) (he s), Equiv.refl _, Equiv.refl _,
      Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩,
    fun i t => rfl, fun i t _ => rfl, fun c p _ => rfl,
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
  · exact hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · exact hg.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.smooth_coupon c).comp contDiff_snd.contMDiff))

omit [FiniteDimensional ℝ E] in
/-- Isotopic diagrams have isotopic images. -/
theorem IsIsotopic.mapTo {T T' : SkeinDiagram X Y} (h : T.IsIsotopic T') {g : S × ℝ → S × ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g) (hinj : Injective g)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x))
    (hh : ∀ x, (g x).2 = x.2) (he : SkeinObject.MapsEnds g X Y X' Y') :
    (T.mapTo hg hinj himm hh he).IsIsotopic (T'.mapTo hg hinj himm hh he) := by
  induction h with
  | rel A B hAB =>
    obtain ⟨l, e, c, hl, hsme, hsmc, hU, hl0, he0, hc0, h1⟩ := hAB
    have hT := hg.contMDiff_tangentMap (m := ∞) (by simp)
    refine .rel _ _ ⟨fun i p => tangentMap _ _ g (l i p), fun i p => tangentMap _ _ g (e i p),
      fun j p => g (c j p), fun i => hT.comp (hl i), fun i => hT.comp_contMDiffOn (hsme i),
      fun j => hg.comp (hsmc j), fun s => ?_, fun i t => congrArg (tangentMap _ _ g) (hl0 i t),
      fun i t ht => congrArg (tangentMap _ _ g) (he0 i t ht),
      fun j p hp => congrArg g (hc0 j p hp), h1.map hg hinj himm⟩
    obtain ⟨U, hU'⟩ := hU s
    exact ⟨U.mapTo hg hinj himm hh he, hU'.map hg hinj himm⟩
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

omit [FiniteDimensional ℝ E] in
/-- A smooth family of such maps that starts with the identity gives an isotopy from a diagram
to its image. -/
theorem isIsotopic_map (T : SkeinDiagram X Y) {g : ℝ → S × ℝ → S × ℝ}
    (hg : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (S × ℝ) => g p.1 p.2)
    (hinj : ∀ s, Injective (g s))
    (himm : ∀ s x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (g s) x))
    (hh : ∀ s x, (g s x).2 = x.2) (hX : ∀ s, X.IsFixedBy (g s)) (hY : ∀ s, Y.IsFixedBy (g s))
    (h0 : ∀ x, g 0 x = x) :
    T.IsIsotopic (T.map (hg.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id)) (hinj 1)
      (himm 1) (hh 1) (hX 1) (hY 1)) := by
  have hzero : ∀ b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ),
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (g 0) b = b := fun b => by
    rw [show g 0 = id from funext h0, tangentMap_id]
    rfl
  refine .trans _ (T.mapTo (hg.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)) (hinj 0)
    (himm 0) (hh 0) ((hX 0).mapsEnds (hY 0))) _
        (isIsotopic_of_hasPieces ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i t => hzero _, fun i t _ => hzero _,
    fun c p _ => h0 _⟩) (T.isIsotopic_mapTo hg hinj himm hh fun s => (hX s).mapsEnds (hY s))

end SkeinDiagram

end Canon
