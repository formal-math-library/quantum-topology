import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepArcs
import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# Pictures of step strands and squares in charts

The picture of step strands and flat squares in charts is determined, in any region, by the
points, slopes and decorations of the strands at the heights lying there: a strand may be cut or
joined to others. A graph of a layout agrees with a picture in a cube when the part of its picture
in the cube is that picture and each square lies inside the cube or off it.

## Main definitions

* `Canon.Skein.layoutPicture`: the picture of step strands and flat squares in charts.

## Main statements

* `Canon.Skein.restrict_layoutPicture_eq`: equal parts of two such pictures.
* `Canon.Skein.StepLayout.graphAgreesWith_graph`: graphs of layouts in a relation in a cube.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open CategoryTheory

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

namespace RibbonPicture

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The part in a region of the image of a picture. -/
lemma restrict_map (f : N → M) (P : RibbonPicture κ Coupon J N) (U : Set M) :
    (P.map f : RibbonPicture κ Coupon I M).restrict U = (P.restrict (f ⁻¹' U)).map f := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨⟨d, hd, rfl⟩, hU⟩
    exact ⟨d, ⟨hd, hU⟩, rfl⟩
  · rintro ⟨d, ⟨hd, hU⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, hU⟩
  · rintro ⟨⟨c, hc, rfl⟩, hU⟩
    exact ⟨c, ⟨hc, hU⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hU⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, hU⟩

/-- A picture is made of its parts outside and inside a region. -/
lemma union_restrict_compl (P : RibbonPicture κ Coupon I M) (U : Set M) :
    (P.restrict Uᶜ).union (P.restrict U) = P := by
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩) (Set.ext fun c => ⟨?_, fun hc => ?_⟩)
  · exact fun h => h.elim And.left And.left
  · exact (em (d.framed.proj ∈ U)).elim (fun h => .inr ⟨hd, h⟩) fun h => .inl ⟨hd, h⟩
  · exact fun h => h.elim And.left And.left
  · have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact (em (c.1 ⟨0, h0⟩ ∈ U)).elim (fun h => .inr ⟨hc, _, h⟩) fun h => .inl ⟨hc, _, h⟩

/-- The part outside a region misses it when each coupon lies inside it or off it. -/
lemma disjoint_points_restrict_compl (P : RibbonPicture κ Coupon I M) {U : Set M}
    (h : ∀ c ∈ P.coupons, ∀ p q, c.1 p ∈ U → c.1 q ∈ U) :
    Disjoint (P.restrict Uᶜ).points U := by
  refine disjoint_left.2 fun z hz hU => ?_
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · exact hd.2 hU
  · simp only [mem_iUnion, mem_range] at hz
    obtain ⟨c, ⟨hc, q, hq⟩, p, rfl⟩ := hz
    exact hq (h c hc p q hU)

end RibbonPicture

variable {ι ι' κι κι' : Type*}

/-- The picture of step strands and flat squares, each carried by its chart. -/
def layoutPicture (χ : ι → Space → M) (S : ι → StepStrand κ) (χ' : κι → Space → M)
    (Q : κι → FlatSquare κ Coupon) : RibbonPicture κ Coupon I M :=
  (⋃ i, (((S i).picture : SpacePicture κ Coupon).map (χ i) :
      RibbonPicture κ Coupon I M).ribbons,
    range fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => χ' c ((Q c).map p), (Q c).label))

variable {χ : ι → Space → M} {S : ι → StepStrand κ} {χ' : κι → Space → M}
  {Q : κι → FlatSquare κ Coupon}

/-- The image of a picture of step strands and squares. -/
theorem map_stepPicture_eq (ψ : Space → M) :
    ((stepPicture S Q).map ψ : RibbonPicture κ Coupon I M) =
      layoutPicture (fun _ => ψ) S (fun _ => ψ) Q :=
  Prod.ext image_iUnion (range_comp _ _).symm

/-- The part in the image of a region of a picture all given in one injective chart. -/
theorem restrict_layoutPicture_image {ψ : Space → M} (hψ : Injective ψ) (B : Set Space) :
    (layoutPicture (fun _ => ψ) S (fun _ => ψ) Q : RibbonPicture κ Coupon I M).restrict (ψ '' B) =
      ((stepPicture S Q).restrict B).map ψ := by
  rw [← map_stepPicture_eq, RibbonPicture.restrict_map, hψ.preimage_image]

variable {χ₂ : ι' → Space → M} {S₂ : ι' → StepStrand κ} {χ₂' : κι' → Space → M}
  {Q₂ : κι' → FlatSquare κ Coupon}

/-- The part of a picture in a region is contained in another's when at every height lying there a
strand has a twin with the same end and width and a translated point and slope, in a chart that
carries tangent vectors at the translated point as the strand's own chart does at the point, and
every square meeting the region has a twin. -/
theorem restrict_layoutPicture_subset_of_tangentMap {U : Set M}
    (hS : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, χ i ((S i).point y) ∈ U →
      ∃ (j : ι') (a : Space), (∀ v, tangentMap (𝓡 3) I (χ₂ j) ⟨(S i).point y + a, v⟩ =
          tangentMap (𝓡 3) I (χ i) ⟨(S i).point y, v⟩) ∧
        (S₂ j).tip = (S i).tip ∧ (S₂ j).width = (S i).width ∧
        y + a 1 ∈ Icc (S₂ j).lo (S₂ j).hi ∧ (S₂ j).point (y + a 1) = (S i).point y + a ∧
        (S₂ j).slope (y + a 1) = (S i).slope y)
    (hQ : ∀ c, (∃ p : Icc (0 : ℝ × ℝ) 1, χ' c ((Q c).map p) ∈ U) →
      ∃ c', (Q₂ c').label = (Q c).label ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1, χ₂' c' ((Q₂ c').map p) = χ' c ((Q c).map p)) :
    ((layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U).ribbons ⊆
        ((layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U).ribbons ∧
      ((layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U).coupons ⊆
        ((layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U).coupons := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨hd, hU⟩
    refine ⟨?_, hU⟩
    obtain ⟨i, d₀, ⟨t, ht, r, hr, rfl⟩, rfl⟩ := mem_iUnion.1 hd
    obtain ⟨j, a, htan, htip, hwidth, hy, hpt, hsl⟩ :=
      hS i _ ((S i).bijOn_height.mapsTo ht) hU
    obtain ⟨t', ht', he⟩ := (S₂ j).bijOn_height.surjOn hy
    have hup : (S₂ j).up = (S i).up := congrArg Prod.snd htip
    have hr' : 0 < r * (S i).rate / (S₂ j).rate := by
      have h₁ := (S i).rate_pos
      have h₂ := (S₂ j).rate_pos
      rw [hup] at h₂
      cases h : (S i).up <;> simp only [h, cond_true, cond_false] at h₁ h₂
      · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr h₁) h₂
      · exact div_pos (mul_pos hr h₁) h₂
    have hrate : (S₂ j).rate ≠ 0 := by
      rintro h
      simp [h] at hr'
    refine mem_iUnion.2 ⟨j, _, ⟨t', ht', _, hr', rfl⟩, ?_⟩
    have hband : (S₂ j).band t' = ⟨((S i).band t).proj + a, ((S i).band t).2⟩ := by
      simp only [StepStrand.band, StepStrand.framing, he, hpt, hup, hwidth]
      rfl
    dsimp only [tangentMapWithin]
    rw [(S₂ j).velocity_band ht', (S i).velocity_band ht, hband, he, hsl,
      show (S₂ j).colour = (S i).colour from congrArg Prod.fst htip]
    refine Prod.ext (htan _) (Prod.ext ?_ rfl)
    refine (htan _).trans (congrArg
      (fun v : Space => tangentMap (𝓡 3) I (χ i) ⟨((S i).band t).proj, v⟩) ?_)
    exact (smul_smul (α := Space) _ _ _).trans
      ((congrArg (· • _) (div_mul_cancel₀ _ hrate)).trans (mul_smul _ _ _))
  · rintro _ ⟨⟨c, rfl⟩, hU⟩
    obtain ⟨c', hlab, hp⟩ := hQ c hU
    exact ⟨⟨c', Prod.ext (funext hp) hlab⟩, hU⟩

/-- The part of a picture in a region is contained in another's when at every height lying there a
strand has a translated twin in a chart that differs from its own near the point by the
translation, and every square meeting the region has a twin. -/
theorem restrict_layoutPicture_subset_of_shift {U : Set M}
    (hS : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, χ i ((S i).point y) ∈ U →
      ∃ (j : ι') (a : Space), (∀ᶠ z in 𝓝 ((S i).point y), χ₂ j (z + a) = χ i z) ∧
        (S₂ j).tip = (S i).tip ∧ (S₂ j).width = (S i).width ∧
        y + a 1 ∈ Icc (S₂ j).lo (S₂ j).hi ∧ (S₂ j).point (y + a 1) = (S i).point y + a ∧
        (S₂ j).slope (y + a 1) = (S i).slope y)
    (hsm : ∀ j, ContMDiff (𝓡 3) I ∞ (χ₂ j))
    (hQ : ∀ c, (∃ p : Icc (0 : ℝ × ℝ) 1, χ' c ((Q c).map p) ∈ U) →
      ∃ c', (Q₂ c').label = (Q c).label ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1, χ₂' c' ((Q₂ c').map p) = χ' c ((Q c).map p)) :
    ((layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U).ribbons ⊆
        ((layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U).ribbons ∧
      ((layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U).coupons ⊆
        ((layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U).coupons := by
  refine restrict_layoutPicture_subset_of_tangentMap (fun i y hy hU => ?_) hQ
  obtain ⟨j, a, hχ, h⟩ := hS i y hy hU
  refine ⟨j, a, fun v => Bundle.TotalSpace.ext hχ.self_of_nhds (heq_of_eq ?_), h⟩
  have h1 := (((hsm j).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((S i).point y)
    ((hasFDerivAt_id ((S i).point y)).add_const a).hasMFDerivAt).mfderiv
  show (mfderiv (𝓡 3) I (χ₂ j) ((S i).point y + a)) v =
    mfderiv (𝓡 3) I (χ i) ((S i).point y) v
  rw [← (show (fun z => χ₂ j (z + a)) =ᶠ[𝓝 ((S i).point y)] χ i from hχ).mfderiv_eq]
  exact (DFunLike.congr_fun h1 v).symm

/-- The part of a picture in a region is contained in another's when at every height lying there a
strand has a twin with the same chart, end, width, point and slope, and every square meeting the
region has a twin. -/
theorem restrict_layoutPicture_subset {U : Set M}
    (hS : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, χ i ((S i).point y) ∈ U →
      ∃ j, χ₂ j = χ i ∧ (S₂ j).tip = (S i).tip ∧ (S₂ j).width = (S i).width ∧
        y ∈ Icc (S₂ j).lo (S₂ j).hi ∧ (S₂ j).point y = (S i).point y ∧
        (S₂ j).slope y = (S i).slope y)
    (hQ : ∀ c, (∃ p : Icc (0 : ℝ × ℝ) 1, χ' c ((Q c).map p) ∈ U) →
      ∃ c', (Q₂ c').label = (Q c).label ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1, χ₂' c' ((Q₂ c').map p) = χ' c ((Q c).map p)) :
    ((layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U).ribbons ⊆
        ((layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U).ribbons ∧
      ((layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U).coupons ⊆
        ((layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U).coupons := by
  refine restrict_layoutPicture_subset_of_tangentMap (fun i y hy hU => ?_) hQ
  obtain ⟨j, hχ, h1, h2, h3, h4, h5⟩ := hS i y hy hU
  exact ⟨j, 0, fun v => by rw [add_zero, hχ], h1, h2, by simpa using h3, by simpa using h4,
    by simpa using h5⟩

/-- Two pictures have the same part in a region when every strand and square of each has twins in
the other there. -/
theorem restrict_layoutPicture_eq {U : Set M}
    (hS : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, χ i ((S i).point y) ∈ U →
      ∃ j, χ₂ j = χ i ∧ (S₂ j).tip = (S i).tip ∧ (S₂ j).width = (S i).width ∧
        y ∈ Icc (S₂ j).lo (S₂ j).hi ∧ (S₂ j).point y = (S i).point y ∧
        (S₂ j).slope y = (S i).slope y)
    (hS₂ : ∀ j, ∀ y ∈ Icc (S₂ j).lo (S₂ j).hi, χ₂ j ((S₂ j).point y) ∈ U →
      ∃ i, χ i = χ₂ j ∧ (S i).tip = (S₂ j).tip ∧ (S i).width = (S₂ j).width ∧
        y ∈ Icc (S i).lo (S i).hi ∧ (S i).point y = (S₂ j).point y ∧
        (S i).slope y = (S₂ j).slope y)
    (hQ : ∀ c, (∃ p : Icc (0 : ℝ × ℝ) 1, χ' c ((Q c).map p) ∈ U) →
      ∃ c', (Q₂ c').label = (Q c).label ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1, χ₂' c' ((Q₂ c').map p) = χ' c ((Q c).map p))
    (hQ₂ : ∀ c', (∃ p : Icc (0 : ℝ × ℝ) 1, χ₂' c' ((Q₂ c').map p) ∈ U) →
      ∃ c, (Q c).label = (Q₂ c').label ∧
        ∀ p : Icc (0 : ℝ × ℝ) 1, χ' c ((Q c).map p) = χ₂' c' ((Q₂ c').map p)) :
    (layoutPicture χ S χ' Q : RibbonPicture κ Coupon I M).restrict U =
      (layoutPicture χ₂ S₂ χ₂' Q₂ : RibbonPicture κ Coupon I M).restrict U :=
  have h := restrict_layoutPicture_subset (I := I) hS hQ
  have h' := restrict_layoutPicture_subset (I := I) hS₂ hQ₂
  Prod.ext (h.1.antisymm h'.1) (h.2.antisymm h'.2)

namespace StepLayout

variable [IsManifold I ∞ M] {L : StepLayout κ Coupon M}

/-- The picture of the graph of a layout. -/
theorem ofGraph_graph_eq (hL : L.IsLaidOut I) :
    RibbonPicture.ofGraph (graph hL).1 =
      layoutPicture L.strandChart L.strand L.squareChart L.square :=
  ofGraph_graph hL

end StepLayout

namespace StepLayout

variable {R : Type*} [CommRing R] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {L : StepLayout V (CouponColour V) M}

/-- The graph of a layout agrees with `K` outside a closed cube and with `P` inside it when its
picture has these parts, each square lies inside the cube or off it, and `P` crosses the top and
the bottom transversally. -/
theorem graphAgreesWith_graph [IsManifold I ∞ M] (hL : L.IsLaidOut I) {φ : Space → M}
    {K : RibbonPicture V (CouponColour V) I M} {P : SpacePicture V (CouponColour V)}
    (hQ : ∀ c, ∀ p q : Icc (0 : ℝ × ℝ) 1, L.squareChart c ((L.square c).map p) ∈ φ '' closedBox →
      L.squareChart c ((L.square c).map q) ∈ φ '' closedBox)
    (hK : (layoutPicture L.strandChart L.strand L.squareChart L.square :
        RibbonPicture V (CouponColour V) I M).restrict (φ '' closedBox)ᶜ = K)
    (hP : (layoutPicture L.strandChart L.strand L.squareChart L.square :
        RibbonPicture V (CouponColour V) I M).restrict (φ '' closedBox) = P.map φ)
    (htr : ∀ d ∈ P.ribbons, |d.framed.proj 1| = 1 → coord 1 d.direction ≠ 0) :
    GraphAgreesWith φ K P (graph hL) := by
  refine ⟨hK ▸ RibbonPicture.disjoint_points_restrict_compl _ ?_, ?_, htr⟩
  · rintro _ ⟨c, rfl⟩ p q
    exact hQ c p q
  · rw [ofGraph_graph_eq, ← hK, ← hP, RibbonPicture.union_restrict_compl]

end StepLayout

end Canon.Skein

end
