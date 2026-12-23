import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DoubleModification
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationHomExt
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationMeridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationPush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.StrandModified
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic

/-!
# Modifications beside a sphere

A modification of a piece in a box off the deleted balls gives one of the whole triple in the
image of the box, the piece being carried as before; a modification of the whole triple off the
image of a piece leaves that piece as it was. So a class with no non-integral value is made
non-integral on every piece without changing the sum.

## Main results

* `Canon.ColouredTriple.IsExteriorMap.strandsAlong_image`
* `Canon.ColouredTriple.IsExteriorMap.exists_modification`
* `Canon.ColouredTriple.IsExteriorMap.of_modification`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein EmbeddedRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Pictures

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {M N : Type}
  [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- A point of a ribbon as a point that a strand covers. -/
private def asStrand (d : RibbonPoint κ (𝓡 3) M) : κ × TangentBundle (𝓡 3) M × Set E3 :=
  (d.colour, d.framed, (fun a : ℝ => a • (d.direction.2 : E3)) '' Ioi 0)

omit [IsManifold (𝓡 3) ∞ M] in
private lemma differential_id (x : M) (w : E3) :
    (differential (𝓡 3) (𝓡 3) id x w : E3) = w := by
  rw [differential, mfderiv_id]
  rfl

/-- What the strands cover is what the ribbons of the picture cover. -/
private lemma strandsAlong_eq_image (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) (U : Set M) :
    T.strandsAlong (𝓡 3) id U = asStrand '' ((RibbonPicture.ofGraph T).restrict U).ribbons := by
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    refine ⟨(T.band e t, ⟨T.curve e t, (1 : ℝ) • T.velocity e t⟩, T.strandColour e),
      ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hU⟩, ?_⟩
    simp only [asStrand, one_smul]
    exact Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl
      (heq_of_eq (differential_id _ _).symm)) (image_congr fun a _ =>
        congrArg (a • ·) (differential_id _ _).symm))
  · rintro ⟨_, ⟨⟨e, t, ht, s, hs, rfl⟩, hU⟩, rfl⟩
    refine ⟨e, t, ht, hU, ?_⟩
    simp only [asStrand]
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl
      (heq_of_eq (differential_id _ _).symm)) ?_)
    set w : E3 := T.velocity e t
    show (fun a : ℝ => a • (s • w)) '' Ioi 0 =
      (fun a : ℝ => a • (differential (𝓡 3) (𝓡 3) id (T.curve e t) w : E3)) '' Ioi 0
    ext v
    simp only [mem_image, mem_Ioi, smul_smul, differential_id]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a * s, mul_pos ha hs, h⟩,
      fun ⟨a, ha, h⟩ => ⟨a / s, div_pos ha hs, by rwa [div_mul_cancel₀ _ hs.ne']⟩⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A mapped point of a ribbon covers what is pushed. -/
private lemma asStrand_map (e : M → N) {d : RibbonPoint κ (𝓡 3) M}
    (hd : d.direction.proj = d.framed.proj) :
    asStrand ((tangentMap (𝓡 3) (𝓡 3) e d.framed, tangentMap (𝓡 3) (𝓡 3) e d.direction, d.colour) :
      RibbonPoint κ (𝓡 3) N) = pushStrand (𝓡 3) e (asStrand d) := by
  obtain ⟨⟨p, v⟩, ⟨q, w⟩, c⟩ := d
  obtain rfl : q = p := hd
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (fun a : ℝ => a • (differential (𝓡 3) (𝓡 3) e q w : E3)) '' Ioi 0 =
    (fun x : E3 => (differential (𝓡 3) (𝓡 3) e q x : E3)) '' ((fun a : ℝ => a • w) '' Ioi 0)
  refine Eq.trans ?_ (image_image _ _ _).symm
  exact image_congr fun a _ => ((differential (𝓡 3) (𝓡 3) e q).map_smul a w).symm

/-- The ribbons of a picture of a graph are read off what its strands cover. -/
private lemma mem_ribbons_of_asStrand {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {U : Set M}
    {d : RibbonPoint κ (𝓡 3) M} (hd : d.direction.proj = d.framed.proj)
    (h : asStrand d ∈ T.strandsAlong (𝓡 3) id U) :
    d ∈ ((RibbonPicture.ofGraph T).restrict U).ribbons := by
  rw [strandsAlong_eq_image] at h
  obtain ⟨_, ⟨⟨e, t, ht, s, hs, rfl⟩, hU⟩, h⟩ := h
  simp only [asStrand, Prod.mk.injEq] at h
  obtain ⟨hcol, hfr, hray⟩ := h
  obtain ⟨a, ha, hav⟩ := hray.symm.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
  obtain ⟨b, ⟨q, w⟩, c⟩ := d
  obtain rfl : b = T.band e t := hfr.symm
  obtain rfl : q = T.curve e t := hd
  refine ⟨⟨e, t, ht, a * s, mul_pos ha hs, Prod.ext rfl (Prod.ext ?_ hcol.symm)⟩, hU⟩
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h1 : a • s • (T.velocity e t : E3) = w := (hav.trans (one_smul ℝ _) :)
  exact h1.symm.trans (smul_smul a s (T.velocity e t : E3))

/-- A point of the picture of a graph points along the ribbon at it. -/
private lemma proj_of_mem {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {U : Set M}
    {d : RibbonPoint κ (𝓡 3) M} (h : d ∈ ((RibbonPicture.ofGraph T).restrict U).ribbons) :
    d.direction.proj = d.framed.proj := by
  obtain ⟨⟨e, t, -, s, -, rfl⟩, -⟩ := h
  rfl

/-- Pictures are carried as soon as what the strands cover is. -/
private lemma ribbons_map_eq {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    {T' : EmbeddedRibbonGraph κ Coupon (𝓡 3) N} {e : M → N} {S : Set M}
    (h : T'.strandsAlong (𝓡 3) id (e '' S) = pushStrand (𝓡 3) e '' T.strandsAlong (𝓡 3) id S) :
    (((RibbonPicture.ofGraph T).restrict S).map e : RibbonPicture κ Coupon (𝓡 3) N).ribbons =
      ((RibbonPicture.ofGraph T').restrict (e '' S)).ribbons := by
  ext d
  constructor
  · rintro ⟨d₀, hd₀, rfl⟩
    refine mem_ribbons_of_asStrand (congrArg e (proj_of_mem hd₀)) ?_
    rw [h, asStrand_map e (proj_of_mem hd₀), strandsAlong_eq_image]
    exact mem_image_of_mem _ (mem_image_of_mem _ hd₀)
  · intro hd
    have hs : asStrand d ∈ T'.strandsAlong (𝓡 3) id (e '' S) := by
      rw [strandsAlong_eq_image]
      exact mem_image_of_mem _ hd
    rw [h, strandsAlong_eq_image] at hs
    obtain ⟨_, ⟨d₀, hd₀, rfl⟩, he⟩ := hs
    obtain ⟨⟨g, t, ht, s, hs, rfl⟩, hS⟩ := hd₀
    rw [← asStrand_map e rfl] at he
    simp only [asStrand, Prod.mk.injEq] at he
    obtain ⟨hcol, hfr, hray⟩ := he
    obtain ⟨a, ha, hav⟩ := hray.symm.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    refine ⟨(T.band g t, ⟨T.curve g t, (a * s) • T.velocity g t⟩, T.strandColour g),
      ⟨⟨g, t, ht, a * s, mul_pos ha hs, rfl⟩, hS⟩, ?_⟩
    refine Prod.ext hfr (Prod.ext ?_ hcol)
    refine Bundle.TotalSpace.ext
      ((congrArg Bundle.TotalSpace.proj hfr).trans (proj_of_mem hd).symm) (heq_of_eq ?_)
    set D := mfderiv (𝓡 3) (𝓡 3) e (T.curve g t)
    have h1 : a • (D (s • T.velocity g t) : E3) = d.direction.2 := (hav.trans (one_smul ℝ _) :)
    show (D ((a * s) • T.velocity g t) : E3) = d.direction.2
    rw [← h1]
    exact (D.map_smul (a * s) (T.velocity g t)).trans ((mul_smul a s _).trans
      (congrArg (a • ·) (D.map_smul s (T.velocity g t)).symm))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coupons of a picture are those that the graph carries, read the other way round. -/
private lemma coupons_ofGraph [IsManifold (𝓡 3) ∞ M] (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) :
    (RibbonPicture.ofGraph T).coupons = Prod.swap '' T.couponsAlong (id : M → M) := by
  rw [EmbeddedRibbonGraph.couponsAlong, ← range_comp]
  rfl

end Pictures

namespace ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {B : Set Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}

namespace IsExteriorMap

/-- In the image of a saturated region outside the ball the strands are the pushed ones. -/
theorem strandsAlong_image (h : IsExteriorMap X Y B e) {S : Set Y.manifold.carrier} (hS : S ⊆ Bᶜ)
    (hsat : ∀ p ∉ B, e p ∈ e '' S → p ∈ S) :
    X.graph.strandsAlong (𝓡 3) id (e '' S) =
      pushStrand (𝓡 3) e '' Y.graph.strandsAlong (𝓡 3) id S := by
  have hpic := congrArg RibbonPicture.ribbons h.picture
  rw [strandsAlong_eq_image, strandsAlong_eq_image, image_image]
  ext q
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨d₀, hd₀, rfl⟩ := hpic.superset ⟨hd.1, image_mono hS hd.2⟩
    exact ⟨d₀, ⟨hd₀.1, hsat _ hd₀.2 hd.2⟩, (asStrand_map e (proj_of_mem hd₀)).symm⟩
  · rintro ⟨d₀, hd₀, rfl⟩
    have hd' : d₀ ∈ ((RibbonPicture.ofGraph Y.graph).restrict Bᶜ).ribbons := ⟨hd₀.1, hS hd₀.2⟩
    obtain ⟨hd, -⟩ := hpic.subset ⟨d₀, hd', rfl⟩
    exact ⟨_, ⟨hd, mem_image_of_mem e hd₀.2⟩, asStrand_map e (proj_of_mem hd₀)⟩

/-- Outside the ball the graph of the piece is what is carried onto the graph. -/
theorem mem_image_iff (h : IsExteriorMap X Y B e) {p : Y.manifold.carrier} (hp : p ∉ B) :
    e p ∈ X.graph.image ↔ p ∈ Y.graph.image := by
  constructor
  · intro hX
    by_contra hY
    obtain ⟨f, -, hf, -⟩ := h.omega
    exact (f ⟨p, by simp [hp, hY]⟩).2 ((hf ⟨p, by simp [hp, hY]⟩).symm ▸ hX)
  · rintro (hY | hY)
    · obtain ⟨g, t, ht, rfl⟩ := mem_iUnion.1 hY
      obtain ⟨⟨g', t', ht', s, -, hd⟩, -⟩ := (congrArg RibbonPicture.ribbons h.picture).subset
        ⟨_, ⟨⟨g, t, ht, 1, one_pos, rfl⟩, hp⟩, rfl⟩
      exact .inl (mem_iUnion.2 ⟨g', t', ht', (congrArg (fun d => d.1.proj) hd).symm⟩)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hY
      obtain ⟨⟨c', hc'⟩, -⟩ := (congrArg RibbonPicture.coupons h.picture).subset
        ⟨_, ⟨⟨c, rfl⟩, ⟨q, hq⟩, hp⟩, rfl⟩
      exact .inr (mem_iUnion.2 ⟨c', q, hq, congrFun (congrArg Prod.fst hc') ⟨q, hq⟩⟩)

variable {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}

/-- **A modification beside a sphere.** Each modification of the piece in a box off the deleted
balls, whose image is met by no other point, goes with one of the triple in the image of the box,
into which the modified piece is carried as before. -/
theorem exists_modification (h : IsExteriorMap X Y B e) (hB : IsClosed B)
    (hk : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      Y.graph.coupon c p ∈ B → Y.graph.coupon c q ∈ B)
    (hX : X.IsCompatible) {χ : E3 → Y.manifold.carrier}
    (hχ : Y.IsModificationBox P χ) (hχB : ∀ v, χ v ∉ B) (hinj : InjOn e (range χ))
    (hsat : ∀ p ∉ B, e p ∈ e '' (χ '' modificationBox) → p ∈ χ '' modificationBox)
    (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    (hW : ∀ d, weightDegree d P → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) Y.manifold.carrier} (hG : G.numEnds = 0)
    {θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hm : Y.IsModificationWith χ f g G θ) :
    ∃ (G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG' : G'.numEnds = 0)
      (θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsModificationWith (e ∘ χ) f g G' θ' ∧
        IsExteriorMap ⟨X.manifold, G', hG', θ'⟩ ⟨Y.manifold, G, hG, θ⟩ B e := by
  have hbB : χ '' modificationBox ⊆ Bᶜ := image_subset_iff.2 fun v _ => hχB v
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) χ x := fun x =>
    (hχ.isLocalDiffeomorphAt x).mdifferentiableAt (by simp)
  have hde : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) e (χ v) := fun v =>
    (h.isLocalDiffeomorphAt _ (hχB v)).mdifferentiableAt (by simp)
  have hplace : ∀ A : Set (UnrolledWeightModule r × E3 × E3),
      pushStrand (𝓡 3) e '' (placeStrand χ '' A) = placeStrand (e ∘ χ) '' A := fun A => by
    rw [image_image]
    exact image_congr fun q _ => pushStrand_placeStrand q (hd _) (hde _)
  have hbox : e '' (χ '' modificationBox) = (e ∘ χ) '' modificationBox := (image_comp e χ _).symm
  -- the box in the triple
  have hχ' : X.IsModificationBox P (e ∘ χ) :=
    { projective := hχ.projective
      isLocalDiffeomorphAt := fun x =>
        (hχ.isLocalDiffeomorphAt x).comp (hg := h.isLocalDiffeomorphAt _ (hχB x))
      injective := fun a b hab => hχ.injective (hinj (mem_range_self a) (mem_range_self b) hab)
      isOrientationPreserving := fun x => PreservesOrientationAt.comp (h.positive _ (hχB x))
        (hχ.isOrientationPreserving x) (hde x) (hd x)
      disjoint_coupon := fun c => disjoint_left.2 fun y hy hyb => by
        obtain ⟨q, hq, rfl⟩ := hy
        rw [← hbox] at hyb
        obtain ⟨⟨F, l⟩, ⟨⟨c₀, hc₀⟩, ⟨q₀, hq₀⟩⟩, hF⟩ :=
          (congrArg RibbonPicture.coupons h.picture).superset
            (show (_, _) ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons from
              ⟨⟨c, rfl⟩, ⟨q, hq⟩, image_mono hbB hyb⟩)
        obtain rfl : (fun p : Icc (0 : ℝ × ℝ) 1 => Y.graph.coupon c₀ p) = F :=
          congrArg Prod.fst hc₀
        have he : e (Y.graph.coupon c₀ q) = X.graph.coupon c q :=
          congrFun (congrArg Prod.fst hF) ⟨q, hq⟩
        have hqB : Y.graph.coupon c₀ q ∉ B := fun hm => hq₀ (hk c₀ q hq _ q₀.2 hm)
        exact disjoint_left.1 (hχ.disjoint_coupon c₀) ⟨q, hq, rfl⟩ (hsat _ hqB (he ▸ hyb))
      strandsAlong_eq := by
        rw [← hbox, h.strandsAlong_image hbB hsat, hχ.strandsAlong_eq, hplace] }
  obtain ⟨G', θ', hm'⟩ := hχ'.exists_isModificationWith_of_weightDegree hX f g hα hfg hW
  obtain ⟨hG', -⟩ := id hm'.isCompatible
  -- the regions off the box
  have hsat' : ∀ p ∉ B, e p ∈ e '' (Bᶜ \ χ '' modificationBox) → p ∈ Bᶜ \ χ '' modificationBox :=
    fun p hp hep => ⟨hp, fun hpb => by
      obtain ⟨q, hq, hqe⟩ := hep
      exact hq.2 (hsat q hq.1 ⟨p, hpb, hqe.symm⟩)⟩
  have hsplit : e '' (Bᶜ \ χ '' modificationBox) = e '' Bᶜ \ e '' (χ '' modificationBox) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_image_of_mem e hq.1, fun hb => hq.2 (hsat q hq.1 hb)⟩
    · rintro ⟨⟨q, hq, rfl⟩, hb⟩
      exact ⟨q, ⟨hq, fun h' => hb (mem_image_of_mem e h')⟩, rfl⟩
  have hout : G'.strandsAlong (𝓡 3) id (e '' (Bᶜ \ χ '' modificationBox)) =
      pushStrand (𝓡 3) e '' G.strandsAlong (𝓡 3) id (Bᶜ \ χ '' modificationBox) := by
    have key : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
        {A T : EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) M} {U V : Set M},
        A.strandsAlong (𝓡 3) id U = T.strandsAlong (𝓡 3) id U → V ⊆ U →
          A.strandsAlong (𝓡 3) id V = T.strandsAlong (𝓡 3) id V := by
      intro M _ _ _ A T U V hAT hVU
      rw [← inter_eq_self_of_subset_right hVU, strandsAlong_inter, strandsAlong_inter, hAT]
    rw [key hm'.strandsAlong_compl (by rw [hsplit, ← hbox]; exact fun x hx => hx.2),
      key hm.strandsAlong_compl (fun x hx => hx.2),
      h.strandsAlong_image (fun x hx => hx.1) hsat']
  have hin : G'.strandsAlong (𝓡 3) id (e '' (χ '' modificationBox)) =
      pushStrand (𝓡 3) e '' G.strandsAlong (𝓡 3) id (χ '' modificationBox) := by
    rw [hm.strandsAlong_box, hplace, hbox, hm'.strandsAlong_box]
  have hall : G'.strandsAlong (𝓡 3) id (e '' Bᶜ) =
      pushStrand (𝓡 3) e '' G.strandsAlong (𝓡 3) id Bᶜ := by
    have hU : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
        (A : EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) M) (U V : Set M),
        A.strandsAlong (𝓡 3) id (U ∪ V) =
          A.strandsAlong (𝓡 3) id U ∪ A.strandsAlong (𝓡 3) id V := by
      intro M _ _ _ A U V
      ext q
      constructor
      · rintro ⟨i, t, ht, hU | hV, rfl⟩
        exacts [.inl ⟨i, t, ht, hU, rfl⟩, .inr ⟨i, t, ht, hV, rfl⟩]
      · rintro (⟨i, t, ht, hU, rfl⟩ | ⟨i, t, ht, hV, rfl⟩)
        exacts [⟨i, t, ht, .inl hU, rfl⟩, ⟨i, t, ht, .inr hV, rfl⟩]
    rw [← sdiff_union_of_subset hbB, Set.image_union, hU, hU, Set.image_union, hout, hin]
  -- the two graphs cover corresponding points
  have himg : ∀ p ∉ B, e p ∈ G'.image → p ∈ G.image := fun p hp hpG => by
    by_cases hb : p ∈ χ '' modificationBox
    · rw [← boxCoordinates_image] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      exact (hm.mem_image_iff hx).2 ((hm'.mem_image_iff hx).1 hpG)
    · have hne : e p ∉ (e ∘ χ) '' modificationBox := fun hb' => hb (hsat p hp (hbox.symm ▸ hb'))
      have hpX : e p ∈ X.graph.image := (hm'.image_diff.subset ⟨hpG, hne⟩).1
      exact (hm.image_diff.superset ⟨(h.mem_image_iff hp).1 hpX, hb⟩).1
  refine ⟨G', hG', θ', hm',
    ⟨h.isLocalDiffeomorphAt, h.positive, Prod.ext (ribbons_map_eq hall) ?_, ?_⟩⟩
  · show ((fun c => (e ∘ c.1, c.2)) '' {c ∈ (RibbonPicture.ofGraph G).coupons |
        ∃ p, c.1 p ∈ Bᶜ}) = {c ∈ (RibbonPicture.ofGraph G').coupons | ∃ p, c.1 p ∈ e '' Bᶜ}
    have hold := congrArg RibbonPicture.coupons h.picture
    rw [coupons_ofGraph, coupons_ofGraph, hm.couponsAlong_eq, hm'.couponsAlong_eq, Set.image_union,
      Set.image_union, image_image, image_image, ← coupons_ofGraph, ← coupons_ofGraph]
    ext c
    constructor
    · rintro ⟨c₀, ⟨hc₀ | ⟨q, hq, rfl⟩, hp⟩, rfl⟩
      · obtain ⟨hc, hp'⟩ := hold.subset ⟨c₀, ⟨hc₀, hp⟩, rfl⟩
        exact ⟨.inl hc, hp'⟩
      · refine ⟨.inr ⟨q, hq, rfl⟩, ?_⟩
        obtain ⟨p, hp⟩ := hp
        exact ⟨p, mem_image_of_mem e hp⟩
    · rintro ⟨hc | ⟨q, hq, rfl⟩, hp⟩
      · obtain ⟨c₀, ⟨hc₀, hp₀⟩, rfl⟩ := hold.superset ⟨hc, hp⟩
        exact ⟨c₀, ⟨.inl hc₀, hp₀⟩, rfl⟩
      · exact ⟨_, ⟨.inr ⟨q, hq, rfl⟩, ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, hχB _⟩⟩, rfl⟩
  · let f' : C(↥(G.image ∪ B)ᶜ, ↥G'.imageᶜ) :=
      ⟨fun p => ⟨e p, fun hp => p.2 (.inl (himg _ (fun h' => p.2 (.inr h')) hp))⟩,
        (ContinuousOn.domRestrict fun x (hx : x ∈ (G.image ∪ B)ᶜ) =>
          (h.isLocalDiffeomorphAt x fun h' => hx (.inr h')).contMDiffAt.continuousAt
            |>.continuousWithinAt).subtype_mk _⟩
    let j : C(↥(G.image ∪ B)ᶜ, ↥G.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨f', j, fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    have key : θ'.comp (singularHomologyMap 1 f') = θ.comp (singularHomologyMap 1 j) := by
      refine hm.hom_ext hB (disjoint_left.2 fun x hx hb => hbB hb hx) (fun j₀ hj₀ z => ?_)
        fun γ hγ => ?_
      · obtain ⟨a₁, a₂, ha₁, ha₂, hag⟩ := hm.agreesOutside
        obtain ⟨b₁, b₂, hb₁, hb₂, hbg⟩ := hm'.agreesOutside
        obtain ⟨fo, jo, hfo, hjo, hom⟩ := h.omega
        let i₁ : C(↥(Y.graph.image ∪ χ '' modificationBox ∪ B)ᶜ,
            ↥(Y.graph.image ∪ χ '' modificationBox)ᶜ) :=
          ⟨fun p => ⟨p, fun hp => p.2 (.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
        let i₂ : C(↥(Y.graph.image ∪ χ '' modificationBox ∪ B)ᶜ, ↥(Y.graph.image ∪ B)ᶜ) :=
          ⟨fun p => ⟨p, fun hp => p.2 (hp.elim (fun h' => .inl (.inl h')) .inr)⟩,
            continuous_subtype_val.subtype_mk _⟩
        let i₃ : C(↥(Y.graph.image ∪ χ '' modificationBox ∪ B)ᶜ,
            ↥(X.graph.image ∪ (e ∘ χ) '' modificationBox)ᶜ) :=
          ⟨fun p => ⟨e p, fun hp => p.2 (hp.elim
              (fun h' => .inl (.inl ((h.mem_image_iff fun h'' => p.2 (.inr h'')).1 h')))
              fun h' => .inl (.inr (hsat p (fun h'' => p.2 (.inr h'')) (hbox.symm ▸ h'))))⟩,
            (ContinuousOn.domRestrict
              fun x (hx : x ∈ (Y.graph.image ∪ χ '' modificationBox ∪ B)ᶜ) =>
              (h.isLocalDiffeomorphAt x fun h' => hx (.inr h')).contMDiffAt.continuousAt
                |>.continuousWithinAt).subtype_mk _⟩
        have e₁ : f'.comp j₀ = b₂.comp i₃ := ContinuousMap.ext fun p => Subtype.ext
          ((congrArg e (hj₀ p)).trans (hb₂ (i₃ p)).symm)
        have e₂ : b₁.comp i₃ = fo.comp i₂ := ContinuousMap.ext fun p => Subtype.ext
          ((hb₁ (i₃ p)).trans (hfo (i₂ p)).symm)
        have e₃ : jo.comp i₂ = a₁.comp i₁ := ContinuousMap.ext fun p => Subtype.ext
          ((hjo (i₂ p)).trans (ha₁ (i₁ p)).symm)
        have e₄ : j.comp j₀ = a₂.comp i₁ := ContinuousMap.ext fun p => Subtype.ext
          ((hj₀ p).trans (ha₂ (i₁ p)).symm)
        simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp, e₁, e₄]
        rw [singularHomologyMap_comp b₂, hbg, ← singularHomologyMap_comp, e₂,
          singularHomologyMap_comp, hom, ← singularHomologyMap_comp, e₃,
          singularHomologyMap_comp a₂, hag, ← singularHomologyMap_comp]
      · simp only [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
        rw [hm.omega_shortLoop (γ := j.comp γ) fun w => hγ w,
          hm'.omega_shortLoop (γ := f'.comp γ) fun w => congrArg e (hγ w)]
    exact DFunLike.congr_fun key z

/-- A modification of the triple off the image of a piece leaves the piece as it was. -/
theorem of_modification (h : IsExteriorMap X Y B e) {χ : E3 → X.manifold.carrier}
    {G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} (hG' : G'.numEnds = 0)
    {θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hm : X.IsModificationWith χ f g G' θ')
    (hd : Disjoint (e '' Bᶜ) (χ '' modificationBox)) :
    IsExteriorMap ⟨X.manifold, G', hG', θ'⟩ Y B e := by
  have hstr : G'.strandsAlong (𝓡 3) id (e '' Bᶜ) = X.graph.strandsAlong (𝓡 3) id (e '' Bᶜ) := by
    have hVU : e '' Bᶜ ⊆ (χ '' modificationBox)ᶜ := fun x hx => disjoint_left.1 hd hx
    rw [← inter_eq_self_of_subset_right hVU, strandsAlong_inter, strandsAlong_inter,
      hm.strandsAlong_compl]
  refine ⟨h.isLocalDiffeomorphAt, h.positive,
    h.picture.trans (Prod.ext (ribbons_restrict_eq_of_strandsAlong_eq hstr).symm ?_), ?_⟩
  · show {c ∈ (RibbonPicture.ofGraph X.graph).coupons | ∃ p, c.1 p ∈ e '' Bᶜ} =
      {c ∈ (RibbonPicture.ofGraph G').coupons | ∃ p, c.1 p ∈ e '' Bᶜ}
    rw [coupons_ofGraph G', hm.couponsAlong_eq, Set.image_union, image_image, ← coupons_ofGraph]
    ext c
    constructor
    · exact fun hc => ⟨.inl hc.1, hc.2⟩
    · rintro ⟨hc | ⟨q, hq, rfl⟩, p, hp⟩
      · exact ⟨hc, p, hp⟩
      · exact absurd ⟨_, drawnCoupons_mem_modificationBox f g hq p, rfl⟩
          (disjoint_left.1 hd hp)
  · obtain ⟨fo, jo, hfo, hjo, hom⟩ := h.omega
    obtain ⟨b₁, b₂, hb₁, hb₂, hbg⟩ := hm.agreesOutside
    let i : C(↥(Y.graph.image ∪ B)ᶜ, ↥(X.graph.image ∪ χ '' modificationBox)ᶜ) :=
      ⟨fun p => ⟨e p, fun hp => hp.elim (fun h' => (fo p).2 ((hfo p).symm ▸ h'))
        fun h' => disjoint_left.1 hd ⟨p, fun h'' => p.2 (.inr h''), rfl⟩ h'⟩,
        ((continuous_subtype_val.comp fo.continuous).congr hfo).subtype_mk _⟩
    refine ⟨b₂.comp i, jo, fun p => hb₂ (i p), hjo, fun z => ?_⟩
    show θ' _ = _
    rw [singularHomologyMap_comp, hbg, ← singularHomologyMap_comp,
      show b₁.comp i = fo from ContinuousMap.ext fun p =>
        Subtype.ext ((hb₁ (i p)).trans (hfo p).symm)]
    exact hom z

end IsExteriorMap

end ColouredTriple

end Canon

end
