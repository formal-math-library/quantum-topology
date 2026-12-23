import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyPoints
import Canon.Other.Proofs.Lemmas.TQFT.Colouring.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SplitHalf
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace
import Mathlib.Topology.Separation.Connected

/-!
# A decorated cobordism is glued from the two sides of a splitting level

The sublevel and the superlevel of a splitting level, with the parts of the graph in them and the
restrictions of a class relative to the base points on the boundary and on the level, are decorated
cobordisms to the surface of the level and from it, and the cobordism is glued from them.

## Main definitions

* `Canon.DecoratedCobordism.IsSplitPart`: the part of a decorated cobordism over a subset.

## Main results

* `Canon.DecoratedCobordism.IsSplit.exists_class`;
* `Canon.DecoratedCobordism.IsSplit.exists_isGluing_of_class`,
  `Canon.DecoratedCobordism.IsSplit.exists_isGluing`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The incoming face is immersed. -/
theorem injective_differential_inFace (x : X.carrier) :
    Injective (differential (𝓡 d) (collarModel d) W.inFace x) := by
  have hi : ContMDiff (𝓡 d) (collarModel d) ∞
      fun x : X.carrier => (x, (0 : EuclideanHalfSpace 1)) := contMDiff_id.prodMk contMDiff_const
  rw [show W.inFace = W.inCollar ∘ fun x => (x, 0) from rfl,
    differential_comp ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
      ((hi x).mdifferentiableAt (by simp))]
  refine (bijective_differential (W.isLocalDiffeomorph_inCollar _) (by simp)).1.comp ?_
  rw [differential, mfderiv_prod_left]
  exact fun u v h => (Prod.mk.inj h).1

/-- The outgoing face is immersed. -/
theorem injective_differential_outFace (y : Y.carrier) :
    Injective (differential (𝓡 d) (collarModel d) W.outFace y) := by
  have hi : ContMDiff (𝓡 d) (collarModel d) ∞
      fun y : Y.carrier => (y, (0 : EuclideanHalfSpace 1)) := contMDiff_id.prodMk contMDiff_const
  rw [show W.outFace = W.outCollar ∘ fun y => (y, 0) from rfl,
    differential_comp ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      ((hi y).mdifferentiableAt (by simp))]
  refine (bijective_differential (W.isLocalDiffeomorph_outCollar _) (by simp)).1.comp ?_
  rw [differential, mfderiv_prod_left]
  exact fun u v h => (Prod.mk.inj h).1

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T A B : DecoratedSurface r} {C : DecoratedCobordism S T}
  {F : DecoratedSurface r} {f : C.Carrier → ℝ} {e : F.surface.carrier → C.Carrier}

/-- `j` embeds `W` onto the subset `s` of `C`, its graph onto the part of the graph there, and its
class is the restriction of the class `c` of the complement of the graph. -/
structure IsSplitPart (c : C.LevelClass F e) (W : DecoratedCobordism A B)
    (j : W.Carrier → C.Carrier) (s : Set C.Carrier) : Prop where
  contMDiff : ContMDiff (collarModel 2) (collarModel 2) ∞ j
  injective : Injective j
  bijective_differential : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) j p)
  isOrientationPreserving : IsOrientationPreserving W.bordism.orientation C.bordism.orientation j
  range_eq : range j = s
  image_eq : j '' W.graph.image = C.graph.image ∩ s
  couponsAlong_eq : W.graph.couponsAlong j = {q ∈ C.graph.couponsAlong id | range q.2 ⊆ s}
  strandsAlong_eq : W.graph.strandsAlong (collarModel 2) j univ =
    C.graph.strandsAlong (collarModel 2) id s
  omega_eq : ∀ (k : C(W.Complement, C.Complement))
    (hk : MapsTo k (Subtype.val ⁻¹' W.basePoints)
      (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint))),
    (∀ p, (k p : C.Carrier) = j p.1) → RelativeCohomologyOne.map k hk c = W.omega

/-- The base points are among those and the ones on the level. -/
theorem mapsTo_levelBasePoints (C : DecoratedCobordism S T) (e : F.surface.carrier → C.Carrier) :
    MapsTo (ContinuousMap.id C.Complement) (Subtype.val ⁻¹' C.basePoints)
      (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint)) :=
  fun _ h => Or.inl h

variable {c : C.LevelClass F e}

private theorem toHomologyHom_levelClass
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega) :
    RelativeCohomologyOne.toHomologyHom c = RelativeCohomologyOne.toHomologyHom C.omega :=
  AddMonoidHom.ext fun a => by
    rw [← hc, RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_id]

/-- The class restricts on the incoming surface to that of the surface. -/
private theorem map_inFace_levelClass
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega)
    {j : C(S.Punctured, C.Complement)} (hj : ∀ x, (j x : C.Carrier) = C.bordism.inFace x)
    (hm : MapsTo j S.baseSet (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint))) :
    RelativeCohomologyOne.map j hm c = S.omega := by
  have hm' : MapsTo j S.baseSet (Subtype.val ⁻¹' C.basePoints) := fun x hx =>
    Or.inl ⟨x, hx, (hj x).symm⟩
  rw [← C.omega_inFace j hm' hj, ← hc, RelativeCohomologyOne.map_map]
  exact RelativeCohomologyOne.map_congr rfl _ _ c

/-- The class restricts on the outgoing surface to that of the surface. -/
private theorem map_outFace_levelClass
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega)
    {j : C(T.Punctured, C.Complement)} (hj : ∀ x, (j x : C.Carrier) = C.bordism.outFace x)
    (hm : MapsTo j T.baseSet (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint))) :
    RelativeCohomologyOne.map j hm c = T.omega := by
  have hm' : MapsTo j T.baseSet (Subtype.val ⁻¹' C.basePoints) := fun x hx =>
    Or.inr ⟨x, hx, (hj x).symm⟩
  rw [← C.omega_outFace j hm' hj, ← hc, RelativeCohomologyOne.map_map]
  exact RelativeCohomologyOne.map_congr rfl _ _ c

namespace IsSplit

/-- The class of a cobordism extends to one relative also to the base points on a splitting
level. -/
theorem exists_class (h : C.IsSplit F f e) :
    ∃ c : C.LevelClass F e,
      RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega := by
  have _ := h.contMDiff_fun
  refine RelativeCohomologyOne.surjective_map_id (fun t ht htc a ha b hb => ?_) _ C.omega
  have hfin : (Subtype.val '' t).Finite :=
    (((finite_range S.basePoint).image _).union ((finite_range T.basePoint).image _)).union
      ((finite_range F.basePoint).image e) |>.subset (image_subset_iff.2 ht)
  have hsub : (Subtype.val '' t).Subsingleton := not_nontrivial_iff.1 fun hn =>
    (htc.image _ continuous_subtype_val.continuousOn).infinite_of_nontrivial hn hfin
  exact Subtype.ext (hsub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb))

/-- On the level the class restricts to that of the surface. -/
theorem map_levelClass (h : C.IsSplit F f e)
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega)
    {j : C(F.Punctured, C.Complement)} (hj : ∀ y, (j y : C.Carrier) = e y)
    (hm : MapsTo j F.baseSet (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint))) :
    RelativeCohomologyOne.map j hm c = F.omega :=
  RelativeCohomologyOne.injective_toHomologyHom_of_joined F.eq_of_joined <|
    AddMonoidHom.ext fun a => (RelativeCohomologyOne.toHomologyHom_map j hm c a).trans
      (by rw [toHomologyHom_levelClass hc]; exact h.omega_param j hj a)

end IsSplit

/-- A strand through the component of a point of a part has a colour of a strand of the part
through that component. -/
private theorem exists_strand_of_curve_mem {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W]
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W} {j : W → C.Carrier} (hj : Injective j) {u : Set C.Carrier}
    (hG : G.strandsAlong (collarModel 2) j univ = C.graph.strandsAlong (collarModel 2) id u)
    {x : W} {s : C.graph.Strand} (hs : CategoryTheory.Projective (C.graph.strandColour s)) {t : ℝ}
    (ht : t ∈ C.graph.domain s) (hu : C.graph.curve s t ∈ u)
    (hm : C.graph.curve s t ∈ j '' connectedComponent x) :
    ∃ e, CategoryTheory.Projective (G.strandColour e) ∧ G.curve e 0 ∈ connectedComponent x := by
  obtain ⟨s', t', ht', -, hq⟩ := hG.superset ⟨s, t, ht, hu, rfl⟩
  have hcs : C.graph.strandColour s = G.strandColour s' := congrArg Prod.fst hq
  refine ⟨s', hcs ▸ hs, ?_⟩
  obtain ⟨q, hq', hqe⟩ := hm
  have hm' : G.curve s' t' ∈ connectedComponent x := by
    have he : j (G.curve s' t') = j q :=
      (congrArg (fun q : UnrolledWeightModule r ×
        TangentBundle (collarModel 2) C.Carrier × _ => q.2.1.proj) hq).symm.trans hqe.symm
    exact hj he ▸ hq'
  have hdc : IsPreconnected (G.domain s') ∧ (0 : ℝ) ∈ G.domain s' := by
    rcases s' with i | i
    exacts [⟨isPreconnected_univ, mem_univ _⟩,
      ⟨isPreconnected_Icc, left_mem_Icc.2 zero_le_one⟩]
  rw [connectedComponent_eq hm']
  exact (hdc.1.image _ (G.contMDiffOn_curve s').continuousOn).subset_connectedComponent
    ⟨t', ht', rfl⟩ ⟨0, hdc.2, rfl⟩

/-- A loop off the graph in the component of a point of a part comes from one there. -/
private theorem exists_loop_of_mem {W : Type} [TopologicalSpace W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W]
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W} {j : W → C.Carrier} (hj : Continuous j) (hi : Injective j)
    {u : Set C.Carrier} (hG : j '' G.image = C.graph.image ∩ u) {x : W}
    (k : C(↥G.imageᶜ, C.Complement)) (hk : ∀ p, (k p : C.Carrier) = j p.1)
    (γ : C(Circle, C.Complement)) (hγ : ∀ w, (γ w : C.Carrier) ∈ j '' connectedComponent x) :
    ∃ δ : C(Circle, ↥G.imageᶜ), (δ 1 : W) ∈ connectedComponent x ∧ k.comp δ = γ := by
  choose q hq hqe using hγ
  have hqc : Continuous q := (hj.isClosedEmbedding hi).isInducing.continuous_iff.2
    ((continuous_subtype_val.comp γ.continuous).congr fun w => (hqe w).symm)
  refine ⟨⟨fun w => ⟨q w, fun hw => (γ w).2 ((hG.subset ⟨q w, hw, hqe w⟩).1)⟩,
    hqc.subtype_mk _⟩, hq 1, ?_⟩
  exact ContinuousMap.ext fun w => Subtype.ext ((hk _).trans (hqe w))

/-- What is connected in a compact part is the image of what is connected there. -/
private theorem connectedComponentIn_range_subset {W M : Type} [TopologicalSpace W]
    [CompactSpace W] [TopologicalSpace M] [T2Space M] {j : W → M} (hj : Continuous j)
    (hi : Injective j) (x : W) :
    connectedComponentIn (range j) (j x) ⊆ j '' connectedComponent x := by
  intro p hp
  obtain ⟨q, rfl⟩ := connectedComponentIn_subset _ _ hp
  exact ⟨q, (isPreconnected_connectedComponentIn.preimage_of_isClosedMap hi
    (hj.isClosedEmbedding hi).isClosedMap (connectedComponentIn_subset _
      _)).subset_connectedComponent
      (mem_connectedComponentIn (mem_range_self x)) hp, rfl⟩

/-- The incoming part of a split cobordism, with the restriction of a class. -/
private theorem IsSplit.exists_inPart (h : C.IsSplit F f e)
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega)
    (P : C.bordism.Piece S.surface F.surface) (hP : P.carrier = {x | f x ≤ 0})
    (hPin : ∀ x, P.inMap (x, 0) = C.bordism.inFace x) (hPout : ∀ y, P.outMap (y, 0) = e y)
    (w : ℤ) :
    ∃ (W : DecoratedCobordism S F) (j : W.Carrier → C.Carrier),
      W.weight = w ∧ W.bordism = P.toBordism ∧ C.IsSplitPart c W j {x | f x ≤ 0} ∧
      (∀ x, j (W.bordism.inFace x) = C.bordism.inFace x) ∧
      ∀ y, j (W.bordism.outFace y) = e y := by
  set B : Bordism S.surface F.surface := P.toBordism
  let j : B.carrier → C.Carrier := P.val
  have hjs : ContMDiff (collarModel 2) (collarModel 2) ∞ j := P.contMDiff_val
  have hji : Injective j := P.val_injective
  have hjb : ∀ q, Bijective (differential (collarModel 2) (collarModel 2) j q) :=
    P.bijective_differential_val
  have hjo : IsOrientationPreserving B.orientation C.bordism.orientation j :=
    P.isOrientationPreserving_val
  have hjr : range j = {x | f x ≤ 0} := P.range_val.trans hP
  have hjin : ∀ x, j (B.inFace x) = C.bordism.inFace x := hPin
  have hjf : ∀ y, j (B.outFace y) = e y := hPout
  have hjin' : j ∘ B.inFace = C.bordism.inFace := funext hjin
  have hbd : (collarModel 2).boundary B.carrier = range B.inFace ∪ range B.outFace := by
    rw [B.boundary_eq]
    ext q
    constructor
    · rintro (⟨⟨x, z⟩, (rfl : z = 0), rfl⟩ | ⟨⟨y, z⟩, (rfl : z = 0), rfl⟩)
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      exacts [Or.inl ⟨(x, 0), rfl, rfl⟩, Or.inr ⟨(y, 0), rfl, rfl⟩]
  obtain ⟨G, E, hends, hGbd, hGimg, hGc, hGs, hGmer⟩ := exists_halfGraph (A := S) (g := f)
    h.contMDiff_fun h.contMDiff_param h.injective_param h.range_param h.image_inter
    h.coupon_ne_zero (fun i s t ht hst => ⟨(h.crossing i s t ht hst).1,
      right_ne_zero_of_mul (h.crossing i s t ht hst).2.1.ne', (h.crossing i s t ht hst).2.2⟩)
    hjs hji hjb hjo hjr B.contMDiff_outFace hjf B.contMDiff_inFace B.injective_inFace
    (by rw [hjin']; exact C.bordism.injective_differential_inFace)
    (fun x => by rw [hjin]; exact h.inFace_neg x) hbd
    (fun x => by rw [hjin]; exact C.bordism.inFace_mem_boundary x)
    (fun q hq => by
      rcases C.bordism.boundary_eq.le hq with ⟨⟨x, z⟩, (rfl : z = 0), hx⟩ |
        ⟨⟨y, z⟩, (rfl : z = 0), hy⟩
      · exact ⟨x, hji ((hjin x).trans hx)⟩
      · exact absurd ((congrArg f hy).trans_le (hjr.subset ⟨q, rfl⟩)) (h.outFace_pos y).not_ge)
    (fun i b k hk hle => by
      have hm := C.isMarkedEnd i b k hk
      rcases hek : C.endEquiv k with p | p <;> rw [hek] at hm
      · exact ⟨p, hjin'.symm ▸ hm.1⟩
      · exact absurd ((congrArg f hm.1.2.1).symm.trans_le hle) (h.outFace_pos _).not_ge)
    (fun x => by
      rw [hjin]
      refine ⟨fun hx => by_contra fun hn => C.inFace_notMem_image hn hx, fun hx => ?_⟩
      exact (C.image_inter_boundary.superset (Or.inl ⟨x, hx, rfl⟩)).1)
    (fun p => by
      obtain ⟨⟨i, b⟩, hib⟩ := C.graph.endpoint.surjective (Sum.inr (C.endEquiv.symm (Sum.inl p)))
      refine ⟨i, b, _, hib, ?_⟩
      have hm := C.isMarkedEnd i b _ hib
      rw [C.endEquiv.apply_symm_apply] at hm
      exact hm.1.2.1.trans (hjin _).symm)
  have hmem : ∀ q, j q ∈ C.graph.image → q ∈ G.image := fun q hq => by
    obtain ⟨q', hq', hqq⟩ := hGimg.superset ⟨hq, hjr.subset ⟨q, rfl⟩⟩
    exact hji hqq ▸ hq'
  let k : C(↥G.imageᶜ, C.Complement) := ⟨fun q => ⟨j q.1, fun hq => q.2 (hmem _ hq)⟩,
    (hjs.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k
      (Subtype.val ⁻¹' (B.inFace '' range S.basePoint ∪ B.outFace '' range F.basePoint))
      (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint)) := by
    rintro q (⟨x, hx, hxq⟩ | ⟨y, hy, hyq⟩)
    · exact Or.inl (Or.inl ⟨x, hx, (hjin x).symm.trans (congrArg j hxq)⟩)
    · exact Or.inr ⟨y, hy, (hjf y).symm.trans (congrArg j hyq)⟩
  have hval : ∀ γ : C(Circle, ↥G.imageᶜ),
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map k hk c)
        (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass (k.comp γ)) := fun γ => by
    rw [RelativeCohomologyOne.toHomologyHom_map, toHomologyHom_levelClass hc,
      singularHomologyMap_loopHomologyClass]
  let W : DecoratedCobordism S F := {
    bordism := B
    weight := w
    graph := G
    endEquiv := E
    isMarkedEnd := fun i b n hn => by
      have hE := hends i b n hn
      rcases hEn : E n with p | q <;> rw [hEn] at hE
      · obtain ⟨hm, hbc⟩ := hE
        refine ⟨hm, ?_⟩
        obtain ⟨⟨i', b'⟩, hib⟩ :=
          C.graph.endpoint.surjective (Sum.inr (C.endEquiv.symm (Sum.inl p)))
        have hm' := C.isMarkedEnd i' b' _ hib
        rw [C.endEquiv.apply_symm_apply] at hm'
        rw [hbc i' b' _ hib (hm'.1.2.1.trans (hjin _).symm)]
        exact hm'.2
      · obtain ⟨hm, s, t, ht, hst, hb⟩ := hE
        refine ⟨hm, ?_⟩
        have hd := (h.crossing q s t ht hst).2.1
        rcases Bool.eq_false_or_eq_true (F.sign q) with hs | hs <;>
          rw [hs] at hd ⊢ <;> simp at hd ⊢
        · exact hb.2 hd
        · exact fun h0 => lt_asymm hd (hb.1 h0)
    image_inter_boundary := hGbd
    omega := RelativeCohomologyOne.map k hk c
    omega_inFace := fun φ hφ hφe => by
      rw [RelativeCohomologyOne.map_map]
      exact map_inFace_levelClass hc (fun x => (congrArg j (hφe x)).trans (hjin x)) _
    omega_outFace := fun φ hφ hφe => by
      rw [RelativeCohomologyOne.map_map]
      exact h.map_levelClass hc (fun y => (congrArg j (hφe y)).trans (hjf y)) _
    omega_meridian := fun s γ hγ => by
      rw [hval]
      exact hGmer k (fun _ => rfl) s γ hγ
    admissible := fun x hx => by
      have hsub := connectedComponentIn_range_subset hjs.continuous hji x
      rw [hjr] at hsub
      rcases h.admissible (j x) (hjr.subset ⟨x, rfl⟩) (disjoint_left.2 fun p hp ⟨z, hz⟩ => by
        obtain ⟨q, hq, hqp⟩ := hsub hp
        exact disjoint_left.1 hx hq ⟨z, hji ((hjin z).trans (hz.trans hqp.symm))⟩) with
        ⟨s, hs, t, ht, hmc⟩ | ⟨γ, hγ, hne⟩
      · exact Or.inl (exists_strand_of_curve_mem hji hGs hs ht
          (connectedComponentIn_subset _ _ hmc) (hsub hmc))
      · obtain ⟨δ, hδ, hkδ⟩ := exists_loop_of_mem hjs.continuous hji hGimg k (fun _ => rfl) γ
          fun w => hsub (hγ w)
        exact Or.inr ⟨δ, hδ, fun m => by rw [hval, hkδ]; exact hne m⟩ }
  exact ⟨W, j, rfl, rfl, ⟨hjs, hji, hjb, hjo, hjr, hGimg, hGc, hGs, fun k' hk' hk'j =>
    RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q => Subtype.ext (hk'j q)) hk' hk c⟩,
    hjin, hjf⟩

/-- The outgoing part of a split cobordism, with the restriction of a class and weight zero. -/
private theorem IsSplit.exists_outPart (h : C.IsSplit F f e)
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega)
    (P : C.bordism.Piece F.surface T.surface) (hP : P.carrier = {x | 0 ≤ f x})
    (hPin : ∀ y, P.inMap (y, 0) = e y) (hPout : ∀ z, P.outMap (z, 0) = C.bordism.outFace z) :
    ∃ (N : DecoratedCobordism F T) (j : N.Carrier → C.Carrier),
      N.weight = 0 ∧ N.bordism = P.toBordism ∧ C.IsSplitPart c N j {x | 0 ≤ f x} ∧
      (∀ y, j (N.bordism.inFace y) = e y) ∧
      ∀ z, j (N.bordism.outFace z) = C.bordism.outFace z := by
  set B : Bordism F.surface T.surface := P.toBordism
  let j : B.carrier → C.Carrier := P.val
  have hjs : ContMDiff (collarModel 2) (collarModel 2) ∞ j := P.contMDiff_val
  have hji : Injective j := P.val_injective
  have hjb : ∀ q, Bijective (differential (collarModel 2) (collarModel 2) j q) :=
    P.bijective_differential_val
  have hjo : IsOrientationPreserving B.orientation C.bordism.orientation j :=
    P.isOrientationPreserving_val
  have hjr : range j = {x | 0 ≤ f x} := P.range_val.trans hP
  have hjf : ∀ y, j (B.inFace y) = e y := hPin
  have hjout : ∀ z, j (B.outFace z) = C.bordism.outFace z := hPout
  have hjout' : j ∘ B.outFace = C.bordism.outFace := funext hjout
  have hbd : (collarModel 2).boundary B.carrier = range B.outFace ∪ range B.inFace := by
    rw [B.boundary_eq]
    ext q
    constructor
    · rintro (⟨⟨x, z⟩, (rfl : z = 0), rfl⟩ | ⟨⟨y, z⟩, (rfl : z = 0), rfl⟩)
      exacts [Or.inr ⟨x, rfl⟩, Or.inl ⟨y, rfl⟩]
    · rintro (⟨y, rfl⟩ | ⟨x, rfl⟩)
      exacts [Or.inr ⟨(y, 0), rfl, rfl⟩, Or.inl ⟨(x, 0), rfl, rfl⟩]
  have hneg : ∀ x v, differential (collarModel 2) 𝓘(ℝ, ℝ) (-f) x v =
      -(differential (collarModel 2) 𝓘(ℝ, ℝ) f x v : ℝ) := fun x v => by
    rw [differential, mfderiv_neg]
    rfl
  have hzero : (-f) ⁻¹' {0} = f ⁻¹' {0} := by ext x; simp
  have hsub : {x | (-f) x ≤ 0} = {x | 0 ≤ f x} := by ext x; simp
  obtain ⟨G, E, hends, hGbd, hGimg, hGc, hGs, hGmer⟩ := exists_halfGraph (A := T) (g := -f)
    h.contMDiff_fun.neg h.contMDiff_param h.injective_param (hzero.symm ▸ h.range_param)
    (hzero.symm ▸ h.image_inter) (fun k q hq => neg_ne_zero.2 (h.coupon_ne_zero k q hq))
    (fun i s t ht hst => ⟨(h.crossing i s t ht hst).1,
      by rw [hneg]; exact neg_ne_zero.2 (right_ne_zero_of_mul (h.crossing i s t ht hst).2.1.ne'),
      (h.crossing i s t ht hst).2.2⟩)
    hjs hji hjb hjo (hjr.trans hsub.symm) B.contMDiff_inFace hjf B.contMDiff_outFace
    B.injective_outFace
    (by rw [hjout']; exact C.bordism.injective_differential_outFace)
    (fun z => by rw [hjout]; exact neg_neg_of_pos (h.outFace_pos z)) hbd
    (fun z => by rw [hjout]; exact C.bordism.outFace_mem_boundary z)
    (fun q hq => by
      rcases C.bordism.boundary_eq.le hq with ⟨⟨x, z⟩, (rfl : z = 0), hx⟩ |
        ⟨⟨y, z⟩, (rfl : z = 0), hy⟩
      · exact absurd ((hjr.subset ⟨q, rfl⟩ : 0 ≤ f (j q)).trans (congrArg f hx).ge)
          (h.inFace_neg x).not_ge
      · exact ⟨y, hji ((hjout y).trans hy)⟩)
    (fun i b k hk hle => by
      have hm := C.isMarkedEnd i b k hk
      rcases hek : C.endEquiv k with p | p <;> rw [hek] at hm
      · exact absurd ((neg_nonpos.1 hle).trans (congrArg f hm.1.2.1).le) (h.inFace_neg _).not_ge
      · exact ⟨p, hjout'.symm ▸ hm.1⟩)
    (fun z => by
      rw [hjout]
      refine ⟨fun hz => by_contra fun hn => C.outFace_notMem_image hn hz, fun hz => ?_⟩
      exact (C.image_inter_boundary.superset (Or.inr ⟨z, hz, rfl⟩)).1)
    (fun p => by
      obtain ⟨⟨i, b⟩, hib⟩ := C.graph.endpoint.surjective (Sum.inr (C.endEquiv.symm (Sum.inr p)))
      refine ⟨i, b, _, hib, ?_⟩
      have hm := C.isMarkedEnd i b _ hib
      rw [C.endEquiv.apply_symm_apply] at hm
      exact hm.1.2.1.trans (hjout _).symm)
  rw [hsub] at hGimg hGc hGs
  have hmem : ∀ q, j q ∈ C.graph.image → q ∈ G.image := fun q hq => by
    obtain ⟨q', hq', hqq⟩ := hGimg.superset ⟨hq, hjr.subset ⟨q, rfl⟩⟩
    exact hji hqq ▸ hq'
  let k : C(↥G.imageᶜ, C.Complement) := ⟨fun q => ⟨j q.1, fun hq => q.2 (hmem _ hq)⟩,
    (hjs.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k
      (Subtype.val ⁻¹' (B.inFace '' range F.basePoint ∪ B.outFace '' range T.basePoint))
      (Subtype.val ⁻¹' (C.basePoints ∪ e '' range F.basePoint)) := by
    rintro q (⟨y, hy, hyq⟩ | ⟨z, hz, hzq⟩)
    · exact Or.inr ⟨y, hy, (hjf y).symm.trans (congrArg j hyq)⟩
    · exact Or.inl (Or.inr ⟨z, hz, (hjout z).symm.trans (congrArg j hzq)⟩)
  have hval : ∀ γ : C(Circle, ↥G.imageᶜ),
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map k hk c)
        (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass (k.comp γ)) := fun γ => by
    rw [RelativeCohomologyOne.toHomologyHom_map, toHomologyHom_levelClass hc,
      singularHomologyMap_loopHomologyClass]
  let N : DecoratedCobordism F T := {
    bordism := B
    weight := 0
    graph := G
    endEquiv := E.trans (Equiv.sumComm _ _)
    isMarkedEnd := fun i b n hn => by
      have hE := hends i b n hn
      show Sum.elim _ _ (Equiv.sumComm _ _ (E n))
      rcases hEn : E n with p | q <;> rw [hEn] at hE
      · obtain ⟨hm, hbc⟩ := hE
        refine ⟨hm, ?_⟩
        obtain ⟨⟨i', b'⟩, hib⟩ :=
          C.graph.endpoint.surjective (Sum.inr (C.endEquiv.symm (Sum.inr p)))
        have hm' := C.isMarkedEnd i' b' _ hib
        rw [C.endEquiv.apply_symm_apply] at hm'
        rw [hbc i' b' _ hib (hm'.1.2.1.trans (hjout _).symm)]
        exact hm'.2
      · obtain ⟨hm, s, t, ht, hst, hb⟩ := hE
        refine ⟨hm, ?_⟩
        have hd := (h.crossing q s t ht hst).2.1
        rw [hneg] at hb
        rcases Bool.eq_false_or_eq_true (F.sign q) with hs | hs <;>
          rw [hs] at hd ⊢ <;> simp at hd hb ⊢
        · rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
          · exact absurd (hb.1 rfl) (not_lt.2 hd.le)
          · rfl
        · intro h1
          exact absurd ((hb.2 hd).symm.trans h1) (by decide)
    image_inter_boundary := hGbd.trans (union_comm _ _)
    omega := RelativeCohomologyOne.map k hk c
    omega_inFace := fun φ hφ hφe => by
      rw [RelativeCohomologyOne.map_map]
      exact h.map_levelClass hc (fun y => (congrArg j (hφe y)).trans (hjf y)) _
    omega_outFace := fun φ hφ hφe => by
      rw [RelativeCohomologyOne.map_map]
      exact map_outFace_levelClass hc (fun z => (congrArg j (hφe z)).trans (hjout z)) _
    omega_meridian := fun s γ hγ => by
      rw [hval]
      exact hGmer k (fun _ => rfl) s γ hγ
    admissible := fun x hx => by
      have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
        inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
      have := ChartedSpace.locallyConnectedSpace
        (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) C.Carrier
      have hpos : j '' connectedComponent x ⊆ {p | 0 < f p} := by
        rintro _ ⟨p, hp, rfl⟩
        refine lt_of_le_of_ne (show 0 ≤ f (j p) from hjr.subset ⟨p, rfl⟩) fun h0 => ?_
        obtain ⟨y, hy⟩ := h.range_param.superset h0.symm
        exact disjoint_left.1 hx hp ⟨y, hji ((hjf y).trans hy)⟩
      have heq : j '' connectedComponent x = connectedComponentIn {p | 0 < f p} (j x) :=
        subset_antisymm ((isPreconnected_connectedComponent.image _
          hjs.continuous.continuousOn).subset_connectedComponentIn
            ⟨x, mem_connectedComponent, rfl⟩ hpos) fun p hp => by
          refine connectedComponentIn_range_subset hjs.continuous hji x
            (connectedComponentIn_mono _ (fun q (hq : 0 < f q) => hjr.superset hq.le) hp)
      have hclopen : IsClopen (j '' connectedComponent x) :=
        ⟨(isClosed_connectedComponent.isCompact.image hjs.continuous).isClosed,
          heq ▸ (isOpen_lt continuous_const h.contMDiff_fun.continuous).connectedComponentIn⟩
      have hcomp : connectedComponent (j x) ⊆ j '' connectedComponent x :=
        hclopen.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩
      rcases C.admissible (j x) (disjoint_left.2 fun p hp ⟨z, hz⟩ =>
          (h.inFace_neg z).not_gt ((congrArg f hz).symm ▸ hpos (hcomp hp))) with
        ⟨s, hs, hs0⟩ | ⟨γ, hγ, hne⟩
      · refine Or.inl (exists_strand_of_curve_mem hji hGs hs ?_
          (show 0 ≤ f _ from le_of_lt (hpos (hcomp hs0))) (hcomp hs0))
        rcases s with i | i
        exacts [mem_univ _, left_mem_Icc.2 zero_le_one]
      · have hc' : ∀ w, (γ w : C.Carrier) ∈ j '' connectedComponent x := fun w => hcomp <| by
          rw [connectedComponent_eq hγ]
          exact (isPreconnected_range (continuous_subtype_val.comp γ.continuous)
            ).subset_connectedComponent ⟨1, rfl⟩ ⟨w, rfl⟩
        obtain ⟨δ, hδ, hkδ⟩ := exists_loop_of_mem hjs.continuous hji hGimg k (fun _ => rfl) γ hc'
        exact Or.inr ⟨δ, hδ, fun m => by rw [hval, hkδ]; exact hne m⟩ }
  exact ⟨N, j, rfl, rfl, ⟨hjs, hji, hjb, hjo, hjr, hGimg, hGc, hGs, fun k' hk' hk'j =>
    RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q => Subtype.ext (hk'j q)) hk' hk c⟩,
    hjf, hjout⟩

/-- A split cobordism is glued from its part below the level and its part above it, of weight zero,
with the restrictions of any class relative also to the base points on the level that restricts to
its class. -/
theorem IsSplit.exists_isGluing_of_class (h : C.IsSplit F f e)
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (mapsTo_levelBasePoints C e) c = C.omega) :
    ∃ (W : DecoratedCobordism S F) (N : DecoratedCobordism F T) (j₁ : W.Carrier → C.Carrier)
      (j₂ : N.Carrier → C.Carrier), N.weight = 0 ∧ IsGluing W N C ∧
      C.IsSplitPart c W j₁ {x | f x ≤ 0} ∧ C.IsSplitPart c N j₂ {x | 0 ≤ f x} ∧
      (∀ y, j₁ (W.bordism.outFace y) = e y) ∧ (∀ y, j₂ (N.bordism.inFace y) = e y) ∧
      ∀ x, j₁ (W.bordism.inFace x) = C.bordism.inFace x := by
  obtain ⟨P, Q, hP, hQ, hPin, hPout, hQin, hQout⟩ := C.bordism.exists_levelPieces
    h.contMDiff_fun h.inFace_neg h.outFace_pos h.contMDiff_param h.injective_param
    h.injective_differential h.range_param h.differential_ne_zero h.outward
  obtain ⟨N, j₂, hN, hNb, hN', hN₀, hN₁⟩ := h.exists_outPart hc Q hQ hQin hQout
  obtain ⟨W, j₁, hW, hWb, hW', hW₁, hW₀⟩ := h.exists_inPart hc P hP hPin hPout
    (C.weight + maslovIndex F.surface.cupForm (P.toBordism.pushLagrangian S.lagrangian)
      F.lagrangian (Q.toBordism.pullLagrangian T.lagrangian))
  refine ⟨W, N, j₁, j₂, hN, ⟨?_, j₁, j₂,
    ⟨hW'.contMDiff, hW'.injective, fun p => (hW'.bijective_differential p).1,
      hW'.isOrientationPreserving⟩,
    ⟨hN'.contMDiff, hN'.injective, fun p => (hN'.bijective_differential p).1,
      hN'.isOrientationPreserving⟩, ?_, ?_, fun y => (hW₀ y).trans (hN₀ y).symm, hW₁, hN₁,
    ?_, ?_, ?_, ?_⟩, hW', hN', hW₀, hN₀, hW₁⟩
  · rw [hW, hN, hWb, hNb]
    ring
  · rw [hW'.range_eq, hN'.range_eq]
    exact eq_univ_of_forall fun x => (le_total (f x) 0).imp id id
  · rw [hW'.range_eq, hN'.range_eq]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨y, rfl⟩ := h.range_param.superset (le_antisymm hx hx' : f x = 0)
      exact ⟨_, ⟨y, rfl⟩, hW₀ y⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      have h0 : f (j₁ (W.bordism.outFace y)) = 0 := by
        rw [hW₀]; exact h.range_param.subset ⟨y, rfl⟩
      exact ⟨h0.le, h0.ge⟩
  · rw [hW'.image_eq, hN'.image_eq, ← inter_union_distrib_left,
      show ({x | f x ≤ 0} ∪ {x | 0 ≤ f x} : Set C.Carrier) = univ from
        eq_univ_of_forall fun x => le_total (f x) 0, inter_univ]
  · rw [hW'.couponsAlong_eq, hN'.couponsAlong_eq]
    refine subset_antisymm (fun q hq => ?_) (union_subset (fun q hq => hq.1) fun q hq => hq.1)
    have hq' := hq
    obtain ⟨k, rfl⟩ := hq'
    refine or_iff_not_imp_left.2 fun hn => ⟨hq, ?_⟩
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Icc (0 : ℝ × ℝ) 1, 0 < f (C.graph.coupon k v) := by
      by_contra! hall
      exact hn ⟨hq, range_subset_iff.2 hall⟩
    by_contra hu
    have hconn : IsPreconnected ((fun p => f (C.graph.coupon k p)) '' Icc (0 : ℝ × ℝ) 1) :=
      (show IsPreconnected (Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) by
        rw [← Icc_prod_Icc]; exact isPreconnected_Icc.prod isPreconnected_Icc).image _
        (h.contMDiff_fun.continuous.comp (C.graph.smooth_coupon k).continuous).continuousOn
    obtain ⟨p, hp, hp0⟩ := hconn.Icc_subset ⟨u.1, u.2, rfl⟩ ⟨v.1, v.2, rfl⟩
      (show (0 : ℝ) ∈ Icc _ _ from ⟨(not_le.1 hu).le, hv.le⟩)
    exact h.coupon_ne_zero k p hp hp0
  · rw [hW'.strandsAlong_eq, hN'.strandsAlong_eq]
    ext q
    constructor
    · rintro ⟨s, t, ht, -, hq⟩
      exact (le_total (f (C.graph.curve s t)) 0).imp (fun hl => ⟨s, t, ht, hl, hq⟩)
        fun hl => ⟨s, t, ht, hl, hq⟩
    · rintro (⟨s, t, ht, -, hq⟩ | ⟨s, t, ht, -, hq⟩) <;> exact ⟨s, t, ht, mem_univ _, hq⟩
  · have hset : j₁ '' (W.bordism.outFace '' range F.basePoint) = e '' range F.basePoint :=
      (image_image _ _ _).trans (image_congr fun y _ => hW₀ y)
    suffices key : ∀ s : Set C.Carrier, s = e '' range F.basePoint →
        ∃ c : RelativeCohomologyOne C.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (Subtype.val ⁻¹' (C.basePoints ∪ s)),
        (∃ f h, (∀ p : W.Complement, (f p : C.Carrier) = j₁ p.1) ∧
          RelativeCohomologyOne.map (s := Subtype.val ⁻¹' W.basePoints) f h c = W.omega) ∧
        (∃ f h, (∀ p : N.Complement, (f p : C.Carrier) = j₂ p.1) ∧
          RelativeCohomologyOne.map (s := Subtype.val ⁻¹' N.basePoints) f h c = N.omega) ∧
        RelativeCohomologyOne.map (ContinuousMap.id _)
          (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id C.Complement)
            (Subtype.val ⁻¹' C.basePoints) _) c = C.omega from key _ hset
    rintro _ rfl
    have hmem₁ : ∀ p : W.Complement, j₁ p.1 ∉ C.graph.image := fun p hp => p.2 <| by
      obtain ⟨q, hq, hqp⟩ := hW'.image_eq.superset ⟨hp, hW'.range_eq.subset ⟨p.1, rfl⟩⟩
      exact hW'.injective hqp ▸ hq
    have hmem₂ : ∀ p : N.Complement, j₂ p.1 ∉ C.graph.image := fun p hp => p.2 <| by
      obtain ⟨q, hq, hqp⟩ := hN'.image_eq.superset ⟨hp, hN'.range_eq.subset ⟨p.1, rfl⟩⟩
      exact hN'.injective hqp ▸ hq
    refine ⟨c, ?_, ?_, hc⟩
    · refine ⟨⟨fun p => ⟨j₁ p.1, hmem₁ p⟩,
        (hW'.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ => rfl,
        hW'.omega_eq _ _ fun _ => rfl⟩
      rintro p (⟨x, hx, hxp⟩ | ⟨y, hy, hyp⟩)
      · exact Or.inl (Or.inl ⟨x, hx, (hW₁ x).symm.trans (congrArg j₁ hxp)⟩)
      · exact Or.inr ⟨y, hy, (hW₀ y).symm.trans (congrArg j₁ hyp)⟩
    · refine ⟨⟨fun p => ⟨j₂ p.1, hmem₂ p⟩,
        (hN'.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ => rfl,
        hN'.omega_eq _ _ fun _ => rfl⟩
      rintro p (⟨y, hy, hyp⟩ | ⟨z, hz, hzp⟩)
      · exact Or.inr ⟨y, hy, (hN₀ y).symm.trans (congrArg j₂ hyp)⟩
      · exact Or.inl (Or.inr ⟨z, hz, (hN₁ z).symm.trans (congrArg j₂ hzp)⟩)

/-- A split cobordism is glued from a cobordism to the surface and one of weight zero from it. -/
theorem IsSplit.exists_isGluing (h : C.IsSplit F f e) :
    ∃ (W : DecoratedCobordism S F) (N : DecoratedCobordism F T),
      N.weight = 0 ∧ IsGluing W N C := by
  obtain ⟨c, hc⟩ := h.exists_class
  obtain ⟨W, N, -, -, hN, hg, -⟩ := h.exists_isGluing_of_class hc
  exact ⟨W, N, hN, hg⟩

end DecoratedCobordism

end Canon

end
