import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Definition
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BasisCriterion
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketInvariance
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorDiagram
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.SkeinMap
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTransport
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowInvariance

/-!
# From a bracket on regular shadows to the basis of multicurves

The bracket built on a base of crossingless links satisfies the two skein relations and does not
see numbering and direction, and window moves leave it alone. So it gives a linear map out of the
skein module, and on the base value the coordinates in the framed lifts of diagrams.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {R : Type*} [CommRing R] {A : Rˣ}
  {w : TurnForms o} {G : Type*} [AddCommGroup G] [Module R G] {b : FramedLink J M → G}

namespace FramedLink

variable (hF : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
include hF hps

/-- Every crossing has a crossing window in any neighbourhood. -/
lemma exists_crossingWindow_subset (w : TurnForms o) {L : FramedLink J M}
    (hr : L.IsRegularShadow I p) {x : F} (hx : x ∈ L.shadowCrossings p) {N : Set F}
    (hN : N ∈ nhds x) :
    ∃ U : FibreWindow I o p, U.base 0 = x ∧ range U.base ⊆ N ∧ U.IsCrossingWindow L := by
  obtain ⟨W, LA, LB, h0, hWN, h⟩ := FibreWindow.exists_isResolution hF hps w hr hx hN
  obtain ⟨U, hU0, hUW, hU, -⟩ := h.exists_crossingWindow
  exact ⟨U, hU0.trans h0, hUW.trans hWN, hU⟩

omit [T2Space F] [T2Space M] hF in
/-- The vertically framed circle of a window makes no half turn. -/
lemma halfTurns_map_unitCircleLink (W : FibreWindow I o p) :
    halfTurns I w p (unitCircleLink.map W.isPositiveEmbedding.2.1 W.isPositiveEmbedding.1.injective
      fun q => (W.isPositiveEmbedding.bijective_mfderiv q).injective) = 0 := by
  have hvert : Closure.IsVertical unitCircleLink := Closure.isVertical_roundCircles
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [framingTurn, angleChange_of_const (z := (1 : Circle)) fun t _ => ?_]
  · simp
  refine turnValue_eq_one hps.isLineFibred (a := 0) (Eq.trans ?_ (zero_smul ℝ _).symm)
  show differential J I p (W.space (unitCircleLink.band i t).proj)
    (differential (𝓡 3) J W.space _ (unitCircleLink.band i t).2) = 0
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hP : ∀ q, differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q (vertical : EuclideanSpace ℝ (Fin 3)) =
      (0 : ℝ × ℝ) := fun q => by
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q vertical = 0
    rw [mfderiv_eq_fderiv, show planeProj = ⇑P from rfl, P.fderiv]
    exact (show P vertical = 0 from Prod.ext (by simp [P, vertical]) (by simp [P, vertical]))
  have key : ∀ q, differential J I p (W.space q)
      (differential (𝓡 3) J W.space q (vertical : EuclideanSpace ℝ (Fin 3))) = (0 : E) := fun q =>
    (W.differential_space hps.isLineFibred q vertical).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _) (hP q)).trans (_root_.map_zero _))
  rw [hvert i t]
  exact key _

namespace IsBracketBaseOn

variable {O : Set F} (hb : IsBracketBaseOn I A w p O b) (hO : IsOpen O)
include hb hO

/-- The bracket on an open set only sees the framed points. -/
theorem bracketOn_eq_of_support_eq {L L' : FramedLink J M} (hr : L.IsRegularShadow I p)
    (hLO : L.shadowCrossings p ⊆ O) (h : L.support = L'.support) :
    bracketOn I A w p O b L = bracketOn I A w p O b L' := by
  have himg : L'.image = L.image := by rw [image, image, h]
  exact (hb.bracketOn_eq_of_image_eq hF hps hO hr hLO himg
    (halfTurns_eq_of_support_eq hps.isLineFibred h.symm hr.immersed)).symm

/-- The bracket on an open set obeys the circle law in a window there that is free of the link. -/
theorem bracketOn_trivialCircle {W : FibreWindow I o p} (hWO : range W.base ⊆ O)
    {L L' : FramedLink J M} (hLO : L.shadowCrossings p ⊆ O)
    (hd : Disjoint L.image (range W.space)) (h : AgreesWith W.space L.support unknotModel L')
    (hr : L.IsRegularShadow I p) (hr' : L'.IsRegularShadow I p) :
    bracketOn I A w p O b L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • bracketOn I A w p O b L := by
  set C := unitCircleLink.map W.isPositiveEmbedding.2.1 W.isPositiveEmbedding.1.injective
    fun q => (W.isPositiveEmbedding.bijective_mfderiv q).injective with hC
  have hCimg : C.image = W.space '' (unknotModel ∩ modelBox) := by
    rw [hC, image_map, image_unitCircleLink]
  have hdC : Disjoint L.image C.image := hd.mono_right (hCimg ▸ image_subset_range _ _)
  have hsupp : L'.support = (L.union C hdC).support := by
    rw [h.2, support_union, hC, support_map,
      Closure.IsVertical.support (show Closure.IsVertical unitCircleLink from
        Closure.isVertical_roundCircles), image_unitCircleLink, image_image]
    rfl
  have himg : L'.image = L.image ∪ C.image := by
    rw [image, hsupp, ← image, image_union]
  have hcirc : ∀ y ∈ C.image, ∃ q, W.space q = y ∧ axisDistSq q = 1 / 4 ∧ q 2 = 0 := by
    rw [hCimg]
    rintro _ ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩
    exact ⟨q, rfl, h1, h2⟩
  have hnot : ∀ y ∈ L.image, p y ∉ range W.base := fun y hy hp' =>
    disjoint_left.1 hd hy (W.range_space.symm.subset hp')
  have hover : ∀ y ∈ C.image, p y ∈ range W.base := fun y hy => by
    obtain ⟨q, rfl, -⟩ := hcirc y hy
    exact ⟨_, (W.proj_space q).symm⟩
  have hcross : L'.shadowCrossings p = L.shadowCrossings p := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, hne, hyx, hzx⟩
      rw [himg] at hy hz
      rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact ⟨y, hy, z, hz, hne, hyx, hzx⟩
      · exact absurd (hyx.trans hzx.symm ▸ hover z hz) (hnot y hy)
      · exact absurd (hzx.trans hyx.symm ▸ hover y hy) (hnot z hz)
      · obtain ⟨a, rfl, -, ha⟩ := hcirc y hy
        obtain ⟨b, rfl, -, hb⟩ := hcirc z hz
        obtain ⟨e0, e1⟩ := Prod.ext_iff.1
          (W.planeProj_eq ((hyx.trans hzx.symm).trans (W.proj_space b)))
        refine absurd (congrArg W.space (PiLp.ext fun k => ?_)) hne
        fin_cases k
        exacts [e0, e1, ha.trans hb.symm]
    · rintro ⟨y, hy, z, hz, hne, hyx, hzx⟩
      exact ⟨y, himg ▸ .inl hy, z, himg ▸ .inl hz, hne, hyx, hzx⟩
  have hdisc : ∀ {r : ℝ}, (1 / 4 : ℝ) ≤ r ^ 2 → ∀ y ∈ C.image, p y ∈ W.closedDisc r := by
    intro r hr4 y hy
    obtain ⟨q, rfl, hq, -⟩ := hcirc y hy
    exact ⟨planeProj q, show axisDistSq q ≤ r ^ 2 by rw [hq]; exact hr4, (W.proj_space q).symm⟩
  have htube : L.image ∩ W.tube 1 = ∅ := eq_empty_of_forall_notMem fun y hy =>
    hnot y hy.1 (W.proj_mem_range_of_mem_tube hy.2)
  have htube' : L'.image ∩ W.tube 1 = C.image ∩ W.tube 1 := by
    rw [himg, Set.union_inter_distrib_right, htube, Set.empty_union]
  have hCrim : ∀ y ∈ C.image, y ∈ W.openTube 1 := fun y hy => by
    obtain ⟨q, rfl, hq, -⟩ := hcirc y hy
    exact ⟨q, show axisDistSq q < 1 ^ 2 by rw [hq]; norm_num, rfl⟩
  have hrimL : W.rim L = ∅ := by rw [W.rim_eq, htube, empty_sdiff]
  have hrimL' : W.rim L' = ∅ := by
    rw [W.rim_eq, htube', eq_empty_iff_forall_notMem]
    exact fun y hy => hy.2 (hCrim y hy.1.1)
  have hcount : W.discCircles L' = 1 := by
    rw [FibreWindow.discCircles_congr htube']
    have : {j | range (C.curve j) ⊆ W.openTube 1} = univ := eq_univ_of_forall fun j =>
      range_subset_iff.2 fun t => hCrim _ (mem_image_iff.2 ⟨j, t, rfl⟩)
    rw [FibreWindow.discCircles, this, ncard_univ, Nat.card_fin]
    rfl
  have hcount₀ : W.discCircles L = 0 := by
    rw [FibreWindow.discCircles, ncard_eq_zero]
    exact eq_empty_of_forall_notMem fun j hj => hnot _ (mem_image_iff.2 ⟨j, 0, rfl⟩)
      (W.proj_mem_range_of_mem_tube (W.openTube_subset_tube 1 (hj ⟨0, rfl⟩)))
  have hclosed : IsClosed (W.closedDisc 1) := (W.isCompact_closedDisc 1).isClosed
  have hchange : IsDiscChange (fun _ : Fin 1 => W) L' L :=
    { disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      shadow := ⟨3 / 4, by norm_num, by
        rw [iUnion_const, himg, Set.image_union, Set.union_sdiff_distrib,
          (sdiff_eq_empty.2 (image_subset_iff.2 fun y hy => hdisc (by norm_num) y hy) :
            p '' C.image \ W.closedDisc (3 / 4) = ∅), Set.union_empty]⟩
      crossings := hcross
      order := fun x hx => by
        rw [hcross] at hx
        obtain ⟨y, hy, -, -, -, hyx, -⟩ := id hx
        obtain ⟨U, h0, hUN, hU⟩ := exists_crossingWindow_subset hF hps w hr hx
          (hclosed.isOpen_compl.mem_nhds fun hc =>
            hnot y hy (hyx.symm ▸ W.closedDisc_subset_range 1 hc))
        refine ⟨U, h0, hU.congr ?_ (disjoint_left.2 fun z hz => hUN hz), hU⟩
        rw [himg, Set.union_sdiff_distrib, (sdiff_eq_empty.2 fun z hz => hdisc (by norm_num) z hz :
          C.image \ p ⁻¹' W.closedDisc 1 = ∅), Set.union_empty]
      tangle := fun _ =>
        { simple := fun y hy z hz e => by
            rw [htube'] at hy hz
            obtain ⟨a, rfl, -, ha⟩ := hcirc y hy.1
            obtain ⟨b, rfl, -, hb⟩ := hcirc z hz.1
            obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (W.planeProj_eq (e.trans (W.proj_space b)))
            exact congrArg W.space (PiLp.ext fun k => by
              fin_cases k; exacts [e0, e1, ha.trans hb.symm])
          simple' := fun y hy => absurd hy (htube ▸ notMem_empty y)
          transverse := fun i t ht => absurd ht (hrimL' ▸ notMem_empty _)
          transverse' := fun i t ht => absurd ht (hrimL ▸ notMem_empty _)
          pairing := fun y hy => absurd hy (hrimL' ▸ notMem_empty y)
          circles := hcount₀ } }
  rw [hb.bracketOn_discChange hF hps hO (fun _ => (W.closedDisc_subset_range 1).trans hWO) hr' hr
    (hcross ▸ hLO) hchange, changeFactor]
  congr 1
  rw [halfTurns_eq_of_support_eq hps.isLineFibred hsupp.symm hr'.immersed |>.symm,
    halfTurns_union, halfTurns_map_unitCircleLink hps, Fintype.sum_unique, hcount]
  simp only [sub_self, add_zero, Int.zero_ediv, zpow_zero, Units.val_one, mul_one, pow_one]
  ring

/-- The bracket on an open set obeys the crossing law in a window there over which the rest of
the link is straight arms. -/
theorem bracketOn_kauffmanTriple {W : FibreWindow I o p} (hWO : range W.base ⊆ O)
    {K : Set (TangentBundle J M)} {L LA LB : FramedLink J M} (hLO : L.shadowCrossings p ⊆ O)
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ axesModel ∧ q ∉ modelBox)
    (h : AgreesWith W.space K crossingModel L) (hA : AgreesWith W.space K smoothingModelA LA)
    (hB : AgreesWith W.space K smoothingModelB LB) (hr : L.IsRegularShadow I p) :
    bracketOn I A w p O b L =
      (A : R) • bracketOn I A w p O b LA + (↑A⁻¹ : R) • bracketOn I A w p O b LB := by
  refine hb.bracketOn_crossing hF hps hO hWO hr hLO
    ⟨⟨K, L, rfl, rfl, h, hA, hB⟩, fun y hy hy' => ?_⟩
  obtain ⟨q, hq, rfl⟩ :=
    W.exists_space_eq_mem Skein.isArmedModel_crossingModel h hK hy hy'
  exact ⟨q, hq, rfl⟩

end IsBracketBaseOn

namespace IsBracketBase

variable (hb : IsBracketBase I A w p b)
include hb

/-- The bracket gives a linear map out of the skein module. -/
theorem exists_linearMap :
    ∃ f : SkeinModule o R A →ₗ[R] G,
      ∀ L, L.IsRegularShadow I p → f (SkeinModule.mk o R A L) = bracket I A w p b L := by
  refine SkeinModule.exists_linearMap_of_isRegularShadow hF hps (bracket I A w p b)
    (fun L L' hL hL' h => hb.bracket_eq_of_isWindowMove hF hps hL hL' h)
    (fun L L' e r hr hband => hb.bracketOn_eq_of_support_eq hF hps isOpen_univ hr
      (subset_univ _) ?_)
    (fun W K L LA LB hK h hA hB hr _ _ => hb.bracketOn_kauffmanTriple hF hps isOpen_univ
      (subset_univ _) (subset_univ _) hK h hA hB hr)
    (fun W L L' hd h hr hr' => hb.bracketOn_trivialCircle hF hps isOpen_univ (subset_univ _)
      (subset_univ _) hd h hr hr')
  ext z
  simp only [support, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨e i, _, hband i t⟩
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    refine ⟨i, if r i then -t else t, ?_⟩
    rw [← hband i]
    split_ifs <;> simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] hF hb in
/-- A map that is the bracket on the base value takes the framed lift of a diagram off the boundary
to a unit multiple of its multicurve. -/
theorem exists_apply_mk_framedLift {f : SkeinModule o R A →ₗ[R] Multicurve I F →₀ R}
    (hf : ∀ L, L.IsRegularShadow I p →
      f (SkeinModule.mk o R A L) = bracket I A w p (fun L => L.baseValue I A w p) L)
    {D : SimpleDiagram I F} (hint : ∀ i t, I.IsInteriorPoint (D.component i t))
    {L : FramedLink J M} (hL : D.IsFramedLift s L) :
    ∃ u : Rˣ, f (SkeinModule.mk o R A L) = Finsupp.single (Multicurve.mk D) (u : R) := by
  obtain ⟨-, -, hproj, -⟩ := id hps
  obtain ⟨-, e, he⟩ := id hL
  have hcurve : ∀ i t, p (L.curve (e i) t) = D.component i t := fun i t => by
    rw [he, hproj]
  have hsh : ∀ i, (fun u => p (L.curve (e i) u)) = (D.component i).toFun := fun i =>
    funext (hcurve i)
  have hsimple : ∀ i j a b, p (L.curve i a) = p (L.curve j b) →
      L.curve i a = L.curve j b := fun i j a b h => by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hcurve, hcurve] at h
    rw [he, he, h]
  have hreg : L.IsRegularShadow I p :=
    { isInteriorPoint := fun i t => by
        obtain ⟨i, rfl⟩ := e.surjective i
        rw [hcurve]; exact hint i t
      immersed := fun i t => by
        obtain ⟨i, rfl⟩ := e.surjective i
        show curveVelocity I (fun u => p (L.curve (e i) u)) t ≠ 0
        rw [hsh i]
        exact (D.component i).immersion t
      transverse := fun i j a b h hne => absurd (hsimple i j a b h) hne
      noTriple := fun y hy z hz v hv hyz _ => by
        obtain ⟨i, a, rfl⟩ := mem_image_iff.1 hy
        obtain ⟨j, b, rfl⟩ := mem_image_iff.1 hz
        exact .inl (hsimple i j a b hyz) }
  have hnone : L.shadowCrossings p = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨y, hy, z, hz, hne, hyx, hzx⟩ := hx
    obtain ⟨i, a, rfl⟩ := mem_image_iff.1 hy
    obtain ⟨j, b, rfl⟩ := mem_image_iff.1 hz
    exact hne (hsimple i j a b (hyx.trans hzx.symm))
  rw [hf _ hreg, bracket_of_shadowCrossings_eq_empty hnone]
  exact exists_baseValue_framedLift (I := I) A w hproj hL

omit hb in
/-- The bracket on the base value gives an injective linear map out of the skein module. -/
theorem exists_injective_linearMap (hb : IsBracketBase I A w p fun L => L.baseValue I A w p) :
    ∃ f : SkeinModule o R A →ₗ[R] Multicurve I F →₀ R, Injective f ∧
      ∀ L, L.IsRegularShadow I p →
        f (SkeinModule.mk o R A L) = bracket I A w p (fun L => L.baseValue I A w p) L := by
  obtain ⟨f, hf⟩ := hb.exists_linearMap hF hps
  choose D hD hint using fun q : Multicurve I F => q.exists_interior hF
  choose c hc using fun q => (D q).exists_isFramedLift (J := J) hF hps
  choose u hu using fun q => exists_apply_mk_framedLift hps hf (hint q) (hc q)
  obtain ⟨B, hB⟩ := SkeinModule.exists_basis_of_linearMap hF hps
    (fun q => ⟨D q, hD q, hc q⟩) f fun q => ⟨u q, (hu q).trans (by congr 1; exact hD q)⟩
  let g : (Multicurve I F →₀ R) →ₗ[R] Multicurve I F →₀ R :=
    Finsupp.lsum R fun q => ((↑(u q)⁻¹ : R) • Finsupp.lsingle q)
  have hg : g ∘ₗ f = B.repr.toLinearMap := B.ext fun q => by
    show g (f (B q)) = B.repr (B q)
    rw [B.repr_self, hB, hu, show Multicurve.mk (D q) = q from hD q]
    simp [g]
  exact ⟨f, fun x y e => B.repr.injective (show B.repr.toLinearMap x = B.repr.toLinearMap y by
    rw [← hg, LinearMap.comp_apply, LinearMap.comp_apply, e]), hf⟩

omit hb in
/-- The bracket on the base value makes the framed lifts of diagrams a basis, however they are
chosen. -/
theorem exists_basis (hb : IsBracketBase I A w p fun L => L.baseValue I A w p)
    {c : Multicurve I F → FramedLink J M}
    (hc : ∀ q, ∃ D : SimpleDiagram I F,
      (Quot.mk _ D : Multicurve I F) = q ∧ D.IsFramedLift s (c q)) :
    ∃ b : Basis (Multicurve I F) R (SkeinModule o R A),
      ∀ q, b q = SkeinModule.mk o R A (c q) := by
  obtain ⟨f, hf⟩ := hb.exists_linearMap hF hps
  choose D hD hint using fun q : Multicurve I F => q.exists_interior hF
  choose c₀ hc₀ using fun q => (D q).exists_isFramedLift (J := J) hF hps
  have h₀ : ∀ q, ∃ D : SimpleDiagram I F,
      (Quot.mk _ D : Multicurve I F) = q ∧ D.IsFramedLift s (c₀ q) := fun q =>
    ⟨D q, hD q, hc₀ q⟩
  refine Skein.exists_basis_of_exists_basis hF hps h₀ hc
    (SkeinModule.exists_basis_of_linearMap hF hps h₀ f fun q => ?_)
  obtain ⟨u, hu⟩ := exists_apply_mk_framedLift hps hf (hint q) (hc₀ q)
  exact ⟨u, hu.trans (by congr 1; exact hD q)⟩

end IsBracketBase

end FramedLink

end Canon
