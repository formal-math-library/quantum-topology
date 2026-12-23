import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Realisation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceGlue
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceTransfer
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# Vertical composition is the composition of bordisms

A vertical composite of two straight 2-bordisms contains a copy of the slab of each, and the two
meet in a copy of the middle curve along which their collars make a straight strip. So the class
of the composite is the composite of the classes, in oriented bordisms for signs in `ℤˣ` and in
bordisms without orientation for any signs. Taking classes is a fully faithful functor from the
closed oriented Moore bordisms to the category of oriented bordisms.

## Main results

* `TwoCell.toBord_vcomp`, `TwoCell.toBord_mk_id`, `TwoCell.toUnorientedBord_vcomp`.

## Main definitions

* `MooreBordism.closedComparison`: the functor.
-/

open Set Filter Topology Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

/-- A map of spaces induced near a point by a signed map is a local diffeomorphism. -/
theorem SignedSubmanifold.isLocalDiffeomorphAt_of_isSignedMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {d : ℕ} {ε : Type*} [InvolutiveNeg ε] {P P'' P' : SignedSubmanifold ε d V}
    {f : V → V} (hf : IsSignedMap f P P'') {O : Set V} (hO : IsOpen O) {g : P.Space → P'.Space}
    (hg : ∀ p, f (P.incl p) ∈ O → P'.incl (g p) = f (P.incl p)) {p : P.Space}
    (hp : f (P.incl p) ∈ O) : IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ g p := by
  have hc := P.contMDiff_comp_incl hf.2.1
  have hnhds : f ∘ P.incl ⁻¹' O ∈ 𝓝 p :=
    hc.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have heq : P'.incl ∘ g =ᶠ[𝓝 p] f ∘ P.incl := mem_of_superset hnhds fun q hq ↦ hg q hq
  have hgs : ∀ q ∈ f ∘ P.incl ⁻¹' O, ContMDiffAt (𝓡 d) (𝓡 d) ∞ g q := fun q hq ↦
    P'.contMDiffAt_of_incl (hc.contMDiffAt.congr_of_eventuallyEq
      (mem_of_superset ((hO.preimage hc.continuous).mem_nhds hq) fun r hr ↦ hg r hr))
  have hd : ∀ v, differential (𝓡 d) (𝓡 d) g p v = 0 → v = 0 := fun v hv ↦ by
    refine P.injective_tangentMap p ?_
    rw [map_zero]
    refine hf.eq_zero_of_fderivWithin_eq_zero (P.incl_mem p) (P.tangentMap_mem_span p v) ?_
    rw [fderivWithin_tangentMap hf.2.1, differential, ← heq.mfderiv_eq,
      mfderiv_comp p ((P'.contMDiff_incl _).mdifferentiableAt (by simp))
        ((hgs p hp).mdifferentiableAt (by simp))]
    exact (congrArg (P'.tangentMap (g p)) hv).trans (map_zero _)
  have hinj : Injective (differential (𝓡 d) (𝓡 d) g p).toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.ker_eq_bot'.2 hd
  exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint hnhds (fun q hq ↦ (hgs q hq).contMDiffWithinAt)
    (show Bijective (differential (𝓡 d) (𝓡 d) g p) from
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)

/-- A map of spaces induced near a point by a signed map into a signed submanifold which agrees
there with the one aimed at is an orientation-preserving local diffeomorphism. -/
theorem SignedSubmanifold.isLocalDiffeomorphAt_of_agreeOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {d : ℕ} {P P'' P' : SignedSubmanifold ℤˣ d V} {f : V → V}
    (hf : IsSignedMap f P P'') {O : Set V} (hO : IsOpen O) (hagree : AgreeOn O P'' P')
    {g : P.Space → P'.Space} (hg : ∀ p, f (P.incl p) ∈ O → P'.incl (g p) = f (P.incl p))
    {p : P.Space} (hp : f (P.incl p) ∈ O) :
    IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ g p ∧
      PreservesOrientationAt P.orientation P'.orientation g p := by
  let g'' : P.Space → P''.Space := fun q ↦ P''.point _ (hf.1 (P.incl_mem q))
  have hg'' : ContMDiff (𝓡 d) (𝓡 d) ∞ g'' := P''.contMDiff_of_incl (P.contMDiff_comp_incl hf.2.1)
  have hnhds : f ∘ P.incl ⁻¹' O ∈ 𝓝 p :=
    (P.contMDiff_comp_incl hf.2.1).continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have heq : P''.incl ∘ g'' =ᶠ[𝓝 p] P'.incl ∘ g :=
    mem_of_superset hnhds fun q hq ↦ (hg q hq).symm
  have hgs : ∀ q ∈ f ∘ P.incl ⁻¹' O, ContMDiffAt (𝓡 d) (𝓡 d) ∞ g q := fun q hq ↦
    P'.contMDiffAt_of_incl ((P.contMDiff_comp_incl hf.2.1).contMDiffAt.congr_of_eventuallyEq
      (mem_of_superset ((hO.preimage (P.contMDiff_comp_incl hf.2.1).continuous).mem_nhds hq)
        fun r hr ↦ hg r hr))
  have ho : PreservesOrientationAt P.orientation P'.orientation g p :=
    preservesOrientationAt_of_hasSign (by simp) heq ((hg'' p).mdifferentiableAt (by simp))
      ((hgs p hp).mdifferentiableAt (by simp))
      (hf.isOrientationPreserving (g := g'') (fun _ ↦ rfl) p)
      fun w a h ↦ ((hagree _ hp).2 w a).1 h
  exact ⟨isLocalDiffeomorphAt_of_isSignedMap hf hO hg hp, ho⟩

namespace TwoBordism

section

variable {ε : Type} [InvolutiveNeg ε]
  {M N P M' N' : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
  (S : TwoBordism M N) (U : TwoBordism M' N')

open scoped Classical in
/-- The map of surfaces given by a map of the ambient space, where that lands in the surface; the
point `hne z` elsewhere. -/
def surfaceTransfer (f : SurfaceAmbient → SurfaceAmbient) (hne : S.Surface → U.Surface)
    (z : S.Surface) : U.Surface :=
  if h : f (S.surfaceVal z) ∈ U.toSubmanifold.carrier then
    U.surfaceEquiv (U.toSubmanifold.point _ h)
  else hne z

variable {S U} {f : SurfaceAmbient → SurfaceAmbient} {hne : S.Surface → U.Surface}
  {S'' : SignedSubmanifold ε 2 SurfaceAmbient}

theorem surfaceVal_surfaceTransfer {z : S.Surface}
    (h : f (S.surfaceVal z) ∈ U.toSubmanifold.carrier) :
    U.surfaceVal (S.surfaceTransfer U f hne z) = f (S.surfaceVal z) := by
  rw [surfaceTransfer, dif_pos h, surfaceVal_surfaceEquiv, incl_point]

/-- A map of surfaces which is read in the ambient space as a signed map near a point is a local
diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_surfaceVal (hf : IsSignedMap f S.toSubmanifold S'')
    {O : Set SurfaceAmbient} (hO : IsOpen O) {G : S.Surface → U.Surface}
    (hG : ∀ w, f (S.surfaceVal w) ∈ O → U.surfaceVal (G w) = f (S.surfaceVal w)) {z : S.Surface}
    (hz : f (S.surfaceVal z) ∈ O) :
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ G z := by
  set p := S.surfaceEquiv.symm z
  set g := U.surfaceEquiv.symm ∘ G ∘ S.surfaceEquiv
  have hg : ∀ q, f (S.toSubmanifold.incl q) ∈ O →
      U.toSubmanifold.incl (g q) = f (S.toSubmanifold.incl q) := fun q hq ↦ by
    show U.surfaceVal (G (S.surfaceEquiv q)) = _
    rw [hG] <;> rw [surfaceVal_surfaceEquiv]
    exact hq
  have hl := isLocalDiffeomorphAt_of_isSignedMap hf hO hg (p := p) hz
  have hl' := (S.surfaceEquiv.symm.isLocalDiffeomorph z).comp (K := 𝓡 2)
    (P := U.toSubmanifold.Space) hl
  rw [show G = U.surfaceEquiv ∘ g ∘ S.surfaceEquiv.symm from funext fun w ↦ by simp [g]]
  exact hl'.comp _ _ (U.surfaceEquiv.isLocalDiffeomorph _)

/-- In a vertical composite of straight 2-bordisms the copies of their slabs glue to the slab. -/
theorem IsStraight.exists_comp_pieces {S : TwoBordism M N} {T : TwoBordism N P}
    {U : TwoBordism M P}
    {a b a' b' : ℝ} (hS : S.IsStraight a b) (hT : T.IsStraight a' b')
    (hUS : AgreeOn (belowHeight (b + 1)) U.toSubmanifold S.toSubmanifold)
    (hUT : AgreeOn (aboveHeight (b - 1)) U.toSubmanifold
      (T.toSubmanifold.translate (b - a')))
    (hU : U.IsStraight a (b' + (b - a'))) :
    ∃ (GS : S.Surface → U.Surface) (GT : T.Surface → U.Surface),
      (∀ z, (S.surfaceVal z).1 < b + 1 → U.surfaceVal (GS z) = S.surfaceVal z) ∧
      (∀ z, a' - 1 < (T.surfaceVal z).1 →
        U.surfaceVal (GT z) = ((T.surfaceVal z).1 + (b - a'), (T.surfaceVal z).2)) ∧
      ∃ (hSinj : InjOn GS hS.slabPiece.carrier) (hTinj : InjOn GT hT.slabPiece.carrier)
        (hSl : ∀ z ∈ hS.slabPiece.carrier,
          IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ GS z)
        (hTl : ∀ z ∈ hT.slabPiece.carrier,
          IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ GT z),
        let PS := hS.slabPiece.map GS hSinj hSl
        let PT := hT.slabPiece.map GT hTinj hTl
        hU.slabPiece.carrier = PS.carrier ∪ PT.carrier ∧
        PS.carrier ∩ PT.carrier ⊆ PS.outMap '' {p | p.2 = 0} ∧
        (∀ y, PS.outMap (y, 0) = PT.inMap (y, 0)) ∧
        (∀ y, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (collarModel 1) ∞
          (SmoothPiece.seamMap PS PT) (y, 0)) ∧
        (∀ x, PS.inMap =ᶠ[𝓝 (x, 0)] hU.slabPiece.inMap) ∧
        ∀ z, PT.outMap =ᶠ[𝓝 (z, 0)] hU.slabPiece.outMap := by
  set c := b - a' with hc
  set shift : SurfaceAmbient → SurfaceAmbient := fun q ↦ (q.1 + c, q.2)
  have hshift : IsSignedMap shift T.toSubmanifold (T.toSubmanifold.translate c) :=
    isSignedMap_map _ _
  have hmemS : ∀ z : S.Surface, S.surfaceVal z ∈ S.toSubmanifold.carrier := fun z ↦
    S.range_surfaceVal ▸ mem_range_self z
  have hmemT : ∀ z : T.Surface, T.surfaceVal z ∈ T.toSubmanifold.carrier := fun z ↦
    T.range_surfaceVal ▸ mem_range_self z
  -- above `b` and below `a'` the two surfaces are cylinders on the middle curve, kept in the third
  have hmid : ∀ x : N.toSubmanifold.Space, (b, N.toSubmanifold.incl x) ∈ U.toSubmanifold.carrier :=
    fun x ↦ (hUS _ (show b < b + 1 from lt_add_one b)).1.2
      ((hS.mem_top (show b - 1 < b from sub_one_lt b)).2 (N.toSubmanifold.incl_mem x))
  let neS : S.Surface → U.Surface := fun z ↦ if h : (S.surfaceVal z).1 < b + 1
    then U.surfaceEquiv (U.toSubmanifold.point _ ((hUS _ h).1.2 (hmemS z)))
    else U.surfaceEquiv (U.toSubmanifold.point _ (hmid (N.toSubmanifold.point _
      ((hS.mem_top (by linarith [not_lt.1 h])).1 (hmemS z)))))
  let neT : T.Surface → U.Surface := fun z ↦ if h : a' - 1 < (T.surfaceVal z).1
    then U.surfaceEquiv (U.toSubmanifold.point _ ((hUT (shift (T.surfaceVal z))
      (show b - 1 < (T.surfaceVal z).1 + c by linarith)).1.2 (hshift.1 (hmemT z))))
    else U.surfaceEquiv (U.toSubmanifold.point _ (hmid (N.toSubmanifold.point _
      ((hT.mem_bottom (by linarith [not_lt.1 h])).1 (hmemT z)))))
  set GS := S.surfaceTransfer U id neS
  set GT := T.surfaceTransfer U shift neT
  have hSval : ∀ z, (S.surfaceVal z).1 < b + 1 → U.surfaceVal (GS z) = S.surfaceVal z := fun z hz ↦
    surfaceVal_surfaceTransfer ((hUS _ hz).1.2 (hmemS z))
  have hTval : ∀ z, a' - 1 < (T.surfaceVal z).1 → U.surfaceVal (GT z) = shift (T.surfaceVal z) :=
    fun z hz ↦ surfaceVal_surfaceTransfer ((hUT (shift (T.surfaceVal z))
      (show b - 1 < (T.surfaceVal z).1 + c by linarith)).1.2 (hshift.1 (hmemT z)))
  have hSle : ∀ z ∈ hS.slabPiece.carrier, (S.surfaceVal z).1 < b + 1 := fun z hz ↦
    (show (S.surfaceVal z).1 ≤ b from hz.2).trans_lt (lt_add_one b)
  have hTle : ∀ z ∈ hT.slabPiece.carrier, a' - 1 < (T.surfaceVal z).1 := fun z hz ↦
    (sub_one_lt a').trans_le (show a' ≤ (T.surfaceVal z).1 from hz.1)
  have hSinj : InjOn GS hS.slabPiece.carrier := fun u hu v hv h ↦
    S.isEmbedding_surfaceVal.injective
      ((hSval u (hSle u hu)).symm.trans ((congrArg U.surfaceVal h).trans (hSval v (hSle v hv))))
  have hTinj : InjOn GT hT.slabPiece.carrier := fun u hu v hv h ↦ by
    have h' := (hTval u (hTle u hu)).symm.trans
      ((congrArg U.surfaceVal h).trans (hTval v (hTle v hv)))
    simp only [shift, Prod.mk.injEq, add_left_inj] at h'
    exact T.isEmbedding_surfaceVal.injective (Prod.ext h'.1 h'.2)
  have hSl := fun z (hz : z ∈ hS.slabPiece.carrier) ↦ isLocalDiffeomorphAt_of_surfaceVal
    (G := GS) (isSignedMap_id S.toSubmanifold) (isOpen_belowHeight (b + 1)) (fun w hw ↦ hSval w hw)
    (z := z) (hSle z hz)
  have hTl := fun z (hz : z ∈ hT.slabPiece.carrier) ↦ isLocalDiffeomorphAt_of_surfaceVal
    (G := GT) hshift (isOpen_aboveHeight (b - 1))
    (fun w hw ↦ hTval w (by have : b - 1 < (T.surfaceVal w).1 + c := hw; linarith))
    (z := z) (show b - 1 < (T.surfaceVal z).1 + c by linarith [hTle z hz])
  set PS := hS.slabPiece.map GS hSinj hSl
  set PT := hT.slabPiece.map GT hTinj hTl
  -- values of the collars in the composite
  have hPSin : ∀ p, U.surfaceVal (PS.inMap p) = (climb a p.2, M.toSubmanifold.incl p.1) := fun p ↦
    (hSval _ (hSle _ (hS.slabPiece.inMap_mem p))).trans (surfaceVal_climb hS p)
  have hPSout : ∀ p, U.surfaceVal (PS.outMap p) = (descend b p.2, N.toSubmanifold.incl p.1) :=
    fun p ↦ (hSval _ (hSle _ (hS.slabPiece.outMap_mem p))).trans (surfaceVal_descend hS p)
  have hPTin : ∀ p,
      U.surfaceVal (PT.inMap p) = (climb b p.2, N.toSubmanifold.incl p.1) := fun p ↦ by
    refine (hTval _ (hTle _ (hT.slabPiece.inMap_mem p))).trans ?_
    rw [show T.surfaceVal (hT.slabPiece.inMap p) = _ from surfaceVal_climb hT p]
    exact Prod.ext (by simp only [shift, climb, hc]; ring) rfl
  have hPTout : ∀ p,
      U.surfaceVal (PT.outMap p) = (descend (b' + c) p.2, P.toSubmanifold.incl p.1) := fun p ↦ by
    refine (hTval _ (hTle _ (hT.slabPiece.outMap_mem p))).trans ?_
    rw [show T.surfaceVal (hT.slabPiece.outMap p) = _ from surfaceVal_descend hT p]
    exact Prod.ext (by simp only [shift, descend]; ring) rfl
  have hmemU : ∀ z : U.Surface, U.surfaceVal z ∈ U.toSubmanifold.carrier := fun z ↦
    U.range_surfaceVal ▸ mem_range_self z
  have hPS : ∀ z, z ∈ PS.carrier ↔ (U.surfaceVal z).1 ∈ Icc a b := fun z ↦ by
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hSval w (hSle w hw)]
      exact hw
    · have hz' : (U.surfaceVal z).1 < b + 1 := hz.2.trans_lt (lt_add_one b)
      obtain ⟨w, hw⟩ : U.surfaceVal z ∈ range S.surfaceVal := by
        rw [S.range_surfaceVal]
        exact (hUS _ hz').1.1 (hmemU z)
      have hwc : w ∈ hS.slabPiece.carrier := show (S.surfaceVal w).1 ∈ Icc a b by rwa [hw]
      exact ⟨w, hwc, U.isEmbedding_surfaceVal.injective ((hSval w (hSle w hwc)).trans hw)⟩
  have hPT : ∀ z, z ∈ PT.carrier ↔ (U.surfaceVal z).1 ∈ Icc b (b' + c) := fun z ↦ by
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hTval w (hTle w hw)]
      have h1 : a' ≤ (T.surfaceVal w).1 := hw.1
      have h2 : (T.surfaceVal w).1 ≤ b' := hw.2
      exact ⟨show b ≤ (T.surfaceVal w).1 + c by linarith,
        show (T.surfaceVal w).1 + c ≤ b' + c by linarith⟩
    · have hz' : b - 1 < (U.surfaceVal z).1 := (sub_one_lt b).trans_le hz.1
      obtain ⟨w, hw⟩ : ((U.surfaceVal z).1 - c, (U.surfaceVal z).2) ∈ range T.surfaceVal := by
        rw [T.range_surfaceVal]
        exact (T.toSubmanifold.mem_translate c _).1 ((hUT _ hz').1.1 (hmemU z))
      have h1 : (T.surfaceVal w).1 = (U.surfaceVal z).1 - c := congrArg Prod.fst hw
      have hwc : w ∈ hT.slabPiece.carrier := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine ⟨w, hwc, U.isEmbedding_surfaceVal.injective ((hTval w (hTle w hwc)).trans ?_)⟩
      exact Prod.ext (show (T.surfaceVal w).1 + c = _ by linarith) (congrArg Prod.snd hw :)
  have hab : a ≤ b := by linarith [hS.le]
  have hab' : b ≤ b' + c := by linarith [hT.le]
  -- along the middle curve the two collars make a straight strip
  have hUmid : AgreeOn (Ioo (b - 1) (b + 1) ×ˢ univ) U.toSubmanifold N.toSubmanifold.cylinder :=
    (hUS.mono fun q hq ↦ hq.1.2).trans (hS.top.mono fun q hq ↦ hq.1.1)
  set E : N.toSubmanifold.Space × ℝ → U.Surface :=
    U.surfaceEquiv ∘ endPoint hUmid ⟨b, sub_one_lt b, lt_add_one b⟩ ∘ Prod.map id (b + ·)
  have hseam : ∀ y,
      SmoothPiece.seamMap PS PT =ᶠ[𝓝 (y, 0)] E := fun y ↦ by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show ((y, (0 : ℝ)) : N.toSubmanifold.Space × ℝ).2 ∈ Ioo (-(1 / 64) : ℝ) (1 / 64) by
        norm_num)] with q hq
    have hq1 : -(1 / 64) < q.2 := hq.1
    have hq2 : q.2 < 1 / 64 := hq.2
    refine U.isEmbedding_surfaceVal.injective (Eq.trans ?_
      ((U.surfaceVal_surfaceEquiv _).trans (incl_endPoint _ _
        (show b + q.2 ∈ Ioo (b - 1) (b + 1) from ⟨by linarith, by linarith⟩))).symm)
    rcases le_or_gt q.2 0 with h0 | h0
    · rw [SmoothPiece.seamMap, if_pos h0, hPSout, descend, shrink_eq_self (by norm_num)
        (by rw [halfLineCoord_mk, max_eq_left (by linarith : (0 : ℝ) ≤ -q.2)]; linarith),
        halfLineCoord_mk, max_eq_left (by linarith : (0 : ℝ) ≤ -q.2)]
      exact Prod.ext (sub_neg_eq_add b q.2) rfl
    · rw [SmoothPiece.seamMap, if_neg h0.not_ge, hPTin, climb, shrink_eq_self (by norm_num)
        (by rw [halfLineCoord_mk, max_eq_left h0.le]; linarith),
        halfLineCoord_mk, max_eq_left h0.le]
      rfl
  refine ⟨GS, GT, hSval, hTval, hSinj, hTinj, hSl, hTl, ?_, ?_,
    fun y ↦ U.isEmbedding_surfaceVal.injective ?_,
    fun y ↦ ?_, fun x ↦ .of_forall fun p ↦ U.isEmbedding_surfaceVal.injective ?_,
    fun z ↦ .of_forall fun p ↦ U.isEmbedding_surfaceVal.injective ?_⟩
  · ext z
    rw [mem_union, hPS, hPT]
    show (U.surfaceVal z).1 ∈ Icc a (b' + c) ↔ _
    rw [← Icc_union_Icc_eq_Icc hab hab']
    rfl
  · rintro z ⟨hz, hz'⟩
    rw [hPS] at hz
    rw [hPT] at hz'
    have hzb : (U.surfaceVal z).1 = b := le_antisymm hz.2 hz'.1
    have hzN : (U.surfaceVal z).2 ∈ N.toSubmanifold.carrier :=
      (hS.mem_top (by rw [hzb]; exact sub_one_lt b)).1
        ((hUS _ (show _ < b + 1 by rw [hzb]; exact lt_add_one b)).1.1 (hmemU z))
    refine ⟨(N.toSubmanifold.point _ hzN, 0), rfl, U.isEmbedding_surfaceVal.injective ?_⟩
    rw [hPSout, descend_eq_self_iff.2 rfl]
    exact Prod.ext hzb.symm rfl
  · rw [hPSout, hPTin, descend_eq_self_iff.2 rfl, climb_eq_self_iff.2 rfl]
  · exact (((Diffeomorph.refl (𝓡 1) N.toSubmanifold.Space ∞).isLocalDiffeomorph y).prodMap
      (isLocalDiffeomorphAt_line (g := fun s ↦ b + s) (contDiff_const.add contDiff_id)
        (fun _ ↦ by simp) 0)).comp _ _
      ((isLocalDiffeomorphAt_endPoint hUmid ⟨b, sub_one_lt b, lt_add_one b⟩ isOpen_Ioo
        (p := (y, b + 0)) ⟨by linarith, by linarith⟩).comp _ _
        (U.surfaceEquiv.isLocalDiffeomorph _)) |>.congr_of_eventuallyEq (hseam y)
  · exact (hPSin p).trans (surfaceVal_climb hU p).symm
  · exact (hPTout p).trans (surfaceVal_descend hU p).symm

/-- The class in bordisms without orientation of a vertical composite, glued at the top of a
straight interval, is the composite of the classes. -/
theorem unorientedSlabHom_comp {S : TwoBordism M N} {T : TwoBordism N P} {U : TwoBordism M P}
    {a b a' b' : ℝ} (hS : S.IsStraight a b) (hT : T.IsStraight a' b')
    (hUS : AgreeOn (belowHeight (b + 1)) U.toSubmanifold S.toSubmanifold)
    (hUT : AgreeOn (aboveHeight (b - 1)) U.toSubmanifold
      (T.toSubmanifold.translate (b - a')))
    (hU : U.IsStraight a (b' + (b - a'))) :
    unorientedSlabHom hS ≫ unorientedSlabHom hT = unorientedSlabHom hU := by
  obtain ⟨GS, GT, -, -, hSinj, hTinj, hSl, hTl, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hS.exists_comp_pieces hT hUS hUT hU
  refine (UnorientedBord.homMk_comp _ _).trans (UnorientedBord.homMk_sound
    ((UnorientedBordism.comp_equiv ?_ ?_).trans
      (SmoothPiece.isEquivalent_comp h₁ h₂ h₃ h₄ h₅ h₆)))
  · exact SmoothPiece.isEquivalent_map (X := M.curve) (Y := N.curve) hS.slabPiece GS hSinj hSl
  · exact SmoothPiece.isEquivalent_map (X := N.curve) (Y := P.curve) hT.slabPiece GT hTinj hTl

end

variable {M N P M' N' : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
  {S : TwoBordism M N} {U : TwoBordism M' N'} {f : SurfaceAmbient → SurfaceAmbient}
  {hne : S.Surface → U.Surface} {S'' : SignedSubmanifold ℤˣ 2 SurfaceAmbient}

/-- A map of surfaces which is read in the ambient space as a signed map near a point preserves
orientation there where the target agrees with the image. -/
theorem preservesOrientationAt_of_surfaceVal (hf : IsSignedMap f S.toSubmanifold S'')
    {O : Set SurfaceAmbient} (hO : IsOpen O) (hagree : AgreeOn O S'' U.toSubmanifold)
    {G : S.Surface → U.Surface}
    (hG : ∀ w, f (S.surfaceVal w) ∈ O → U.surfaceVal (G w) = f (S.surfaceVal w)) {z : S.Surface}
    (hz : f (S.surfaceVal z) ∈ O) :
    PreservesOrientationAt S.surfaceOrientation U.surfaceOrientation G z := by
  set p := S.surfaceEquiv.symm z
  set g := U.surfaceEquiv.symm ∘ G ∘ S.surfaceEquiv
  have hg : ∀ q, f (S.toSubmanifold.incl q) ∈ O →
      U.toSubmanifold.incl (g q) = f (S.toSubmanifold.incl q) := fun q hq ↦ by
    show U.surfaceVal (G (S.surfaceEquiv q)) = _
    rw [hG] <;> rw [surfaceVal_surfaceEquiv]
    exact hq
  obtain ⟨hl, ho⟩ := isLocalDiffeomorphAt_of_agreeOn hf hO hagree hg (p := p) hz
  have hl' := (S.surfaceEquiv.symm.isLocalDiffeomorph z).comp (K := 𝓡 2)
    (P := U.toSubmanifold.Space) hl
  rw [show G = U.surfaceEquiv ∘ g ∘ S.surfaceEquiv.symm from funext fun w ↦ by simp [g]]
  exact PreservesOrientationAt.comp (g := U.surfaceEquiv) (U.isOrientationPreserving_surfaceEquiv _)
    (PreservesOrientationAt.comp (g := g) (preservesOrientationAt_neg_neg_iff.2 ho)
      (S.isOrientationPreserving_surfaceEquiv.symm_diffeomorph z) (hl.mdifferentiableAt (by simp))
      (S.surfaceEquiv.symm.mdifferentiable (by simp) z))
    (U.surfaceEquiv.mdifferentiable (by simp) _) (hl'.mdifferentiableAt (by simp))

/-- The transfer along a signed map is an orientation-preserving local diffeomorphism where the
target agrees with the image. -/
theorem isLocalDiffeomorphAt_surfaceTransfer (hf : IsSignedMap f S.toSubmanifold S'')
    {O : Set SurfaceAmbient} (hO : IsOpen O) (hagree : AgreeOn O S'' U.toSubmanifold)
    {z : S.Surface} (hz : f (S.surfaceVal z) ∈ O) :
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ (S.surfaceTransfer U f hne) z ∧
      PreservesOrientationAt S.surfaceOrientation U.surfaceOrientation
        (S.surfaceTransfer U f hne) z :=
  have hval := fun w hw ↦ surfaceVal_surfaceTransfer (hne := hne)
    ((hagree _ hw).1.1 (hf.1 (S.range_surfaceVal ▸ mem_range_self w : _)))
  ⟨isLocalDiffeomorphAt_of_surfaceVal hf hO hval hz,
    preservesOrientationAt_of_surfaceVal hf hO hagree hval hz⟩

/-- The class of a vertical composite, glued at the top of a straight interval, is the composite
of the classes. -/
theorem slabHom_comp {S : TwoBordism M N} {T : TwoBordism N P} {U : TwoBordism M P}
    {a b a' b' : ℝ} (hS : S.IsStraight a b) (hT : T.IsStraight a' b')
    (hUS : AgreeOn (belowHeight (b + 1)) U.toSubmanifold S.toSubmanifold)
    (hUT : AgreeOn (aboveHeight (b - 1)) U.toSubmanifold
      (T.toSubmanifold.translate (b - a')))
    (hU : U.IsStraight a (b' + (b - a'))) :
    slabHom hS ≫ slabHom hT = slabHom hU := by
  obtain ⟨GS, GT, hSval, hTval, hSinj, hTinj, hSl, hTl, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hS.exists_comp_pieces hT hUS hUT hU
  have hSo : ∀ z ∈ hS.slab.carrier,
      PreservesOrientationAt S.surfaceOrientation U.surfaceOrientation GS z := fun z hz ↦
    preservesOrientationAt_of_surfaceVal (isSignedMap_id S.toSubmanifold)
      (isOpen_belowHeight (b + 1)) hUS.symm hSval
      ((show (S.surfaceVal z).1 ≤ b from hz.2).trans_lt (lt_add_one b))
  have hTo : ∀ z ∈ hT.slab.carrier,
      PreservesOrientationAt T.surfaceOrientation U.surfaceOrientation GT z := fun z hz ↦
    preservesOrientationAt_of_surfaceVal (f := fun q ↦ (q.1 + (b - a'), q.2))
      (isSignedMap_map _ _) (isOpen_aboveHeight (b - 1)) hUT.symm
      (fun w hw ↦ hTval w (by have : b - 1 < (T.surfaceVal w).1 + (b - a') := hw; linarith))
      (show b - 1 < (T.surfaceVal z).1 + (b - a') by
        linarith [(show a' ≤ (T.surfaceVal z).1 from hz.1)])
  refine (Bord.homMk_comp _ _).trans (Bord.homMk_sound ((Bordism.comp_equiv ?_ ?_).trans
    (CollaredPiece.isEquivalent_comp (P := hS.slab.map GS hSinj hSl hSo)
      (Q := hT.slab.map GT hTinj hTl hTo) (R := hU.slab) h₁ h₂ h₃ h₄ h₅ h₆)))
  · exact hS.slab.isEquivalent_map GS hSinj hSl hSo
  · exact hT.slab.isEquivalent_map GT hTinj hTl hTo

end TwoBordism

namespace TwoCell

variable {M N P : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}

/-- The class of a vertical composite is the composite of the classes. -/
theorem toBord_vcomp (x : TwoCell M N) (y : TwoCell N P) :
    (x.vcomp y).toBord = x.toBord ≫ y.toBord := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨a, b, -, -, hS⟩ := S.exists_isStraight 0
  obtain ⟨a', b', -, -, hT⟩ := T.exists_isStraight 0
  have htop : AgreeOn (aboveHeight (b - 1)) S.toSubmanifold N.toSubmanifold.cylinder := hS.top
  have hlow : AgreeOn (belowHeight (b + 1)) (T.toSubmanifold.translate (b - a'))
      N.toSubmanifold.cylinder := by
    have := TwoBordism.agreeOn_translate_below hT.bottom (b - a')
    rwa [show a' + 1 + (b - a') = b + 1 by ring] at this
  obtain ⟨U, hUS, hUT⟩ :=
    TwoBordism.exists_glue_heights S T (show b - 1 < b + 1 by linarith) htop hlow
  have hU : U.IsStraight a (b' + (b - a')) := by
    refine ⟨by linarith [hS.le, hT.le], ?_, ?_⟩
    · exact (hUS.mono fun q (hq : q.1 < a + 1) ↦ show q.1 < b + 1 by linarith [hS.le]).trans
        hS.bottom
    · have h1 := TwoBordism.agreeOn_translate_above hT.top (b - a')
      rw [show b' - 1 + (b - a') = b' + (b - a') - 1 by ring] at h1
      exact (hUT.mono fun q (hq : b' + (b - a') - 1 < q.1) ↦
        show b - 1 < q.1 by linarith [hT.le]).trans h1
  rw [TwoCell.vcomp_mk ⟨b - a', b - 1, b + 1, by linarith, htop, hlow, hUS, hUT⟩,
    TwoCell.toBord_mk hS, TwoCell.toBord_mk hT, TwoCell.toBord_mk hU]
  exact (TwoBordism.slabHom_comp hS hT hUS hUT hU).symm

/-- The class without orientation of a vertical composite is the composite of the classes. -/
theorem toUnorientedBord_vcomp {ε : Type} [InvolutiveNeg ε]
    {M N P : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty} (x : TwoCell M N)
    (y : TwoCell N P) :
    (x.vcomp y).toUnorientedBord = x.toUnorientedBord ≫ y.toUnorientedBord := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨a, b, -, -, hS⟩ := S.exists_isStraight 0
  obtain ⟨a', b', -, -, hT⟩ := T.exists_isStraight 0
  have htop : AgreeOn (aboveHeight (b - 1)) S.toSubmanifold N.toSubmanifold.cylinder := hS.top
  have hlow : AgreeOn (belowHeight (b + 1)) (T.toSubmanifold.translate (b - a'))
      N.toSubmanifold.cylinder := by
    have := TwoBordism.agreeOn_translate_below hT.bottom (b - a')
    rwa [show a' + 1 + (b - a') = b + 1 by ring] at this
  obtain ⟨U, hUS, hUT⟩ :=
    TwoBordism.exists_glue_heights S T (show b - 1 < b + 1 by linarith) htop hlow
  have hU : U.IsStraight a (b' + (b - a')) := by
    refine ⟨by linarith [hS.le, hT.le], ?_, ?_⟩
    · exact (hUS.mono fun q (hq : q.1 < a + 1) ↦ show q.1 < b + 1 by linarith [hS.le]).trans
        hS.bottom
    · have h1 := TwoBordism.agreeOn_translate_above hT.top (b - a')
      rw [show b' - 1 + (b - a') = b' + (b - a') - 1 by ring] at h1
      exact (hUT.mono fun q (hq : b' + (b - a') - 1 < q.1) ↦
        show b - 1 < q.1 by linarith [hT.le]).trans h1
  rw [TwoCell.vcomp_mk ⟨b - a', b - 1, b + 1, by linarith, htop, hlow, hUS, hUT⟩,
    TwoCell.toUnorientedBord_mk hS, TwoCell.toUnorientedBord_mk hT, TwoCell.toUnorientedBord_mk hU]
  exact (TwoBordism.unorientedSlabHom_comp hS hT hUS hUT hU).symm

/-- The class of the identity is the identity. -/
theorem toBord_mk_id (M : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) :
    (TwoCell.mk (TwoBordism.id M)).toBord = 𝟙 M.toObj := by
  obtain ⟨x, hx⟩ := TwoCell.toBord_surjective (𝟙 M.toObj)
  have h := toBord_vcomp (TwoCell.mk (TwoBordism.id M)) x
  rw [TwoCell.mk_id_vcomp, hx, Category.comp_id] at h
  exact h.symm

end TwoCell

/-- The class of 2-cells as a functor from the closed oriented Moore bordisms to the category of
oriented bordisms. -/
def MooreBordism.closedComparison :
    MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty ⥤ Bord 1 where
  obj M := M.toObj
  map x := TwoCell.toBord x
  map_id M := TwoCell.toBord_mk_id M
  map_comp x y := TwoCell.toBord_vcomp x y

instance : MooreBordism.closedComparison.Faithful where
  map_injective h := TwoCell.toBord_injective h

instance : MooreBordism.closedComparison.Full where
  map_surjective := TwoCell.toBord_surjective

end Canon
