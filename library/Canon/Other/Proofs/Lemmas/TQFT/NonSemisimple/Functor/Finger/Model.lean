import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Topology.ArchComplement
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder

/-!
# Fingers in the tube over a decorated surface

Over disjoint planes of a decorated surface, off its points and base points, one arch each is
added to the vertical graph of the tube, standing on the bottom and framed across its plane. A
finger cap is a cobordism to the surface with this tube and graph, whose vertical paths at the
base points have the value zero.

## Main definitions

* `Canon.DecoratedSurface.IsFingerPlanes`;
* `Canon.DecoratedSurface.IsFingerPlanes.fingerGraph`;
* `Canon.DecoratedCobordism.IsFingerCap`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r) {n : ℕ}

/-- Disjoint positive planes off the points and the base points. -/
structure IsFingerPlanes (κ : Fin n → E2 → S.surface.carrier) : Prop where
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (κ i)
  injective : ∀ i, Injective (κ i)
  isOrientationPreserving : ∀ i,
    IsOrientationPreserving (standardOrientation 2) S.surface.orientation (κ i)
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (range (κ i)) (range (κ j))
  disjoint_points : ∀ i, Disjoint (range (κ i)) S.points
  disjoint_basePoints : ∀ i, Disjoint (range (κ i)) (range S.basePoint)

variable {S} {κ : Fin n → E2 → S.surface.carrier}

lemma IsFingerPlanes.isOpenEmbedding (hκ : S.IsFingerPlanes κ) (i : Fin n) :
    IsOpenEmbedding (κ i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (hκ.isLocalDiffeomorph i).contMDiff.continuous
    (hκ.injective i) (hκ.isLocalDiffeomorph i).isOpenMap

/-- The point of the plane under the arch at a time. -/
def archPlace (t : ℝ) : E2 := !₂[0, 2 * t - 1]

/-- The height of the arch at a time. -/
def archTime (t : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one (2 * t * (1 - t))

lemma coe_archTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (archTime t : ℝ) = 2 * t * (1 - t) := by
  rw [archTime, projIcc_of_mem]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [sq_nonneg (t - 1 / 2)]⟩

lemma coe_archTime_eq_height {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (archTime t : ℝ) = Arch.height (2 * t - 1) := by
  rw [coe_archTime ht, Arch.height]; ring

lemma contDiff_archPlace : ContDiff ℝ ∞ archPlace := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp [archPlace] <;> fun_prop

lemma contMDiffOn_archTime : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ archTime (Icc 0 1) := by
  refine (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp
    (f := fun t : ℝ ↦ 2 * t * (1 - t)) ?_ fun t ht ↦ ?_
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ 2 * t * (1 - t)).contMDiff.contMDiffOn
  · exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [sq_nonneg (t - 1 / 2)]⟩

variable (κ) in
/-- The arch over a plane, framed by the first direction of the plane. -/
def archBand (i : Fin n) (t : ℝ) : TangentBundle (collarModel 2) S.Tube :=
  (equivTangentBundleProd (𝓡 2) S.surface.carrier (𝓡∂ 1) (Icc (0 : ℝ) 1)).symm
    (tangentMap (𝓡 2) (𝓡 2) (κ i) ⟨archPlace t, EuclideanSpace.single 0 1⟩,
      Bundle.zeroSection E1 _ (archTime t))

lemma archBand_proj (i : Fin n) (t : ℝ) :
    (archBand κ i t).proj = (κ i (archPlace t), archTime t) := rfl

lemma archBand_vector (i : Fin n) (t : ℝ) :
    (archBand κ i t).2 = (differential (𝓡 2) (𝓡 2) (κ i) (archPlace t)
      (EuclideanSpace.single 0 1), (0 : E1)) := rfl

lemma IsFingerPlanes.contMDiffOn_archBand (hκ : S.IsFingerPlanes κ) (i : Fin n) :
    ContMDiffOn 𝓘(ℝ) (collarModel 2).tangent ∞ (archBand κ i) (Icc 0 1) := by
  have hmodel : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E2 × E2) ∞
      fun t : ℝ ↦ (archPlace t, (EuclideanSpace.single 0 1 : E2)) :=
    contMDiff_iff_contDiff.2 (contDiff_archPlace.prodMk contDiff_const)
  have hpair : ContMDiff 𝓘(ℝ) (𝓡 2).tangent ∞
      fun t : ℝ ↦ (⟨archPlace t, EuclideanSpace.single 0 1⟩ : TangentBundle (𝓡 2) E2) :=
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 2) (n := ∞)).comp hmodel :)
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞)).comp_contMDiffOn
    (((((hκ.isLocalDiffeomorph i).contMDiff).contMDiff_tangentMap (m := ∞) (by simp)).comp
      hpair).contMDiffOn.prodMk
      ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _)).comp_contMDiffOn
          contMDiffOn_archTime))

/-- The velocity of an arch: along the second direction of the plane, and changing height. -/
lemma IsFingerPlanes.mfderivWithin_archBand (hκ : S.IsFingerPlanes κ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (archBand κ i u).proj) (Icc 0 1) t (1 : ℝ) :
        E2 × E1) =
      (differential (𝓡 2) (𝓡 2) (κ i) (archPlace t) ((2 : ℝ) • EuclideanSpace.single 1 1),
        mfderivWithin 𝓘(ℝ) (𝓡∂ 1) archTime (Icc 0 1) t (1 : ℝ)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  have hd : HasDerivAt archPlace ((2 : ℝ) • EuclideanSpace.single 1 1) t := by
    rw [show archPlace = fun u : ℝ ↦
        (2 * u - 1) • (EuclideanSpace.single 1 1 : E2) from funext fun u ↦ by
      ext j; fin_cases j <;> simp [archPlace]]
    exact (((hasDerivAt_id' t).const_mul 2).sub_const 1).smul_const _ |>.congr_deriv (by simp)
  have h1 := ((hκ.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (x := archPlace t)
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (s := Icc (0 : ℝ) 1) t
      hd.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  refine (DFunLike.congr_fun (mfderivWithin_prodMk h1.mdifferentiableWithinAt
      ((contMDiffOn_archTime t ht).mdifferentiableWithinAt (by simp)) hu) (1 : ℝ)).trans ?_
  rw [h1.mfderivWithin hu]
  refine Prod.ext ?_ rfl
  show differential (𝓡 2) (𝓡 2) (κ i) (archPlace t)
    ((1 : ℝ) • ((2 : ℝ) • EuclideanSpace.single 1 1 : E2)) = _
  rw [one_smul]

lemma IsFingerPlanes.independent_archBand (hκ : S.IsFingerPlanes κ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (archBand κ i u).proj)
      (Icc 0 1) t (1 : ℝ) : E2 × E1), (archBand κ i t).2] := by
  rw [hκ.mfderivWithin_archBand i ht, archBand_vector]
  refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h
  change a • differential (𝓡 2) (𝓡 2) (κ i) (archPlace t) _ +
    b • differential (𝓡 2) (𝓡 2) (κ i) (archPlace t) _ = 0 at h1
  rw [← map_smul, ← map_smul, ← map_add] at h1
  have h2 := ((hκ.isLocalDiffeomorph i _).mfderivToContinuousLinearEquiv (by simp)).injective
    (h1.trans (map_zero _).symm)
  change (a • (2 : ℝ) • EuclideanSpace.single 1 1 + b • EuclideanSpace.single 0 1 : E2) =
    (0 : E2) at h2
  have ha := congrArg (fun v : E2 ↦ v 1) h2
  have hb := congrArg (fun v : E2 ↦ v 0) h2
  simp at ha hb
  exact ⟨by simpa using ha, by simpa using hb⟩

lemma archBand_injOn (hκ : S.IsFingerPlanes κ) {i j : Fin n} {s t : ℝ}
    (h : (archBand κ i s).proj = (archBand κ j t).proj) : i = j ∧ s = t := by
  have h1 : κ i (archPlace s) = κ j (archPlace t) := congrArg Prod.fst h
  obtain rfl : i = j := by
    by_contra hne
    exact (hκ.pairwise_disjoint hne).notMem_of_mem_left ⟨_, rfl⟩ ⟨_, h1.symm⟩
  refine ⟨rfl, ?_⟩
  have := congrArg (fun v : E2 ↦ v 1) (hκ.injective i h1)
  simpa [archPlace] using this

lemma archBand_ne_strandBand (hκ : S.IsFingerPlanes κ) (i : Fin n) (j : Fin S.numPoints)
    (s t : ℝ) : (archBand κ i s).proj ≠ (S.strandBand j t).proj := fun h ↦
  (hκ.disjoint_points i).notMem_of_mem_left ⟨_, congrArg Prod.fst h⟩ ⟨j, rfl⟩

variable (κ) in
/-- The vertical arcs and the arches, as bands. -/
def fingerBand (e : Fin S.numPoints ⊕ Fin n) : ℝ → TangentBundle (collarModel 2) S.Tube :=
  Sum.elim S.strandBand (archBand κ) e

/-- The graph of vertical arcs and arches in the tube, the arches of one colour. -/
@[reducible]
def IsFingerPlanes.fingerGraph (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r) :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) S.Tube where
  numLoops := 0
  numEdges := S.numPoints + n
  numCoupons := 0
  numEnds := (S.numPoints + n) * 2
  loop := Fin.elim0
  edge e := fingerBand κ (finSumFinEquiv.symm e)
  coupon := Fin.elim0
  loopColour := Fin.elim0
  edgeColour e := Sum.elim S.colour (fun _ ↦ V) (finSumFinEquiv.symm e)
  label := Fin.elim0
  endpoint := finProdFinEquiv.trans (Equiv.emptySum _ _).symm
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge e := by
    rcases finSumFinEquiv.symm e with i | i
    exacts [S.contMDiffOn_strandBand i, hκ.contMDiffOn_archBand i]
  independent_edge e t ht := by
    rcases finSumFinEquiv.symm e with i | i
    · exact S.verticalGraph.independent_edge i t ht
    · exact hκ.independent_archBand i ht
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge := by
    rintro ⟨e, s⟩ hs ⟨e', t⟩ ht h
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective e
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective e'
    simp only [Equiv.symm_apply_apply] at h
    rcases x with i | i <;> rcases y with j | j
    · exact Prod.ext (congrArg (fun p : Fin S.numPoints × ℝ ↦ finSumFinEquiv (Sum.inl p.1))
        (S.verticalGraph.injOn_edge (x₁ := (i, s)) hs (x₂ := (j, t)) ht h))
        (congrArg Prod.snd (S.verticalGraph.injOn_edge (x₁ := (i, s)) hs (x₂ := (j, t)) ht h) :)
    · exact absurd h.symm (archBand_ne_strandBand hκ j i t s)
    · exact absurd h (archBand_ne_strandBand hκ i j s t)
    · obtain ⟨rfl, rfl⟩ := archBand_injOn hκ h
      rfl
  injOn_coupon p := p.1.elim0
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon _ _ _ i := i.elim0
  end_notMem_coupon _ _ _ _ i := i.elim0
  attached _ _ i := i.elim0

lemma IsFingerPlanes.image_fingerGraph (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r) :
    (hκ.fingerGraph V).image = Arch.obstacle S.points κ := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases e with e | e
      · exact Fin.elim0 e
      show (fingerBand κ (finSumFinEquiv.symm e) t).proj ∈ _
      rcases finSumFinEquiv.symm e with i | i
      · exact .inl ⟨⟨i, rfl⟩, trivial⟩
      · refine .inr (mem_iUnion.2 ⟨i, (archPlace t, archTime t),
          ⟨by simp [archPlace], ?_⟩, rfl⟩)
        rw [coe_archTime_eq_height ht]
        simp [archPlace]
    · exact Fin.elim0 (mem_iUnion.1 h).choose
  · rintro (⟨hp, -⟩ | h)
    · rcases S.mem_image_verticalGraph.2 hp with h | h
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
        rcases e with e | i
        · exact Fin.elim0 e
        refine .inl (mem_iUnion.2 ⟨Sum.inr (finSumFinEquiv (Sum.inl i)), t, ht, ?_⟩)
        show (fingerBand κ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) t).proj = _
        rw [Equiv.symm_apply_apply]
        rfl
      · exact Fin.elim0 (mem_iUnion.1 h).choose
    · obtain ⟨i, ⟨x, s⟩, ⟨h0, hs⟩, rfl⟩ := mem_iUnion.1 h
      have hb := abs_le.1 (Arch.abs_le_one_of_height_nonneg (hs ▸ s.2.1))
      have ht : (x 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      refine .inl (mem_iUnion.2 ⟨Sum.inr (finSumFinEquiv (Sum.inr i)), _, ht, ?_⟩)
      show (fingerBand κ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) _).proj = _
      rw [Equiv.symm_apply_apply]
      refine Prod.ext (congrArg (κ i) ?_) (Subtype.ext ?_)
      · ext j; fin_cases j <;> simp [archPlace] at h0 ⊢ <;> linarith
      · show (archTime _ : ℝ) = (s : ℝ)
        rw [coe_archTime_eq_height ht, hs]
        congr 1; ring

end DecoratedSurface

namespace DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {n : ℕ}

/-- A finger cap: a cobordism to `S` that is the tube over `S` with the graph of vertical arcs and
arches, the surface below being a copy of `S` with the same base points, and zero on the vertical
paths at the base points. The weight and the Lagrangian below are free. -/
structure IsFingerCap (C : DecoratedCobordism T S) (κ : Fin n → E2 → S.surface.carrier)
    (V : UnrolledWeightModule r) : Prop where
  planes : S.IsFingerPlanes κ
  exists_product : ∃ (ι : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (θ : S.Tube → C.Carrier),
    ContMDiff (collarModel 2) (collarModel 2) ∞ θ ∧ Bijective θ ∧
    (∀ p, Injective (differential (collarModel 2) (collarModel 2) θ p)) ∧
    IsOrientationPreserving S.identityBordism.orientation C.bordism.orientation θ ∧
    (∀ y, θ (y, 1) = C.bordism.outFace y) ∧ (∀ x, θ (ι x, 0) = C.bordism.inFace x) ∧
    ι '' range T.basePoint = range S.basePoint ∧
    C.graph.image = θ '' (planes.fingerGraph V).image ∧
    C.graph.couponsAlong id = (planes.fingerGraph V).couponsAlong θ ∧
    C.graph.strandsAlong (collarModel 2) id univ =
      (planes.fingerGraph V).strandsAlong (collarModel 2) θ univ ∧
    ∀ (p q : C.Complement) (γ : Path p q) (hp : p ∈ Subtype.val ⁻¹' C.basePoints)
      (hq : q ∈ Subtype.val ⁻¹' C.basePoints),
      (∀ t, ∃ k s, (γ t : C.Carrier) = θ (S.basePoint k, s)) →
        RelativeCohomologyOne.pathValue γ hp hq C.omega = 0

end DecoratedCobordism

end Canon

end
