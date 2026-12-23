import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Reversed decorated cobordisms

A decorated cobordism is read backwards with the opposite orientation, every strand running the
other way and every coupon turned over, with a colour from its top row to its bottom row. A meridian
keeps its sense, so the class is the same.

## Main definitions

* `Canon.EmbeddedRibbonGraph.reverseWith`, `Canon.DecoratedCobordism.reverseWith`;
* `Canon.EmbeddedRibbonGraph.reverseEdges`, `Canon.DecoratedCobordism.reverse`: without coupons.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M)

lemma mapsTo_one_sub : MapsTo (fun t : ℝ ↦ 1 - t) (Icc (0 : ℝ) 1) (Icc 0 1) :=
  fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit [FiniteDimensional ℝ E] in
/-- A backwards arc has the opposite velocity. -/
lemma mfderivWithin_edge_one_sub (i : Fin T.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.edge i (1 - u)).proj) (Icc 0 1) t (1 : ℝ) : E) =
      -(mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.edge i u).proj) (Icc 0 1) (1 - t) (1 : ℝ) : E) := by
  have hp : ContMDiffOn 𝓘(ℝ) I ∞ (fun u ↦ (T.edge i u).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj (n := ∞) (IB := I) (TangentSpace I)).comp_contMDiffOn (T.smooth_edge i)
  have hg : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ 1 - u) (Icc 0 1) t _ :=
    ((hasDerivAt_id' t).const_sub (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h := (((hp _ (mapsTo_one_sub ht)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp
    t hg mapsTo_one_sub).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc one_pos t ht))
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  show mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.edge i u).proj) (Icc 0 1) (1 - t) ((1 : ℝ) • (-1 : ℝ)) = _
  rw [one_smul]
  exact map_neg (mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.edge i u).proj) (Icc 0 1) (1 - t)) (1 : ℝ)

omit [FiniteDimensional ℝ E] in
/-- A backwards loop has the opposite velocity. -/
lemma curveVelocity_loop_neg (i : Fin T.numLoops) (t : ℝ) :
    (curveVelocity I (fun u ↦ (T.loop i (-u)).proj) t : E) =
      -(curveVelocity I (fun u ↦ (T.loop i u).proj) (-t) : E) := by
  have hp : ContMDiff 𝓘(ℝ) I ∞ (fun u ↦ (T.loop i u).proj) :=
    (Bundle.contMDiff_proj (n := ∞) (IB := I) (TangentSpace I)).comp
      (T.isFramedLinkBand.smooth i)
  have h := (((hp (-t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hasDerivAt_neg t).hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  show mfderiv 𝓘(ℝ) I (fun u ↦ (T.loop i u).proj) (-t) ((1 : ℝ) • (-1 : ℝ)) = _
  rw [one_smul]
  exact map_neg (mfderiv 𝓘(ℝ) I (fun u ↦ (T.loop i u).proj) (-t)) (1 : ℝ)

/-- The square turned over. -/
def turnOver (q : ℝ × ℝ) : ℝ × ℝ := (q.1, 1 - q.2)

lemma turnOver_turnOver (q : ℝ × ℝ) : turnOver (turnOver q) = q := by
  simp [turnOver]

lemma mapsTo_turnOver : MapsTo turnOver (Icc (0 : ℝ × ℝ) 1) (Icc 0 1) := fun _ ⟨h₀, h₁⟩ ↦
  ⟨⟨h₀.1, (mapsTo_one_sub ⟨h₀.2, h₁.2⟩).1⟩, h₁.1, (mapsTo_one_sub ⟨h₀.2, h₁.2⟩).2⟩

omit [TopologicalSpace M] in
lemma image_turnOver (f : ℝ × ℝ → M) :
    (f ∘ turnOver) '' Icc (0 : ℝ × ℝ) 1 = f '' Icc (0 : ℝ × ℝ) 1 := by
  refine Subset.antisymm ?_ fun x ⟨q, hq, e⟩ ↦
    ⟨turnOver q, mapsTo_turnOver hq, by rw [comp_apply, turnOver_turnOver, e]⟩
  rintro x ⟨q, hq, rfl⟩
  exact ⟨turnOver q, mapsTo_turnOver hq, rfl⟩

lemma contDiff_turnOver : ContDiff ℝ ∞ turnOver :=
  contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

lemma hasMFDerivAt_turnOver (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) turnOver q
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
  (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub 1)).hasMFDerivAt

omit [FiniteDimensional ℝ E] in
/-- The differential of a turned coupon. -/
lemma differential_coupon_turnOver (c : Fin T.numCoupons) (q v : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c ∘ turnOver) q v =
      differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) (turnOver q) (v.1, -v.2) :=
  DFunLike.congr_fun ((((T.smooth_coupon c).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (hasMFDerivAt_turnOver q)).mfderiv) v

variable {T} (rev : Fin T.numCoupons → CouponLabel κ Coupon)
  (hb : ∀ c, (rev c).bottom = (T.label c).top) (ht : ∀ c, (rev c).top = (T.label c).bottom)

/-- The places of the coupons on the turned coupons. -/
def turnedPort : (Σ c, (T.label c).Port) ≃ Σ c, (rev c).Port :=
  Equiv.sigmaCongrRight fun c ↦ (Equiv.sumComm _ _).trans
    ((finCongr (congrArg List.length (hb c).symm)).sumCongr
      (finCongr (congrArg List.length (ht c).symm)))

omit [FiniteDimensional ℝ E] in
/-- A place has its end and point on the turned coupon, turned over, and runs the same way. -/
lemma turnedPort_spec (x : Σ c, (T.label c).Port) :
    (rev (turnedPort rev hb ht x).1).portEnd (turnedPort rev hb ht x).2 =
        (T.label x.1).portEnd x.2 ∧
      turnOver ((rev (turnedPort rev hb ht x).1).portPoint (turnedPort rev hb ht x).2) =
        (T.label x.1).portPoint x.2 ∧
      (rev (turnedPort rev hb ht x).1).arrives (turnedPort rev hb ht x).2 =
        !(T.label x.1).arrives x.2 := by
  obtain ⟨c, j | j⟩ := x
  · show (rev c).portEnd (.inr (Fin.cast (congrArg List.length (ht c).symm) j)) = _ ∧
      turnOver ((rev c).portPoint (.inr (Fin.cast (congrArg List.length (ht c).symm) j))) = _ ∧
      (rev c).arrives (.inr (Fin.cast (congrArg List.length (ht c).symm) j)) = _
    simp [CouponLabel.portEnd, CouponLabel.portPoint, CouponLabel.arrives, turnOver, ht c]
  · show (rev c).portEnd (.inl (Fin.cast (congrArg List.length (hb c).symm) j)) = _ ∧
      turnOver ((rev c).portPoint (.inl (Fin.cast (congrArg List.length (hb c).symm) j))) = _ ∧
      (rev c).arrives (.inl (Fin.cast (congrArg List.length (hb c).symm) j)) = _
    simp [CouponLabel.portEnd, CouponLabel.portPoint, CouponLabel.arrives, turnOver, hb c]

variable (T) in
/-- A ribbon graph with every strand running backwards and every coupon turned over, coloured by the
given labels, whose rows are those of the graph exchanged. -/
@[reducible]
def reverseWith : EmbeddedRibbonGraph κ Coupon I M :=
  { T with
    loop := fun i t ↦ T.loop i (-t)
    edge := fun i t ↦ T.edge i (1 - t)
    coupon := fun c ↦ T.coupon c ∘ turnOver
    label := rev
    endpoint := (((Equiv.refl _).prodCongr Fin.revPerm).trans T.endpoint).trans
      ((turnedPort rev hb ht).sumCongr (Equiv.refl _))
    isFramedLinkBand :=
      { smooth := fun i ↦ (T.isFramedLinkBand.smooth i).comp contDiff_neg.contMDiff
        periodic := fun i t ↦ by
          show T.loop i (-(t + 1)) = T.loop i (-t)
          rw [neg_add, ← sub_eq_add_neg, (T.isFramedLinkBand.periodic i).sub_eq]
        injective := fun i j s t h ↦ by
          obtain ⟨hij, k, hk⟩ := T.isFramedLinkBand.injective i j _ _ h
          refine ⟨hij, -k, ?_⟩
          push_cast
          linarith
        independent := fun i t ↦ by
          rw [T.curveVelocity_loop_neg i t]
          exact LinearIndependent.pair_iff.2 fun a b h ↦
            (LinearIndependent.pair_iff.1 (T.isFramedLinkBand.independent i (-t)) (-a) b
              (by rw [← h, neg_smul, smul_neg])).imp_left neg_eq_zero.1 }
    smooth_edge := fun i ↦ (T.smooth_edge i).comp
      (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn mapsTo_one_sub
    independent_edge := fun i t ht ↦ by
      rw [T.mfderivWithin_edge_one_sub i ht]
      exact LinearIndependent.pair_iff.2 fun a b h ↦
        (LinearIndependent.pair_iff.1 (T.independent_edge i _ (mapsTo_one_sub ht)) (-a) b
          (by rw [← h, neg_smul, smul_neg])).imp_left neg_eq_zero.1
    smooth_coupon := fun c ↦ (T.smooth_coupon c).comp contDiff_turnOver.contMDiff
    immersed_coupon := fun c q hq v w h ↦ by
      rw [T.differential_coupon_turnOver, T.differential_coupon_turnOver] at h
      have e := T.immersed_coupon c _ (mapsTo_turnOver hq) h
      exact Prod.ext (congrArg Prod.fst e :) (neg_injective (congrArg Prod.snd e :))
    injOn_edge := fun p hp q hq h ↦ by
      have := @T.injOn_edge (p.1, 1 - p.2) (mapsTo_one_sub hp) (q.1, 1 - q.2)
        (mapsTo_one_sub hq) h
      exact Prod.ext (Prod.ext_iff.1 this).1 (sub_right_inj.1 (Prod.ext_iff.1 this).2)
    injOn_coupon := fun p hp q hq h ↦ by
      have := @T.injOn_coupon (p.1, turnOver p.2) (mapsTo_turnOver hp) (q.1, turnOver q.2)
        (mapsTo_turnOver hq) h
      refine Prod.ext (Prod.ext_iff.1 this).1 ?_
      rw [← turnOver_turnOver p.2, ← turnOver_turnOver q.2]
      exact congrArg turnOver (Prod.ext_iff.1 this).2
    loop_ne_edge := fun i j s t ht ↦ T.loop_ne_edge i j (-s) _ (mapsTo_one_sub ht)
    loop_notMem_coupon := fun i s c ↦ by
      rw [image_turnOver]; exact T.loop_notMem_coupon i (-s) c
    edge_notMem_coupon := fun i t ht c ↦ by
      rw [image_turnOver]
      exact T.edge_notMem_coupon i _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ c
    end_notMem_coupon := fun i b e h c ↦ by
      rw [image_turnOver]
      have hb' : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
      rw [hb']
      refine T.end_notMem_coupon i b.rev e ?_ c
      cases h' : T.endpoint (i, b.rev) <;> simp_all
    attached := fun i b c p h ↦ by
      cases h' : T.endpoint (i, b.rev) with
      | inr e => simp_all
      | inl x =>
        have hx : turnedPort rev hb ht x = ⟨c, p⟩ := by simp_all
        obtain ⟨h₁, h₂, h₃⟩ := turnedPort_spec rev hb ht x
        rw [hx] at h₁ h₂ h₃
        obtain ⟨d, j⟩ := x
        obtain rfl : d = c := congrArg Sigma.fst hx
        obtain ⟨hcol, harr, hpt, a, e, ha, hae, hv, hn⟩ := T.attached i b.rev d j h'
        have hb' : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
        have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
        refine ⟨hcol.trans (congrArg Prod.fst h₁).symm, ?_, ?_, a, e, ?_, hae, ?_, ?_⟩
        · rw [h₃, ← harr]
          fin_cases b <;> rfl
        · rw [comp_apply, h₂, hb']
          exact hpt
        · rwa [h₁]
        · rw [T.mfderivWithin_edge_one_sub i hbI, hb', hv, T.differential_coupon_turnOver, h₂,
            show ((0, -1) : ℝ × ℝ) = -(0, 1) by simp, map_neg, smul_neg]
          rfl
        · rw [T.differential_coupon_turnOver, h₂, neg_zero, hb']
          exact hn }

omit [FiniteDimensional ℝ E] in
/-- The turned graph fills the same set. -/
lemma image_reverseWith : (T.reverseWith rev hb ht).image = T.image := by
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun e ↦ ?_) (iUnion_congr fun c ↦ ?_)
  · rcases e with i | i
    · show (fun t ↦ (T.loop i (-t)).proj) '' univ = _
      rw [← image_image (fun u ↦ (T.loop i u).proj) fun t : ℝ ↦ -t,
        image_univ_of_surjective neg_surjective]
      rfl
    · show (fun t ↦ (T.edge i (1 - t)).proj) '' Icc (0 : ℝ) 1 = _
      rw [← image_image (fun u ↦ (T.edge i u).proj) fun t : ℝ ↦ 1 - t]
      simp only [image_const_sub_Icc, sub_zero, sub_self]
      rfl
  · exact image_turnOver (T.coupon c)

omit [FiniteDimensional ℝ E] in
/-- At every parameter a backwards strand has a point of the strand and the opposite velocity. -/
lemma exists_time_reverseWith (e : T.Strand) {t : ℝ}
    (h : t ∈ (T.reverseWith rev hb ht).domain e) :
    ∃ t' ∈ T.domain e, (T.reverseWith rev hb ht).band e t = T.band e t' ∧
      (T.reverseWith rev hb ht).velocity e t = -T.velocity e t' := by
  rcases e with i | i
  · refine ⟨-t, trivial, rfl, ?_⟩
    show (mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.loop i (-u)).proj) univ t (1 : ℝ) : E) =
      -(mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.loop i u).proj) univ (-t) (1 : ℝ) : E)
    rw [mfderivWithin_univ, mfderivWithin_univ]
    exact T.curveVelocity_loop_neg i t
  · exact ⟨1 - t, mapsTo_one_sub h, rfl, T.mfderivWithin_edge_one_sub i h⟩

variable (T) in
/-- A ribbon graph without coupons with every arc running backwards. -/
@[reducible]
def reverseEdges (hc : T.numCoupons = 0) : EmbeddedRibbonGraph κ Coupon I M :=
  have : IsEmpty (Fin T.numCoupons) := by rw [hc]; infer_instance
  T.reverseWith T.label isEmptyElim isEmptyElim

end EmbeddedRibbonGraph

/-- The reflection of space in its first two coordinates' plane. -/
def axisFlip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).trans (ContinuousLinearEquiv.piCongrRight fun i : Fin 3 ↦
    if i = 2 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm

lemma axisFlip_apply (q : EuclideanSpace ℝ (Fin 3)) : axisFlip q = !₂[q 0, q 1, -q 2] := by
  ext i; fin_cases i <;> simp [axisFlip]

lemma isOrientationReversing_axisFlip :
    IsOrientationReversing (standardOrientation 3) (standardOrientation 3) axisFlip := fun x ↦ by
  have hd : differential (𝓡 3) (𝓡 3) axisFlip x =
      (axisFlip : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    mfderiv_eq_fderiv.trans axisFlip.fderiv
  rw [hd]
  refine (preservesOrientation_or_neg axisFlip.bijective _ _).resolve_left fun h ↦ ?_
  have := (preservesOrientation_self_iff_det_pos _ _).1 h
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at this
  simp [LinearMap.toMatrix_apply, axisFlip_apply] at this
  linarith

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
  {rev : Fin M.graph.numCoupons → CouponLabel (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r))}
  (hb : ∀ c, (rev c).bottom = (M.graph.label c).top)
  (ht : ∀ c, (rev c).top = (M.graph.label c).bottom)

lemma mapsTo_reverseWith_complement :
    ∀ p : ↥(M.graph.reverseWith rev hb ht).imageᶜ, p.1 ∈ M.graph.imageᶜ := fun p ↦
  (EmbeddedRibbonGraph.image_reverseWith rev hb ht) ▸ p.2

/-- The complement of the backwards graph as that of the graph. -/
def reverseComplement : C(↥(M.graph.reverseWith rev hb ht).imageᶜ, M.Complement) :=
  ⟨fun p ↦ ⟨p.1, M.mapsTo_reverseWith_complement hb ht p⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- A meridian of a backwards strand for the opposite orientation is one of the strand. -/
lemma isMeridianLoop_reverse (e : M.graph.Strand)
    {γ : C(Circle, ↥(M.graph.reverseWith rev hb ht).imageᶜ)}
    (h : IsMeridianLoop (-M.bordism.orientation) (M.graph.reverseWith rev hb ht).image
      ((M.graph.reverseWith rev hb ht).curve e) ((M.graph.reverseWith rev hb ht).domain e) γ) :
    IsMeridianLoop M.bordism.orientation M.graph.image (M.graph.curve e) (M.graph.domain e)
      ((M.reverseComplement hb ht).comp γ) := by
  obtain ⟨φ, hφ, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  obtain ⟨c, hc, hdom⟩ : ∃ c : ℝ,
      (∀ t, (M.graph.reverseWith rev hb ht).curve e t = M.graph.curve e (c - t)) ∧
        MapsTo (fun t ↦ c - t) (M.graph.domain e) (M.graph.domain e) := by
    rcases e with i | i
    · exact ⟨0, fun t ↦ congrArg (fun u ↦ (M.graph.loop i u).proj) (zero_sub t).symm,
        fun _ _ ↦ trivial⟩
    · exact ⟨1, fun t ↦ rfl, EmbeddedRibbonGraph.mapsTo_one_sub⟩
  refine ⟨φ ∘ axisFlip, fun x ↦ ?_, hinj.comp axisFlip.injective, ?_, fun x ↦ ?_,
    ⟨fun z ↦ c - s (-z), fun a b hab ↦ sub_lt_sub_left (hs (neg_lt_neg hab)) _,
      continuous_const.sub (hsc.comp continuous_neg), fun z ↦ ⟨?_, ?_⟩⟩, fun w ↦ ?_⟩
  · exact (axisFlip.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hφ _)
  · have h1 : IsOrientationPreserving (-standardOrientation 3) M.bordism.orientation φ := by
      have h2 := isOrientationPreserving_neg_neg_iff.2 hor
      rwa [neg_neg] at h2
    exact h1.comp isOrientationReversing_axisFlip (fun x ↦ (hφ x).mdifferentiableAt (by simp))
      (axisFlip.toDiffeomorph.mdifferentiable (by simp))
  · rw [← EmbeddedRibbonGraph.image_reverseWith rev hb ht]
    simp [hK, axisFlip_apply]
  · exact hdom (hsa (-z)).1
  · show φ (axisFlip !₂[0, 0, z]) = M.graph.curve e (c - s (-z))
    rw [axisFlip_apply, ← hc]
    exact (by simpa using (hsa (-z)).2)
  · show (γ w : M.Carrier) = φ (axisFlip _)
    rw [axisFlip_apply, hw w]
    simp

lemma reverse_basePoints :
    M.bordism.reverse.inFace '' range T.basePoint ∪ M.bordism.reverse.outFace '' range S.basePoint =
      M.basePoints :=
  union_comm _ _

/-- The cobordism backwards, the arcs running the other way and the coupons turned over with the
given labels; every component that misses its outgoing surface must hold an arc with a projective
colour. -/
def reverseWith
    (rev : Fin M.graph.numCoupons → CouponLabel (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)))
    (hb : ∀ c, (rev c).bottom = (M.graph.label c).top)
    (ht : ∀ c, (rev c).top = (M.graph.label c).bottom)
    (h : ∀ x : M.Carrier, Disjoint (connectedComponent x) M.bordism.outBoundary →
      ∃ i, CategoryTheory.Projective (M.graph.edgeColour i) ∧
        (M.graph.edge i 0).proj ∈ connectedComponent x) :
    DecoratedCobordism T S where
  bordism := M.bordism.reverse
  weight := -M.weight
  graph := M.graph.reverseWith rev hb ht
  endEquiv := M.endEquiv.trans (Equiv.sumComm _ _)
  isMarkedEnd i b e he := by
    have h0 := M.isMarkedEnd i b.rev e (by
      cases h' : M.graph.endpoint (i, b.rev) <;> simp_all)
    have hflag : decide (b.rev = 1) = decide (b = 0) ∧ decide (b.rev = 0) = decide (b = 1) := by
      fin_cases b <;> decide
    have hbr : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    have key : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
        (face : X → M.Carrier) (p : TangentBundle (𝓡 2) X) (s : Bool) (c : UnrolledWeightModule r),
        IsMarkedEnd M.graph face p s c i b.rev →
          IsMarkedEnd (M.graph.reverseWith rev hb ht) face p s c i b := by
      intro X _ _ face p s c ⟨hcol, hp, hv, hband⟩
      refine ⟨hcol, ?_, fun hv' ↦ hv ?_, ?_⟩
      · show (M.graph.edge i (1 - ((b : ℕ) : ℝ))).proj = _
        rw [hbr]; exact hp
      · obtain ⟨u, hu⟩ := hv'
        refine ⟨-u, (map_neg _ u).trans ((congrArg Neg.neg hu).trans ?_)⟩
        show -(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (M.graph.edge i (1 - u)).proj)
          (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ)) = _
        rw [M.graph.mfderivWithin_edge_one_sub i hbI, ← hbr]
        exact neg_neg _
      · show ∃ a : ℝ, 0 < a ∧ (M.graph.edge i (1 - ((b : ℕ) : ℝ))).2 = _
        rw [hbr]; exact hband
    rw [Equiv.trans_apply]
    revert h0
    rcases M.endEquiv e with p | p <;> rintro ⟨h1, h2⟩
    · exact ⟨key _ _ _ _ h1, hflag.1.symm.trans h2⟩
    · exact ⟨key _ _ _ _ h1, hflag.2.symm.trans h2⟩
  image_inter_boundary :=
    (congrArg (· ∩ _) (EmbeddedRibbonGraph.image_reverseWith rev hb ht)).trans
      (M.image_inter_boundary.trans (union_comm _ _))
  omega := RelativeCohomologyOne.map (M.reverseComplement hb ht)
    (fun _ h ↦ M.reverse_basePoints.subset h) M.omega
  omega_inFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_outFace ((M.reverseComplement hb ht).comp f) (fun _ hx ↦
      M.reverse_basePoints.subset (h hx)) hf)
  omega_outFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_inFace ((M.reverseComplement hb ht).comp f) (fun _ hx ↦
      M.reverse_basePoints.subset (h hx)) hf)
  omega_meridian e γ hγ := by
    refine (congrArg (UnrolledWeightModule.weightDegree · (M.graph.strandColour e)) ?_).mpr
      (M.omega_meridian e _ (M.isMeridianLoop_reverse hb ht e hγ))
    exact (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
      (congrArg _ (singularHomologyMap_loopHomologyClass _ γ))
  admissible x hx := by
    obtain ⟨i, hi, hx'⟩ := h x hx
    suffices hs : (M.graph.edge i (1 - 0)).proj ∈ connectedComponent (show M.Carrier from x) from
      Or.inl ⟨Sum.inr i, hi, hs⟩
    rw [sub_zero, connectedComponent_eq hx']
    have hp : ContinuousOn (fun t ↦ (M.graph.edge i t).proj) (Icc 0 1) :=
      (FiberBundle.continuous_proj _ _).comp_continuousOn (M.graph.smooth_edge i).continuousOn
    exact (isPreconnected_Icc.image _ hp).subset_connectedComponent
      ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩

/-- The cobordism backwards, for a graph of arcs only. -/
def reverse (hc : M.graph.numCoupons = 0)
    (h : ∀ x : M.Carrier, ¬ Disjoint (connectedComponent x) M.bordism.outBoundary) :
    DecoratedCobordism T S :=
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; infer_instance
  M.reverseWith M.graph.label isEmptyElim isEmptyElim fun x hx ↦ (h x hx).elim

end DecoratedCobordism

end Canon

end
