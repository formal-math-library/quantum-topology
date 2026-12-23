import Canon.Other.Proofs.Lemmas.Skein.StripModel.Point
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# Framed points and edges of the models in coordinates

A framed point over the model triangle or square is a point of the coordinate set with a vector of
`ℝ × ℝ × ℝ`. Transversality to the boundary is a movement of the level, and two boundary points
lie on one edge when they have the same level and, where a point is left out, places of one sign.
-/

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StripModel

open Bigon

variable {b : Bool}

/-- The differential of the coordinates. -/
def coordDeriv (b : Bool) (q : (surface b).punctured × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] Spot :=
  mfderiv thickeningModel 𝓘(ℝ, Spot) (coordAt b) q

/-- The differential of the point with given coordinates. -/
def pointDeriv (b : Bool) (p : Spot) : Spot →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ, Spot) thickeningModel (pointAt b) (stripSet b) p

lemma hasMFDerivWithinAt_pointAt {p : Spot} (hp : p ∈ stripSet b) :
    HasMFDerivWithinAt 𝓘(ℝ, Spot) thickeningModel (pointAt b) (stripSet b) p (pointDeriv b p) :=
  ((contMDiffOn_pointAt b p hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt

lemma hasMFDerivAt_coordAt (q : (surface b).punctured × ℝ) :
    HasMFDerivAt thickeningModel 𝓘(ℝ, Spot) (coordAt b) q (coordDeriv b q) :=
  ((contMDiff_coordAt b q).mdifferentiableAt (by simp)).hasMFDerivAt

lemma coordDeriv_pointDeriv {p : Spot} (hp : p ∈ stripSet b) (v : Spot) :
    coordDeriv b (pointAt b p) (pointDeriv b p v) = v := by
  have h := (hasMFDerivAt_coordAt (pointAt b p)).comp_hasMFDerivWithinAt p
    (hasMFDerivWithinAt_pointAt hp)
  have h' : HasMFDerivWithinAt 𝓘(ℝ, Spot) 𝓘(ℝ, Spot) id (stripSet b) p
      (ContinuousLinearMap.id ℝ Spot) := hasMFDerivWithinAt_id (stripSet b) p
  have e := (uniqueMDiffOn_stripSet b p hp).eq
    (h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun a ha => (coordAt_pointAt ha).symm) (coordAt_pointAt hp).symm) h'
  exact DFunLike.congr_fun e v

lemma coordDeriv_bijective (q : (surface b).punctured × ℝ) :
    Function.Bijective (coordDeriv b q) := by
  have hsurj : Function.Surjective (coordDeriv b q) := fun v => ⟨pointDeriv b (coordAt b q) v, by
    have h := coordDeriv_pointDeriv (coordAt_mem q) v
    rwa [pointAt_coordAt] at h⟩
  refine ⟨?_, hsurj⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (coordDeriv b q : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] Spot)) (by simp)).2 hsurj

lemma pointDeriv_coordDeriv (q : (surface b).punctured × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    pointDeriv b (coordAt b q) (coordDeriv b q w) = w := by
  refine (coordDeriv_bijective q).injective ?_
  have h := coordDeriv_pointDeriv (coordAt_mem q) (coordDeriv b q w)
  rwa [pointAt_coordAt] at h

lemma pointDeriv_injective {p : Spot} (hp : p ∈ stripSet b) :
    Function.Injective (pointDeriv b p) :=
  Function.LeftInverse.injective (coordDeriv_pointDeriv hp)

lemma pointDeriv_vertical {p : Spot} (hp : p ∈ stripSet b) (a : ℝ) :
    pointDeriv b p (0, 0, a) = ((0 : EuclideanSpace ℝ (Fin 2)), a) := by
  have hl : HasFDerivWithinAt (fun r : ℝ => ((p.1, p.2.1, r) : Spot))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) univ p.2.2 :=
    ((hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_const p.2.1 _).prodMk
      (hasFDerivAt_id p.2.2))).hasFDerivWithinAt
  have h := (hasMFDerivWithinAt_pointAt hp).comp (u := stripSet b) p.2.2 hl.hasMFDerivWithinAt
    fun r _ => show (p.1, p.2.1, r) ∈ stripSet b from hp
  have he : ∀ r : ℝ, pointAt b (p.1, p.2.1, r) = ((pointAt b p).1, r) := fun r => rfl
  have h' : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel
      (fun r : ℝ => (((pointAt b p).1, r) : (surface b).punctured × ℝ)) univ p.2.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivWithinAt_const _ _ _).prodMk (hasMFDerivWithinAt_id _ _)
  have e := (uniqueMDiffWithinAt_univ _).eq
    (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (he r).symm) (he _).symm) h'
  exact DFunLike.congr_fun e a

/-! ### The boundary -/

/-- The differential of the coordinates, composed of those of the reflection and of the bigon. -/
lemma coordDeriv_apply (q : (surface b).punctured × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    coordDeriv b q w = spotDeriv (toBigon b q.1, q.2)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (toBigon b) q.1 w.1, w.2) := by
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (toBigon b) q.1 :=
    (contMDiff_toBigon b q.1).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt thickeningModel thickeningModel (Prod.map (toBigon b) id) q :=
    hd.prodMap mdifferentiableAt_id
  have h := mfderiv_comp q (hasMFDerivAt_spotOf (toBigon b q.1, q.2)).mdifferentiableAt hg
  refine (DFunLike.congr_fun h w).trans ?_
  show spotDeriv (toBigon b q.1, q.2)
    (mfderiv thickeningModel thickeningModel (Prod.map (toBigon b) id) q w) = _
  rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
  rfl

/-- Over an edge the first component of the differential of the coordinates is a non-zero
multiple of the movement of the level. -/
lemma pointDeriv_fst_eq_zero_iff {p : Spot} (hp : p ∈ stripSet b) (hx : p.1 = 0 ∨ p.1 = 1)
    (v : Spot) : (pointDeriv b p v).1 0 = 0 ↔ v.1 = 0 := by
  set q := pointAt b p
  have hq : coordAt b q = p := coordAt_pointAt hp
  have hb : (𝓡∂ 2).IsBoundaryPoint q.1 := isBoundaryPoint_iff.2 (by rw [hq]; exact hx)
  have hb' : (𝓡∂ 2).IsBoundaryPoint (toBigon b q.1) :=
    (Bigon.isBoundaryPoint_iff (q := (toBigon b q.1, q.2))).2 (by
      show (coordAt b q).1 = 0 ∨ (coordAt b q).1 = 1
      rwa [hq])
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (toBigon b) q.1 :=
    (contMDiff_toBigon b q.1).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (toBigon b) q.1
  have hp' : p = spotOf (toBigon b q.1, q.2) := hq.symm
  have key : ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      (coordDeriv b q w).1 = 0 ↔ D w.1 0 = 0 := fun w => by
    rw [coordDeriv_apply, ← Bigon.pointDeriv_fst_eq_zero_iff (p := p) hx, hp',
      Bigon.pointDeriv_spotDeriv]
    rfl
  set w := pointDeriv b p v
  have hv : coordDeriv b q w = v := coordDeriv_pointDeriv hp v
  rw [← hv, key]
  refine ⟨mfderiv_apply_zero_of_isBoundaryPoint hd hb hb' w.1, fun h0 => ?_⟩
  -- the differential carries the line along the boundary onto that line
  by_contra hne
  set u : EuclideanSpace ℝ (Fin 2) := Canon.planePoint 0 1
  have hinj : Function.Injective D := fun x y hxy =>
    (Prod.ext_iff.1 ((coordDeriv_bijective q).injective (a₁ := (x, 0)) (a₂ := (y, 0))
      (by simp only [coordDeriv_apply]; exact congrArg (fun z => spotDeriv _ (z, (0 : ℝ))) hxy))).1
  have hu : D u 0 = 0 := mfderiv_apply_zero_of_isBoundaryPoint hd hb hb' u (by simp [u])
  have hu1 : D u 1 ≠ 0 := fun h1 => by
    have hD : D u = 0 := plane_ext hu h1
    simpa [u] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (hinj (hD.trans (map_zero D).symm))
  have hker : w.1 = (D w.1 1 / D u 1) • u := hinj <| plane_ext
    (by simp [hu, h0]) (by simp [div_mul_cancel₀ _ hu1])
  exact hne (by rw [hker]; simp [u])

/-- Over levels `0` and `1` the points left out. -/
def IsPuncturedLevel (b : Bool) (x : ℝ) : Prop := x = 1 ∨ (b = true ∧ x = 0)

lemma IsPuncturedLevel.ne_zero {x : ℝ} (h : IsPuncturedLevel b x) {p : Spot}
    (hp : p ∈ stripSet b) (hx : p.1 = x) : p.2.1 ≠ 0 := by
  rcases h with h | ⟨hb, h⟩
  exacts [hp.2.1 (hx.trans h), hp.2.2 hb (hx.trans h)]

/-- Two coordinates of boundary points lie on one edge. -/
def SameEdge (b : Bool) (p p' : Spot) : Prop :=
  p.1 = p'.1 ∧ (IsPuncturedLevel b p.1 → 0 < p.2.1 * p'.2.1)

lemma sameEdge_of_sameBoundaryEdge {q q' : (surface b).punctured × ℝ}
    (h : SameBoundaryEdge q.1 q'.1) : SameEdge b (coordAt b q) (coordAt b q') := by
  set B := (𝓡∂ 2).boundary (surface b).punctured
  have hB : q.1 ∈ B := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have hsub := connectedComponentIn_subset B q.1
  let f : (surface b).punctured → Spot := fun z => coordAt b (z, 0)
  have hc : Continuous f :=
    (contMDiff_coordAt b).continuous.comp (continuous_id.prodMk continuous_const)
  have hlev : ∀ z ∈ B, (f z).1 = 0 ∨ (f z).1 = 1 := fun z hz => isBoundaryPoint_iff.1 hz
  have hpre := (isPreconnected_connectedComponentIn (F := B) (x := q.1)).image f hc.continuousOn
  have hq : f q.1 ∈ f '' connectedComponentIn B q.1 := mem_image_of_mem f
      (mem_connectedComponentIn hB)
  have hq' : f q'.1 ∈ f '' connectedComponentIn B q.1 := mem_image_of_mem f h
  have hmem : ∀ p ∈ f '' connectedComponentIn B q.1,
      p ∈ stripSet b ∧ (p.1 = 0 ∨ p.1 = 1) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨coordAt_mem _, hlev z (hsub hz)⟩
  have hx : ∀ p ∈ f '' connectedComponentIn B q.1, p.1 = (f q.1).1 := by
    intro p hp
    have hI := hpre.image Prod.fst continuous_fst.continuousOn
    have key : ∀ a c, a ∈ f '' connectedComponentIn B q.1 →
        c ∈ f '' connectedComponentIn B q.1 → a.1 = 0 → c.1 = 1 → False := by
      intro a c ha hc' ea ec
      obtain ⟨r, hr, hr'⟩ := hI.Icc_subset ⟨a, ha, rfl⟩ ⟨c, hc', rfl⟩
        (show (1 / 2 : ℝ) ∈ Icc a.1 c.1 by rw [ea, ec]; norm_num)
      rcases (hmem r hr).2 with e | e <;> rw [e] at hr' <;> norm_num at hr'
    rcases (hmem p hp).2 with e | e <;> rcases hlev q.1 hB with e' | e'
    exacts [e.trans e'.symm, (key p _ hp hq e e').elim, (key _ p hq hp e' e).elim,
      e.trans e'.symm]
  refine ⟨(hx _ hq').symm, fun hpu => ?_⟩
  by_contra hle
  have hI := hpre.image (fun p : Spot => p.2.1) (continuous_fst.comp continuous_snd).continuousOn
  have m1 : (f q.1).2.1 ∈ (fun p : Spot => p.2.1) '' (f '' connectedComponentIn B q.1) :=
    ⟨_, hq, rfl⟩
  have m2 : (f q'.1).2.1 ∈ (fun p : Spot => p.2.1) '' (f '' connectedComponentIn B q.1) :=
    ⟨_, hq', rfl⟩
  have h0 : (0 : ℝ) ∈ (fun p : Spot => p.2.1) '' (f '' connectedComponentIn B q.1) := by
    have hle' : (f q.1).2.1 * (f q'.1).2.1 ≤ 0 := not_lt.1 hle
    rcases mul_nonpos_iff.1 hle' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hI.Icc_subset m2 m1 ⟨h2, h1⟩
    · exact hI.Icc_subset m1 m2 ⟨h1, h2⟩
  obtain ⟨r, hr, hr0⟩ := h0
  exact hpu.ne_zero (hmem r hr).1 (hx r hr) hr0

lemma sameBoundaryEdge_of_sameEdge {q q' : (surface b).punctured × ℝ}
    (hq : (coordAt b q).1 = 0 ∨ (coordAt b q).1 = 1)
    (h : SameEdge b (coordAt b q) (coordAt b q')) : SameBoundaryEdge q.1 q'.1 := by
  set p := coordAt b q
  set p' := coordAt b q'
  obtain ⟨hx, hy⟩ := h
  set I : Set ℝ := uIcc p.2.1 p'.2.1
  have hI : ∀ y ∈ I, (p.1, y, p.2.2) ∈ stripSet b := by
    intro y hy'
    have hne : IsPuncturedLevel b p.1 → y ≠ 0 := fun hpu e => by
      rcases mem_uIcc.1 (e ▸ hy') with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · nlinarith [hy hpu, mul_nonpos_of_nonpos_of_nonneg h1 h2]
      · nlinarith [hy hpu, mul_nonpos_of_nonneg_of_nonpos h2 h1]
    exact ⟨(coordAt_mem q).1, fun e => hne (.inl e), fun hb e => hne (.inr ⟨hb, e⟩)⟩
  have hc : ContinuousOn (fun y => (pointAt b (p.1, y, p.2.2)).1) I :=
    continuous_fst.comp_continuousOn ((contMDiffOn_pointAt b).continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)) fun y hy' => hI y hy')
  have hsub : (fun y => (pointAt b (p.1, y, p.2.2)).1) '' I ⊆
      (𝓡∂ 2).boundary (surface b).punctured := by
    rintro _ ⟨y, hy', rfl⟩
    exact (isBoundaryPoint_iff (q := pointAt b (p.1, y, p.2.2))).2 (by
      rw [coordAt_pointAt (hI y hy')]; exact hq)
  refine (isPreconnected_uIcc.image _ hc).subset_connectedComponentIn (x := q.1)
    ⟨p.2.1, left_mem_uIcc, congrArg Prod.fst (pointAt_coordAt q)⟩ hsub
    ⟨p'.2.1, right_mem_uIcc, ?_⟩
  show (pointAt b (p.1, p'.2.1, p'.2.2)).1 = q'.1
  rw [hx]
  exact congrArg Prod.fst (pointAt_coordAt q')

/-! ### Framed points -/

/-- The coordinates of a framed point. -/
def frameCoord (b : Bool) (f : FramedPoint (surface b).punctured) : Spot × Spot :=
  (coordAt b f.proj, coordDeriv b f.proj f.2)

/-- The framed point with given coordinates. -/
def frameOf (b : Bool) (c : Spot × Spot) : FramedPoint (surface b).punctured :=
  ⟨pointAt b c.1, pointDeriv b c.1 c.2⟩

lemma frameCoord_frameOf {c : Spot × Spot} (hc : c.1 ∈ stripSet b) :
    frameCoord b (frameOf b c) = c :=
  Prod.ext (coordAt_pointAt hc) (coordDeriv_pointDeriv hc c.2)

lemma frameOf_frameCoord (f : FramedPoint (surface b).punctured) :
    frameOf b (frameCoord b f) = f :=
  TotalSpace.ext (pointAt_coordAt f.proj) (heq_of_eq (pointDeriv_coordDeriv f.proj f.2))

lemma frameCoord_injective (b : Bool) : Function.Injective (frameCoord b) := fun f g h => by
  rw [← frameOf_frameCoord f, h, frameOf_frameCoord]

lemma contMDiff_frameCoord (b : Bool) :
    ContMDiff thickeningModel.tangent 𝓘(ℝ, Spot × Spot) ∞ (frameCoord b) := by
  have h := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, Spot)) (n := ∞)).comp
    ((contMDiff_coordAt b).contMDiff_tangentMap (m := ∞) (by simp))
  rw [modelWithCornersSelf_prod]
  exact h

lemma contMDiffOn_frameOf (b : Bool) :
    ContMDiffOn 𝓘(ℝ, Spot × Spot) thickeningModel.tangent ∞ (frameOf b)
      {c : Spot × Spot | c.1 ∈ stripSet b} := by
  have h := (contMDiffOn_pointAt b).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (uniqueMDiffOn_stripSet b)
  have hs := contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Spot)) (n := ∞)
  rw [modelWithCornersSelf_prod]
  exact (h.comp hs.contMDiffOn fun c hc => hc).congr fun c _ => rfl

/-- A smooth curve of coordinates gives a smooth curve of framed points. -/
lemma contMDiffOn_frameOf_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Spot × Spot} {s : Set E} (hc : ContDiffOn ℝ ∞ c s)
    (hm : ∀ t ∈ s, (c t).1 ∈ stripSet b) :
    ContMDiffOn 𝓘(ℝ, E) thickeningModel.tangent ∞ (fun t => frameOf b (c t)) s :=
  (contMDiffOn_frameOf b).comp hc.contMDiffOn hm

/-- A smooth curve of framed points has smooth coordinates. -/
lemma contDiffOn_frameCoord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → FramedPoint (surface b).punctured} {s : Set E}
    (hc : ContMDiffOn 𝓘(ℝ, E) thickeningModel.tangent ∞ c s) :
    ContDiffOn ℝ ∞ (fun t => frameCoord b (c t)) s :=
  ((contMDiff_frameCoord b).comp_contMDiffOn hc).contDiffOn

/-- The velocity of a curve given in coordinates, within its set of times. -/
lemma mfderivWithin_pointAt {c : ℝ → Spot} {s : Set ℝ} {t : ℝ} {v : Spot} (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) (hm : MapsTo c s (stripSet b))
    (hc : HasDerivWithinAt c v s t) :
    mfderivWithin 𝓘(ℝ) thickeningModel (fun u => pointAt b (c u)) s t (1 : ℝ) =
      pointDeriv b (c t) v := by
  have h := (hasMFDerivWithinAt_pointAt (hm ht)).comp t
    hc.hasFDerivWithinAt.hasMFDerivWithinAt hm
  show mfderivWithin 𝓘(ℝ) thickeningModel (pointAt b ∘ c) s t (1 : ℝ) = _
  rw [h.mfderivWithin hs.uniqueMDiffWithinAt]
  exact congrArg (pointDeriv b (c t)) (one_smul ℝ v)

/-- The coordinates of a velocity, within its set of times. -/
lemma hasDerivWithinAt_coordAt {γ : ℝ → (surface b).punctured × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ s t) :
    HasDerivWithinAt (fun u => coordAt b (γ u))
      (coordDeriv b (γ t) (mfderivWithin 𝓘(ℝ) thickeningModel γ s t (1 : ℝ))) s t := by
  have h := (hasMFDerivAt_coordAt (γ t)).comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
    ((hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring (by
      erw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl)))

end Canon.Skein.StripModel
