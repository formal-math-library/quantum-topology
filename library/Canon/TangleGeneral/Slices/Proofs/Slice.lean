import Canon.TangleGeneral.Slices.Proofs.Equivalence

/-!
# Slices of tangles without critical points of the last time

The middle of the span of the last intervals is a level of the last time which a family without
critical points of that time meets transversely.  The level cuts the family in a family of one
dimension less, in one direction less, and at each point of the cut the framing gives a label:
the normal plane of the cut and the path of the straightened framing.  This commutes with maps of
parameters, and the cut of a product is the family with its paths waiting for half of the time.

## Main definitions

* `TangleGeneral.Slices.atTime`: points placed at a last time depending on the parameter.
* `TangleGeneral.Slices.sliceBord`: the cut of a family of bordisms.
* `TangleGeneral.Slices.sliceSimplex`: **the slice**, with its labels.
* `TangleGeneral.Slices.ofRegular`: slicing, at a fixed index.

## Main results

* `TangleGeneral.Slices.sliceSimplex_spatial`: slices commute with maps of parameters.
* `TangleGeneral.Slices.toRegular_comp_ofRegular`: the slice of a product waits.
* `TangleGeneral.Slices.isWeakEquivalence_toRegular_app`: **products of sliced tangles are weak
  equivalences onto the tangles without critical points of the last time**, level by level.
-/

open CategoryTheory Simplicial Opposite ContinuousLinearMap HigherBord HigherTangle Set
open scoped ContDiff Manifold

noncomputable section

namespace TangleGeneral.Slices

variable {r e n d l m : ℕ}

section Level

/-- A point placed at the last time given at its parameter. -/
def atTime (c : ExtSimplex l → ℝ) (x : Total r d l) : Total r (d + 1) l :=
  (x.1, Fin.snoc x.2.1 (c x.2.2), x.2.2)

/-- A vector placed at the last time given by its simplex coordinates. -/
def atTimeAmbient (C : (Fin (l + 1) → ℝ) → ℝ) (z : Ambient r d l) : Ambient r (d + 1) l :=
  Ambient.addBox (C z.2.2) z

/-- Forgetting the last time undoes placing a point at a time. -/
theorem initBox_atTime (c : ExtSimplex l → ℝ) (x : Total r d l) : (atTime c x).initBox = x :=
  Prod.ext rfl (Prod.ext (funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i) rfl)

/-- Placing points at a smooth time is continuous. -/
theorem continuous_atTime {c : ExtSimplex l → ℝ} (hc : Continuous c) :
    Continuous (atTime c : Total r d l → Total r (d + 1) l) :=
  continuous_fst.prodMk ((Continuous.finSnoc (A := fun _ => ℝ)
    (continuous_fst.comp continuous_snd)
    (hc.comp (continuous_snd.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

/-- Placing vectors at a smooth time is smooth. -/
theorem contDiff_atTimeAmbient {C : (Fin (l + 1) → ℝ) → ℝ} (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (atTimeAmbient C : Ambient r d l → Ambient r (d + 1) l) := by
  refine contDiff_fst.prodMk ((contDiff_pi.2 fun i => ?_).prodMk (contDiff_snd.comp contDiff_snd))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [Function.comp_def] using hC.comp (contDiff_snd.comp contDiff_snd)
  · simpa [Function.comp_def] using (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)

/-- The derivative of placing at a time. -/
theorem fderiv_atTimeAmbient {C : (Fin (l + 1) → ℝ) → ℝ} (hC : ContDiff ℝ ∞ C)
    (x v : Ambient r d l) :
    fderiv ℝ (atTimeAmbient C) x v = Ambient.addBox (fderiv ℝ C x.2.2 v.2.2) v := by
  let π : Ambient r d l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  let τ : Fin (d + 1) → Ambient r d l →L[ℝ] ℝ :=
    Fin.snoc (α := fun _ => Ambient r d l →L[ℝ] ℝ)
      (fun i => (ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))))
      ((fderiv ℝ C x.2.2).comp π)
  have hmid : HasFDerivAt
      (fun z : Ambient r d l => Fin.snoc (α := fun _ => ℝ) z.2.1 (C z.2.2))
      (ContinuousLinearMap.pi τ) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last, τ]
      exact (hC.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x π.hasFDerivAt
    · simp only [Fin.snoc_castSucc, τ]
      exact ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
            ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))).hasFDerivAt
  have h : HasFDerivAt (atTimeAmbient C : Ambient r d l → Ambient r (d + 1) l) _ x :=
    hasFDerivAt_fst.prodMk (hmid.prodMk π.hasFDerivAt)
  rw [h.fderiv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [τ, π, Ambient.addBox]

/-- The preimage of a family under placing at a smooth time, in the ambient space. -/
theorem image_preimage_atTime {c : ExtSimplex l → ℝ} {C : (Fin (l + 1) → ℝ) → ℝ}
    (hC : ∀ s : ExtSimplex l, C s.1 = c s) (M : Set (Total r (d + 1) l)) :
    Total.toAmbient '' (atTime c ⁻¹' M) = atTimeAmbient C ⁻¹' (Total.toAmbient '' M) := by
  refine image_toAmbient_preimage (g := atTimeAmbient C) (fun x => ?_) (fun _ => rfl) M
  simp [atTime, atTimeAmbient, Total.toAmbient, Ambient.addBox, hC]

/-- **A level cuts transversely where a family submerses onto some of the last times.**  Then
every projection of the cut whose values lift to directions of the times and the parameters is
submersive there. -/
theorem isSubmersiveOnAt_atTime {c : ExtSimplex l → ℝ} (hc : ExtSimplex.IsSmooth c) {b : ℕ}
    {M : Set (Total r (d + 1) l)} {i : Fin (d + 1)} {x : Total r d l}
    (h : IsSubmersiveOnAt (b + 1 + l) (Total.toAmbient '' M) (cutProj r (d + 1) l i)
      (Submodule.prod ⊤ (simplexDirection l)) (atTime c x).toAmbient)
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G}
    (hmaps : ∀ v : Ambient r d l, v.2.2 ∈ simplexDirection l → p v ∈ T)
    (hsurj : ∀ w ∈ T, ∃ z : Ambient r d l, z.2.2 ∈ simplexDirection l ∧ p z = w)
    (hdep : ∀ v z : Ambient r d l, v.2.2 = z.2.2 →
      (∀ j : Fin d, i ≤ j.castSucc → v.2.1 j = z.2.1 j) → p v = p z) :
    IsSubmersiveOnAt (b + l) (Total.toAmbient '' (atTime c ⁻¹' M)) p T x.toAmbient := by
  obtain ⟨C, hC, hCc⟩ := hc
  have hg := fderiv_atTimeAmbient (r := r) (d := d) hC x.toAmbient
  have hx : atTimeAmbient C x.toAmbient = (atTime c x).toAmbient := by
    simp [atTime, atTimeAmbient, Total.toAmbient, Ambient.addBox, hCc]
  rw [image_preimage_atTime hCc]
  refine isSubmersiveOnAt_preimage (contDiff_atTimeAmbient hC) ?_ (hx.symm ▸ h)
    (range_sup_tangentSpace_eq_top (hx.symm ▸ h) (fun v hv => ?_) fun v => ?_) ?_ ?_
  · rw [finrank_ambient, finrank_ambient]
    omega
  · have h0 : v.2.2 = 0 := congrArg Prod.snd hv
    have hl : v.2.1 (Fin.last d) = 0 :=
      congrFun (congrArg Prod.fst hv) ⟨Fin.last d, Fin.le_last i⟩
    refine ⟨(v.1, fun j => v.2.1 j.castSucc, v.2.2), ?_⟩
    change fderiv ℝ (atTimeAmbient C) x.toAmbient _ = v
    rw [hg]
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Ambient.addBox, h0, hl]
  · refine ⟨(0, 0, v.2.2), trivial, ?_⟩
    change (v - fderiv ℝ (atTimeAmbient C) x.toAmbient (0, 0, v.2.2)).2.2 ∈ simplexDirection l
    rw [hg]
    simp [Ambient.addBox]
  · intro v hv
    rw [hg] at hv
    exact hmaps v hv.2
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hsurj w hw
    refine ⟨cutProj r (d + 1) l i (fderiv ℝ (atTimeAmbient C) x.toAmbient z),
      ⟨trivial, by rw [hg]; exact hz⟩, fun τ hτ => ?_⟩
    rw [hg] at hτ
    have h2 : τ.2.2 = z.2.2 := congrArg Prod.snd hτ
    have h1 : ∀ j : {j // i ≤ j}, τ.2.1 j.1 =
        (Ambient.addBox (fderiv ℝ C x.toAmbient.2.2 z.2.2) z).2.1 j.1 :=
      fun j => congrFun (congrArg Prod.fst hτ) j
    refine ⟨(τ.1, fun j => τ.2.1 j.castSucc, τ.2.2), ?_, hdep _ z h2 fun j hj => ?_⟩
    · rw [hg]
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [Ambient.addBox, h2] using (h1 ⟨Fin.last d, Fin.le_last i⟩).symm
      · simp [Ambient.addBox]
    · simpa [Ambient.addBox] using h1 ⟨j.castSucc, hj⟩

/-- A fibre of a cut is the preimage of the fibre under the inclusion moved to the level. -/
theorem fibre_atTime (c : ExtSimplex l → ℝ) (M : Set (Total r (d + 1) l)) (s : ExtSimplex l) :
    fibre (atTime c ⁻¹' M) s =
      (fun v => inclTime r d v + c s • lastVec r d) ⁻¹' fibre M s := by
  ext v
  have h : ∀ w : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)), w = inclTime r d v + c s • lastVec r d →
      ((fun i => w (Sum.inl i), fun j => w (Sum.inr j), s) : Total r (d + 1) l) =
        atTime c ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) : Total r d l) := by
    rintro w rfl
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) rfl)
    · simp [inclTime, lastVec, atTime]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp [inclTime, lastVec, atTime, Fin.castSucc_ne_last]
  change _ ∈ M ↔ _ ∈ M
  rw [h _ rfl]

/-- The inclusion moved to a level is smooth. -/
theorem contDiff_inclTime_add (u : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    ContDiff ℝ ∞ fun v => inclTime r d v + u :=
  (inclTime r d).toContinuousLinearMap.contDiff.add contDiff_const

/-- The derivative of the inclusion moved to a level is the inclusion. -/
theorem fderiv_inclTime_add (u : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)))
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    fderiv ℝ (fun v => inclTime r d v + u) v = (inclTime r d).toContinuousLinearMap :=
  ((inclTime r d).toContinuousLinearMap.hasFDerivAt.add_const u).fderiv

/-- The plane of a slice is the image of the plane under forgetting the last time. -/
theorem toSubmodule_lastSlice {c : ℕ} (P : RegularPlane c (lastVec r d)) :
    (lastSlice P).toSubmodule =
      P.1.toSubmodule.map (adjoint (inclTime r d).toContinuousLinearMap :
        EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) →ₗ[ℝ] _) := by
  have h := orthogonal_comap (inclTime r d).toContinuousLinearMap P.1.toSubmoduleᗮ
  rw [Submodule.orthogonal_orthogonal] at h
  rw [← h, ← Submodule.orthogonal_orthogonal (lastSlice P).toSubmodule]
  exact congrArg Submodule.orthogonal
    (orthogonal_levelPlane (range_inclTime r d) (norm_lastVec r d) P)

end Level

section Middle

variable {k k' : Fin (d + 1) → ℕ}

/-- The middle is smooth. -/
theorem isSmooth_spanMiddle {K : ℕ} (T : IntSimplex K l) : ExtSimplex.IsSmooth (spanMiddle T) :=
  ((T.smooth_a 0).add (T.smooth_b _)).comp_contDiff (φ := fun x : ℝ => x / 2)
    (contDiff_id.div_const 2)

/-- A point at the middle level is in the boxes when it is in the boxes of the other times. -/
theorem atTime_spanMiddle_mem_boxFamily (I : ∀ i, IntSimplex (k i) l) {x : Total r d l} :
    (atTime (spanMiddle (I (Fin.last d))) x).2 ∈ boxFamily I ↔
      x.2 ∈ boxFamily fun i => I i.castSucc := by
  refine ⟨fun h i => by simpa [atTime] using h i.castSucc, fun h i => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have := (I (Fin.last d)).a_zero_lt_b_last x.2.2
    simp only [atTime, Fin.snoc_last, spanMiddle]
    constructor <;> linarith
  · simpa [atTime] using h i

end Middle

section Cut

variable {k : Fin (e + (n + 1)) → ℕ}

/-- The cut of a family of bordisms at the middle of its last intervals. -/
def sliceBord (σ : PBordSimplex r (n + 1) (e + (n + 1)) k l) (hσ : IsRegular σ) :
    PBordSimplex r n (e + n) (fun i => k i.castSucc) l where
  I i := σ.I i.castSucc
  M := atTime (d := e + n) (spanMiddle (σ.I (lastBox (e + n)))) ⁻¹' σ.M
  subset_box _ hx := (atTime_spanMiddle_mem_boxFamily (d := e + n) σ.I).1 (σ.subset_box _ hx)
  isBounded := σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩)
  isClosed x hx hbox := σ.isClosed _
    (((continuous_atTime
      (isSmooth_spanMiddle (σ.I (lastBox (e + n)))).continuous).closure_preimage_subset
      σ.M) hx) ((atTime_spanMiddle_mem_boxFamily (d := e + n) σ.I).2 hbox)
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded
    (σ.isBounded.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩))
    (fun x hx hbox => σ.isClosed _
      (((continuous_atTime
        (isSmooth_spanMiddle (σ.I (lastBox (e + n)))).continuous).closure_preimage_subset
        σ.M) hx) ((atTime_spanMiddle_mem_boxFamily (d := e + n) σ.I).2 hbox)) hK hKc
  submersion x hx :=
    isSubmersiveOnAt_atTime (isSmooth_spanMiddle (σ.I (lastBox (e + n))))
      (i := Fin.last (e + n)) (hσ _ hx)
      (fun _ hv => hv) (fun w hw => ⟨(0, 0, w), hw, rfl⟩) fun _ _ h _ => h
  cut_submersive i j x hx h1 h2 := by
    refine isSubmersiveOnAt_atTime (isSmooth_spanMiddle (σ.I (lastBox (e + n)))) (i := i.castSucc)
      (σ.cut_submersive i.castSucc j _ hx (by simpa [atTime] using h1)
        (by simpa [atTime] using h2))
      (fun _ hv => ⟨trivial, hv⟩) (fun w hw => ?_) fun v z h h' => ?_
    · refine ⟨(0, fun q => if hq : i ≤ q then w.1 ⟨q, hq⟩ else 0, w.2), hw.2, ?_⟩
      refine Prod.ext (funext fun q => ?_) rfl
      exact dif_pos q.2
    · exact Prod.ext (funext fun q => h' q.1 (Fin.castSucc_le_castSucc_iff.2 q.2)) h

end Cut

section Slice

variable {k : Fin (e + (n + 1)) → ℕ} {σ : TangSimplex r e (n + 1) k l}

/-- The point of a family under a point of its cut. -/
def slicePoint (h : IsRegular σ.toPBordSimplex) :
    C(Labels.points (sliceBord σ.toPBordSimplex h).M, Labels.points σ.M) where
  toFun q := ⟨(inclTime r (e + n) q.1.1 + spanMiddle (σ.I (lastBox (e + n))) q.1.2 •
      lastVec r (e + n),
      q.1.2),
    (fibre_atTime (d := e + n) (spanMiddle (σ.I (lastBox (e + n)))) σ.M q.1.2).subset q.2⟩
  continuous_toFun := Continuous.subtype_mk ((((inclTime r (e + n)).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).add
      (((isSmooth_spanMiddle (σ.I (lastBox (e + n)))).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).smul continuous_const)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

/-- At a point of a cut the inclusion moved to the level is transverse to the fibre. -/
theorem range_inclTime_sup_tangentSpace (h : IsRegular σ.toPBordSimplex) (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))}
    (hv : inclTime r (e + n) v + spanMiddle (σ.I (lastBox (e + n))) s • lastVec r (e + n) ∈
      fibre σ.M s) :
    LinearMap.range (fderiv ℝ
        (fun v => inclTime r (e + n) v + spanMiddle (σ.I (lastBox (e + n))) s •
          lastVec r (e + n)) v :
          EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ] _) ⊔
      tangentSpace (fibre σ.M s)
        (inclTime r (e + n) v + spanMiddle (σ.I (lastBox (e + n))) s • lastVec r (e + n)) = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := h.exists_mem_tangentSpace s hv
  rw [fderiv_inclTime_add, inner_lastVec] at *
  refine eq_top_iff.2 fun y _ => Submodule.mem_sup.2
    ⟨y - (y (Sum.inr (Fin.last (e + n))) / w (Sum.inr (Fin.last (e + n)))) • w, ?_, _,
      Submodule.smul_mem _ _ hw, sub_add_cancel _ _⟩
  have hmem : y - (y (Sum.inr (Fin.last (e + n))) / w (Sum.inr (Fin.last (e + n)))) • w ∈
      Set.range (inclTime r (e + n)) := by
    rw [range_inclTime]
    refine (inner_lastVec _).trans ?_
    simp [div_mul_cancel₀ _ hw0]
  exact hmem

/-- **The slice of a tangle without critical points of the last time**, at the middle of its last
intervals, labelled by the normal plane of the slice and the straightened framing path. -/
def sliceSimplex (σ : TangSimplex r e (n + 1) k l) (h : IsRegular σ.toPBordSimplex) :
    Labels.LabelledSimplex (labelPlane r e n) (fun i => k i.castSucc) l where
  toPBordSimplex := sliceBord σ.toPBordSimplex h
  isSubmanifold s v hv := by
    have hv' := (fibre_atTime (d := e + n) (spanMiddle (σ.I (lastBox (e + n)))) σ.M s).subset hv
    change ∃ F, IsLocalEquationAt _ (fibre (atTime (d := e + n) _ ⁻¹' σ.M) s) v F
    rw [fibre_atTime (d := e + n)]
    exact exists_isLocalEquationAt_preimage (contDiff_inclTime_add _) hv'
      ((σ.framing s).isSubmanifold _ hv') (range_inclTime_sup_tangentSpace h s hv')
  label := (sliceLabel (range_inclTime r (e + n)) (norm_lastVec r (e + n))).comp
    ((regularPaths σ h).comp (slicePoint h))
  toSubmodule_label q := by
    change (lastSlice (gaussLast h (slicePoint h q))).toSubmodule = _
    change _ = StableFraming.gaussPlane _ (fibre (atTime (d := e + n) _ ⁻¹' σ.M) q.1.2) q.1.1
    rw [toSubmodule_lastSlice, toSubmodule_gaussLast, fibre_atTime (d := e + n)]
    refine Eq.trans ?_ (gaussPlane_preimage (contDiff_inclTime_add _) (slicePoint h q).2
        ((σ.framing q.1.2).isSubmanifold _ (slicePoint h q).2)
        (range_inclTime_sup_tangentSpace h q.1.2 (slicePoint h q).2)).symm
    rw [fderiv_inclTime_add]
    rfl

/-- **Slices commute with maps of parameters.** -/
theorem sliceSimplex_spatial (σ : TangSimplex r e (n + 1) k l) (h : IsRegular σ.toPBordSimplex)
    (f : Fin (m + 1) → Fin (l + 1)) :
    sliceSimplex (σ.spatial f) (h.spatial f) = (sliceSimplex σ h).spatial f :=
  Labels.LabelledSimplex.ext_label rfl fun _ _ _ => rfl

/-- The framing paths of a product are those of its labels. -/
theorem regularPaths_suspLabelledSimplex
    (τ : Labels.LabelledSimplex (labelPlane r e n) (fun i => k i.castSucc) l)
    (J : IntSimplex (k (Fin.last (e + n))) l)
    (p : Labels.points
      (suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)))
        labelPath_start labelPath_end τ J).M) :
    regularPaths _ (isRegular_suspLabelledSimplex τ J) p =
      toRegularPath (range_inclTime r (e + n)) (norm_lastVec r (e + n))
        (τ.label (dropPoint τ J p)) := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (ContinuousMap.ext fun t => rfl))
  exact labelPath_start (τ.label (dropPoint τ J p))

/-- The label of the slice of a product waits for half of the time. -/
theorem sliceSimplex_suspLabelledSimplex
    (τ : Labels.LabelledSimplex (labelPlane r e n) (fun i => k i.castSucc) l)
    (J : IntSimplex (k (Fin.last (e + n))) l) :
    sliceSimplex (suspLabelledSimplex (labelPath (inclTime r (e + n)) (basePoint r e (n + 1)))
        labelPath_start labelPath_end τ J)
        (isRegular_suspLabelledSimplex τ J) =
      Labels.LabelledSimplex.move ((delayLabel _ _).comp
          (ContinuousMap.prodMk (ContinuousMap.const _ 0) ContinuousMap.snd))
        (fun _ _ => rfl) (ContinuousMap.const _ (0 : unitInterval)) τ := by
  have hM : (sliceBord _ (isRegular_suspLabelledSimplex τ J)).M = τ.M := by
    ext x
    change atTime (d := e + n)
      (spanMiddle ((timeProduct τ.toPBordSimplex J).I (lastBox (e + n)))) x ∈
      (timeProduct τ.toPBordSimplex J).M ↔ _
    constructor
    · intro hx
      simpa [initBox_atTime] using hx.1
    · intro hx
      exact ⟨by rwa [initBox_atTime],
        (atTime_spanMiddle_mem_boxFamily (timeProduct τ.toPBordSimplex J).I).2
          (by simpa using τ.subset_box x hx)⟩
  refine Labels.LabelledSimplex.ext_label
    (PBordSimplex.ext (funext fun i => timeProduct_I_castSucc τ.toPBordSimplex J i) hM)
    fun q hq hq' => ?_
  change sliceLabel _ _ (regularPaths _ (isRegular_suspLabelledSimplex τ J) _) =
    delayLabel _ _ (0, τ.label ⟨q, hq'⟩)
  rw [regularPaths_suspLabelledSimplex, sliceLabel_include]
  refine congrArg (fun z => delayLabel _ _ (0, z)) (τ.label_congr (Prod.ext ?_ rfl))
  change adjoint (inclTime r (e + n)).toContinuousLinearMap
    (inclTime r (e + n) q.1 + _ • lastVec r (e + n)) = q.1
  rw [adjoint_inclTime]
  ext (i | j) <;> simp [dropTime, inclTime, lastVec, Fin.castSucc_ne_last]

end Slice

variable (r e n) in
/-- **Slicing**, at a fixed index. -/
def ofRegular (K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ) :
    (regularSub r e n).toDiagram.obj K ⟶
      (Labels.Labelled (labelPlane r e n)).obj ((forgetTime e n).obj K) where
  app L := TypeCat.ofHom fun σ =>
    sliceSimplex (k := fun i => (K.unop i).len) σ.1 σ.2
  naturality L L' f := by
    ext σ : 3
    exact sliceSimplex_spatial (k := fun i => (K.unop i).len) σ.1 σ.2 f.unop.toOrderHom

/-- The slice of a product is the family with waiting paths. -/
theorem toRegular_comp_ofRegular (K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ) :
    (toRegular r e n).app K ≫ ofRegular r e n K =
      (Labels.Labelled.map (waitLabel r e n) labelPlane_waitLabel).app
        ((forgetTime e n).obj K) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun τ => ?_
  exact sliceSimplex_suspLabelledSimplex (k := fun i => (K.unop i).len) τ (pointTime _ _)

/-- **Products of sliced tangles are weak equivalences onto the tangles without critical points
of the last time**, level by level: slices invert them. -/
theorem isWeakEquivalence_toRegular_app (r e n : ℕ)
    (K : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toRegular r e n).app K) :=
  isWeakEquivalence_toRegular_app_of_slice K (ofRegular r e n K) (toRegular_comp_ofRegular K)
    fun _ x => Subtype.ext (straightStage_one (k := fun i => (K.unop i).len) x.1 x.2
      (sliceSimplex (k := fun i => (K.unop i).len) x.1 x.2) (fun _ => rfl) (fun _ => Iff.rfl)
      fun _ _ _ => rfl)

end TangleGeneral.Slices
