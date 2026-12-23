import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shrink
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderTriple
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SideShift
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Identity cylinders are units for vertical composition

An identity cylinder glued below or above a bordism with corners is absorbed inside a short collar
of the bottom or the top. There each side is the short collar of an end of its interval, so the
absorption moves the sides by a shift of the interval only.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.ClosedOrientedManifold

open Canon.Manifold

variable {d : ℕ} (X : ClosedOrientedManifold d)

theorem cylinderDoubleGluing_collar₁ : X.doubleGluing.collar₁ = cylinderCollarTop X.carrier :=
  rfl

/-- Absorbing the second cylinder inside a short collar is, against the double, a shift of the
interval. -/
theorem exists_absorbInl_shift {δ : ℝ} (hδ : 0 < δ) : ∃ g : IntervalShift, ∀ a,
    X.cylinderDouble (a.1, g.onIcc a.2) = X.doubleGluing.absorbInl rfl hδ a := by
  let A := (X.doubleGluing.absorbInl rfl hδ).trans X.cylinderDouble.symm
  have hA : ∀ a, X.cylinderDouble (A a) = X.doubleGluing.absorbInl rfl hδ a := fun a ↦
    X.cylinderDouble.apply_symm_apply _
  refine (X.exists_shift A (fun f a ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_).imp
    fun g hg a ↦ by rw [← hg, hA]
  · refine X.cylinderDouble.injective ((hA _).trans ?_)
    change X.doubleGluing.absorbInl rfl hδ (f a.1, a.2) =
      X.cylinderDouble (f (A a).1, (A a).2)
    rw [X.cylinderDouble_map, hA]
    exact CollarGluing.absorbInl_map (G := X.doubleGluing) (G' := X.doubleGluing) rfl rfl hδ
      (f := fun b ↦ (f b.1, b.2)) (e := f) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun w _ t _ h ↦ ⟨w.1, Prod.ext rfl (congrArg Prod.snd h :)⟩) a
  · rw [← cylinderCollarBot_zero x, ← isOpenEmbedding_cylinderCollarBot.map_nhds_eq,
      eventually_map]
    filter_upwards [X.eventually_cylinderDouble_bot x,
      X.doubleGluing.eventually_absorbInl_left rfl hδ isOpenEmbedding_cylinderCollarBot.continuous
        (fun y hy ↦ disjoint_left.1 X.idCylinder.disjoint_collars ⟨(y, 0), rfl⟩ hy) x] with p h h'
    exact X.cylinderDouble.injective ((hA _).trans (h'.trans h.symm))
  · rw [← cylinderCollarTop_zero x, ← isOpenEmbedding_cylinderCollarTop.map_nhds_eq,
      eventually_map]
    filter_upwards [X.eventually_cylinderDouble_top x,
      X.doubleGluing.eventually_absorbInl_collar rfl hδ x] with p h h'
    exact X.cylinderDouble.injective ((hA _).trans (h'.trans h.symm))

/-- Absorbing the first cylinder inside a short collar is, against the double, a shift of the
interval. -/
theorem exists_absorbInr_shift {δ : ℝ} (hδ : 0 < δ) : ∃ g : IntervalShift, ∀ a,
    X.cylinderDouble (a.1, g.onIcc a.2) =
      X.doubleGluing.absorbInr X.cylinderDoubleGluing_collar₁ hδ a := by
  let A := (X.doubleGluing.absorbInr X.cylinderDoubleGluing_collar₁ hδ).trans X.cylinderDouble.symm
  have hA : ∀ a, X.cylinderDouble (A a) =
      X.doubleGluing.absorbInr X.cylinderDoubleGluing_collar₁ hδ a := fun a ↦
    X.cylinderDouble.apply_symm_apply _
  refine (X.exists_shift A (fun f a ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_).imp
    fun g hg a ↦ by rw [← hg, hA]
  · refine X.cylinderDouble.injective ((hA _).trans ?_)
    change X.doubleGluing.absorbInr _ hδ (f a.1, a.2) = X.cylinderDouble (f (A a).1, (A a).2)
    rw [X.cylinderDouble_map, hA]
    exact CollarGluing.absorbInr_map (G := X.doubleGluing) (G' := X.doubleGluing)
      X.cylinderDoubleGluing_collar₁ X.cylinderDoubleGluing_collar₁ hδ
      (f := fun b ↦ (f b.1, b.2)) (e := f) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun w _ t _ h ↦ ⟨w.1, Prod.ext rfl (congrArg Prod.snd h :)⟩) a
  · rw [← cylinderCollarBot_zero x, ← isOpenEmbedding_cylinderCollarBot.map_nhds_eq,
      eventually_map]
    filter_upwards [X.eventually_cylinderDouble_bot x,
      X.doubleGluing.eventually_absorbInr_collar X.cylinderDoubleGluing_collar₁ hδ x] with p h h'
    exact X.cylinderDouble.injective ((hA _).trans (h'.trans h.symm))
  · rw [← cylinderCollarTop_zero x, ← isOpenEmbedding_cylinderCollarTop.map_nhds_eq,
      eventually_map]
    filter_upwards [X.eventually_cylinderDouble_top x,
      X.doubleGluing.eventually_absorbInr_left X.cylinderDoubleGluing_collar₁ hδ
        isOpenEmbedding_cylinderCollarTop.continuous
        (fun y hy ↦ disjoint_left.1 X.idCylinder.disjoint_collars hy ⟨(y, 0), rfl⟩) x]
      with p h h'
    exact X.cylinderDouble.injective ((hA _).trans (h'.trans h.symm))

end Canon.ClosedOrientedManifold

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' V : Bordism X Y}

/-- Near a corner the collar of the face and that of the side agree in a strip of some width,
and short pieces of the two meet nowhere else. -/
theorem exists_corner_width {T : ClosedOrientedManifold d} {A : Type*} [TopologicalSpace A]
    [T2Space A] {C : V.Collar → A} {E : T.Collar → V.carrier} {S : T.SideCollar → A}
    {e : T.Collar → T.carrier × Icc (0 : ℝ) 1} (hC : Continuous C) (hS : Continuous S)
    (hS' : Injective S) (hE : IsOpenEmbedding E)
    (germ : ∀ x, ∀ᶠ q : T.Collar × EuclideanHalfSpace 1 in 𝓝 ((x, 0), 0),
      C (E q.1, q.2) = S (e (q.1.1, q.2), q.1.2))
    (zero : ∀ w a, C (w, 0) = S (a, 0) → ∃ x, E (x, 0) = w) :
    ∃ δ > 0,
      (∀ x r t, halfLineCoord r < δ → halfLineCoord t < δ → C (E (x, r), t) = S (e (x, t), r)) ∧
      ∀ w t a r, halfLineCoord t < δ → halfLineCoord r < δ → C (w, t) = S (a, r) →
        ∃ x, a = e (x, t) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := CollarGluing.exists_width_of_eventually
    (Q := fun x r t ↦ C (E (x, r), t) = S (e (x, t), r)) germ
  obtain ⟨δ₂, hδ₂, h₂⟩ := CollarGluing.exists_width_of_eventually
    (Q := fun p t r ↦ C (p.1, t) = S (p.2, r) → ∃ x, p.2 = e (x, t))
    (fun p : V.carrier × (T.carrier × Icc (0 : ℝ) 1) ↦ by
      have hl : Continuous fun q : ((V.carrier × (T.carrier × Icc (0 : ℝ) 1)) ×
          EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦ (q.1.1.1, q.1.2) := by fun_prop
      have hr : Continuous fun q : ((V.carrier × (T.carrier × Icc (0 : ℝ) 1)) ×
          EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦ (q.1.1.2, q.2) := by fun_prop
      by_cases h : C (p.1, 0) = S (p.2, 0)
      · obtain ⟨x, hx⟩ := zero _ _ h
        have hev : ∀ᶠ q : V.Collar in 𝓝 (p.1, 0),
            ∃ z, E z = q.1 ∧ C q = S (e (z.1, q.2), z.2) := by
          rw [← hx, show ((E (x, 0), 0) : V.Collar) = Prod.map E id ((x, 0), 0) from rfl,
            ← (hE.prodMap IsOpenEmbedding.id).map_nhds_eq, eventually_map]
          exact (germ x).mono fun q hq ↦ ⟨q.1, rfl, hq⟩
        filter_upwards [(hl.tendsto' ((p, 0), 0) (p.1, 0) rfl).eventually hev] with q hq he
        obtain ⟨z, -, hz⟩ := hq
        exact ⟨z.1, congrArg Prod.fst (hS' (he.symm.trans hz))⟩
      · filter_upwards [((isClosed_eq (hC.comp hl) (hS.comp hr)).isOpen_compl).mem_nhds
          (show ((p, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) ∈ _ from h)]
          with q hq he
        exact absurd he hq)
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun x r t hr ht ↦ h₁ x r t (hr.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)),
    fun w t a r ht hr ↦ h₂ (w, a) t r (ht.trans_le (min_le_right _ _))
      (hr.trans_le (min_le_right _ _))⟩

/-- The identity cylinder above does nothing, and components stay where they are. -/
theorem isEquivalentVia_vcomp_refl (M : CornerBordism W W') :
    IsEquivalentVia M (M.vcomp (refl W'))
      (M.vgluing (refl W')).continuous_inl.connectedComponentsMap := by
  obtain ⟨δ₁, hδ₁, e₁, m₁⟩ := exists_corner_width M.isOpenEmbedding_topCollar.continuous
    M.isOpenEmbedding_inSide.continuous M.isOpenEmbedding_inSide.injective
    W'.isOpenEmbedding_inCollar (e := cylinderCollarTop X.carrier) M.topCollar_inCollar
    fun _ a h ↦ ⟨a.1, (M.topCollar_eq_inSide (x := a.1) (u := a.2) h).2.symm⟩
  obtain ⟨δ₂, hδ₂, e₂, m₂⟩ := exists_corner_width M.isOpenEmbedding_topCollar.continuous
    M.isOpenEmbedding_outSide.continuous M.isOpenEmbedding_outSide.injective
    W'.isOpenEmbedding_outCollar (e := cylinderCollarTop Y.carrier) M.topCollar_outCollar
    fun _ a h ↦ ⟨a.1, (M.topCollar_eq_outSide (y := a.1) (u := a.2) h).2.symm⟩
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨g, hg⟩ := X.exists_absorbInl_shift hδ
  obtain ⟨g', hg'⟩ := Y.exists_absorbInl_shift hδ
  let F : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ (M.vcomp (refl W')).carrier :=
    (M.vgluing (refl W')).absorbInl rfl hδ
  refine IsEquivalentVia.of_shift g g' F ?_ (fun p ↦ (M.vgluing (refl W')).mk_absorbInl rfl hδ p)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun a ↦ ?_) fun a ↦ ?_
  · exact CollarGluing.isOrientationPreserving_absorbInl (G := M.vgluing (refl W')) rfl hδ
      (hc₁ := M.isOrientationPreserving_vgluing₁ (refl W'))
      (hc₂ := M.isOrientationReversing_vgluing₂ (refl W'))
  · exact (M.vgluing (refl W')).eventually_absorbInl_left rfl hδ
      M.isOpenEmbedding_botCollar.continuous
      (fun w' hw' ↦ disjoint_left.1 M.disjoint_faces ⟨(w', 0), rfl⟩ hw') w
  · exact (M.vgluing (refl W')).eventually_absorbInl_collar rfl hδ w
  · filter_upwards [Bordism.eventually_halfLineCoord_lt a hδ, Bordism.eventually_halfLineCoord_lt a
      (show 0 < (inFace M (refl W')).width / 8 by linarith [(inFace M (refl W')).width_pos])]
      with q hq hw
    change F (M.inSide q) = (inFace M (refl W')).collar
      (X.cylinderDouble (q.1.1, g.onIcc q.1.2), q.2)
    rw [hg]
    exact CollarGluing.absorbInl_map (G := X.doubleGluing) (G' := M.vgluing (refl W')) rfl rfl hδ
      (f := fun b ↦ M.inSide (b, q.2)) (e := fun x ↦ W'.inCollar (x, q.2))
      (Ω := fun z ↦ (inFace M (refl W')).collar (z, q.2))
      (fun _ ↦ (inFace M (refl W')).collar_inl_of_le hw.le)
      (fun _ ↦ (inFace M (refl W')).collar_inr_of_le hw.le)
      (fun y t ht ↦ (e₁ y q.2 t (hq.trans_le (min_le_left _ _))
        (ht.trans_le (min_le_left _ _))).symm)
      (fun b w' t ht he ↦ by
        obtain ⟨x, rfl⟩ := m₁ w' t b q.2 (ht.trans_le (min_le_left _ _))
          (hq.trans_le (min_le_left _ _)) he
        exact ⟨x, rfl⟩) q.1
  · filter_upwards [Bordism.eventually_halfLineCoord_lt a hδ, Bordism.eventually_halfLineCoord_lt a
      (show 0 < (outFace M (refl W')).width / 8 by linarith [(outFace M (refl W')).width_pos])]
      with q hq hw
    change F (M.outSide q) = (outFace M (refl W')).collar
      (Y.cylinderDouble (q.1.1, g'.onIcc q.1.2), q.2)
    rw [hg']
    exact CollarGluing.absorbInl_map (G := Y.doubleGluing) (G' := M.vgluing (refl W')) rfl rfl hδ
      (f := fun b ↦ M.outSide (b, q.2)) (e := fun y ↦ W'.outCollar (y, q.2))
      (Ω := fun z ↦ (outFace M (refl W')).collar (z, q.2))
      (fun _ ↦ (outFace M (refl W')).collar_inl_of_le hw.le)
      (fun _ ↦ (outFace M (refl W')).collar_inr_of_le hw.le)
      (fun y t ht ↦ (e₂ y q.2 t (hq.trans_le (min_le_right _ _))
        (ht.trans_le (min_le_right _ _))).symm)
      (fun b w' t ht he ↦ by
        obtain ⟨x, rfl⟩ := m₂ w' t b q.2 (ht.trans_le (min_le_right _ _))
          (hq.trans_le (min_le_right _ _)) he
        exact ⟨x, rfl⟩) q.1

/-- The identity cylinder below does nothing, and components stay where they are. -/
theorem isEquivalentVia_refl_vcomp (M : CornerBordism W W') :
    IsEquivalentVia M ((refl W).vcomp M)
      ((refl W).vgluing M).continuous_inr.connectedComponentsMap := by
  obtain ⟨δ₁, hδ₁, e₁, m₁⟩ := exists_corner_width M.isOpenEmbedding_botCollar.continuous
    M.isOpenEmbedding_inSide.continuous M.isOpenEmbedding_inSide.injective
    W.isOpenEmbedding_inCollar (e := cylinderCollarBot X.carrier) M.botCollar_inCollar
    fun _ a h ↦ ⟨a.1, (M.botCollar_eq_inSide (x := a.1) (u := a.2) h).2.symm⟩
  obtain ⟨δ₂, hδ₂, e₂, m₂⟩ := exists_corner_width M.isOpenEmbedding_botCollar.continuous
    M.isOpenEmbedding_outSide.continuous M.isOpenEmbedding_outSide.injective
    W.isOpenEmbedding_outCollar (e := cylinderCollarBot Y.carrier) M.botCollar_outCollar
    fun _ a h ↦ ⟨a.1, (M.botCollar_eq_outSide (y := a.1) (u := a.2) h).2.symm⟩
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨g, hg⟩ := X.exists_absorbInr_shift hδ
  obtain ⟨g', hg'⟩ := Y.exists_absorbInr_shift hδ
  have hG : ((refl W).vgluing M).collar₁ = cylinderCollarTop W.carrier := rfl
  let F : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ ((refl W).vcomp M).carrier :=
    ((refl W).vgluing M).absorbInr hG hδ
  refine IsEquivalentVia.of_shift g g' F ?_ (fun p ↦ ((refl W).vgluing M).mk_absorbInr hG hδ p)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun a ↦ ?_) fun a ↦ ?_
  · exact CollarGluing.isOrientationPreserving_absorbInr (G := (refl W).vgluing M) hG hδ
      (hc₁ := (refl W).isOrientationPreserving_vgluing₁ M)
      (hc₂ := (refl W).isOrientationReversing_vgluing₂ M)
  · exact ((refl W).vgluing M).eventually_absorbInr_collar hG hδ w
  · exact ((refl W).vgluing M).eventually_absorbInr_left hG hδ
      M.isOpenEmbedding_topCollar.continuous
      (fun w' hw' ↦ disjoint_left.1 M.disjoint_faces hw' ⟨(w', 0), rfl⟩) w
  · filter_upwards [Bordism.eventually_halfLineCoord_lt a hδ, Bordism.eventually_halfLineCoord_lt a
      (show 0 < (inFace (refl W) M).width / 8 by linarith [(inFace (refl W) M).width_pos])]
      with q hq hw
    change F (M.inSide q) = (inFace (refl W) M).collar
      (X.cylinderDouble (q.1.1, g.onIcc q.1.2), q.2)
    rw [hg]
    exact CollarGluing.absorbInr_map (G := X.doubleGluing) (G' := (refl W).vgluing M)
      X.cylinderDoubleGluing_collar₁ hG hδ
      (f := fun b ↦ M.inSide (b, q.2)) (e := fun x ↦ W.inCollar (x, q.2))
      (Ω := fun z ↦ (inFace (refl W) M).collar (z, q.2))
      (fun _ ↦ (inFace (refl W) M).collar_inl_of_le hw.le)
      (fun _ ↦ (inFace (refl W) M).collar_inr_of_le hw.le)
      (fun y t ht ↦ (e₁ y q.2 t (hq.trans_le (min_le_left _ _))
        (ht.trans_le (min_le_left _ _))).symm)
      (fun b w' t ht he ↦ by
        obtain ⟨x, rfl⟩ := m₁ w' t b q.2 (ht.trans_le (min_le_left _ _))
          (hq.trans_le (min_le_left _ _)) he
        exact ⟨x, rfl⟩) q.1
  · filter_upwards [Bordism.eventually_halfLineCoord_lt a hδ, Bordism.eventually_halfLineCoord_lt a
      (show 0 < (outFace (refl W) M).width / 8 by linarith [(outFace (refl W) M).width_pos])]
      with q hq hw
    change F (M.outSide q) = (outFace (refl W) M).collar
      (Y.cylinderDouble (q.1.1, g'.onIcc q.1.2), q.2)
    rw [hg']
    exact CollarGluing.absorbInr_map (G := Y.doubleGluing) (G' := (refl W).vgluing M)
      Y.cylinderDoubleGluing_collar₁ hG hδ
      (f := fun b ↦ M.outSide (b, q.2)) (e := fun y ↦ W.outCollar (y, q.2))
      (Ω := fun z ↦ (outFace (refl W) M).collar (z, q.2))
      (fun _ ↦ (outFace (refl W) M).collar_inl_of_le hw.le)
      (fun _ ↦ (outFace (refl W) M).collar_inr_of_le hw.le)
      (fun y t ht ↦ (e₂ y q.2 t (hq.trans_le (min_le_right _ _))
        (ht.trans_le (min_le_right _ _))).symm)
      (fun b w' t ht he ↦ by
        obtain ⟨x, rfl⟩ := m₂ w' t b q.2 (ht.trans_le (min_le_right _ _))
          (hq.trans_le (min_le_right _ _)) he
        exact ⟨x, rfl⟩) q.1

/-- The identity cylinder above does nothing. -/
theorem vcomp_refl (M : CornerBordism W W') : IsEquivalent (M.vcomp (refl W')) M :=
  (isEquivalentVia_vcomp_refl M).isEquivalent.symm

/-- The identity cylinder below does nothing. -/
theorem refl_vcomp (M : CornerBordism W W') : IsEquivalent ((refl W).vcomp M) M :=
  (isEquivalentVia_refl_vcomp M).isEquivalent.symm

end Canon.CornerBordism
