import Canon.Other.Proofs.TQFT.Extended.Cylinder
import Canon.Other.Proofs.Lemmas.Analysis.TangentSpan

/-!
# Transport of signed submanifolds along diffeomorphisms

A diffeomorphism of the ambient space carries a signed submanifold to one with the same signs on
corresponding frames. A diffeomorphism of the plane gives one of `ℝ × (ℝ × V)`; those with
positive Jacobian determinant fix every double cylinder, and those of the form
`(s, t) ↦ (h (s, t), t)`, increasing in `s`, fix every cylinder.

## Main definitions

* `SignedSubmanifold.transport`: the image of a signed submanifold under a diffeomorphism.
* `planeProd θ`: the homeomorphism `θ × id` of `ℝ × (ℝ × V)`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

namespace SignedSubmanifold

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] {ε : Type*} [InvolutiveNeg ε]
  {d : ℕ} {M N : SignedSubmanifold ε d V} {U : Set V}

/-- Every point of a signed submanifold has a signed frame. -/
theorem exists_hasSign (M : SignedSubmanifold ε d V) {p : V} (hp : p ∈ M.carrier) :
    ∃ v a, M.HasSign p v a := by
  obtain ⟨c, hc⟩ := M.isSubmanifold p hp
  obtain ⟨a, ha, -⟩ := M.existsUnique_hasSign (c.isTangentFrame_frame ⟨hp, hc⟩)
  exact ⟨_, a, ha⟩

/-- Two signed submanifolds with the same points over an open set and one equally signed frame at
each of them agree there. -/
theorem agreeOn_of_hasSign (hU : IsOpen U) (hmem : ∀ q ∈ U, q ∈ M.carrier ↔ q ∈ N.carrier)
    (hsign : ∀ q ∈ U, q ∈ M.carrier → ∃ v a, M.HasSign q v a ∧ N.HasSign q v a) :
    AgreeOn U M N := by
  intro q hq
  refine ⟨hmem q hq, fun w a => ?_⟩
  have hev : ∀ᶠ x in 𝓝 q, x ∈ M.carrier ↔ x ∈ N.carrier :=
    mem_of_superset (hU.mem_nhds hq) hmem
  have key : ∀ {M N : SignedSubmanifold ε d V} {v : Fin d → V} {b : ε}, M.HasSign q v b →
      N.HasSign q v b → M.HasSign q w a → N.HasSign q w a := by
    intro M N v b hb hb' h
    obtain ⟨A, hA, rfl⟩ :=
      M.isSubmanifold.exists_frameComb (M.isTangentFrame hb) (M.isTangentFrame h)
    rcases hA.lt_or_gt with hA | hA
    · rw [hasSign_unique h (M.hasSign_of_det_neg hb hA)]
      exact N.hasSign_of_det_neg hb' hA
    · rw [hasSign_unique h (M.hasSign_of_det_pos hb hA)]
      exact N.hasSign_of_det_pos hb' hA
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, b, hb, hb'⟩ := hsign q hq (M.isTangentFrame h).1
    exact key hb hb' h
  · obtain ⟨v, b, hb, hb'⟩ := hsign q hq ((hmem q hq).2 (N.isTangentFrame h).1)
    exact key hb' hb h

/-- Two signed submanifolds agree on a union of sets on each of which they agree. -/
theorem AgreeOn.union {U' : Set V} (h : AgreeOn U M N) (h' : AgreeOn U' M N) :
    AgreeOn (U ∪ U') M N :=
  fun q hq => hq.elim (h q) (h' q)

theorem hasSign_cylinderFrame (M : SignedSubmanifold ε d V) {p : V} {v : Fin d → V} {a : ε}
    (h : M.HasSign p v a) (t : ℝ) : M.cylinder.HasSign (t, p) (cylinderFrame v) a :=
  ⟨(M.isTangentFrame h).cylinder t, v, a, 1, h, (frameComb_one _).symm,
    Or.inl ⟨by simp, rfl⟩⟩

theorem AgreeOn.cylinder (hU : IsOpen U) (h : AgreeOn U M N) :
    AgreeOn (univ ×ˢ U) M.cylinder N.cylinder := by
  refine agreeOn_of_hasSign (isOpen_univ.prod hU) (fun q hq => ?_) fun q hq hqM => ?_
  · exact and_congr_right fun _ => (h q.2 hq.2).1
  · obtain ⟨v, a, hv⟩ := M.exists_hasSign hqM.2
    exact ⟨_, a, M.hasSign_cylinderFrame hv q.1,
      N.hasSign_cylinderFrame (((h q.2 hq.2).2 v a).1 hv) q.1⟩

/-- A diffeomorphism, as a map along which submanifolds can be pushed forward. -/
def Retractable.ofHomeomorph (e : V ≃ₜ V') (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm) :
    Retractable V V' where
  toFun := e
  invFun := e.symm
  source := univ
  target := univ
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  contDiffOn_toFun := h.contDiffOn
  contDiffOn_invFun := h'.contDiffOn
  map_source _ _ := trivial
  left_inv x _ := e.symm_apply_apply x

variable (e : V ≃ₜ V') (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm)

/-- The image of a signed submanifold under a diffeomorphism. -/
def transport (M : SignedSubmanifold ε d V) : SignedSubmanifold ε d V' :=
  M.map (Retractable.ofHomeomorph e h h') (subset_univ _)

theorem mem_transport (M : SignedSubmanifold ε d V) (q : V') :
    q ∈ (M.transport e h h').carrier ↔ e.symm q ∈ M.carrier := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Retractable.ofHomeomorph] using hx
  · exact fun hq => ⟨_, hq, e.apply_symm_apply q⟩

theorem hasSign_transport (M : SignedSubmanifold ε d V) (q : V') (w : Fin d → V') (a : ε) :
    (M.transport e h h').HasSign q w a ↔
      M.HasSign (e.symm q) (fderiv ℝ e.symm q ∘ w) a := by
  constructor
  · rintro ⟨x, -, rfl, -, hx⟩
    simpa [Retractable.ofHomeomorph] using hx
  · intro hq
    have hmem := (M.isTangentFrame hq).1
    refine ⟨_, hmem, (e.apply_symm_apply q).symm, ?_, hq⟩
    have hq' : (Retractable.ofHomeomorph e h h').toFun (e.symm q) = q := e.apply_symm_apply q
    rw [← hq', (Retractable.ofHomeomorph e h h').isTangentFrame_iff (subset_univ _) hmem, hq']
    refine ⟨M.isTangentFrame hq, funext fun i => ?_⟩
    have hd := ((h.differentiable (by simp) (e.symm q)).hasFDerivAt.comp q
      (h'.differentiable (by simp) q).hasFDerivAt)
    have hid : HasFDerivAt ((e : V → V') ∘ e.symm) (ContinuousLinearMap.id ℝ V') q := by
      rw [e.self_comp_symm]
      exact hasFDerivAt_id q
    exact DFunLike.congr_fun (hd.unique hid) (w i)

theorem AgreeOn.transport (hMN : AgreeOn U M N) :
    AgreeOn (e.symm ⁻¹' U) (M.transport e h h') (N.transport e h h') := by
  intro q hq
  simp only [mem_transport, hasSign_transport]
  exact ⟨(hMN _ hq).1, fun v a => (hMN _ hq).2 _ a⟩

theorem transport_transport (f : V' ≃ₜ W) (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm)
    (hef : ContDiff ℝ ∞ (e.trans f)) (hef' : ContDiff ℝ ∞ (e.trans f).symm)
    (M : SignedSubmanifold ε d V) :
    (M.transport e h h').transport f hf hf' = M.transport (e.trans f) hef hef' := by
  refine eq_of_agreeOn_univ fun q _ => ⟨?_, fun w a => ?_⟩
  · simp only [mem_transport]
    rfl
  · have hd : fderiv ℝ (e.trans f).symm q =
        (fderiv ℝ e.symm (f.symm q)).comp (fderiv ℝ f.symm q) :=
      (((h'.differentiable (by simp) (f.symm q)).hasFDerivAt.comp q
        (hf'.differentiable (by simp) q).hasFDerivAt)).fderiv
    simp only [hasSign_transport, hd]
    rfl

/-- Transports along two diffeomorphisms agree where their inverses coincide. -/
theorem agreeOn_transport_congr (M : SignedSubmanifold ε d V) (f : V ≃ₜ V')
    (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm) {U : Set V'} (hU : IsOpen U)
    (heq : EqOn e.symm f.symm U) :
    AgreeOn U (M.transport e h h') (M.transport f hf hf') := by
  intro q hq
  have hd : fderiv ℝ e.symm q = fderiv ℝ f.symm q :=
    (eventuallyEq_of_mem (hU.mem_nhds hq) heq).fderiv_eq
  simp [mem_transport, hasSign_transport, heq hq, hd]

end SignedSubmanifold

/-- The homeomorphism `θ × id` of `ℝ × (ℝ × V)` given by a homeomorphism `θ` of the plane. -/
def planeProd (V : Type*) [TopologicalSpace V] (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    ℝ × (ℝ × V) ≃ₜ ℝ × (ℝ × V) :=
  (Homeomorph.prodAssoc ℝ ℝ V).symm.trans
    ((θ.prodCongr (Homeomorph.refl V)).trans (Homeomorph.prodAssoc ℝ ℝ V))

theorem planeProd_apply {V : Type*} [TopologicalSpace V] (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (q : ℝ × (ℝ × V)) :
    planeProd V θ q = ((θ (q.1, q.2.1)).1, ((θ (q.1, q.2.1)).2, q.2.2)) :=
  rfl

theorem planeProd_symm {V : Type*} [TopologicalSpace V] (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    (planeProd V θ).symm = planeProd V θ.symm :=
  rfl

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

theorem contDiff_planeProd (h : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (planeProd V θ) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × (ℝ × V) => θ (q.1, q.2.1) :=
    h.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact hc.fst.prodMk (hc.snd.prodMk
    ((contDiff_snd (E := ℝ) (F := V)).comp (contDiff_snd (E := ℝ) (F := ℝ × V))))

theorem contDiff_planeProd_symm (h' : ContDiff ℝ ∞ θ.symm) :
    ContDiff ℝ ∞ (planeProd V θ).symm :=
  contDiff_planeProd h'

theorem fderiv_planeProd (h : ContDiff ℝ ∞ θ) (q w : ℝ × (ℝ × V)) :
    fderiv ℝ (planeProd V θ) q w =
      ((fderiv ℝ θ (q.1, q.2.1) (w.1, w.2.1)).1,
        ((fderiv ℝ θ (q.1, q.2.1) (w.1, w.2.1)).2, w.2.2)) := by
  have hp := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × V)).prod
    ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V)))).hasFDerivAt
    (x := q)
  have hθ := (h.differentiable (by simp) (q.1, q.2.1)).hasFDerivAt.comp q hp
  have hu := ((ContinuousLinearMap.snd ℝ ℝ V).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × V))).hasFDerivAt (x := q)
  have := (hθ.fst.prodMk (hθ.snd.prodMk hu)).fderiv
  exact DFunLike.congr_fun this w

/-- The Jacobian determinant of a map of the plane. -/
def planeJacobianDet (f : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  (fderiv ℝ f x (1, 0)).1 * (fderiv ℝ f x (0, 1)).2 -
    (fderiv ℝ f x (1, 0)).2 * (fderiv ℝ f x (0, 1)).1

variable {ε : Type*} [InvolutiveNeg ε] {d : ℕ}

/-- A diffeomorphism of the plane with positive Jacobian determinant fixes double cylinders on
signed point sets. -/
theorem SignedSubmanifold.transport_planeProd_sheet (X : SignedSubmanifold ε 0 V)
    (h : ContDiff ℝ ∞ θ) (h' : ContDiff ℝ ∞ θ.symm) (hdet : ∀ x, 0 < planeJacobianDet θ.symm x) :
    X.cylinder.cylinder.transport (planeProd V θ) (contDiff_planeProd h)
      (contDiff_planeProd_symm h') = X.cylinder.cylinder := by
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · rw [mem_transport, planeProd_symm, planeProd_apply]
    exact ⟨fun hq => ⟨trivial, trivial, hq.2.2⟩, fun hq => ⟨trivial, trivial, hq.2.2⟩⟩
  · rw [mem_transport, planeProd_symm, planeProd_apply] at hq
    obtain ⟨v, a, hv⟩ := X.exists_hasSign hq.2.2
    set w : Fin 2 → ℝ × (ℝ × V) := cylinderFrame (cylinderFrame v)
    refine ⟨w, a, ?_, X.cylinder.hasSign_cylinderFrame (X.hasSign_cylinderFrame hv q.2.1) q.1⟩
    rw [hasSign_transport, planeProd_symm]
    set x : ℝ × ℝ := (q.1, q.2.1)
    set A : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(fderiv ℝ θ.symm x (1, 0)).1, (fderiv ℝ θ.symm x (1, 0)).2;
        (fderiv ℝ θ.symm x (0, 1)).1, (fderiv ℝ θ.symm x (0, 1)).2]
    have hAw : fderiv ℝ (planeProd V θ.symm) q ∘ w = frameComb A w := by
      funext i
      fin_cases i <;>
        simp [fderiv_planeProd h', w, A, x, cylinderFrame, frameComb, Fin.sum_univ_two]
    have hA : 0 < A.det := by
      rw [Matrix.det_fin_two]
      simpa [A, planeJacobianDet] using hdet x
    rw [hAw]
    exact X.cylinder.cylinder.hasSign_of_det_pos
      (X.cylinder.hasSign_cylinderFrame
        (X.hasSign_cylinderFrame hv _) _) hA

/-- A diffeomorphism `(s, t) ↦ (h (s, t), t)` of the plane, increasing in `s`, fixes cylinders. -/
theorem SignedSubmanifold.transport_planeProd_cylinder (M : SignedSubmanifold ε d (ℝ × V))
    (h : ContDiff ℝ ∞ θ) (h' : ContDiff ℝ ∞ θ.symm) (ht : ∀ x, (θ x).2 = x.2)
    (hpos : ∀ x, 0 < (fderiv ℝ θ.symm x (1, 0)).1) :
    M.cylinder.transport (planeProd V θ) (contDiff_planeProd h) (contDiff_planeProd_symm h') =
      M.cylinder := by
  have ht' : ∀ x, (θ.symm x).2 = x.2 := fun x => by
    conv_rhs => rw [← θ.apply_symm_apply x, ht]
  have hsnd : ∀ x y, (fderiv ℝ θ.symm x y).2 = y.2 := fun x y => by
    have h1 := (h'.differentiable (by simp) x).hasFDerivAt.snd
    have h2 : HasFDerivAt (fun z => (θ.symm z).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
      simp only [ht']
      exact hasFDerivAt_snd
    exact DFunLike.congr_fun (h1.unique h2) y
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · rw [mem_transport, planeProd_symm, planeProd_apply, ht']
    exact ⟨fun hq => ⟨trivial, hq.2⟩, fun hq => ⟨trivial, hq.2⟩⟩
  · rw [mem_transport, planeProd_symm, planeProd_apply, ht'] at hq
    obtain ⟨v, a, hv⟩ := M.exists_hasSign hq.2
    refine ⟨cylinderFrame v, a, ?_, M.hasSign_cylinderFrame hv q.1⟩
    rw [hasSign_transport, planeProd_symm, planeProd_apply, ht']
    set x : ℝ × ℝ := (q.1, q.2.1)
    set c : Fin d → ℝ := fun i => (fderiv ℝ θ.symm x (0, (v i).1)).1
    set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of (Fin.cons (Fin.cons (fderiv ℝ θ.symm x (1, 0)).1 0)
        fun i => Fin.cons (c i) ((1 : Matrix (Fin d) (Fin d) ℝ) i))
    have hAw : fderiv ℝ (planeProd V θ.symm) q ∘ cylinderFrame v =
        frameComb A (cylinderFrame v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;>
        simp [fderiv_planeProd h', A, c, x, cylinderFrame, frameComb, Fin.sum_univ_succ,
          Prod.ext_iff, hsnd, Matrix.one_apply, ite_smul]
    have hA : 0 < A.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h1 : (Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j) = 1 := rfl
      simpa [A, Matrix.submatrix, h1] using hpos x
    rw [hAw]
    exact M.cylinder.hasSign_of_det_pos (M.hasSign_cylinderFrame hv _) hA

end Plane

end Canon
