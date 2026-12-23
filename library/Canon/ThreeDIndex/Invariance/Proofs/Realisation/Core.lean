/-
A model fills the horoball truncation.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Stretch

/-!
# The glued space of a model is the truncation

The values of the sites at a point above which it lies outside the open horoballs of a height are
the values above the reciprocal height.  So the stretched tetrahedra of a model fill exactly the
truncation at the reciprocal of a threshold.

## Main results

* `SpineCalculus.Realisation.proj_mem_range_iff`, `proj_mem_openCore_iff`: the truncation by values.
* `SpineCalculus.Realisation.Model.IsThreshold.exists_core_homeomorph`: the homeomorphism.
-/

noncomputable section

open Set Function Topology Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
open scoped MatrixGroups

namespace SpineCalculus.Realisation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {hΓ : S.Γ ≤ orientationPreserving} {k : ℕ} {g : Fin k → SL(2, ℂ)}

/-- The values of the sites at a point are the reciprocals of the heights of its translates. -/
theorem exists_value_iff (P : ℝ → Prop) (p : UpperHalfSpace) :
    (∃ v : CuspSite hΓ g, P (polar v.vec (ofPoint p))) ↔
      ∃ (γ : S.Γ) (i : Fin k) (q : UpperHalfSpace), γ.1 p = g i • q ∧ P (1 / q.t) := by
  have key : ∀ (γ : S.Γ) i q, γ.1 p = g i • q →
      polar ((Orbit.of γ⁻¹ i : CuspSite hΓ g)).vec (ofPoint p) = 1 / q.t := fun γ i q e => by
    show polar (S.linearAction hΓ γ⁻¹ (horoballVector (g i))) (ofPoint p) = _
    rw [← S.polar_linearAction hΓ γ, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, S.linearAction_ofPoint, e, polar_horoballVector]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
    refine ⟨γ⁻¹, i, (g i)⁻¹ • (γ⁻¹ : S.Γ).1 p, (smul_inv_smul _ _).symm, ?_⟩
    have := key γ⁻¹ i _ (smul_inv_smul (g i) _).symm
    rw [inv_inv] at this
    rwa [← this]
  · rintro ⟨γ, i, q, e, hq⟩
    exact ⟨Orbit.of γ⁻¹ i, (key γ i q e).symm ▸ hq⟩

variable {M₀ : Type*} [TopologicalSpace M₀] {ε : ℝ} {a b : Fin k → ℂ}
  {j : M₀ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : Fin k → Canon.Torus → M₀}
  (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g (fun _ => ε⁻¹) a b j e)

include H in
/-- A translate lies in a horoball exactly when the projection lies in its image. -/
theorem mem_image_proj_iff (P : ℝ → Prop) (i : Fin k) (p : UpperHalfSpace) :
    H.proj (UpperHalfSpace.toOther p) ∈
        H.proj '' ((fun q => g i • q) '' {q : Canon.UpperHalfSpace3 | P q.height}) ↔
      ∃ (γ : S.Γ) (q : UpperHalfSpace), γ.1 p = g i • q ∧ P q.t := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
    obtain ⟨δ, hδ⟩ := H.proj_eq_proj.1 he
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    rw [otherGroupEquiv_smul] at hδ
    obtain ⟨q, rfl⟩ := UpperHalfSpace.toOther.surjective q
    dsimp only at hδ
    rw [← UpperHalfSpace.toOther_smul] at hδ
    exact ⟨γ, q, UpperHalfSpace.toOther.injective hδ, hq⟩
  · rintro ⟨γ, q, hq, hP⟩
    refine ⟨_, ⟨UpperHalfSpace.toOther q, hP, rfl⟩, H.proj_eq_proj.2 ⟨otherGroupEquiv S.Γ γ, ?_⟩⟩
    rw [otherGroupEquiv_smul, hq, UpperHalfSpace.toOther_smul]

variable (hΓ) in
include H in
/-- **The truncation consists of the points with all values at least the threshold.** -/
theorem proj_mem_range_iff (hε : 0 < ε) (p : UpperHalfSpace) :
    H.proj (UpperHalfSpace.toOther p) ∈ range j ↔
      ∀ v : CuspSite hΓ g, ε ≤ polar v.vec (ofPoint p) := by
  rw [H.range_eq, mem_compl_iff, mem_iUnion]
  refine Iff.trans (not_congr (Iff.trans (exists_congr fun i => mem_image_proj_iff H
    (ε⁻¹ < ·) i p) ?_)) (not_exists.trans (forall_congr' fun _ => not_lt))
  rw [exists_value_iff (hΓ := hΓ) (· < ε) p]
  constructor
  · rintro ⟨i, γ, q, hq, hlt⟩
    exact ⟨γ, i, q, hq, by rwa [one_div_lt q.t_pos hε, one_div]⟩
  · rintro ⟨γ, i, q, hq, hlt⟩
    exact ⟨i, γ, q, hq, by rwa [one_div_lt q.t_pos hε, one_div] at hlt⟩

variable {η : Fin k → ℝ}
  {E : Fin k → Canon.Torus × ℝ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  (hE : Canon.IsCuspEnds g (fun _ => ε⁻¹) a b j e η E)

include H hE in
/-- An end above a height is the image of the horoball of that height. -/
theorem image_end_eq (i : Fin k) {c : ℝ} (hc : η i < c) :
    E i '' {p | c ≤ p.2} =
      H.proj '' ((fun q => g i • q) '' {q : Canon.UpperHalfSpace3 | c ≤ q.height}) := by
  ext y
  constructor
  · rintro ⟨⟨⟨z, w⟩, u⟩, hu, rfl⟩
    let q : Canon.UpperHalfSpace3 :=
      ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) * a i +
        ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) * b i, u,
        (hE.eta_pos i).trans (hc.trans_le hu)⟩
    refine ⟨_, ⟨q, hu, rfl⟩, (hE.apply_eq i _ _ q (hc.trans_le hu) rfl).symm.trans ?_⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne',
      Circle.exp_arg, Circle.exp_arg]
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨x, hx, -⟩ := H.existsUnique_coordinates i q.base
    exact ⟨((Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)), q.height), hq,
      hE.apply_eq i x.1 x.2 q (hc.trans_le hq) hx⟩

variable (hΓ) in
include H hE in
/-- **The open core consists of the points with all values above the threshold.** -/
theorem proj_mem_openCore_iff (hε : 0 < ε) (p : UpperHalfSpace) :
    H.proj (UpperHalfSpace.toOther p) ∈ Canon.IsHoroballTruncationBy.openCore (fun _ => ε⁻¹) E ↔
      ∀ v : CuspSite hΓ g, ε < polar v.vec (ofPoint p) := by
  rw [Canon.IsHoroballTruncationBy.openCore, mem_compl_iff, mem_iUnion]
  have hi : ∀ i, H.proj (UpperHalfSpace.toOther p) ∈ E i '' {q | ε⁻¹ ≤ q.2} ↔
      ∃ (γ : S.Γ) (q : UpperHalfSpace), γ.1 p = g i • q ∧ ε⁻¹ ≤ q.t := fun i => by
    rw [image_end_eq H hE i (hE.eta_lt i)]
    exact mem_image_proj_iff H (ε⁻¹ ≤ ·) i p
  refine Iff.trans (not_congr (Iff.trans (exists_congr hi) ?_))
    (not_exists.trans (forall_congr' fun _ => not_le))
  rw [exists_value_iff (hΓ := hΓ) (· ≤ ε) p]
  constructor
  · rintro ⟨i, γ, q, hq, hle⟩
    exact ⟨γ, i, q, hq, by rwa [one_div_le q.t_pos hε, one_div]⟩
  · rintro ⟨γ, i, q, hq, hle⟩
    exact ⟨i, γ, q, hq, by rwa [one_div_le q.t_pos hε, one_div] at hle⟩

namespace Model

variable {m l : Fin k → S.Γ} {a' b' : Fin k → ℂ} {hc : S.IsCuspCoordinates m l g a' b'}
  {hk : 0 < k} {D : Model (cuspSites (hΓ := hΓ) hk hc) (cuspSiteAction (hΓ := hΓ) hk hc)}

/-- The values at the point of a ray. -/
theorem value_rayPoint {y : Space} (hy : y ∈ future) (v : CuspSite hΓ g) :
    polar v.vec y = √(quad y) * polar v.vec (ofPoint (rayPoint y hy)) := by
  conv_lhs => rw [← smul_ofPoint_rayPoint hy, map_smul, smul_eq_mul]

namespace IsThreshold

variable (h : D.IsThreshold ε)

/-- The point of hyperbolic space of a point of a truncated tetrahedron. -/
def point (t : D.Tet) (x : truncatedTetrahedron fun _ => True) : UpperHalfSpace :=
  rayPoint (D.map t (D.stretch ε t x.1)) (D.map_mem_future t _
    (h.stretch_mem x.2.1 fun a => x.2.2 a trivial).1
    (h.stretch_mem x.2.1 fun a => x.2.2 a trivial).2.1)

/-- The point depends continuously on the point of the tetrahedron. -/
theorem continuous_point (t : D.Tet) : Continuous (h.point t) := by
  have hc : Continuous fun x : truncatedTetrahedron (fun _ : Fin 4 => True) =>
      D.map t (D.stretch ε t x.1) :=
    ((D.continuousOn_map t).comp h.continuousOn_stretch fun x hx =>
      (h.stretch_mem hx.1 fun a => hx.2 a trivial).1).domRestrict
  exact continuous_rayPoint.comp (hc.subtype_mk fun x => D.map_mem_future t _
    (h.stretch_mem x.2.1 fun a => x.2.2 a trivial).1
    (h.stretch_mem x.2.1 fun a => x.2.2 a trivial).2.1)

/-- The values at a point of a tetrahedron: above the threshold, strictly off the triangles. -/
theorem le_value_point (t : D.Tet) (x : truncatedTetrahedron fun _ => True) :
    (∀ v : CuspSite hΓ g, ε ≤ polar v.vec (ofPoint (h.point t x))) ∧
      ((∀ a, x.1 a < 2 / 3) → ∀ v : CuspSite hΓ g, ε < polar v.vec (ofPoint (h.point t x))) := by
  obtain ⟨hm, hlt, hL⟩ := h.stretch_mem (t := t) x.2.1 fun a => x.2.2 a trivial
  obtain ⟨hle, hlt'⟩ := h.value_iff t hm hlt
  have hy := D.map_mem_future t _ hm hlt
  have hs := Real.sqrt_pos.2 hy.2
  constructor
  · intro v
    refine le_of_mul_le_mul_left ?_ hs
    exact (mul_comm _ _).trans_le ((hle.2 (fun a => (hL a).1) v).trans_eq (value_rayPoint hy v))
  · intro hx v
    refine lt_of_mul_lt_mul_left ?_ hs.le
    exact (mul_comm _ _).trans_lt
      ((hlt'.2 (fun a => (hL a).2 (hx a)) v).trans_eq (value_rayPoint hy v))

/-- Glued points of tetrahedra are translates. -/
theorem smul_point_eq (f : D.Face) (x : truncatedTetrahedron fun _ => True)
    (h0 : x.1 (D.side (f, false)).2 = 0) (x' : truncatedTetrahedron fun _ => True)
    (hx' : x'.1 = x.1 ∘ (D.perm f).symm) :
    (D.deck f).1 (h.point (D.side (f, true)).1 x') = h.point (D.side (f, false)).1 x := by
  have hlt : ∀ a, x.1 a < 1 := fun a => lt_of_le_of_lt (x.2.2 a trivial) (by norm_num)
  obtain ⟨hm, hlt', -⟩ := h.stretch_mem (t := (D.side (f, false)).1) x.2.1 fun a => x.2.2 a trivial
  have hst : D.stretch ε (D.side (f, true)).1 x'.1 =
      D.stretch ε (D.side (f, false)).1 x.1 ∘ (D.perm f).symm := by
    rw [hx', IsThreshold.stretch_glue f x.2.1 hlt h0]
  have hz0 : D.stretch ε (D.side (f, false)).1 x.1 (D.side (f, false)).2 = 0 := by
    simp only [Model.stretch, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, h0,
      smul_eq_mul, zero_add]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases eq_or_ne b (D.side (f, false)).2 with rfl | hb
    · rw [stretchWeight_eq_zero (by simp [h0]), zero_mul]
    · simp [Ne.symm hb]
  have hg := D.map_glue f _ hm hz0
  rw [← hst] at hg
  refine ofPoint_injective ?_
  have hy := D.map_mem_future (D.side (f, false)).1 _ hm hlt'
  rw [← S.linearAction_ofPoint hΓ]
  refine smul_right_injective Space (Real.sqrt_pos.2 hy.2).ne' ?_
  show √(quad _) • _ = √(quad _) • _
  rw [IsThreshold.point, IsThreshold.point, smul_ofPoint_rayPoint hy, ← map_smul]
  have hq : quad (D.map (D.side (f, false)).1 (D.stretch ε (D.side (f, false)).1 x.1)) =
      quad (D.map (D.side (f, true)).1 (D.stretch ε (D.side (f, true)).1 x'.1)) := by
    rw [← hg]
    exact (cuspSiteAction (hΓ := hΓ) hk hc).quad_rep _ _
  rw [hq, smul_ofPoint_rayPoint]
  exact hg

include h in
/-- A chain of gluings of simplices between stretched points comes from the truncated tetrahedra. -/
theorem eqvGen_glueStep {p q : D.Tet × (Fin 4 → ℝ)}
    (hpq : Relation.EqvGen (SimplexStep D.side D.perm) p q) :
    (∀ x : truncatedTetrahedron (fun _ : Fin 4 => True), D.stretch ε p.1 x.1 = p.2 →
      ∃ y : truncatedTetrahedron (fun _ : Fin 4 => True), D.stretch ε q.1 y.1 = q.2 ∧
        Quot.mk (GlueStep D.side D.perm fun _ _ => True) ⟨p.1, x⟩ =
          Quot.mk (GlueStep D.side D.perm fun _ _ => True) ⟨q.1, y⟩) ∧
    ∀ x : truncatedTetrahedron (fun _ : Fin 4 => True), D.stretch ε q.1 x.1 = q.2 →
      ∃ y : truncatedTetrahedron (fun _ : Fin 4 => True), D.stretch ε p.1 y.1 = p.2 ∧
        Quot.mk (GlueStep D.side D.perm fun _ _ => True) ⟨p.1, y⟩ =
          Quot.mk (GlueStep D.side D.perm fun _ _ => True) ⟨q.1, x⟩ := by
  have hmem : ∀ (π : Equiv.Perm (Fin 4)) {x : Fin 4 → ℝ},
      x ∈ truncatedTetrahedron (fun _ => True) → x ∘ π ∈ truncatedTetrahedron (fun _ => True) :=
    fun π x hx =>
      ⟨⟨fun _ => hx.1.1 _, (Equiv.sum_comp π x).trans hx.1.2⟩, fun _ _ => hx.2 _ trivial⟩
  have hzero : ∀ (t : D.Tet) (x : truncatedTetrahedron fun _ : Fin 4 => True) (a : Fin 4),
      D.stretch ε t x.1 a = 0 → x.1 a = 0 := fun t x a ha => by
    by_cases hc : ∀ b, x.1 b ≤ 1 / 2
    · rwa [stretch_eq_self hc] at ha
    push Not at hc
    obtain ⟨b, hb⟩ := hc
    have hb1 : x.1 b < 1 := lt_of_le_of_lt (x.2.2 b trivial) (by norm_num)
    obtain ⟨hL0, hL1⟩ := h.cornerValue_mem t x.2.1 hb1
    have hpos : 0 < stretchedDist (D.cornerValue ε t b x.1) (1 - x.1 b) / (1 - x.1 b) := by
      refine div_pos ?_ (by linarith)
      simp only [stretchedDist]
      nlinarith [x.2.2 b trivial, D.θ_le]
    rw [stretch_eq x.2.1 hb.le hb1] at ha
    rcases eq_or_ne a b with rfl | hab
    · have := (h.stretch_mem (t := t) x.2.1 fun c => x.2.2 c trivial).1
      rw [stretch_eq x.2.1 hb.le hb1] at this
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul] at ha
      rw [show x.1 a - 1 = -(1 - x.1 a) by ring, mul_neg, div_mul_cancel₀ _ (by linarith)] at ha
      simp only [stretchedDist] at ha
      nlinarith [x.2.2 a trivial, D.θ_le]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hab, smul_eq_mul,
        zero_add, sub_zero, mul_eq_zero] at ha
      exact ha.resolve_left hpos.ne'
  induction hpq with
  | rel p q hs =>
    obtain ⟨f, hp, hp0, hq, hq2⟩ := hs
    obtain ⟨t, z⟩ := p
    obtain ⟨t', z'⟩ := q
    dsimp only at hp hp0 hq hq2 ⊢
    subst hp hq hq2
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h0 := hzero _ x _ (hx.symm ▸ hp0)
      refine ⟨⟨_, hmem (D.perm f).symm x.2⟩, ?_, Quot.sound ⟨f, rfl, h0, rfl, rfl⟩⟩
      rw [IsThreshold.stretch_glue f x.2.1
        (fun a => lt_of_le_of_lt (x.2.2 a trivial) (by norm_num)) h0, hx]
    · have h0 : y.1 (D.perm f (D.side (f, false)).2) = 0 :=
        hzero _ y _ (by rw [hy]; simpa using hp0)
      let x : truncatedTetrahedron (fun _ : Fin 4 => True) := ⟨_, hmem (D.perm f) y.2⟩
      have hyx : y.1 = x.1 ∘ (D.perm f).symm := funext fun a => by simp [x]
      refine ⟨x, ?_, Quot.sound ⟨f, rfl, h0, rfl, hyx⟩⟩
      have := IsThreshold.stretch_glue (ε := ε) f x.2.1
        (fun a => lt_of_le_of_lt (x.2.2 a trivial) (by norm_num)) h0
      rw [← hyx, hy] at this
      funext a
      simpa using (congrFun this (D.perm f a)).symm
  | refl p => exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩
  | symm p q _ ih =>
    exact ⟨fun x hx => (ih.2 x hx).imp fun _ hy => ⟨hy.1, hy.2.symm⟩,
      fun x hx => (ih.1 x hx).imp fun _ hy => ⟨hy.1, hy.2.symm⟩⟩
  | trans p q r _ _ ih ih' =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, e₁⟩ := ih.1 x hx
      obtain ⟨z, hz, e₂⟩ := ih'.1 y hy
      exact ⟨z, hz, e₁.trans e₂⟩
    · obtain ⟨y, hy, e₁⟩ := ih'.2 x hx
      obtain ⟨z, hz, e₂⟩ := ih.2 y hy
      exact ⟨z, hz, e₂.trans e₁⟩

include H in
/-- **The glued space of a model is the horoball truncation at its threshold.** -/
theorem exists_core_homeomorph :
    ∃ F : GluedSpace D.side D.perm (fun _ _ => True) ≃ₜ M₀,
      ∀ t (x : truncatedTetrahedron fun _ => True),
        j (F (Quot.mk _ ⟨t, x⟩)) = H.proj (UpperHalfSpace.toOther (h.point t x)) := by
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  let pt : (Σ _ : D.Tet, truncatedTetrahedron fun _ : Fin 4 => True) → range j := fun y =>
    ⟨H.proj (UpperHalfSpace.toOther (h.point y.1 y.2)),
      (proj_mem_range_iff hΓ H h.pos _).2 (h.le_value_point y.1 y.2).1⟩
  have hpt : Continuous pt := Continuous.subtype_mk (H.continuous_proj.comp
    (UpperHalfSpace.toOther.continuous.comp (continuous_sigma fun t => h.continuous_point t))) _
  have hwell : ∀ y y', GlueStep D.side D.perm (fun _ _ => True) y y' → pt y = pt y' := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨f, ht, h0, ht', hx'⟩
    dsimp only at ht h0 ht' hx'
    subst ht ht'
    refine Subtype.ext (H.proj_eq_proj.2 ⟨otherGroupEquiv S.Γ (D.deck f), ?_⟩)
    rw [otherGroupEquiv_smul, h.smul_point_eq f x h0 x' hx']
  let F₀ : GluedSpace D.side D.perm (fun _ _ => True) → range j := Quot.lift pt hwell
  have hF₀ : Continuous F₀ := continuous_quot_lift hwell hpt
  have : CompactSpace (truncatedTetrahedron fun _ : Fin 4 => True) := by
    refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).inter_right ?_)
    have hT : {x : Fin 4 → ℝ | ∀ a : Fin 4, True → x a ≤ 2 / 3} = ⋂ a, {x | x a ≤ 2 / 3} := by
      ext; simp
    show IsClosed {x : Fin 4 → ℝ | ∀ a : Fin 4, True → x a ≤ 2 / 3}
    rw [hT]
    exact isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const
  have : CompactSpace (GluedSpace D.side D.perm (fun _ _ => True)) :=
    Quot.mk_surjective.compactSpace continuous_quot_mk
  have hbij : Bijective F₀ := by
    constructor
    · rintro ⟨t, x⟩ ⟨t', x'⟩ he
      obtain ⟨δ, hδ⟩ := H.proj_eq_proj.1 (congrArg Subtype.val he)
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      rw [otherGroupEquiv_smul] at hδ
      have hδ' := UpperHalfSpace.toOther.injective hδ
      obtain ⟨hm, hlt, -⟩ := h.stretch_mem (t := t) x.2.1 fun a => x.2.2 a trivial
      obtain ⟨hm', hlt', -⟩ := h.stretch_mem (t := t') x'.2.1 fun a => x'.2.2 a trivial
      set y := D.map t (D.stretch ε t x.1)
      set y' := D.map t' (D.stretch ε t' x'.1)
      have hy : y ∈ future := D.map_mem_future t _ hm hlt
      have hy' : y' ∈ future := D.map_mem_future t' _ hm' hlt'
      have hsim : (cuspSiteAction (hΓ := hΓ) hk hc).rep γ y' = (√(quad y') / √(quad y)) • y := by
        show S.linearAction hΓ γ y' = _
        conv_lhs => rw [← smul_ofPoint_rayPoint hy', map_smul, S.linearAction_ofPoint,
          show γ.1 (rayPoint y' hy') = rayPoint y hy from hδ']
        conv_rhs => arg 2; rw [← smul_ofPoint_rayPoint hy]
        rw [smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hy.2).ne']
      have := D.eqvGen_of_map_eq t' t _ hm' _ hm hlt' hlt γ _
        (div_pos (Real.sqrt_pos.2 hy'.2) (Real.sqrt_pos.2 hy.2)) hsim
      obtain ⟨z, hz, e⟩ := (h.eqvGen_glueStep this).1 x' rfl
      obtain rfl : z = x := Subtype.ext (h.stretch_injective z.2.1 (fun a => z.2.2 a trivial)
        x.2.1 (fun a => x.2.2 a trivial) hz)
      exact e.symm
    · rintro ⟨q, hq⟩
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      have hval := (proj_mem_range_iff hΓ H h.pos p).1 hq
      obtain ⟨t, z, hz, γ, c, hcpos, hlt, he⟩ := D.exists_map_eq _ (ofPoint_mem_future p)
      have hy := D.map_mem_future t z hz hlt
      have hpt' : γ.1 (rayPoint _ hy) = p := by
        refine ofPoint_injective ?_
        rw [← S.linearAction_ofPoint hΓ]
        have hc' : c = √(quad (D.map t z)) := by
          have := congrArg quad he
          rw [(cuspSiteAction (hΓ := hΓ) hk hc).quad_rep, quad_smul, quad_ofPoint, mul_one] at this
          rw [this, Real.sqrt_sq hcpos.le]
        refine smul_right_injective Space hcpos.ne' ?_
        show c • _ = c • _
        rw [← he, ← map_smul, hc', smul_ofPoint_rayPoint]
        rfl
      have hzv : ∀ v : CuspSite hΓ g, ε * √(quad (D.map t z)) ≤ polar v.vec (D.map t z) := by
        intro v
        rw [value_rayPoint hy, mul_comm ε]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have := hval (γ • v)
        rwa [Orbit.vec_smul, ← hpt', ← S.linearAction_ofPoint hΓ, S.polar_linearAction] at this
      obtain ⟨x, hx, hxle, hxz⟩ := h.exists_stretch_eq (t := t) hz hlt
        ((h.value_iff t hz hlt).1.1 hzv)
      refine ⟨Quot.mk _ ⟨t, x, hx, fun a _ => hxle a⟩, Subtype.ext ?_⟩
      show H.proj (UpperHalfSpace.toOther (h.point t ⟨x, hx, fun a _ => hxle a⟩)) = _
      refine (H.proj_eq_proj.2 ⟨otherGroupEquiv S.Γ γ, ?_⟩).symm
      rw [otherGroupEquiv_smul, ← hpt']
      simp only [IsThreshold.point, hxz]
  refine ⟨(hF₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)).trans
    H.isEmbedding.toHomeomorph.symm, fun t x => ?_⟩
  show j (H.isEmbedding.toHomeomorph.symm (pt ⟨t, x⟩)) = _
  exact congrArg Subtype.val (H.isEmbedding.toHomeomorph.apply_symm_apply _)

end IsThreshold

end Model

end SpineCalculus.Realisation

end
