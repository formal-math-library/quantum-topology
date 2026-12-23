import Canon.Other.Proofs.Lemmas.Skein.HalfPlanePoint
import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stated tangles over the half plane

Vertically framed curves over the closed half plane are tangles once a few conditions on their
coordinates hold; the half circle over the edge is the basic example. Over a surface with one
boundary edge, isotopy keeps the order of the heights of the ends.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The edge of the half plane is connected. -/
lemma sameBoundaryEdge_halfPlane {p q : EuclideanHalfSpace 2} (hp : p.1 0 = 0) (hq : q.1 0 = 0) :
    SameBoundaryEdge p q := by
  let g : ℝ → EuclideanHalfSpace 2 := fun y => ⟨!₂[0, y], by simp⟩
  have hg : Continuous g := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> fun_prop)) _
  have hmem : ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 → g (x.1 1) = x := fun x hx =>
    Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [g, hx])
  refine (isPreconnected_range hg).subset_connectedComponentIn ⟨p.1 1, hmem p hp⟩ ?_
    ⟨q.1 1, hmem q hq⟩
  rintro _ ⟨y, rfl⟩
  exact (isBoundaryPoint_halfPlane _).2 (by simp [g])

lemma curveVelocity_halfPlane {x y z : ℝ → ℝ} {t x' y' z' : ℝ} (h0 : ∀ u, 0 ≤ x u)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) (r : ℝ) :
    curveVelocity thickeningModel (fun u => (verticalPoint (x u) (y u) (z u) r).proj) t =
      ((!₂[x', y'] : EuclideanSpace ℝ (Fin 2)), z') := by
  have e : mfderiv 𝓘(ℝ) thickeningModel
      (fun u => (verticalPoint (x u) (y u) (z u) r).proj) t = _ :=
    (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_verticalPoint (mem_univ t) (fun u _ => h0 u)
      hx hy hz r)).mfderiv
  simp only [curveVelocity, e]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

lemma arcVelocity_halfPlane {x y z : ℝ → ℝ} {t x' y' z' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ x u) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hz : HasDerivAt z z' t) (r : ℝ) :
    arcVelocity (fun u => (verticalPoint (x u) (y u) (z u) r).proj) t = (!₂[x', y'], z') := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have e : mfderivWithin 𝓘(ℝ) thickeningModel
      (fun u => (verticalPoint (x u) (y u) (z u) r).proj) (Icc 0 1) t = _ :=
    (hasMFDerivWithinAt_verticalPoint ht h0 hx hy hz r).mfderivWithin hu
  simp only [arcVelocity, e]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

/-- The conditions for a vertically framed curve to be an arc of a tangle over the half plane. -/
lemma isTangleBand_single {x y z : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) (x0 : x 0 = 0) (x1 : x 1 = 0)
    (xpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < x t) (hh : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Ioo (0 : ℝ) 1)
    (hz01 : z 0 ≠ z 1) (d0 : deriv x 0 ≠ 0) (d1 : deriv x 1 ≠ 0)
    (reg : ∀ t ∈ Icc (0 : ℝ) 1, deriv x t ≠ 0 ∨ deriv y t ≠ 0)
    (inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x s = x t → y s = y t → z s = z t → s = t) :
    IsTangleBand (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun t => verticalPoint (x t) (y t) (z t) r) := by
  have x0' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact x0.ge
    rcases eq_or_lt_of_le ht.2 with rfl | h'
    exacts [x1.ge, (xpos t ⟨h, h'⟩).le]
  have vel : ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (verticalPoint (x u) (y u) (z u) r).proj) t =
        (!₂[deriv x t, deriv y t], deriv z t) := fun t ht =>
    arcVelocity_halfPlane ht x0' (hx.differentiable (by simp) t).hasDerivAt
      (hy.differentiable (by simp) t).hasDerivAt (hz.differentiable (by simp) t).hasDerivAt r
  have tmem : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have xend : ∀ b, x (endTime b) = 0 := fun b => by cases b <;> simp [endTime, x0, x1]
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun _ => contMDiffOn_verticalPoint r hx.contDiffOn hy.contDiffOn hz.contDiffOn x0',
    fun i j s hs t ht h => ?_, fun i => i.elim0, fun i => i.elim0, fun _ t ht => hh t ht,
    fun i => i.elim0, fun i t ht => ?_, fun i b => ?_, fun i b => ?_, fun i t ht => ?_,
    fun i b => ⟨r, hr, rfl⟩, fun p q hpq _ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨e1, e2⟩ := halfPlanePoint_inj (by simpa using x0' s hs) (by simpa using x0' t ht) h1
    exact ⟨Subsingleton.elim _ _, inj s hs t ht (by simpa using e1) (by simpa using e2) h2⟩
  · refine (isInteriorPoint_halfPlane _).2 ?_
    show 0 < (halfPlanePoint !₂[x t, y t, 0]).1 0
    rw [val_halfPlanePoint (by simpa using x0' t (Ioo_subset_Icc_self ht))]
    simpa using xpos t ht
  · refine (isBoundaryPoint_halfPlane _).2 ?_
    show (halfPlanePoint !₂[x (endTime b), y (endTime b), 0]).1 0 = 0
    rw [val_halfPlanePoint (by simp [xend b])]
    simp [xend b]
  · rw [vel _ (tmem b)]
    cases b <;> simpa [endTime]
  · rw [vel t ht, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a • (!₂[deriv x t, deriv y t] : EuclideanSpace ℝ (Fin 2)) + b • 0 = 0 :=
      congrArg Prod.fst hab
    have h2 : a * deriv z t + b * r = 0 := congrArg Prod.snd hab
    have e0 : a * deriv x t = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have e1 : a * deriv y t = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    have ha : a = 0 := by
      rcases reg t ht with h | h
      exacts [(mul_eq_zero.1 e0).resolve_right h, (mul_eq_zero.1 e1).resolve_right h]
    exact ⟨ha, by simpa [ha, hr.ne'] using h2⟩
  · obtain ⟨i, b⟩ := p
    obtain ⟨j, c⟩ := q
    have hbc : b ≠ c := fun h => hpq (by rw [h, Subsingleton.elim i j])
    cases b <;> cases c <;> first | exact absurd rfl hbc | exact hz01 | exact hz01.symm

/-! ### The half circle over the edge -/

/-- The half circle of radius `1/2` about the origin, descending from height `5/8` at its end
`(0,-1/2)` to `3/8` at its end `(0,1/2)`. -/
def capBand (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (Real.sin (Real.pi * t) / 2) (-Real.cos (Real.pi * t) / 2)
    (1 / 2 + Real.cos (Real.pi * t) / 8) (1 / 2)

lemma isTangleBand_capBand :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => capBand) := by
  have hx : ∀ t, HasDerivAt (fun t => Real.sin (Real.pi * t) / 2)
      (Real.cos (Real.pi * t) * Real.pi / 2) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul Real.pi).sin).div_const 2
  have hy : ∀ t, HasDerivAt (fun t => -Real.cos (Real.pi * t) / 2)
      (Real.sin (Real.pi * t) * Real.pi / 2) t := fun t => by
    simpa using ((((hasDerivAt_id t).const_mul Real.pi).cos).neg).div_const 2
  have hπ := Real.pi_pos
  refine isTangleBand_single (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by simp)
    (by simp) (fun t ht => ?_) (fun t ht => ?_) (by norm_num) ?_ ?_ (fun t ht => ?_)
    (fun s hs t ht _ hcos _ => ?_)
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ ht.1) (by nlinarith [ht.2]))
      two_pos
  · constructor <;> nlinarith [Real.cos_le_one (Real.pi * t), Real.neg_one_le_cos (Real.pi * t)]
  · rw [(hx 0).deriv]
    simp [hπ.ne']
  · rw [(hx 1).deriv]
    simp [hπ.ne']
  · rw [(hx t).deriv, (hy t).deriv]
    by_contra h
    push Not at h
    have h1 : Real.cos (Real.pi * t) = 0 := by simpa [hπ.ne'] using h.1
    have h2 : Real.sin (Real.pi * t) = 0 := by simpa [hπ.ne'] using h.2
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  · exact mul_left_cancel₀ hπ.ne' (Real.injOn_cos
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      (by linarith))

/-- The half circle as a tangle with one arc. -/
def capTangle : Tangle (EuclideanHalfSpace 2) where
  numLoops := 0
  numArcs := 1
  loop i := i.elim0
  arc _ := capBand
  isTangleBand := isTangleBand_capBand

/-- The half circle with sign `ε` at its higher and `ε'` at its lower end. -/
def capStated (ε ε' : ℤˣ) : StatedTangle (EuclideanHalfSpace 2) :=
  ⟨capTangle, fun p => cond p.2 ε' ε⟩

lemma height_capTangle (b : Bool) :
    (capTangle.endPoint ((⟨0, Nat.one_pos⟩ : Fin 1), b)).height = cond b (3 / 8) (5 / 8) := by
  cases b <;>
    simp [Tangle.endPoint, capTangle, capBand, endTime, FramedPoint.height, verticalPoint] <;>
      norm_num

/-! ### Isotopy keeps the order of heights -/

section Order

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

lemma Tangle.IsotopicVia.height_lt_iff {T T' : Tangle F} {e : Fin T.numArcs ≃ Fin T'.numArcs}
    {r : Fin T.numArcs → Bool} (h : T.IsotopicVia T' e r)
    (hF : ∀ x y : F, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y → SameBoundaryEdge x y)
    (p q : T.End) :
    (T.endPoint p).height < (T.endPoint q).height ↔
      (T'.endPoint (e p.1, xor (r p.1) p.2)).height <
        (T'.endPoint (e q.1, xor (r q.1) q.2)).height := by
  obtain ⟨e', r', Φ, Ψ, -, hΨ, hb, -, h0, -, h1⟩ := h
  rcases eq_or_ne p q with rfl | hpq
  · simp
  let g : T.End → ℝ → ℝ := fun p s => (Ψ p.1 (s, endTime p.2)).height
  have tmem : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hg : ∀ p, Continuous (g p) := fun p =>
    (continuous_snd.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : F × ℝ → Type _))).comp
      ((hΨ p.1).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun s => ⟨mem_univ _, tmem p.2⟩)
  have hne : ∀ s, g p s ≠ g q s := fun s => (hb s).heights_ne p q hpq
    (hF _ _ ((hb s).end_boundary p.1 p.2) ((hb s).end_boundary q.1 q.2))
  have key : g p 0 < g q 0 ↔ g p 1 < g q 1 := by
    have hc : Continuous fun s => g q s - g p s := (hg q).sub (hg p)
    constructor <;> intro h <;> by_contra hn <;> push Not at hn
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
        ⟨sub_nonpos.2 hn, (sub_pos.2 h).le⟩
      exact hne s (sub_eq_zero.1 hs).symm
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        ⟨sub_nonpos.2 hn, (sub_pos.2 h).le⟩
      exact hne s (sub_eq_zero.1 hs).symm
  have e0 : ∀ p : T.End, g p 0 = (T.endPoint p).height := fun p =>
    congrArg FramedPoint.height (h0 _ _ (tmem p.2))
  have e1 : ∀ p : T.End, g p 1 = (T'.endPoint (e p.1, xor (r p.1) p.2)).height := fun p => by
    refine congrArg FramedPoint.height ((h1 _ _ (tmem p.2)).trans ?_)
    cases p.2 <;> cases r p.1 <;> simp [Tangle.endPoint, endTime]
  rwa [e0, e0, e1, e1] at key

lemma Tangle.IsIsotopic.numArcs_eq {T T' : Tangle F} (h : T.IsIsotopic T') :
    T.numArcs = T'.numArcs := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e, -, -⟩ := h
    simpa using Fintype.card_congr e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma StatedTangle.IsIsotopic.toTangle {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.toTangle.IsIsotopic β.toTangle := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e, r, h, -⟩ := h
    exact .rel _ _ ⟨e, r, h⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The highest end has sign `ε`. -/
def StatedTangle.TopSign (ε : ℤˣ) (α : StatedTangle F) : Prop :=
  ∃ p, α.state p = ε ∧ ∀ q, q ≠ p → (α.endPoint q).height < (α.endPoint p).height

lemma StatedTangle.IsIsotopic.topSign_iff {α β : StatedTangle F}
    (hF : ∀ x y : F, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y → SameBoundaryEdge x y)
    (h : α.IsIsotopic β) (ε : ℤˣ) : α.TopSign ε ↔ β.TopSign ε := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel α β h =>
    obtain ⟨e, r, hv, hs⟩ := h
    let f : α.End → β.End := fun p => (e p.1, xor (r p.1) p.2)
    have hlt := fun p q => hv.height_lt_iff hF p q
    have finj : Function.Injective f := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hij
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hij
      obtain rfl := e.injective h1
      cases hb : r i <;> simp_all [f]
    constructor
    · rintro ⟨p, hp, hmax⟩
      refine ⟨f p, (hs p.1 p.2).trans hp, fun q hq => ?_⟩
      obtain ⟨q', rfl⟩ : ∃ q', f q' = q :=
        ⟨(e.symm q.1, xor (r (e.symm q.1)) q.2), by simp [f]⟩
      exact (hlt q' p).1 (hmax q' fun h => hq (h ▸ rfl))
    · rintro ⟨q, hq, hmax⟩
      obtain ⟨p, rfl⟩ : ∃ p, f p = q := ⟨(e.symm q.1, xor (r (e.symm q.1)) q.2), by simp [f]⟩
      exact ⟨p, (hs p.1 p.2).symm.trans hq,
        fun q' hq' => (hlt q' p).2 (hmax _ (finj.ne hq'))⟩

end Order

end Canon.Skein
