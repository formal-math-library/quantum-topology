import Canon.TangleGeneral.Higher.Proofs.Birth.AlongEnd
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldPlane
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkCentre

/-!
# Points of the fold as sources of straight moves

The plane of a member at a point of its fold is the horizontal image of its tangent plane there, so
over it the point is a source of labels.  Where the second derivative of the values along the fold
vanishes the form there is twice the one across the axis, so frames of straight moves with the
point, plane and form of the members at such centres, and the values along the fold as profiles,
start at the end of the contraction along the axis.

## Main results

* `TangleGeneral.Higher.isSourcePlane_foldPoint`: **the points are sources over the planes.**
* `TangleGeneral.Higher.pathStart_foldPoint_eq_zero_iff`: **their planes are the lifts along the
  slope of the values.**
* `TangleGeneral.Higher.isAlongEnd_timedHeight_fold`: **frames at the centres start at the end of
  the contraction.**
-/

open Set Filter Function HigherBord HigherTangle Matrix
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff Topology InnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

section Chart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {s : ExtSimplex l}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh) (hn : 1 ≤ n)
  (hc : HasMemberCharts σ p) {X : ℝ} (hX : (Pi.single p X, pointParam) ∈ dom)
include g hn hc hX

/-- **At a point of the axis of a chart of the member** are the point of the fold, the plane and
the form. -/
theorem IsBirthChart.memberAxis_eq :
    foldPoint σ (X, s) = φ (Pi.single p X, pointParam) ∧
      memberAxisPlane p (memberOverPoint σ.M s) X = velocityPlane (axisRead p φ X pointParam) ∧
      memberAxisForm p (memberOverPoint σ.M s) X = velocityForm (axisRead p φ X pointParam)
        (fderiv ℝ (fderiv ℝ fun y ↦ F (y, pointParam)) (Pi.single p X)) := by
  obtain ⟨V, dom', φ', F', sh', -, h, hx, he, hv, hF⟩ := exists_chart_near_single (σ := σ)
    (W₀ := univ) isOpen_univ (by simpa using g) hX
  have hE : axisRead p φ' X s.1 = axisRead p φ X pointParam := by
    rw [h.sheetVelocity_eq_fderiv hx, g.sheetVelocity_eq_fderiv hX] at hv
    exact congrArg (horizontal k n).comp hv
  refine ⟨((h.foldPoint_single hn hc inter_subset_left hx).2.1).trans he, ?_, ?_⟩
  · rw [h.memberAxisPlane_eq hn hc inter_subset_left hx, hE]
  · rw [h.memberAxisForm_eq hn hc inter_subset_left hx, hE, hF]

end Chart

section Source

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}

/-- **A point of the fold is a source of labels** over the plane of the member there. -/
theorem isSourcePlane_foldPoint (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
    {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) {ζ : ExtSimplex l → ℝ}
    (hmem : ∀ s, ζ s ∈ foldSet σ.toPBordSimplex s) (s : ExtSimplex l) :
    IsSourcePlane (memberAxisPlane p (memberOverPoint σ.M s) (ζ s)) ax
      (pathStart (markProj π (Mark k n))
        (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (ζ s, s)), s),
          euclid_foldPoint_mem hmem s⟩)) := by
  obtain ⟨M, dom, φ, F, sh, hM, h, hx⟩ := hc.exists_chart hn (hmem s)
  set A := fderiv ℝ (fun y ↦ φ (y, s.1)) (Pi.single p (ζ s))
  have hE : Injective ((horizontal k n).comp A) := h.injective_axisRead hn hx
  have hr : ∀ v, A v ax.castSucc = v p := fun v ↦ by
    rw [show ax.castSucc = axisDir k n from Fin.ext (by simp [axisDir]; omega)]
    exact h.fderiv_axisDir hn hx v
  have hP := h.orthogonal_toSubmodule hM hx
    (congrArg (fun y ↦ euclid 0 _ ((0 : Fin 0 → ℝ), y)) (h.foldPoint_single hn hc hM hx).2.1)
    (σ.toSubmodule_label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ),
      foldPoint σ.toPBordSimplex (ζ s, s)), s), euclid_foldPoint_mem hmem s⟩)
  have hpl := h.memberAxisPlane_eq hn hc hM hx
  refine ⟨apply_verticalVector_ne_zero hP hE,
    apply_horizontalVector_ne hP (v := Pi.single p 1) (by rw [hr]; simp),
    ⟨(horizontal k n).comp A (Pi.single p 1), ?_, ?_⟩, fun t ht _ ↦ ?_⟩
  · rw [hpl]
    exact (velocityPlane_eq_self_iff hE _).2 ⟨_, rfl⟩
  · show A (Pi.single p 1) ax.castSucc ≠ 0
    rw [hr]
    simp
  · obtain ⟨v, rfl⟩ : t ∈ LinearMap.range
        ((euclidVectorL (k + (n + 1))).comp A).toLinearMap :=
      hP ▸ (mem_orthogonal_toSubmodule_iff _).2 ht
    rw [hpl]
    refine (velocityPlane_eq_self_iff hE _).2 ⟨v, ?_⟩
    funext r
    simp [horizontal, euclidVectorL, A]

/-- **The plane of a point of the fold is the lift of that of the member** along the slope of the
values along the fold. -/
theorem pathStart_foldPoint_eq_zero_iff (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
    {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) {ζ : ExtSimplex l → ℝ}
    (hmem : ∀ s, ζ s ∈ foldSet σ.toPBordSimplex s) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    (pathStart (markProj π (Mark k n))
      (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (ζ s, s)), s),
        euclid_foldPoint_mem hmem s⟩)).1 v = 0 ↔
      ∃ x, memberAxisPlane p (memberOverPoint σ.M s) (ζ s) x = x ∧ euclidVectorL (k + (n + 1))
        (slopeLift ax (deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (ζ s)) *ᵥ x) = v := by
  obtain ⟨M, dom, φ, F, sh, hM, h, hx⟩ := hc.exists_chart hn (hmem s)
  have hE := h.injective_axisRead hn hx
  have hP := h.orthogonal_toSubmodule hM hx
    (congrArg (fun y ↦ euclid 0 _ ((0 : Fin 0 → ℝ), y)) (h.foldPoint_single hn hc hM hx).2.1)
    (σ.toSubmodule_label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ),
      foldPoint σ.toPBordSimplex (ζ s, s)), s), euclid_foldPoint_mem hmem s⟩)
  have hV : ∀ u, fderiv ℝ (fun y ↦ φ (y, s.1)) (Pi.single p (ζ s)) u =
      slopeLift ax (deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (ζ s)) *ᵥ
        axisRead p φ (ζ s) s.1 u := fun u ↦ by
    rw [← h.sheetVelocity_eq_fderiv hx, (h.sheetVelocity_eq_slopeLift hax hn hx u).2,
      ← iteratedDeriv_one, ← iteratedDeriv_one, h.iteratedDeriv_foldValue hn hc hM hx 1]
  rw [← mem_orthogonal_toSubmodule_iff, hP, h.memberAxisPlane_eq hn hc hM hx]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, (velocityPlane_eq_self_iff hE _).2 ⟨u, rfl⟩,
      (congrArg (euclidVectorL (k + (n + 1))) (hV u)).symm⟩
  · rintro ⟨x, hxp, rfl⟩
    obtain ⟨u, rfl⟩ := (velocityPlane_eq_self_iff hE x).1 hxp
    exact ⟨u, congrArg (euclidVectorL (k + (n + 1))) (hV u)⟩

end Source

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {i : ℕ}
  {J : ∀ i, IntSimplex (K' i) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}

/-- **Frames at the centres of the fold start at the end of the contraction**: where the centres
are inflections of the values along the fold, the profiles are these values over the span and the
centres, planes and forms are those of the members. -/
theorem isAlongEnd_timedHeight_fold (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (F : StraightFrame k n i l)
    (hζ : ∀ s : ExtSimplex l, IsFoldInflection σ s (ζ s.1))
    (hprof : ∀ s : ExtSimplex l,
      ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        X ∈ foldSet σ s ∧ F.profile (X, s.1) = foldValue σ (X, s))
    (hcentre : ∀ s : ExtSimplex l,
      F.centre s.1 = horizontal k n (foldPoint σ (ζ s.1, s)))
    (hplane : ∀ (s : ExtSimplex l) y,
      F.plane s.1 y = memberAxisPlane p (memberOverPoint σ.M s) (ζ s.1) y)
    (hform : ∀ (s : ExtSimplex l) u, F.plane s.1 u = u →
      F.read s.1 u ⬝ᵥ F.form s.1 *ᵥ F.read s.1 u =
        u ⬝ᵥ memberAxisForm p (memberOverPoint σ.M s) (ζ s.1) *ᵥ u) :
    IsAlongEnd p σ ζ F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J := by
  have hk : k + n - 1 < k + n := Nat.sub_lt (by omega) one_pos
  obtain rfl : ax = (⟨k + n - 1, hk⟩ : Fin (k + n)) := Fin.ext (by simp; omega)
  refine isAlongEnd_timedHeight hn F fun s ↦ ?_
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  obtain ⟨hmem, hsec⟩ := hζ s
  have hX : (Pi.single p (ζ s.1), pointParam) ∈ D := (mem_foldSet_iff hn g).1 hmem
  obtain ⟨hpt, hpl, hfm⟩ := g.memberAxis_eq hn hc hX
  set E := axisRead p ψ (ζ s.1) pointParam
  have hE : Injective E := g.injective_axisRead hn hX
  have hread : ∀ v, fderiv ℝ (fun x ↦ horizontal k n (ψ (x, pointParam)))
      (Pi.single p (ζ s.1)) v = E v :=
    fun v ↦ DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _
      ((g.contDiffAt_slice hX).differentiableAt (by simp)).hasFDerivAt).fderiv v
  have hP : ∀ y, F.plane s.1 y = y ↔ ∃ v, E v = y := fun y ↦ by
    rw [hplane, hpl]
    exact velocityPlane_eq_self_iff hE y
  refine ⟨D, ψ, G, sg, g, fun X hX' ↦ ?_, hX, ?_, fun y ↦ by simp only [hP, hread],
    fun v ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hprof s X hX'
    exact ⟨(mem_foldSet_iff hn g).1 h₁, h₂.trans (foldValue_eq hn g h₁)⟩
  · rw [hcentre, hpt]
    rfl
  · set f := fun x : Fin (n + 1) → ℝ ↦ G (x, pointParam) with hf
    have hG : ContDiff ℝ 2 f := (g.contDiff_height.comp
      (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
    have hzero : deriv (deriv (axisRestriction f p)) (ζ s.1) = 0 := by
      have hev : (fun Y ↦ foldValue σ (Y, s)) =ᶠ[𝓝 (ζ s.1)] axisRestriction f p := by
        filter_upwards [((hc.isOpen_foldSet hn).preimage
          (Continuous.prodMk_left s)).eventually_mem
          (show ζ s.1 ∈ (fun Z ↦ (Z, s)) ⁻¹' {z | z.1 ∈ foldSet σ z.2} from hmem)] with Z hZ
        exact foldValue_eq hn g hZ
      rw [hev.iteratedDeriv_eq 2] at hsec
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at hsec
    rw [hread, hform s _ ((hP _).2 ⟨v, rfl⟩), hfm, dotProduct_velocityForm_mulVec,
      leftInverse_apply hE, (g.isAxisFunction pointParam).hessian_eq hG (ζ s.1) v v, hzero,
      mul_zero, add_zero, show Function.update v p 0 = axisCross p v from funext fun r ↦ by
        rw [axisCross_apply, Function.update_apply]]
    simp only [axisForm, _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
    ring

end TangleGeneral.Higher
