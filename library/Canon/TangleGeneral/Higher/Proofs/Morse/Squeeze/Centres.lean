import Canon.TangleGeneral.Higher.Proofs.Morse.ChartLemmas
import Canon.TangleGeneral.Higher.Proofs.Slots.Reading
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Cut

/-!
# The new families of the step of Morse points are centred

Horizontal points lie in the box between the centres of the outer intervals, so a member with an
aligned Morse patch there has one at most, and at it the Hessian of the height is nondegenerate.
So in a new family of the step of Morse points the centres move smoothly and no other point is
horizontal.

## Main definitions

* `TangleGeneral.Higher.morseStepFamily h₀ hle j z`, `morseCentre h₀ hle j z`: a new family
  and its centres.

## Main results

* `TangleGeneral.Higher.exists_horizontalSection_of_patch`: horizontal points persist.
* `TangleGeneral.Higher.isCentredFamily_morseCentre`: the new families are centred.
-/

open CategoryTheory Simplicial Opposite Set Filter Metric Canon.Bordism HigherBord HigherTangle
open CobordismGeneral.Generation (morseForms injective_of_mem_morseForms)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open TangleGeneral.Generation (newPart)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ}

section Patch

variable {K : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  {s : ExtSimplex l} {B : Set (Fin (k + (n + 1)) → ℝ)}
  (hpatch : HasMorsePatchOn j (timesSlice σ.M s) B)

include hpatch in
/-- Two horizontal points of a member in the set of a patch are equal. -/
theorem eq_of_horizontal_of_patch (hj : j ≤ n + 1) {y y' : Fin (k + (n + 1)) → ℝ}
    (hy : y ∈ timesSlice σ.M s ∩ B) (hy' : y' ∈ timesSlice σ.M s ∩ B)
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0)
    (hh' : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y', s), v.2 (Fin.last (k + n)) = 0) :
    y' = y := by
  obtain ⟨W, dom, φ, F, -, hTW, hc⟩ := hpatch
  obtain ⟨p, hp, rfl⟩ := (hc.mem_iff y () trivial).1 ⟨hy.1, hTW hy⟩
  obtain ⟨p', hp', rfl⟩ := (hc.mem_iff y' () trivial).1 ⟨hy'.1, hTW hy'⟩
  rw [hc.eq_of_horizontal σ (s := s) (q := (p, ())) (fun y hy ↦ hy.1) hj hp hp' hh hh']

include hpatch in
/-- **Horizontal points in a patch persist** as smooth sections over the parameter. -/
theorem exists_horizontalSection_of_patch {y : Fin (k + (n + 1)) → ℝ}
    (hy : y ∈ timesSlice σ.M s ∩ B)
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0) :
    ∃ (ρ : ℝ) (p : (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)),
      0 < ρ ∧ ContDiffOn ℝ ∞ p (ball s.1 ρ) ∧ ∀ t : ExtSimplex l, t.1 ∈ ball s.1 ρ →
        ((p t.1).1, (p t.1).2, t) ∈ σ.M ∧
          ∀ v ∈ verticalSpace σ.M ((p t.1).1, (p t.1).2, t), v.2 (Fin.last (k + n)) = 0 := by
  obtain ⟨W, dom, φ, F, -, hTW, hc⟩ := hpatch
  obtain ⟨p₀, hp₀, rfl⟩ := (hc.mem_iff y () trivial).1 ⟨hy.1, hTW hy⟩
  let dom₀ : Set (Fin (n + 1) → ℝ) := {p | (p, ()) ∈ dom}
  have hdom₀ : IsOpen dom₀ := hc.isOpen.preimage (Continuous.prodMk_left ())
  let φ₀ : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun p ↦ φ (p, ())
  let F₀ : (Fin (n + 1) → ℝ) → ℝ := fun p ↦ F (p, ())
  have hφ₀ : ∀ p ∈ dom₀, ContDiffAt ℝ ∞ φ₀ p := fun p hp ↦ hc.smooth.1 (p, ()) hp
  have hF₀ : ContDiff ℝ ∞ F₀ := contDiff_iff_contDiffAt.2 fun p ↦ hc.smooth_height.1 (p, ()) trivial
  have hmem : ∀ p ∈ dom₀, ((0 : Fin 0 → ℝ), φ₀ p, s) ∈ σ.M := fun p hp ↦
    ((hc.mem_iff (φ₀ p) () trivial).2 ⟨p, hp, rfl⟩).1
  -- a projection which undoes the differential of the parametrisation
  obtain ⟨Lq, hLq⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ φ₀ p₀).toLinearMap
    (LinearMap.ker_eq_bot.2 (hc.injective_fibreDeriv (p₀, ()) hp₀))
  let q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    (LinearMap.toContinuousLinearMap Lq).comp (ContinuousLinearMap.snd ℝ _ _)
  let x : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), φ₀ p₀, s)
  have hrange := hc.verticalCoords_eq_range σ (s := s) (q := (p₀, ())) (fun y hy ↦ hy.1) hp₀
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨w, hw⟩ : v.1.2 ∈ LinearMap.range (fderiv ℝ φ₀ p₀).toLinearMap :=
        hrange ▸ Submodule.mem_map_of_mem v.2
      have hw0 : w = 0 := (DFunLike.congr_fun hLq w).symm.trans
        ((congrArg Lq hw).trans hv)
      refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)
      rw [← hw, hw0, map_zero]
      rfl
    · obtain ⟨v, hv, hvw⟩ : fderiv ℝ φ₀ p₀ w ∈ verticalCoords σ.M x :=
        hrange ▸ LinearMap.mem_range_self _ w
      exact ⟨⟨v, hv⟩, (congrArg Lq hvw).trans (DFunLike.congr_fun hLq w)⟩
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ (hmem p₀ hp₀) q hq
  set a₀ : Fin (n + 1) → ℝ := q ((0 : Fin 0 → ℝ), φ₀ p₀) with ha₀
  have hb₀ : (a₀, s.1) ∈ ball (a₀, s.1) ε := mem_ball_self hg.pos
  have hh₀ : chartSlope g (Fin.last (k + n)) (a₀, s.1) = 0 := by
    refine (hg.horizontal_iff (Module.finrank_fin_fun ℝ) hb₀ _).1 ?_
    have e : g (a₀, s.1) = ((0 : Fin 0 → ℝ), φ₀ p₀) := hg.apply_centre
    rw [e]
    exact hh
  -- the height in the values of the projection and in the coordinates
  let A : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun p ↦ q ((0 : Fin 0 → ℝ), φ₀ p)
  let h : (Fin (n + 1) → ℝ) → ℝ := fun a ↦ (g (a, s.1)).2 (Fin.last (k + n))
  have hA : ∀ p ∈ dom₀, ContDiffAt ℝ ∞ A p := fun p hp ↦
    (LinearMap.toContinuousLinearMap Lq).contDiff.contDiffAt.comp p (hφ₀ p hp)
  have hA₀ : fderiv ℝ A p₀ = ContinuousLinearMap.id ℝ _ := by
    refine (((LinearMap.toContinuousLinearMap Lq).hasFDerivAt.comp p₀
      ((hφ₀ p₀ hp₀).differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_).fderiv
    exact ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hLq w
  have hball : ∀ᶠ a in 𝓝 a₀, (a, s.1) ∈ ball (a₀, s.1) ε :=
    (isOpen_ball.preimage (Continuous.prodMk_left s.1)).mem_nhds hb₀
  have hslope : (fun a ↦ chartSlope g (Fin.last (k + n)) (a, s.1)) =ᶠ[𝓝 a₀] fderiv ℝ h :=
    hball.mono fun a ha ↦ chartSlope_eq_fderiv (hg.differentiableAt ha) _
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) a₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hslope.symm
    have hd : DifferentiableAt ℝ (chartSlope g (Fin.last (k + n))) (a₀, s.1) :=
      ((hg.contDiffOn_chartSlope _).contDiffAt (isOpen_ball.mem_nhds hb₀)).differentiableAt
        (by simp)
    exact hd.comp (f := fun a ↦ (a, s.1)) a₀
      (differentiableAt_id.prodMk (differentiableAt_const s.1))
  have hFA : ∀ᶠ p in 𝓝 p₀, fderiv ℝ F₀ p = (fderiv ℝ h (A p)).comp (fderiv ℝ A p) := by
    have hev : F₀ =ᶠ[𝓝 p₀] h ∘ A := by
      have hd : ContinuousAt (fun y : Fin (k + (n + 1)) → ℝ ↦ ((0 : Fin 0 → ℝ), y)) (φ₀ p₀) :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hdom₀.mem_nhds hp₀, (hA p₀ hp₀).continuousAt.eventually hball,
        (hd.comp (hφ₀ p₀ hp₀).continuousAt).preimage_mem_nhds
          (ball_mem_nhds _ (hg.pos.trans_le hg.le))] with p hp ha hd
      have e := (hg.mem_iff ((0 : Fin 0 → ℝ), φ₀ p, s) ha hd).1 (hmem p hp)
      exact (hc.last_eq (p, ()) hp).symm.trans (congrArg (fun z ↦ z.2 (Fin.last (k + n))) e)
    filter_upwards [hev.eventuallyEq_nhds, hdom₀.mem_nhds hp₀,
      (hA p₀ hp₀).continuousAt.eventually hball] with p hp hpd ha
    rw [hp.fderiv_eq]
    refine fderiv_comp p ?_ ((hA p hpd).differentiableAt (by simp))
    exact differentiableAt_pi.1 (((hg.differentiableAt ha).comp (A p)
      (differentiableAt_id.prodMk (differentiableAt_const _))).snd) _
  have hd2 : DifferentiableAt ℝ (fderiv ℝ A) p₀ :=
    ((hA p₀ hp₀).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hAd : HasFDerivAt A (fderiv ℝ A p₀) p₀ :=
    ((hA p₀ hp₀).differentiableAt (by simp)).hasFDerivAt
  have hhess : fderiv ℝ (fderiv ℝ F₀) p₀ = fderiv ℝ (fderiv ℝ h) a₀ := by
    have hd : HasFDerivAt (fun p ↦ fderiv ℝ h (A p)) _ p₀ := hdh.hasFDerivAt.comp p₀ hAd
    rw [(EventuallyEq.fderiv_eq hFA), (hd.clm_comp hd2.hasFDerivAt).fderiv, hA₀]
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have h0 : fderiv ℝ h a₀ = 0 := hslope.self_of_nhds.symm.trans hh₀
    simp [show A p₀ = a₀ from rfl, h0]
  obtain ⟨-, ρ, p, -, hρ, hp, -, hsec, -⟩ :=
    hg.exists_horizontalSection (Module.finrank_fin_fun ℝ) hh₀ fun w w' e ↦ by
    have hD : ∀ w, fderiv ℝ (chartSlope g (Fin.last (k + n))) (a₀, s.1) (w, 0) =
        fderiv ℝ (fderiv ℝ h) a₀ w := fun w ↦ by
      rw [← hslope.fderiv_eq]
      have hd : HasFDerivAt (chartSlope g (Fin.last (k + n)))
          (fderiv ℝ (chartSlope g (Fin.last (k + n))) (a₀, s.1)) (a₀, s.1) :=
        (((hg.contDiffOn_chartSlope _).contDiffAt
          (isOpen_ball.mem_nhds hb₀)).differentiableAt (by simp)).hasFDerivAt
      exact (DFunLike.congr_fun ((hd.comp (f := fun a ↦ (a, s.1)) a₀
        (hasFDerivAt_prodMk_left a₀ s.1)).fderiv) w).symm
    refine injective_of_mem_morseForms (hc.mem_morseForms (p₀, ())) (fun v w ↦
      (hF₀.contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)) v w)
      (?_ : fderiv ℝ (fderiv ℝ F₀) p₀ w = _)
    rw [show fibreDeriv (fibreDeriv F) (p₀, ()) = fderiv ℝ (fderiv ℝ F₀) p₀ from rfl, hhess,
      ← hD, ← hD]
    exact e
  exact ⟨ρ, p, hρ, hp, hsec⟩

end Patch

variable {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} (h₀ : IsGoodOffHorizontal π G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (j : ℕ)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
  (z : (newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
    SSet.{0}).obj m)

/-- A new family of the step as labelled tangles. -/
def morseStepFamily : LabelledSimplex (r := 0) (pathStart (markProj π V))
    (fun i ↦ (J.unop i).len) m.unop.len :=
  z.1

/-- Its centres. -/
def morseCentre : ExtSimplex m.unop.len → Fin (k + (n + 1)) → ℝ :=
  (isCentredStep_morseChartSub (π := π) h₀ hle j).centre z

/-- Its members have patches on the centred boxes. -/
theorem hasMorseCharts_morseFamily : HasMorseCharts (π := π) j (K := J) (L := m) z.1 :=
  ((z.2.1 : _ ∧ _).2.resolve_left z.2.2).2

/-- **The new families are centred.** -/
theorem isCentredFamily_morseCentre (hj : j ≤ n + 1) :
    IsCentredFamily (d := k + n) (morseStepFamily h₀ hle j z).toPBordSimplex
      (morseCentre h₀ hle j z) := by
  have hp : ∀ s, (newMarking π G₀).IsPoint z.1 (morseCentre h₀ hle j z s) s :=
    (isCentredStep_morseChartSub (π := π) h₀ hle j).isPoint_centre z
  have hin : ∀ (s : ExtSimplex m.unop.len) (y : Fin (k + (n + 1)) → ℝ),
      ((0 : Fin 0 → ℝ), y, s) ∈ (morseStepFamily h₀ hle j z).M →
      (∀ v ∈ verticalSpace (morseStepFamily h₀ hle j z).M ((0 : Fin 0 → ℝ), y, s),
        v.2 (Fin.last (k + n)) = 0) → y ∈ centredBox
          (fun i a ↦ ((morseStepFamily h₀ hle j z).I i).a a s)
          fun i a ↦ ((morseStepFamily h₀ hle j z).I i).b a s := fun s y hy hh ↦
    mem_centredBox_of_horizontal (d := k + n) (morseStepFamily h₀ hle j z).toPBordSimplex hy hh
  have hone : ∀ x ∈ (morseStepFamily h₀ hle j z).M,
      (∀ v ∈ verticalSpace (morseStepFamily h₀ hle j z).M x, v.2 (Fin.last (k + n)) = 0) →
        x.2.1 = morseCentre h₀ hle j z x.2.2 := fun x hx hh ↦ by
    obtain ⟨x₀, y, s⟩ := x
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    exact eq_of_horizontal_of_patch _ (hasMorseCharts_morseFamily h₀ hle j z s) hj
      ⟨(hp s).1.1, hin s _ (hp s).1.1 (hp s).1.2⟩ ⟨hx, hin s _ hx hh⟩ (hp s).1.2 hh
  refine ⟨fun i ↦ isSmooth_horizontalCentre (morseStepFamily h₀ hle j z).toPBordSimplex _ hone
    (fun s ↦ ?_) i, fun s ↦ (hp s).1.1, fun s ↦ (hp s).1.2, hone⟩
  exact exists_horizontalSection_of_patch _ (hasMorseCharts_morseFamily h₀ hle j z s)
    ⟨(hp s).1.1, hin s _ (hp s).1.1 (hp s).1.2⟩ (hp s).1.2

end TangleGeneral.Higher
