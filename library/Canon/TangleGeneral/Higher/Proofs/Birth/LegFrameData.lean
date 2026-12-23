import Canon.TangleGeneral.Higher.Proofs.Birth.AlongShrunk
import Canon.TangleGeneral.Higher.Proofs.Birth.FrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.LegProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.LegStraightMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkShrink

/-!
# The frame data of a shrunk new leg

Where the axis of one member is that of another magnified across it and both have an inflection at a
point, they have one plane there and the form of the first is the magnified one.  So a shrunk family
of a new leg contracted across the axis has, at the inflection, the planes and magnified forms of
the families before, the carried marks read the lifts as the smooth marks did, and its values are
the cubic: the data at the inflections of the leg are data for the frame of its straight move.

## Main results

* `TangleGeneral.Higher.IsMagnifiedOn.memberAxis_eq`: **the plane and the form.**
* `TangleGeneral.Higher.IsShrunkAcross.foldValue_eq_legProfile`: the values are the cubic.
* `TangleGeneral.Higher.IsShrunkAcross.isInflectionData`, `isFrameData`: **the frame data.**
* `TangleGeneral.Higher.mem_boundSet_legBirthData`: the second derivatives are allowed.
-/

open CategoryTheory Opposite Set Filter Matrix HigherBord HigherTangle
open CobordismGeneral (axisRestriction single_eq_smul)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral (spanInflection)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Axis

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  {s : ExtSimplex l} {dom D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  {c X : ℝ}

/-- **Where one axis is another magnified across and both have an inflection, the planes agree and
the form is the magnified one.** -/
theorem IsMagnifiedOn.memberAxis_eq (hm : IsMagnifiedOn p (foldSet ν s) c φ F ψ G) (hn : 1 ≤ n)
    (hν : HasMemberCharts ν p) (hσ : HasMemberCharts σ p)
    (g : IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh)
    (h : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    (hX : IsFoldInflection ν s X) (hX' : IsFoldInflection σ s X) :
    memberAxisPlane p (memberOverPoint ν.M s) X = memberAxisPlane p (memberOverPoint σ.M s) X ∧
      ∀ u, u ⬝ᵥ memberAxisForm p (memberOverPoint ν.M s) X *ᵥ u =
        c * (u ⬝ᵥ memberAxisForm p (memberOverPoint σ.M s) X *ᵥ u) := by
  have hx := (mem_foldSet_iff hn g).1 hX.1
  have hx' := (mem_foldSet_iff hn h).1 hX'.1
  obtain ⟨-, hP, hF⟩ := g.memberAxis_eq hn hν hx
  obtain ⟨-, hP', hG⟩ := h.memberAxis_eq hn hσ hx'
  have hopen : IsOpen (foldSet ν s) :=
    (hν.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)
  -- the velocities along the axis agree
  have hcurve : ∀ (χ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ),
      DifferentiableAt ℝ (fun y ↦ χ (y, pointParam)) (Pi.single p X) →
        HasDerivAt (fun Y ↦ horizontal k n (χ (Pi.single p Y, pointParam)))
          (axisRead p χ X pointParam (Pi.single p 1)) X := fun χ hχ ↦
    ((horizontal k n).hasFDerivAt.comp _ hχ.hasFDerivAt).comp_hasDerivAt X
      (hasDerivAt_single p X)
  have haxis : axisRead p φ X pointParam (Pi.single p 1) =
      axisRead p ψ X pointParam (Pi.single p 1) :=
    ((hcurve φ ((g.contDiffAt_slice hx).differentiableAt (by simp))).congr_of_eventuallyEq
      (eventually_of_mem (hopen.mem_nhds hX.1) fun Y hY ↦ (hm Y hY).1.symm)).unique
        (hcurve ψ ((h.contDiffAt_slice hx').differentiableAt (by simp)))
  have hE : axisRead p φ X pointParam = axisRead p ψ X pointParam :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [← CobordismGeneral.update_add_single p v, map_add, map_add, map_smul, map_smul, haxis]
      exact congrArg (· + _) ((hm X hX.1).2 _ (by simp)).1
  -- the second derivatives along the axis vanish
  have hzero : deriv (deriv (axisRestriction (fun y ↦ F (y, pointParam)) p)) X = 0 ∧
      deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) X = 0 := by
    constructor
    · have := hX.2
      rw [(foldValue_eventuallyEq g hX.1 hn).iteratedDeriv_eq 2, iteratedDeriv_succ,
        iteratedDeriv_one] at this
      exact this
    · have := hX'.2
      rw [(foldValue_eventuallyEq h hX'.1 hn).iteratedDeriv_eq 2, iteratedDeriv_succ,
        iteratedDeriv_one] at this
      exact this
  refine ⟨by rw [hP, hP', hE], fun u ↦ ?_⟩
  rw [hF, hG, hE, dotProduct_velocityForm_mulVec, dotProduct_velocityForm_mulVec]
  set v := leftInverse (axisRead p ψ X pointParam) u
  rw [(g.isAxisFunction pointParam).hessian_eq ((g.contDiff_height.comp
      (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)) X v v,
    (h.isAxisFunction pointParam).hessian_eq ((h.contDiff_height.comp
      (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)) X v v,
    hzero.1, hzero.2, mul_zero, add_zero, add_zero]
  exact ((hm X hX.1).2 _ (by simp)).2 _ (by simp)

end Axis

section Leg

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d}
  {hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z)))}
  {hn : 0 < n}
  {hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p}
  {hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0}
  {flat : SmoothMargins (Z : SSet) ℝ}
  {hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ}}
  {α : TwistAction k (n + 1) (Mark k n)}
  {L : SimplexCategoryᵒᵖ} {z : (Z : SSet).obj L}
  {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len}
  {ν : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len}
  {J₀ : ∀ i, IntSimplex (d.unop i).len L.unop.len} {T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (h : IsShrunkAcross r hfold hn hcharts hdown flat hflat α z τ ν.toPBordSimplex J₀ T)
  (hcν : HasMemberCharts ν.toPBordSimplex p)
include h hcν

/-- **The values along the fold are the cubic.** -/
theorem IsShrunkAcross.foldValue_eq_legProfile {s : ExtSimplex L.unop.len} {Y : ℝ}
    (hY : Y ∈ foldSet ν.toPBordSimplex s) :
    (fun W ↦ foldValue ν.toPBordSimplex (W, s)) =ᶠ[𝓝 Y]
      fun W ↦ legProfile r hfold hn hcharts hdown z (W, s.1) := by
  obtain ⟨dom, φ, F, sh, -, -, -, -, g, -, -, hF⟩ := h.exists_chart s
  refine (foldValue_eventuallyEq g hY hn).trans (eventually_of_mem
    (((hcν.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)).mem_nhds hY) fun W hW ↦ ?_)
  exact (hF W hW).trans
    (congrFun (shiftedProfile_legShift r hfold hn hcharts hdown z flat hflat s) W)

variable (hζ : ∀ s, (legInflection r hfold hn hcharts hdown).value z s ∈
  foldSet ν.toPBordSimplex s)
include hζ

/-- **The inflection of the leg is that of the family.** -/
theorem IsShrunkAcross.isFoldInflection_legInflection (s : ExtSimplex L.unop.len) :
    IsFoldInflection ν.toPBordSimplex s ((legInflection r hfold hn hcharts hdown).value z s) := by
  refine ⟨hζ s, ((h.foldValue_eq_legProfile hcν (hζ s)).iteratedDeriv_eq 2).trans ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show (legInflection r hfold hn hcharts hdown).value z s =
      spanInflection (profileFunction (reachedProfile r hfold z)) s.1 from
        (inflection_spec r hfold hn hcharts hdown z s).1]
  exact (isInflectedProfile_legProfile r hfold hn hcharts hdown z s.1).1.inflection

variable {ι : Type} [Fintype ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers (reachedFamily r z) s) dom φ F)
  {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)

include hax in
/-- **The data at the inflections of the leg are data at those of the shrunk family**, with the
carried marks, the cubic and the magnification. -/
theorem IsShrunkAcross.isInflectionData :
    IsInflectionData ax p ν (legMark r hfold hn hcharts hdown hform flat hflat z)
      (legBirthData r hfold hn hcharts hdown hform z) (legProfile r hfold hn hcharts hdown z)
      fun s ↦ 1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1 := by
  obtain ⟨hΛ, hpos⟩ := legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z
  have hinf := h.isFoldInflection_legInflection hcν hζ
  have hfi : ∀ s, foldInflection ν.toPBordSimplex s =
      (legInflection r hfold hn hcharts hdown).value z s := fun s ↦
    hcν.foldInflection_eq hn (hinf s)
  have hinf₀ : ∀ s, IsFoldInflection (reachedFamily r z).toPBordSimplex s
      ((legInflection r hfold hn hcharts hdown).value z s) := fun s ↦ by
    obtain ⟨e, -, hi⟩ := inflection_spec r hfold hn hcharts hdown z s
    exact (e ▸ hi : IsFoldInflection _ s (foldInflection _ s))
  have haxes : ∀ s, memberAxisPlane p (memberOverPoint ν.M s) (foldInflection ν.toPBordSimplex s) =
      memberAxisPlane p (memberOverPoint (reachedFamily r z).M s)
        (foldInflection (reachedFamily r z).toPBordSimplex s) ∧
      ∀ u, u ⬝ᵥ memberAxisForm p (memberOverPoint ν.M s)
          (foldInflection ν.toPBordSimplex s) *ᵥ u =
        (1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1) *
          (u ⬝ᵥ memberAxisForm p (memberOverPoint (reachedFamily r z).M s)
            (foldInflection (reachedFamily r z).toPBordSimplex s) *ᵥ u) := fun s ↦ by
    obtain ⟨dom, φ, F, sh, D, ψ, G, sg, g₁, g₀, hm, -⟩ := h.exists_chart s
    rw [hfi]
    exact hm.memberAxis_eq hn hcν (hcharts z) g₁ g₀ (hinf s) (hinf₀ s)
  -- the shear of the flattening takes the lifts along the old slope to those along the new one
  have hshear : ∀ (s : ExtSimplex L.unop.len) (u : Fin (k + n) → ℝ),
      flattenShear (legMagnification r hfold hn hcharts hdown flat hflat z s.1)
          (legSlope r hfold hn hcharts hdown flat hflat z s) *ᵥ
        (slopeLift ax (legBirthData r hfold hn hcharts hdown hform z s).slope *ᵥ u) =
      slopeLift ax (deriv (fun Y ↦ foldValue ν.toPBordSimplex (Y, s))
        (foldInflection ν.toPBordSimplex s)) *ᵥ u := fun s u ↦ by
    have e₀ := (FoldStar.foldValue_eventuallyEq (hfold z).some hn (hcharts z)
      (hinf₀ s).1).deriv_eq
    have e₁ := (h.foldValue_eq_legProfile hcν (hζ s)).deriv_eq
    have e₂ := congrArg (fun f ↦ deriv f ((legInflection r hfold hn hcharts hdown).value z s))
      (shiftedProfile_legShift r hfold hn hcharts hdown z flat hflat s)
    have e := ((isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z).slope_eq
      (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s
      ((legInflection r hfold hn hcharts hdown).value z s)).trans (e₂.trans e₁.symm)
    rw [← e₀] at e
    rw [hfi, flattenShear_mulVec, slopeLift_mulVec, slopeLift_mulVec,
      show axisDir k n = ax.castSucc from Fin.ext (by simp [axisDir]; omega), ← e]
    funext a
    induction a using Fin.lastCases with
    | last =>
      simp [horizontalIncl, lastUnit, legSlope, legBirthData, foldBirthPoint,
        (hcharts z).foldInflection_eq hn (hinf₀ s)]
      ring
    | cast a => simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last]
  have hunit : ∀ s : ExtSimplex L.unop.len, IsUnit (flattenShear (k := k) (n := n)
      (legMagnification r hfold hn hcharts hdown flat hflat z s.1)
      (legSlope r hfold hn hcharts hdown flat hflat z s)) := fun s ↦
    isUnit_flattenShear hn (by linarith [hpos s.1]) _
  have hback : ∀ (s : ExtSimplex L.unop.len) x,
      (flattenShear (legMagnification r hfold hn hcharts hdown flat hflat z s.1)
        (legSlope r hfold hn hcharts hdown flat hflat z s))⁻¹ *ᵥ
          (flattenShear (legMagnification r hfold hn hcharts hdown flat hflat z s.1)
            (legSlope r hfold hn hcharts hdown flat hflat z s) *ᵥ x) = x := fun s x ↦ by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hunit s)), one_mulVec]
  exact
    { hasMemberCharts := hcν
      exists_inflection := fun s ↦ ⟨_, hinf s⟩
      isSmoothFamily := isSmoothFamily_legBirthData r hfold hn hcharts hdown hform z
      contDiff_profile := contDiff_legProfile r hfold hn hcharts hdown z
      inflected := fun u ↦ ⟨_, isInflectedProfile_legProfile r hfold hn hcharts hdown z u⟩
      isSmooth_magnification := ⟨_, contDiff_const.add hΛ, fun _ ↦ rfl⟩
      magnification_pos := fun s ↦ by linarith [hpos s.1]
      plane_eq := fun s y ↦ by
        rw [(haxes s).1]
        simp [legBirthData, foldBirthPoint]
      form_eq := fun s u _ ↦ ((haxes s).2 u).symm
      product_eq := fun s u u' _ _ ↦ by
        intro a
        rw [← hshear s u, ← hshear s u']
        refine (weightedDot_pushMatrix (hunit s) _ _ _).trans ?_
        rw [hback, hback]
        rfl
      covector_eq := fun s c u _ ↦ by
        rw [← hshear s u]
        refine (congrArg (fun f : Fin (n + 1) → Fin (k + (n + 1)) → ℝ ↦ f c ⬝ᵥ
          (flattenShear _ _ *ᵥ _)) (if_pos (hunit s))).trans ?_
        rw [← dotProduct_mulVec, hback]
        rfl
      weight_eq := fun _ ↦ rfl }

variable {a₀ : ι} (hg : g a₀ = 1) (hi : (p : ℕ) + 1 ≤ n)

include hax hg in
/-- **They are data for the frame at the inflection.** -/
theorem IsShrunkAcross.isFrameData :
    IsFrameData ax hi g p ν (legMark r hfold hn hcharts hdown hform flat hflat z)
      (legBirthData r hfold hn hcharts hdown hform z) (legProfile r hfold hn hcharts hdown z)
      fun s ↦ 1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1 where
  toIsInflectionData := h.isInflectionData hcν hζ hform hax
  isAllowed s := (isAllowed_legBirthData r hfold hn hcharts hdown hform hg hax hi z s).1
  slope s := (isAllowed_legBirthData r hfold hn hcharts hdown hform hg hax hi z s).2

omit h hcν hζ in
/-- **Second derivatives of the straight move are allowed over the magnification**, where it has
the margins of the straight move and the values are between the outer levels. -/
theorem mem_boundSet_legBirthData
    (hle : ∀ s Λ, flat.Allows z s Λ →
      (legStraightMargins r hfold hn hcharts hdown hform hg hax hi).Allows z s Λ)
    (s : ExtSimplex L.unop.len) {t Y c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hY : (1 - t) * legProfile r hfold hn hcharts hdown z (Y, s.1) +
        t * modelProfile (legProfile r hfold hn hcharts hdown z) (Y, s.1) ∈
      Ioo (((reachedFamily r z).I (Fin.last (k + n))).a 0 s)
        (((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s))
    (hc : c ∈ uIcc 0 (deriv (deriv fun W ↦
      (1 - t) * legProfile r hfold hn hcharts hdown z (W, s.1) +
      t * modelProfile (legProfile r hfold hn hcharts hdown z) (W, s.1)) Y))
    (c₀ : (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ)
    (μ₀ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ) :
    (s, c / (1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1)) ∈
      (birthFrame ax hi (legBirthData r hfold hn hcharts hdown hform z)
        (birthSlopeAt ax hi (legBirthData r hfold hn hcharts hdown hform z) g) c₀ μ₀).boundSet ax g
          (fun s ↦ (legBirthData r hfold hn hcharts hdown hform z s).covectorRead ax hi)
          fun s ↦ (legBirthData r hfold hn hcharts hdown hform z s).mark.2.2 := by
  obtain ⟨-, -, -, hall⟩ := legMagnification_spec r hfold hn hcharts hdown flat hflat z s.1
  rw [TangleGeneral.Generation.OpenCurve.simplexPoint_val] at hall
  exact mem_boundSet_of_legStraightMargins r hfold hn hcharts hdown hform hg hax hi (hle s _ hall)
    (abs_le_legStraightBound r hfold hn hcharts hdown z s ht hY hc) c₀ μ₀

end Leg

end TangleGeneral.Higher
