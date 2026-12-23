import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStar

/-!
# The sheets and profiles of straight moves of births

At every time of a straight move and at each parameter the coordinates of the frame make the
member a sheet over the moved axis, its height the profile of the time along this axis, and these
profiles are star folds when those at both ends are straight folds over the same times with their
critical values in a common gap.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_memberSheet`: **the sheets of the members.**
* `TangleGeneral.Higher.IsStraightFrame.isStarFold_profileAt`: **the profiles are star folds.**
-/

open Matrix Set HigherBord
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStraightFold IsStarFold spanFold)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open Canon.Bordism
open CobordismLow (MovingGrid)
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
  (hn : 0 < n) {s : ExtSimplex l}
  (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
    ∀ u, (R s.1 a₀ *ᵥ u) a = F.lift s.1 u r)
  {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
include h hp hn hR hax

/-- **The member at a time is a sheet over the moved axis**, with the profile of the time along
it. -/
theorem exists_memberSheet (w : Fin (l + 1) → ℝ) (m : ℕ) :
    let τ := StraightFrame.moveTime w s.1
    let v := straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)
    ∃ (c₀ e : Fin (k + n) → ℝ) (T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
      (G : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ)
      (σ : ℝ × (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ),
      e = ((R s.1 a₀ *ᵥ v) (Fin.last i))⁻¹ • F.lift s.1 v ∧
      c₀ = F.centre s.1 - F.centre s.1 ax • e ∧ T (Pi.single p 1) = e ∧
      IsAxisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) G σ ∧
      F.plane s.1 (c₀ - F.centre s.1) = c₀ - F.centre s.1 ∧
      (∀ y, F.plane s.1 y = y ↔ ∃ x, T x = y) ∧
      (∀ x u, F.timedHeight ax w (c₀ + T x, s.1) = axisQuadratic p G (x, u)) ∧
      ∀ u, axisRestriction (fun x ↦ axisQuadratic p G (x, u)) p = fun X ↦ F.profileAt τ X s.1 := by
  intro τ v
  obtain ⟨hv, hH, hS⟩ := h.straightPath_mem τ s.1
  obtain ⟨x₀, hμ⟩ := h.exists_isInflectedProfile τ s.1
  have hμs : ContDiff ℝ ∞ fun X ↦ F.profileAt τ X s.1 :=
    (contDiff_const.mul (h.contDiff_profile.comp (contDiff_id.prodMk contDiff_const))).add
      (contDiff_const.mul (h.contDiff_model.comp (contDiff_id.prodMk contDiff_const)))
  have hread : Function.Injective (F.read s.1) :=
    Function.LeftInverse.injective (h.lift_read s.1)
  let V := (LinearMap.range (F.plane s.1).toLinearMap).map (F.read s.1).toLinearMap
  have hV : Module.finrank ℝ V = n + 1 := by
    rw [← h.isPlaneField.finrank_range s]
    exact ((Submodule.equivMapOfInjective _ hread _).symm).finrank_eq
  have hP : ∀ y, F.plane s.1 y = y ↔ ∃ u ∈ V, F.lift s.1 u = y := fun y ↦ by
    refine ⟨fun hy ↦ ⟨F.read s.1 y, Submodule.mem_map_of_mem ⟨y, hy⟩, h.lift_read _ y⟩, ?_⟩
    rintro ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, h.lift_read]
    exact h.isPlaneField.idem s z
  have hA : ∀ u ∈ V, F.lift s.1 u = 0 → u = 0 := fun u _ hu ↦ by
    rw [← h.read_lift s.1 u, hu, map_zero]
  have hBV : ∀ c, (F.rows s.1)ᵀ *ᵥ c ∈ V := fun c ↦
    ⟨_, ⟨_, h.span_mem s c⟩, h.read_lift _ _⟩
  obtain ⟨T, e, σ, he, hTp, hsheet, hc₀, hT, hh⟩ := exists_straightSheet_planeGraph (m := m)
    (c := F.centre) (P := F.plane) (h := F.timedHeight ax w) (s := s) (p := p) (ax := ax)
    (μ := fun X ↦ F.profileAt τ X s.1) (H := F.formAt τ s.1) hn hp (F.lift s.1) hR hH (hS a₀)
    (h.isUnit_det _) (hv a₀) hV hA hBV hP hμ hμs hax fun u _ ↦ by
      simp only [StraightFrame.timedHeight, add_sub_cancel_left, h.read_lift]
      rfl
  refine ⟨_, F.lift s.1 e, (F.lift s.1).comp T, _, σ, by rw [he, map_smul], rfl, hTp, hsheet, hc₀,
    hT, hh, fun u ↦ ?_⟩
  rw [axisRestriction_axisQuadratic]
  funext X
  have hker : F.formAt τ s.1 *ᵥ e = 0 := by rw [he, mulVec_smul, hH.kernel, smul_zero]
  have hT₁ : T (Pi.single p 1) = e :=
    Function.LeftInverse.injective (h.read_lift s.1) hTp
  have hre : R s.1 a₀ (Fin.last i) ⬝ᵥ e = 1 := by
    show (R s.1 a₀ *ᵥ e) (Fin.last i) = 1
    rw [he, mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (hv a₀).2.1.ne']
  simp [axisRestriction, straightSheetHeight, straightHeight,
    CobordismGeneral.single_eq_smul p X, map_smul, hT₁, mulVec_smul, hker, hre]

omit hp hn hR hax in
/-- The profiles of a time, smooth along the fibres. -/
theorem isSmoothAlongFibres_profileAt (w : Fin (l + 1) → ℝ) :
    IsSmoothAlongFibres (fun z : ℝ × ExtSimplex l ↦
      (1 - pieceClock 2 (StraightFrame.moveTime w z.2.1)) * F.profile (z.1, z.2.1) +
        pieceClock 2 (StraightFrame.moveTime w z.2.1) * F.model (z.1, z.2.1)) univ := by
  have hτ : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦
      pieceClock 2 (StraightFrame.moveTime w q.2) :=
    (contDiff_pieceClock 2).comp ((contDiff_const.sub (contDiff_acrossScale w)).comp contDiff_snd)
  exact IsSmoothAlongFibres.of_contDiff_param
    (g := fun q : ℝ × (Fin (l + 1) → ℝ) ↦ (1 - pieceClock 2 (StraightFrame.moveTime w q.2)) *
      F.profile q + pieceClock 2 (StraightFrame.moveTime w q.2) * F.model q)
    (((contDiff_const.sub hτ).mul h.contDiff_profile).add (hτ.mul h.contDiff_model))
    continuous_subtype_val univ

omit hp hn hR hax in
/-- **The profiles of a time are star folds** when the profiles at both ends are straight folds
between the same first times with critical values in a common gap of the intervals of the last
time. -/
theorem isStarFold_profileAt {kk : Fin 2 → ℕ} (I : MovingGrid (ExtSimplex l) kk)
    (w : Fin (l + 1) → ℝ) {t t' : C(ExtSimplex l, ℝ)} {g₁ g₂ : ExtSimplex l → ℝ}
    (hμ : IsStraightFold I (fun z ↦ F.profile (z.1, z.2.1)) t t')
    (hν : IsStraightFold I (fun z ↦ F.model (z.1, z.2.1)) t t')
    (hgap : ∀ s j, I.hi 1 j s ≤ g₁ s ∨ g₂ s ≤ I.lo 1 j s)
    (hwin : ∀ s, I.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ I.hi 1 (Fin.last _) s)
    (hv : ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
      F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    (hv' : ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
      F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s)) :
    IsStarFold I (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1)
      (spanFold I fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) := by
  choose x₀ hx₁ hx₂ hsign using h.inflected
  exact isStarFold_blend (μ := fun z : ℝ × ExtSimplex l ↦ F.profile (z.1, z.2.1))
    (ν := fun z : ℝ × ExtSimplex l ↦ F.model (z.1, z.2.1))
    (ρ := fun u : ExtSimplex l ↦ pieceClock 2 (StraightFrame.moveTime w u.1))
    (x₀ := fun u : ExtSimplex l ↦ x₀ u.1) (g₁ := g₁) (g₂ := g₂) hμ hν
    (fun _ ↦ pieceClock_mem 2 _) (h.isSmoothAlongFibres_profileAt w)
    (fun u ↦ hx₁ u.1) (fun u ↦ hx₂ u.1) (fun u ↦ hsign u.1) hgap hwin hv hv'

end TangleGeneral.Higher.IsStraightFrame
