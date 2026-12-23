import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.RileyArc
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.SurgeryPath

/-!
# Lifts to `SL(2, ℂ)` of the holonomies over the strip

Over the strip of the surgery parameter `v` the holonomy of the pair `ofStrip v` lifts to the
representation given by its pairing matrices.  Its entries are holomorphic in `v`, the vector
`(1, 0)` is a common eigenvector of the peripheral group, with eigenvalues `exp (u / 2)` on the
meridian and `-exp v` on the longitude, and at `v = 0` it lifts the inclusion.

## Main definitions

* `WRT.FigureEightAsymptotics.stripLift v`: the lift.

## Main results

* `WRT.FigureEightAsymptotics.toIsometryEquiv_stripLift`: it lifts the holonomy.
* `WRT.FigureEightAsymptotics.differentiableOn_stripLift`: its entries are holomorphic.
* `WRT.FigureEightAsymptotics.stripLift_cuspShift`: its values on the peripheral group.
-/

noncomputable section

open Matrix Complex Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight
open Canon.UpperHalfSpace3.FigureEight.Surgery
open scoped MatrixGroups Real

namespace WRT.FigureEightAsymptotics

variable {v : ℂ}

/-- The lift of the holonomy at the parameter `v` of the strip; trivial outside the strip. -/
def stripLift (v : ℂ) : figureEightGroup →* SL(2, ℂ) :=
  open scoped Classical in
  if hv : v ∈ strip then
    (exists_hom_groupPairing (P := (Parameters.ofStrip v).pairing) rfl
      (Parameters.cycleRelator_pairing (Parameters.isPositive_ofStrip hv).toIsRiley)).choose
  else 1

/-- The lift takes the pairings to the deformed pairings. -/
theorem stripLift_groupPairing (hv : v ∈ strip) (f : Fin 4) :
    stripLift v (groupPairing f) = (Parameters.ofStrip v).pairing f := by
  rw [stripLift, dif_pos hv]
  exact (exists_hom_groupPairing (P := (Parameters.ofStrip v).pairing) rfl
    (Parameters.cycleRelator_pairing (Parameters.isPositive_ofStrip hv).toIsRiley)).choose_spec f

/-- The lift lifts the holonomy. -/
theorem toIsometryEquiv_stripLift (hv : v ∈ strip) (γ : figureEightGroup) :
    toIsometryEquiv (stripLift v γ) = (Parameters.ofStrip v).holonomy γ := by
  refine DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense closure_groupPairing
    (f := toIsometryEquiv.comp (stripLift v)) ?_) γ
  rintro _ ⟨f, rfl⟩
  rw [MonoidHom.comp_apply, stripLift_groupPairing hv,
    Parameters.holonomy_groupPairing (Parameters.isPositive_ofStrip hv).toIsRiley]
  rfl

/-- The entries of the lift are holomorphic on the strip. -/
theorem differentiableOn_stripLift (γ : figureEightGroup) (a b : Fin 2) :
    DifferentiableOn ℂ (fun v => (stripLift v γ : Matrix (Fin 2) (Fin 2) ℂ) a b) strip := by
  have hm : DifferentiableOn ℂ (fun v => (Parameters.ofStrip v).eigen) strip := fun v hv =>
    ((differentiableAt_meridian hv).div_const 2).cexp.differentiableWithinAt
  have hs : DifferentiableOn ℂ shape strip := fun v hv =>
    (differentiableAt_shape hv).differentiableWithinAt
  have hu : DifferentiableOn ℂ (fun v => (Parameters.ofStrip v).root) strip :=
    ((differentiableOn_const _).sub (hm.pow 2)).sub hs
  have hi : DifferentiableOn ℂ (fun v => (Parameters.ofStrip v).eigen⁻¹) strip :=
    hm.inv fun v _ => Complex.exp_ne_zero _
  have hX : ∀ a b, DifferentiableOn ℂ
      (fun v => (Parameters.ofStrip v).meridianMatrix a b) strip := fun a b => by
    refine DifferentiableOn.congr (f := fun v => (!![(Parameters.ofStrip v).eigen, 1;
      0, (Parameters.ofStrip v).eigen⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) a b) ?_ fun v hv => by
        rw [(Parameters.isPositive_ofStrip hv).toIsRiley.coe_meridianMatrix]
    fin_cases a <;> fin_cases b <;> simp
    exacts [hm, hi]
  have hY : ∀ a b, DifferentiableOn ℂ
      (fun v => (Parameters.ofStrip v).secondMeridianMatrix a b) strip := fun a b => by
    refine DifferentiableOn.congr (f := fun v => (!![(Parameters.ofStrip v).eigen, 0;
      (Parameters.ofStrip v).root, (Parameters.ofStrip v).eigen⁻¹] :
        Matrix (Fin 2) (Fin 2) ℂ) a b) ?_ fun v hv => by
        rw [(Parameters.isPositive_ofStrip hv).toIsRiley.coe_secondMeridianMatrix]
    fin_cases a <;> fin_cases b <;> simp
    exacts [hm, hu, hi]
  -- the families with holomorphic entries are closed under products and inverses
  have hmul : ∀ {g g' : ℂ → SL(2, ℂ)}, (∀ a b, DifferentiableOn ℂ (fun v => g v a b) strip) →
      (∀ a b, DifferentiableOn ℂ (fun v => g' v a b) strip) →
      ∀ a b, DifferentiableOn ℂ (fun v => (g v * g' v : SL(2, ℂ)) a b) strip := fun hg hg' a b => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hg a 0).mul (hg' 0 b)).add ((hg a 1).mul (hg' 1 b))
  have hinv : ∀ {g : ℂ → SL(2, ℂ)}, (∀ a b, DifferentiableOn ℂ (fun v => g v a b) strip) →
      ∀ a b, DifferentiableOn ℂ (fun v => (g v)⁻¹ a b) strip := fun hg a b => by
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp
    exacts [hg 1 1, hg 0 1, hg 1 0, hg 0 0]
  suffices h : ∀ a b, DifferentiableOn ℂ (fun v => stripLift v γ a b) strip from h a b
  have hγ : γ ∈ Subgroup.closure (Set.range groupPairing) :=
    closure_groupPairing ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    intro a b
    refine DifferentiableOn.congr (f := fun v => (Parameters.ofStrip v).pairing f a b) ?_
      fun v hv => by rw [stripLift_groupPairing hv]
    fin_cases f <;> simp only [Parameters.pairing]
    exacts [hmul (hmul hY (hinv hX)) (hinv hY) a b, hinv hX a b, differentiableOn_const _,
      hmul hY (hinv hX) a b]
  | one => intro a b; simp
  | mul x y _ _ hx hy =>
    intro a b
    simp only [map_mul]
    exact hmul hx hy a b
  | inv x _ hx =>
    intro a b
    simp only [map_inv]
    exact hinv hx a b

/-- The meridian. -/
theorem stripLift_meridian (hv : v ∈ strip) :
    (stripLift v (toGroup (cuspShift 1 0)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![exp (meridian v / 2), 1; 0, (exp (meridian v / 2))⁻¹] := by
  have hP := (Parameters.isPositive_ofStrip hv).toIsRiley
  rw [← groupPairing_one_inv, map_inv, stripLift_groupPairing hv,
    show ((Parameters.ofStrip v).pairing 1)⁻¹ = (Parameters.ofStrip v).meridianMatrix by
      simp [Parameters.pairing], hP.coe_meridianMatrix]
  rfl

/-- The longitude fixes the line of the meridian, with eigenvalue `-exp v`. -/
theorem stripLift_longitude (hv : v ∈ strip) :
    stripLift v (toGroup (cuspShift 0 1)) 1 0 = 0 ∧
      stripLift v (toGroup (cuspShift 0 1)) 0 0 = -exp v := by
  have hP := (Parameters.isPositive_ofStrip hv).toIsRiley
  have hl : stripLift v (toGroup (cuspShift 0 1)) = (Parameters.ofStrip v).longitudeLift := by
    rw [← longitudeWord_groupPairing, map_longitudeWord, Parameters.longitudeLift]
    congr 1
    funext f
    exact stripLift_groupPairing hv f
  rw [hl]
  refine ⟨hP.longitudeLift_triangular.1, ?_⟩
  have hr := hP.root_sq
  have hm := hP.eigen_ne_zero
  rw [Parameters.coefficient] at hr
  rw [hP.longitudeLift_apply, ← shape_mul_sub_one v, ← Parameters.secondShape_ofStrip v,
    Parameters.secondShape]
  linear_combination -hr

/-- The powers of a triangular matrix. -/
theorem zpow_apply_of_triangular {g : SL(2, ℂ)} (hg : g 1 0 = 0) (n : ℤ) :
    (g ^ n) 1 0 = 0 ∧ (g ^ n) 0 0 = g 0 0 ^ n := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
    exact h
  have h0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, zpow_add_one₀ h0, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, ih.1, ih.2, hg]
    simp
  | pred k ih =>
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [_root_.zpow_sub_one, zpow_sub_one₀ h0, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, ih.1, ih.2,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hg, hd]

/-- **The peripheral group**: `(1, 0)` is an eigenvector, and the eigenvalue of the shift `(n, j)`
is `exp (n u / 2) (-exp v) ^ j`. -/
theorem stripLift_cuspShift (hv : v ∈ strip) (n j : ℤ) :
    stripLift v (toGroup (cuspShift n j)) 1 0 = 0 ∧
      stripLift v (toGroup (cuspShift n j)) 0 0 =
        exp (n * meridian v / 2) * (-exp v) ^ j := by
  have hm := stripLift_meridian hv
  obtain ⟨hl0, hl1⟩ := stripLift_longitude hv
  have hm0 : stripLift v (toGroup (cuspShift 1 0)) 1 0 = 0 := by rw [hm]; simp
  obtain ⟨a0, a1⟩ := zpow_apply_of_triangular hm0 n
  obtain ⟨b0, b1⟩ := zpow_apply_of_triangular hl0 j
  rw [toGroup_cuspShift_eq, map_mul, map_zpow, map_zpow]
  refine ⟨by simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, a0, b0], ?_⟩
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, b0, a1, b1, hl1, hm,
    ← Complex.exp_int_mul, mul_div_assoc]

end WRT.FigureEightAsymptotics

end
