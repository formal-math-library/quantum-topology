/-
Closures of the ball with one suture on `S¹ × S` for closed surfaces `S`.
-/
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Sutured.Closure
import Canon.Sutured.Models.BallProduct

/-!
# The ball with one suture in `S¹ × S`

A closed surface `S` with an embedded plane `e : ℂ → S` gives a closure of the ball with one
suture on `S¹ × S`: the ball is the product of the disc `e (D²)` and an arc, and the auxiliary
surface is the rest of `S`.  The two closed surfaces are identified by the identity of `S`, and
`R̄` is `{-1} × S`.

## Main definitions

* `Sutured.Test.ballClosure`: the closure.
-/

namespace Sutured.Test

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology Metric

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {e : ℂ → S}

variable [T2Space S] [CompactSpace S] [BoundarylessManifold (𝓡∂ 2) S]

/-- The complement in `S` of the open disc. -/
abbrev DiscComplement (e : ℂ → S) : Type :=
  ↥(((⋃ _ : Fin 1, e '' ball (0 : ℂ) 1) ∪ (∅ : Set S))ᶜ)

/-- The rim of the disc in its complement. -/
def discRim (he : IsOpenEmbedding e) : C(Circle, DiscComplement e) where
  toFun := Set.codRestrict (fun z : Circle => e z) _ fun z => by
    simpa [iUnion_const, he.injective.eq_iff] using (Circle.norm_coe z).ge
  continuous_toFun := (he.continuous.comp continuous_subtype_val).codRestrict _

theorem mem_discComplement {y : S} :
    y ∈ ((⋃ _ : Fin 1, e '' ball (0 : ℂ) 1) ∪ (∅ : Set S))ᶜ ↔ ∀ u : ℂ, ‖u‖ < 1 → e u ≠ y := by
  simp [iUnion_const]

theorem range_discRim (he : IsOpenEmbedding e) :
    range (discRim he) = {y : DiscComplement e | (y : S) ∈ e '' sphere (0 : ℂ) 1} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, by simpa [Submonoid.unitSphere] using hu⟩, Subtype.ext h⟩

theorem exp_pi_mul_injOn {σ : ℝ} (hσ : σ ^ 2 = 1) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hs' : s ≠ σ) (ht' : t ≠ σ) (h : Circle.exp (Real.pi * s) = Circle.exp (Real.pi * t)) :
    s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hst : s = t + 2 * m := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    rw [hm]; ring
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have h1 : (m : ℝ) ≤ 1 := by linarith
  have h2 : (-1 : ℝ) ≤ m := by linarith
  have hm1 : m ≤ 1 := by exact_mod_cast h1
  have hm2 : -1 ≤ m := by exact_mod_cast h2
  interval_cases m <;> push_cast at hst
  · rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact absurd (show t = 1 by linarith) ht'
    · exact absurd (show s = -1 by linarith) hs'
  · linarith
  · rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact absurd (show s = 1 by linarith) hs'
    · exact absurd (show t = -1 by linarith) ht'

theorem exp_pi_mul_eq_exp_pi {σ : ℝ} (hσ : σ ^ 2 = 1) :
    Circle.exp (Real.pi * σ) = Circle.exp Real.pi := by
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · rw [mul_one]
  · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

/-- The map of `[-1, 1]` times the rest of the surface. -/
def sideInclusion (e : ℂ → S) : C(Icc (-1 : ℝ) 1 × DiscComplement e, CircleTimes S) where
  toFun p := circleTimesMk (Circle.exp (Real.pi * (p.1 : ℝ)), (p.2 : S))
  continuous_toFun := contMDiff_circleTimesMk.continuous.comp
    ((Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp
      continuous_fst))).prodMk (continuous_subtype_val.comp continuous_snd))

/-- Either surface goes onto `{-1} × S`. -/
theorem image_union_eq {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ballInclusion e '' cap σ ∪ sideInclusion e '' {p | (p.1 : ℝ) = σ} =
      {y | (circleTimesCoord y).1 = Circle.exp Real.pi} := by
  have habs : |σ| ≤ 1 := (sq_le_one_iff_abs_le_one σ).1 hσ.le
  ext y
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
    · simp [ballInclusion, drumInclusion, drumCoord, (drumHeight_eq_iff_mem_cap hσ x).2 hx,
        exp_pi_mul_eq_exp_pi hσ]
    · simp [sideInclusion, show (p.1 : ℝ) = σ from hp, exp_pi_mul_eq_exp_pi hσ]
  · intro hy
    obtain ⟨⟨w, s⟩, rfl⟩ : ∃ p, circleTimesMk p = y := ⟨_, circleTimesMk_coord y⟩
    simp only [mem_ofPred_eq, circleTimesCoord_mk] at hy
    subst hy
    by_cases h : ∃ u : ℂ, ‖u‖ < 1 ∧ e u = s
    · obtain ⟨u, hu, rfl⟩ := h
      have hP := drumCoord_drumPoint (p := (u, σ)) hu.le habs
      refine Or.inl ⟨ClosedBall.mk _ (norm_drumPoint_le (p := (u, σ)) hu.le habs), ?_, ?_⟩
      · exact (drumHeight_eq_iff_mem_cap hσ _).1 (congrArg Prod.snd hP)
      · show drumInclusion e (drumCoord (drumPoint (u, σ))) = _
        rw [hP]; simp [drumInclusion, exp_pi_mul_eq_exp_pi hσ]
    · push Not at h
      refine Or.inr ⟨(⟨σ, abs_le.1 habs⟩, ⟨s, mem_discComplement.2 h⟩), rfl, ?_⟩
      simp [sideInclusion, exp_pi_mul_eq_exp_pi hσ]

theorem isOfType_discComplement (he : IsOpenEmbedding e) {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hp : ∀ y : S, Surface.IsPlanarAt y) :
    Surface.IsOfType (DiscComplement e) g 1 0 := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have h := hS.compl_image_ball (d := e ∘ L) (he.comp L.toHomeomorph.isOpenEmbedding)
    fun v => hp _
  refine h.of_homeomorph (Homeomorph.setCongr ?_)
  rw [iUnion_const, union_empty, image_comp, L.image_ball, map_zero]

theorem boundary_discComplement (he : IsOpenEmbedding e) (hp : ∀ y : S, Surface.IsPlanarAt y) :
    TopManifold.boundary 2 (DiscComplement e) = range (discRim he) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hset : ((⋃ _ : Fin 1, (e ∘ L) '' ball 0 1) ∪ (∅ : Set S))ᶜ =
      ((⋃ _ : Fin 1, e '' ball (0 : ℂ) 1) ∪ (∅ : Set S))ᶜ := by
    rw [image_comp, L.image_ball, map_zero]
  rw [range_discRim]
  ext x
  rw [← TopManifold.preimage_boundary (Homeomorph.setCongr hset.symm), mem_preimage,
    Surface.mem_boundary_compl_discs_iff (fun _ : Fin 1 => e ∘ L) ∅ hp
      (fun _ => he.comp L.toHomeomorph.isOpenEmbedding)
      (fun i j h => absurd (Subsingleton.elim i j) h) finite_empty (fun _ => disjoint_empty _)]
  simp only [iUnion_const, mem_image, mem_sphere_zero_iff_norm, Function.comp_apply, mem_ofPred_eq]
  rw [L.surjective.exists (p := fun u => ‖u‖ = 1 ∧ e u = (x : S))]
  simp only [L.norm_map]
  rfl

/-- The pieces meet only in the annulus. -/
theorem meet_annulus (he : IsOpenEmbedding e) {σ : ℝ} (hσ : σ ^ 2 = 1) {x : ClosedBall 3} (hx : x ∉ cap σ)
    {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ≠ σ) {y : DiscComplement e}
    (h : ballInclusion e x = sideInclusion e (t, y)) :
    ∃ (i : Fin 1) (z : Circle), y = discRim he z ∧ x = band (z, (t : ℝ)) := by
  have h' := circleTimesMk_injective h
  simp only [Prod.mk.injEq] at h'
  have hh := exp_pi_mul_injOn hσ (abs_drumHeight_le x.norm_val_le) (abs_le.2 t.2)
    (fun e => hx ((drumHeight_eq_iff_mem_cap hσ x).1 e)) ht h'.1
  have hu : ‖drumBase x.val‖ = 1 := le_antisymm (norm_drumBase_le x.norm_val_le)
    (le_of_not_gt fun hlt => mem_discComplement.1 y.2 _ hlt h'.2)
  refine ⟨0, ⟨drumBase x.val, by simpa [Submonoid.unitSphere] using hu⟩,
    Subtype.ext h'.2.symm, ClosedBall.ext ?_⟩
  show x.val = bandPoint _
  exact (drumPoint_drumCoord x.norm_val_le).symm.trans
    ((congrArg drumPoint (Prod.ext (x := drumCoord x.val) (y := (drumBase x.val, (t : ℝ))) rfl
      hh)).trans (drumPoint_of_norm_eq_one (u := ⟨drumBase x.val, _⟩)))

/-- The closure of the ball with one suture on `S¹ × S`. -/
def ballClosure (he : IsOpenEmbedding e) (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e) {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hp : ∀ y : S, Surface.IsPlanarAt y)
    (oY : Manifold.Orientation (𝓡∂ 3) (CircleTimes S))
    (hor : ∀ x ∈ ballSutured.cornersᶜ,
      (ClosedBall.orientation 3).PreservesAt oY (ballInclusion e) x) :
    ballSutured.Closure oY where
  T := DiscComplement e
  genusT := g
  isOfType := isOfType_discComplement he hS hp
  edge _ := discRim he
  edge_isEmbedding _ := (discRim he).continuous.isClosedEmbedding (fun z z' h =>
    Circle.ext (he.injective (congrArg Subtype.val h))) |>.isEmbedding
  edge_disjoint i j h := (h (Subsingleton.elim (α := Fin 1) i j)).elim
  boundary_eq := by
    rw [boundary_discComplement he hp]
    exact (iUnion_const (ι := Fin 1) _).symm
  inclM := ⟨ballInclusion e,
    (contMDiff_drumInclusion hs).continuous.comp continuous_drumCoord⟩
  inclT := sideInclusion e
  glue _ z t := by
    show _ = ballInclusion e (band (z, (t : ℝ)))
    have h := drumCoord_drumPoint (p := ((z : ℂ), (t : ℝ))) (Circle.norm_coe z).le
      (abs_le.2 t.2)
    rw [drumPoint_of_norm_eq_one] at h
    show _ = drumInclusion e (drumCoord (bandPoint (z, (t : ℝ))))
    rw [h]
    rfl
  cover := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨w, s⟩, rfl⟩ : ∃ p, circleTimesMk p = y := ⟨_, circleTimesMk_coord y⟩
    set t := Complex.arg (w : ℂ) / Real.pi with ht
    have habs : |t| ≤ 1 := by
      rw [ht, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi _
    have hexp : Circle.exp (Real.pi * t) = w := by
      rw [ht, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
    by_cases h : ∃ u : ℂ, ‖u‖ < 1 ∧ e u = s
    · obtain ⟨u, hu, rfl⟩ := h
      refine Or.inl ⟨ClosedBall.mk _ (norm_drumPoint_le (p := (u, t)) hu.le habs), ?_⟩
      show drumInclusion e (drumCoord (drumPoint (u, t))) = _
      rw [drumCoord_drumPoint (p := (u, t)) hu.le habs]
      simp [drumInclusion, hexp]
    · push Not at h
      exact Or.inr ⟨(⟨t, abs_le.1 habs⟩, ⟨s, mem_discComplement.2 h⟩), by
        simp [sideInclusion, hexp]⟩
  injOn_inclM_plus := fun x hx x' hx' h => by
    have h' := circleTimesMk_injective h
    simp only [Prod.mk.injEq] at h'
    have ht := exp_pi_mul_injOn (σ := -1) (by norm_num) (abs_drumHeight_le x.norm_val_le)
      (abs_drumHeight_le x'.norm_val_le)
      (fun e => hx ((drumHeight_eq_iff_mem_cap (by norm_num) x).1 e))
      (fun e => hx' ((drumHeight_eq_iff_mem_cap (by norm_num) x').1 e)) h'.1
    refine ClosedBall.ext ?_
    rw [← drumPoint_drumCoord x.norm_val_le, ← drumPoint_drumCoord x'.norm_val_le]
    exact congrArg drumPoint (Prod.ext (he.injective h'.2) ht)
  injOn_inclM_minus := fun x hx x' hx' h => by
    have h' := circleTimesMk_injective h
    simp only [Prod.mk.injEq] at h'
    have ht := exp_pi_mul_injOn (σ := 1) (by norm_num) (abs_drumHeight_le x.norm_val_le)
      (abs_drumHeight_le x'.norm_val_le)
      (fun e => hx ((drumHeight_eq_iff_mem_cap (by norm_num) x).1 e))
      (fun e => hx' ((drumHeight_eq_iff_mem_cap (by norm_num) x').1 e)) h'.1
    refine ClosedBall.ext ?_
    rw [← drumPoint_drumCoord x.norm_val_le, ← drumPoint_drumCoord x'.norm_val_le]
    exact congrArg drumPoint (Prod.ext (he.injective h'.2) ht)
  injOn_inclT_plus := fun p hp p' hp' h => by
    have h' := circleTimesMk_injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext (exp_pi_mul_injOn (σ := -1) (by norm_num) (abs_le.2 p.1.2)
      (abs_le.2 p'.1.2) hp hp' h'.1)) (Subtype.ext h'.2)
  injOn_inclT_minus := fun p hp p' hp' h => by
    have h' := circleTimesMk_injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext (exp_pi_mul_injOn (σ := 1) (by norm_num) (abs_le.2 p.1.2)
      (abs_le.2 p'.1.2) hp hp' h'.1)) (Subtype.ext h'.2)
  meet_plus := fun x hx t ht y h => meet_annulus he (σ := -1) (by norm_num) hx ht h
  meet_minus := fun x hx t ht y h => meet_annulus he (σ := 1) (by norm_num) hx ht h
  top_eq_bottom := (image_union_eq (one_pow 2)).trans (image_union_eq (by norm_num)).symm
  contMDiffOn_inclM := fun x hx => (contMDiffAt_ballInclusion hs hx).contMDiffWithinAt
  positive x hx := by
    obtain ⟨A, hA, hAo⟩ := hor x hx
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x) :=
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation
        ((ClosedBall.orientation 3).toFun x)
    have hb : b.orientation = (ClosedBall.orientation 3).toFun x :=
      Basis.orientation_adjustToOrientation _ _
    have hA' : (b.map A).orientation = oY.toFun (ballInclusion e x) := by
      have key : ∀ (n : ℕ) (h : n = n)
          (or : _root_.Orientation ℝ (TangentSpace (𝓡∂ 3) (ballInclusion e x)) (Fin n)),
          _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 3) (ballInclusion e x)) (finCongr h) or
            = or := fun n h or => by
        simp
      rw [Basis.orientation_map, hb]
      exact (key _ rfl _).symm.trans hAo
    exact ⟨b, b.map A, hb, hA', fun j => hA _⟩
  dual := ballDual
  contMDiff_dual := contMDiff_ballDual
  norm_dual y := (norm_neg _).trans (Circle.norm_coe _)
  dual_eq_one y := by
    show _ ↔ y ∈ ballInclusion e '' cap 1 ∪ sideInclusion e '' _
    rw [image_union_eq (one_pow 2)]
    simp only [ballDual, mem_ofPred_eq, ← Circle.coe_inj, Circle.coe_exp, Complex.exp_pi_mul_I]
    exact neg_eq_iff_eq_neg
  dual_regular y _ := ballDual_regular y
  dual_outward := fun x hx ν hν => by
    have hc : x ∈ ballSutured.cornersᶜ := fun h => hx.2 <| by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, p, ?_, rfl⟩
      rcases hp with h | h <;> simp [h]
    show 0 < Manifold.angularForm (𝓡∂ 3) ballDual (ballInclusion e x)
      (fun _ => mfderiv (𝓡∂ 3) (𝓡∂ 3) (ballInclusion e) x ν)
    rw [angularForm_comp ((contMDiffAt_ballInclusion hs hc).mdifferentiableAt (by simp)) ν,
      show ballDual ∘ ballInclusion e = fun y : ClosedBall 3 =>
        -Complex.exp ((Real.pi * drumHeight y.val : ℝ) * Complex.I) from
        funext fun y => ballDual_drumInclusion _,
      angularForm_neg_exp (h := fun y : ClosedBall 3 => drumHeight y.val)
        ((((contDiffAt_drumHeight (drumDisc_pos hc) (drumDen_pos x.norm_val_le)).contMDiffAt.comp x
          (ClosedBall.contMDiff_val x))).mdifferentiableAt (by simp)) ν]
    exact half_pos (mvfderiv_drumHeight_pos hx.1 hc ν hν)

end

end Sutured.Test
