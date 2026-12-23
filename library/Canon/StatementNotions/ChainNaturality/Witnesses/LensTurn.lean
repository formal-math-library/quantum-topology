/-
The exchange of the two complex coordinates on the lens spaces `L(p, 1)`.
-/
import Canon.HeegaardFloer.Conjugation.Witnesses.Torus
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.ProjectionConj

/-!
# The exchange of the coordinates of a lens space

The unitary rotations of `ℂ²` about the line `z = w` commute with the scalars, so they descend to
the lens spaces `L(p, 1)`.  By a straight angle such a rotation exchanges the two coordinates, and
so this exchange is isotopic to the identity, all the rotations fixing the points with `z = w`.

## Main definitions

* `StatementNotions.LensInvolution.turn t`: the rotation of the sphere by the angle `t`.
* `StatementNotions.LensInvolution.lensTurn`: the rotation of the lens space.

## Main results

* `StatementNotions.LensInvolution.contMDiff_lensTurn`: it is smooth in angle and point.
* `StatementNotions.LensInvolution.preserves_lensTurn`: it preserves the orientation.
-/

open scoped Manifold ContDiff
open Metric Function Manifold3 HeegaardFloer.ConjugateTorusPair

noncomputable section

namespace StatementNotions.LensInvolution

attribute [local instance] finrank_real_complexPlane_eq_three_add_one
  Manifold.fact_finrank_euclideanSpace_succ

section Descent

variable {E H N E' H' M E'' H'' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]

/-- A map that is smooth after a surjective local diffeomorphism is smooth. -/
theorem contMDiff_of_comp {π : N → M} (hπ : IsLocalDiffeomorph J I ∞ π) (hs : Surjective π)
    {g : M → P} (h : ContMDiff J K ∞ (g ∘ π)) : ContMDiff I K ∞ g := fun y => by
  obtain ⟨x, rfl⟩ := hs y
  refine (ContMDiffAt.comp (π x) (h _) (hπ x).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hπ x).localInverse_eventuallyEq_right] with z hz
  exact congrArg g hz.symm

end Descent

/-- The sphere of `ℂ²`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The rotation of the sphere by the angle `t` about the line `z = w`. -/
def turn (t : ℝ) (x : S3) : S3 :=
  coordSphere.symm (Manifold.sphereEquiv (antiTurn t) (coordSphere x))

/-- The first coordinate of a rotated point. -/
theorem turn_zero (t : ℝ) (x : S3) : (turn t x : EuclideanSpace ℂ (Fin 2)) 0 =
    ((x : EuclideanSpace ℂ (Fin 2)) 0 + (x : EuclideanSpace ℂ (Fin 2)) 1) / 2 + Circle.exp t *
      (((x : EuclideanSpace ℂ (Fin 2)) 0 - (x : EuclideanSpace ℂ (Fin 2)) 1) / 2) := by
  have h : (turn t x : EuclideanSpace ℂ (Fin 2)) 0 =
      ⟨antiTurn t (coordSphere x) 0, antiTurn t (coordSphere x) 1⟩ := rfl
  rw [h, antiTurn_apply, coe_coordSphere, Circle.coe_exp, Complex.exp_mul_I]
  refine Complex.ext ?_ ?_
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

/-- The second coordinate of a rotated point. -/
theorem turn_one (t : ℝ) (x : S3) : (turn t x : EuclideanSpace ℂ (Fin 2)) 1 =
    ((x : EuclideanSpace ℂ (Fin 2)) 0 + (x : EuclideanSpace ℂ (Fin 2)) 1) / 2 - Circle.exp t *
      (((x : EuclideanSpace ℂ (Fin 2)) 0 - (x : EuclideanSpace ℂ (Fin 2)) 1) / 2) := by
  have h : (turn t x : EuclideanSpace ℂ (Fin 2)) 1 =
      ⟨antiTurn t (coordSphere x) 2, antiTurn t (coordSphere x) 3⟩ := rfl
  rw [h, antiTurn_apply, coe_coordSphere, Circle.coe_exp, Complex.exp_mul_I]
  refine Complex.ext ?_ ?_
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

/-- The rotation by the opposite angle is the inverse. -/
theorem turn_neg_turn (t : ℝ) (x : S3) : turn (-t) (turn t x) = x := by
  refine ComplexSphere.ext ?_ ?_
  · rw [turn_zero, turn_zero, turn_one, Circle.exp_neg, Circle.coe_inv]
    have := Circle.coe_ne_zero (Circle.exp t)
    field_simp
    ring
  · rw [turn_one, turn_zero, turn_one, Circle.exp_neg, Circle.coe_inv]
    have := Circle.coe_ne_zero (Circle.exp t)
    field_simp
    ring

/-- In real coordinates the rotations are smooth in angle and point. -/
private theorem contMDiff_antiTurn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold.sphereEquiv (antiTurn p.1) p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => antiTurn p.1 p.2 := by
    simp only [antiTurn_apply]
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact (hs.contMDiff.comp (contMDiff_fst.prodMk_space
    ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))))).codRestrict_sphere _

/-- The rotations are smooth in angle and point. -/
theorem contMDiff_turn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    (fun p : ℝ × S3 => turn p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × S3 => (p.1, coordSphere p.2) :=
    contMDiff_fst.prodMk (coordSphere.contMDiff.comp contMDiff_snd)
  have h2 := contMDiff_antiTurn.comp h1
  exact coordSphere.symm.contMDiff.comp h2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ} {f : S3 → M}

/-- The rotations carry fibres to fibres. -/
theorem apply_turn_eq (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) {x y : S3}
    (e : f x = f y) : f (turn t x) = f (turn t y) := by
  obtain ⟨k, h0, h1⟩ := (h.eq_iff_exists_zpow x y).1 e
  rw [one_mul] at h1
  refine (h.eq_iff_exists_zpow _ _).2 ⟨k, ?_, ?_⟩
  · rw [turn_zero, turn_zero, h0, h1]
    ring
  · rw [one_mul, turn_one, turn_one, h0, h1]
    ring

/-- The rotation of the lens space, as a map. -/
private def lensTurnMap (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) (y : M) : M :=
  f (turn t (surjInv h.2.1 y))

/-- The rotation over that of the sphere. -/
private theorem lensTurnMap_apply (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) (x : S3) :
    lensTurnMap h t (f x) = f (turn t x) :=
  apply_turn_eq h t (surjInv_eq h.2.1 (f x))

/-- The rotations are smooth in angle and point. -/
private theorem contMDiff_lensTurnMap (h : IsLensSpaceProjection (𝓡 3) p 1 f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => lensTurnMap h q.1 q.2 := by
  refine contMDiff_of_comp (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (π := Prod.map (id : ℝ → ℝ) f)
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap h.1) (surjective_id.prodMap h.2.1) ?_
  exact (h.1.contMDiff.comp contMDiff_turn).congr fun q => lensTurnMap_apply h q.1 q.2

/-- Each rotation is smooth. -/
private theorem contMDiff_lensTurnMap_apply (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (lensTurnMap h t) := by
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : M => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  simpa only [Function.comp_def] using (contMDiff_lensTurnMap h).comp h1

/-- The rotation of the lens space by the angle `t`. -/
def lensTurn (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M where
  toFun := lensTurnMap h t
  invFun := lensTurnMap h (-t)
  left_inv y := by
    obtain ⟨x, rfl⟩ := h.2.1 y
    rw [lensTurnMap_apply, lensTurnMap_apply, turn_neg_turn]
  right_inv y := by
    obtain ⟨x, rfl⟩ := h.2.1 y
    rw [lensTurnMap_apply, lensTurnMap_apply]
    exact congrArg f (by simpa using turn_neg_turn (-t) x)
  contMDiff_toFun := contMDiff_lensTurnMap_apply h t
  contMDiff_invFun := contMDiff_lensTurnMap_apply h (-t)

/-- The rotation over that of the sphere. -/
theorem lensTurn_apply (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) (x : S3) :
    lensTurn h t (f x) = f (turn t x) :=
  lensTurnMap_apply h t x

/-- The rotations are smooth in angle and point. -/
theorem contMDiff_lensTurn (h : IsLensSpaceProjection (𝓡 3) p 1 f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => lensTurn h q.1 q.2 :=
  contMDiff_lensTurnMap h

/-- The rotations preserve the orientation that the projection carries to the lens space. -/
theorem preserves_lensTurn (h : IsLensSpaceProjection (𝓡 3) p 1 f)
    {o : Manifold.Orientation (𝓡 3) M}
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) (t : ℝ) :
    o.Preserves o (lensTurn h t) := fun y => by
  obtain ⟨x, rfl⟩ : ∃ x, (f ∘ coordSphere.symm) x = y :=
    (h.2.1.comp coordSphere.symm.toEquiv.surjective) y
  have hd : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ coordSphere.symm) :=
    h.1.contMDiff.comp coordSphere.symm.contMDiff
  refine Manifold.Orientation.PreservesAt.of_comp_right (ho x) ?_
    ((lensTurn h t).contMDiff.mdifferentiable (by simp) _) (hd.mdifferentiable (by simp) x)
  rw [show lensTurn h t ∘ f ∘ coordSphere.symm =
      (f ∘ coordSphere.symm) ∘ Manifold.sphereEquiv (antiTurn t) from funext fun y =>
    (lensTurn_apply h t _).trans (congrArg (fun z => f (coordSphere.symm
      (Manifold.sphereEquiv (antiTurn t) z))) (coordSphere.apply_symm_apply y))]
  exact (ho _).comp ((Manifold.preserves_sphereEquiv_iff 3 _).2 (det_antiTurn_pos t) x)
    (hd.mdifferentiable (by simp) _)
    ((Manifold.contMDiff_sphereEquiv (antiTurn t)).mdifferentiable (by simp) x)

/-- By a straight angle the rotation exchanges the coordinates. -/
theorem lensTurn_pi (h : IsLensSpaceProjection (𝓡 3) p 1 f) (x : S3) :
    lensTurn h Real.pi (f x) = f (ComplexSphere.swap x) := by
  refine (lensTurn_apply h _ x).trans (congrArg f (ComplexSphere.ext ?_ ?_))
  · rw [turn_zero]
    simp [Circle.coe_exp]
    ring
  · rw [turn_one]
    simp [Circle.coe_exp]
    ring

/-- The rotations fix the points with equal coordinates. -/
theorem lensTurn_eq_self (h : IsLensSpaceProjection (𝓡 3) p 1 f) (t : ℝ) {x : S3}
    (hx : (x : EuclideanSpace ℂ (Fin 2)) 0 = (x : EuclideanSpace ℂ (Fin 2)) 1) :
    lensTurn h t (f x) = f x := by
  refine (lensTurn_apply h _ x).trans (congrArg f (ComplexSphere.ext ?_ ?_))
  · rw [turn_zero, hx]
    ring
  · rw [turn_one, hx]
    ring

end StatementNotions.LensInvolution

end
