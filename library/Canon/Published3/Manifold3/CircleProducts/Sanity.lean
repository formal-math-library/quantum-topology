/-
Tests for the standard orientations of the 3-torus and of the product of the circle and the
2-sphere.
-/
import Canon.Published3.Manifold3.CircleProducts
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

namespace Published3

namespace CircleProductsSanity

open Set Module Manifold
open scoped Manifold ContDiff

noncomputable section

/-- The real line with the orientation of increasing numbers. -/
def line : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).orientation

theorem mdifferentiable_exp : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
  fun s => Manifold.mdifferentiableAt_circleExp s

/-! ### The 3-torus -/

/-- The covering `(r, s, t) ↦ (exp (i r), exp (i s), exp (i t))` of the 3-torus by the space with
its standard orientation preserves orientation. -/
theorem preserves_threeTorusCover :
    (line.prod (line.prod line)).Preserves threeTorusOrientation
      (Prod.map Circle.exp (Prod.map Circle.exp Circle.exp)) :=
  Orientation.Preserves.prodMap Surface.preserves_circleExp Surface.preserves_torusCover
    mdifferentiable_exp (mdifferentiable_exp.prodMap mdifferentiable_exp)

/-- This determines the orientation of the 3-torus. -/
theorem preserves_threeTorusCover_iff
    (o : Manifold.Orientation ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (Circle × Circle × Circle)) :
    (line.prod (line.prod line)).Preserves o
      (Prod.map Circle.exp (Prod.map Circle.exp Circle.exp)) ↔ o = threeTorusOrientation :=
  ⟨fun h => Orientation.eq_of_preserves_of_surjective (Circle.exp_surjective.prodMap
    (Circle.exp_surjective.prodMap Circle.exp_surjective)) h preserves_threeTorusCover,
    fun h => h ▸ preserves_threeTorusCover⟩

/-- The exchange of the last two circles reverses the orientation of the 3-torus. -/
theorem reverses_swap : threeTorusOrientation.Reverses threeTorusOrientation
    (Prod.map id Prod.swap) := by
  have h : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) 1
      (Prod.swap : Circle × Circle → Circle × Circle) := contMDiff_snd.prodMk contMDiff_fst
  unfold Orientation.Reverses threeTorusOrientation
  rw [← Orientation.prod_neg]
  exact Orientation.Preserves.prodMap (fun x => Surface.circleOrientation.preservesAt_id x)
    Surface.reverses_torusOrientation_swap mdifferentiable_id (h.mdifferentiable one_ne_zero)

/-- The cyclic permutation `(a, b, c) ↦ (b, c, a)` of the three circles preserves orientation. -/
theorem preserves_rotate : threeTorusOrientation.Preserves threeTorusOrientation
    fun p => (p.2.1, p.2.2, p.1) := by
  have h₁ : ContMDiff ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) 1
      (Prod.swap : Circle × Circle × Circle → (Circle × Circle) × Circle) :=
    contMDiff_snd.prodMk contMDiff_fst
  have h₂ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) 1
      (Equiv.prodAssoc Circle Circle Circle) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_snd.comp contMDiff_fst).prodMk
      contMDiff_snd)
  exact fun p => Orientation.PreservesAt.comp
    (Orientation.preserves_prodAssoc Surface.circleOrientation Surface.circleOrientation
      Surface.circleOrientation _)
    (Orientation.preserves_prod_swap_of_even Surface.circleOrientation Surface.torusOrientation
      (by simp) p) (h₂.mdifferentiable one_ne_zero _) (h₁.mdifferentiable one_ne_zero p)

/-- Complex conjugation of one circle reverses the orientation of the 3-torus. -/
theorem reverses_threeTorus_inv : threeTorusOrientation.Reverses threeTorusOrientation
    (Prod.map (fun z : Circle => z⁻¹) id) := by
  unfold Orientation.Reverses threeTorusOrientation
  rw [← Orientation.neg_prod]
  exact Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
    (fun x => Orientation.preservesAt_id _ x)
    ((contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp)) mdifferentiable_id

/-! ### The product of the circle and the 2-sphere -/

/-- The covering `(t, x) ↦ (exp (i t), x)` of `S¹ × S²` by `ℝ × S²` preserves orientation. -/
theorem preserves_circleSphereCover :
    (line.prod (Manifold.sphereOrientation 2)).Preserves circleSphereOrientation
      (Prod.map Circle.exp id) :=
  Orientation.Preserves.prodMap Surface.preserves_circleExp
    (fun x => Orientation.preservesAt_id _ x) mdifferentiable_exp mdifferentiable_id

/-- This determines the orientation of `S¹ × S²`. -/
theorem preserves_circleSphereCover_iff (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
    (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (line.prod (Manifold.sphereOrientation 2)).Preserves o (Prod.map Circle.exp id) ↔
      o = circleSphereOrientation :=
  ⟨fun h => Orientation.eq_of_preserves_of_surjective (Circle.exp_surjective.prodMap
    Function.surjective_id) h preserves_circleSphereCover, fun h => h ▸ preserves_circleSphereCover⟩

/-- The exchange of the factors preserves orientation from `S¹ × S²` to `S² × S¹`. -/
theorem preserves_circleSphere_swap : circleSphereOrientation.Preserves
    ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) Prod.swap :=
  Orientation.preserves_prod_swap_of_even _ _ (by simp)

/-- Complex conjugation of the circle reverses the orientation of `S¹ × S²`. -/
theorem reverses_circleSphere_inv : circleSphereOrientation.Reverses circleSphereOrientation
    (Prod.map (fun z : Circle => z⁻¹) id) := by
  unfold Orientation.Reverses circleSphereOrientation
  rw [← Orientation.neg_prod]
  exact Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
    (fun x => Orientation.preservesAt_id _ x)
    ((contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp)) mdifferentiable_id

end

end CircleProductsSanity

end Published3
