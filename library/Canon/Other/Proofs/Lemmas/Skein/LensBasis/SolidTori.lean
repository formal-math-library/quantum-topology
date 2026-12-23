import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.ShellCurves

/-!
# Factors of a product seen in the first solid torus of a lens space

In the first solid torus the lower half of the thickened Heegaard torus lies next to the core, so
a relation there holds for right factors. The powers of a curve meeting the meridian once are the
parallels of the core in that solid torus and in the lens space.
-/

noncomputable section

open Set Module Real
open scoped Manifold ContDiff Topology

namespace Canon.LensSpace

open SolidTorus (shell tube shellRadius stackHeight coverLink)
open Skein.Torus (angleForm)

variable {G : LensGluing} {R : Type*} [CommRing R] {A : Rˣ}

/-- The lower half of the thickened torus goes to the tube about the first core. -/
lemma leftShell_comp_lower :
    leftShell G ∘ Skein.lower (F := Torus) = tube ∘ leftShell G :=
  funext fun p => left_injective ((left_leftShell _).trans (congrFun heegaard_comp_lower p))

/-- The upper half of the thickened torus stays outside the tube about the first core. -/
lemma disjoint_tube_leftShell_raise :
    Disjoint (range tube) (range (leftShell G ∘ Skein.raise (F := Torus))) := by
  refine (disjoint_image_iff (left_injective (G := G))).1 ?_
  rw [← range_comp, ← range_comp,
    show left G ∘ leftShell G ∘ Skein.raise (F := Torus) = heegaard G ∘ Skein.raise from
      funext fun p => left_leftShell _]
  exact disjoint_leftTube_raise

/-- A relation in the first solid torus holds there for right factors. -/
theorem leftShellMap_mul_right {x x' : SkeinAlgebra Skein.Torus.orientation R A} {c : R}
    (h : leftShellMap G R A x = c • leftShellMap G R A x')
    (y : SkeinAlgebra Skein.Torus.orientation R A) :
    leftShellMap G R A (y * x) = c • leftShellMap G R A (y * x') :=
  Skein.Torus.map_mul_eq_of_lower contMDiff_leftShell leftShell_injective
    isOrientationPreserving_leftShell SolidTorus.contMDiff_tube SolidTorus.tube_injective
    SolidTorus.isOrientationPreserving_tube _ _ _ leftShell_comp_lower
    disjoint_tube_leftShell_raise h y

variable (G)

/-- The powers of the curve `(a, b) + β (p, q)` are the parallels of the first core with framing
`β`. -/
theorem leftShellMap_pow (β : ℤ) (n : ℕ) :
    leftShellMap G R A (Skein.Torus.threaded A (G.a + β * G.p) (G.b + β * G.q) ^ n) =
      SkeinModule.mk SolidTorus.orientation R A (SolidTorus.framedParallelCores β n) := by
  have hxy : IsCoprime (G.a + β * G.p) (G.b + β * G.q) :=
    ⟨-G.q, G.p, by linear_combination -G.det_eq⟩
  have hr : StrictMono fun j : Fin n => (shellRadius (stackHeight (Fin.rev j)))⁻¹ := fun i j h => by
    have hlt := SolidTorus.stackHeight_strictAnti (Fin.rev_lt_rev.2 h)
    have hi := SolidTorus.stackHeight_mem (Fin.rev i)
    have hj := SolidTorus.stackHeight_mem (Fin.rev j)
    refine inv_strictAnti₀ (SolidTorus.shellRadius_pos hj)
      (Real.sqrt_lt_sqrt (div_pos (sub_pos.2 hj.2) hj.1).le ?_)
    rw [div_lt_div_iff₀ hj.1 hi.1]
    nlinarith
  rw [SolidTorus.threaded_pow hxy, leftShellMap_mk, ← SolidTorus.mk_parallel R A β hr
    (w := fun j : Fin n =>
      ((deriv (fun t => (shellRadius t)⁻¹) (stackHeight (Fin.rev j)) : ℝ) : ℂ))
    (fun j => Complex.ofReal_ne_zero.2
      (SolidTorus.deriv_inv_shellRadius_ne_zero (SolidTorus.stackHeight_mem _)))]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map, Skein.Torus.support_angleLink, image_iUnion,
    SolidTorus.support_coverLink, ← Fin.rev_surjective.iUnion_comp]
  refine iUnion_congr fun j => ?_
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  rw [Function.comp_apply, Skein.Torus.tangentMap_framedPoint_of_radial contMDiff_leftShell
    (f := fun t => (shellRadius t)⁻¹) (leftShell_angleCover G) 1 _ (SolidTorus.stackHeight_mem _)
    ((SolidTorus.hasDerivAt_shellRadius (SolidTorus.stackHeight_mem _)).inv
      (SolidTorus.shellRadius_pos (SolidTorus.stackHeight_mem _)).ne').differentiableAt]
  have e₁ : angleForm (-G.q) G.p (2 * π * ((G.a + β * G.p : ℤ) : ℝ) * t,
      2 * π * ((G.b + β * G.q : ℤ) : ℝ) * t) = 2 * π * t := by
    have hd : ((G.a : ℝ) * G.q - G.b * G.p) = -1 := mod_cast G.det_eq
    simp [angleForm]
    linear_combination -(2 * π * t) * hd
  have e₂ : angleForm G.b (-G.a) (2 * π * ((G.a + β * G.p : ℤ) : ℝ) * t,
      2 * π * ((G.b + β * G.q : ℤ) : ℝ) * t) = 2 * π * β * t := by
    have hd : ((G.a : ℝ) * G.q - G.b * G.p) = -1 := mod_cast G.det_eq
    simp [angleForm]
    linear_combination -(2 * π * β * t) * hd
  simp only [e₁, e₂, one_mul, SolidTorus.windingCurve, SolidTorus.windingFraming, SolidTorus.turn,
    Int.cast_one]
  push_cast
  ring_nf

/-- The powers of the curve `(a, b) + β (p, q)` of the Heegaard torus are the parallels of the
first core of the lens space with framing `β`. -/
theorem heegaardMap_pow_left (β : ℤ) (n : ℕ) :
    heegaardMap G R A (Skein.Torus.threaded A (G.a + β * G.p) (G.b + β * G.q) ^ n) =
      SkeinModule.mk (orientation G) R A (leftFramedCores G β n) := by
  let F := SkeinModule.map R A (f := left G) contMDiff_left left_injective
    isOrientationPreserving_left
  have key : ∀ x, heegaardMap G R A x = F (leftShellMap G R A x) := by
    intro x
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [map_add, ha, hb]
    | hmk r L =>
      rw [map_smul, map_smul, map_smul, leftShellMap_mk]
      congr 1
      refine (SkeinModule.map_mk contMDiff_heegaard heegaard_injective
        isOrientationPreserving_heegaard L).trans (Eq.trans ?_ (SkeinModule.map_mk ..).symm)
      refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
      rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_image]
      refine image_congr' fun v => ?_
      rw [← show left G ∘ leftShell G = heegaard G from funext left_leftShell,
        tangentMap_comp (contMDiff_left.mdifferentiable (by simp))
          (contMDiff_leftShell.mdifferentiable (by simp))]
      rfl
  rw [key, leftShellMap_pow]
  exact SkeinModule.map_mk ..

end Canon.LensSpace
