import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.MonotoneDiagram
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath

/-!
# Vertical lines moved along a path of maps of the plane

Vertical lines moved along a path keep rising or falling strictly and are framed horizontally, so
they are monotone, with the moved points and framings as their levels.

## Main statements

* `Canon.Skein.RibbonLevel.isMonotoneDiagram_moved_lines`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

open RibbonGraphCategory (cubePoint)
open SlabDiagram (spaceLinear spaceLinear_apply)

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {X X' Y' : SkeinObject V (𝓡 2) Plane} {M : Q → Plane → Plane} {a : ℝ → Q} {q₀ q₁ : Q}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The differential of the map of a path at a horizontal vector is that of the member. -/
lemma mfderiv_heightMap_horizontal (hM : IsImmersionFamily (I := 𝓡 2) M) (ha : ContDiff ℝ ∞ a)
    (p v : Plane) (h : ℝ) :
    (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (heightMap M a) (p, h) (v, (0 : ℝ)) : Plane × ℝ) =
      ((mfderiv (𝓡 2) (𝓡 2) (M (a h)) p v : Plane), (0 : ℝ)) := by
  set f : Plane × ℝ → Plane := fun w => M (a w.2) w.1
  have hfd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) f (p, h) :=
    (hM.smooth.comp ((ha.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).mdifferentiableAt
      (by simp)
  rw [show heightMap M a = fun w => (f w, w.2) from rfl,
    (hfd.hasMFDerivAt.prodMk (hasMFDerivAt_snd (p, h))).mfderiv]
  refine Prod.ext ?_ rfl
  show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) f (p, h) (v, (0 : ℝ)) = _
  erw [mfderiv_prod_eq_add_apply hfd, map_zero, add_zero]

variable (hM : IsImmersionFamily (I := 𝓡 2) M) (ha : IsHeightPath a q₀ q₁)
  (hq : SkeinObject.IsMovedTo (M q₀) X X') (hq' : SkeinObject.IsMovedTo (M q₁) X Y')

/-- Moved vertical lines are monotone. -/
theorem isMonotoneDiagram_moved_lines {Γ : ℝ → Level (Fin X.size)}
    (hΓ : ∀ i, ∀ h ∈ Icc (0 : ℝ) 1, Γ (2 * h - 1) i =
      let w : Plane := M (a h) (X.point i).proj
      let u : Plane := mfderiv (𝓡 2) (𝓡 2) (M (a h)) (X.point i).proj (X.point i).2
      ((w 0, -w 1), (u 0, -u 1)))
    (hc : ContinuousOn Γ (Icc (-1) 1)) (hl : ∀ y ∈ Icc (-1 : ℝ) 1, IsLevel (Γ y)) :
    IsMonotoneDiagram ((SkeinDiagram.lines X).moved hM ha hq hq') (objectEnd X) Γ := by
  set b : Fin X.size → ℝ := fun i => if X.upward i then 0 else 1
  set c : Fin X.size → ℝ := fun i => if X.upward i then 1 else -1
  have hh : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, b i + c i * t ∈ Icc (0 : ℝ) 1 := fun i t ht => by
    cases hb : X.upward i <;> simp [b, c, hb] <;> constructor <;> linarith [ht.1, ht.2]
  have hedge : ∀ (i : Fin X.size) t,
      spaceData ((cubeTangle ((SkeinDiagram.lines X).moved hM ha hq hq')).edge i t) =
        (cubePoint (M (a (b i + c i * t)) (X.point i).proj, b i + c i * t),
          spaceLinear ((mfderiv (𝓡 2) (𝓡 2) (M (a (b i + c i * t))) (X.point i).proj
            (X.point i).2 : Plane), (0 : ℝ))) := fun i t => by
    refine Prod.ext rfl ?_
    show (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint _
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (heightMap M a) _ _) : Point) = _
    rw [mfderiv_cubePoint]
    exact congrArg spaceLinear (mfderiv_heightMap_horizontal hM ha.smooth _ _ _)
  refine ⟨rfl, rfl, fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_,
    fun i => rfl, hc, hl⟩
  · erw [hedge i t, RibbonLevel.cubePoint_one, hΓ i _ (hh i t ht)]
    simp [planeCoords, cubePoint]
  · erw [hedge i t, RibbonLevel.cubePoint_one, hΓ i _ (hh i t ht)]
    simp [planeCoords, spaceLinear_apply]
  · erw [hedge i t]
    simp [spaceLinear_apply]
  · let T := (SkeinDiagram.lines X).moved hM ha hq hq'
    have hd := differentiableOn_cube_edge T i t ht
    have e : derivWithin (fun u => (spaceData ((cubeTangle T).edge i u)).1) (Icc 0 1) t 1 =
        derivWithin (fun u => ((spaceData ((cubeTangle T).edge i u)).1 : Point) 1) (Icc 0 1) t :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivWithinAt t
        hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc one_pos t ht)).symm
    have e' : derivWithin (fun u => ((spaceData ((cubeTangle T).edge i u)).1 : Point) 1)
        (Icc 0 1) t = 2 * c i := by
      have : HasDerivWithinAt (fun u => 2 * (b i + c i * u) - 1) (2 * c i) (Icc 0 1) t := by
        simpa using (((((hasDerivAt_id t).const_mul (c i)).const_add (b i)).const_mul 2).sub_const
          1).hasDerivWithinAt
      refine (derivWithin_congr (fun u _ => ?_) ?_).trans
        (this.derivWithin (uniqueDiffOn_Icc one_pos t ht))
      all_goals erw [hedge i, RibbonLevel.cubePoint_one]
    refine (show ∀ x : ℝ, x = 2 * c i → bif X.upward i then 0 < x else x < 0 from fun x hx => ?_)
      _ (e.trans e')
    cases hb : X.upward i <;> simp [hx, c, hb]

end Canon.Skein.RibbonLevel

end
