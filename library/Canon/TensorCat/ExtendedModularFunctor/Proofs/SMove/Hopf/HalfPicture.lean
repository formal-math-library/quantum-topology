/-
The charts of a ball followed by a handle over a solid torus of the three-sphere.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Solid

/-!
# A half seen in the sphere

A manifold bounded by the glued surface of an S-move, mapped onto a solid torus of the 3-sphere,
with two maps of space into it: one shows the slab and the tracks over the holes and becomes the
chart of the sphere, the other shows the column of the arc and becomes the column of the sphere.
A ball followed by a handle is such a half, also when it comes from a reversed handle and a cap.

## Main definitions

* `BordismPresentation.ModularFunctor.trackPlaces`: the slab and the axes of the three tracks.
* `BordismPresentation.ModularFunctor.IsHalfPicture`.

## Main results

* `BordismPresentation.ModularFunctor.exists_isHalfPicture`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface RibbonGraphB Metric Set Function Filter
open DGGPR.Spanning (column)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The open cube and the axes of the tracks between the heights `0` and `2`. -/
def trackPlaces : Set (ℝ × ℝ × ℝ) :=
  openCube ∪ {p | ∃ k : Fin 3, ∃ t ∈ Ioo (0 : ℝ) 2, trackPlace k (0, t) = p}

theorem mem_Ioo_of_mem_trackPlaces {p : ℝ × ℝ × ℝ} (hp : p ∈ trackPlaces) :
    p.2.2 ∈ Ioo (0 : ℝ) 2 := by
  rcases hp with h | ⟨k, t, ht, rfl⟩
  · exact ⟨h.2.1, h.2.2.trans one_lt_two⟩
  · exact ht

/-- The place of a point of the column about the arc is a coordinate system. -/
def arcDiffeo : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun := arcPlace (1 / 4)
  invFun p := (1 / 2 - 16 * p.1.im, 1 / 2 + 16 * p.1.re, 1 / 2 + 2 * (p.2 - 1))
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [arcPlace] <;> ring
  right_inv p := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [arcPlace] <;> ring
  contMDiff_toFun := (contDiff_arcPlace _).contMDiff
  contMDiff_invFun :=
    ((contDiff_const.sub (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst))).prodMk
      ((contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk
        (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))))).contMDiff

variable {S T : ParametrizedSurface}

/-- The manifold `N` bounded by the model `Y` of the surface glued by `G` is carried by `Ψ` onto
the solid torus in the coordinates moved by `Θ`; `chart` and `arc` show the slab with the tracks
and the column of the arc in it and become the charts of the sphere. -/
structure IsHalfPicture (P : StandardSphere S 3) (G : Gluing S (P.order 2) (P.order 1) T)
    (Θ : ℝ → ℂ → ℂ) {Y : SmoothModel T}
    (N : BordismB (ClosedOrientedManifold.empty 2) Y.surface)
    (Ψ : N.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (chart arc : ℝ × ℝ × ℝ → N.carrier) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous Ψ
  /-- The map is injective. -/
  injective : Injective Ψ
  /-- It is onto the solid torus. -/
  range_eq : range Ψ = solidPoint '' solidCylinder
  /-- On the glued surface it is the torus in the moved coordinates of the band. -/
  body : ∀ z : ℂ, P.model z ∈ S.body → Ψ (N.outEnd (Y.homeo (G.toFun (P.model z)))) =
    hopfTorus (torusPoint (Θ 1
      ⟨Real.log ‖bandMap z‖ / bandWidth, Complex.arg (bandMap z) / (2 * Real.pi)⟩))
  /-- On the hole it is the torus in the moved coordinates of the hole. -/
  disc : ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
    Ψ (N.outEnd (Y.disc j w)) = hopfTorus (torusPoint (Θ 1 (holeCoord w)))
  /-- The chart is regular on the slab and along the tracks. -/
  regular : ∀ p ∈ trackPlaces,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ chart p
  /-- It preserves the orientation along the tracks. -/
  preserves : ∀ k : Fin 3, ∀ t ∈ Ioo (0 : ℝ) 2,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      N.orientation chart (trackPlace k (0, t))
  /-- The track over the first hole leaves along the collar. -/
  collar : ∃ δ > (0 : ℝ), ∀ j, ∀ w ∈ ball (0 : ℂ) δ, ∀ u ∈ Ico 0 δ,
    N.outCollar (Manifold.halfLineMk u, Y.disc j w) = chart (trackPlace 0 (w, 2 - u))
  /-- In the sphere the chart is the slab. -/
  chart_eq : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 2 → Ψ (chart p) = hopfChart Θ p
  /-- The coordinates about the arc are regular. -/
  regular_arc : ∀ p ∈ column, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ arc p
  /-- In the sphere they are the column. -/
  arc_eq : ∀ p ∈ column, Ψ ∘ arc =ᶠ[𝓝 p] hopfColumn

section Gluing

variable {M : CGP.UnitBall.Model} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T}
  {B : BordismB (wordModel P).surface Y.surface}
  {Z : BordismB (ClosedOrientedManifold.empty 2) Y.surface} {jb : M.W.carrier → Z.carrier}
  {jh : B.carrier → Z.carrier} {q : (wordModel P).surface.carrier × ℝ → B.carrier}
  {Θ : ℝ → ℂ → ℂ}

/-- **A ball followed by a handle is a half seen in the sphere.** -/
theorem exists_isHalfPicture (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hq : IsHandleMap G (wordModel P) Y B q (1 / 4)) (hg : BordismB.IsGluing M.W B Z jb jh)
    (harc : ∀ Ψ : Z.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ y, ∀ t ∈ Icc (-1 : ℝ) 1,
        Ψ (halfMap M jb jh q (y, t)) = solidPoint (fullShell Θ (wordPoint y) t)) →
      ∀ p ∈ column, Ψ ∘ arcChart (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) (1 / 4)
        =ᶠ[𝓝 p] hopfColumn) :
    ∃ Ψ, IsHalfPicture P G Θ Z Ψ (halfChart M jb jh q)
      (arcChart (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) (1 / 4)) := by
  obtain ⟨Ψ, hc, hi, hr, hΨ⟩ := exists_solidMap hΘ hq hg
  refine ⟨Ψ, hc, hi, hr.trans image_solidPoint_solidCylinder.symm, fun z hz => ?_,
    fun j w hw => solidMap_outEnd_disc hΘ hΨ hq hg j hw, ?_, ?_, ?_,
    fun p hp => solidMap_halfChart hΘ hΨ hp, fun p hp => ?_, harc Ψ hΨ⟩
  · rw [solidMap_outEnd_toFun hΘ hΨ hq hg hz, P.model.symm_apply_apply, sphereBand_coe]
  · rintro p (h | ⟨k, t, ht, rfl⟩)
    · exact isLocalDiffeomorphAt_halfChart hg ⟨h.2.1, h.2.2⟩ (norm_faceCoord_lt h.1)
    · exact isLocalDiffeomorphAt_halfChart_trackPlace hq hg k
        ⟨mem_ball_self (by norm_num), ht⟩
  · exact fun k t ht => preservesAt_halfChart_trackPlace hq hg k
      ⟨mem_ball_self (by norm_num), ht⟩
  · obtain ⟨δ, hδ, hout⟩ := exists_outCollar_eq_halfChart hq hg
    obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
    refine ⟨min (min δ ε) (1 / 4), by positivity, fun j w hw u hu => ?_⟩
    rw [← he _ (by
      rw [show ((Manifold.halfLineMk u).1 0 : ℝ) = u by simp [Manifold.halfLineMk, hu.1]]
      exact hu.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    exact hout j w (ball_subset_ball (min_le_right _ _) hw) u
      ⟨hu.1, hu.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (arcDiffeo.isLocalDiffeomorph p)
      (isLocalDiffeomorphAt_arcMap_right hq hg (arcPlace_mem_arcNhd hp))

end Gluing

end BordismPresentation.ModularFunctor

end
