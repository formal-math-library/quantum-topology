/-
Non-integral surgeries which agree with those on the unknot force a torus knot.
-/
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Knot.TorusKnot
import Canon.Surgery.UnknotCharacterisation.Proofs.UnknotTube
import Canon.Knot.Peripheral

/-!
# Non-integral surgeries and cyclic surgeries

A surgery along a tube of a smooth knot is a surgery along its solid torus, and a space
homeomorphic to a surgery on the unknot has cyclic fundamental group.  So the integrality of
cyclic surgeries, taken as a hypothesis, reduces the non-integral case of the surgery
characterisation of the unknot to torus knots.

## Main results

* `Knot.Tube.isTube_carrier_solidTorus`, `Manifold3.IsDehnSurgery.isDehnSurgeryAlong`
* `Knot.isTorusKnot_of_nonIntegralSurgery_homeomorph`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The image of a set of radii under the solid torus of a tube. -/
theorem image_solidTorus (T : Tube K) {R : Set ℂ} (hR : R ⊆ closedBall (0 : ℂ) 1) :
    T.solidTorus '' {x : Circle × closedBall (0 : ℂ) 1 | (x.2 : ℂ) ∈ R} = T 0 '' (univ ×ˢ R) := by
  ext y
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨(Complex.arg (z : ℂ), (w : ℂ)), ⟨trivial, hw⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Circle.exp t, ⟨w, hR hw⟩), hw, T.circleTube_exp 0 t w⟩

/-- The open solid torus of a tube is its open neighbourhood. -/
theorem openTube_eq_image_solidTorus (T : Tube K) :
    T.openTube = T.solidTorus '' {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ < 1} := by
  have := T.image_solidTorus (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
  simp only [mem_ball_zero_iff] at this
  rw [this]
  exact ciSup_unique (s := fun i : Fin 1 => T i '' (univ ×ˢ ball (0 : ℂ) 1))

/-- The boundary torus of a tube is the image of the boundary of its solid torus. -/
theorem boundaryTorus_eq_image_solidTorus (T : Tube K) :
    T.boundaryTorus 0 =
      T.solidTorus '' {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ = 1} := by
  have := T.image_solidTorus (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))
  simp only [mem_sphere_zero_iff_norm] at this
  rw [this]
  rfl

/-- The solid torus of a tube is embedded. -/
theorem isEmbedding_solidTorus (T : Tube K) : IsEmbedding T.solidTorus :=
  (T.isOpenEmbedding_circleTube 0).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

/-- The open solid torus of a tube is open. -/
theorem isOpen_image_solidTorus (T : Tube K) :
    IsOpen (T.solidTorus '' {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ < 1}) := by
  have h : T.solidTorus '' {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ < 1} =
      T.circleTube 0 '' (univ ×ˢ ball 0 1) := by
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, (w : ℂ)), ⟨trivial, mem_ball_zero_iff.2 hw⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(z, ⟨w, ball_subset_closedBall hw⟩), mem_ball_zero_iff.1 hw, rfl⟩
  rw [h]
  exact (T.isOpenEmbedding_circleTube 0).isOpenMap _ (isOpen_univ.prod isOpen_ball)

/-- The solid torus of a tube of a knot is a closed tubular neighbourhood of its carrier. -/
theorem isTube_carrier_solidTorus (T : Tube K) :
    IsEmbedding T.solidTorus ∧
      T.solidTorus '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} = K.carrier ∧
      range T.solidTorus ∈ 𝓝ˢ K.carrier := by
  have hcore : T.solidTorus '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} =
      K.carrier := by
    rw [← range_eq_carrier, ← T.range_circleTube_core 0]
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg (fun c => T.circleTube 0 (z, c)) (hw : (w : ℂ) = 0).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl⟩
  refine ⟨T.isEmbedding_solidTorus, hcore, ?_⟩
  refine mem_nhdsSet_iff_exists.2 ⟨_, T.isOpen_image_solidTorus, ?_, image_subset_range _ _⟩
  rw [← hcore]
  exact image_mono fun p (hp : (p.2 : ℂ) = 0) => by simp [hp]

end Knot.Tube

namespace Manifold3

/-- Fillings do not see how the underlying set of the filled space is written. -/
theorem isDehnFilling_congr_subset {M : Type*} [TopologicalSpace M] {S S' : Set M} (h : S = S')
    {T : Set M} {c : Circle → S} {c' : Circle → S'} (hc : ∀ u, (c u : M) = c' u) {W : Type*}
    [TopologicalSpace W]
    (hW : IsDehnFilling S (fun _ : Fin 1 => Subtype.val ⁻¹' T) (fun _ => c) W) :
    IsDehnFilling S' (fun _ : Fin 1 => Subtype.val ⁻¹' T) (fun _ => c') W := by
  subst h
  rwa [show c' = c from funext fun u => Subtype.ext (hc u).symm]

/-- Surgery along a tube of a knot is surgery along the solid torus of the tube. -/
theorem IsDehnSurgery.isDehnSurgeryAlong
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K} {p q : ℤ}
    {W : Type*} [TopologicalSpace W] (hpq : IsCoprime p q)
    (hW : IsDehnSurgery T (fun _ => p) (fun _ => q) W) :
    IsDehnSurgeryAlong T.solidTorus p q W := by
  obtain ⟨c, hc, hfill⟩ := hW
  have hext : T.exterior =
      (T.solidTorus '' {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    congrArg compl T.openTube_eq_image_solidTorus
  have hu : ∀ u : Circle,
      (c 0 u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T.solidTorus (IsDehnSurgeryAlong.slope p q u) := fun u => by
    have h : Circle.exp ((q : ℝ) * Complex.arg (u : ℂ)) = u ^ q := by
      rw [Circle.exp_intCast_mul, Circle.exp_arg]
    refine (hc 0 u).trans ?_
    show tubeCurve T 0 p q u = T.circleTube 0 (u ^ q, ((u ^ p : Circle) : ℂ))
    rw [← h, T.circleTube_exp]
    rfl
  refine ⟨T.isEmbedding_solidTorus, T.isOpen_image_solidTorus, hpq,
    fun u => ⟨T.solidTorus (IsDehnSurgeryAlong.slope p q u), hext.subset ?_⟩, fun _ => rfl, ?_⟩
  · exact (congrArg (· ∈ T.exterior) (hu u)).mp (c 0 u).2
  refine isDehnFilling_congr_subset hext (c := c 0) hu ?_
  rw [← T.boundaryTorus_eq_image_solidTorus]
  convert hfill using 2 with i i
  · rw [Subsingleton.elim i 0]
  · rw [Subsingleton.elim i 0]

end Manifold3

namespace Knot

/-- A space homeomorphic to a surgery on the unknot along a zero-framed tube that preserves
orientation has cyclic fundamental group at every base point. -/
theorem isCyclic_fundamentalGroup_of_unknot_surgery {U : Tube unknot.toSphere}
    (hU : U.IsZeroFramed) (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3))
    {p q : ℤ} {W : Type*} [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery U (fun _ => p) (fun _ => q) W) (x : W) :
    IsCyclic (FundamentalGroup W x) := by
  obtain ⟨e⟩ := Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery
    (isDehnSurgery_tube_zero_of_unknot_surgery hU hU' hW) x
  exact e.isCyclic.mpr inferInstance

section Oriented

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

universe u v

/-- If cyclic surgeries on knots other than torus knots are integral, a knot with a non-integral
surgery homeomorphic to the same surgery on the unknot is a torus knot. -/
theorem isTorusKnot_of_nonIntegralSurgery_homeomorph
    (hCGLS : ∀ (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (IsEmbedding ν ∧ ν '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} = K ∧
        range ν ∈ 𝓝ˢ K) → ¬ IsTorusKnot K → ∀ p q : ℤ, q ≠ 0 →
      ∀ (W : Type u) [TopologicalSpace W], Manifold3.IsDehnSurgeryAlong ν p q W →
      ∀ x : W, IsCyclic (FundamentalGroup W x) → q = 1 ∨ q = -1)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    {U : Tube unknot.toSphere} (hU : U.IsZeroFramed) {p q : ℤ} (hpq : IsCoprime p q) (hq : 2 ≤ q)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (f : M ≃ₜ N) : IsTorusKnot K.carrier := by
  have e₀ : (![p] : Fin 1 → ℤ) = fun _ => p := funext fun i => by fin_cases i; rfl
  have e₁ : (![q] : Fin 1 → ℤ) = fun _ => q := funext fun i => by fin_cases i; rfl
  rw [e₀, e₁] at hM hN
  have hM' := Manifold3.IsDehnSurgery.isDehnSurgeryAlong hpq
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hM)
  have hN' := Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hN
  have hUM := hN'.of_homeomorph f.symm
  obtain ⟨hpc, -⟩ := Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv
    (isDehnSurgery_tube_zero_of_unknot_surgery hU hN.2.1 hUM)
  obtain ⟨x⟩ : Nonempty M := inferInstance
  by_contra hK
  have := hCGLS _ _ T.isTube_carrier_solidTorus hK p q (by omega) M hM' x
    (isCyclic_fundamentalGroup_of_unknot_surgery hU hN.2.1 hUM x)
  omega

end Oriented

end Knot
