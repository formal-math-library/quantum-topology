/-
The solid torus does not grow.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Small
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle

/-!
# The solid torus

The solid torus is the 3-sphere less an open solid torus of revolution in space, so the rate of
every triangulation of it is at most zero.

## Main results

* `TuraevViro.upperGrowthRate_le_zero_solidTorus`
-/

noncomputable section

open Set Function Metric Topology
open Canon (SphereThree)
open scoped Manifold Real

namespace TuraevViro

/-- Every triangulation of the 3-sphere less the standard open solid torus of revolution, moved
into it by a scaled stereographic projection, grows at most at the rate zero. -/
private theorem upperGrowthRate_le_zero_sphere_compl {e : EuclideanSpace ℝ (Fin 3) → SphereThree}
    (he : IsOpenEmbedding e)
    (T : GluedTetrahedra ↥(e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ) :
    T.upperGrowthRate ≤ 0 := by
  have hman : TopManifold.IsTopologicalManifold 3 SphereThree :=
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1
      (TopManifold.isClosedManifold_sphere 3)).1
  have hbd : TopManifold.boundary 3 SphereThree = ∅ :=
    (TopManifold.isClosedManifold_sphere 3).boundary_eq_empty
  let U : TopologicalSpace.Opens SphereThree :=
    ⟨(TopManifold.boundary 3 SphereThree)ᶜ, by simp [hbd]⟩
  obtain ⟨μ⟩ : Nonempty (TopManifold.ROrientation ℤ 3
      ↥(TopManifold.boundary 3 SphereThree)ᶜ) := by
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3) (M := U)).1
      ⟨Manifold.Orientation.ofOther (Canon.orientedSphereThree.orientation.restrict U)⟩
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let : ChartedSpace (EuclideanHalfSpace 3) SphereThree := cs
  let B : Manifold3.BoundaryTori SphereThree 0 :=
    { torus := fun i => i.elim0
      isEmbedding := fun i => i.elim0
      disjoint := fun i => i.elim0
      iUnion_range := by rw [← TopManifold.boundary_eq_modelBoundary, hbd, iUnion_of_empty] }
  have h := upperGrowthRate_le_of_trivialCircle B μ he (by simp [hbd]) (A := 0)
    (fun T' => (GluedTetrahedra.upperGrowthRate_eq_zero_of_sphere B μ
      (Homeomorph.refl _) T').le.trans EReal.coe_zero.ge) T
  rwa [EReal.coe_zero] at h

/-- **The solid torus does not grow.** -/
theorem upperGrowthRate_le_zero_solidTorus
    (T : GluedTetrahedra (↥(closedBall (0 : ℂ) 1) × Circle)) : T.upperGrowthRate ≤ 0 := by
  set κ : ℝ := (√3)⁻¹ with hκ
  have hκ0 : κ ≠ 0 := by positivity
  set e : EuclideanSpace ℝ (Fin 3) → SphereThree := fun x => Canon.toSphereThree (κ • x) with he
  have heo : IsOpenEmbedding e :=
    Canon.isOpenEmbedding_toSphereThree.comp (Homeomorph.smulOfNeZero κ hκ0).isOpenEmbedding
  set S : Set SphereThree := (e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ with hSdef
  have hS : ∀ y : SphereThree, y ∈ S ↔ y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 3 / 4 := by
    have key : ∀ x : EuclideanSpace ℝ (Fin 3),
        (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1 ↔
          3 / 4 < (e x).1 0 ^ 2 + (e x).1 1 ^ 2 := by
      intro x
      have h3 : κ ^ 2 = 1 / 3 := by rw [hκ, inv_pow, Real.sq_sqrt (by norm_num), one_div]
      have hs : Canon.sqLength (κ • x) = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 3 := by
        simp only [Canon.sqLength, PiLp.smul_apply, smul_eq_mul, mul_pow, h3]
        ring
      have hρ := Real.sq_sqrt (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)
      have hρ0 := Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)
      set ρ := √(x 0 ^ 2 + x 1 ^ 2)
      have hval : (e x).1 0 ^ 2 + (e x).1 1 ^ 2 =
          12 * ρ ^ 2 / (ρ ^ 2 + x 2 ^ 2 + 3) ^ 2 := by
        show (2 * (κ • x) 0 / (Canon.sqLength (κ • x) + 1)) ^ 2 +
          (2 * (κ • x) 1 / (Canon.sqLength (κ • x) + 1)) ^ 2 = _
        rw [hs, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← hρ]
        have hd : ρ ^ 2 + x 2 ^ 2 + 3 ≠ 0 := by positivity
        field_simp
        rw [show (κ : ℝ) ^ 2 = 1 / 3 from h3]
        ring_nf
        rw [hρ]
        ring
      rw [hval, lt_div_iff₀ (by positivity)]
      have hd : 0 < ρ ^ 2 + x 2 ^ 2 + 3 := by positivity
      constructor <;> intro h
      · nlinarith [pow_lt_pow_left₀ (show ρ ^ 2 + x 2 ^ 2 + 3 < 4 * ρ by nlinarith) hd.le
          two_ne_zero]
      · have : ρ ^ 2 + x 2 ^ 2 + 3 < 4 * ρ := by
          refine (pow_lt_pow_iff_left₀ hd.le (by positivity) two_ne_zero).1 ?_
          nlinarith
        nlinarith
    intro y
    refine ⟨fun hy => ?_, fun hy ⟨x, hx, hxy⟩ => ?_⟩
    · by_contra hc
      have hne : y ≠ SphereThree.northPole := fun h => hc (by
        rw [h]; norm_num [Canon.SphereThree.northPole, Canon.SphereThree.mk'])
      have hr : e (κ⁻¹ • Canon.ofSphereThree y) = y := by
        simp only [he, smul_inv_smul₀ hκ0]
        exact Canon.toSphereThree_ofSphereThree hne
      exact hy ⟨_, (key _).2 (by rw [hr]; linarith), hr⟩
    · have := (key x).1 hx
      rw [hxy] at this
      linarith
  let c : ℂ → ℝ := fun p => √(1 - 3 / 4 * ‖p‖ ^ 2)
  have hc : ∀ p : closedBall (0 : ℂ) 1, c p ^ 2 = 1 - 3 / 4 * ‖(p : ℂ)‖ ^ 2 ∧ 0 < c p := fun p => by
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2)
    exact ⟨Real.sq_sqrt (by linarith), Real.sqrt_pos.2 (by linarith)⟩
  have hn : ∀ a : Circle, (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := fun a => by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have hp : ∀ p : ℂ, p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let Ψ : ↥(closedBall (0 : ℂ) 1) × Circle → ↥S := fun q =>
    ⟨SphereThree.mk' !₂[√3 / 2 * (q.1 : ℂ).re, √3 / 2 * (q.1 : ℂ).im, c q.1 * (q.2 : ℂ).re,
      c q.1 * (q.2 : ℂ).im] (by
        simp only [Matrix.cons_val]
        nlinarith [hn q.2, hp q.1, (hc q.1).1, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]),
      (hS _).2 (by
        have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 q.1.2)
        show (√3 / 2 * (q.1 : ℂ).re) ^ 2 + (√3 / 2 * (q.1 : ℂ).im) ^ 2 ≤ 3 / 4
        nlinarith [hp q.1, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])⟩
  have hΨc : Continuous Ψ := by
    refine ((Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      _)).subtype_mk _
    fin_cases i <;> simp [c] <;> fun_prop
  have h3 : √3 / 2 ≠ 0 := by positivity
  have hΨ : Bijective Ψ := by
    refine ⟨fun q q' h => ?_, fun y => ?_⟩
    · have h' : ∀ i, (Ψ q).1.1 i = (Ψ q').1.1 i := fun i => by rw [h]
      have e0 := mul_left_cancel₀ h3 (h' 0)
      have e1 := mul_left_cancel₀ h3 (h' 1)
      obtain ⟨p, a⟩ := q
      obtain ⟨p', a'⟩ := q'
      obtain rfl : p = p' := Subtype.ext (Complex.ext e0 e1)
      exact Prod.ext rfl (Circle.ext (Complex.ext (mul_left_cancel₀ (hc p).2.ne' (h' 2))
        (mul_left_cancel₀ (hc p).2.ne' (h' 3))))
    · have hy := (hS y.1).1 y.2
      set p : ℂ := ⟨2 / √3 * y.1.1 0, 2 / √3 * y.1.1 1⟩ with hpdef
      have hpn : ‖p‖ ^ 2 = 4 / 3 * (y.1.1 0 ^ 2 + y.1.1 1 ^ 2) := by
        rw [← hp, hpdef]
        show (2 / √3 * y.1.1 0) ^ 2 + (2 / √3 * y.1.1 1) ^ 2 = _
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
        ring
      have hpb : p ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg p), ← sq_le_one_iff_abs_le_one]
        linarith
      have hcp := hc ⟨p, hpb⟩
      have hsum := Canon.SphereThree.sq_sum_eq_one y.1
      have hw : (⟨y.1.1 2 / c p, y.1.1 3 / c p⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
        rw [Submonoid.unitSphere, ← SetLike.mem_coe]
        show _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        have := hcp.2
        field_simp
        linarith [hcp.1]
      refine ⟨(⟨p, hpb⟩, ⟨_, hw⟩), Subtype.ext (Subtype.ext ?_)⟩
      have hc0 : c p ≠ 0 := hcp.2.ne'
      ext i
      fin_cases i <;> simp [Ψ, SphereThree.mk', mul_div_cancel₀ _ hc0] <;>
        simp [hpdef] <;> field_simp
  let eS := hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hΨ)
  let T' : GluedTetrahedra ↥S := { T with homeo := T.homeo.trans eS }
  have hT : T.upperGrowthRate = T'.upperGrowthRate := by
    rw [T.upperGrowthRate_eq_upperRate_invariantSO3, T'.upperGrowthRate_eq_upperRate_invariantSO3]
    rfl
  rw [hT]
  exact upperGrowthRate_le_zero_sphere_compl heo T'

end TuraevViro

end
