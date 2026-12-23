/-
Genus one with a rim: the surface is an annulus.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Waldhausen.GenusOne.TorusPlane
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Surface.ConjugacyProblem.Proofs.Double.Boundary
import Canon.Surface.ConjugacyProblem.Proofs.Double.Exists
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimClasses
import Canon.Surface.ConjugacyProblem.Proofs.Double.SmoothModel

/-!
# Genus one with a rim

When the double of a listed surface with a rim is a torus, the fold makes the group of the surface
abelian, and it is not trivial, as two discs glued along their rims make a sphere.  So the surface
is an annulus.

* `nonempty_homeomorph_annulus`: the annulus.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Manifold3 Canon
open scoped unitInterval Manifold ContDiff

namespace NormalSurfaces.Conjugacy

variable {A : ℕ → GenWord → Bool} {c : ℕ × List (List ℕ)} {z : DoubleCert}

/-- The group of a space of type `(1, 0, 0)` is abelian. -/
theorem mul_comm_of_isOfType_one {D : Type} [TopologicalSpace D] (hD : Surface.IsOfType D 1 0 0)
    (x : D) (a b : FundamentalGroup D x) : a * b = b * a := by
  obtain ⟨e⟩ := WaldhausenSphere.nonempty_torus_homeomorph hD
  obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective x
  let Φ := ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(Circle × Circle, D)) (p, q))
      (FundamentalGroup.map_homeomorph_bijective e (p, q))).symm).trans
    ((FundamentalGroup.prodMulEquiv p q).trans
      ((Circle.fundamentalGroupEquiv p).prodCongr (Circle.fundamentalGroupEquiv q)))
  exact Φ.injective ((map_mul Φ a b).trans ((mul_comm _ _).trans (map_mul Φ b a).symm))

/-- The double of a disc is simply connected. -/
theorem simplyConnectedSpace_of_disc (hM : TopManifold.IsTopologicalManifold 2 (tetrahedraSpace c))
    (h : rimPairs c ≠ []) (χ : tetrahedraSpace c ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    SimplyConnectedSpace (ListedDouble c) := by
  have := compactSpace_tetrahedraSpace (d := c)
  have hj := isGluedDouble_sideEmb hM h
  have hbd : ∀ x, x ∈ TopManifold.boundary 2 (tetrahedraSpace c) ↔ ‖(χ x : ℂ)‖ = 1 := fun x => by
    rw [← TopManifold.preimage_boundary χ, TopManifold.boundary_complexClosedBall]
    rfl
  let ht : tetrahedraSpace c → ℝ := fun x => Real.sqrt (1 - ‖(χ x : ℂ)‖ ^ 2)
  have hle : ∀ x, 0 ≤ 1 - ‖(χ x : ℂ)‖ ^ 2 := fun x => by
    nlinarith [mem_closedBall_zero_iff.1 (χ x).2, norm_nonneg (χ x : ℂ)]
  let cap : ℝ → tetrahedraSpace c → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun ε x =>
    if hε : ε ^ 2 = 1 then ⟨!₂[(χ x : ℂ).re, (χ x : ℂ).im, ε * ht x], by
      have h1 := Real.sq_sqrt (hle x)
      have h2 : ‖(χ x : ℂ)‖ ^ 2 = (χ x : ℂ).re ^ 2 + (χ x : ℂ).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three, ht, mul_pow, hε]
      nlinarith⟩
    else ⟨!₂[1, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
  have hval : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ x, (cap ε x : EuclideanSpace ℝ (Fin 3)) =
      !₂[(χ x : ℂ).re, (χ x : ℂ).im, ε * ht x] := fun ε hε x => by simp only [cap, dif_pos hε]
  have hcap : ∀ ε : ℝ, ε ^ 2 = 1 → Continuous (cap ε) := fun ε hε => by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, hval ε hε]
    fun_prop
  obtain ⟨s, hs₁, hs₂⟩ := exists_map_of_double hj ⟨cap 1, hcap 1 (by norm_num)⟩
    ⟨cap (-1), hcap (-1) (by norm_num)⟩ fun x hx => by
      apply Subtype.ext
      simp [hval, ht, (hbd x).1 hx]
  have hplus : ∀ x, s (sideEmb c false x) = cap 1 x := hs₁
  have hminus : ∀ x, s (sideEmb c true x) = cap (-1) x := hs₂
  have hinj : Injective s := by
    have key : ∀ (ε ε' : ℝ) x y, ε ^ 2 = 1 → ε' ^ 2 = 1 → cap ε x = cap ε' y →
        x = y ∧ (ε = ε' ∨ x ∈ TopManifold.boundary 2 (tetrahedraSpace c)) := by
      intro ε ε' x y hε hε' e
      have e' := congrArg Subtype.val e
      rw [hval ε hε, hval ε' hε'] at e'
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e'
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e'
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e'
      simp at e0 e1 e2
      have hxy : x = y := χ.injective (Subtype.ext (Complex.ext e0 e1))
      refine ⟨hxy, or_iff_not_imp_left.2 fun hne => (hbd x).2 ?_⟩
      subst hxy
      have h0 : ht x = 0 := by
        rcases mul_eq_zero.1 (show (ε - ε') * ht x = 0 by rw [sub_mul, e2, sub_self]) with h | h
        · exact absurd (sub_eq_zero.1 h) hne
        · exact h
      rw [Real.sqrt_eq_zero (hle x)] at h0
      nlinarith [norm_nonneg (χ x : ℂ)]
    intro u v e
    rcases eq_or_eq_of_double hj u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases eq_or_eq_of_double hj v with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hplus, hminus] at e <;>
      obtain ⟨rfl, h'⟩ := key _ _ _ _ (by norm_num) (by norm_num) e
    · rfl
    · exact eq_of_mem_boundary hj (h'.resolve_left (by norm_num))
    · exact (eq_of_mem_boundary hj (h'.resolve_left (by norm_num))).symm
    · rfl
  have hsurj : Surjective s := fun v => by
    have hv : ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere v, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hv
    simp [Fin.sum_univ_three] at hv
    set w : ℂ := ⟨(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1⟩
    have hw : ‖w‖ ^ 2 = 1 - (v : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w]
      linarith
    set x := χ.symm ⟨w, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg w])⟩ with hx
    have hht : ht x = |(v : EuclideanSpace ℝ (Fin 3)) 2| := by
      simp [ht, hx, hw, Real.sqrt_sq_eq_abs]
    rcases le_total 0 ((v : EuclideanSpace ℝ (Fin 3)) 2) with h2 | h2
    · refine ⟨sideEmb c false x, Subtype.ext ?_⟩
      rw [hplus, hval 1 (by norm_num), hht, abs_of_nonneg h2]
      ext k
      fin_cases k <;> simp [hx, w]
    · refine ⟨sideEmb c true x, Subtype.ext ?_⟩
      rw [hminus, hval (-1) (by norm_num), hht, abs_of_nonpos h2]
      ext k
      fin_cases k <;> simp [hx, w]
  have : CompactSpace (ListedDouble c) := isCompact_univ_iff.1 (hj.2.2.1 ▸
    (isCompact_range hj.1.continuous).union (isCompact_range hj.2.1.continuous))
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact (s.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective s ⟨hinj, hsurj⟩)).toHomotopyEquiv.simplyConnectedSpace

/-- **In genus one a surface with a rim is an annulus.** -/
theorem nonempty_homeomorph_annulus (hA : IsWordTest A) (hc : IsListedSurface c)
    (hz : checksDouble A c z = true) (hG : z.1.1 = 1) (h : rimPairs c ≠ []) :
    Nonempty (tetrahedraSpace c ≃ₜ Circle × I) := by
  have hM := hc.1
  have := hc.2.1
  have := compactSpace_tetrahedraSpace (d := c)
  simp only [checksDouble, Bool.and_eq_true] at hz
  have hD := isOfType_of_checksMarking hA hc hz.1
  rw [hG] at hD
  -- orientability, from a smooth model
  have hor : IsOrientableManifold 2 (tetrahedraSpace c) := by
    obtain ⟨-, -, P, Φ, -, -, -⟩ := exists_smoothModel hM (isGluedDouble_sideEmb hM h) hD
      (fun j => rimCircle hz.2 j) (injective_rimCircle hz.2) (disjoint_rimCircle hz.2)
      (iUnion_range_rimCircle_eq_boundary hM hz.2 h)
    have := Φ.isInducing.secondCountableTopology
    exact (Bridge.isOrientableManifold_of_isOrientableB_halfSpace
      ⟨Manifold.Orientation.ofOther P.orientation⟩).of_homeomorph Φ
  set j₀ : Fin z.2.2.1.length := ⟨0, length_pos_of_rimPairs hz.2 h⟩
  set p := rimCircle hz.2 j₀ 1
  have hp : p ∈ TopManifold.boundary 2 (tetrahedraSpace c) :=
    iUnion_range_rimCircle_eq_boundary hM hz.2 h ▸ mem_iUnion.2 ⟨j₀, mem_range_self 1⟩
  have hb : (manifoldBoundary 2 (tetrahedraSpace c)).Nonempty :=
    hM.boundary_eq_other ▸ ⟨p, hp⟩
  obtain ⟨q, hq, -⟩ := exists_fold (isGluedDouble_sideEmb hM h)
  -- the fold makes the group of the surface a part of that of the double
  have hinj : Injective (FundamentalGroup.map (sideEmb c false) p) :=
    FundamentalGroup.map_injective_of_comp_eq_id _ q (ContinuousMap.ext hq) p
  have hcomm : ∀ a b : FundamentalGroup (tetrahedraSpace c) p, a * b = b * a := fun a b =>
    hinj (by rw [map_mul, map_mul, mul_comm_of_isOfType_one hD])
  -- it is not trivial
  rcases subsingleton_or_nontrivial (FundamentalGroup (tetrahedraSpace c) p) with hsub | hnt
  · exfalso
    have hp' : PathConnectedSpace (tetrahedraSpace c) := by
      have := hM.toOther.locallyPathConnectedSpace
      exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have : SimplyConnectedSpace (tetrahedraSpace c) :=
      simply_connected_iff_loops_nullhomotopic.2 ⟨hp', fun y γ => by
        have : Subsingleton (FundamentalGroup (tetrahedraSpace c) y) :=
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (hp'.somePath p y)).toEquiv.symm.subsingleton
        exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
          (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))⟩
    obtain ⟨χ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hM.toOther hb
    have := simplyConnectedSpace_of_disc hM h χ
    obtain ⟨e⟩ := WaldhausenSphere.nonempty_torus_homeomorph hD
    have : SimplyConnectedSpace (Circle × Circle) := e.toHomotopyEquiv.simplyConnectedSpace
    have h1 := ((FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
      ((Circle.fundamentalGroupEquiv 1).prodCongr (Circle.fundamentalGroupEquiv 1))
        ).symm.toEquiv.subsingleton
    have h2 := congrArg (fun u => Multiplicative.toAdd u.1)
      (Subsingleton.elim (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) 1)
    simp at h2
  · exact (hor.nonempty_homeomorph_annulus_of_commute hb hcomm).map Homeomorph.symm

end NormalSurfaces.Conjugacy
