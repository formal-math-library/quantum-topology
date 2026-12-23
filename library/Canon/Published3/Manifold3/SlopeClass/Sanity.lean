/-
Tests of the class of a slope in the first homology.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Manifold3.BoundaryTori.Sanity
import Canon.Published3.Manifold3.SlopeClass

/-!
# The class of a slope, tested

The class is additive in the slope, and its coordinates can be read off from maps to the circle. In
the solid torus `D² × S¹` it vanishes exactly for the multiples of the meridian.
-/

namespace Published3.SlopeClassSanity

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- The powers of `exp (2πt)` in the other form used for loops. -/
theorem exp_zpow (t : ℝ) (n : ℤ) :
    Circle.exp (2 * Real.pi * t) ^ n = Circle.exp (2 * Real.pi * (n * t)) := by
  rw [← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1
  ring

/-- The class of `p m + q l` is `p` times the class of `m` plus `q` times that of `l`. -/
theorem slopeClass_eq (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    slopeClass T i p q = p • slopeClass T i 1 0 + q • slopeClass T i 0 1 := by
  have h := FundamentalGroup.torus_eq_zpow_mul_zpow (T.isEmbedding i).continuous (1 : Circle) 1 p q
    (slopeLoop T i 1 0) (slopeLoop T i 0 1) (slopeLoop T i p q)
    (fun t => by simp [slopeLoop, BoundaryTori.curve])
    (fun t => by simp [slopeLoop, BoundaryTori.curve])
    (fun t => by simp [slopeLoop, BoundaryTori.curve, exp_zpow])
  simp only [slopeClass]
  rw [h, map_mul, map_zpow, map_zpow, ofMul_mul, ofMul_zpow, ofMul_zpow]

/-- The class is additive in the slope. -/
theorem slopeClass_add (T : BoundaryTori M k) (i : Fin k) (p q p' q' : ℤ) :
    slopeClass T i (p + p') (q + q') = slopeClass T i p q + slopeClass T i p' q' := by
  rw [slopeClass_eq, slopeClass_eq T i p q, slopeClass_eq T i p' q', add_smul, add_smul]
  abel

/-- The two directions of a slope have opposite classes. -/
theorem slopeClass_neg (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    slopeClass T i (-p) (-q) = -slopeClass T i p q := by
  rw [slopeClass_eq, slopeClass_eq T i p q, neg_smul, neg_smul, neg_add]

/-- A map to the circle that is the first coordinate on the torus sends the class of `p m + q l` to
`p`. -/
theorem lift_map_fst_slopeClass (T : BoundaryTori M k) (i : Fin k) (f : C(M, Circle))
    (hf : ∀ u v, f (T.torus i (u, v)) = u) (p q : ℤ) :
    Abelianization.lift ((Circle.fundamentalGroupEquiv (f (T.torus i (1, 1)))).toMonoidHom.comp
      (FundamentalGroup.map f _)) (slopeClass T i p q).toMul = Multiplicative.ofAdd p := by
  rw [slopeClass, toMul_ofMul, Abelianization.lift_apply_of]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((slopeLoop T i p q).map f.continuous)
    ⟨fun t => 2 * Real.pi * (p * t), by fun_prop⟩ (fun t => ?_) p).2 ?_
  · simp [slopeLoop, BoundaryTori.curve, hf, exp_zpow]
  · simp
    ring

/-- A map to the circle that is the second coordinate on the torus sends the class of `p m + q l` to
`q`. -/
theorem lift_map_snd_slopeClass (T : BoundaryTori M k) (i : Fin k) (f : C(M, Circle))
    (hf : ∀ u v, f (T.torus i (u, v)) = v) (p q : ℤ) :
    Abelianization.lift ((Circle.fundamentalGroupEquiv (f (T.torus i (1, 1)))).toMonoidHom.comp
      (FundamentalGroup.map f _)) (slopeClass T i p q).toMul = Multiplicative.ofAdd q := by
  rw [slopeClass, toMul_ofMul, Abelianization.lift_apply_of]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((slopeLoop T i p q).map f.continuous)
    ⟨fun t => 2 * Real.pi * (q * t), by fun_prop⟩ (fun t => ?_) q).2 ?_
  · simp [slopeLoop, BoundaryTori.curve, hf, exp_zpow]
  · simp
    ring

/-- A loop that factors through a simply connected space has the trivial class. -/
theorem fromPath_eq_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (g : C(Y, X)) {x : X} (γ : Path x x) (c : C(unitInterval, Y))
    (hc : c 1 = c 0) (hγ : ∀ t, γ t = g (c t)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := by
  obtain rfl : x = g (c 0) := γ.source.symm.trans (hγ 0)
  let δ : Path (c 0) (c 0) := ⟨c, rfl, hc⟩
  have hδ : γ = δ.map g.continuous := by
    ext t
    exact hγ t
  have h : (Path.Homotopic.Quotient.mk γ) = Path.Homotopic.Quotient.mk (Path.refl (g (c 0))) := by
    rw [hδ]
    exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic δ (Path.refl (c 0))).map g)
  rw [h]
  rfl

/-- **The solid torus** `D² × S¹`, with the boundary circle of the disc as meridian: the class of a
slope vanishes exactly for the multiples of the meridian. -/
theorem exists_slopeClass_solidTorus :
    ∃ T : BoundaryTori SolidTorus 1, ∀ p q : ℤ, slopeClass T 0 p q = 0 ↔ q = 0 := by
  obtain ⟨T, hT⟩ := exists_boundaryTori_solidTorus
  refine ⟨T, fun p q => ?_⟩
  have hx : ∀ u v : Circle, T.torus 0 (u, v) = SolidTorus.toComplexModel.symm
      (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩, v) := fun u v => by
    rw [Homeomorph.eq_symm_apply]
    exact Prod.ext (Subtype.ext (hT u v).1) (hT u v).2
  have hmer : slopeClass T 0 1 0 = 0 := by
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let g : C(Metric.closedBall (0 : ℂ) 1, SolidTorus) :=
      ⟨fun w => SolidTorus.toComplexModel.symm (w, 1), by fun_prop⟩
    let c : C(unitInterval, Metric.closedBall (0 : ℂ) 1) :=
      ⟨fun t => ⟨(Circle.exp (2 * Real.pi * t) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩, by fun_prop⟩
    rw [slopeClass, fromPath_eq_one g _ c (by simp [c]) fun t => ?_, map_one, ofMul_one]
    simp [slopeLoop, BoundaryTori.curve, hx, g, c]
  constructor
  · intro h
    let f : C(SolidTorus, Circle) := ⟨fun x => (SolidTorus.toComplexModel x).2, by fun_prop⟩
    have h1 := lift_map_snd_slopeClass T 0 f (fun u v => (hT u v).2) p q
    rw [h, toMul_zero, map_one] at h1
    exact h1.symm
  · rintro rfl
    rw [slopeClass_eq, hmer, smul_zero, zero_smul, add_zero]

end Published3.SlopeClassSanity
