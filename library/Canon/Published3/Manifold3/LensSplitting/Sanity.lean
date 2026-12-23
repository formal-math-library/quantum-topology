/-
Tests for the standard Heegaard splitting of a lens space.
-/
import Canon.Lemmas.HeegaardFloer.LensTorus
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting
import Canon.Manifold3.OrientedLensSpace.Sanity
import Canon.Published3.HeegaardFloer.GenusOneDiagrams
import Canon.Published3.Manifold3.LensSplitting
import Canon.Published3.Topology.CliffordTorus

/-!
# Tests for the standard splitting of a lens space

* For the projection of the sphere onto a smooth manifold that is a lens space the two solid tori
  form a Heegaard splitting of genus one.
* In `L(p, q)` the two circles make it a Heegaard diagram.  They meet in `p` points, and on the
  common torus they are the circles of the standard diagram of genus one.
* For the sphere itself the solid tori are those of the Clifford torus.
-/

namespace Published3.LensSplittingSanity

open Metric Set Topology Manifold3 FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- For the projection onto a lens space the two solid tori form a Heegaard splitting of genus
one. -/
theorem isHeegaardSplitting {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {p : ℕ} {q : ℤ}
    {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (h : IsLensSpaceProjection I p q π)
    (hp : 0 < p) : IsHeegaardSplitting 1 (lensLower π) (lensUpper π) := by
  obtain ⟨h1, h2, h3⟩ := h.isHeegaardSplitting hp
  exact ⟨union_comm _ _ ▸ h1, h3, h2⟩

/-! ### The sphere -/

/-- For the sphere, in real coordinates, the two solid tori are those of the Clifford torus. -/
theorem lensLower_complexCoordinates :
    lensLower complexCoordinates = cliffordLower ∧
      lensUpper complexCoordinates = cliffordUpper := by
  have h (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (i : Fin 2) :
      (x.1 i).re ^ 2 + (x.1 i).im ^ 2 = ‖x.1 i‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hi := IsOrientedLensSpace.Sanity.bijective_and_isLocalDiffeomorph_complexCoordinates.1
  constructor <;> ext y <;> obtain ⟨x, rfl⟩ := hi.2 y <;>
    have h1 := ComplexSphere.norm_sq_add x
  · rw [lensLower, hi.1.mem_set_image, mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change _ ↔ (x.1 0).re ^ 2 + (x.1 0).im ^ 2 ≤ 1 / 2
    rw [h]
    constructor <;> intro h2 <;> linarith
  · rw [lensUpper, hi.1.mem_set_image, mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change _ ↔ (x.1 1).re ^ 2 + (x.1 1).im ^ 2 ≤ 1 / 2
    rw [h]
    constructor <;> intro h2 <;> linarith

/-- For the sphere, in real coordinates, the circles are two coordinate circles of the Clifford
torus. -/
theorem lensCircle_complexCoordinates (u : Circle) :
    lensLowerCircle complexCoordinates u = cliffordTorusMap (u, 1) ∧
      lensUpperCircle complexCoordinates u = cliffordTorusMap (1, u) := by
  constructor <;> refine Subtype.ext (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [lensLowerCircle, lensUpperCircle, complexCoordinates, cliffordTorusMap,
      Real.sqrt_div_self]

/-! ### The lens space `L(p, q)` -/

variable {p : ℕ} {q : ℤ}

/-- The attaching circles of `L(p, q)` in terms of the points `(a, b) / √2`. -/
private theorem lensCircle_eq {M : Type*} (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M)
    (u : Circle) : lensLowerCircle π u = π (LensTorus.sphereTorusPoint u 1) ∧
      lensUpperCircle π u = π (LensTorus.sphereTorusPoint 1 u) := by
  constructor <;> refine congrArg π (ComplexSphere.ext ?_ ?_) <;>
    simp [LensTorus.sphereTorusPoint, div_eq_inv_mul]

/-- The solid tori and the circles form a Heegaard diagram of genus one of `L(p, q)`. -/
theorem isHeegaardDiagram [NeZero p] [T2Space (LensSpace p q)] (hq : IsCoprime (p : ℤ) q) :
    IsHeegaardDiagram 1 (lensLower (LensSpace.mk p q)) (lensUpper (LensSpace.mk p q))
      (fun _ => lensLowerCircle (LensSpace.mk p q))
      fun _ => lensUpperCircle (LensSpace.mk p q) := by
  rw [show (fun _ => lensLowerCircle (LensSpace.mk p q)) = LensTorus.lower p q from
      funext fun _ => funext fun u => (lensCircle_eq _ u).1,
    show (fun _ => lensUpperCircle (LensSpace.mk p q)) = LensTorus.upper p q from
      funext fun _ => funext fun u => (lensCircle_eq _ u).2]
  exact LensTorus.isHeegaardDiagram hq

/-- Two points of the torus `|z| = |w|` have one image in `L(p, q)` when a power of the generator
carries one to the other. -/
private theorem mk_sphereTorusPoint_eq_iff (a b a' b' : Circle) :
    LensSpace.mk p q (LensTorus.sphereTorusPoint a b) =
        LensSpace.mk p q (LensTorus.sphereTorusPoint a' b') ↔
      ∃ k : ℤ, a' = Circle.exp (2 * Real.pi / p) ^ k * a ∧
        b' = Circle.exp (2 * Real.pi / p) ^ (q * k) * b := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  rw [LensTorus.mk_eq_iff]
  refine exists_congr fun k => and_congr ?_ ?_
  · simp only [LensTorus.sphereTorusPoint, ComplexSphere.mk_zero]
    rw [← mul_div_assoc, div_left_inj' h2, ← Circle.coe_mul, Circle.coe_inj]
  · simp only [LensTorus.sphereTorusPoint, ComplexSphere.mk_one]
    rw [← mul_div_assoc, div_left_inj' h2, ← Circle.coe_mul, Circle.coe_inj]

/-- The two circles of `L(p, q)` meet in `p` points. -/
theorem ncard_inter (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) :
    (range (lensLowerCircle (LensSpace.mk p q)) ∩
      range (lensUpperCircle (LensSpace.mk p q))).ncard = p := by
  have : NeZero p := ⟨hp⟩
  have : T2Space (LensSpace p q) := LensTorus.t2Space_lensSpace
  have hζ : Circle.exp (2 * Real.pi / p) ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, Circle.exp_two_pi_div_pow_self]
  have h : range (lensLowerCircle (LensSpace.mk p q)) ∩
      range (lensUpperCircle (LensSpace.mk p q)) =
        lensLowerCircle (LensSpace.mk p q) '' {u | u ^ p = 1} := by
    ext y
    constructor
    · rintro ⟨⟨u, rfl⟩, v, hv⟩
      rw [(lensCircle_eq _ _).1, (lensCircle_eq _ _).2, mk_sphereTorusPoint_eq_iff] at hv
      obtain ⟨k, hk, -⟩ := hv
      refine ⟨u, ?_, rfl⟩
      rw [mem_ofPred_eq, hk, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, hζ,
        one_zpow]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, rfl⟩ := Circle.exists_zpow_exp_two_pi_div_eq hp hu
      refine ⟨⟨_, rfl⟩, Circle.exp (2 * Real.pi / p) ^ (-(q * k)), ?_⟩
      rw [(lensCircle_eq _ _).1, (lensCircle_eq _ _).2, mk_sphereTorusPoint_eq_iff]
      exact ⟨k, (mul_one _).symm, by rw [← zpow_add, add_neg_cancel, zpow_zero]⟩
  rw [h, ncard_image_of_injective _ ((isHeegaardDiagram hq).lower_isEmbedding 0).injective,
    ← Nat.card_coe_set_eq]
  refine (Nat.card_congr ?_).trans ((Nat.card_congr (rootsOfUnityCircleEquiv p).toEquiv).trans
    (Complex.card_rootsOfUnity p))
  exact {
    toFun u := rootsOfUnity.mkOfPowEq u.1 u.2
    invFun ζ := ⟨ζ.1, (mem_rootsOfUnity' p ζ.1).1 ζ.2⟩
    left_inv u := rfl
    right_inv ζ := Subtype.ext (Units.ext rfl) }

/-- On the common torus the two circles are those of the standard diagram of `L(p, q)`. -/
theorem exists_isEmbedding (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) :
    ∃ ι : AngleTorus → LensSpace p q, IsEmbedding ι ∧
      range ι = lensLower (LensSpace.mk p q) ∩ lensUpper (LensSpace.mk p q) ∧
      ∀ i u, ι ((lensDiagram p q hp hq).upper i u) = lensLowerCircle (LensSpace.mk p q) u ∧
        ι ((lensDiagram p q hp hq).lower i u) = lensUpperCircle (LensSpace.mk p q) u := by
  have : NeZero p := ⟨hp⟩
  have : T2Space (LensSpace p q) := LensTorus.t2Space_lensSpace
  have hζ : Circle.exp (2 * Real.pi / p) ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, Circle.exp_two_pi_div_pow_self]
  let κ : C(Circle × Circle, AngleTorus) :=
    ⟨fun w => AngleTorus.mk (w.1 ^ (-q) * w.2) (w.1 ^ (p : ℤ)), AngleTorus.continuous_mk
      ((continuous_fst.zpow _).mul continuous_snd) (continuous_fst.zpow _)⟩
  let g : C(Circle × Circle, LensSpace p q) :=
    ⟨fun w => LensSpace.mk p q (LensTorus.sphereTorusPoint w.1 w.2),
      LensTorus.isQuotientMap_mk.continuous.comp LensTorus.continuous_sphereTorusPoint⟩
  have hκ : Function.Surjective κ := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective y
    refine ⟨(Circle.exp (a / p), Circle.exp (a / p) ^ q * x), Prod.ext ?_ ?_⟩
    · change Circle.exp (a / p) ^ (-q) * (Circle.exp (a / p) ^ q * x) = x
      rw [zpow_neg, inv_mul_cancel_left]
    · change Circle.exp (a / p) ^ (p : ℤ) = Circle.exp a
      rw [← Circle.exp_zsmul, zsmul_eq_mul, Int.cast_natCast,
        mul_div_cancel₀ a (Nat.cast_ne_zero.2 hp)]
  have hfib : ∀ w w', κ w = κ w' ↔ g w = g w' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩
    rw [show g (a, b) = g (a', b') ↔ _ from mk_sphereTorusPoint_eq_iff a b a' b']
    constructor
    · intro h
      have h1 : a ^ (-q) * b = a' ^ (-q) * b' := congrArg Prod.fst h
      have h2 : a ^ (p : ℤ) = a' ^ (p : ℤ) := congrArg Prod.snd h
      obtain ⟨k, hk⟩ := Circle.exists_zpow_exp_two_pi_div_eq hp (ξ := a' / a) (by
        rw [div_pow, ← zpow_natCast, ← zpow_natCast, h2, div_self'])
      have ha : a' = Circle.exp (2 * Real.pi / p) ^ k * a := by rw [hk, div_mul_cancel]
      refine ⟨k, ha, ?_⟩
      rw [ha, mul_zpow, ← zpow_mul, mul_comm _ (a ^ (-q)), mul_assoc, mul_right_inj] at h1
      rw [h1, ← mul_assoc, ← zpow_add, show q * k + k * -q = 0 by ring, zpow_zero, one_mul]
    · rintro ⟨k, rfl, rfl⟩
      refine Prod.ext ?_ ?_
      · change a ^ (-q) * b = (Circle.exp (2 * Real.pi / p) ^ k * a) ^ (-q) *
          (Circle.exp (2 * Real.pi / p) ^ (q * k) * b)
        rw [mul_zpow, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, show k * -q + q * k = 0 by ring,
          zpow_zero, one_mul]
      · change a ^ (p : ℤ) = (Circle.exp (2 * Real.pi / p) ^ k * a) ^ (p : ℤ)
        rw [mul_zpow, ← zpow_mul, mul_comm k, zpow_mul, hζ, one_zpow, one_mul]
  have hκq : IsQuotientMap κ := κ.continuous.isClosedMap.isQuotientMap κ.continuous hκ
  have hfac : Function.FactorsThrough g κ := fun w w' h => (hfib w w').1 h
  have hι (w) : hκq.lift g hfac (κ w) = g w := DFunLike.congr_fun (hκq.lift_comp g hfac) w
  refine ⟨hκq.lift g hfac, ((hκq.lift g hfac).continuous.isClosedEmbedding
    fun x y h => ?_).isEmbedding, ?_, fun i u => ⟨?_, ?_⟩⟩
  · obtain ⟨w, rfl⟩ := hκ x
    obtain ⟨w', rfl⟩ := hκ y
    rw [hι, hι] at h
    exact (hfib w w').2 h
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨w, rfl⟩ := hκ x
      rw [hι]
      exact LensTorus.mk_sphereTorusPoint_mem w.1 w.2
    · intro hy
      obtain ⟨z, -, rfl⟩ := LensTorus.exists_point_eq hy
      exact ⟨κ (_, _), hι _⟩
  · rw [(lensCircle_eq _ u).1]
    exact (congrArg _ (Prod.ext (mul_one _).symm rfl :
      (lensDiagram p q hp hq).upper i u = κ (u, 1))).trans (hι (u, 1))
  · rw [(lensCircle_eq _ u).2]
    exact (congrArg _ (Prod.ext (show u = 1 ^ (-q) * u by simp) (one_zpow _).symm :
      (lensDiagram p q hp hq).lower i u = κ (1, u))).trans (hι (1, u))

end Published3.LensSplittingSanity
