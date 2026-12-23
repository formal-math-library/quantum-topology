/-
Tests for the stacking product and the bar involution of the skein module of a thickened surface
over formal power series.
-/
import Canon.Skein.FormalStackingBar
import Canon.Skein.StackingProductNegOne
import Canon.Lemmas.Skein.FormalSkeinAlgebra
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.StackingProductNegOne

/-!
# Tests for `Skein.SkeinAlgebra.formalStackingBar`

The first component, the stacking product.

* Links: the product of the classes of `γ` and `δ` is the class of the stack of `γ` above `δ`,
  a copy of `γ` at positive heights and a copy of `δ` at negative heights, and the product is
  the only bilinear map with these values.
* Algebra: it is the multiplication of the skein algebra; its classical limit `ħ = 0` is the
  stacking product of the skein module at `A = -1` (`Skein.SkeinAlgebra.stackingProductNegOne`).
* The torus: the classes of the curves of slopes `(1, 0)` and `(0, 1)` multiply to
  `A [(1, 1)] + A⁻¹ [(1, -1)]` in one order and to `A [(1, -1)] + A⁻¹ [(1, 1)]` in the other,
  and the two products are different.

The second component, the bar involution.

* Links: the class of `γ` goes to the class of the mirror image of `γ` in the surface of height
  zero; a combination `∑ c_i [γ_i]` goes to `∑ c̄_i [S γ_i]`, and the bar involution is the only
  antilinear map with these values.
* Scalars: it conjugates the coefficients of a series and keeps the variable `ħ`; it exchanges
  the parameter `A` and `A⁻¹`; on a Hausdorff surface it is not linear.
* It is an involution, fixes the unit and reverses the order of products; on the torus it fixes
  the classes of the slope curves and does not respect the order of products.
-/

namespace Skein.FormalStackingBarSanity

open scoped Manifold ContDiff
open PowerSeries SkeinAlgebra

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F)

/-! ### The stacking product -/

/-- The stacking product is the multiplication of the skein algebra of the surface over
`ℂ[[ħ]]` at the parameter `-exp (i ħ / 4)`. -/
theorem formalStackingBar_fst_apply [T2Space F]
    (x y : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).1 x y = x * y :=
  rfl

/-- **The stacking product of two links**: the product of the classes of the framed links `γ`
and `δ` is the class of a framed link made of a copy of `γ` at positive heights, its image under
`(x, h) ↦ (x, exp h)`, and of a copy of `δ` at negative heights, its image under
`(x, h) ↦ (x, -exp (-h))`: the link `γ` lies above the link `δ`. -/
theorem formalStackingBar_fst_mk [T2Space F] (γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = (fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
        (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)) ∧
      (formalStackingBar o).1
          (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ)
          (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter δ) =
        SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter L :=
  ⟨γ.stack δ, rfl, mk_mul_mk o _ _ γ δ⟩

/-- The stacking product is the only bilinear map which sends the classes of two framed links
to the class of the first stacked above the second. -/
theorem eq_formalStackingBar_fst_of_forall_mk [T2Space F]
    (m : SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₗ[PowerSeries ℂ]
      SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₗ[PowerSeries ℂ]
      SkeinAlgebra o (PowerSeries ℂ) formalParameter)
    (h : ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      m (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ)
          (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter δ) =
        (formalStackingBar o).1
          (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ)
          (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter δ)) :
    m = (formalStackingBar o).1 :=
  SkeinModule.hom_ext _ _ _ fun γ => SkeinModule.hom_ext _ _ _ fun δ => h γ δ

/-- The class of the empty link is a unit of the stacking product on both sides. -/
theorem formalStackingBar_fst_one [T2Space F] (x : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).1
        (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter ∅) x = x ∧
      (formalStackingBar o).1 x
        (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter ∅) = x :=
  ⟨one_mul x, mul_one x⟩

/-- The stacking product is associative. -/
theorem formalStackingBar_fst_assoc [T2Space F]
    (x y z : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).1 ((formalStackingBar o).1 x y) z =
      (formalStackingBar o).1 x ((formalStackingBar o).1 y z) :=
  mul_assoc x y z

/-- **The classical limit of the stacking product.**  The map from the skein module over
`ℂ[[ħ]]` at the parameter `-exp (i ħ / 4)` to the skein module over `ℂ` at `A = -1` which sets
`ħ = 0` in the coefficients and keeps the framed links carries the stacking product to the
stacking product at `A = -1`. -/
theorem exists_classicalLimit_formalStackingBar_fst [T2Space F] :
    ∃ σ : SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₛₗ[
        (constantCoeff : PowerSeries ℂ →+* ℂ)] SkeinAlgebra o ℂ (-1),
      (∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        σ (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter L) =
          SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) ∧
      ∀ x y, σ ((formalStackingBar o).1 x y) = stackingProductNegOne o (σ x) (σ y) :=
  ⟨FormalSkein.classicalLimit (thickenedOrientation o),
    FormalSkein.classicalLimit_mk (thickenedOrientation o),
    fun x y => (coeffChange_mul o _ _ x y).trans (stackingProductNegOne_apply o _ _).symm⟩

/-! ### The bar involution -/

include o in
/-- The points of the mirror image of a framed link `γ` of the thickened surface are the mirror
images `(x, -h)` of the points `(x, h)` of `γ`. -/
theorem coe_map_neg [T2Space F] (γ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((γ.map (Prod.map id Neg.neg) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      (fun p : F × ℝ => (p.1, -p.2)) '' (γ : Set (F × ℝ)) :=
  coe_map_heightMirror o γ

/-- **The bar involution on a link**: the class of the framed link `γ` goes to the class of a
framed link whose points are the mirror images `(x, -h)` of the points `(x, h)` of `γ`. -/
theorem formalStackingBar_snd_mk [T2Space F] (γ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((γ.map (Prod.map id Neg.neg) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
        (fun p : F × ℝ => (p.1, -p.2)) '' (γ : Set (F × ℝ)) ∧
      (formalStackingBar o).2
          (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ) =
        SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter
          (γ.map (Prod.map id Neg.neg)) := by
  refine ⟨coe_map_neg o γ, ?_⟩
  have h1 : (formalStackingBar o).2
      (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ) =
      Submodule.mapQ _ _ _ (SkeinModule.skeinSubmodule_neg_le_comap_mapRange
        (thickenedOrientation o) formalStackingBar.conj
        formalStackingBar.conj_formalParameter_inv)
      (SkeinModule.map (thickenedOrientation o) (-thickenedOrientation o) (PowerSeries ℂ)
        formalParameter (Prod.map id Neg.neg)
        (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ)) := rfl
  rw [h1, SkeinModule.map_mk (j := Prod.map id Neg.neg) contMDiff_heightMirror
    injective_heightMirror (preserves_heightMirror o)]
  exact (Submodule.mapQ_apply _ _ _ _).trans
    (congrArg Submodule.Quotient.mk (SkeinModule.mapRange_single_one _ _))

/-- **The bar involution is antilinear**: `(c • f)‾ = c̄ • f̄`, where the series `c̄` has the
complex conjugates of the coefficients of `c`, with the same powers of `ħ`. -/
theorem formalStackingBar_snd_smul [T2Space F] (c : PowerSeries ℂ)
    (x : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    ∃ c' : PowerSeries ℂ, (∀ n, coeff n c' = starRingEnd ℂ (coeff n c)) ∧
      (formalStackingBar o).2 (c • x) = c' • (formalStackingBar o).2 x :=
  ⟨PowerSeries.map (starRingEnd ℂ) c, fun n => coeff_map _ n c,
    map_smulₛₗ (formalStackingBar o).2 c x⟩

/-- The bar involution keeps the variable `ħ`: `(ħ • f)‾ = ħ • f̄`. -/
theorem formalStackingBar_snd_X_smul [T2Space F]
    (x : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).2 ((X : PowerSeries ℂ) • x) =
      (X : PowerSeries ℂ) • (formalStackingBar o).2 x := by
  refine (map_smulₛₗ (formalStackingBar o).2 X x).trans ?_
  rw [show formalStackingBar.conj X = (X : PowerSeries ℂ) from PowerSeries.map_X _]

/-- The bar involution conjugates the complex scalars: `(a • f)‾ = ā • f̄` for a complex number
`a`; for instance `(i • f)‾ = -i • f̄`. -/
theorem formalStackingBar_snd_C_smul [T2Space F] (a : ℂ)
    (x : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).2 ((C a : PowerSeries ℂ) • x) =
      (C (starRingEnd ℂ a) : PowerSeries ℂ) • (formalStackingBar o).2 x := by
  refine (map_smulₛₗ (formalStackingBar o).2 (C a) x).trans ?_
  rw [show formalStackingBar.conj (C a) = (C (starRingEnd ℂ a) : PowerSeries ℂ) from
    PowerSeries.map_C _ a]

/-- **The formula of the source**: the bar involution sends a combination `∑ c_i [γ_i]` of
classes of framed links to `∑ c̄_i [S γ_i]`, where `c̄_i` is the series `c_i` with conjugated
coefficients and `S γ_i` is the mirror image of `γ_i` under `S (x, h) = (x, -h)`. -/
theorem formalStackingBar_snd_sum [T2Space F] {ι : Type*} (s : Finset ι) (c : ι → PowerSeries ℂ)
    (γ : ι → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (formalStackingBar o).2 (∑ i ∈ s, c i •
        SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter (γ i)) =
      ∑ i ∈ s, PowerSeries.map (starRingEnd ℂ) (c i) •
        SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter
          ((γ i).map (Prod.map id Neg.neg)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, (formalStackingBar_snd_mk o (γ i)).2]
  rfl

/-- The bar involution is the only map, antilinear along the conjugation of the coefficients,
which sends the class of every framed link to the class of its mirror image. -/
theorem eq_formalStackingBar_snd_of_forall_mk [T2Space F]
    (g : SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₛₗ[formalStackingBar.conj]
      SkeinAlgebra o (PowerSeries ℂ) formalParameter)
    (h : ∀ γ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      g (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter γ) =
        SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter
          (γ.map (Prod.map id Neg.neg))) :
    g = (formalStackingBar o).2 := by
  ext x
  induction x using SkeinModule.induction_on with
  | hmk L => rw [h, (formalStackingBar_snd_mk o L).2]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

/-- **The bar involution is an involution**: `f̄̄ = f`. -/
theorem formalStackingBar_snd_snd [T2Space F] (x : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).2 ((formalStackingBar o).2 x) = x := by
  induction x using SkeinModule.induction_on with
  | hmk L =>
    rw [(formalStackingBar_snd_mk o L).2, (formalStackingBar_snd_mk o _).2]
    refine congrArg _ (FramedLink.ext ?_)
    rw [coe_map_neg o, coe_map_neg o, Set.image_image]
    simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx =>
    rw [map_smulₛₗ, map_smulₛₗ, hx]
    exact congrArg (· • x) (FormalConj.map_map r)

/-- The bar involution fixes the class of the empty link, the unit of the stacking product. -/
theorem formalStackingBar_snd_one [T2Space F] :
    (formalStackingBar o).2 (1 : SkeinAlgebra o (PowerSeries ℂ) formalParameter) = 1 := by
  rw [one_def, (formalStackingBar_snd_mk o ∅).2, FramedLink.map_empty]

/-- **The bar involution reverses the order of products**: `(f * g)‾ = ḡ * f̄`. -/
theorem formalStackingBar_snd_fst [T2Space F] (x y : SkeinAlgebra o (PowerSeries ℂ) formalParameter)
    :
    (formalStackingBar o).2 ((formalStackingBar o).1 x y) =
      (formalStackingBar o).1 ((formalStackingBar o).2 y) ((formalStackingBar o).2 x) := by
  change (formalStackingBar o).2 (x * y) = (formalStackingBar o).2 y * (formalStackingBar o).2 x
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [mk_mul_mk, (formalStackingBar_snd_mk o _).2, (formalStackingBar_snd_mk o L₁).2,
        (formalStackingBar_snd_mk o L₂).2, mk_mul_mk]
      exact congrArg _ (map_heightMirror_stack o L₁ L₂)
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
    | hsmul r y h => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, smul_mul_assoc, h]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, h₁, h₂]
  | hsmul r x h => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, mul_smul_comm, h]

/-- **The bar involution exchanges the parameter and its inverse**: `(A • f)‾ = A⁻¹ • f̄` and
`(A⁻¹ • f)‾ = A • f̄` for `A = -exp (i ħ / 4)`, as the mirror image exchanges the two smoothings
of a crossing. -/
theorem formalStackingBar_snd_formalParameter_smul [T2Space F]
    (x : SkeinAlgebra o (PowerSeries ℂ) formalParameter) :
    (formalStackingBar o).2 ((formalParameter : PowerSeries ℂ) • x) =
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) • (formalStackingBar o).2 x ∧
      (formalStackingBar o).2 (((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) • x) =
        (formalParameter : PowerSeries ℂ) • (formalStackingBar o).2 x := by
  refine ⟨(map_smulₛₗ (formalStackingBar o).2 _ x).trans ?_,
    (map_smulₛₗ (formalStackingBar o).2 _ x).trans ?_⟩
  · exact congrArg (· • (formalStackingBar o).2 x) FormalConj.map_formalParameter
  · exact congrArg (· • (formalStackingBar o).2 x) FormalConj.map_formalParameter_inv

/-- **The bar involution is not linear.**  On a Hausdorff surface, `(i • 1)‾ = -i • 1` is not
`i • 1̄ = i • 1`: the complex scalars are conjugated. -/
theorem formalStackingBar_snd_C_I_smul_one_ne [T2Space F] :
    (formalStackingBar o).2
        ((C Complex.I : PowerSeries ℂ) • (1 : SkeinAlgebra o (PowerSeries ℂ) formalParameter)) ≠
      (C Complex.I : PowerSeries ℂ) •
        (formalStackingBar o).2 (1 : SkeinAlgebra o (PowerSeries ℂ) formalParameter) := by
  rw [formalStackingBar_snd_C_smul, formalStackingBar_snd_one, Complex.conj_I]
  intro h
  have h1 : (C (-Complex.I) - C Complex.I : PowerSeries ℂ) •
      SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) formalParameter ∅ = 0 := by
    rw [sub_smul, ← one_def]
    exact sub_eq_zero.2 h
  have h2 := FormalSkein.constantCoeff_eq_zero_of_smul_mk_eq_zero (thickenedOrientation o) h1
  rw [map_sub, constantCoeff_C, constantCoeff_C] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h2
  simp [Complex.I_ne_zero] at h3

end General

/-! ### The torus -/

section Torus

open Surface

/-- **The stacking product on the torus.**  For `A = -exp (i ħ / 4)`, the class of the curve of
slope `(1, 0)` times the class of the curve of slope `(0, 1)` is `A [(1, 1)] + A⁻¹ [(1, -1)]`,
and in the other order the product is `A [(1, -1)] + A⁻¹ [(1, 1)]`. -/
theorem formalStackingBar_fst_torus :
    (formalStackingBar torusOrientation).1
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0))
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1)) =
      (formalParameter : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 1) +
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 (-1)) ∧
    (formalStackingBar torusOrientation).1
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1))
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0)) =
      (formalParameter : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 (-1)) +
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
          curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 1) :=
  ⟨FormalSkein.curveClass_torus_mul, FormalSkein.curveClass_torus_mul_swap⟩

/-- **The stacking product is not commutative**: on the torus the products of the classes of
the curves of slopes `(1, 0)` and `(0, 1)` in the two orders are different. -/
theorem formalStackingBar_fst_torus_ne :
    (formalStackingBar torusOrientation).1
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0))
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1)) ≠
      (formalStackingBar torusOrientation).1
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1))
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0)) :=
  FormalSkein.curveClass_torus_mul_ne

/-- **The bar involution on the torus**: it fixes the class of the curve of every coprime slope
`(p, q)`, the class of the vertical band over the curve between the heights `-1` and `1`, which
is its own mirror image. -/
theorem formalStackingBar_snd_curveClass_torus {p q : ℤ} (h : IsCoprime p q) :
    (formalStackingBar torusOrientation).2
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve p q)) =
      curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve p q) := by
  rw [curveClass_of_boundaryless, (formalStackingBar_snd_mk torusOrientation _).2]
  refine congrArg _ (FramedLink.ext ?_)
  rw [coe_map_neg torusOrientation,
    coe_ofSet_torusCurve_prod_Icc h (by norm_num : (-1 : ℝ) < 1)]
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, e⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hy, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  · rintro ⟨hx, ht⟩
    exact ⟨(x, -t), ⟨hx, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, by simp⟩

/-- **The bar involution does not respect the order of products**: on the torus, for the
classes `f` and `g` of the curves of slopes `(1, 0)` and `(0, 1)`, the element `(f * g)‾`,
which is `ḡ * f̄ = g * f`, is not `f̄ * ḡ = f * g`. -/
theorem formalStackingBar_snd_fst_torus_ne :
    (formalStackingBar torusOrientation).2 ((formalStackingBar torusOrientation).1
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0))
        (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1))) ≠
      (formalStackingBar torusOrientation).1
        ((formalStackingBar torusOrientation).2
          (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 1 0)))
        ((formalStackingBar torusOrientation).2
          (curveClass torusOrientation (PowerSeries ℂ) formalParameter (torusCurve 0 1))) := by
  rw [formalStackingBar_snd_fst, formalStackingBar_snd_curveClass_torus isCoprime_one_left,
    formalStackingBar_snd_curveClass_torus isCoprime_one_right]
  exact fun h => formalStackingBar_fst_torus_ne h.symm

end Torus

end Skein.FormalStackingBarSanity
