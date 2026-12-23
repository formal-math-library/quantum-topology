/-
Tests and examples for the Kauffman bracket skein module over formal power series.
-/
import Canon.Skein.FormalSkeinModule
import Canon.Skein.FormalParameter.Sanity
import Canon.Skein.SkeinModuleNegOne.Sanity

/-!
# Tests for `Skein.FormalSkeinModule`

* The parameter is `Skein.formalParameter`, the unit `A = -exp (i ħ / 4)` of `ℂ[[ħ]]`, whose
  values are tested with it: its inverse is `-exp (-i ħ / 4)`, both have the constant term `-1`,
  `A² = exp (i ħ / 2)`, and the loop value `-A² - A⁻²` is the series `-2 + ħ² / 4 - …` of
  `-2 cos (ħ / 2)`.
* The link with the skein module at a general parameter.  The underlying module of
  `K(M, -exp (i ħ / 4))` is `Skein.SkeinModule` over `ℂ[[ħ]]` at the unit `Skein.formalParameter`.
* The relations.  Isotopic framed links have the same class; `[L] = A [L₀] + A⁻¹ [L∞]` for every
  skein triple; `[L ⊔ O] = (-A² - A⁻²) [L]` for every union with a trivial framed knot; the
  classes of framed links span; the module is universal with these relations; a positive twist of
  the framing multiplies the class by `-A³ = exp (3 i ħ / 4)`.
* The specialisation at `ħ = 0`.  There is a surjective map to the skein module at `-1`, linear
  along the constant term, which sends the class of a framed link to its class and whose kernel
  consists of the multiples of `ħ`.  So no framed link of a Hausdorff manifold has class zero.
* Values.  For `ℝ³` and for the 3-sphere, a compact oriented 3-manifold, the module is free of
  rank one on the class of the empty link; in `ℝ³` a trivial framed knot is the multiple of the
  empty link by the series `-A² - A⁻²`, and by no series with another coefficient of `ħ²`.
* A thickened closed surface.  The module of a thickened surface is the underlying module of
  the skein algebra of the surface over `ℂ[[ħ]]` at the same parameter; for the torus, the
  classes of the annuli over two curves crossing once are not zero and have the product
  `-exp (i ħ / 4) [(z, z)] - exp (-i ħ / 4) [(z, z⁻¹)]`.
* What fails.  The crossing relation with coefficients of constant term `1`, in place of `-1`,
  fails for every skein triple of a Hausdorff manifold.  The crossing relation with `A` and
  `A⁻¹` exchanged fails for a kink of `ℝ³`.
-/

namespace Skein.FormalSkeinModuleSanity

open scoped Manifold ContDiff

noncomputable section

/-! ### The parameter

Three facts on `Skein.formalParameter` in the form used below. -/

section Parameter

/-- The squares of the parameter and of its inverse, as products: `A A = exp (i ħ / 2)` and
`A⁻¹ A⁻¹ = exp (-i ħ / 2)`. -/
theorem formalParameter_mul_self :
    (formalParameter : PowerSeries ℂ) * (formalParameter : PowerSeries ℂ) =
        PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) ∧
      ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ) := by
  refine ⟨by rw [← sq, formalParameter.sq_val], ?_⟩
  rw [formalParameter.inv_val, neg_mul_neg, PowerSeries.exp_mul_exp_eq_exp_add]
  congr 2
  ring

/-- The constant term of the inverse of the parameter is `-1`, as for the parameter. -/
theorem constantCoeff_inv_formalParameter :
    PowerSeries.constantCoeff ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = -1 := by
  rw [formalParameter.inv_val, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp

/-- The twist factor `-A³` of the parameter is `exp (3 i ħ / 4)`. -/
theorem neg_formalParameter_pow_three :
    -(formalParameter : PowerSeries ℂ) ^ 3 =
      PowerSeries.rescale (3 * (Complex.I / 4)) (PowerSeries.exp ℂ) := by
  rw [formalParameter.pow_val]
  norm_num

/-- The first coefficients of the loop value `-(A A + A⁻¹ A⁻¹)`: the constant term is `-2` and
the coefficient of `ħ²` is `1 / 4`. -/
theorem coeff_loopValue :
    PowerSeries.coeff 0 (-((formalParameter : PowerSeries ℂ) * (formalParameter : PowerSeries ℂ) +
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) = -2 ∧
      PowerSeries.coeff 2 (-((formalParameter : PowerSeries ℂ) * (formalParameter : PowerSeries ℂ) +
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))) = 1 / 4 := by
  have key := formalParameter.loop_value_coeffs
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at key
  have e : -((formalParameter : PowerSeries ℂ) * (formalParameter : PowerSeries ℂ) +
      ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) =
      -(formalParameter : PowerSeries ℂ) ^ 2 -
        ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2 := by
    ring
  rw [e]
  exact ⟨key.1, key.2.2⟩

end Parameter

/-! ### On every manifold -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The link with the skein module at a general parameter: the underlying type of
`K(M, -exp (i ħ / 4))` is the skein module of `M` over `ℂ[[ħ]]` at the unit
`Skein.formalParameter`, and the class of a framed link is its class there. -/
theorem carrier_eq_and_mk_eq (L : FramedLink I M) :
    ∃ h : (FormalSkeinModule o : Type _) = SkeinModule o (PowerSeries ℂ) formalParameter,
      cast h (FormalSkeinModule.mk o L) = SkeinModule.mk o (PowerSeries ℂ) formalParameter L :=
  ⟨rfl, rfl⟩

/-- The module structure of `K(M, -exp (i ħ / 4))` is that of the skein module: sums and
multiples by formal power series are the same. -/
theorem add_eq_and_smul_eq (r : PowerSeries ℂ)
    (x y : SkeinModule o (PowerSeries ℂ) formalParameter) :
    (show FormalSkeinModule o from x) + (show FormalSkeinModule o from y) =
        (x + y : SkeinModule o (PowerSeries ℂ) formalParameter) ∧
      r • (show FormalSkeinModule o from x) =
        (r • x : SkeinModule o (PowerSeries ℂ) formalParameter) :=
  ⟨rfl, rfl⟩

/-- Isotopic framed links have the same class. -/
theorem mk_eq_mk_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    FormalSkeinModule.mk o L = FormalSkeinModule.mk o L' :=
  SkeinModule.mk_eq_of_isotopic o (PowerSeries ℂ) formalParameter h

/-- The crossing relation: `[L] = A [L₀] + A⁻¹ [L∞]` for every skein triple, with
`A = -exp (i ħ / 4)` and `A⁻¹ = -exp (-i ħ / 4)`. -/
theorem mk_eq_of_isSkeinTriple {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    FormalSkeinModule.mk o Lp =
      (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) • FormalSkeinModule.mk o L0 +
        (-PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ)) •
          FormalSkeinModule.mk o Li :=
  SkeinModule.mk_skeinTriple o (PowerSeries ℂ) formalParameter h

/-- The trivial loop relation: `[L ⊔ O] = (-A² - A⁻²) [L]` for every union of a framed link with
a trivial framed knot, with `A² = exp (i ħ / 2)` and `A⁻² = exp (-i ħ / 2)`. -/
theorem mk_eq_of_isTrivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    FormalSkeinModule.mk o L' =
      (-(PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ))) •
          FormalSkeinModule.mk o L := by
  rw [← formalParameter_mul_self.1, ← formalParameter_mul_self.2, neg_smul]
  exact SkeinModule.mk_trivialUnion o (PowerSeries ℂ) formalParameter h

/-- The classes of framed links span the module. -/
theorem span_range_mk_eq_top :
    Submodule.span (PowerSeries ℂ) (Set.range (FormalSkeinModule.mk o)) = ⊤ :=
  SkeinModule.span_range_mk o (PowerSeries ℂ) formalParameter

/-- `K(M, -exp (i ħ / 4))` is the universal module over `ℂ[[ħ]]` with the two relations.  A
function on framed links with values in a module over `ℂ[[ħ]]` which is constant on isotopy
classes, satisfies the crossing relation at `A = -exp (i ħ / 4)` for every skein triple and the
trivial loop relation for every union with a trivial framed knot, is the composition of the
class map with exactly one linear map. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module (PowerSeries ℂ) N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) • f L0 +
        (-PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ)) • f Li)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = (-(PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ))) • f L) :
    ∃! g : FormalSkeinModule o →ₗ[PowerSeries ℂ] N, ∀ L, g (FormalSkeinModule.mk o L) = f L := by
  refine ModuleSanity.existsUnique_linearMap o (PowerSeries ℂ) formalParameter f hiso hskein
    (fun L L' h => ?_)
  rw [htriv L L' h, formalParameter_mul_self.1, formalParameter_mul_self.2, neg_smul]

/-- The convention of the smoothings: a positive twist of the framing multiplies the class of a
framed link by `-A³ = exp (3 i ħ / 4)`. -/
theorem mk_framingTwist [T2Space M] {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    FormalSkeinModule.mk o L' =
      PowerSeries.rescale (3 * (Complex.I / 4)) (PowerSeries.exp ℂ) •
        FormalSkeinModule.mk o L := by
  rw [← neg_formalParameter_pow_three, neg_smul]
  exact ModuleSanity.mk_framingTwist o (PowerSeries ℂ) formalParameter h

/-- The specialisation at `ħ = 0`.  There is a map from `K(M, -exp (i ħ / 4))` to the skein
module `K(M, -1)`, linear along the constant term `ℂ[[ħ]] → ℂ`, which sends the class of every
framed link to its class, is surjective, and whose kernel consists of the multiples of `ħ`. -/
theorem exists_specialization [T2Space M] :
    ∃ σ : FormalSkeinModule o →ₛₗ[(PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ)]
        SkeinModuleNegOne o,
      (∀ L : FramedLink I M, σ (FormalSkeinModule.mk o L) = SkeinModuleNegOne.mk o L) ∧
      Function.Surjective σ ∧
      ∀ x, σ x = 0 ↔ ∃ y, x = (PowerSeries.X : PowerSeries ℂ) • y :=
  formalParameter.exists_classicalLimit o

/-- On a Hausdorff manifold no framed link has class zero in `K(M, -exp (i ħ / 4))`; in
particular the class of the empty link is not zero, and the module is not zero. -/
theorem mk_ne_zero [T2Space M] (L : FramedLink I M) : FormalSkeinModule.mk o L ≠ 0 := by
  obtain ⟨σ, hmk, -, -⟩ := exists_specialization o
  intro h
  have h1 := hmk L
  rw [h, map_zero] at h1
  exact SkeinModuleNegOneSanity.mk_ne_zero o L h1.symm

/-- The crossing relation with coefficients of constant term `1` fails: on a Hausdorff manifold,
`[L] ≠ a [L₀] + b [L∞]` for every skein triple and all series `a` and `b` with constant term
`1`, such as `exp (i ħ / 4)` and `exp (-i ħ / 4)`. -/
theorem mk_ne_smul_add_smul_of_isSkeinTriple [T2Space M] {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) {a b : PowerSeries ℂ}
    (ha : PowerSeries.constantCoeff a = 1) (hb : PowerSeries.constantCoeff b = 1) :
    FormalSkeinModule.mk o Lp ≠
      a • FormalSkeinModule.mk o L0 + b • FormalSkeinModule.mk o Li := by
  obtain ⟨σ, hmk, -, -⟩ := exists_specialization o
  intro heq
  have h1 := congrArg σ heq
  rw [map_add, map_smulₛₗ, map_smulₛₗ, hmk, hmk, hmk, ha, hb, one_smul, one_smul] at h1
  exact SkeinModuleNegOneSanity.mk_ne_add_of_isSkeinTriple o h h1

end General

/-! ### Values in `ℝ³` and in the 3-sphere -/

section Values

/-- `K(ℝ³, -exp (i ħ / 4))` is free of rank one over `ℂ[[ħ]]` on the class of the empty link:
there is a linear equivalence with `ℂ[[ħ]]` which sends the class of the empty link to `1`, and
the class of every trivial framed knot to the loop value `-exp (i ħ / 2) - exp (-i ħ / 2)`. -/
theorem exists_linearEquiv_euclidean :
    ∃ e : FormalSkeinModule (Manifold.Orientation.euclidean 3) ≃ₗ[PowerSeries ℂ] PowerSeries ℂ,
      e (FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) ∅) = 1 ∧
      ∀ O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O →
          e (FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) O) =
            -(PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) +
              PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ)) := by
  obtain ⟨e, he⟩ : ∃ e : FormalSkeinModule (Manifold.Orientation.euclidean 3) ≃ₗ[PowerSeries ℂ]
      PowerSeries ℂ, e (FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) ∅) = 1 :=
    ModuleSanity.exists_linearEquiv_euclidean (PowerSeries ℂ) formalParameter
  refine ⟨e, he, fun O hO => ?_⟩
  rw [mk_eq_of_isTrivialUnion _ hO, map_smul, he, smul_eq_mul, mul_one]

/-- The loop value in `ℝ³`.  If the class of a trivial framed knot of `ℝ³` is the multiple of the
class of the empty link by a series `c`, then `c = -2 + ħ² / 4 - …`: its constant term is `-2`
and its coefficient of `ħ²` is `1 / 4`. -/
theorem coeff_of_mk_trivialKnot_eq_smul {O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hO : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O) {c : PowerSeries ℂ}
    (hc : FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) O =
      c • FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) ∅) :
    PowerSeries.coeff 0 c = -2 ∧ PowerSeries.coeff 2 c = 1 / 4 := by
  obtain ⟨e, he, hloop⟩ := exists_linearEquiv_euclidean
  have h1 := congrArg e hc
  rw [hloop O hO, map_smul, he, smul_eq_mul, mul_one, ← formalParameter_mul_self.1,
    ← formalParameter_mul_self.2] at h1
  rw [← h1]
  exact coeff_loopValue

/-- The parameter is told from its inverse.  Take a skein triple of `ℝ³` made of a framed knot
with one crossing, a kink, whose first smoothing is isotopic to two trivial framed knots side by
side and whose second smoothing is isotopic to one trivial framed knot.  Then the crossing
relation with `A` and `A⁻¹` exchanged fails: the class of the kink is not
`A⁻¹ [K₀] + A [K∞]`. -/
theorem mk_ne_exchanged_of_kink {K K0 Ki O O' O₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki)
    (hO : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O)
    (hO' : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O')
    (hO₂ : IsTrivialUnion (Manifold.Orientation.euclidean 3) O' O₂)
    (h0 : K0.IsotopicB O₂) (hi : Ki.IsotopicB O) :
    FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) K ≠
      (-PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ)) •
          FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) K0 +
        (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) •
          FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) Ki := by
  obtain ⟨e, he, hloop⟩ := exists_linearEquiv_euclidean
  set a : PowerSeries ℂ := -PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ) with ha
  set b : PowerSeries ℂ := -PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ) with hb
  set d : PowerSeries ℂ := -(PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) +
    PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ)) with hd
  have hKi : e (FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) Ki) = d := by
    rw [mk_eq_mk_of_isotopic _ hi, hloop O hO]
  have hK0 : e (FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) K0) = d * d := by
    rw [mk_eq_mk_of_isotopic _ h0, mk_eq_of_isTrivialUnion _ hO₂, map_smul, hloop O' hO',
      smul_eq_mul]
  intro heq
  rw [mk_eq_of_isSkeinTriple _ h] at heq
  have h1 := congrArg e heq
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hK0, hKi] at h1
  simp only [smul_eq_mul] at h1
  have h2 : (a - b) * (d * (d - 1)) = 0 := by linear_combination h1
  have hab : a - b ≠ 0 := by
    intro h0
    have h3 := congrArg (PowerSeries.coeff 1) h0
    rw [map_sub, ha, hb, map_neg, map_neg, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_zero] at h3
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one] at h3
    exact Complex.I_ne_zero (by linear_combination -2 * h3)
  have hd0 : PowerSeries.coeff 0 d = -2 := by
    rw [hd, ← formalParameter_mul_self.1, ← formalParameter_mul_self.2]
    exact coeff_loopValue.1
  have hdne : d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd0
    norm_num at hd0
  have hd1 : d - 1 ≠ 0 := by
    intro h0
    have h3 := congrArg (PowerSeries.coeff 0) h0
    rw [map_sub, hd0, PowerSeries.coeff_zero_one, map_zero] at h3
    norm_num at h3
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hab h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hdne h4
    · exact hd1 h4

/-- Such a kink exists in `ℝ³`: there is a skein triple whose first link is a framed knot and
for which the crossing relation with `A` and `A⁻¹` exchanged fails. -/
theorem exists_mk_ne_exchanged :
    ∃ K K0 Ki : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki ∧
      Nat.card (ConnectedComponents (K : Set (EuclideanSpace ℝ (Fin 3)))) = 1 ∧
      FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) K ≠
        (-PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ)) •
            FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) K0 +
          (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) •
            FormalSkeinModule.mk (Manifold.Orientation.euclidean 3) Ki := by
  obtain ⟨K, K0, Ki, O, O', O₂, h, hK, -, -, hO, hO', hO₂, h0, hi⟩ :=
    ModuleSanity.exists_isSkeinTriple_knot
  exact ⟨K, K0, Ki, h, hK, mk_ne_exchanged_of_kink h hO hO' hO₂ h0 hi⟩

/-- Trivial framed knots of `ℝ³` exist, so that the tests on the loop value are not empty. -/
theorem exists_isTrivialUnion_euclidean :
    ∃ O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O := by
  obtain ⟨O, -, hO⟩ := ModuleSanity.exists_isTrivialUnion_empty
    (o := Manifold.Orientation.euclidean 3) isOrientedBall_id
  exact ⟨O, hO⟩

/-- A compact oriented 3-manifold.  For the 3-sphere, the unit sphere of `ℝ⁴` with either
orientation, `K(S³, -exp (i ħ / 4))` is free of rank one over `ℂ[[ħ]]`: there is a linear
equivalence with `ℂ[[ħ]]` which sends the class of the empty link to `1`. -/
theorem exists_linearEquiv_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ e : FormalSkeinModule o ≃ₗ[PowerSeries ℂ] PowerSeries ℂ,
      e (FormalSkeinModule.mk o ∅) = 1 :=
  ModuleSanity.exists_linearEquiv_sphere (PowerSeries ℂ) formalParameter o

/-- The 3-sphere, with an orientation: for some orientation of the unit sphere of `ℝ⁴` there is a
linear equivalence of `K(S³, -exp (i ħ / 4))` with `ℂ[[ħ]]` which sends the class of the empty
link to `1`. -/
theorem exists_orientation_linearEquiv_sphere :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : FormalSkeinModule o ≃ₗ[PowerSeries ℂ] PowerSeries ℂ),
      e (FormalSkeinModule.mk o ∅) = 1 := by
  obtain ⟨o⟩ := ModuleSanity.nonempty_orientation_sphere
  obtain ⟨e, he⟩ := exists_linearEquiv_sphere o
  exact ⟨o, e, he⟩

end Values

/-! ### The thickening of a closed surface -/

section Thickened

/-- A thickened surface.  For an oriented surface `F`, the underlying type of
`K(F × ℝ, -exp (i ħ / 4))` is that of the Kauffman bracket skein algebra of `F` over `ℂ[[ħ]]` at
the unit `Skein.formalParameter`, with the same classes of framed links, and so the module is an
algebra under stacking. -/
theorem carrier_eq_skeinAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ h : (FormalSkeinModule (thickenedOrientation o) : Type _) =
        (KauffmanBracketSkeinAlgebra o (PowerSeries ℂ) formalParameter : Type _),
      cast h (FormalSkeinModule.mk (thickenedOrientation o) L) =
        KauffmanBracketSkeinAlgebra.mk o (PowerSeries ℂ) formalParameter L :=
  ⟨rfl, rfl⟩

/-- The torus, a closed surface.  The thickened torus `(Circle × Circle) × ℝ` has framed links
which are the vertical annuli of heights `[-1, 1]` over the curves `{(z, 1)}`, `{(1, z)}`,
`{(z, z)}` and `{(z, z⁻¹)}`.  In `K((Circle × Circle) × ℝ, -exp (i ħ / 4))`, read as the skein
algebra of the torus, the class of the first times the class of the second is
`-exp (i ħ / 4) [(z, z)] - exp (-i ħ / 4) [(z, z⁻¹)]`, and in the opposite order the product is
`-exp (i ħ / 4) [(z, z⁻¹)] - exp (-i ħ / 4) [(z, z)]`.  None of the four classes is zero. -/
theorem exists_torus_mk_mul_mk :
    ∃ (L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (h : (FormalSkeinModule (thickenedOrientation Surface.torusOrientation) : Type _) =
        (KauffmanBracketSkeinAlgebra Surface.torusOrientation (PowerSeries ℂ) formalParameter :
          Type _)),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) L₁) *
          cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) L₂) =
        (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) •
            cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) Lp) +
          (-PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ)) •
            cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) Lm) ∧
      cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) L₂) *
          cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) L₁) =
        (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) •
            cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) Lm) +
          (-PowerSeries.rescale (-(Complex.I / 4)) (PowerSeries.exp ℂ)) •
            cast h (FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) Lp) ∧
      FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) L₁ ≠ 0 ∧
      FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) L₂ ≠ 0 ∧
      FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) Lp ≠ 0 ∧
      FormalSkeinModule.mk (thickenedOrientation Surface.torusOrientation) Lm ≠ 0 := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩ := KauffmanBracketSkeinAlgebraSanity.exists_torus_links
  have k₁ := KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus (PowerSeries ℂ) formalParameter
    h₁ h₂ hp hm
  have k₂ := KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus_swap (PowerSeries ℂ)
    formalParameter h₁ h₂ hp hm
  rw [formalParameter.inv_val] at k₁ k₂
  exact ⟨L₁, L₂, Lp, Lm, rfl, h₁, h₂, hp, hm, k₁, k₂, mk_ne_zero _ L₁, mk_ne_zero _ L₂,
    mk_ne_zero _ Lp, mk_ne_zero _ Lm⟩

end Thickened

end

end Skein.FormalSkeinModuleSanity
