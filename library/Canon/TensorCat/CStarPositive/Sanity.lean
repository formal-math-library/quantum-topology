import Canon.TensorCat.CStarPositive
import Canon.TensorCat.UnitaryModule
import Canon.TensorCat.Witnesses.SignTwist
import Canon.TensorCat.Witnesses.UnitaryRepSqrt
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.MatrixPoint
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Lemmas.TensorCat.SwapPair
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tests for C*-positive daggers

Example: the adjoint of linear maps between finite-dimensional Hilbert spaces, the dagger with
`⟪f x, y⟫ = ⟪x, f† y⟫`, is C*-positive, `g` being the square root of the positive operator
`f† ∘ f`. The unitary representations of a finite group, with the adjoint of intertwiners, are a
unitary fusion category with several simple objects and a C*-positive dagger.
Non-example: the adjoint twisted by the sign `(-1) ^ v₂ (dim X)` of source and target is a dagger
on finite-dimensional Hilbert spaces that satisfies the other laws of a unitary fusion category,
since the sign is multiplicative, and is not C*-positive: for a nonzero map `f` from a line to a
plane `f† ∘ f` is a negative multiple of the identity. So C*-positivity does not follow from the
other laws of `TensorCat.IsUnitaryFusion`. The same in the smallest case: the category of two
isomorphic lines whose dagger is conjugation, multiplied by `-1` between the two lines, has
`f† ∘ f = 0` only for `f = 0` and is not C*-positive.
A second law is not implied either: one object whose endomorphisms are the pairs of complex
numbers, with the dagger that conjugates and swaps the entries, is C*-positive and has
`f† ∘ f = 0` for `f = (1, 0)`.
Nor is the square root of `f† ∘ f` asked for: one object whose endomorphisms are the complex
`2 × 2` matrices, with the adjoint of an indefinite form, is C*-positive, and some `f† ∘ f` there is
not the square of an endomorphism.
Properties: C*-positivity may be asked of `f ∘ f†` instead; it is inherited along full and
faithful dagger functors; the dagger of a unitary fusion category is C*-positive; and, the
property for which it is asked, in a fusion category with a C*-positive dagger `f† ∘ f` is a
non-negative multiple of the identity for every morphism `f` out of a simple object, and when the
dagger is proper it vanishes only for `f = 0`, so the Hermitian forms on these morphism spaces are
positive definite, which fails for the sign-twisted adjoint.
-/

namespace TensorCat.CStarPositiveSanity

open CategoryTheory MonoidalCategory DaggerCategory FurtherNotions

/-- The adjoint of linear maps between finite-dimensional Hilbert spaces is a C*-positive dagger:
for the dagger with `⟪f x, y⟫ = ⟪x, f† y⟫`, every `f† ∘ f` is a positive operator and `g` is its
square root. -/
theorem exists_inner_dagger_eq_and_isCStarPositive :
    ∃ D : DaggerCategory FdHilb,
      (∀ {X Y : FdHilb} (f : X ⟶ Y) (x : X) (y : Y),
        inner ℂ (f x) y = inner ℂ x (D.dagger f y)) ∧
        @IsCStarPositive FdHilb _ _ _ D := by
  refine ⟨FdHilb.adjointDagger, fun f x y => (FdHilb.adjoint_inner_right f x y).symm,
    fun X Y f => ?_⟩
  obtain ⟨g, hg, h, -⟩ := FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute f
  refine ⟨g, ?_⟩
  change f ≫ FdHilb.adjoint f = g ≫ FdHilb.adjoint g
  rw [hg, h]

/-- A unitary fusion category with several simple objects whose dagger is C*-positive: the
unitary representations of a finite group on finite-dimensional Hilbert spaces, with the adjoint
of intertwiners. The positive square root of `f† ∘ f` is an intertwiner because `f† ∘ f` is
one. -/
theorem exists_dagger_eq_adjoint_and_isCStarPositive_unitaryRep (G : Type) [Group G]
    [Finite G] :
    ∃ D : DaggerCategory (UnitaryRep G),
      (∀ {X Y : UnitaryRep G} (f : X ⟶ Y), D.dagger f = UnitaryRep.adjoint f) ∧
        @IsUnitaryFusion (UnitaryRep G) _ _ _ _ _ D ∧
          @IsCStarPositive (UnitaryRep G) _ _ _ D := by
  let D : DaggerCategory (UnitaryRep G) :=
    { dagger := UnitaryRep.adjoint
      dagger_comp := UnitaryRep.adjoint_comp
      dagger_dagger := UnitaryRep.adjoint_adjoint }
  exact ⟨D, fun _ => rfl,
    { eq_zero_of_dagger_comp_self := UnitaryRep.eq_zero_of_adjoint_comp_self
      exists_comp_dagger_eq := UnitaryRep.exists_comp_adjoint_eq
      dagger_tensorHom := UnitaryRep.adjoint_tensorHom
      dagger_associator := UnitaryRep.adjoint_associator_hom
      dagger_leftUnitor := UnitaryRep.adjoint_leftUnitor_hom
      dagger_rightUnitor := UnitaryRep.adjoint_rightUnitor_hom },
    fun _ _ f => UnitaryRep.exists_comp_adjoint_eq f⟩

/-- C*-positivity does not follow from the other laws of a unitary fusion category: that
`f† ∘ f = 0` only for `f = 0`, that the dagger respects the tensor product, and that the associator
and the unitors are unitary. The adjoint of finite-dimensional Hilbert spaces multiplied by the
signs of source and target, where the sign of `X` is `-1` to the power of the exponent of `2` in
`dim X`, so that `⟪x, f† y⟫ = sign X * sign Y * ⟪f x, y⟫`, is a dagger that satisfies these laws and
is not C*-positive: for a nonzero map `f` from a line to a plane, `f† ∘ f` is a negative multiple of
the identity of the line, and no `g† ∘ g` on the line is negative. -/
theorem exists_isProperMonoidalDagger_and_not_isCStarPositive :
    ∃ D : DaggerCategory FdHilb,
      (∀ {X Y : FdHilb} (f : X ⟶ Y) (x : X) (y : Y),
        inner ℂ x (D.dagger f y) =
          ((-1) ^ padicValNat 2 (Module.finrank ℂ X) *
            (-1) ^ padicValNat 2 (Module.finrank ℂ Y)) * inner ℂ (f x) y) ∧
        @IsProperMonoidalDagger FdHilb _ _ _ _ D ∧ ¬ @IsCStarPositive FdHilb _ _ _ D := by
  refine ⟨FdHilb.signTwistedDagger, fun {X Y} f x y => ?_,
    isProperMonoidalDagger_signTwistedDagger, fun h => ?_⟩
  · change inner ℂ x ((FdHilb.sgn X * FdHilb.sgn Y) • FdHilb.adjoint f y) = _
    rw [inner_smul_right, FdHilb.adjoint_inner_right]
    rfl
  · obtain ⟨X, Y, f, hf⟩ := FdHilb.exists_comp_signTwistedDagger_ne
    obtain ⟨g, hg⟩ := h f
    exact hf g hg

/-- The two lines: every morphism is a complex number, composition is multiplication, and the
dagger is conjugation multiplied by the signs of source and target, the sign being `-1` for the
negative line and `1` for the positive one. -/
theorem signedLine_comp_and_dagger {a b c : SignedLine} (f : a ⟶ b) (g : b ⟶ c) :
    SignedLine.toComplex (f ≫ g) = SignedLine.toComplex f * SignedLine.toComplex g ∧
      SignedLine.toComplex (dagger f) =
        (if a.neg then -1 else 1) * (if b.neg then -1 else 1) *
          starRingEnd ℂ (SignedLine.toComplex f) :=
  ⟨rfl, rfl⟩

/-- In the two lines with the sign-twisted conjugation, the morphism `1` from the positive to the
negative line has `f† ∘ f = -1`. -/
theorem signedLine_comp_dagger_self :
    SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1 ≫
      dagger (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1)) = -1 := by
  rw [SignedLine.comp_dagger_self]
  have h1 : SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1) = 1 := rfl
  simp [SignedLine.sign, h1]

/-- The two lines with the sign-twisted conjugation are not C*-positive: for the morphism `1` from
the positive to the negative line, `f† ∘ f = -1`, and `g† ∘ g = |g|²` on the positive line. -/
theorem not_isCStarPositive_signedLine : ¬ IsCStarPositive SignedLine := by
  intro h
  obtain ⟨g, hg⟩ := h (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1)
  have key := congrArg SignedLine.toComplex hg
  rw [SignedLine.comp_dagger_self, SignedLine.comp_dagger_self] at key
  have hre := congrArg Complex.re key
  have h1 : SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1) = 1 := rfl
  simp only [SignedLine.sign, h1, Complex.normSq_one] at hre
  norm_num at hre
  have hnn := Complex.normSq_nonneg (SignedLine.toComplex g)
  linarith

/-- On the two lines `f† ∘ f` vanishes only for `f = 0`: the positive condition in the wording of
unitary fusion categories holds there, and the positivity law of C*-categories fails. -/
theorem signedLine_eq_zero_of_comp_dagger_self {a b : SignedLine} (f : a ⟶ b)
    (h : f ≫ dagger f = 0) : f = 0 := by
  have key := congrArg SignedLine.toComplex h
  rw [SignedLine.comp_dagger_self] at key
  have h0 : SignedLine.toComplex (0 : a ⟶ a) = 0 := rfl
  rw [h0, mul_eq_zero, mul_eq_zero] at key
  have ha : SignedLine.sign a ≠ 0 := fun h' => by
    have := SignedLine.sign_mul_self a
    rw [h', mul_zero] at this
    exact zero_ne_one this
  have hb : SignedLine.sign b ≠ 0 := fun h' => by
    have := SignedLine.sign_mul_self b
    rw [h', mul_zero] at this
    exact zero_ne_one this
  rcases key with (h' | h') | h'
  · exact absurd h' ha
  · exact absurd h' hb
  · exact Complex.normSq_eq_zero.1 (by exact_mod_cast h')

/-- The category with one object: every morphism is a pair of complex numbers, composition is the
product entry by entry, and the dagger conjugates the two entries and swaps them. -/
theorem swapPair_comp_and_dagger {a b c : SwapPair} (f : a ⟶ b) (g : b ⟶ c) :
    SwapPair.toPair (f ≫ g) = SwapPair.toPair f * SwapPair.toPair g ∧
      SwapPair.toPair (dagger f) =
        (starRingEnd ℂ (SwapPair.toPair f).2, starRingEnd ℂ (SwapPair.toPair f).1) :=
  ⟨rfl, rfl⟩

/-- C*-positivity alone does not make `f† ∘ f = 0` force `f = 0`: the one object with the swapping
dagger is C*-positive, as is every dagger category with one object, and there `f† ∘ f = 0` for
the nonzero morphism `f = (1, 0)`. That law is a separate one, asked in
`TensorCat.IsUnitaryFusion` beside C*-positivity. -/
theorem isCStarPositive_swapPair_and_exists_comp_dagger_self_eq_zero :
    IsCStarPositive SwapPair ∧
      ∃ f : SwapPair.pt ⟶ SwapPair.pt, SwapPair.toPair f = (1, 0) ∧ f ≠ 0 ∧ f ≫ dagger f = 0 := by
  refine ⟨fun X Y f => ?_, SwapPair.ofPair _ _ (1, 0), rfl, fun h => ?_, ?_⟩
  · cases X
    cases Y
    exact ⟨f, rfl⟩
  · have h1 : (SwapPair.toPair (SwapPair.ofPair SwapPair.pt SwapPair.pt (1, 0))).1 = 1 := rfl
    rw [h] at h1
    exact zero_ne_one h1
  · change ((1 : ℂ), (0 : ℂ)) * (starRingEnd ℂ (0 : ℂ), starRingEnd ℂ (1 : ℂ)) = 0
    simp

/-- The endomorphism `g` need not be self-adjoint, and `f† ∘ f` need not be a square: the one object
whose endomorphisms are the complex `2 × 2` matrices, with the adjoint of an indefinite form, is
C*-positive, and there some `f† ∘ f` is not the square of an endomorphism. -/
theorem isCStarPositive_matrixPoint_and_exists_comp_dagger_ne_comp_self :
    IsCStarPositive MatrixPoint ∧
      ∃ f : MatrixPoint.pt ⟶ MatrixPoint.pt, ∀ g : MatrixPoint.pt ⟶ MatrixPoint.pt,
        f ≫ dagger f ≠ g ≫ g := by
  refine ⟨fun X Y f => ?_, MatrixPoint.exists_comp_dagger_ne_comp_self⟩
  cases X
  cases Y
  exact ⟨f, rfl⟩

section Properties

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- C*-positivity may be asked on the other side: the dagger is C*-positive if and only if every
`f ∘ f†` is `g ∘ g†` for an endomorphism `g` of the target of `f`. -/
theorem isCStarPositive_iff_dagger_comp_self :
    IsCStarPositive C ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : Y ⟶ Y, dagger f ≫ f = dagger g ≫ g := by
  constructor
  · intro h X Y f
    obtain ⟨g, hg⟩ := h (dagger f)
    refine ⟨dagger g, ?_⟩
    rw [dagger_dagger] at hg ⊢
    exact hg
  · intro h X Y f
    obtain ⟨g, hg⟩ := h (dagger f)
    refine ⟨dagger g, ?_⟩
    rw [dagger_dagger] at hg ⊢
    exact hg

/-- C*-positivity is inherited along a full and faithful dagger functor: if the dagger of `D` is
C*-positive, so is the dagger of `C`. In particular a full subcategory of a category with a
C*-positive dagger has a C*-positive dagger. -/
theorem isCStarPositive_of_full_of_faithful {D : Type*} [Category D] [Preadditive D]
    [Linear ℂ D] [DaggerCategory D] (F : C ⥤ D) [F.Full] [F.Faithful] (hF : IsDaggerFunctor F)
    (hD : IsCStarPositive D) : IsCStarPositive C := by
  intro X Y f
  obtain ⟨g, hg⟩ := hD (F.map f)
  obtain ⟨g', rfl⟩ := F.map_surjective g
  refine ⟨g', F.map_injective ?_⟩
  rw [F.map_comp, F.map_comp, hF f, hF g']
  exact hg

variable [MonoidalCategory C] [IsFusion ℂ C]

/-- In a fusion category with a C*-positive dagger the morphisms out of a simple object `S` have
non-negative squares: `f† ∘ f = r • 𝟙` with a real number `r ≥ 0`, for every `f : S ⟶ X`. No
orthogonal direct sum is needed. For the sign-twisted adjoint of Hilbert spaces this fails: there
`r < 0` for the nonzero maps from a line to a plane. -/
theorem exists_nonneg_comp_dagger_self (h : IsCStarPositive C) {S X : C} [Simple S]
    (f : S ⟶ X) : ∃ r : ℝ, 0 ≤ r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hfin : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
  obtain ⟨g, hg⟩ := h f
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ g
  refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩
  rw [hg, ← hc, DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
    Linear.comp_smul, Category.comp_id, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]

/-- The dagger of a unitary fusion category is C*-positive. -/
theorem isCStarPositive_of_isUnitaryFusion [h : IsUnitaryFusion C] : IsCStarPositive C :=
  fun _ _ f => h.exists_comp_dagger_eq f

/-- In a fusion category with a C*-positive dagger that respects the tensor product and has
`f† ∘ f = 0` only for `f = 0`, the Hermitian form `⟨f, f⟩ 𝟙 = f† ∘ f` on the morphisms out of a
simple object is positive definite: `f† ∘ f = r • 𝟙` with `r ≥ 0`, and `r = 0` only for `f = 0`. So
these morphism spaces are Hilbert spaces, as in the unitary fusion categories of subfactors; without
C*-positivity the form is definite and may be negative, as for the sign-twisted adjoint. -/
theorem exists_nonneg_comp_dagger_self_and_eq_zero_iff [IsProperMonoidalDagger C]
    (h : IsCStarPositive C) {S X : C} [Simple S] (f : S ⟶ X) :
    ∃ r : ℝ, 0 ≤ r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S ∧ (r = 0 ↔ f = 0) := by
  obtain ⟨r, hr, hf⟩ := exists_nonneg_comp_dagger_self h f
  refine ⟨r, hr, hf, ?_⟩
  constructor
  · intro h0
    apply IsProperMonoidalDagger.eq_zero_of_comp_dagger_self f
    rw [hf, h0, Complex.ofReal_zero, zero_smul]
  · intro h0
    have h1 : (r : ℂ) • 𝟙 S = 0 := by rw [← hf, h0, Limits.zero_comp]
    have h2 : (r : ℂ) = 0 := (smul_eq_zero.mp h1).resolve_right (id_nonzero S)
    exact_mod_cast h2

end Properties

end TensorCat.CStarPositiveSanity
