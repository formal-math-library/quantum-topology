/-
Tests of the homomorphism from the polynomial algebra on the classes of words to the skein
algebra at `A = -1`.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.UnionProduct
import Canon.Lemmas.Skein.WordMap
import Canon.Skein.BullockMap
import Canon.Skein.BullockMap.Sanity
import Canon.Skein.ClassicalSkeinAlgebra.Sanity
import Canon.Skein.TraceHom.Sanity
import Canon.Skein.WordMap
import Canon.Surface.Torus

/-!
# Tests of the homomorphism from the classes of words to the skein algebra

* The value on an indeterminate, for every knot of its class, and the uniqueness of a
  homomorphism with these values.  A product of `k` indeterminates goes to `(-1) ^ k` times a
  framed link with these components.
* The homomorphism is the presentation `w ↦ [w]` of the skein algebra of the fundamental group
  followed by an isomorphism.  Hence the class of `1` goes to `2` and not to `-2`; the product
  of the images of the classes of `g` and `h` is the sum of the images of the classes of `g h`
  and `g h⁻¹`; the homomorphism is surjective and not injective.
* It has the same values in every algebra under disjoint union on the skein module, and followed
  by the Bullock map it sends the indeterminate of the class of `g` to the trace function of `g`.
* The open solid torus `(Circle × ℝ) × ℝ`: the class of the core goes to minus the core knot,
  whose value at the representation sending the core to the matrix with rows `(2, 1)` and
  `(1, 1)` is `3`; this is not the image of the class of `1`.
-/

namespace Skein.WordMapSanity

open scoped Manifold ContDiff
open CharacterVariety

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
  (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) (x : M)

open ClassicalSkeinAlgebraSanity (cl elt exists_isUnionAlgebra)

/-- An element of the skein algebra, seen in the skein module. -/
noncomputable def toModule (v : classicalSkeinAlgebra o hE) : SkeinModule o ℂ (-1) := v

/-- The value on an indeterminate: minus any framed knot whose core curve is represented by an
element of its class. -/
theorem wordMap_X {K : FramedLink I M} {c : C(Circle, M)} {g : FundamentalGroup M x}
    (hK : K.HasCores fun _ : Fin 1 => c) (hg : FundamentalGroup.RepresentsLoop g c) :
    SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ g)) = -cl o hE K := by
  have h : SkeinModule.knotOfClass hE o x (Quot.mk _ g) = SkeinModule.mk o ℂ (-1) K :=
    (Classical.choose_spec (SkeinModule.exists_forall_mk_eq_of_class hE o x (Quot.mk _ g))
      K c g hK hg rfl).symm
  rw [SkeinModule.wordMap, MvPolynomial.aeval_X]
  show elt o hE (-SkeinModule.knotOfClass hE o x (Quot.mk _ g)) = -cl o hE K
  rw [h]
  exact map_neg (AddMonoidHom.mk' (elt o hE) fun _ _ => rfl) (SkeinModule.mk o ℂ (-1) K)

/-- Uniqueness: a homomorphism of algebras with the same values on the indeterminates, for all
framed knots, is this homomorphism. -/
theorem eq_wordMap_of_forall_X
    (Ψ : MvPolynomial (Quot fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) ℂ →ₐ[ℂ]
      classicalSkeinAlgebra o hE)
    (h : ∀ (K : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
      (K.HasCores fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
        Ψ (MvPolynomial.X (Quot.mk _ g)) = -cl o hE K) :
    Ψ = SkeinModule.wordMap hE o x := by
  refine MvPolynomial.algHom_ext fun w => ?_
  induction w using Quot.ind with
  | mk g =>
    obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x g
    rw [h K c g hK hc, wordMap_X hE o x hK hc]

/-- Monomials to links: the product of the indeterminates of the classes of `γ 0, …, γ (k - 1)`
goes to `(-1) ^ k` times any framed link whose core curves are represented by the `γ i`. -/
theorem wordMap_prod_X {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    SkeinModule.wordMap hE o x (∏ i, MvPolynomial.X (Quot.mk _ (γ i))) =
      (-1 : ℂ) ^ k • cl o hE L := by
  obtain ⟨f, hf, hfL⟩ := exists_isUnionAlgebra o hE
  obtain ⟨Ψ, hΨ⟩ := SkeinModule.exists_algHom_prod_X_eq hE hf x
  have h : Ψ = SkeinModule.wordMap hE o x :=
    eq_wordMap_of_forall_X hE o x Ψ fun K c g hK hg => by
      have h1 := hΨ 1 K (fun _ => c) hK (fun _ => g) fun _ => hg
      rw [Fin.prod_univ_one, pow_one, neg_smul, one_smul, hfL] at h1
      exact h1
  rw [← h, ← hfL]
  exact hΨ k L c hL γ hγ

/-- The empty monomial: `1` goes to the empty link. -/
theorem wordMap_one : SkeinModule.wordMap hE o x 1 = cl o hE ∅ := by
  rw [map_one]
  exact (ClassicalSkeinAlgebraSanity.cl_empty_and_union o hE).1.symm

/-- The homomorphism is the presentation of the skein algebra of the fundamental group, which
sends the indeterminate of the class of `g` to the class `[g]`, followed by an isomorphism of
this algebra onto the skein algebra. -/
theorem exists_wordMap_eq_comp :
    ∃ T : GroupSkeinAlgebra ℂ (FundamentalGroup M x) →ₐ[ℂ] classicalSkeinAlgebra o hE,
      Function.Bijective T ∧
        SkeinModule.wordMap hE o x =
          T.comp (MvPolynomial.aeval (GroupSkeinAlgebra.ofClass ℂ)) := by
  obtain ⟨f, hf, hfL⟩ := exists_isUnionAlgebra o hE
  obtain ⟨T, hTb, hT⟩ := SkeinModule.exists_algHom_groupSkeinAlgebra hE hf x
  refine ⟨T, hTb, (eq_wordMap_of_forall_X hE o x _ fun K c g hK hg => ?_).symm⟩
  have h := hT 1 K (fun _ => c) hK (fun _ => g) fun _ => hg
  rw [Fin.prod_univ_one, map_neg, hfL] at h
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, GroupSkeinAlgebra.ofClass_mk, ← h, neg_neg]

/-- The class of the identity element is an indeterminate, and it goes to `2`: minus the
trivial knot. -/
theorem wordMap_X_one : SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ 1)) = 2 := by
  obtain ⟨T, -, hT⟩ := exists_wordMap_eq_comp hE o x
  rw [hT, AlgHom.comp_apply, MvPolynomial.aeval_X, GroupSkeinAlgebra.ofClass_mk,
    GroupSkeinAlgebra.of_one, map_ofNat]

/-- The sign matters: the class of the identity element does not go to `-2`, the image of the
trivial knot itself. -/
theorem wordMap_X_one_ne : SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ 1)) ≠ -2 := by
  obtain ⟨T, hTb, -⟩ := exists_wordMap_eq_comp hE o x
  intro h
  rw [wordMap_X_one, ← map_ofNat T 2, ← map_neg] at h
  have h2 := congrArg (GroupSkeinAlgebra.traceHom (R := ℂ)
    (1 : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)) (hTb.injective h)
  rw [map_neg, map_ofNat] at h2
  norm_num at h2

/-- The product of two indeterminates: the images of the classes of `g` and `h` multiply to the
sum of the images of the classes of `g h` and `g h⁻¹`. -/
theorem wordMap_X_mul_X (g h : FundamentalGroup M x) :
    SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ g) * MvPolynomial.X (Quot.mk _ h)) =
      SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ (g * h))) +
        SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ (g * h⁻¹))) := by
  obtain ⟨T, -, hT⟩ := exists_wordMap_eq_comp hE o x
  rw [hT, map_mul]
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, GroupSkeinAlgebra.ofClass_mk]
  rw [← map_mul, GroupSkeinAlgebra.of_mul_of, map_add]

/-- The class of a square: the image of the class of `g * g` is the square of the image of the
class of `g`, minus `2`. -/
theorem wordMap_X_mul_self (g : FundamentalGroup M x) :
    SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ (g * g))) =
      SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ g)) ^ 2 - 2 := by
  rw [sq, ← map_mul, wordMap_X_mul_X, mul_inv_cancel, wordMap_X_one, add_sub_cancel_right]

/-- The homomorphism is surjective. -/
theorem wordMap_surjective : Function.Surjective (SkeinModule.wordMap hE o x) := by
  obtain ⟨T, hTb, hT⟩ := exists_wordMap_eq_comp hE o x
  rw [hT, AlgHom.coe_comp]
  refine hTb.surjective.comp ?_
  have hr : Set.range (GroupSkeinAlgebra.ofClass ℂ (G := FundamentalGroup M x)) =
      Set.range (GroupSkeinAlgebra.of ℂ) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      induction w using Quot.ind with
      | mk g => exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨Quot.mk _ g, rfl⟩
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hr,
    GroupSkeinAlgebra.adjoin_range_of]

/-- The homomorphism is not injective: the indeterminate of the class of the identity element
and the constant `2` have the same image. -/
theorem wordMap_not_injective : ¬ Function.Injective (SkeinModule.wordMap hE o x) := by
  classical
  intro hinj
  have h : SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ 1)) =
      SkeinModule.wordMap hE o x (MvPolynomial.C 2) := by
    rw [wordMap_X_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_ofNat]
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.single (Quot.mk _ 1) 1)) (hinj h)
  rw [MvPolynomial.coeff_X, if_pos rfl, MvPolynomial.coeff_C, if_neg] at h2
  · exact one_ne_zero h2
  · exact fun h0 => one_ne_zero (Finsupp.single_eq_zero.1 h0.symm)

/-- In every algebra under disjoint union on the skein module the homomorphism has the same
values: the isomorphism of algebras from the skein algebra sends the image of the indeterminate
of the class of `g` to minus the image of a knot representing `g`. -/
theorem exists_algHom_wordMap_X {V : Type*} [CommRing V] [Algebra ℂ V]
    {e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V} (he : SkeinModule.IsUnionAlgebra e) :
    ∃ φ : classicalSkeinAlgebra o hE →ₐ[ℂ] V,
      (∀ L, φ (cl o hE L) = e (SkeinModule.mk o ℂ (-1) L)) ∧
      ∀ (K : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
        (K.HasCores fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
          φ (SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ g))) =
            -e (SkeinModule.mk o ℂ (-1) K) := by
  obtain ⟨φ, hφ⟩ := ClassicalSkeinAlgebraSanity.exists_algHom o hE (T := e.toLinearMap) he
  exact ⟨φ, hφ, fun K c g hK hg => by
    rw [wordMap_X hE o x hK hg, map_neg, hφ, LinearEquiv.coe_coe]⟩

/-- Followed by the Bullock map, the homomorphism sends the indeterminate of the class of `g` to
the trace function of `g` on the set of characters of the fundamental group. -/
theorem bullockMap_wordMap_X (g : FundamentalGroup M x) :
    (SkeinModule.bullockMap o x
        (toModule hE o (SkeinModule.wordMap hE o x (MvPolynomial.X (Quot.mk _ g)))) :
      characterSet (FundamentalGroup M x) → ℂ) = traceFunction g := by
  obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x g
  rw [wordMap_X hE o x hK hc]
  show (SkeinModule.bullockMap o x (-SkeinModule.mk o ℂ (-1) K) :
    characterSet (FundamentalGroup M x) → ℂ) = traceFunction g
  rw [map_neg, NegMemClass.coe_neg, BullockMapSanity.bullockMap_mk_knot o x hK hc, neg_neg]

end Manifold

section SolidTorus

attribute [local instance] connectedSpace_annulus

/-- The orientation of the open solid torus. -/
noncomputable abbrev torusOrientation :=
  thickenedOrientation (thickenedOrientation Surface.circleOrientation)

/-- The base point of the open solid torus. -/
noncomputable abbrev torusPoint : (Circle × ℝ) × ℝ := (((1 : Circle), (0 : ℝ)), (0 : ℝ))

/-- The solid torus: the indeterminate of the class of the identity element goes to `2`. -/
theorem wordMap_X_one_solidTorus :
    SkeinModule.wordMap finrank_thickenedAnnulusModel torusOrientation torusPoint
      (MvPolynomial.X (Quot.mk _ 1)) = 2 :=
  wordMap_X_one finrank_thickenedAnnulusModel _ _

/-- The solid torus: the indeterminate of the class of the core goes to minus the core knot. -/
theorem wordMap_X_annulusCore
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) torusPoint}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    (SkeinModule.wordMap finrank_thickenedAnnulusModel torusOrientation torusPoint
        (MvPolynomial.X (Quot.mk _ a)) : SkeinModule torusOrientation ℂ (-1)) =
      -SkeinModule.mk torusOrientation ℂ (-1) annulusCore :=
  wordMap_X finrank_thickenedAnnulusModel _ _ hasCores_annulusCore ha

/-- The solid torus: followed by the Bullock map, the image of the indeterminate of the class of
the core takes the value `3` at the character of the representation which sends this class to
the matrix with rows `(2, 1)` and `(1, 1)`. -/
theorem bullockMap_wordMap_X_annulusCore
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) torusPoint}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    (SkeinModule.bullockMap torusOrientation torusPoint
        (toModule finrank_thickenedAnnulusModel torusOrientation
          (SkeinModule.wordMap finrank_thickenedAnnulusModel torusOrientation torusPoint
            (MvPolynomial.X (Quot.mk _ a)))) :
      characterSet (FundamentalGroup ((Circle × ℝ) × ℝ) torusPoint) → ℂ)
        (characterMapB (solidTorusRep TraceHomSanity.coreMatrix)) = 3 := by
  rw [bullockMap_wordMap_X]
  show Matrix.trace (solidTorusRep TraceHomSanity.coreMatrix a : Matrix (Fin 2) (Fin 2) ℂ) = 3
  rw [solidTorusRep_apply_of_representsLoop _ ha, TraceHomSanity.coreMatrix,
    Matrix.trace_fin_two_of]
  norm_num

/-- The solid torus as an example: some element of the group represents the core, and the class
of this element and the class of `1` have different images, so the core knot is not the trivial
knot in the skein algebra. -/
theorem exists_wordMap_X_annulusCore_ne :
    ∃ a : FundamentalGroup ((Circle × ℝ) × ℝ) torusPoint,
      FundamentalGroup.RepresentsLoop a annulusCoreLoop ∧
      SkeinModule.wordMap finrank_thickenedAnnulusModel torusOrientation torusPoint
          (MvPolynomial.X (Quot.mk _ a)) ≠
        SkeinModule.wordMap finrank_thickenedAnnulusModel torusOrientation torusPoint
          (MvPolynomial.X (Quot.mk _ 1)) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop torusPoint annulusCoreLoop
  refine ⟨a, ha, fun h => ?_⟩
  have h1 := bullockMap_wordMap_X_annulusCore ha
  rw [h, bullockMap_wordMap_X, traceFunction_one_eq_two] at h1
  norm_num at h1

end SolidTorus

end Skein.WordMapSanity
