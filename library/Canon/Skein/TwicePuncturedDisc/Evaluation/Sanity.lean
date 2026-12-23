/-
Tests and examples for the evaluation map of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.Evaluation
import Canon.Skein.SkeinModuleAt.Sanity
import Canon.Skein.TwicePuncturedDisc.Generators.Sanity
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace

/-!
# Tests for `Skein.TwicePuncturedDisc.evaluation`

Write `[L]` for the class of a framed link in a skein module at `ξ`, and `j(x, y, h) = (x, y, h)`
for the inclusion of the thickened disc in `ℝ³`.

* The inclusion.  The map `j` is smooth, injective and orientation-preserving, and the image of
  a framed link of the thickened disc is a framed link of `ℝ³`.
* The map is induced by the inclusion.  `ι[L] [∅] = [j(L)]` in `S_ξ(ℝ³)` for every framed link
  `L`, and `ι` is the only linear map with this property.
* The explicit description.  The framed link `j(L)` is `P [∅]` in the skein module of `ℝ³` over
  `ℂ[t, t⁻¹]` for exactly one Laurent polynomial `P`, and `ι[L] = P(ξ)` for every `ξ`.
* Values.  `ι[∅] = 1`; `ι(P x) = P(ξ) ι(x)`, so the variable `t` goes to `ξ`; the map is onto.
  For `ξ¹² = 1` the three loops `x₁`, `x₂`, `y` of the disc, which are unknots of `ℝ³` with
  framing `0`, have the value `-ξ² - ξ⁻²`: this is `-2` at `ξ = 1` and `2` at `ξ = √-1`.
* What fails.  The map is not injective: at the sixth root of unity `1/2 + (√3/2) i` the loops
  `x₁` and `x₂` have different classes and the same value.  The value of `x₁` is not `1`, the
  value of the empty link, at `ξ = 1`.
-/

namespace Skein.TwicePuncturedDisc.EvaluationSanity

open scoped Manifold ContDiff LaurentPolynomial
open TopologicalSpace LaurentPolynomial

noncomputable section

/-! ### The inclusion -/

/-- The inclusion of the thickened twice-punctured disc in `ℝ³`, which sends the point at the
height `h` over `(x, y)` to `(x, y, h)`, is smooth, injective and orientation-preserving. -/
theorem inclusion_spec :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun p : Opens.interior twicePuncturedDisc × ℝ =>
          (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
            EuclideanSpace ℝ (Fin 3))) ∧
      Function.Injective
        (fun p : Opens.interior twicePuncturedDisc × ℝ =>
          (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
            EuclideanSpace ℝ (Fin 3))) ∧
      (thickenedOrientation orientation).Preserves (Manifold.Orientation.euclidean 3)
        (fun p : Opens.interior twicePuncturedDisc × ℝ =>
          (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
            EuclideanSpace ℝ (Fin 3))) :=
  ⟨contMDiff_toSpace, injective_toSpace, preserves_toSpace⟩

/-! ### The map is induced by the inclusion -/

/-- Two complex numbers with the same multiple of the class of the empty link of `ℝ³` at `ξ`
are equal. -/
theorem eq_of_smul_mkQ_empty_eq (ξ : ℂˣ) {c d : ℂ}
    (h : c • SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) =
      d • SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅)) :
    c = d :=
  (SkeinModuleAt.bijective_toSpanSingleton_mkQ_empty ξ).1 h

/-- The value of `ι` on the class of an element `y` of the skein module of the thickened disc
over `ℂ[t, t⁻¹]`, times the class of the empty link, is the class of the image of `y` under the
homomorphism of skein modules induced by the inclusion in `ℝ³`. -/
theorem evaluation_mkQ_smul (ξ : ℂˣ)
    (y : SkeinModule (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable) :
    evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ y) •
        SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) =
      SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          ℂ[T;T⁻¹] laurentVariable
          (fun p : Opens.interior twicePuncturedDisc × ℝ =>
            (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
              EuclideanSpace ℝ (Fin 3))) y) :=
  (LinearEquiv.ofBijective _
    (SkeinModuleAt.bijective_toSpanSingleton_mkQ_empty ξ)).apply_symm_apply _

/-- **The value on a framed link.**  For a framed link `L` of the thickened disc, the image of
`L` under the inclusion `(x, y, h) ↦ (x, y, h)` is the underlying set of a framed link `L'` of
`ℝ³`, and `ι[L] [∅] = [L']` in the skein module of `ℝ³` at `ξ`. -/
theorem evaluation_mkQ_mk_smul (ξ : ℂˣ)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    ∃ L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (L' : Set (EuclideanSpace ℝ (Fin 3))) =
        (fun p : Opens.interior twicePuncturedDisc × ℝ =>
          (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
            EuclideanSpace ℝ (Fin 3))) '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∧
      evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
          (SkeinModule.mk (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable L)) •
        SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) =
      SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L') := by
  refine ⟨L.map toSpace,
    FramedLink.coe_map contMDiff_toSpace injective_toSpace preserves_toSpace L, ?_⟩
  rw [evaluation_mkQ_smul]
  exact congrArg _ (SkeinModule.map_mk contMDiff_toSpace injective_toSpace preserves_toSpace L)

/-- **The map is determined by its values on framed links.**  A linear map `f : S_ξ(D) → ℂ` with
`f[L] [∅] = [L']` in the skein module of `ℝ³` at `ξ`, whenever `L'` is a framed link of `ℝ³`
whose underlying set is the image of the framed link `L`, is the evaluation map. -/
theorem eq_evaluation (ξ : ℂˣ)
    (f : SkeinModuleAt (thickenedOrientation orientation) ξ →ₗ[ℂ] ℂ)
    (hf : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ))
      (L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      (L' : Set (EuclideanSpace ℝ (Fin 3))) =
        (fun p : Opens.interior twicePuncturedDisc × ℝ =>
          (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
            EuclideanSpace ℝ (Fin 3))) '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) →
      f (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
          (SkeinModule.mk (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable L)) •
        SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) =
      SkeinModuleAt.mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L')) :
    f = evaluation ξ := by
  apply LinearMap.ext_on (SkeinModuleAt.span_range_mkQ_mk (thickenedOrientation orientation) ξ)
  rintro _ ⟨L, rfl⟩
  obtain ⟨L', hL', h⟩ := evaluation_mkQ_mk_smul ξ L
  exact eq_of_smul_mkQ_empty_eq ξ ((hf L L' hL').trans h.symm)

/-! ### The explicit description -/

/-- **The value is the Laurent polynomial of the link at `t = ξ`.**  Let `L` be a framed link of
the thickened disc and `L'` the framed link of `ℝ³` which is its image.  In the skein module of
`ℝ³` over `ℂ[t, t⁻¹]` the class of `L'` is `P [∅]` for exactly one Laurent polynomial `P`, and
for every `ξ` the value `ι[L]` is `P(ξ)`. -/
theorem exists_evaluation_eq_eval₂
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    ∃ (L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (P : ℂ[T;T⁻¹]),
      (L' : Set (EuclideanSpace ℝ (Fin 3))) =
        (fun p : Opens.interior twicePuncturedDisc × ℝ =>
          (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
            EuclideanSpace ℝ (Fin 3))) '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∧
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L' =
        P • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅ ∧
      (∀ Q : ℂ[T;T⁻¹],
        SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L' =
          Q • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅ →
        Q = P) ∧
      ∀ ξ : ℂˣ, evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
          (SkeinModule.mk (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable L)) =
        eval₂ (RingHom.id ℂ) ξ P := by
  have hb : SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) = 1 := by
    rw [SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty]
  have hP : SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable
        (L.map toSpace) =
      SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable
            (L.map toSpace)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅ := by
    apply (SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)).injective
    rw [map_smul, hb, smul_eq_mul, mul_one]
  refine ⟨L.map toSpace, _,
    FramedLink.coe_map contMDiff_toSpace injective_toSpace preserves_toSpace L, hP,
    fun Q hQ => ?_, fun ξ => ?_⟩
  · have h := congrArg (SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)) hQ
    rw [map_smul, hb, smul_eq_mul, mul_one] at h
    exact h.symm
  · apply eq_of_smul_mkQ_empty_eq ξ
    rw [evaluation_mkQ_smul, ← SkeinModuleAt.smul_eq_eval₂_smul, ← map_smul, ← hP]
    exact congrArg _ (SkeinModule.map_mk contMDiff_toSpace injective_toSpace preserves_toSpace L)

/-! ### Values -/

/-- **The empty link has the value `1`.** -/
theorem evaluation_mkQ_mk_empty (ξ : ℂˣ) :
    evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
      (SkeinModule.mk (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable ∅)) = 1 := by
  apply eq_of_smul_mkQ_empty_eq ξ
  rw [evaluation_mkQ_smul, one_smul]
  refine congrArg _
    ((SkeinModule.map_mk contMDiff_toSpace injective_toSpace preserves_toSpace ∅).trans ?_)
  rw [FramedLink.map_empty]

/-- **The variable goes to `ξ`.**  The value of the multiple of an element `x` by a Laurent
polynomial `P` is `P(ξ)` times the value of `x`. -/
theorem evaluation_laurent_smul (ξ : ℂˣ) (P : ℂ[T;T⁻¹])
    (x : SkeinModuleAt (thickenedOrientation orientation) ξ) :
    evaluation ξ (P • x) = eval₂ (RingHom.id ℂ) ξ P * evaluation ξ x := by
  rw [SkeinModuleAt.smul_eq_eval₂_smul, map_smul, smul_eq_mul]

/-- The evaluation map is onto `ℂ`; in particular it is not zero. -/
theorem evaluation_surjective (ξ : ℂˣ) : Function.Surjective (evaluation ξ) := fun c =>
  ⟨c • SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
    (SkeinModule.mk (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable ∅), by
    rw [map_smul, evaluation_mkQ_mk_empty, smul_eq_mul, mul_one]⟩

/-- **The three loops.**  For `ξ¹² = 1` the loops `x₁`, `x₂` and `y` of the disc, around the
first hole, around the second hole and around both, have the value `-ξ² - ξ⁻²`: in `ℝ³` each of
them is an unknot with framing `0`. -/
theorem evaluation_generator {ξ : ℂˣ} (hξ : ξ ^ 12 = 1) (i : Fin 3) :
    evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
      (generator ℂ[T;T⁻¹] laurentVariable i)) = -(ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ), ∀ (R : Type) [CommRing R] (A : Rˣ),
        generator R A i = SkeinModule.mk (thickenedOrientation orientation) R A L :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨e, he⟩ :=
    SkeinModuleAt.exists_linearEquiv_skeinModule (Manifold.Orientation.euclidean 3) ξ
  have h := evaluation_mkQ_smul ξ (generator ℂ[T;T⁻¹] laurentVariable i)
  rw [hL, SkeinModule.map_mk (j := fun p : Opens.interior twicePuncturedDisc × ℝ =>
      (!₂[(p.1 : EuclideanSpace ℝ (Fin 2)) 0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, p.2] :
        EuclideanSpace ℝ (Fin 3))) contMDiff_toSpace injective_toSpace preserves_toSpace] at h
  have h1 := congrArg (fun z => linkingFunctional ℂ ξ hξ (e z)) h
  simp only [map_smul, he, linkingFunctional_mk, linkingValue_empty, smul_eq_mul, mul_one] at h1
  have h2 := GeneratorsSanity.linking_generator ξ hξ i
  rw [hL, SkeinModule.map_mk contMDiff_toSpace injective_toSpace preserves_toSpace,
    linkingFunctional_mk] at h2
  rw [hL, h1]
  exact h2

/-- At `ξ = 1` the three loops have the value `-2`. -/
theorem evaluation_generator_one (i : Fin 3) :
    evaluation 1 (SkeinModuleAt.mkQ (thickenedOrientation orientation) 1
      (generator ℂ[T;T⁻¹] laurentVariable i)) = -2 := by
  rw [evaluation_generator (one_pow 12)]
  norm_num

/-- At the fourth root of unity `ξ = √-1` the three loops have the value `2`. -/
theorem evaluation_generator_I (i : Fin 3) :
    evaluation (Units.mk0 Complex.I Complex.I_ne_zero)
      (SkeinModuleAt.mkQ (thickenedOrientation orientation) (Units.mk0 Complex.I Complex.I_ne_zero)
        (generator ℂ[T;T⁻¹] laurentVariable i)) = 2 := by
  rw [evaluation_generator (Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
      show (12 : ℕ) = 4 * 3 from rfl, pow_mul, Complex.I_pow_four, one_pow])),
    Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, neg_sq, Complex.I_sq]
  norm_num

/-! ### What fails -/

/-- **The evaluation map is not injective.**  At a number `ξ` with `ξ + ξ⁻¹ = 1`, a primitive
sixth root of unity, the loops `x₁` and `x₂` around the two holes have different classes in the
skein module of the disc at `ξ`, and the same value. -/
theorem evaluation_generator_eq_and_ne {ξ : ℂˣ} (hξ : (ξ : ℂ) + ((ξ⁻¹ : ℂˣ) : ℂ) = 1) :
    evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
        (generator ℂ[T;T⁻¹] laurentVariable 0)) =
      evaluation ξ (SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
        (generator ℂ[T;T⁻¹] laurentVariable 1)) ∧
    SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
        (generator ℂ[T;T⁻¹] laurentVariable 0) ≠
      SkeinModuleAt.mkQ (thickenedOrientation orientation) ξ
        (generator ℂ[T;T⁻¹] laurentVariable 1) := by
  have h12 : ξ ^ 12 = 1 := by
    have hinv : (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    have hsq : (ξ : ℂ) ^ 2 = ξ - 1 := by linear_combination (ξ : ℂ) * hξ - hinv
    have h3 : (ξ : ℂ) ^ 3 = -1 := by linear_combination ((ξ : ℂ) + 1) * hsq
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (12 : ℕ) = 3 * 4 from rfl, pow_mul, h3]
    norm_num
  refine ⟨(evaluation_generator h12 0).trans (evaluation_generator h12 1).symm, fun h => ?_⟩
  obtain ⟨L₀, hL₀⟩ : ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ), ∀ (R : Type) [CommRing R] (A : Rˣ),
        generator R A 0 = SkeinModule.mk (thickenedOrientation orientation) R A L :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ), ∀ (R : Type) [CommRing R] (A : Rˣ),
        generator R A 1 = SkeinModule.mk (thickenedOrientation orientation) R A L :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨e, he⟩ :=
    SkeinModuleAt.exists_linearEquiv_skeinModule (thickenedOrientation orientation) ξ
  have h1 := congrArg e h
  rw [hL₀, hL₁, he, he, ← hL₀, ← hL₁] at h1
  exact absurd (GeneratorsSanity.generator_injective ξ hξ two_ne_zero h1) (by decide)

/-- There is a nonzero complex number at which the evaluation map is not injective: the sixth
root of unity `1/2 + (√3/2) i`. -/
theorem exists_not_injective_evaluation : ∃ ξ : ℂˣ, ¬ Function.Injective (evaluation ξ) :=
  ⟨SixthRoot.unit, fun hinj =>
    (evaluation_generator_eq_and_ne SixthRoot.unit_add_inv).2
      (hinj (evaluation_generator_eq_and_ne SixthRoot.unit_add_inv).1)⟩

/-- The loop `x₁` does not have the value of the empty link at `ξ = 1`: the evaluation map is
not the linear form which is `1` on every framed link. -/
theorem evaluation_generator_one_ne (i : Fin 3) :
    evaluation 1 (SkeinModuleAt.mkQ (thickenedOrientation orientation) 1
        (generator ℂ[T;T⁻¹] laurentVariable i)) ≠
      evaluation 1 (SkeinModuleAt.mkQ (thickenedOrientation orientation) 1
        (SkeinModule.mk (thickenedOrientation orientation) ℂ[T;T⁻¹] laurentVariable ∅)) := by
  rw [evaluation_generator_one, evaluation_mkQ_mk_empty]
  norm_num

end

end Skein.TwicePuncturedDisc.EvaluationSanity
