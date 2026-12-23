/-
Tests of the homological Lawrence–Krammer representation with extended coefficients.
-/
import Canon.Published3.Braid.ExtendedHomologyRep
import Canon.Braid.Homological.Representation.Sanity
import Canon.Lemmas.LawrenceKrammer.HomologicalEquiv
import Mathlib.RingTheory.Flat.Basic

/-!
# Tests of the Lawrence–Krammer representation over an algebra

The action on a pure tensor; over `Λ` itself the representation that one started from; extension in
two steps; the full twist, which acts as `q ^ (2 n) t ^ 2`; the Lawrence–Krammer matrices of the
half twists over every field into which `Λ` embeds, with their value `-t q²` for two punctures; the
representation over such a field is faithful, and it is not when `q` and `t` are given the value
`1`.
-/

namespace Published3.ExtendedHomologyRepSanity

open TensorProduct Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1)) (K : Type*) [CommRing K]
  [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K] (k : ℕ)

/-- A braid acts on a pure tensor through its second factor. -/
theorem extendedHomologyRep_tmul (b : DiscBraidGroup P) (x : K) (v : coverHomology P k) :
    (extendedHomologyRep P K k b).val (x ⊗ₜ v) = x ⊗ₜ (coverHomologyRep P k b).val v :=
  rfl

/-- Over `Λ` itself the representation is the homological representation, under the identification
`x ⊗ v ↦ x v` of `Λ ⊗ H_k` with `H_k`. -/
theorem lid_extendedHomologyRep (b : DiscBraidGroup P)
    (w : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      coverHomology P k) :
    TensorProduct.lid _ _
        ((extendedHomologyRep P (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) k b).val w) =
      (coverHomologyRep P k b).val (TensorProduct.lid _ _ w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => rw [extendedHomologyRep_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      map_smul]
  | add w w' hw hw' => simp only [map_add, hw, hw']

/-- Extension in two steps: for a `K`-algebra `L` the extension to `L` of the representation over
`K` is the representation over `L`. -/
theorem cancelBaseChange_extendedHomologyRep (L : Type*) [CommRing L] [Algebra K L]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) L]
    [IsScalarTower (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K L] (b : DiscBraidGroup P)
    (w : L ⊗[K] (K ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k)) :
    AlgebraTensorModule.cancelBaseChange _ K L L _
        ((extendedHomologyRep P K k b).val.baseChange L w) =
      (extendedHomologyRep P L k b).val (AlgebraTensorModule.cancelBaseChange _ K L L _ w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul d v =>
      rw [LinearMap.baseChange_tmul, extendedHomologyRep_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
        extendedHomologyRep_tmul]
    | add u u' hu hu' => simp only [TensorProduct.tmul_add, map_add, hu, hu']
  | add w w' hw hw' => simp only [map_add, hw, hw']

/-- The full twist, the class of the twist about the boundary, acts as multiplication by the image
of `q ^ (2 n) t ^ 2` in `K`, where `n` is the number of marked points. -/
theorem extendedHomologyRep_boundaryTwist {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (w : K ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k) :
    (extendedHomologyRep P K k (QuotientGroup.mk (boundaryTwist P hr hP))).val w =
      algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ (2 * P.card) *
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x v =>
    rw [extendedHomologyRep_tmul, RepresentationSanity.coverHomologyRep_boundaryTwist,
      TensorProduct.tmul_smul, algebraMap_smul]
  | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]

/-- The Lawrence–Krammer matrices: over a field `F` into which `Λ` embeds, such as `ℚ(q, t)`, the
space `F ⊗ H_2` for `n` punctures has a basis `v_{j,k}`, `j < k < n`, in which every half twist has
its Lawrence–Krammer matrix. -/
theorem exists_basis_extendedHomologyRep (F : Type*) [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    (hF : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)) (n : ℕ) :
    ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2} F
        (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2),
      ∀ i : Fin (n - 1),
        LinearMap.toMatrix v v (extendedHomologyRep (standardPunctures n) F 2
            (QuotientGroup.mk (halfTwist n i))).val =
          LawrenceKrammer.genMatrix
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i :=
  LawrenceKrammer.KrammerVector.exists_basis_coverHomology hF

/-- Over a field into which `Λ` embeds the representation on `F ⊗ H_2` is faithful for every
number `n ≥ 2` of punctures. -/
theorem extendedHomologyRep_injective (F : Type*) [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    (hF : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)) {n : ℕ}
    (hn : 2 ≤ n) : Function.Injective (extendedHomologyRep (standardPunctures n) F 2) := by
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_surjective n
  obtain ⟨y, hy, h⟩ := LKCover.exists_krammerVector_standard
    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) hn f hσ
  have h0 := coverHomologyRep_injective_of_baseChange_krammerVector f hf hy h
  have := (Leray.free_rank_coverHomology_standardPunctures n).1
  have := (faithfulSMul_iff_algebraMap_injective (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F).2 hF
  have h1 : Function.Injective (LinearMap.baseChangeHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
      (coverHomology (standardPunctures n) 2) (coverHomology (standardPunctures n) 2)) :=
    LinearMap.baseChangeHom_injective _ _ _
  intro b c hbc
  exact h0 (Units.ext (h1 (congrArg Units.val hbc)))

/-- For two punctures the space `F ⊗ H_2` is a line, and the half twist acts on it as
multiplication by `-t q²`. -/
theorem finrank_eq_one_and_halfTwist_two (F : Type*) [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    (hF : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)) :
    Module.finrank F
        (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures 2) 2) = 1 ∧
      ∀ w, (extendedHomologyRep (standardPunctures 2) F 2 (QuotientGroup.mk (halfTwist 2 0))).val w =
        -(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
          algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 2) • w := by
  obtain ⟨v, hv⟩ := exists_basis_extendedHomologyRep F hF 2
  let : Unique {p : Fin 2 × Fin 2 // p.1 < p.2} :=
    ⟨⟨⟨(0, 1), by decide⟩⟩, by decide⟩
  refine ⟨by rw [Module.finrank_eq_card_basis v, Fintype.card_unique], fun w => ?_⟩
  have h1 : ∀ i j, LinearMap.toMatrix v v (extendedHomologyRep (standardPunctures 2) F 2
      (QuotientGroup.mk (halfTwist 2 0))).val i j = -(_ * _ ^ 2) := fun i j => by
    rw [hv 0, Subsingleton.elim i default, Subsingleton.elim j default]
    simp [LawrenceKrammer.genMatrix, LawrenceKrammer.coeff]
    rfl
  refine v.repr.injective (Finsupp.ext fun i => ?_)
  rw [← v.sum_repr w, Fintype.sum_unique]
  have h2 := h1 i default
  rw [LinearMap.toMatrix_apply] at h2
  rw [map_smul, map_smul, Finsupp.smul_apply, h2]
  simp [Subsingleton.elim i default, mul_comm]

/-- Value. For two punctures the half twist acts on the line `ℚ(q, t) ⊗ H_2` as multiplication by
`-t q²`. -/
theorem extendedHomologyRep_halfTwist_two :
    ∀ w, (extendedHomologyRep (standardPunctures 2)
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) 2
        (QuotientGroup.mk (halfTwist 2 0))).val w =
      -(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 2) • w :=
  (finrank_eq_one_and_halfTwist_two _ (IsFractionRing.injective _ _)).2

/-- If `q` and `t` have the value `1` in `K`, the full twist acts trivially, and the representation
is not faithful for two or more marked points. -/
theorem not_injective_of_eq_one (hP : 2 ≤ P.card)
    (hq : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) = 1)
    (ht : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) K
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) = 1) :
    ¬ Function.Injective (extendedHomologyRep P K k) := by
  intro h
  obtain ⟨r, hr, hrP, -⟩ := RepresentationSanity.exists_boundaryTwist P
  have h1 : extendedHomologyRep P K k (QuotientGroup.mk (boundaryTwist P hr hrP)) = 1 := by
    refine Units.ext (LinearMap.ext fun w => ?_)
    rw [extendedHomologyRep_boundaryTwist, map_mul, map_pow, map_pow, hq, ht]
    simp
  have h2 := RepresentationSanity.discWinding_mk_boundaryTwist P hr hrP
  rw [(injective_iff_map_eq_one _).1 h _ h1, map_one] at h2
  have h3 : (0 : ℤ) = (P.card : ℤ) * (P.card - 1) := congrArg Multiplicative.toAdd h2
  have h4 : (0 : ℤ) < (P.card : ℤ) * (P.card - 1) := by
    apply mul_pos <;> omega
  omega

end Published3.ExtendedHomologyRepSanity
