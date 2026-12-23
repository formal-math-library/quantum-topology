/-
Tests for the groups and the trace coordinates of the pretzel knots of type `(-2, 3, 2n + 1)`.
-/
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Canon.Lemmas.Links3.Knot.TrefoilModular
import Canon.Published3.CharacterVariety.FrickeEquiv
import Canon.Published3.CharacterVariety.PretzelGroup
import Canon.Published3.Knot.TorusKnotGroup

/-!
# Tests for the pretzel knots of type `(-2, 3, 2n + 1)`

* The relation; in an abelian quotient it says `w = a²`, and the group modulo the meridian `a` is
  trivial.
* The knot for `n = 1` is the torus knot of type `(3, 4)`.
* The trace map gives the characters of all representations, and is surjective.
* The characters of the abelian representations are the points `(t, t² - 2, t³ - 3t)`.
-/

namespace Published3.PretzelTwoThree

open CharacterVariety MvPolynomial
open scoped MatrixGroups

variable {G : Type*} [Group G] {n : ℤ}

/-- The relation of the group, for the images of the generators under a homomorphism. -/
theorem map_relation (ρ : KnotGroup n →* G) :
    ρ (w n) ^ n * (ρ (a n) * ρ (w n) * (ρ (a n))⁻¹ * (ρ (w n))⁻¹ * (ρ (a n))⁻¹) =
      (ρ (a n))⁻¹ * (ρ (w n))⁻¹ * ρ (a n) * ρ (w n) * ρ (a n) * (ρ (w n))⁻¹ * ρ (w n) ^ n := by
  have h (f : FreeGroup (Fin 2) →* G) (hf : f (.of 1 ^ n * wordE * (wordF * .of 1 ^ n)⁻¹) = 1) :
      f (.of 1) ^ n * (f (.of 0) * f (.of 1) * (f (.of 0))⁻¹ * (f (.of 1))⁻¹ * (f (.of 0))⁻¹) =
        (f (.of 0))⁻¹ * (f (.of 1))⁻¹ * f (.of 0) * f (.of 1) * f (.of 0) * (f (.of 1))⁻¹ *
          f (.of 1) ^ n := by
    rw [map_mul, map_inv, mul_inv_eq_one] at hf
    simpa [wordE, wordF] using hf
  exact h (MonoidHom.comp ρ (PresentedGroup.mk _))
    ((congrArg ρ (PresentedGroup.one_of_mem (Set.mem_singleton _))).trans (map_one ρ))

/-- Two elements that satisfy the relation give a homomorphism from the group. -/
theorem exists_hom {x y : G}
    (h : y ^ n * (x * y * x⁻¹ * y⁻¹ * x⁻¹) = x⁻¹ * y⁻¹ * x * y * x * y⁻¹ * y ^ n) :
    ∃ ρ : KnotGroup n →* G, ρ (a n) = x ∧ ρ (w n) = y := by
  refine ⟨PresentedGroup.toGroup (f := ![x, y]) ?_, PresentedGroup.toGroup.of _,
    PresentedGroup.toGroup.of _⟩
  rintro r rfl
  rw [map_mul, map_inv, mul_inv_eq_one]
  simpa [wordE, wordF] using h

/-- Homomorphisms that agree on the two generators are equal. -/
theorem hom_ext {φ ψ : KnotGroup n →* G} (ha : φ (a n) = ψ (a n)) (hw : φ (w n) = ψ (w n)) :
    φ = ψ := by
  refine PresentedGroup.ext (φ := φ) (ψ := ψ) fun i => ?_
  fin_cases i
  exacts [ha, hw]

/-- Property. In every abelian quotient `w` is the square of `a`. -/
theorem map_w {A : Type} [CommGroup A] (f : KnotGroup n →* A) : f (w n) = f (a n) ^ 2 := by
  have h := map_relation f
  rw [mul_comm (_ ^ n)] at h
  have h1 := mul_right_cancel h
  simp only [mul_inv_cancel_comm, inv_mul_cancel_comm, mul_inv_cancel, inv_mul_cancel,
    one_mul] at h1
  rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul] at h1
  rw [h1, pow_two]

/-- Property. The group is trivial modulo the meridian `a`. -/
theorem eq_one_of_map_a (f : KnotGroup n →* G) (ha : f (a n) = 1) : f = 1 := by
  have h := map_relation f
  exact hom_ext ha (by simpa [ha, eq_comm] using h)

/-- Two elements `q` and `p` with `q³ = p⁴` give elements with the relation for `n = 1`. -/
theorem relation_of_zpow_eq {q p : G} (h : q ^ (3 : ℤ) = p ^ (4 : ℤ)) :
    (p * q⁻¹ * p) ^ (1 : ℤ) *
        (q * p⁻¹ * (p * q⁻¹ * p) * (q * p⁻¹)⁻¹ * (p * q⁻¹ * p)⁻¹ * (q * p⁻¹)⁻¹) =
      (q * p⁻¹)⁻¹ * (p * q⁻¹ * p)⁻¹ * (q * p⁻¹) * (p * q⁻¹ * p) * (q * p⁻¹) * (p * q⁻¹ * p)⁻¹ *
        (p * q⁻¹ * p) ^ (1 : ℤ) := by
  rw [zpow_ofNat, zpow_ofNat, pow_succ', pow_two, pow_succ', pow_succ', pow_two] at h
  calc _ = p * q⁻¹ * p⁻¹ * (p * (p * (p * p))) * q⁻¹ * p⁻¹ := by group
    _ = p * q⁻¹ * p⁻¹ * (q * (q * q)) * q⁻¹ * p⁻¹ := by rw [h]
    _ = _ := by group

/-- Two elements with the relation for `n = 1` give elements `q` and `p` with `q³ = p⁴`. -/
theorem zpow_eq_of_relation {x y : G} (h : y ^ (1 : ℤ) * (x * y * x⁻¹ * y⁻¹ * x⁻¹) =
    x⁻¹ * y⁻¹ * x * y * x * y⁻¹ * y ^ (1 : ℤ)) : (x * x * y) ^ (3 : ℤ) = (x * y) ^ (4 : ℤ) := by
  rw [zpow_ofNat, zpow_ofNat, pow_succ', pow_two, pow_succ', pow_succ', pow_two]
  calc x * x * y * (x * x * y * (x * x * y)) =
        x * (y * x) * (x⁻¹ * y⁻¹ * x * y * x * y⁻¹ * y ^ (1 : ℤ)) * (x * y * x * x * y) := by group
    _ = x * (y * x) * (y ^ (1 : ℤ) * (x * y * x⁻¹ * y⁻¹ * x⁻¹)) * (x * y * x * x * y) := by rw [h]
    _ = x * y * (x * y * (x * y * (x * y))) := by group

/-- Value. The relation for `n = 1` in the generators of the torus knot of type `(3, 4)`. -/
theorem zpow_three_eq_zpow_four : (a 1 * a 1 * w 1) ^ (3 : ℤ) = (a 1 * w 1) ^ (4 : ℤ) :=
  zpow_eq_of_relation (map_relation (MonoidHom.id _))

/-- Value. For `n = 1` the knot is the torus knot of type `(3, 4)`. -/
theorem knotGroup_one : Nonempty (KnotGroup 1 ≃* TorusKnotGroup 3 4) := by
  obtain ⟨f, hfa, hfw⟩ := exists_hom (relation_of_zpow_eq (TorusKnotGroup.a_zpow 3 4))
  let g : TorusKnotGroup 3 4 →* KnotGroup 1 :=
    TorusKnotGroup.lift (a 1 * a 1 * w 1) (a 1 * w 1) zpow_three_eq_zpow_four
  refine ⟨MonoidHom.toMulEquiv f g (hom_ext ?_ ?_) (TorusKnotGroup.hom_ext ?_ ?_)⟩ <;>
    simp [hfa, hfw, g, mul_assoc]

/-- Property. The trace map gives the character of every representation, with values in any algebra.
-/
theorem liftHom_traceMap {B : Type} [CommRing B] [Algebra ℂ B] (ρ : KnotGroup n →* SL(2, B))
    (p : MvPolynomial (Fin 3) ℂ) :
    RepRing.liftHom ρ (traceMap n p : RepRing ℂ (KnotGroup n)) =
      aeval ![(ρ (a n)).1.trace, (ρ (w n)).1.trace, (ρ (a n * w n)).1.trace] p := by
  refine DFunLike.congr_fun (f := (RepRing.liftHom ρ).comp ((CharRing ℂ _).val.comp (traceMap n)))
    (algHom_ext fun i => ?_) p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, traceMap, aeval_X, aeval_X]
  fin_cases i <;> exact RepRing.liftHom_trace_univMatrix ρ _

/-- The traces at `a`, `w` and `a w` generate the universal character ring. -/
theorem adjoin_tr (n : ℤ) : Algebra.adjoin ℂ
    {CharRing.tr ℂ _ (a n), CharRing.tr ℂ _ (w n), CharRing.tr ℂ _ (a n * w n)} = ⊤ := by
  let f : FreeGroup (Fin 2) →* KnotGroup n := PresentedGroup.mk _
  have hmap (γ : FreeGroup (Fin 2)) :
      CharRing.map ℂ f (CharRing.tr ℂ _ γ) = CharRing.tr ℂ _ (f γ) :=
    Subtype.ext (RepRing.liftHom_trace_univMatrix _ γ)
  have h : (CharRing.map ℂ f).comp (GroupSkein.frickeVogtEquiv ℂ).toAlgHom =
      aeval ![CharRing.tr ℂ _ (a n), CharRing.tr ℂ _ (w n), CharRing.tr ℂ _ (a n * w n)] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp [GroupSkein.frickeVogtEquiv, hmap] <;> rfl
  rw [eq_top_iff, ← CharRing.adjoin_range_tr ℂ (KnotGroup n)]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, f γ = g := PresentedGroup.mk_surjective _ g
  have hγ : CharRing.tr ℂ _ (f γ) ∈ (aeval (R := ℂ) ![CharRing.tr ℂ _ (a n), CharRing.tr ℂ _ (w n),
      CharRing.tr ℂ _ (a n * w n)]).range :=
    ⟨(GroupSkein.frickeVogtEquiv ℂ).symm (CharRing.tr ℂ _ γ), by
      rw [← h, ← hmap]
      simp⟩
  rwa [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_cons, Matrix.range_empty, Set.union_empty] at hγ

/-- Property. Every element of the universal character ring is a polynomial in the three traces. -/
theorem traceMap_surjective (n : ℤ) : Function.Surjective (traceMap n) := by
  rw [← AlgHom.range_eq_top, traceMap, ← Algebra.adjoin_range_eq_range_aeval, eq_top_iff,
    ← adjoin_tr n]
  refine Algebra.adjoin_mono ?_
  rintro _ (rfl | rfl | rfl) <;> simp

/-- The trace of the square of a matrix of determinant one. -/
theorem trace_sq {R : Type*} [CommRing R] (A : SL(2, R)) : (A ^ 2).1.trace = A.1.trace ^ 2 - 2 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  linear_combination -2 * h

/-- The trace of the cube of a matrix of determinant one. -/
theorem trace_cube {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A * A ^ 2).1.trace = A.1.trace ^ 3 - 3 * A.1.trace := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -3 * (A.1 0 0 + A.1 1 1) * h

/-- A representation with commuting values sends `w` to the square of the image of `a`. -/
theorem map_w_of_commute {G : Type} [Group G] (ρ : KnotGroup n →* G)
    (hρ : ∀ g h, Commute (ρ g) (ρ h)) :
    ρ (w n) = ρ (a n) ^ 2 := by
  let _ : CommGroup ρ.range :=
    { (inferInstance : Group ρ.range) with
      mul_comm := by
        rintro ⟨_, g, rfl⟩ ⟨_, h, rfl⟩
        exact Subtype.ext (hρ g h) }
  exact congrArg Subtype.val (map_w ρ.rangeRestrict)

/-- The ideal of the characters of abelian representations in terms of the representations. -/
theorem mem_abelianIdeal {p : MvPolynomial (Fin 3) ℂ} : p ∈ abelianIdeal n ↔
    ∀ ρ : KnotGroup n →* SL(2, ℂ), (∀ g h, ρ g * ρ h = ρ h * ρ g) →
      aeval ![(ρ (a n)).1.trace, (ρ (w n)).1.trace, (ρ (a n * w n)).1.trace] p = 0 := by
  rw [abelianIdeal, mem_vanishingIdeal_iff, Set.forall_mem_image]
  constructor
  · intro h ρ hρ
    exact h (x := characterMapB ρ) ⟨ρ, hρ, rfl⟩
  · rintro h ⟨_, _⟩ ⟨ρ, hρ, rfl⟩
    exact h ρ hρ

/-- Value. The characters of the abelian representations are the points `(t, t² - 2, t³ - 3t)`. -/
theorem abelianIdeal_eq (n : ℤ) : abelianIdeal n =
    RingHom.ker (aeval (R := ℂ) ![(.X : Polynomial ℂ), .X ^ 2 - 2, .X ^ 3 - 3 * .X]) := by
  have heval (p : MvPolynomial (Fin 3) ℂ) (t : ℂ) :
      (aeval (R := ℂ) ![(.X : Polynomial ℂ), .X ^ 2 - 2, .X ^ 3 - 3 * .X] p).eval t =
        aeval ![t, t ^ 2 - 2, t ^ 3 - 3 * t] p := by
    refine DFunLike.congr_fun (f := (Polynomial.aeval t).comp (aeval (R := ℂ) _))
      (algHom_ext fun i => ?_) p
    fin_cases i <;> simp
  ext p
  rw [RingHom.mem_ker]
  constructor
  · intro hp
    refine Polynomial.funext fun t => ?_
    let A : SL(2, ℂ) := ⟨!![t, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    obtain ⟨f, h0, h1⟩ := exists_hom (n := n) (x := Multiplicative.ofAdd (1 : ℤ))
      (y := Multiplicative.ofAdd 1 ^ 2) (by group)
    have hA : A.1.trace = t := by simp [A, Matrix.trace_fin_two]
    rw [heval, Polynomial.eval_zero]
    have h2 := mem_abelianIdeal.1 hp ((zpowersHom _ A).comp f) fun g h =>
      (Commute.all (f g) (f h)).map (zpowersHom _ A)
    rwa [map_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, h0, h1, map_pow, zpowersHom_apply,
      toAdd_ofAdd, zpow_one, trace_sq, trace_cube, hA] at h2
  · refine fun hp => mem_abelianIdeal.2 fun ρ hρ => ?_
    rw [map_mul, map_w_of_commute ρ hρ, trace_sq, trace_cube, ← heval]
    exact (congrArg (Polynomial.eval _) hp).trans Polynomial.eval_zero

end Published3.PretzelTwoThree
