import Canon.Lemmas.Links3.Manifold3.TorusBundleGroups
import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Published3.Manifold3.TorusBundleGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tests for the groups of torus bundles

The group `Γ_A` is the fundamental group of the torus bundle `M_A`, for every `A` in `SL(2, ℤ)`. A
matrix of determinant `1` is hyperbolic when its trace is greater than two in absolute value, one of
determinant `-1` when its trace is not zero.  For traces other than two the groups are isomorphic
exactly if the matrices are conjugate up to inversion; the members of Stebe's pairs are not. The
group is the semidirect product of the lattice of the fibre with the integers.
-/

namespace Published3.TorusBundleGroupSanity

open Matrix TorusBundle
open scoped MatrixGroups

section Group

variable (A : SL(2, ℤ))

/-- The generator `t` of the group of a torus bundle. -/
abbrev t : TorusBundleGroup A := PresentedGroup.of 0

/-- The generator `a` of the group of a torus bundle. -/
abbrev a : TorusBundleGroup A := PresentedGroup.of 1

/-- The generator `b` of the group of a torus bundle. -/
abbrev b : TorusBundleGroup A := PresentedGroup.of 2

/-- The relations of the group of a torus bundle. -/
theorem relations : a A * b A = b A * a A ∧ t A * a A * (t A)⁻¹ = a A ^ A 0 0 * b A ^ A 0 1 ∧
    t A * b A * (t A)⁻¹ = a A ^ A 1 0 * b A ^ A 1 1 := by
  have h : ∀ r ∈ torusBundleRelators A, PresentedGroup.mk (torusBundleRelators A) r = 1 :=
    fun r hr => PresentedGroup.one_of_mem hr
  exact ⟨mul_inv_eq_one.1 (h _ (Or.inl rfl)), mul_inv_eq_one.1 (h _ (Or.inr (Or.inl rfl))),
    mul_inv_eq_one.1 (h _ (Or.inr (Or.inr rfl)))⟩

/-- The homomorphism that takes the vector `v` to `a ^ v₀ b ^ v₁`. -/
def fibre : Multiplicative (Fin 2 → ℤ) →* TorusBundleGroup A :=
  MonoidHom.mk' (fun v => a A ^ v.toAdd 0 * b A ^ v.toAdd 1) fun v w => by
    have h : Commute (a A) (b A) := (relations A).1
    change a A ^ (v.toAdd 0 + w.toAdd 0) * b A ^ (v.toAdd 1 + w.toAdd 1) = _
    rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (a A ^ w.toAdd 0),
      (h.zpow_zpow _ _).eq, mul_assoc]

/-- Conjugation by `t` acts on the fibre by the transpose of `A`. -/
theorem t_mul_fibre (v : Fin 2 → ℤ) : t A * fibre A (.ofAdd v) =
    fibre A (.ofAdd ((A.transpose : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) * t A := by
  have h0 : t A * a A * (t A)⁻¹ = fibre A (.ofAdd (A 0)) := (relations A).2.1
  have h1 : t A * b A * (t A)⁻¹ = fibre A (.ofAdd (A 1)) := (relations A).2.2
  have hv : (A.transpose : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = v 0 • A 0 + v 1 • A 1 := by
    ext i
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [← mul_inv_eq_iff_eq_mul, hv, ofAdd_add, map_mul, ofAdd_zsmul, ofAdd_zsmul, map_zpow,
    map_zpow, ← h0, ← h1, conj_zpow, conj_zpow]
  change t A * (a A ^ v 0 * b A ^ v 1) * _ = _
  group

/-- The powers of `t` act on the fibre by the powers of the transpose of `A`. -/
theorem zpow_mul_fibre (n : ℤ) (v : Fin 2 → ℤ) : t A ^ n * fibre A (.ofAdd v) =
    fibre A (.ofAdd (((A.transpose ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) *
      t A ^ n := by
  induction n using Int.induction_on generalizing v with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, _root_.zpow_add_one, mul_assoc, t_mul_fibre, ← mul_assoc, ih,
      mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_assoc]
  | pred k ih =>
    have h := t_mul_fibre A (((A.transpose⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
      one_mulVec] at h
    have h' : (t A)⁻¹ * fibre A (.ofAdd v) = fibre A (.ofAdd
        (((A.transpose⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) * (t A)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    rw [zpow_sub_one, zpow_sub_one, mul_assoc, h', ← mul_assoc, ih, mulVec_mulVec,
      ← SpecialLinearGroup.coe_mul, mul_assoc]

/-- The homomorphism from the group `ℤ² ⋊ ℤ` of the transpose of `A` to `Γ_A`. -/
def ofDeck : Deck A.transpose →* TorusBundleGroup A :=
  MonoidHom.mk' (fun g => fibre A (.ofAdd g.vec) * t A ^ g.deg) fun g h => by
    rw [Deck.vec_mul, Deck.deg_mul, ofAdd_add, map_mul, _root_.zpow_add, mul_assoc, mul_assoc,
      ← mul_assoc (t A ^ g.deg), zpow_mul_fibre, mul_assoc]

/-- The translation by `(m, n)` is a product of powers of the unit translations. -/
theorem translation_eq (B : SL(2, ℤ)) (v : Fin 2 → ℤ) :
    (⟨![1, 0], 0⟩ : Deck B) ^ v 0 * (⟨![0, 1], 0⟩ : Deck B) ^ v 1 = ⟨v, 0⟩ := by
  let T : Multiplicative (Fin 2 → ℤ) →* Deck B :=
    MonoidHom.mk' (fun v => ⟨v.toAdd, 0⟩) fun v w => (Deck.translation_mul _ _).symm
  calc _ = T (.ofAdd (v 0 • ![1, 0] + v 1 • ![0, 1])) := by
        rw [ofAdd_add, map_mul, ofAdd_zsmul, ofAdd_zsmul, map_zpow, map_zpow]
        rfl
    _ = _ := congrArg (fun w => (⟨w, 0⟩ : Deck B)) (by ext i; fin_cases i <;> simp)

/-- The homomorphism from `Γ_A` to the group `ℤ² ⋊ ℤ` of the transpose of `A`. -/
def toDeck : TorusBundleGroup A →* Deck A.transpose :=
  PresentedGroup.toGroup (f := ![⟨0, 1⟩, ⟨![1, 0], 0⟩, ⟨![0, 1], 0⟩]) <| by
    rintro r (rfl | rfl | rfl)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      exact (Deck.translation_mul _ _).trans
        ((congrArg (fun v => (⟨v, 0⟩ : Deck A.transpose)) (add_comm _ _)).trans
          (Deck.translation_mul _ _).symm)
    · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      refine (Deck.generator_mul_translation _).trans (congrArg (· * _) ?_)
      refine Eq.trans ?_ (translation_eq A.transpose (A 0)).symm
      refine congrArg (fun v => (⟨v, 0⟩ : Deck A.transpose)) ?_
      ext i
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      refine (Deck.generator_mul_translation _).trans (congrArg (· * _) ?_)
      refine Eq.trans ?_ (translation_eq A.transpose (A 1)).symm
      refine congrArg (fun v => (⟨v, 0⟩ : Deck A.transpose)) ?_
      ext i
      simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The homomorphism to `ℤ² ⋊ ℤ` on the generators. -/
theorem toDeck_generators : toDeck A (t A) = ⟨0, 1⟩ ∧ toDeck A (a A) = ⟨![1, 0], 0⟩ ∧
    toDeck A (b A) = ⟨![0, 1], 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [toDeck, PresentedGroup.toGroup.of]; rfl

/-- **The group `Γ_A` is a semidirect product of `ℤ²` and `ℤ`**, in which `ℤ` acts by the powers
of the transpose of `A`. -/
def deckEquiv : TorusBundleGroup A ≃* Deck A.transpose :=
  MonoidHom.toMulEquiv (toDeck A) (ofDeck A)
    (by
      obtain ⟨ht, ha, hb⟩ := toDeck_generators A
      ext i
      fin_cases i
      · change ofDeck A (toDeck A (t A)) = t A
        rw [ht]
        simp [ofDeck]
      · change ofDeck A (toDeck A (a A)) = a A
        rw [ha]
        simp [ofDeck, fibre]
      · change ofDeck A (toDeck A (b A)) = b A
        rw [hb]
        simp [ofDeck, fibre])
    (by
      obtain ⟨ht, ha, hb⟩ := toDeck_generators A
      ext1 g
      change toDeck A (a A ^ g.vec 0 * b A ^ g.vec 1 * t A ^ g.deg) = g
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, ht, ha, hb, translation_eq]
      exact (Deck.eq_translation_mul_zpow g).symm)

/-- The group `Γ_A` is infinite: the powers of `t` are different. -/
theorem infinite_torusBundleGroup : Infinite (TorusBundleGroup A) :=
  Infinite.of_injective (fun n : ℤ => (deckEquiv A).symm ⟨0, n⟩) fun _ _ h =>
    congrArg Deck.deg ((deckEquiv A).symm.injective h)

/-- The group is the semidirect product of the lattice of the fibre with the integers. -/
theorem exists_mulEquiv_bundleGroup :
    ∃ f : TorusBundleGroup A ≃* Published.TorusBundle.BundleGroup A,
      f (t A) = .mk 0 1 ∧ f (a A) = .mk ![1, 0] 0 ∧ f (b A) = .mk ![0, 1] 0 :=
  Published3.exists_mulEquiv_bundleGroup A

end Group

section Conjugation

variable {A B : SL(2, ℤ)}

/-- Conjugate matrices have isomorphic groups `ℤ² ⋊ ℤ`. -/
theorem deck_of_isConj (h : IsConj (A : GL (Fin 2) ℤ) B) : Nonempty (Deck A ≃* Deck B) := by
  obtain ⟨P, hP⟩ := isConj_iff.1 h
  have hpow : ∀ n : ℤ, P.val * (A ^ n).val = (B ^ n).val * P.val := fun n => by
    have h := congrArg (· ^ n) hP
    simp only [conj_zpow, ← map_zpow] at h
    exact congrArg Units.val (mul_inv_eq_iff_eq_mul.1 h)
  refine ⟨MulEquiv.mk' ⟨fun g => ⟨P.val *ᵥ g.vec, g.deg⟩,
    fun g => ⟨P⁻¹.val *ᵥ g.vec, g.deg⟩, fun g => by simp, fun g => by simp⟩ fun g k => ?_⟩
  refine Deck.ext ?_ rfl
  change P.val *ᵥ (g * k).vec = P.val *ᵥ g.vec + (B ^ g.deg).val *ᵥ (P.val *ᵥ k.vec)
  rw [Deck.vec_mul, mulVec_add, mulVec_mulVec, mulVec_mulVec, hpow]

/-- A matrix and its inverse have isomorphic groups `ℤ² ⋊ ℤ`. -/
theorem deck_inv (A : SL(2, ℤ)) : Nonempty (Deck A⁻¹ ≃* Deck A) :=
  ⟨MulEquiv.mk' ⟨fun g => ⟨g.vec, -g.deg⟩, fun g => ⟨g.vec, -g.deg⟩, fun g => by simp,
    fun g => by simp⟩ fun g k => by
      refine Deck.ext ?_ (neg_add _ _)
      change (g * k).vec = _ + _ *ᵥ _
      rw [Deck.vec_mul, inv_zpow']
      rfl⟩

/-- The inverse of a matrix of determinant `1` is conjugate to its transpose. -/
theorem isConj_transpose (A : SL(2, ℤ)) : IsConj (A : GL (Fin 2) ℤ)⁻¹ A.transpose := by
  have h : ModularGroup.S * A⁻¹ * ModularGroup.S⁻¹ = A.transpose := by
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      ModularGroup.coe_S, mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  exact isConj_iff.2 ⟨ModularGroup.S, by rw [← h]; simp⟩

/-- The torus bundle of the identity is the three-dimensional torus: its group is abelian. -/
theorem mul_comm_of_one (g h : TorusBundleGroup 1) : g * h = h * g := by
  refine (deckEquiv 1).injective ?_
  have key (g h : Deck (1 : SL(2, ℤ)).transpose) : g * h = h * g := by
    refine Deck.ext ?_ (add_comm _ _)
    have h1 (n : ℤ) : ((1 : SL(2, ℤ)).transpose ^ n) = 1 := by
      rw [show (1 : SL(2, ℤ)).transpose = 1 from Subtype.ext transpose_one, _root_.one_zpow]
    rw [Deck.vec_mul, Deck.vec_mul, h1, h1]
    simp [add_comm]
  rw [map_mul, map_mul, key]

/-- Conjugate elements have conjugate inverses. -/
theorem isConj_inv {G : Type*} [Group G] {g h : G} : IsConj g⁻¹ h⁻¹ ↔ IsConj g h := by
  simp only [isConj_iff, ← conj_inv, _root_.inv_inj]

/-- Being conjugate up to inversion is an equivalence relation. -/
theorem equivalence_isConjUpToInverse : Equivalence IsConjUpToInverse where
  refl A := Or.inl (IsConj.refl A)
  symm {A B} h := h.imp IsConj.symm fun h => isConj_inv.1 (by rw [inv_inv]; exact h.symm)
  trans {A B C} := by
    have h (g k : GL (Fin 2) ℤ) : IsConj g k⁻¹ ↔ IsConj g⁻¹ k := by
      rw [← isConj_inv, inv_inv]
    rintro (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr ((h A C).2 (((h A B).1 h1).trans h2))
    · exact Or.inl (h1.trans (isConj_inv.1 (by rw [inv_inv]; exact h2)))

/-- A matrix is conjugate up to inversion to its inverse. -/
theorem isConjUpToInverse_inv (A : GL (Fin 2) ℤ) : IsConjUpToInverse A A⁻¹ :=
  Or.inr (by rw [inv_inv])

/-- **The groups of two torus bundles are isomorphic exactly if the monodromies are conjugate up
to inversion**, when their traces are not two. -/
theorem isConjUpToInverse_iff (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2)
    (hB : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2) :
    Nonempty (TorusBundleGroup A ≃* TorusBundleGroup B) ↔
      IsConjUpToInverse (A : GL (Fin 2) ℤ) B := by
  have hT (C : SL(2, ℤ)) : IsConj (C.transpose : GL (Fin 2) ℤ) (C : GL (Fin 2) ℤ)⁻¹ :=
    (isConj_transpose C).symm
  constructor
  · rintro ⟨φ⟩
    obtain ⟨P, hP⟩ := Deck.exists_conj_of_mulEquiv (A := A.transpose) (B := B.transpose)
      (by simpa using hA) (by simpa using hB) ((deckEquiv A).symm.trans (φ.trans (deckEquiv B)))
    refine hP.imp (fun h => ?_) fun h => ?_
    · exact isConj_inv.1 (((isConj_transpose A).trans (isConj_iff.2 ⟨P, h⟩)).trans (hT B))
    · refine isConj_inv.1 (((isConj_transpose A).trans (isConj_iff.2 ⟨P, h⟩)).trans ?_)
      exact isConj_inv.2 (hT B)
  · rintro (h | h)
    · obtain ⟨e⟩ := deck_of_isConj (A := A.transpose) (B := B.transpose)
        (((hT A).trans (isConj_inv.2 h)).trans (isConj_transpose B))
      exact ⟨(deckEquiv A).trans (e.trans (deckEquiv B).symm)⟩
    · obtain ⟨e⟩ := deck_of_isConj (A := A.transpose) (B := B.transpose⁻¹) (by
        rw [map_inv]
        exact ((hT A).trans (isConj_inv.2 h)).trans (isConj_inv.2 (isConj_transpose B)))
      obtain ⟨f⟩ := deck_inv B.transpose
      exact ⟨(deckEquiv A).trans (e.trans (f.trans (deckEquiv B).symm))⟩

/-- **The group `Γ_A` is the fundamental group of the torus bundle with monodromy `A`.** -/
theorem nonempty_fundamentalGroup (A : SL(2, ℤ)) (x : Manifold3.TorusBundle A) :
    Nonempty (TorusBundleGroup A ≃* FundamentalGroup (Manifold3.TorusBundle A) x) := by
  have hp := isQuotientCoveringMap_deck isOpenQuotientMap_torusProj torusProj_eq_iff
    (torusAutomorphism_torusProj A⁻¹) (MappingTorusB.isPresentation_mk _)
  obtain ⟨e, he⟩ := hp.toIsQuotientMap.surjective x
  obtain ⟨f⟩ := deck_of_isConj (A := A⁻¹) (B := A.transpose)
    (by rw [map_inv]; exact isConj_transpose A)
  exact ⟨(deckEquiv A).trans (f.symm.trans
    ((hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.inv' _).symm).symm)⟩

end Conjugation

section Hyperbolic

variable {A : Matrix (Fin 2) (Fin 2) ℤ}

/-- The eigenvalues of an integral matrix of size two. -/
theorem isRoot_charpoly_iff (z : ℂ) : (A.map (Int.castRingHom ℂ)).charpoly.IsRoot z ↔
    z ^ 2 - A.trace * z + A.det = 0 := by
  rw [charpoly_fin_two, Polynomial.IsRoot]
  simp [trace_fin_two, det_fin_two]

/-- **A matrix of determinant `1` is hyperbolic exactly if its trace is larger than two in
absolute value.** -/
theorem isAnosovMatrix_iff_two_lt (hA : A.det = 1) : IsAnosovMatrix A ↔ 2 < |A.trace| := by
  simp only [IsAnosovMatrix, isRoot_charpoly_iff, hA, isUnit_one, true_and, Int.cast_one]
  constructor
  · intro h
    by_contra! ht
    have h4 : 0 ≤ 1 - ((A.trace : ℝ) / 2) ^ 2 := by
      have : ((A.trace : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [sq_le_sq]
        exact_mod_cast ht
      linarith
    have hs := Real.sq_sqrt h4
    refine h ⟨A.trace / 2, √(1 - ((A.trace : ℝ) / 2) ^ 2)⟩ ?_ ?_
    · apply Complex.ext
      · simp [pow_two] at hs ⊢
        linarith
      · simp [pow_two]
        ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      nlinarith
  · intro ht z hz h1
    have h2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Complex.one_re, Complex.zero_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, add_zero, Complex.one_im, Complex.zero_im] at hre him
    have ht2 : (A.trace : ℝ) = 2 * z.re := by
      linear_combination (-z.re) * hre - z.im * him + (2 * z.re - A.trace - z.re) * h2
    have ht' : (2 : ℝ) < |(A.trace : ℝ)| := by exact_mod_cast ht
    rw [ht2, abs_mul, abs_two] at ht'
    have hx : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h1.le
    linarith

/-- **A matrix of determinant `-1` is hyperbolic exactly if its trace is not zero.** -/
theorem isAnosovMatrix_iff_ne_zero (hA : A.det = -1) : IsAnosovMatrix A ↔ A.trace ≠ 0 := by
  simp only [IsAnosovMatrix, isRoot_charpoly_iff, hA, (isUnit_one.neg : IsUnit (-1 : ℤ)),
    true_and]
  constructor
  · intro h ht
    exact h 1 (by simp [ht]) (by simp)
  · intro ht z hz h1
    have h2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Complex.neg_re, Complex.one_re, Complex.zero_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, add_zero, Complex.neg_im, Complex.one_im,
      Complex.zero_im, Int.cast_neg, Int.cast_one, neg_zero] at hre him
    have ht2 : (A.trace : ℝ) = 0 := by
      linear_combination (-z.re) * hre - z.im * him + (- A.trace + z.re) * h2
    exact ht (by exact_mod_cast ht2)

end Hyperbolic

section Examples

/-- The matrix `!![2, 1; 1, 1]` of the cat map and `!![1, 1; 1, 0]`, of determinant `-1`, are
hyperbolic. -/
theorem isAnosovMatrix_examples :
    IsAnosovMatrix !![2, 1; 1, 1] ∧ IsAnosovMatrix !![1, 1; 1, 0] := by
  rw [isAnosovMatrix_iff_two_lt (by simp [det_fin_two]),
    isAnosovMatrix_iff_ne_zero (by simp [det_fin_two])]
  simp [trace_fin_two]

/-- The identity, a rotation, a shear, a reflection and the matrix `2`, which is not invertible
over the integers, are not hyperbolic. -/
theorem not_isAnosovMatrix_examples : ¬ IsAnosovMatrix 1 ∧ ¬ IsAnosovMatrix !![0, -1; 1, 0] ∧
    ¬ IsAnosovMatrix !![1, 1; 0, 1] ∧ ¬ IsAnosovMatrix !![1, 0; 0, -1] ∧
    ¬ IsAnosovMatrix !![2, 0; 0, 2] := by
  rw [isAnosovMatrix_iff_two_lt det_one, isAnosovMatrix_iff_two_lt (by simp [det_fin_two]),
    isAnosovMatrix_iff_two_lt (by simp [det_fin_two]),
    isAnosovMatrix_iff_ne_zero (by simp [det_fin_two])]
  refine ⟨by simp, by simp [trace_fin_two], by simp [trace_fin_two],
    by simp [trace_fin_two], fun h => ?_⟩
  have h4 := h.1
  rw [det_fin_two, Int.isUnit_iff] at h4
  simp at h4

/-- **Stebe's pairs:** the groups of the torus bundles of the two matrices of a pair are not
isomorphic, although the matrices are conjugate modulo every positive integer. -/
theorem not_nonempty_series (k : ℕ) :
    ¬ IsConjUpToInverse (seriesA ^ (k + 1) : GL (Fin 2) ℤ) (seriesB ^ (k + 1)) := by
  rintro (h | h) <;> obtain ⟨P, hP⟩ := isConj_iff.1 h
  · exact (series_pow_not_conj k P).1 (by simpa using hP)
  · exact (series_pow_not_conj k P).2 (by simpa using hP)

end Examples

end Published3.TorusBundleGroupSanity
