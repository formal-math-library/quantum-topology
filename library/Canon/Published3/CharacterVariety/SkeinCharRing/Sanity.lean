import Canon.Published3.CharacterVariety.SkeinCharRing
import Canon.Lemmas.CharacterVariety.SkeinFreeTwo
import Canon.Lemmas.CharacterVariety.SkeinAbelian

/-!
# Tests for the isomorphism of the skein algebra of a group with its universal character ring

The homomorphism is the only one that sends classes to traces. Composed with a point of the
universal representation ring it is the character of the representation at that point. Over a field
of characteristic zero it has an inverse, which sends traces to classes. For the infinite cyclic
group both rings are polynomial rings in one variable and the traces of the powers are Chebyshev
polynomials; for the free group of rank two they are polynomial rings in three traces. In
characteristic two the homomorphism is not injective in general: for the group of order two it
kills the class of the generator.
-/

namespace Published3.GroupSkein.Sanity

open CharacterVariety

section Hom

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

/-- Value. The class of `γ` goes to the trace of the universal representation at `γ`. -/
theorem toCharRing_class (γ : Γ) :
    toCharRing k Γ (GroupSkeinAlgebra.of k γ) = CharRing.tr k Γ γ :=
  GroupSkeinAlgebra.lift_of _ _ _ _ γ

/-- Property. It is the only algebra homomorphism that sends the class of every `γ` to the trace of
the universal representation at `γ`. -/
theorem eq_toCharRing_iff (φ : GroupSkeinAlgebra k Γ →ₐ[k] CharRing k Γ) :
    φ = toCharRing k Γ ↔ ∀ γ, φ (GroupSkeinAlgebra.of k γ) = CharRing.tr k Γ γ := by
  constructor
  · rintro rfl γ
    exact toCharRing_class k Γ γ
  · intro h
    exact GroupSkeinAlgebra.algHom_ext fun γ => by rw [h γ, toCharRing_class]

variable {k Γ}

/-- Property. At the point of the universal representation ring given by a representation `ρ` in
`SL₂(B)`, the image of the class of `γ` has the value `tr (ρ γ)`. -/
theorem liftHom_toCharRing_class {B : Type*} [CommRing B] [Algebra k B]
    (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) B) (γ : Γ) :
    RepRing.liftHom ρ (toCharRing k Γ (GroupSkeinAlgebra.of k γ) : RepRing k Γ)
      = Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) B) := by
  rw [toCharRing_class]
  exact RepRing.liftHom_trace_univMatrix ρ γ

/-- Property. It is the homomorphism used in the lemmas on skein algebras of groups. -/
theorem toCharRing_eq_lemma : toCharRing k Γ = GroupSkeinAlgebra.toCharRing k :=
  rfl

end Hom

section CharTwo

/-- A matrix of determinant one whose square is the identity has trace zero in characteristic
two. -/
private theorem trace_eq_zero_of_mul_self {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (A : Matrix (Fin 2) (Fin 2) R) (hd : A.det = 1) (hA : A * A = 1) : A.trace = 0 := by
  have h00 := congrFun (congrFun hA 0) 0
  have h01 := congrFun (congrFun hA 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne] at h00 h01
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two]
  linear_combination (-(A 0 0 + A 1 1)) * hd + (A 1 1) * h00 - A 1 0 * h01 + (A 1 1) * hd
    + A 1 1 * h2

/-- Non-example. Over the field with two elements the homomorphism is not injective for the group
of order two: it kills the class of the generator, which is not zero. So the isomorphism needs a
hypothesis on the characteristic. -/
theorem not_injective_char_two :
    ¬ Function.Injective (toCharRing (ZMod 2) (Multiplicative (ZMod 2))) := by
  intro h
  refine GroupSkeinAlgebra.of_gen_zmod_two_ne_zero (h ?_)
  rw [toCharRing_class, map_zero]
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  refine Subtype.ext (trace_eq_zero_of_mul_self ?_ _ (RepRing.det_univMatrix _ _ _) ?_)
  · have := congrArg (algebraMap (ZMod 2) (RepRing (ZMod 2) (Multiplicative (ZMod 2))))
      (show (2 : ZMod 2) = 0 from rfl)
    rwa [map_ofNat, map_zero] at this
  · rw [← RepRing.univMatrix_mul, hg, RepRing.univMatrix_one]

end CharTwo

section Iso

variable (k : Type*) [Field k] [CharZero k] (Γ : Type*) [Group Γ]

/-- Value. The isomorphism sends the class of `γ` to the trace of the universal representation
at `γ`. -/
theorem equivCharRing_class (γ : Γ) :
    equivCharRing k Γ (GroupSkeinAlgebra.of k γ) = CharRing.tr k Γ γ :=
  toCharRing_class k Γ γ

/-- Value. Its inverse sends the trace of the universal representation at `γ` to the class
of `γ`. -/
theorem equivCharRing_symm_tr (γ : Γ) :
    (equivCharRing k Γ).symm (CharRing.tr k Γ γ) = GroupSkeinAlgebra.of k γ := by
  rw [AlgEquiv.symm_apply_eq, equivCharRing_class]

/-- Property. It is the only isomorphism that sends the class of every `γ` to the trace of the
universal representation at `γ`. -/
theorem eq_equivCharRing_iff (e : GroupSkeinAlgebra k Γ ≃ₐ[k] CharRing k Γ) :
    e = equivCharRing k Γ ↔ ∀ γ, e (GroupSkeinAlgebra.of k γ) = CharRing.tr k Γ γ := by
  constructor
  · rintro rfl γ
    exact equivCharRing_class k Γ γ
  · intro h
    have h' : (e : GroupSkeinAlgebra k Γ →ₐ[k] CharRing k Γ) = toCharRing k Γ :=
      (eq_toCharRing_iff k Γ _).2 h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h' x

/-- Property. It is the isomorphism used in the lemmas on skein algebras of groups, and for a
commutative group and for the free group of rank two it is the one constructed there for these
groups. -/
theorem equivCharRing_eq_lemma : equivCharRing k Γ = GroupSkeinAlgebra.equivCharRing k Γ ∧
    (∀ (A : Type) [CommGroup A] [Invertible (2 : k)],
      equivCharRing k A = GroupSkeinAlgebra.equivCharRingOfComm k A) ∧
    equivCharRing k (FreeGroup (Fin 2)) = GroupSkeinAlgebra.equivCharRingFreeGroupTwo k :=
  ⟨rfl, fun _ _ _ => rfl, rfl⟩

/-- Example. For the infinite cyclic group the universal character ring is the polynomial ring in
one variable, and the isomorphism carries the class of `n` to the Chebyshev polynomial `C n`,
normalised by `C 0 = 2` and `C 1 = X`. -/
theorem integers (n : ℤ) :
    CharRing.equivPolynomial k (equivCharRing k (Multiplicative ℤ)
      (GroupSkeinAlgebra.of k (Multiplicative.ofAdd n))) = Polynomial.Chebyshev.C k n := by
  rw [equivCharRing_class, CharRing.equivPolynomial_tr]
  rfl

/-- Example. For the free group on `a` and `b` the universal character ring is the polynomial ring
in three variables, and the isomorphism carries the classes of `a`, `b` and `a b` to them. -/
theorem free_group_two :
    CharRing.frickeEquiv k (equivCharRing k (FreeGroup (Fin 2))
        (GroupSkeinAlgebra.of k (FreeGroup.of 0))) = MvPolynomial.X 0 ∧
      CharRing.frickeEquiv k (equivCharRing k (FreeGroup (Fin 2))
        (GroupSkeinAlgebra.of k (FreeGroup.of 1))) = MvPolynomial.X 1 ∧
      CharRing.frickeEquiv k (equivCharRing k (FreeGroup (Fin 2))
        (GroupSkeinAlgebra.of k (FreeGroup.of 0 * FreeGroup.of 1))) = MvPolynomial.X 2 := by
  rw [equivCharRing_class, equivCharRing_class, equivCharRing_class]
  exact ⟨CharRing.frickeEquiv_tr_of_zero k, CharRing.frickeEquiv_tr_of_one k,
    CharRing.frickeEquiv_tr_mul k⟩

end Iso

end Published3.GroupSkein.Sanity
