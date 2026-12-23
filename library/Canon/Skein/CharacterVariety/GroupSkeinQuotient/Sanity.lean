import Canon.Skein.CharacterVariety.GroupSkeinQuotient
import Canon.Lemmas.CharacterVariety.GroupSkein

/-!
# Tests for `Skein.SkeinAlgebraOfGroup`

The defining relations in terms of the classes `[g]`, the universal property, the agreement with
the other presentation of the skein algebra of a group in the library, and examples: the
scalars embed, the infinite cyclic group gives a polynomial ring, and characters of `SL₂`
representations give homomorphisms.
-/

namespace Skein

namespace SkeinAlgebraOfGroup

section Relations

universe u v w

/-- Every generator of the ideal has class `0`. -/
theorem mk_eq_zero_of_mem (R : Type u) (G : Type v) [CommRing R] [Group G]
    {x : TensorAlgebra R (G →₀ R)} (hx : x ∈ groupSkeinGenerators R G) : mk R G x = 0 := by
  have h : mk R G x = mk R G 0 :=
    RingQuot.mkAlgHom_rel R (show x - 0 ∈ groupSkeinGenerators R G by rwa [sub_zero])
  rwa [map_zero] at h

/-- The quotient map is onto. -/
theorem mk_surjective (R : Type u) (G : Type v) [CommRing R] [Group G] :
    Function.Surjective (mk R G) :=
  RingQuot.mkAlgHom_surjective R _

/-- Value: the class of the neutral element is the scalar `2`. -/
theorem cls_one (R : Type u) (G : Type v) [CommRing R] [Group G] : cls R (1 : G) = 2 := by
  have h := mk_eq_zero_of_mem R G (x := TensorAlgebra.ι R (Finsupp.single 1 1) - 2) (Or.inl rfl)
  rw [map_sub, map_ofNat] at h
  exact sub_eq_zero.1 h

/-- The classes of two group elements commute. -/
theorem cls_mul_comm (R : Type u) (G : Type v) [CommRing R] [Group G] (g h : G) :
    cls R g * cls R h = cls R h * cls R g := by
  have k := mk_eq_zero_of_mem R G
    (x := TensorAlgebra.ι R (Finsupp.single g 1) * TensorAlgebra.ι R (Finsupp.single h 1) -
      TensorAlgebra.ι R (Finsupp.single h 1) * TensorAlgebra.ι R (Finsupp.single g 1))
    (Or.inr (Or.inl ⟨g, h, rfl⟩))
  rw [map_sub, map_mul, map_mul] at k
  exact sub_eq_zero.1 k

/-- The product of two classes: `[g][h] = [gh] + [gh⁻¹]`. -/
theorem cls_mul_cls (R : Type u) (G : Type v) [CommRing R] [Group G] (g h : G) :
    cls R g * cls R h = cls R (g * h) + cls R (g * h⁻¹) := by
  have k := mk_eq_zero_of_mem R G
    (x := TensorAlgebra.ι R (Finsupp.single g 1) * TensorAlgebra.ι R (Finsupp.single h 1) -
      TensorAlgebra.ι R (Finsupp.single (g * h) 1) - TensorAlgebra.ι R (Finsupp.single (g * h⁻¹) 1))
    (Or.inr (Or.inr ⟨g, h, rfl⟩))
  rw [map_sub, map_sub, map_mul, sub_sub] at k
  exact sub_eq_zero.1 k

/-- An element and its inverse have the same class. -/
theorem cls_inv (R : Type u) (G : Type v) [CommRing R] [Group G] (g : G) :
    cls R g⁻¹ = cls R g := by
  have h1 := cls_mul_cls R G 1 g
  rw [cls_one, one_mul, one_mul, two_mul] at h1
  exact (add_left_cancel h1).symm

/-- Two algebra homomorphisms out of the skein algebra that agree on the classes of the group
elements are equal: the classes generate. -/
theorem algHom_ext (R : Type u) (G : Type v) [CommRing R] [Group G] {A : Type w} [Semiring A]
    [Algebra R A] {φ ψ : SkeinAlgebraOfGroup R G →ₐ[R] A}
    (h : ∀ g : G, φ (cls R g) = ψ (cls R g)) : φ = ψ := by
  have key : φ.comp (mk R G) = ψ.comp (mk R G) := by
    apply TensorAlgebra.hom_ext
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    simpa [cls] using h g
  ext x
  obtain ⟨x, rfl⟩ := mk_surjective R G x
  exact congrArg (fun f => f x) key

/-- Universal property: a function `f` on the group with values in an `R`-algebra such that
`f 1 = 2`, the values commute and `f g * f h = f (g h) + f (g h⁻¹)` extends in exactly one way to
an algebra homomorphism defined on the skein algebra. -/
theorem exists_unique_lift (R : Type u) (G : Type v) [CommRing R] [Group G] {A : Type w}
    [Ring A] [Algebra R A] (f : G → A) (h1 : f 1 = 2) (hc : ∀ g h, f g * f h = f h * f g)
    (hm : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) :
    ∃! φ : SkeinAlgebraOfGroup R G →ₐ[R] A, ∀ g, φ (cls R g) = f g := by
  have hι : ∀ g : G, TensorAlgebra.lift R (Finsupp.linearCombination R f)
      (TensorAlgebra.ι R (Finsupp.single g 1)) = f g := fun g => by simp
  let φ : SkeinAlgebraOfGroup R G →ₐ[R] A :=
    RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (Finsupp.linearCombination R f), by
      intro a b hab
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      rcases hab with h | ⟨g, k, h⟩ | ⟨g, k, h⟩ <;> rw [h]
      · rw [map_sub, hι, h1, map_ofNat, sub_self]
      · rw [map_sub, map_mul, map_mul, hι, hι, hc g k, sub_self]
      · rw [map_sub, map_sub, map_mul, hι, hι, hι, hι, hm g k, add_sub_cancel_left, sub_self]⟩
  have hφ : ∀ g, φ (cls R g) = f g := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (hι g)
  exact ⟨φ, hφ, fun ψ hψ => algHom_ext R G fun g => by rw [hψ g, hφ g]⟩

end Relations

section Links

universe u v

/-- Agreement with `CharacterVariety.GroupSkeinAlgebra`, the quotient of the same tensor algebra
by the relations written as pairs: the two algebras are isomorphic, the class of `g` going to the
class of `g`. -/
theorem exists_algEquiv_groupSkeinAlgebra (R : Type u) (G : Type v) [CommRing R] [Group G] :
    ∃ e : SkeinAlgebraOfGroup R G ≃ₐ[R] CharacterVariety.GroupSkeinAlgebra R G,
      ∀ g, e (cls R g) = CharacterVariety.GroupSkeinAlgebra.of R g := by
  obtain ⟨φ, hφ, -⟩ := exists_unique_lift R G (CharacterVariety.GroupSkeinAlgebra.of R)
    CharacterVariety.GroupSkeinAlgebra.of_one
    (fun g h => CharacterVariety.GroupSkeinAlgebra.of_mul_of_comm g h)
    (fun g h => CharacterVariety.GroupSkeinAlgebra.of_mul_of g h)
  refine ⟨AlgEquiv.ofAlgHom φ (CharacterVariety.GroupSkeinAlgebra.lift (R := R) (cls R)
    (cls_one R G) (cls_mul_comm R G) (cls_mul_cls R G)) ?_ ?_, hφ⟩
  · exact CharacterVariety.GroupSkeinAlgebra.algHom_ext fun g => by
      rw [AlgHom.comp_apply, CharacterVariety.GroupSkeinAlgebra.lift_of, hφ, AlgHom.id_apply]
  · exact algHom_ext R G fun g => by
      rw [AlgHom.comp_apply, hφ, CharacterVariety.GroupSkeinAlgebra.lift_of, AlgHom.id_apply]

end Links

section Examples

universe u v

/-- The skein algebra of a group is commutative. -/
theorem mul_comm' (R : Type u) (G : Type v) [CommRing R] [Group G]
    (a b : SkeinAlgebraOfGroup R G) : a * b = b * a := by
  obtain ⟨e, -⟩ := exists_algEquiv_groupSkeinAlgebra R G
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- The scalars embed: `R → S(G; R)` is injective for every group. -/
theorem algebraMap_injective (R : Type u) (G : Type v) [CommRing R] [Group G] :
    Function.Injective (algebraMap R (SkeinAlgebraOfGroup R G)) := by
  obtain ⟨φ, -, -⟩ := exists_unique_lift R G (A := R) (fun _ => 2) rfl (fun _ _ => rfl)
    (fun _ _ => by norm_num)
  exact Function.LeftInverse.injective (g := φ) φ.commutes

/-- The character of a representation in `SL₂(R)` extends to an algebra homomorphism from the
skein algebra to `R`, sending the class of `g` to the trace of the matrix of `g`. -/
theorem exists_character_hom (R : Type u) (G : Type v) [CommRing R] [Group G]
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃ φ : SkeinAlgebraOfGroup R G →ₐ[R] R,
      ∀ g, φ (cls R g) = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨φ, hφ, -⟩ := exists_unique_lift R G
    (fun g => Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R)) (by simp) (fun _ _ => mul_comm _ _)
    (fun g h => by
      rw [Matrix.SpecialLinearGroup.trace_mul_trace_fin_two, map_mul, map_mul, map_inv])
  exact ⟨φ, hφ⟩

/-- The skein algebra of the infinite cyclic group is the polynomial ring in the class of a
generator; the class of `n` is the Chebyshev polynomial `C n`. -/
theorem exists_algEquiv_polynomial (R : Type u) [CommRing R] :
    ∃ e : SkeinAlgebraOfGroup R (Multiplicative ℤ) ≃ₐ[R] Polynomial R,
      e (cls R (Multiplicative.ofAdd 1)) = Polynomial.X ∧
        ∀ n : ℤ, e (cls R (Multiplicative.ofAdd n)) = Polynomial.Chebyshev.C R n := by
  obtain ⟨e, he⟩ := exists_algEquiv_groupSkeinAlgebra R (Multiplicative ℤ)
  have h : ∀ n : ℤ, (e.trans CharacterVariety.GroupSkeinAlgebra.equivPolynomial)
      (cls R (Multiplicative.ofAdd n)) = Polynomial.Chebyshev.C R n := fun n => by
    rw [AlgEquiv.trans_apply, he, CharacterVariety.GroupSkeinAlgebra.equivPolynomial_of]
    rfl
  exact ⟨e.trans CharacterVariety.GroupSkeinAlgebra.equivPolynomial,
    (h 1).trans (Polynomial.Chebyshev.C_one R), h⟩

/-- Over `ℚ`, the class of a generator of the infinite cyclic group is not the class `2` of the
neutral element. -/
theorem cls_ofAdd_one_ne_two : cls ℚ (Multiplicative.ofAdd (1 : ℤ)) ≠ 2 := by
  obtain ⟨e, he, -⟩ := exists_algEquiv_polynomial ℚ
  intro h
  have h2 := congrArg e h
  rw [he, map_ofNat] at h2
  have h3 := congrArg (Polynomial.eval 0) h2
  simp at h3

end Examples

end SkeinAlgebraOfGroup

end Skein
