/-
The Tambara–Yamagami classification theorem: proof.
-/
import Canon.Lemmas.TambaraYamagami.GradedClassification
import Canon.Lemmas.TambaraYamagami.GroupOfSimples
import Canon.Lemmas.TambaraYamagami.Model
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Lemmas.TensorCat.Functor
import Canon.TambaraYamagami.Basic.Statements

/-!
# The Tambara–Yamagami classification theorem: proof
-/

namespace TambaraYamagami

open CategoryTheory MonoidalCategory

universe w v u uA uA'

/-- The Tambara–Yamagami classification theorem: a fusion category graded by the group of
order two with pointed trivial component and one simple object in the other component is
tensor equivalent to some `TY(A, χ, τ)`, every `TY(A, χ, τ)` is such a category, and two of
them are tensor equivalent exactly when their triples are isomorphic.

Route: the route of Tambara and Yamagami, to whom the cited source refers; the way of Etingof,
Nikshych and Ostrik, by invertible bimodule categories over the trivial component and the cohomology
of the group of order two, is not taken. Existence: the simple objects of the trivial component and
the simple object of the other component are labelled by a finite set with one more element
(`exists_isLabelling`); they realise the Tambara–Yamagami fusion rules for a group structure on the
labels, and the associativity constraints in bases of the fusion channels solve the pentagon
equations (`FSymbol.Realization.fSymbol_pentagon`); every solution is gauge equivalent to the
standard one of a symmetric non-degenerate bicharacter `χ` and a scalar `τ`, which forces the group
to be commutative (`exists_gauge_eq_fSymbol`, assembled in `IsLabelling.exists_datum_realization`);
a category is reconstructed up to tensor equivalence from its F-symbols
(`FSymbol.exists_monoidal_equivalence`), and the model `TY(A, χ, τ)` has the standard F-symbols
(`realization_fSymbol`), which gives `exists_datum_isTensorEquivalent`. The model is a fusion
category (`isFusion`), graded by the degrees of its simple objects (`grading`,
`isPointed_grading_one`), and its simple objects, fusion rules and duals are read off its
construction (`exists_simples_grading`). In both cases the labels form the group of simple objects
of the trivial component, because an object of that component is simple in it exactly when it is
simple in the category (`TensorCat.Grading.isGroupOfSimples_of_labelling`). Its spherical structures
(`exists_isSpherical_dim_TY`) are assembled from dualities of the simple objects that are two-sided,
the left evaluation of `m` being rescaled by the sign `δ τ`: the two rotations of the basis vector
of every fusion channel have the same coefficient in the F-symbols (`fSymbol_pivotal`), so the
dualities of all objects form a pivotal structure (`FSymbol.Realization.exists_isSpherical_dim`),
both traces of an endomorphism are the same sum over the simple summands, and the dimension of a
simple object is the loop of its duality. Equivalence of two models (`isTensorEquivalent_iff`): if
the triples are isomorphic the reconstruction theorem applies after relabelling
(`exists_monoidal_equivalence_of_mulEquiv`). Departure: for the converse Tambara and Yamagami
compare solutions of the pentagon equations up to gauge, whereas here `χ` and `τ` are read off the
associativity constraints as two scalars that do not depend on choices and are preserved by linear
monoidal functors (`exists_mulEquiv_of_realizations`). The last clause follows because tensor
equivalences can be inverted and composed (`TensorCat.IsTensorEquivalent.symm`,
`TensorCat.IsTensorFunctor.of_isEquivalence`). Departure: characteristic zero is not used. -/
theorem classification_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [TensorCat.IsFusion k C] (γ : TensorCat.Grading (Multiplicative (ZMod 2)) C),
        TensorCat.IsPointed (γ.component 1).FullSubcategory →
        (∃ M : C, γ.component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
          ∀ N : C, γ.component (Multiplicative.ofAdd 1) N → Simple N → Nonempty (N ≅ M)) →
        ∃ (A : Type uA) (_ : CommGroup A) (_ : Fintype A) (_ : DecidableEq A) (d : Datum k A),
          TensorCat.IsTensorEquivalent k C (TY d).1 ∧
            ∃ x : A → (γ.component 1).FullSubcategory, TensorCat.IsGroupOfSimples x) ∧
      ∀ (A : Type uA) [CommGroup A] [Fintype A] [DecidableEq A] (d : Datum k A),
        (TensorCat.IsFusion k (TY d).1 ∧
          ∃ (γ : TensorCat.Grading (Multiplicative (ZMod 2)) (TY d).1) (S : A → (TY d).1)
            (M : (TY d).1),
            TensorCat.IsPointed (γ.component 1).FullSubcategory ∧
            (∃ x : A → (γ.component 1).FullSubcategory,
              TensorCat.IsGroupOfSimples x ∧ ∀ a, (x a).obj = S a) ∧
            (∀ a, Simple (S a)) ∧
            (γ.component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
              ∀ N : (TY d).1, γ.component (Multiplicative.ofAdd 1) N → Simple N →
                Nonempty (N ≅ M)) ∧
            (∀ X : (TY d).1, Simple X → (∃ a, Nonempty (X ≅ S a)) ∨ Nonempty (X ≅ M)) ∧
            Nonempty (S 1 ≅ 𝟙_ (TY d).1) ∧
            (∀ a b, Nonempty (S (a * b) ≅ S a ⊗ S b)) ∧
            (∀ a, Nonempty (S a ⊗ M ≅ M) ∧ Nonempty (M ⊗ S a ≅ M)) ∧
            (∃ b : Limits.Bicone S, b.pt = M ⊗ M ∧ Nonempty b.IsBilimit) ∧
            (∀ a, Nonempty (ExactPairing (S a) (S a⁻¹))) ∧ Nonempty (ExactPairing M M) ∧
            ∀ δ : k, δ ^ 2 = (Fintype.card A : k) →
              ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1),
                IsSpherical (TY d).1 ∧ (∀ a, PivotalCategoryB.dim (S a) = 𝟙 (𝟙_ (TY d).1)) ∧
                  PivotalCategoryB.dim M = δ • 𝟙 (𝟙_ (TY d).1)) ∧
        ∀ (A' : Type uA') [CommGroup A'] [Fintype A'] [DecidableEq A'] (d' : Datum k A'),
          (TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1 ↔
            d'.τ = d.τ ∧ ∃ f : A ≃* A', ∀ a b, d'.χ (f a) (f b) = d.χ a b) ∧
          ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
            (C' : Type u) [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C'],
            TensorCat.IsTensorEquivalent k C (TY d).1 →
            TensorCat.IsTensorEquivalent k C' (TY d').1 →
              (TensorCat.IsTensorEquivalent k C C' ↔
                d'.τ = d.τ ∧ ∃ f : A ≃* A', ∀ a b, d'.χ (f a) (f b) = d.χ a b) := by
  refine ⟨fun C _ _ _ _ _ γ hp hm => ?_,
    fun A _ _ _ d => ⟨⟨isFusion d, by
        have := isFusion d
        obtain ⟨S, M, h1, h2, hM, hall, hone, hmul, hrest⟩ := exists_simples_grading d
        exact ⟨grading d, S, M, isPointed_grading_one d,
          ⟨_, TensorCat.Grading.isGroupOfSimples_of_labelling k (grading d)
            (TensorCat.IsFusion.simple_unit k _) S h1 h2 hmul,
            fun _ => rfl⟩, fun a => (h1 a).2, hM, hall, hone, hmul, hrest⟩⟩,
      fun A' _ _ _ d' => ⟨isTensorEquivalent_iff d d',
        fun C _ _ _ _ C' _ _ _ _ hC hC' => ⟨fun h => ?_, fun h => ?_⟩⟩⟩⟩
  · obtain ⟨A, _, _, _, d, hE, S, h1, h2, h3⟩ := exists_datum_isTensorEquivalent k γ hp hm
    exact ⟨A, inferInstance, inferInstance, inferInstance, d, hE, _,
      TensorCat.Grading.isGroupOfSimples_of_labelling k γ (TensorCat.IsFusion.simple_unit k _)
        S h1 h2 h3⟩
  · obtain ⟨F₁, _, hF₁, _⟩ := hC.symm
    obtain ⟨F₂, _, hF₂, _⟩ := h
    obtain ⟨F₃, _, hF₃, _⟩ := hC'
    have := hF₁.additive
    have := hF₂.additive
    have := hF₃.additive
    have := hF₁.linear
    have := hF₂.linear
    have := hF₃.linear
    exact (isTensorEquivalent_iff d d').1 ⟨F₁ ⋙ F₂ ⋙ F₃, inferInstance,
      TensorCat.IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  · obtain ⟨F₁, _, hF₁, _⟩ := hC
    obtain ⟨F₂, _, hF₂, _⟩ := (isTensorEquivalent_iff d d').2 h
    obtain ⟨F₃, _, hF₃, _⟩ := hC'.symm
    have := hF₁.additive
    have := hF₂.additive
    have := hF₃.additive
    have := hF₁.linear
    have := hF₂.linear
    have := hF₃.linear
    exact ⟨F₁ ⋙ F₂ ⋙ F₃, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence _,
      inferInstance⟩

end TambaraYamagami
