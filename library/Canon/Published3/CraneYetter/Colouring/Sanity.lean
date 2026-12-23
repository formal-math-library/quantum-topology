/-
Tests for the colourings of the Crane–Yetter state sum.
-/
import Canon.CraneYetter.FifteenJ.Sanity
import Canon.Lemmas.Links3.CraneYetter.Plane
import Canon.Published3.CraneYetter.Colouring

/-!
# Tests for the colourings of the Crane–Yetter state sum

* The splittings are the dual basis for composition, and for the trace pairing up to the dimension
  of the simple object; for the coordinates of the plane they are the coordinate inclusions.
* With bases of the coupling spaces, colourings are the triples of maps of Crane, Kauffman and
  Yetter; for the group `ℤ/2` one tetrahedron has `8` of them.
-/

namespace Published3.CSB.Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

section Splitting

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {X S : C} {ι : Type*} (b : Module.Basis ι k (X ⟶ S))

open Classical in
/-- Characterisation. For a simple object `S` of a semisimple category, with the scalars as
endomorphisms, the splittings are the dual basis for composition. -/
theorem splitting_comp [HasKernels C] [IsSemisimple C] [Module.Finite k (X ⟶ X)] [Simple S]
    (hS : Module.finrank k (S ⟶ S) = 1) (i j : ι) :
    splitting k b i ≫ b j = if j = i then 𝟙 S else 0 :=
  CraneYetter.splitting_comp_of_simple k b hS i j

/-- Property. The trace of a basis vector after its splitting is the dimension of `S`: the dual
basis for the trace pairing has to be scaled by this dimension. -/
theorem ribbonTrace_splitting_comp [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [HasKernels C] [IsSemisimple C] [Module.Finite k (X ⟶ X)] [Simple S]
    (hS : Module.finrank k (S ⟶ S) = 1) (θ : 𝟭 C ≅ 𝟭 C) (i : ι) :
    ribbonTrace θ (splitting k b i ≫ b i) = ribbonDim θ S := by
  rw [splitting_comp b hS, if_pos rfl]
  rfl

/-- Value. The splittings of the two coordinates of the plane are the two coordinate
inclusions. -/
theorem splitting_coordinates (i : Fin 2) : splitting ℚ coordinates i = inclusion i :=
  CSB.splitting_coordinates i

end Splitting

section Colouring

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V)

/-- Characterisation. For bases `B` of the coupling spaces, a colouring is a triple of maps, which
gives objects to the triangles and the tetrahedra and gives every tetrahedron two vectors of
`B`. -/
theorem nonempty_equiv_triples {I : Type*} (S : I → C) {ι : I → I → I → Type*}
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) :
    Nonempty (CSBColouring K I ι ≃ Σ (l : K.OrdTriangle → I) (m : K.OrdTetrahedron → I),
      (∀ τ, Set.range (B (l τ.face0) (l τ.face2) (m τ))) ×
        (∀ τ, Set.range (B (l τ.face1) (l τ.face3) (m τ)))) :=
  ⟨Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongrRight fun _ => Equiv.prodCongr
    (Equiv.piCongrRight fun _ => Equiv.ofInjective _ (B _ _ _).injective)
    (Equiv.piCongrRight fun _ => Equiv.ofInjective _ (B _ _ _).injective)⟩

/-- Property. Let the coupling space of `a`, `b`, `c` have a basis vector only for `a = c`. Then the
faces `bcd` and `acd` of a tetrahedron have the same label, that of the tetrahedron. -/
theorem face_zero_eq_face_one
    (c : CSBColouring CraneYetter.tetrahedron.complex Bool fun x _ z => PLift (x = z)) :
    c.face CraneYetter.tetrahedron.tet.face0 = c.face CraneYetter.tetrahedron.tet.face1 :=
  (c.plus CraneYetter.tetrahedron.tet).down.trans (c.minus CraneYetter.tetrahedron.tet).down.symm

/-- Value. For the group `ℤ/2`, with one basis vector for `a + b = c` and none otherwise, one
tetrahedron has `8` colourings. -/
theorem natCard_colouring_group :
    Nat.card (CSBColouring CraneYetter.tetrahedron.complex (ZMod 2)
      fun a b c => PLift (a + b = c)) = 8 := by
  rw [natCard_colouring]
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  decide

/-- Value. With two labels and one basis vector for every coupling of two faces to a tetrahedron
with the label `0`, and none for the other label, one tetrahedron has `16` colourings: those of its
four faces. -/
theorem natCard_colouring_zero :
    Nat.card (CSBColouring CraneYetter.tetrahedron.complex (Fin 2)
      fun _ _ c => PLift (c = 0)) = 16 := by
  rw [natCard_colouring]
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  decide

end Colouring

end Published3.CSB.Sanity
