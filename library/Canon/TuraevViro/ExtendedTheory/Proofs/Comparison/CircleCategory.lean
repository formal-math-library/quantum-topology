/-
The category of the circle of a Turaev–Viro theory.
-/
import Canon.Lemmas.DelignePseudomonoid.BraidedFunctor
import Canon.Lemmas.Supplements.TuraevViro.BraidedFunctors
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.GenusSpaces
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Existence

/-!
# The circle of a Turaev–Viro theory has the Drinfeld centre

A homomorphism out of the bordism bicategory has a modular category as that of the circle.  A braided
functor to it from a braided fusion category with trivial Müger centre is fully faithful, and it is
an equivalence when the vectors of the sphere and of the torus have the right dimensions.  For a
Turaev–Viro theory these are the images of the cylinder operators on the state spaces of one
triangulation, so they are those of the theory of the centre.

## Main results

* `Supplements.TuraevViro.isBalancedCategoryOfImage_of_braided`: a braided functor to the category
  of the circle.
* `Supplements.TuraevViro.isBalancedCategoryOfImage_center`: the circle of a Turaev–Viro theory.
-/

open CategoryTheory Bicategory MonoidalCategory Limits TensorCat BordismB
open BordismPresentation BordismPresentation.Classification BordismPresentation.Comparison
open ReshetikhinTuraev

universe v u w

noncomputable section

namespace Supplements.TuraevViro

/-- In genus one the dimension of the state space of a multifusion category is the number of its
simple objects. -/
theorem finrank_stateSpace_one (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]
    [HasFiniteBiproducts C] [Finite (TensorCat.SimpleClass C)] :
    Module.finrank k (stateSpace k C 1) = TensorCat.rank C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsLocallyFinite.hasKernels k C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [TensorCat.rank, Nat.card_eq_fintype_card]
  exact Semisimple.finrank_unit_hom_tensorPow_one_of_finrank_end_eq_one
    (fun a : TensorCat.SimpleClass C => a.out) (fun a => (a.outᘁ : C))
    fun a => finrank_endomorphism_simple_eq_one k a.out

variable {k : Type} [Field k] [IsAlgClosed k]

/-- **A braided functor to the category of the circle is an equivalence**, when it goes out of a
braided fusion category with trivial Müger centre whose state spaces have the dimensions of those of
the closed surfaces. -/
theorem isBalancedCategoryOfImage_of_braided
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [RightRigidCategory B] [IsFusion k B] (hB : HasTrivialMugerCenter B)
    (hZ : HasStateSpaces B Z) {θB : 𝟭 B ≅ 𝟭 B}
    {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A} (hA : V.IsBalancedCategoryOfImage Z P A θ)
    (G : B ⥤ A) [G.Braided] [G.Additive] [G.Linear k] (hG : PreservesTwist G θB θ) :
    V.IsBalancedCategoryOfImage Z P B θB := by
  have hP' := hP
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP'
  obtain ⟨φ, -, hφ⟩ := exists_model_of_homomorphism hI Z
  have hD := isAnomalyFree_dataOfModel φ
  generalize dataOfModel φ = D at hφ hD
  let A₀ : FinSemisimpleLinCat.{0, v, u} k := D.obj
  obtain ⟨_, _, _, (θ₀ : 𝟭 A₀.carrier ≅ 𝟭 A₀.carrier), hθ₀, hθD, hE⟩ :=
    CategoryOfModularObject.exists_isAnomalyFree_category V D hD (hexagonLaw'_of_isRibbon hD.1.1)
  let M : ModularCat.{0, v, u} k :=
    { carrier := A₀.carrier, twist := θ₀, isMultimodular := hθ₀.1 }
  have hM : V.IsBalancedCategoryOfImage Z (circlePseudomonoid hI) M.carrier M.twist :=
    (hφ _ _).2 ⟨hθ₀.1.2.1.1, CategoryTheory.Equivalence.refl,
      inferInstanceAs (𝟭 A₀.carrier).Additive, inferInstanceAs ((𝟭 A₀.carrier).Linear k), hE,
      fun X => hθD ▸ rfl⟩
  obtain ⟨_, _, hZ⟩ := hZ
  have := M.isMultifusion
  have : HasFiniteBiproducts M.carrier := IsLocallyFinite.hasFiniteBiproducts k M.carrier
  have : Finite (TensorCat.SimpleClass M.carrier) :=
    SimpleClass.finite_of_isFiniteAbelian k M.carrier
  have hg (g : ℕ) : Module.finrank k (stateSpace k M.carrier g) =
      Module.finrank k (stateSpace k B g) := by
    have hf := Generation.isOfType_closedComponentValue hI g
    obtain ⟨e⟩ := nonempty_surfaceImage_equiv_stateSpace hP M hθ₀ hM _ hf
    obtain ⟨e'⟩ := hZ _ g hf
    exact e.finrank_eq.symm.trans e'.finrank_eq
  have h0 : Module.finrank k (𝟙_ M.carrier ⟶ 𝟙_ M.carrier) = 1 := by
    have := IsLocallyFinite.hasKernels k B
    have := IsLocallyFinite.finite_hom (k := k) (𝟙_ B) (𝟙_ B)
    have := simple_unit_of_isSemisimple k (C := B)
    exact (hg 0).trans (finrank_endomorphism_simple_eq_one k (𝟙_ B))
  have h1 := (finrank_stateSpace_one k B).symm.trans ((hg 1).symm.trans
    (finrank_stateSpace_one k M.carrier))
  have : IsFusion k A₀.carrier :=
    { M.isMultifusion with unit_end := (bijective_algebraMap_end_iff_finrank (𝟙_ M.carrier)).2 h0 }
  obtain ⟨hT, E, _, _, hEA, hEt⟩ := (hφ _ _).1 hA
  let E' : A ≌ A₀.carrier := E
  obtain ⟨_⟩ := nonempty_braided_functor V (A := A₀) hE (E := E') hEA
  have := isEquivalence_of_rank_eq (G ⋙ E'.functor) k hB h1
  have : G.Faithful := Functor.Faithful.of_comp G E'.functor
  let _ : (G ⋙ E'.functor).asEquivalence.functor.Braided :=
    inferInstanceAs (G ⋙ E'.functor).Braided
  have h₂ : (G ⋙ E'.functor).asEquivalence.functor.Additive :=
    inferInstanceAs (G ⋙ E'.functor).Additive
  have h₃ : (G ⋙ E'.functor).asEquivalence.functor.Linear k :=
    inferInstanceAs ((G ⋙ E'.functor).Linear k)
  exact (hφ _ _).2 ⟨IsTwist.of_preservesTwist G hG hT, (G ⋙ E'.functor).asEquivalence, h₂, h₃,
    V.isBraidedEquivalenceOf_of_braided (A := A₀) _ hE,
    fun X => (congrArg E'.functor.map (hG X)).trans (hEt (G.obj X))⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]

/-- **The circle of a Turaev–Viro theory has the Drinfeld centre**, because that of one such theory
has. -/
theorem isBalancedCategoryOfImage_center
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
    {r : {r : TensorCat.SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
    {D : k} {hD : IsGlobalDimension k C D} (hD₀ : D ≠ 0)
    {Z Z₀ : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hZ : _root_.TuraevViro.IsExtendedTheory Z C r ⟨D, hD⟩)
    (hZ₀ : _root_.TuraevViro.IsExtendedTheory Z₀ C r ⟨D, hD⟩)
    {P : BalancedPseudomonoid (BordismBicat 1)} (hP : FurtherNotions.IsCirclePseudomonoid P)
    (h₀ : V.IsBalancedCategoryOfImage Z₀ P (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality)) :
    V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality) := by
  obtain ⟨A, _, _, _, _, _, θ, G, _, _, _, hA, hG⟩ := hZ.1.2 P hP
  obtain ⟨_, _, _, Φ, -⟩ := hZ.2
  obtain ⟨_, _, _, Φ₀, -⟩ := hZ₀.2
  have hP' := FurtherNotions.isCirclePseudomonoid_iff.1 hP
  obtain ⟨hb, hs, hS⟩ := genusSpaces_center C hD hD₀ hP' h₀
  have := (isModular_center C hD hD₀).1.1
  refine isBalancedCategoryOfImage_of_braided hP'
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance) ⟨hb, hs, fun f g hf => ?_⟩ hA
    G hG
  obtain ⟨T⟩ := _root_.TuraevViro.Surfaces.nonempty_surfaceTriangulation (n := 0) f
  obtain ⟨e⟩ := hS f g hf
  exact ⟨(Φ 0 f T Fin.elim0).trans ((Φ₀ 0 f T Fin.elim0).symm.trans e)⟩

end Supplements.TuraevViro
