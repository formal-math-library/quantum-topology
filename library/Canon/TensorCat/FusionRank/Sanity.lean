/-
Tests for the rank of a fusion category.
-/
import Canon.TensorCat.FusionRank
import Canon.TensorCat.FPdim
import Canon.TensorCat.Functor
import Canon.TensorCat.Ising
import Canon.TensorCat.VecG
import Canon.TensorCat.Ising.Sanity
import Canon.TensorCat.Simples.Sanity
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Tests for the rank of a fusion category

The rank is computed for

* finite-dimensional vector spaces: rank `1`, although there are many simple objects;
* the representations of the group of order two: rank `2`;
* graded vector spaces `Vec_G^ω` over a finite group, with any associator: rank `|G|`;
* every Ising category: rank `3`.

It is the size of any system of representatives of the simple objects, it is positive, it is
the same for tensor equivalent categories, it is at most the Frobenius–Perron dimension, and
it is `1` only when every simple object is isomorphic to the unit object.
-/

namespace TensorCat.FusionRankSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v' u u'

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- Link. The rank of a fusion category is the rank of the category, the count that is
defined for every category with zero morphisms. -/
theorem fusionRank_eq_rank : fusionRank k C = rank C :=
  rfl

/-- Property. The set of classes of simple objects of a fusion category is finite, so the
rank counts a finite set. -/
theorem finite_simpleClass (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian k C

/-- Property, the source's form of the definition. If the simple objects `S i` are pairwise
non-isomorphic and every simple object is isomorphic to one of them, the rank is the number
of the `S i`. -/
theorem fusionRank_eq_card_of_complete {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : fusionRank k C = Nat.card ι :=
  SimpleClass.card_eq_of_complete S hinj hsurj

/-- Property. The rank of a fusion category is positive: the unit object is simple. -/
theorem fusionRank_pos : 0 < fusionRank k C := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  exact Nat.card_pos

/-- Property. The rank is `1` exactly when every simple object is isomorphic to the unit
object. -/
theorem fusionRank_eq_one_iff :
    fusionRank k C = 1 ↔ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) := by
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  constructor
  · intro h X hX
    obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.1 h
    exact (SimpleClass.mk_eq_mk_iff X (𝟙_ C)).1 ((ha _).trans (ha _).symm)
  · intro h
    refine Nat.card_eq_one_iff_exists.2 ⟨SimpleClass.mk (𝟙_ C), fun a => ?_⟩
    obtain ⟨X, hX, rfl⟩ := SimpleClass.exists_rep a
    exact (SimpleClass.mk_eq_mk_iff X (𝟙_ C)).2 (h X hX)

/-- Property. Tensor equivalent fusion categories have the same rank. -/
theorem fusionRank_eq_of_isTensorEquivalent {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] (h : IsTensorEquivalent k C D) :
    fusionRank k C = fusionRank k D :=
  h.rank_eq

/-- Property. Over an algebraically closed field the rank is at most the Frobenius–Perron
dimension of the category. -/
theorem fusionRank_le_FPdimCat [IsAlgClosed k] : (fusionRank k C : ℝ) ≤ FPdimCat k C :=
  GrothendieckRing.natCard_simpleClass_le_finsum_sq k

/-- Value. Every Ising category has rank `3`. -/
theorem fusionRank_eq_three_of_isIsing (h : IsIsing C) : fusionRank k C = 3 :=
  IsingSanity.rank_eq_three h

end General

section Values

/-- Value. Finite-dimensional vector spaces over a field have rank `1`: every simple object
is a line, and all lines are isomorphic. -/
theorem fusionRank_fgModuleCat (k : Type u) [Field k] :
    @fusionRank k _ (FGModuleCat.{u} k) _ _ _ _ fgModuleCat_isFusion = 1 :=
  rank_fgModuleCat k

/-- Value. The representations of the group of order two over a field in which `2 ≠ 0` have
rank `2`: the classes of the trivial line and of the sign line. -/
theorem fusionRank_fdRep_intUnits (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    @fusionRank K _ (FDRep K ℤˣ) _ _ _ _ (fdRep_intUnits_isFusion K h2) = 2 :=
  SimplesSanity.rank_fdRep_intUnits K h2

/-- Value. Graded vector spaces over a finite group `G`, with the associator of any
3-cocycle, have rank the order of `G`. -/
theorem fusionRank_vecG (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : fusionRank k (VecG k ω) = Nat.card G :=
  VecG.rank_eq k ω

/-- Non-example. Graded vector spaces over a group with more than one element do not have
rank `1`. -/
theorem fusionRank_vecG_ne_one (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
    [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ) : fusionRank k (VecG k ω) ≠ 1 := by
  rw [fusionRank_vecG]
  exact (Finite.one_lt_card (α := G)).ne'

end Values

end TensorCat.FusionRankSanity
