/-
Tests for the based Grothendieck ring of a fusion category.
-/
import Canon.TensorCat.GrothendieckBasis
import Canon.TensorCat.VecG
import Canon.TensorCat.Simples.Sanity
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecRibbon
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the based Grothendieck ring of a fusion category

* The member of the basis at the class of a simple object `X` is `[X]`, whatever object of
  the class is taken; the member at the unit class is `1`; the members are exactly the classes
  of the simple objects; the based ring is the only one with its properties, and a basis with
  these members is its basis.
* The basis is the basis of a fusion ring: a based ring of finite rank with `1` as a member.
* The coordinate of `[Y]` at a simple object is the multiplicity of that object in `Y`,
  `dim Hom(X, Y)`; the product of two members is the class of the tensor product, and its
  coordinates are the fusion multiplicities (the formula of the source), also for simple objects
  that are not the representatives.
* Decompositions: the tensor product of two representatives is a direct sum of representatives;
  for every such decomposition the product of the two members is the sum of the members at the
  summands, and the structure constant at a class is the number of summands of that class.
* The rank of the ring over `ℤ` is the rank of the category.
* Values: for vector spaces the ring has the one member `1` and `[V] = dim V`; for graded
  vector spaces over a finite group `G` the members multiply like the elements of `G`; for the
  representations of the group of order two there are two members.
* The class of `𝟙 ⊕ 𝟙` is not a member of the basis, nor is `0`; the distinguished basis with
  its members permuted, or with the negatives of its members, does not satisfy the conditions.
-/

namespace TensorCat.GrothendieckBasisSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat.GrothendieckRing

universe w v u

section General

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Value. The member of the distinguished basis at a class is the class in the ring of the
representative of that class: the basis is built from the family of these classes. -/
theorem basedRing_apply (a : SimpleClass C) : (basedRing k C).1 a = mk a.out :=
  Basis.mk_apply (linearIndependent_mk_out k) (top_le_span_range_mk_out k C) a

/-- Property: the representative does not matter. The member of the distinguished basis at the
class of a simple object `X` is the class `[X]` of that object. -/
theorem basedRing_mk (X : C) [Simple X] : (basedRing k C).1 (SimpleClass.mk X) = mk X := by
  rw [basedRing_apply]
  exact mk_eq_of_iso (SimpleClass.nonempty_out_mk_iso X).some

/-- Property: uniqueness. The based ring of a fusion category is determined by its
properties: every basis with them is the distinguished one. -/
theorem eq_basedRing : ∀ x, x = basedRing k C := by
  intro x
  refine Subtype.ext (Basis.eq_of_apply_eq fun a => ?_)
  rw [x.2.2.1, (basedRing k C).2.2.1]

/-- Non-example. The distinguished basis with its members permuted, by a permutation of the
classes of simple objects other than the identity, does not satisfy the conditions: its member
at some class is not the class of the representative. -/
theorem not_isDistinguished_reindex (σ : Equiv.Perm (SimpleClass C)) (hσ : σ ≠ 1) :
    ¬ basedRing.IsDistinguished k C ((basedRing k C).1.reindex σ) := by
  intro h
  have h1 := congrArg Subtype.val (eq_basedRing k C ⟨_, h⟩)
  refine hσ (Equiv.ext fun a => ?_)
  have h2 := congrArg (fun b : Basis (SimpleClass C) ℤ (GrothendieckRing C) => b (σ a)) h1
  simp only [Basis.reindex_apply, Equiv.symm_apply_apply] at h2
  exact ((basedRing k C).1.injective h2).symm

/-- Non-example. The basis formed by the negatives of the members of the distinguished basis
does not satisfy the conditions. -/
theorem not_isDistinguished_neg [Nonempty (SimpleClass C)] :
    ¬ basedRing.IsDistinguished k C ((basedRing k C).1.map (LinearEquiv.neg ℤ)) := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty (SimpleClass C)›
  have h1 := congrArg Subtype.val (eq_basedRing k C ⟨_, h⟩)
  have h2 := congrArg (fun b : Basis (SimpleClass C) ℤ (GrothendieckRing C) =>
    (basedRing k C).1.repr (b a) a) h1
  simp only [Basis.map_apply, LinearEquiv.neg_apply, map_neg, Basis.repr_self,
    Finsupp.neg_apply, Finsupp.single_eq_same] at h2
  norm_num at h2

/-- Property: uniqueness of the basis. A basis indexed by the classes of simple objects whose
member at the class of each simple object `X` is `[X]` is the distinguished basis. -/
theorem eq_basedRing_val (b : Basis (SimpleClass C) ℤ (GrothendieckRing C))
    (hb : ∀ (X : C) [Simple X], b (SimpleClass.mk X) = mk X) : b = (basedRing k C).1 := by
  refine Basis.eq_of_apply_eq fun a => ?_
  rw [← SimpleClass.mk_out a, hb a.out, basedRing_mk]

/-- Link. The members of the distinguished basis are exactly the classes of the simple
objects, the set `TensorCat.GrothendieckRing.simpleClasses C`. -/
theorem range_basedRing : Set.range (basedRing k C).1 = simpleClasses C := by
  rw [← range_mk_out_eq_simpleClasses (C := C)]
  exact congrArg Set.range (funext (basedRing_apply k C))

/-- Property: the fusion ring. The distinguished basis is the basis of a fusion ring: a based
ring of finite rank in which the identity is a member of the basis. -/
theorem isFusionRing_basedRing : IsFusionRing (basedRing k C).1 :=
  isFusionRing_of_range_eq k _ (range_basedRing k C)

/-- Value. The member at the class of the unit object is the identity of the ring. -/
theorem basedRing_unit : (basedRing k C).1 (SimpleClass.unit k C) = 1 := by
  rw [basedRing_apply, mk_eq_of_iso (SimpleClass.nonempty_unit_out_iso k).some, mk_unit]

/-- Property: coordinates are multiplicities. The coordinate of the class `[Y]` of an object at
the class of a simple object is the dimension of the space of morphisms from the representative
of that class to `Y`. -/
theorem repr_mk_eq_finrank (Y : C) (c : SimpleClass C) :
    (basedRing k C).1.repr (mk Y) c = finrank k (c.out ⟶ Y) :=
  repr_mk_eq_finrank_hom k (basedRing k C).1 (fun _ => inferInstance) (basedRing_apply k C) Y c

/-- Property: positivity. The coordinates of the class of an object are non-negative. -/
theorem repr_mk_nonneg (Y : C) (c : SimpleClass C) : 0 ≤ (basedRing k C).1.repr (mk Y) c := by
  rw [repr_mk_eq_finrank]
  exact Nat.cast_nonneg _

/-- Value. The coordinate of the class of a simple object at its own class is `1`. -/
theorem repr_mk_self (X : C) [Simple X] :
    (basedRing k C).1.repr (mk X) (SimpleClass.mk X) = 1 := by
  rw [← basedRing_mk k C X, Basis.repr_self, Finsupp.single_eq_same]

/-- Value. The coordinate of the class of a simple object at the class of a simple object not
isomorphic to it is `0`. -/
theorem repr_mk_of_not_iso (X Z : C) [Simple X] [Simple Z] (h : IsEmpty (X ≅ Z)) :
    (basedRing k C).1.repr (mk X) (SimpleClass.mk Z) = 0 := by
  rw [← basedRing_mk k C X, Basis.repr_self, Finsupp.single_eq_of_ne]
  intro hXZ
  exact h.false ((SimpleClass.mk_eq_mk_iff X Z).1 hXZ.symm).some

/-- Property: the product comes from the tensor product. The product of two members of the
basis is the class of the tensor product of the two representatives. -/
theorem basedRing_mul_eq_mk_tensor (a b : SimpleClass C) :
    (basedRing k C).1 a * (basedRing k C).1 b = mk (a.out ⊗ b.out) := by
  rw [basedRing_apply, basedRing_apply, mk_tensor]

/-- Property, the source's formula. The coordinates of the product of two members are the
fusion multiplicities: `N_{ab}^c = dim Hom(c, a ⊗ b)`. -/
theorem repr_mul (a b c : SimpleClass C) :
    (basedRing k C).1.repr ((basedRing k C).1 a * (basedRing k C).1 b) c =
      fusionCoeff k a.out b.out c.out := by
  rw [basedRing_mul_eq_mk_tensor, repr_mk_eq_finrank]
  rfl

/-- Property: the structure constants do not depend on the representatives. For simple objects
`X` and `Y` the product of the members at their classes is the sum of the members with the
multiplicities `dim Hom(c, X ⊗ Y)` as coefficients. -/
theorem basedRing_mk_mul_mk [Fintype (SimpleClass C)] (X Y : C) [Simple X] [Simple Y] :
    (basedRing k C).1 (SimpleClass.mk X) * (basedRing k C).1 (SimpleClass.mk Y) =
      ∑ c : SimpleClass C, fusionCoeff k X Y c.out • (basedRing k C).1 c := by
  rw [basedRing_mk, basedRing_mk, ← mk_tensor, mk_eq_sum_finrank_smul k (X ⊗ Y)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [basedRing_apply, natCast_zsmul]
  rfl

/-- Property: the multiplicities of a decomposition. If the tensor product of the
representatives of two classes is a direct sum of representatives of classes, then the product
of the two members is the sum of the members at the summands. -/
theorem basedRing_mul_eq_sum_of_iso (i j : SimpleClass C) {n : ℕ} (S : Fin n → SimpleClass C)
    (B : Bicone fun x => (S x).out) (hB : B.IsBilimit) (e : i.out ⊗ j.out ≅ B.pt) :
    (basedRing k C).1 i * (basedRing k C).1 j = ∑ x, (basedRing k C).1 (S x) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  rw [basedRing_mul_eq_mk_tensor, mk_eq_of_iso e, mk_eq_sum_of_bicone B hB]
  exact Finset.sum_congr rfl fun x _ => (basedRing_apply k C (S x)).symm

open Classical in
/-- Property: the structure constants are the multiplicities of a decomposition. If the tensor
product of the representatives of two classes is a direct sum of representatives of classes,
then the coordinate of the product of the two members at a class is the number of summands of
that class. -/
theorem repr_mul_eq_card_of_iso (i j c : SimpleClass C) {n : ℕ} (S : Fin n → SimpleClass C)
    (B : Bicone fun x => (S x).out) (hB : B.IsBilimit) (e : i.out ⊗ j.out ≅ B.pt) :
    (basedRing k C).1.repr ((basedRing k C).1 i * (basedRing k C).1 j) c =
      (Finset.univ.filter fun x => S x = c).card := by
  rw [basedRing_mul_eq_sum_of_iso k C i j S B hB e, map_sum, Finsupp.finsetSum_apply]
  simp only [Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_boole]

/-- Property: a decomposition exists. The tensor product of the representatives of two classes
is a direct sum of finitely many representatives of classes, and the product of the two members
is the sum of the members at the summands. -/
theorem exists_basedRing_mul_eq_sum (i j : SimpleClass C) :
    ∃ (n : ℕ) (S : Fin n → SimpleClass C) (B : Bicone fun x => (S x).out),
      Nonempty B.IsBilimit ∧ Nonempty (i.out ⊗ j.out ≅ B.pt) ∧
        (basedRing k C).1 i * (basedRing k C).1 j = ∑ x, (basedRing k C).1 (S x) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨n, S₀, b₀, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (i.out ⊗ j.out)
  let S : Fin n → SimpleClass C := fun x => @SimpleClass.mk C _ _ (S₀ x) (hS x)
  have u : ∀ x, S₀ x ≅ (S x).out := fun x =>
    (@SimpleClass.nonempty_out_mk_iso C _ _ (S₀ x) (hS x)).some.symm
  have e' : i.out ⊗ j.out ≅ (biproduct.bicone fun x => (S x).out).pt :=
    e ≪≫ biproduct.uniqueUpToIso S₀ hb ≪≫ biproduct.mapIso u
  exact ⟨n, S, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨e'⟩,
    basedRing_mul_eq_sum_of_iso k C i j S _ (biproduct.isBilimit _) e'⟩

include k in
/-- Link. The rank over `ℤ` of the Grothendieck ring of a fusion category is the rank of the
category, the number of classes of simple objects. -/
theorem finrank_eq_rank : finrank ℤ (GrothendieckRing C) = rank C :=
  Module.finrank_eq_nat_card_basis (basedRing k C).1

/-- Non-example. The zero element of the ring is not a member of the basis. -/
theorem zero_notMem_range : (0 : GrothendieckRing C) ∉ Set.range (basedRing k C).1 := by
  rintro ⟨a, ha⟩
  exact (basedRing k C).1.ne_zero a ha

/-- Non-example. The sum of two members of the basis is not a member: the class of a direct
sum of two simple objects is not a basis element. -/
theorem add_notMem_range (a b : SimpleClass C) :
    (basedRing k C).1 a + (basedRing k C).1 b ∉ Set.range (basedRing k C).1 := by
  classical
  rintro ⟨c, hc⟩
  have h := congrArg (fun x => (basedRing k C).1.repr x) hc
  simp only [map_add, Basis.repr_self] at h
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  simp only [Finsupp.add_apply, Finsupp.single_apply] at ha hb
  by_cases hab : a = b
  · subst hab
    by_cases hca : c = a
    · simp [hca] at ha
    · simp [hca] at ha
  · by_cases hca : c = a
    · subst hca
      simp [hab] at hb
    · simp [hca, Ne.symm hab] at ha

end General

section Values

/-- Value. For finite-dimensional vector spaces every member of the basis is the identity of
the ring: there is one class of simple objects, the class of the lines. -/
theorem basedRing_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k]
    (a : SimpleClass (FGModuleCat.{u} k)) :
    (@basedRing k _ (FGModuleCat.{u} k) _ _ _ _ fgModuleCat_isFusion _).1 a = 1 := by
  have := fgModuleCat_isFusion (k := k)
  have hone : rank (FGModuleCat.{u} k) = 1 := rank_fgModuleCat k
  rw [rank, Nat.card_eq_one_iff_unique] at hone
  have := hone.1
  rw [Subsingleton.elim a (SimpleClass.unit k (FGModuleCat.{u} k))]
  exact basedRing_unit k (FGModuleCat.{u} k)

/-- Value. In the Grothendieck ring of finite-dimensional vector spaces the coordinate of the
class of a space at the one member of the basis is its dimension: `[V] = dim V`. -/
theorem repr_mk_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] (V : FGModuleCat.{u} k)
    (a : SimpleClass (FGModuleCat.{u} k)) :
    (@basedRing k _ (FGModuleCat.{u} k) _ _ _ _ fgModuleCat_isFusion _).1.repr (mk V) a =
      finrank k V := by
  have := fgModuleCat_isFusion (k := k)
  rw [repr_mk_eq_finrank, fgModuleCat_finrank_hom, fgModuleCat_finrank_simpleClass_out, one_mul]

/-- Value. The Grothendieck ring of finite-dimensional vector spaces has rank `1` over `ℤ`. -/
theorem finrank_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    finrank ℤ (GrothendieckRing (FGModuleCat.{u} k)) = 1 := by
  have := fgModuleCat_isFusion (k := k)
  rw [finrank_eq_rank k (FGModuleCat.{u} k), rank_fgModuleCat]

/-- Value. For graded vector spaces over a finite group, with the associator of any 3-cocycle,
the members of the basis multiply like the elements of the group: the member of `g` times the
member of `h` is the member of `g * h`. -/
theorem basedRing_vecG_mul (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) (g h : G) :
    (basedRing k (VecG k ω)).1 (VecG.simpleClassEquiv k ω g) *
        (basedRing k (VecG k ω)).1 (VecG.simpleClassEquiv k ω h) =
      (basedRing k (VecG k ω)).1 (VecG.simpleClassEquiv k ω (g * h)) := by
  simp only [VecG.simpleClassEquiv_apply, basedRing_mk]
  rw [← mk_tensor]
  exact mk_eq_of_iso (VecG.nonempty_single_tensor_single_iso g h).some

/-- Value, over the complex numbers. For graded complex vector spaces over the group of order
two, with the associator of any 3-cocycle, the member of the basis at the class of the line of
degree `-1` squares to the identity of the ring. -/
theorem basedRing_complex_vecG_neg_one_mul_self (ω : groupCohomology.mulCocycles₃ ℤˣ ℂˣ) :
    (basedRing ℂ (VecG ℂ ω)).1 (VecG.simpleClassEquiv ℂ ω (-1)) *
        (basedRing ℂ (VecG ℂ ω)).1 (VecG.simpleClassEquiv ℂ ω (-1)) = 1 := by
  rw [basedRing_vecG_mul, show ((-1 : ℤˣ) * -1) = 1 from rfl, VecG.simpleClassEquiv_apply,
    basedRing_mk, ← mk_eq_of_iso (VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)).some, mk_unit]

/-- Value. The Grothendieck ring of graded vector spaces over a finite group `G` has rank the
order of `G` over `ℤ`. -/
theorem finrank_vecG (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    finrank ℤ (GrothendieckRing (VecG k ω)) = Nat.card G := by
  rw [finrank_eq_rank k (VecG k ω), VecG.rank_eq]

/-- Value. The Grothendieck ring of the representations of the group of order two, over an
algebraically closed field in which `2 ≠ 0`, has rank `2` over `ℤ`: the classes of the trivial
and the sign line. -/
theorem finrank_fdRep_intUnits (K : Type) [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    finrank ℤ (GrothendieckRing (FDRep K ℤˣ)) = 2 := by
  have := fdRep_intUnits_isFusion K h2
  rw [finrank_eq_rank K (FDRep K ℤˣ), SimplesSanity.rank_fdRep_intUnits K h2]

end Values

end TensorCat.GrothendieckBasisSanity
