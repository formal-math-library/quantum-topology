/-
Tests for exact pairs.
-/
import Canon.TensorCat.ExactPair
import Canon.TensorCat.ExactModule.Sanity
import Canon.TensorCat.FaithfulModule.Sanity
import Canon.TensorCat.FiniteTensorCategory.Sanity
import Canon.Lemmas.TensorCat.TrivialRep
import Canon.Lemmas.TensorCat.VecGModule.Transitive

/-!
# Tests for exact pairs

* Form: `C` acts on `M` through `F` by `c ⊙ₗ m = F.obj c ⊙ₗ m`; for a tensor functor `F` and an
  exact faithful module category `M` over `D`, the pair `(F, M)` is exact exactly when
  `F.obj P ⊙ₗ m` is projective for all projective `P` and all `m` (`iff_forall_projective`).
* Examples: the identity functor with the regular module category, also of a category that is
  not semisimple; every tensor functor that preserves projective objects, with any exact
  faithful module category; every tensor functor with a semisimple faithful module category,
  such as the forgetful functor from the representations of a group to the vector spaces, with
  the vector spaces.
* The source's non-example: for `C` the vector spaces and `M = D`, the pair is exact exactly
  when `D` is semisimple (`fgModuleCat_iff`).  The functor that gives a vector space the trivial
  action of a group `G` is a tensor functor to the representations of `G`; with the regular
  module category it is an exact pair when the order of `G` is not zero in `k`, and it is not
  one for the group of order two in characteristic two.
* The zero category is an exact module category over `D` and over `C`, but the pair is not
  exact, because it is not faithful.
* Property: in an exact pair whose first category has a projective unit object, every object
  of `M` is projective.
* Link: a module category exact over `D` and, through `F`, over `C`, on some object of which
  every nonzero idempotent endomorphism of the unit object of `D` acts by a nonzero morphism,
  gives an exact pair (`of_forall_idempotent`); when the unit object of `D` is simple these
  three conditions are equivalent to an exact pair (`iff_forall_idempotent`).
-/

namespace TensorCat

namespace ExactPairSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ v₃ u₃ u v

section General

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultitensor k D] (F : C ⥤ D) [F.Monoidal]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M]

omit [Preadditive C] [Preadditive D] [Preadditive M] in
/-- Form. The action of `C` on `M` through `F` lets an object `c` act as `F.obj c`. -/
theorem restrictAlong_actionObj (c : C) (m : M) :
    (c ⊙ₗ (m : RestrictAlong F M) : RestrictAlong F M) = (F.obj c ⊙ₗ m : M) :=
  rfl

/-- Form. In the setting of the source, where `F` is a tensor functor, hence linear and exact,
and `M` is an exact faithful module category over `D`, the pair `(F, M)` is exact exactly when
`F.obj P ⊙ₗ m` is projective for every projective object `P` of `C` and every object `m` of
`M`: the action through `F` always makes `M` a module category over `C`. -/
theorem iff_forall_projective [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [IsExactModuleCategory k D M] (hM : IsFaithfulModule k D M) :
    IsExactPair k F M ↔ ∀ (P : C) (m : M), Projective P → Projective (F.obj P ⊙ₗ m) :=
  ⟨fun h P m hP => h.isExactModuleCategory_restrictAlong.projective_actionObj P m hP,
    fun h => ⟨inferInstance, hM, { projective_actionObj := h }⟩⟩

/-- Example. A tensor functor that preserves projective objects, such as an equivalence, forms
an exact pair with every exact faithful module category. -/
theorem of_preservesProjectiveObjects [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.PreservesProjectiveObjects] [IsExactModuleCategory k D M]
    (hM : IsFaithfulModule k D M) : IsExactPair k F M :=
  ⟨inferInstance, hM, inferInstance⟩

/-- Example. A tensor functor forms an exact pair with every semisimple faithful module
category: all objects of a semisimple abelian category are projective. -/
theorem of_isSemisimple [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [IsModuleCategory k D M] (hM : IsFaithfulModule k D M)
    [IsSemisimple M] : IsExactPair k F M :=
  haveI : IsSemisimple (RestrictAlong F M) := inferInstanceAs (IsSemisimple M)
  ⟨ModuleCategorySanity.isExactModuleCategory_of_isSemisimple k, hM,
    ModuleCategorySanity.isExactModuleCategory_of_isSemisimple k⟩

variable {k F M}

/-- Property. In an exact pair whose first category has a projective unit object, every object
of the module category is projective. -/
theorem projective_of_projective_unit (h : IsExactPair k F M) (hu : Projective (𝟙_ C))
    (m : M) : Projective m :=
  haveI := h.isExactModuleCategory_restrictAlong
  ModuleCategorySanity.projective_of_projective_unit k (C := C) (M := RestrictAlong F M) hu m

variable (k F)

/-- Non-example. Over a multitensor category `D` with simple unit object, the zero category is
an exact module category, and it is one over `C` through a tensor functor `F`; but the pair is
not exact, because the zero category is not faithful. -/
theorem not_zeroCat [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [Simple (𝟙_ D)] :
    IsExactModuleCategory k D ZeroCat.{v₃, u₃} ∧
      IsExactModuleCategory k C (RestrictAlong F ZeroCat.{v₃, u₃}) ∧
        ¬ IsExactPair k F ZeroCat.{v₃, u₃} := by
  have hP : ∀ m : ZeroCat.{v₃, u₃}, Projective m := fun m =>
    ⟨fun f e _ => ⟨0, (ZeroCat.isZero _).eq_of_src _ _⟩⟩
  exact ⟨ModuleCategorySanity.isExactModuleCategory_of_forall_projective k hP,
    ModuleCategorySanity.isExactModuleCategory_of_forall_projective k
      (M := RestrictAlong F ZeroCat.{v₃, u₃}) hP,
    fun h => FaithfulModuleSanity.not_zeroCat k D h.isFaithfulModule⟩

end General

section Link

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultitensor k D]
  (F : C ⥤ D) [F.Monoidal]
  (M : Type u₃) [Category.{v₃} M] [Abelian M] [Linear k M] [MonoidalLeftAction D M]

/-- Link. A module category in which every nonzero idempotent endomorphism `e` of the unit
object has some `e ⊵ₗ m` nonzero is faithful: for a simple direct summand `S` of the unit
object, with inclusion `i` and projection `p`, the idempotent `p ≫ i` is not zero, and
`(p ≫ i) ⊵ₗ m` factors through `S ⊙ₗ m`. -/
theorem isFaithfulModule_of_forall_idempotent [IsModuleCategory k D M]
    (h : ∀ e : 𝟙_ D ⟶ 𝟙_ D, e ≫ e = e → e ≠ 0 → ∃ m : M, e ⊵ₗ m ≠ 0) :
    IsFaithfulModule k D M := by
  rintro S hS ⟨i, p, hip⟩
  have he : (p ≫ i) ≫ (p ≫ i) = p ≫ i := by
    rw [Category.assoc, ← Category.assoc i, hip, Category.id_comp]
  have hne : p ≫ i ≠ 0 := fun h0 => by
    refine id_nonzero S ?_
    calc 𝟙 S = i ≫ (p ≫ i) ≫ p := by
          rw [Category.assoc, hip, Category.comp_id, hip]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  obtain ⟨m, hm⟩ := h (p ≫ i) he hne
  refine ⟨m, fun hz => hm ?_⟩
  rw [comp_actionHomLeft, hz.eq_of_tgt (p ⊵ₗ m) 0, zero_comp]

/-- Link. When the unit object of `D` is simple, its only nonzero idempotent endomorphism is
the identity, and in a faithful module category every nonzero idempotent endomorphism `e` of
the unit object has some `e ⊵ₗ m` nonzero. -/
theorem forall_idempotent_of_isFaithfulModule [Simple (𝟙_ D)] [IsModuleCategory k D M]
    (h : IsFaithfulModule k D M) :
    ∀ e : 𝟙_ D ⟶ 𝟙_ D, e ≫ e = e → e ≠ 0 → ∃ m : M, e ⊵ₗ m ≠ 0 := by
  intro e he hne
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  have hker : HasKernels D := inferInstance
  have := isIso_of_hom_simple hne
  have h1 : e = 𝟙 _ := by rw [← cancel_epi e, he, Category.comp_id]
  obtain ⟨m, hm⟩ := h (𝟙_ D) inferInstance ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
  refine ⟨m, fun h0 => hm ?_⟩
  rw [h1, id_actionHomLeft] at h0
  exact (IsZero.iff_id_eq_zero _).2 h0

/-- Link. Three conditions give an exact pair: `M` is an exact module category over `D`, every
nonzero idempotent endomorphism of the unit object of `D` acts on some object of `M` by a
nonzero morphism, and `M` is an exact module category over `C` acting through `F`. -/
theorem of_forall_idempotent (hD : IsExactModuleCategory k D M)
    (hf : ∀ e : 𝟙_ D ⟶ 𝟙_ D, e ≫ e = e → e ≠ 0 → ∃ m : M, e ⊵ₗ m ≠ 0)
    (hC : IsExactModuleCategory k C (RestrictAlong F M)) : IsExactPair k F M :=
  ⟨hD, isFaithfulModule_of_forall_idempotent k M hf, hC⟩

/-- Link. For a category `D` whose unit object is simple, as in a tensor category, an exact
pair is exactly the conjunction of three conditions: `M` an exact module category over `D`,
every nonzero idempotent endomorphism of the unit object of `D` acting on some object of `M` by
a nonzero morphism, and `M` an exact module category over `C` acting through `F`. -/
theorem iff_forall_idempotent [Simple (𝟙_ D)] : IsExactPair k F M ↔
    IsExactModuleCategory k D M ∧
      (∀ e : 𝟙_ D ⟶ 𝟙_ D, e ≫ e = e → e ≠ 0 → ∃ m : M, e ⊵ₗ m ≠ 0) ∧
      IsExactModuleCategory k C (RestrictAlong F M) :=
  ⟨fun h => haveI := h.isExactModuleCategory
    ⟨h.isExactModuleCategory, forall_idempotent_of_isFaithfulModule k M h.isFaithfulModule,
      h.isExactModuleCategory_restrictAlong⟩,
    fun h => of_forall_idempotent k F M h.1 h.2.1 h.2.2⟩

end Link

section Regular

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

/-- Example. The identity functor of a multitensor category and the category itself, acting on
itself by the tensor product, form an exact pair. -/
theorem id_regular : IsExactPair k (𝟭 C) C :=
  haveI := ModuleCategorySanity.isExactModuleCategory_regular k C
  haveI : (𝟭 C).PreservesProjectiveObjects := ⟨fun h => h⟩
  of_preservesProjectiveObjects k (𝟭 C) C (FaithfulModuleSanity.regular k C)

end Regular

section Vec

variable (k : Type u) [Field k] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultitensor k D] (F : FGModuleCat.{u} k ⥤ D) [F.Monoidal]
  [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Value, the non-example of the source. When the first category is that of the
finite-dimensional vector spaces and the module category is `D` itself, which is exact and
faithful over `D`, the pair is exact exactly when `D` is semisimple. -/
theorem fgModuleCat_iff : IsExactPair k F D ↔ IsSemisimple D := by
  constructor
  · intro h
    have hP : ∀ X : D, Projective X :=
      projective_of_projective_unit h (projective_unit_fgModuleCat k)
    have hLF : IsLocallyFinite k D := inferInstance
    have hL : ∀ X : D, HasFiniteLength X := hLF.hasFiniteLength
    obtain ⟨a, rfl⟩ := hLF.abelian
    exact VecGModule.isSemisimple_of_forall_projective hP hL
  · intro h
    exact of_isSemisimple k F D (FaithfulModuleSanity.regular k D)

/-- Non-example of the source. A multitensor category `D` that is not semisimple is an exact
faithful module category over itself, but does not form an exact pair with a tensor functor
from the finite-dimensional vector spaces. -/
theorem not_of_not_isSemisimple (hD : ¬ IsSemisimple D) :
    IsExactModuleCategory k D D ∧ IsFaithfulModule k D D ∧ ¬ IsExactPair k F D :=
  ⟨ModuleCategorySanity.isExactModuleCategory_regular k D, FaithfulModuleSanity.regular k D,
    fun h => hD ((fgModuleCat_iff k F).1 h)⟩

end Vec

section Rep

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- Example. The forgetful functor from the finite-dimensional representations of a group to
the finite-dimensional vector spaces, with the vector spaces acting on themselves, is an exact
pair, in every characteristic: the vector spaces are semisimple. -/
theorem forget_fdRep :
    IsExactPair k (Action.forget (FGModuleCat.{u} k) G) (FGModuleCat.{u} k) :=
  haveI := fgModuleCat_isSemisimple (k := k)
  of_isSemisimple k _ _ (FaithfulModuleSanity.regular k _)

/-- The functor of trivial representations, from the finite-dimensional vector spaces to the
finite-dimensional representations of `G`, is a tensor functor: monoidal, linear, faithful and
exact.  It sends the ground field to the unit object, the trivial representation on `k`. -/
theorem trivialRep_tensorFunctor :
    Nonempty (trivialRep k G).Monoidal ∧ (trivialRep k G).Additive ∧
      (trivialRep k G).Linear k ∧ (trivialRep k G).Faithful ∧
      Nonempty (PreservesFiniteLimits (trivialRep k G)) ∧
      Nonempty (PreservesFiniteColimits (trivialRep k G)) ∧
      (trivialRep k G).obj (𝟙_ (FGModuleCat.{u} k)) = 𝟙_ (FDRep k G) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩,
    ⟨inferInstance⟩, rfl⟩

/-- Value. The functor of trivial representations and the representations of `G`, acting on
themselves, form an exact pair exactly when the category of representations is semisimple. -/
theorem trivialRep_iff :
    IsExactPair k (trivialRep k G) (FDRep k G) ↔ IsSemisimple (FDRep k G) :=
  fgModuleCat_iff k (trivialRep k G)

/-- Example (Maschke). For a finite group whose order is not zero in `k`, the functor of
trivial representations and the category of representations form an exact pair. -/
theorem trivialRep_of_finite (G : Type u) [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsExactPair k (trivialRep k G) (FDRep k G) :=
  (trivialRep_iff k G).2 (BasicSanity.isSemisimple_fdRep_of_finite k G)

end Rep

section Examples

/-- Non-example of the source. Over a field of characteristic two, the functor of trivial
representations of the group of order two and the category of its representations, which is
an exact faithful module category over itself, do not form an exact pair: the trivial
representation on `k`, the image of the projective object `k`, is not projective. -/
theorem not_trivialRep_cyclicTwo (k : Type u) [Field k] [CharP k 2] :
    IsExactModuleCategory k (FDRep k (Multiplicative (ZMod 2)))
        (FDRep k (Multiplicative (ZMod 2))) ∧
      IsFaithfulModule k (FDRep k (Multiplicative (ZMod 2)))
        (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsExactPair k (trivialRep k (Multiplicative (ZMod 2)))
        (FDRep k (Multiplicative (ZMod 2))) :=
  not_of_not_isSemisimple k _ (BasicSanity.not_isSemisimple_fdRep_cyclicTwo k)

/-- Example. Over a field of characteristic two, the identity functor of the category of
representations of the group of order two and this category form an exact pair, although not
all of its objects are projective: only the projective objects of the first category are
asked to act by projective objects. -/
theorem id_fdRep_cyclicTwo (k : Type u) [Field k] [CharP k 2] :
    IsExactPair k (𝟭 (FDRep k (Multiplicative (ZMod 2)))) (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ ∀ X : FDRep k (Multiplicative (ZMod 2)), Projective X :=
  ⟨id_regular k _, fun hP => BasicSanity.not_isSemisimple_fdRep_cyclicTwo k
    (VecGModule.isSemisimple_of_forall_projective hP
      (instIsTensorFDRep k _).hasFiniteLength)⟩

/-- Example. Through the forgetful functor the representations of a group `G` act on the
finite-dimensional vector spaces, which are then an exact faithful module category over them.
With the functor of trivial representations this is an exact pair, in every characteristic,
although for the group of order two in characteristic two that functor sends the projective
object `k` to the trivial representation, which is not projective. -/
theorem trivialRep_forget (k : Type u) [Field k] (G : Type v) [Group G] :
    IsExactPair k (trivialRep k G)
      (RestrictAlong (Action.forget (FGModuleCat.{u} k) G) (FGModuleCat.{u} k)) :=
  haveI := fdRep_simple_unit k G
  haveI : IsSemisimple (RestrictAlong (Action.forget (FGModuleCat.{u} k) G) (FGModuleCat.{u} k)) :=
    fgModuleCat_isSemisimple (k := k)
  have h0 : ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := Simple.not_isZero _
  of_isSemisimple k _ _ ((FaithfulModuleSanity.iff_exists_not_isZero k _ _).2 ⟨_, h0⟩)

/-- Non-example, a value used with the example above. Over a field of characteristic two the
trivial representation of the group of order two on `k`, the image of the projective object
`k` under the functor of trivial representations, is not projective. -/
theorem not_projective_trivialRep_cyclicTwo (k : Type u) [Field k] [CharP k 2] :
    ¬ Projective ((trivialRep k (Multiplicative (ZMod 2))).obj (𝟙_ (FGModuleCat.{u} k))) := by
  intro h
  obtain ⟨_⟩ := fdRep_nonempty_rigidCategory k (Multiplicative (ZMod 2))
  exact (id_fdRep_cyclicTwo k).2 fun X =>
    Projective.of_iso (λ_ X) (projective_tensorObj_of_projective _ X h)

/-- Example. The identity functor of the finite-dimensional rational vector spaces and these
vector spaces, acting on themselves, form an exact pair. -/
theorem id_fgModuleCat_rat : IsExactPair ℚ (𝟭 (FGModuleCat.{0} ℚ)) (FGModuleCat.{0} ℚ) :=
  id_regular ℚ _

/-- Non-example. The zero category is an exact module category over the finite-dimensional
rational vector spaces, also through their identity functor, but the pair of the identity
functor and the zero category is not exact: the zero category is not faithful. -/
theorem not_zeroCat_rat :
    IsExactModuleCategory ℚ (FGModuleCat.{0} ℚ) ZeroCat.{0, 0} ∧
      IsExactModuleCategory ℚ (FGModuleCat.{0} ℚ)
        (RestrictAlong (𝟭 (FGModuleCat.{0} ℚ)) ZeroCat.{0, 0}) ∧
        ¬ IsExactPair ℚ (𝟭 (FGModuleCat.{0} ℚ)) ZeroCat.{0, 0} :=
  not_zeroCat ℚ (𝟭 (FGModuleCat.{0} ℚ))

end Examples

end ExactPairSanity

end TensorCat
