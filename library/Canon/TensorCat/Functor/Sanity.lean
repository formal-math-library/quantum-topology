import Canon.TensorCat.Functor
import Canon.CategoryTheory.Monoidal.Tannakian.Subcategory
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.FunctorExamples
import Canon.Lemmas.TensorCat.LinearTwist
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.PointedInvScalars
import Canon.Lemmas.TensorCat.PointedPower
import Canon.Lemmas.TensorCat.VecG.TensoratorCochain
import Canon.TensorCat.VecG.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tests for tensor functors, tensor equivalence and braided equivalence

The examples are the functors between categories of finite dimensional representations of
groups: the forgetful functor to vector spaces, restriction along a homomorphism of groups,
which is an equivalence for an isomorphism. The counter-examples are the projection of pairs
of vector spaces to one component (exact and linear, not faithful), the identity functor of
complex vector spaces towards the conjugate linear structure (faithful and exact, not
linear), the inclusion of the flat modules over `ℚ[X]` in all modules (faithful, linear and
left exact, not right exact), extension of scalars from `ℚ[X]` to `ℚ[X] × ℚ` (faithful,
linear and right exact, not left exact), the representations of the group with two elements,
which are not equivalent to vector spaces, the vector spaces over a field whose Frobenius
endomorphism is not surjective and their copy with scalars twisted by it, the pointed
categories on the two groups of order four (equivalent as linear categories, not as tensor
categories), and two pointed categories that differ only in their braidings.

For the graded vector spaces `Vec_G^ω` with associator twisted by a 3-cocycle: cohomologous
cocycles give tensor equivalent categories, the identity functor `Vec_G^ω ⥤ Vec_G^ω'` admits
the structure of a tensor functor exactly when the two cocycles are cohomologous, and for
the group with two elements the categories with the trivial associator and with the
associator `-1` on the odd line are not tensor equivalent, although the identity functor is
a linear equivalence that commutes with the tensor product of objects.

The general properties are stated in all universes: a tensor functor embeds the spaces of
morphisms linearly, a tensor equivalence identifies the endomorphisms of the unit objects
linearly, and a braided equivalence keeps the scalars by which objects braid with
themselves. Every braided category is braided equivalent to its monoidal opposite.
-/

namespace TensorCat

namespace FunctorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory FunctorExamples

universe w v v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Tensor functors: examples -/

/-- The forgetful functor from the finite dimensional representations of a group to vector
spaces is a tensor functor (EGNO Example 2.5.1 with 4.2.7). -/
theorem isTensorFunctor_forget (k : Type) [Field k] (G : Type) [Group G] :
    IsTensorFunctor k (Action.forget (FGModuleCat k) G) :=
  IsTensorFunctor.of_instances _

/-- The pullback of representations along a homomorphism of groups is a tensor functor
(EGNO Example 2.5.1 with 4.2.7). -/
theorem isTensorFunctor_res (k : Type) [Field k] {G H : Type} [Group G] [Group H]
    (f : G →* H) :
    letI := resMonoidal (FGModuleCat k) f
    IsTensorFunctor k (Action.res (FGModuleCat k) f) :=
  letI := resMonoidal (FGModuleCat k) f
  ⟨inferInstance, inferInstance, inferInstance, res_preservesFiniteLimits _ f,
    res_preservesFiniteColimits _ f⟩

/-- Restriction of representations to a subgroup is a tensor functor (EGNO Example 2.5.1). -/
theorem isTensorFunctor_res_subgroup (k : Type) [Field k] {G : Type} [Group G]
    (H : Subgroup G) :
    letI := resMonoidal (FGModuleCat k) H.subtype
    IsTensorFunctor k (Action.res (FGModuleCat k) H.subtype) :=
  isTensorFunctor_res k H.subtype

/-- The identity functor is a tensor functor. -/
theorem isTensorFunctor_id (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : IsTensorFunctor k (𝟭 C) :=
  IsTensorFunctor.id k C

/-- Tensor functors compose. -/
theorem isTensorFunctor_comp {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    (F : C ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal]
    (hF : IsTensorFunctor k F) (hG : IsTensorFunctor k G) : IsTensorFunctor k (F ⋙ G) :=
  hF.comp hG

/-- A linear monoidal functor that is an equivalence of categories is a tensor functor. -/
theorem isTensorFunctor_of_isEquivalence {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence] :
    IsTensorFunctor k F :=
  IsTensorFunctor.of_isEquivalence F

/-- A tensor functor need not be full: the forgetful functor from the representations of
the group with two elements over the rationals is a tensor functor, and it is not full,
since the identity of the line is no morphism from the trivial to the sign
representation. -/
theorem isTensorFunctor_forget_units_and_not_full :
    IsTensorFunctor ℚ (Action.forget (FGModuleCat.{0} ℚ) ℤˣ) ∧
      ¬ (Action.forget (FGModuleCat.{0} ℚ) ℤˣ).Full :=
  ⟨isTensorFunctor_forget ℚ ℤˣ, forget_units_int_not_full ℚ (by norm_num)⟩

/-! ### Tensor functors: counter-examples -/

/-- The projection of pairs of vector spaces to one component, with its identity monoidal
structure, is linear and exact but not faithful: it is not a tensor functor. -/
theorem not_isTensorFunctor_evaluation :
    letI := evaluationMonoidal (Discrete Bool) (FGModuleCat.{0} ℚ) ⟨true⟩
    ¬ IsTensorFunctor ℚ ((evaluation (Discrete Bool) (FGModuleCat.{0} ℚ)).obj ⟨true⟩) := by
  intro h
  refine evaluation_not_faithful (FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ ℚ) ?_ h.2.2.1
  intro h0
  have h1 := congrArg (fun m => m.hom.hom (1 : ℚ)) h0
  exact one_ne_zero (α := ℚ) h1

/-- The identity functor from a linear monoidal category to its copy with scalars twisted by
a ring endomorphism `σ` sends `σ a • f` to `a • f`: the copy differs from the category only
in its linear structure. -/
theorem toTwist_map_smul {k : Type w} [Field k] (σ : k →+* k) {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] (a : k) {X Y : C} (f : X ⟶ Y) :
    (LinearTwist.toTwist σ C).map (σ a • f) = a • (LinearTwist.toTwist σ C).map f :=
  LinearTwist.toTwist_map_smul σ a f

/-- The identity functor from complex vector spaces to their copy with scalars twisted by
complex conjugation is faithful, exact and monoidal but not linear: it is not a tensor
functor. -/
theorem not_isTensorFunctor_toTwist_conj :
    ¬ IsTensorFunctor ℂ (LinearTwist.toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)) :=
  fun h => LinearTwist.not_linear_toTwist_conj h.2.1

/-- Twisting the scalars by the identity changes nothing: the identity functor to the copy
is then a tensor functor. -/
theorem isTensorFunctor_toTwist_id (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] :
    IsTensorFunctor k (LinearTwist.toTwist (RingHom.id k) C) :=
  haveI : (LinearTwist.toTwist (RingHom.id k) C).Linear k := ⟨fun _ _ => rfl⟩
  IsTensorFunctor.of_isEquivalence _

open Polynomial in
/-- The inclusion of the flat modules over the polynomial ring `ℚ[X]` in all modules is
monoidal, additive, linear, faithful and preserves finite limits, but it is not a tensor
functor: multiplication by `X` on the ring is an epimorphism among flat modules and not
among all modules, so the inclusion is not right exact. -/
theorem not_isTensorFunctor_flatModule_ι :
    ((flatModule ℚ[X]).ι.Additive ∧ (flatModule ℚ[X]).ι.Linear ℚ ∧
      (flatModule ℚ[X]).ι.Faithful ∧ PreservesFiniteLimits (flatModule ℚ[X]).ι) ∧
      ¬ IsTensorFunctor ℚ (flatModule ℚ[X]).ι :=
  ⟨⟨inferInstance, inferInstance, inferInstance, flatModule_ι_preservesFiniteLimits ℚ[X]⟩,
    fun h => flatModule_ι_not_preservesFiniteColimits ℚ[X] X_ne_zero not_isUnit_X
      h.preservesFiniteColimits⟩

section ExtendScalars

variable {R S : Type v} [CommRing R] [CommRing S]

/-- Extension of scalars along a ring homomorphism that has a retraction is faithful:
followed by extension along the retraction it is isomorphic to the identity functor. -/
theorem extendScalars_faithful_of_retraction (f : R →+* S) (r : S →+* R)
    (h : r.comp f = RingHom.id R) : (ModuleCat.extendScalars.{v, v, v} f).Faithful :=
  Functor.Faithful.of_comp_iso (G := ModuleCat.extendScalars.{v, v, v} r)
    ((ModuleCat.extendScalarsComp f r).symm ≪≫
      eqToIso (congrArg (fun g => ModuleCat.extendScalars.{v, v, v} g) h) ≪≫
      ModuleCat.extendScalarsId R)

open ModuleCat ChangeOfRings in
/-- Extension of scalars along a homomorphism of algebras over a field is linear over the
field. -/
theorem extendScalars_linear (k : Type w) [Field k] [Algebra k R] [Algebra k S] (f : R →+* S)
    (hf : ∀ a : k, f (algebraMap k R a) = algebraMap k S a) :
    (ModuleCat.extendScalars.{v, v, v} f).Linear k := by
  refine ⟨fun {M N} g a => ModuleCat.ExtendScalars.hom_ext fun m => ?_⟩
  have h1 : (ModuleCat.extendScalars.{v, v, v} f).map (a • g) ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] (algebraMap k R a • g m) := rfl
  have h2 : (a • (ModuleCat.extendScalars.{v, v, v} f).map g) ((1 : S) ⊗ₜ[R,f] m) =
      (algebraMap k S a * 1) ⊗ₜ[R,f] (g m) := rfl
  refine h1.trans (Eq.trans ?_ h2.symm)
  let _ := Module.compHom S f
  rw [← hf a, TensorProduct.tmul_smul]
  rfl

open ChangeOfRings in
/-- In `S ⊗ R`, formed along `f : R → S`, the tensor `s ⊗ x` vanishes when `f x * s = 0`,
while `s ⊗ 1` vanishes only when `s = 0`. -/
theorem tmul_eq_zero_of_map_mul_eq_zero (f : R →+* S) (x : R) (s : S) (h : f x * s = 0) :
    s ⊗ₜ[R,f] (x * 1) = 0 ∧ (s ⊗ₜ[R,f] (1 : R) = 0 → s = 0) := by
  let _ := Module.compHom S f
  constructor
  · have h2 : x • s = 0 := h
    rw [← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', h2,
      TensorProduct.zero_tmul]
  · intro h3
    have h4 := congrArg (TensorProduct.rid R S) h3
    rwa [TensorProduct.rid_tmul, one_smul, map_zero] at h4

open ModuleCat ChangeOfRings in
/-- Extension of scalars along `f : R → S` is not left exact when the image of some `x` that
is not a zero divisor kills a non-zero element of `S`: multiplication by `x` on `R` is
injective and its extension is not. -/
theorem not_preservesFiniteLimits_extendScalars (f : R →+* S) (x : R)
    (hx : ∀ r : R, x * r = 0 → r = 0) (s : S) (hs : s ≠ 0) (h : f x * s = 0) :
    ¬ PreservesFiniteLimits (ModuleCat.extendScalars.{v, v, v} f) := by
  intro hF
  let g : ModuleCat.of R R ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.mulLeft R x)
  have hg : Mono g := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have h' : x * a = x * b := hab
    exact sub_eq_zero.mp (hx _ (by rw [mul_sub, h', sub_self]))
  have hFg : Mono ((ModuleCat.extendScalars.{v, v, v} f).map g) := inferInstance
  rw [ModuleCat.mono_iff_injective] at hFg
  obtain ⟨h1, h2⟩ := tmul_eq_zero_of_map_mul_eq_zero f x s h
  have h0 : (ModuleCat.extendScalars.{v, v, v} f).map g (s ⊗ₜ[R,f] (1 : R)) =
      (ModuleCat.extendScalars.{v, v, v} f).map g 0 := by
    rw [map_zero]
    exact h1
  exact hs (h2 (hFg h0))

end ExtendScalars

open Polynomial in
/-- Extension of scalars along `ℚ[X] → ℚ[X] × ℚ`, `p ↦ (p, p(0))`, with the monoidal
structure that Mathlib gives it, is additive, linear, faithful and preserves finite colimits,
but it is not a tensor functor: the second factor `ℚ` is not flat over `ℚ[X]`, so the
functor is not left exact. Together with the flat modules this shows that exactness is
asked on both sides. -/
theorem not_isTensorFunctor_extendScalars :
    ((ModuleCat.extendScalars.{0, 0, 0}
          ((RingHom.id ℚ[X]).prod (evalRingHom (0 : ℚ)))).Additive ∧
      (ModuleCat.extendScalars.{0, 0, 0}
          ((RingHom.id ℚ[X]).prod (evalRingHom (0 : ℚ)))).Linear ℚ ∧
      (ModuleCat.extendScalars.{0, 0, 0}
          ((RingHom.id ℚ[X]).prod (evalRingHom (0 : ℚ)))).Faithful ∧
      PreservesFiniteColimits (ModuleCat.extendScalars.{0, 0, 0}
          ((RingHom.id ℚ[X]).prod (evalRingHom (0 : ℚ))))) ∧
      ¬ IsTensorFunctor ℚ (ModuleCat.extendScalars.{0, 0, 0}
          ((RingHom.id ℚ[X]).prod (evalRingHom (0 : ℚ)))) := by
  refine ⟨⟨(ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} _).left_adjoint_additive,
    extendScalars_linear ℚ _ fun a => ?_,
    extendScalars_faithful_of_retraction _ (RingHom.fst ℚ[X] ℚ) (RingHom.fst_comp_prod _ _),
    inferInstance⟩, fun h => ?_⟩
  · refine Prod.ext rfl ?_
    simp
  · refine not_preservesFiniteLimits_extendScalars _ X (fun r hr => ?_) (0, 1) ?_ ?_
      h.preservesFiniteLimits
    · exact (mul_eq_zero.mp hr).resolve_left X_ne_zero
    · exact fun h0 => one_ne_zero (α := ℚ) (congrArg Prod.snd h0)
    · ext <;> simp

/-- Inversion of scalars on the pointed category of the trivial group over the rational
functions over `ZMod 2`, seen as a category linear over `ZMod 2`, is a monoidal equivalence
that commutes with scalars, hence faithful and exact, but it is not additive: it is not a
tensor functor. -/
theorem not_isTensorFunctor_invScalars :
    let b := Pointed.trivialBicharacter (RatFunc (ZMod 2)) (ZMod 1)
    letI := Pointed.linearZModTwo b
    ((Pointed.invScalars b).Linear (ZMod 2) ∧ (Pointed.invScalars b).Faithful ∧
      PreservesFiniteLimits (Pointed.invScalars b) ∧
      PreservesFiniteColimits (Pointed.invScalars b)) ∧
      ¬ IsTensorFunctor (ZMod 2) (Pointed.invScalars b) := by
  intro b
  let _ := Pointed.linearZModTwo b
  have := Pointed.invScalars_isEquivalence b
  exact ⟨⟨Pointed.invScalars_linear_zmod_two b, inferInstance, ⟨fun _ => inferInstance⟩,
    ⟨fun _ => inferInstance⟩⟩,
    fun h => Pointed.not_additive_invScalars_ratFunc b h.additive⟩

/-! ### Tensor functors: properties -/

/-- Between abelian categories, a monoidal functor is a tensor functor exactly when it is
linear, faithful, and sends short exact sequences to short exact sequences. -/
theorem isTensorFunctor_iff_shortExact {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] :
    IsTensorFunctor k F ↔ F.Linear k ∧ F.Faithful ∧
      ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact := by
  have key := (Functor.exact_tfae F).out 0 3
  constructor
  · intro h
    exact ⟨h.linear, h.faithful, key.2 ⟨h.preservesFiniteLimits, h.preservesFiniteColimits⟩⟩
  · rintro ⟨hL, hF, hS⟩
    exact ⟨inferInstance, hL, hF, (key.1 hS).1, (key.1 hS).2⟩

/-- A tensor functor preserves epimorphisms. -/
theorem isTensorFunctor_map_epi {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (h : IsTensorFunctor k F) {X Y : C} (f : X ⟶ Y) [Epi f] :
    Epi (F.map f) := by
  have := h.preservesFiniteColimits
  infer_instance

/-- A tensor functor preserves monomorphisms. -/
theorem isTensorFunctor_map_mono {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (h : IsTensorFunctor k F) {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (F.map f) := by
  have := h.preservesFiniteLimits
  infer_instance

/-- A tensor functor kills no non-zero morphism. -/
theorem isTensorFunctor_map_eq_zero_iff {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (h : IsTensorFunctor k F) {X Y : C} (f : X ⟶ Y) :
    F.map f = 0 ↔ f = 0 := by
  have := h.additive
  have := h.faithful
  exact F.map_eq_zero_iff

/-- A tensor functor sends only zero objects to zero objects. -/
theorem isTensorFunctor_isZero_of_map {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (h : IsTensorFunctor k F) (X : C) (hX : IsZero (F.obj X)) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  rw [← F.map_id] at hX
  exact (isTensorFunctor_map_eq_zero_iff F h (𝟙 X)).1 hX

/-- A tensor functor between abelian categories reflects isomorphisms. -/
theorem isTensorFunctor_isIso_of_map {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (h : IsTensorFunctor k F) {X Y : C} (f : X ⟶ Y)
    (hf : IsIso (F.map f)) : IsIso f := by
  have := h.faithful
  exact isIso_of_reflects_iso f F

/-- A tensor functor does not lower the rank of spaces of morphisms: it embeds `Hom(X, Y)`
linearly into `Hom(F X, F Y)`. -/
theorem isTensorFunctor_rank_hom_le {k : Type w} [Field k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (h : IsTensorFunctor k F) (X Y : C) :
    Module.rank k (X ⟶ Y) ≤ Module.rank k (F.obj X ⟶ F.obj Y) := by
  have := h.additive
  have := h.linear
  exact LinearMap.rank_le_of_injective (F.mapLinearMap k) h.map_injective

/-- Over the rational functions over `ZMod 2`, the identity functor from the copy of the
vector spaces with scalars twisted by the Frobenius endomorphism back to the vector spaces
is faithful, exact and monoidal, but it is not a tensor functor: the endomorphisms of the
unit object have rank at least two in the copy and rank one in the vector spaces. -/
theorem not_isTensorFunctor_fromTwist_frobenius :
    ¬ IsTensorFunctor (RatFunc (ZMod 2))
      (LinearTwist.fromTwist (frobenius (RatFunc (ZMod 2)) 2)
        (FGModuleCat.{0} (RatFunc (ZMod 2)))) :=
  fun h => LinearTwist.not_rank_end_unit_le_frobenius
    (isTensorFunctor_rank_hom_le _ h (𝟙_ _) (𝟙_ _))

/-! ### Tensor equivalence -/

/-- Tensor equivalence is reflexive. -/
theorem isTensorEquivalent_refl (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : IsTensorEquivalent k C C :=
  IsTensorEquivalent.refl k C

/-- Tensor equivalence is symmetric: a quasi-inverse of a tensor equivalence is a tensor
equivalence (EGNO Remark 2.4.10). -/
theorem isTensorEquivalent_symm {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsTensorEquivalent k C D) : IsTensorEquivalent k D C :=
  h.symm

/-- Tensor equivalence is transitive. -/
theorem isTensorEquivalent_trans {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    (h₁ : IsTensorEquivalent k C D) (h₂ : IsTensorEquivalent k D E) :
    IsTensorEquivalent k C E :=
  h₁.trans h₂

/-- Two categories are tensor equivalent exactly when there is an equivalence of categories
between them whose functor is monoidal and linear. -/
theorem isTensorEquivalent_iff_equivalence (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    IsTensorEquivalent k C D ↔
      ∃ (e : C ≌ D) (_ : e.functor.Monoidal), e.functor.Additive ∧ e.functor.Linear k :=
  isTensorEquivalent_iff k C D

/-- Isomorphic groups have tensor equivalent categories of finite dimensional
representations, through the pullback functor. -/
theorem isTensorEquivalent_rep_of_mulEquiv (k : Type) [Field k] {G H : Type} [Group G]
    [Group H] (e : G ≃* H) : IsTensorEquivalent k (FDRep k H) (FDRep k G) :=
  ⟨Action.res (FGModuleCat k) (e : G →* H), resMonoidal (FGModuleCat k) (e : G →* H),
    isTensorFunctor_res k (e : G →* H), res_isEquivalence (FGModuleCat k) e⟩

/-- The representations of the trivial group are tensor equivalent to vector spaces, through
the forgetful functor. -/
theorem isTensorEquivalent_rep_punit (k : Type) [Field k] :
    IsTensorEquivalent k (FDRep k PUnit.{1}) (FGModuleCat k) :=
  ⟨Action.forget (FGModuleCat k) PUnit.{1}, inferInstance, isTensorFunctor_forget k PUnit.{1},
    (Action.actionPUnitEquivalence (V := FGModuleCat k)).isEquivalence_functor⟩

/-- The representations of the group with two elements over the rationals are not tensor
equivalent to vector spaces: an equivalence would be full and faithful and preserve the
unit, but the sign representation receives no non-zero morphism from the unit. -/
theorem not_isTensorEquivalent_rep_units_vec :
    ¬ IsTensorEquivalent ℚ (FDRep ℚ ℤˣ) (FGModuleCat ℚ) := by
  rintro ⟨F, hM, hF, hE⟩
  have := hF.additive
  exact rep_units_int_no_fullyFaithful ℚ (by norm_num) F (Functor.Monoidal.εIso F).symm

/-- The forgetful functor from the representations of the group with two elements is a
tensor functor to vector spaces, but the two categories are not tensor equivalent. -/
theorem isTensorFunctor_forget_units_and_not_isTensorEquivalent :
    IsTensorFunctor ℚ (Action.forget (FGModuleCat ℚ) ℤˣ) ∧
      ¬ IsTensorEquivalent ℚ (FDRep ℚ ℤˣ) (FGModuleCat ℚ) :=
  ⟨isTensorFunctor_forget ℚ ℤˣ, not_isTensorEquivalent_rep_units_vec⟩

/-- Vector spaces over the rational functions over `ZMod 2` are not tensor equivalent to
their copy with scalars twisted by the Frobenius endomorphism, which is not surjective,
although the identity functor is a monoidal equivalence between the two: a tensor
equivalence is linear, not only monoidal. -/
theorem not_isTensorEquivalent_linearTwist_frobenius :
    ¬ IsTensorEquivalent (RatFunc (ZMod 2)) (FGModuleCat.{0} (RatFunc (ZMod 2)))
      (LinearTwist (frobenius (RatFunc (ZMod 2)) 2) (FGModuleCat.{0} (RatFunc (ZMod 2)))) := by
  rintro ⟨F, hM, hF, hE⟩
  have := hF.1
  exact LinearTwist.not_linear_of_fullyFaithful_frobenius F hF.2.1

/-- A tensor equivalence identifies the endomorphisms of the two unit objects, linearly. -/
theorem isTensorEquivalent_end_unit {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsTensorEquivalent k C D) :
    Nonempty ((𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ D ⟶ 𝟙_ D)) := by
  obtain ⟨F, hM, hF, hE⟩ := h
  have := hF.additive
  have := hF.linear
  exact ⟨(LinearEquiv.ofBijective (F.mapLinearMap k (X := 𝟙_ C) (Y := 𝟙_ C))
    ⟨F.map_injective, F.map_surjective⟩).trans
    (Linear.homCongr k (Functor.Monoidal.εIso F).symm (Functor.Monoidal.εIso F).symm)⟩

/-- A tensor equivalence carries tensor squares to tensor squares: if every object of the
second category has tensor square isomorphic to the unit, so has every object of the
first. -/
theorem isTensorEquivalent_tensor_self_iso_unit {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsTensorEquivalent k C D) (hD : ∀ Y : D, Nonempty (Y ⊗ Y ≅ 𝟙_ D)) (X : C) :
    Nonempty (X ⊗ X ≅ 𝟙_ C) := by
  obtain ⟨F, hM, hF, hE⟩ := h
  obtain ⟨e⟩ := hD (F.obj X)
  exact ⟨F.preimageIso ((Functor.Monoidal.μIso F X X).symm ≪≫ e ≪≫ Functor.Monoidal.εIso F)⟩

/-- The functor between the pointed categories on two groups along a bijection of the
groups: it moves the degrees along the bijection and keeps the scalars of morphisms. -/
def relabelAlong {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (b : Bicharacter G ℚ)
    (b' : Bicharacter G' ℚ) (e : G ≃ G') : Pointed b ⥤ Pointed b' where
  obj x := ⟨e x.deg⟩
  map {x y} f := ⟨Pointed.scalar f, fun h =>
    Pointed.scalar_eq_zero f fun h' => h (congrArg e h')⟩

/-- The functor along a bijection of the groups is an additive and linear equivalence of
categories. -/
theorem relabelAlong_equivalence {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (b : Bicharacter G ℚ) (b' : Bicharacter G' ℚ) (e : G ≃ G') :
    (relabelAlong b b' e).IsEquivalence ∧ (relabelAlong b b' e).Additive ∧
      (relabelAlong b b' e).Linear ℚ := by
  have h1 : (relabelAlong b b' e).Faithful := ⟨fun {x y} {f g} h => by
    have h' : Pointed.scalar ((relabelAlong b b' e).map f) =
        Pointed.scalar ((relabelAlong b b' e).map g) := congrArg Pointed.scalar h
    exact Pointed.hom_ext h'⟩
  have h2 : (relabelAlong b b' e).Full :=
    ⟨fun {x y} f => ⟨⟨Pointed.scalar f, fun h =>
      Pointed.scalar_eq_zero f fun h' => h (e.injective h')⟩, Pointed.hom_ext rfl⟩⟩
  have h3 : (relabelAlong b b' e).EssSurj :=
    ⟨fun y => ⟨⟨e.symm y.deg⟩, ⟨Pointed.isoOfUnit 1 (e.apply_symm_apply y.deg)⟩⟩⟩
  exact ⟨{ }, ⟨Pointed.hom_ext rfl⟩, ⟨fun _ _ => Pointed.hom_ext rfl⟩⟩

/-- The pointed categories on the cyclic group `ZMod 4` and on the group `ZMod 2 × ZMod 2`
are equivalent as linear categories, by an equivalence that preserves the unit object, but
they are not tensor equivalent: in the second every object has tensor square the unit, in
the first the object of degree `1` has not. -/
theorem exists_linear_equivalence_and_not_isTensorEquivalent_pointed :
    (∃ F : Pointed (Pointed.trivialBicharacter ℚ (ZMod 4)) ⥤
        Pointed (Pointed.trivialBicharacter ℚ (ZMod 2 × ZMod 2)),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear ℚ ∧ Nonempty (F.obj (𝟙_ _) ≅ 𝟙_ _)) ∧
      ¬ IsTensorEquivalent ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 4)))
        (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2 × ZMod 2))) := by
  constructor
  · let e : ZMod 4 ≃ ZMod 2 × ZMod 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
    obtain ⟨h1, h2, h3⟩ := relabelAlong_equivalence
      (Pointed.trivialBicharacter ℚ (ZMod 4)) (Pointed.trivialBicharacter ℚ (ZMod 2 × ZMod 2)) e
    refine ⟨_, h1, h2, h3, ⟨Pointed.isoOfUnit 1 ?_⟩⟩
    show e 0 = 0
    decide
  · intro h
    obtain ⟨i⟩ := isTensorEquivalent_tensor_self_iso_unit h
      (fun Y => ⟨Pointed.isoOfUnit 1 (by
        show Y.deg + Y.deg = 0
        generalize Y.deg = y
        revert y
        decide)⟩) ⟨1⟩
    have h4 := Pointed.deg_eq_of_iso i
    revert h4
    show ((1 : ZMod 4) + 1 = 0) → False
    decide

/-! ### Braided equivalence -/

/-- Braided equivalence is reflexive. -/
theorem isBraidedEquivalent_refl (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsBraidedEquivalent k C C :=
  IsBraidedEquivalent.refl k C

/-- Braided equivalence is symmetric. -/
theorem isBraidedEquivalent_symm {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) : IsBraidedEquivalent k D C :=
  h.symm

/-- Braided equivalence is transitive. -/
theorem isBraidedEquivalent_trans {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E]
    (h₁ : IsBraidedEquivalent k C D) (h₂ : IsBraidedEquivalent k D E) :
    IsBraidedEquivalent k C E :=
  h₁.trans h₂

/-- Braided equivalent categories are tensor equivalent. -/
theorem isTensorEquivalent_of_isBraidedEquivalent {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) : IsTensorEquivalent k C D :=
  h.isTensorEquivalent

/-- Two braided categories are braided equivalent exactly when there is an equivalence of
categories between them whose functor is braided monoidal and linear. -/
theorem isBraidedEquivalent_iff_equivalence (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] :
    IsBraidedEquivalent k C D ↔
      ∃ (e : C ≌ D) (_ : e.functor.Braided), e.functor.Additive ∧ e.functor.Linear k :=
  isBraidedEquivalent_iff k C D

/-- Isomorphic groups have braided equivalent categories of finite dimensional
representations, through the pullback functor. -/
theorem isBraidedEquivalent_rep_of_mulEquiv (k : Type) [Field k] {G H : Type} [Group G]
    [Group H] (e : G ≃* H) : IsBraidedEquivalent k (FDRep k H) (FDRep k G) :=
  ⟨Action.res (FGModuleCat k) (e : G →* H), resBraided (FGModuleCat k) (e : G →* H),
    isTensorFunctor_res k (e : G →* H), res_isEquivalence (FGModuleCat k) e⟩

/-- The representations of the trivial group are braided equivalent to vector spaces. -/
theorem isBraidedEquivalent_rep_punit (k : Type) [Field k] :
    IsBraidedEquivalent k (FDRep k PUnit.{1}) (FGModuleCat k) :=
  ⟨Action.forget (FGModuleCat k) PUnit.{1}, inferInstance, isTensorFunctor_forget k PUnit.{1},
    (Action.actionPUnitEquivalence (V := FGModuleCat k)).isEquivalence_functor⟩

/-- The representations of the group with two elements over the rationals are not braided
equivalent to vector spaces, although the forgetful functor is a braided tensor functor. -/
theorem not_isBraidedEquivalent_rep_units_vec :
    ¬ IsBraidedEquivalent ℚ (FDRep ℚ ℤˣ) (FGModuleCat ℚ) :=
  fun h => not_isTensorEquivalent_rep_units_vec h.isTensorEquivalent

/-- Vector spaces over the rational functions over `ZMod 2` are not braided equivalent to
their copy with scalars twisted by the Frobenius endomorphism, although the identity functor
is a braided monoidal equivalence between the two: a braided equivalence is linear. -/
theorem not_isBraidedEquivalent_linearTwist_frobenius :
    ¬ IsBraidedEquivalent (RatFunc (ZMod 2)) (FGModuleCat.{0} (RatFunc (ZMod 2)))
      (LinearTwist (frobenius (RatFunc (ZMod 2)) 2) (FGModuleCat.{0} (RatFunc (ZMod 2)))) := by
  rintro ⟨F, hB, hF, hE⟩
  have := hF.1
  exact LinearTwist.not_linear_of_fullyFaithful_frobenius F hF.2.1

/-- Braided equivalent categories are those between which a `⊗`-equivalence exists. -/
theorem isBraidedEquivalent_iff_nonempty_tensorEquivalence (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] :
    IsBraidedEquivalent k C D ↔ Nonempty (TensorEquivalence k C D) := by
  constructor
  · rintro ⟨F, hB, hF, hE⟩
    exact ⟨{ toFunctor := F, braided := hB, additive := hF.additive, linear := hF.linear,
             isEquivalence := hE }⟩
  · rintro ⟨e⟩
    exact ⟨e.toFunctor, e.braided, IsTensorFunctor.of_isEquivalence e.toFunctor, e.isEquivalence⟩

/-- A braided equivalence keeps the scalar by which the braiding of an object with itself
acts: if the braiding of `X` with itself is `c` times the identity of `X ⊗ X`, and that
identity is not zero, the second category has such an object as well. On pointed braided
categories these scalars are the values of the quadratic form (EGNO Section 8.4). -/
theorem isBraidedEquivalent_exists_braiding_self_eq_smul {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) (X : C) (c : k)
    (hX : (β_ X X).hom = c • 𝟙 (X ⊗ X)) (h0 : 𝟙 (X ⊗ X) ≠ 0) :
    ∃ Y : D, (β_ Y Y).hom = c • 𝟙 (Y ⊗ Y) ∧ 𝟙 (Y ⊗ Y) ≠ 0 := by
  obtain ⟨F, hB, hF, hE⟩ := h
  have := hF.faithful
  have := hF.linear
  refine ⟨F.obj X, ?_, fun h1 => h0 (F.map_injective ?_)⟩
  · have h2 := F.map_braiding X X
    rw [hX, F.map_smul, F.map_id] at h2
    have h3 : (β_ (F.obj X) (F.obj X)).hom =
        Functor.LaxMonoidal.μ F X X ≫ (Functor.OplaxMonoidal.δ F X X ≫
          (β_ (F.obj X) (F.obj X)).hom ≫ Functor.LaxMonoidal.μ F X X) ≫
          Functor.OplaxMonoidal.δ F X X := by
      simp
    rw [h3, ← h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.μ_δ]
  · have h4 : F.map (𝟙 (X ⊗ X)) = Functor.OplaxMonoidal.δ F X X ≫ 𝟙 (F.obj X ⊗ F.obj X) ≫
        Functor.LaxMonoidal.μ F X X := by
      simp
    rw [h4, h1, zero_comp, comp_zero, F.map_zero]

/-- A braided equivalence carries symmetric braidings to symmetric braidings. -/
theorem isBraidedEquivalent_symmetric {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D]
    (h : IsBraidedEquivalent k C D)
    (hD : ∀ Y Y' : D, (β_ Y Y').hom ≫ (β_ Y' Y).hom = 𝟙 (Y ⊗ Y')) (X X' : C) :
    (β_ X X').hom ≫ (β_ X' X).hom = 𝟙 (X ⊗ X') := by
  obtain ⟨F, hB, hF, hE⟩ := h
  have := hF.faithful
  apply F.map_injective
  rw [F.map_comp, F.map_braiding, F.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, reassoc_of% (hD (F.obj X) (F.obj X')),
    Functor.Monoidal.δ_μ, F.map_id]

/-- Morphisms of the monoidal opposite `Cᴹᵒᵖ` of a preadditive category are added as in
`C`. -/
local instance mopPreadditive (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    Preadditive Cᴹᵒᵖ where
  homGroup _ _ :=
    Equiv.addCommGroup ⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩
  add_comp _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- Scalars act on the morphisms of the monoidal opposite `Cᴹᵒᵖ` of a linear category as on
those of `C`. -/
local instance mopLinear (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] : Linear k Cᴹᵒᵖ where
  homModule _ _ :=
    Equiv.module k ⟨Quiver.Hom.unmop, Quiver.Hom.mop, fun _ => rfl, fun _ => rfl⟩
  smul_comp _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := MonoidalOpposite.hom_ext (Linear.comp_smul _ _ _ _ _ _)

/-- Every braided category is braided equivalent to its monoidal opposite `Cᴹᵒᵖ`, the same
category with the tensor product `X ⊗ Y` replaced by `Y ⊗ X`: the identity functor is braided
monoidal with the braiding itself as its monoidal structure (EGNO Exercise 8.1.9). -/
theorem isBraidedEquivalent_mop (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsBraidedEquivalent k C Cᴹᵒᵖ :=
  haveI : (mopFunctor C).Additive := ⟨rfl⟩
  haveI : (mopFunctor C).Linear k := ⟨fun _ _ => rfl⟩
  haveI : (mopFunctor C).IsEquivalence := (MonoidalOpposite.mopEquiv C).isEquivalence_functor
  ⟨mopFunctor C, inferInstance, IsTensorFunctor.of_isEquivalence (mopFunctor C), inferInstance⟩

/-- The pointed categories of two bicharacters on the same group, which differ only in
their braidings, are tensor equivalent. -/
theorem isTensorEquivalent_pointed (k : Type) [Field k] {G : Type} [AddCommGroup G]
    (b b' : Bicharacter G k) : IsTensorEquivalent k (Pointed b) (Pointed b') :=
  letI := Pointed.relabelMonoidal b b'
  ⟨Pointed.relabel b b', inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- Over the rationals, the pointed category on `ZMod 2` with the braiding `(-1) ^ (x y)`,
the simple objects of super vector spaces, is not braided equivalent to the one with the
trivial braiding: the braiding of the odd object with itself is `-1`, not `1`. -/
theorem not_isBraidedEquivalent_pointed_parity :
    ¬ IsBraidedEquivalent ℚ (Pointed (Pointed.parityBicharacter ℚ))
      (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) := by
  rintro ⟨F, hB, hF, hE⟩
  exact Pointed.no_faithful_braided_parity_trivial ℚ (by norm_num) F

/-- Tensor equivalence does not imply braided equivalence: the two pointed categories on
`ZMod 2` above are tensor equivalent. -/
theorem isTensorEquivalent_pointed_parity :
    IsTensorEquivalent ℚ (Pointed (Pointed.parityBicharacter ℚ))
      (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
  isTensorEquivalent_pointed ℚ _ _

section Reverse

attribute [local instance] Pointed.fact_prime_five

/-- A braiding is told apart from its reverse: over the field with five elements the pointed
categories on `ZMod 4` with the braidings `2 ^ (x y)` and `2 ^ (-x y) = 3 ^ (x y)` are tensor
equivalent and not braided equivalent, since the generator braids with itself by `2` in the
first and no object does so in the second (EGNO Definition 8.1.7: a braided functor carries the
braiding to the braiding, not to the reverse one). -/
theorem not_isBraidedEquivalent_pointed_inverse :
    IsTensorEquivalent (ZMod 5) (Pointed (Pointed.powerBicharacter Pointed.unitTwo))
        (Pointed (Pointed.powerBicharacter Pointed.unitTwo⁻¹)) ∧
      ¬ IsBraidedEquivalent (ZMod 5) (Pointed (Pointed.powerBicharacter Pointed.unitTwo))
        (Pointed (Pointed.powerBicharacter Pointed.unitTwo⁻¹)) := by
  refine ⟨isTensorEquivalent_pointed (ZMod 5) _ _, fun h => ?_⟩
  obtain ⟨⟨y⟩, hY, -⟩ := isBraidedEquivalent_exists_braiding_self_eq_smul h ⟨1⟩ 2
    (Pointed.hom_ext (by
      rw [Pointed.scalar_braiding_hom, Pointed.scalar_smul, Pointed.scalar_id]
      decide))
    (fun h0 => one_ne_zero (α := ZMod 5) (congrArg Pointed.scalar h0))
  have h1 := congrArg Pointed.scalar hY
  rw [Pointed.scalar_braiding_hom, Pointed.scalar_smul, Pointed.scalar_id] at h1
  clear hY
  revert h1
  revert y
  decide

end Reverse

/-! ### Graded vector spaces with twisted associators -/

section TwistedAssociators

open VecG VecGSanity Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω ω' : groupCohomology.mulCocycles₃ G kˣ}

/-- The identity functor `Vec_G^ω ⥤ Vec_G^ω'` between the graded vector spaces for two
cocycles: an object goes to the object with the same basis and the same degrees, a morphism
to the morphism with the same matrix. -/
def vecGId (ω ω' : groupCohomology.mulCocycles₃ G kˣ) : VecG k ω ⥤ VecG k ω' where
  obj X := Obj.of k ω' X.ι X.deg
  map {X Y} f := ofMat (X := Obj.of k ω' X.ι X.deg) (Y := Obj.of k ω' Y.ι Y.deg) (mat f)
    (preservesDeg_mat f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity functor `Vec_G^ω ⥤ Vec_G^ω'` is additive. -/
theorem vecGId_additive : (vecGId ω ω').Additive :=
  ⟨rfl⟩

/-- The identity functor `Vec_G^ω ⥤ Vec_G^ω'` is linear. -/
theorem vecGId_linear : (vecGId ω ω').Linear k :=
  ⟨fun _ _ => rfl⟩

/-- The identity functor `Vec_G^ω ⥤ Vec_G^ω'` is an equivalence of categories. -/
theorem vecGId_isEquivalence : (vecGId ω ω').IsEquivalence :=
  { faithful := ⟨fun {_ _} _ _ hfg => hom_ext fun i j =>
      congrFun (congrFun (congrArg mat hfg) i) j⟩
    full := ⟨fun {X Y} g => ⟨ofMat (X := X) (Y := Y) (mat g) (preservesDeg_mat g), rfl⟩⟩
    essSurj := ⟨fun Y => ⟨Obj.of k ω Y.ι Y.deg, ⟨Iso.refl Y⟩⟩⟩ }

/-- With any monoidal structure, the identity functor `Vec_G^ω ⥤ Vec_G^ω'` is a tensor
functor: it is linear and an equivalence of categories. -/
theorem isTensorFunctor_vecGId [(vecGId ω ω').Monoidal] :
    IsTensorFunctor k (vecGId ω ω') :=
  haveI := vecGId_additive (k := k) (ω := ω) (ω' := ω')
  haveI := vecGId_linear (k := k) (ω := ω) (ω' := ω')
  haveI := vecGId_isEquivalence (k := k) (ω := ω) (ω' := ω')
  IsTensorFunctor.of_isEquivalence _

/-- The identity functor `Vec_G^ω ⥤ Vec_G^ω'` admits the structure of a tensor functor
exactly when the two cocycles are cohomologous, that is, when they differ by the coboundary
of a 2-cochain `ψ`; the values of `ψ` are the scalars of the monoidal structure on the
objects `δ_a ⊗ δ_b` (EGNO Section 2.6 with Example 4.2.7). -/
theorem exists_isTensorFunctor_vecGId_iff :
    (∃ _ : (vecGId ω ω').Monoidal, IsTensorFunctor k (vecGId ω ω')) ↔
      ∃ ψ : G → G → kˣ, ∀ a b c,
        ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c := by
  constructor
  · rintro ⟨M, -⟩
    exact exists_cochain_of_tensorator
      (fun X Y => μ (vecGId ω ω') X Y) (fun X Y => δ (vecGId ω ω') X Y)
      (fun X Y => Functor.Monoidal.μ_δ (vecGId ω ω') X Y)
      (fun f Z => μ_natural_left (vecGId ω ω') f Z)
      (fun Z _ _ f => μ_natural_right (vecGId ω ω') Z f)
      (fun X Y Z => associativity (vecGId ω ω') X Y Z)
  · rintro ⟨ψ, h⟩
    let M : (vecGId ω ω').Monoidal := Functor.CoreMonoidal.toMonoidal
      { εIso := unitComparison ψ
        μIso := tensorator ψ
        μIso_hom_natural_left := fun f Z => tensorator_natural_left ψ f Z
        μIso_hom_natural_right := fun Z f => tensorator_natural_right ψ Z f
        associativity := tensorator_associativity ψ h
        left_unitality := tensorator_left_unitality ψ h
        right_unitality := tensorator_right_unitality ψ h }
    exact ⟨M, isTensorFunctor_vecGId⟩

/-- Cohomologous 3-cocycles give tensor equivalent categories of graded vector spaces: the
identity functor with the monoidal structure given by the 2-cochain is a tensor
equivalence (EGNO Section 2.6). -/
theorem isTensorEquivalent_vecG_of_cohomologous (ψ : G → G → kˣ)
    (h : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c) :
    IsTensorEquivalent k (VecG k ω) (VecG k ω') := by
  obtain ⟨M, hT⟩ := exists_isTensorFunctor_vecGId_iff.mpr ⟨ψ, h⟩
  exact ⟨vecGId ω ω', M, hT, vecGId_isEquivalence⟩

/-- The endomorphism of an object `X` of a monoidal category obtained from an isomorphism
`φ : X ⊗ X ≅ 𝟙`: the composite `X ≅ X ⊗ 𝟙 ⟶ X ⊗ (X ⊗ X) ≅ (X ⊗ X) ⊗ X ⟶ 𝟙 ⊗ X ≅ X` of
`φ⁻¹`, the associator and `φ`. -/
def pairingLoop {C : Type*} [Category C] [MonoidalCategory C] (X : C) (φ : X ⊗ X ≅ 𝟙_ C) :
    X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ φ.inv ≫ (α_ X X X).inv ≫ φ.hom ▷ X ≫ (λ_ X).hom

/-- A monoidal functor `F` carries the loop of `φ : X ⊗ X ≅ 𝟙` to the loop of the induced
isomorphism `F X ⊗ F X ≅ F (X ⊗ X) ≅ F 𝟙 ≅ 𝟙`. -/
theorem map_pairingLoop {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) (φ : X ⊗ X ≅ 𝟙_ C) :
    F.map (pairingLoop X φ) =
      pairingLoop (F.obj X)
        (Functor.Monoidal.μIso F X X ≪≫ F.mapIso φ ≪≫ (Functor.Monoidal.εIso F).symm) := by
  simp only [pairingLoop, Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]

/-- In `Vec_G^ω`, on an object with one basis vector, of degree `g`, the loop of any
isomorphism `φ : X ⊗ X ≅ 𝟙` is the scalar `(ω g 1 1)⁻¹ (ω g g g)⁻¹ (ω 1 1 g)⁻¹`. -/
theorem mat_pairingLoop (Y : VecG k ω) (φ : Y ⊗ Y ≅ 𝟙_ (VecG k ω)) (i : Y.ι)
    (hi : ∀ j : Y.ι, j = i) :
    mat (pairingLoop Y φ) i i =
      (((ω.1 (Y.deg i) 1 1)⁻¹ * (ω.1 (Y.deg i) (Y.deg i) (Y.deg i))⁻¹ *
        (ω.1 1 1 (Y.deg i))⁻¹ : kˣ) : k) := by
  have hφ : mat φ.inv PUnit.unit (i, i) * mat φ.hom (i, i) PUnit.unit = 1 := by
    have h := congrArg (fun f => mat f PUnit.unit PUnit.unit) φ.inv_hom_id
    rw [mat_comp_of_forall_eq _ _ _ _ (i, i) (by rintro ⟨a, b⟩; rw [hi a, hi b]), mat_id,
      Matrix.one_apply_eq] at h
    exact h
  unfold pairingLoop
  rw [mat_rightUnitor_inv_comp,
    mat_comp_of_forall_eq _ _ _ _ (i, (i, i)) (by rintro ⟨a, b, c⟩; rw [hi a, hi b, hi c]),
    mat_whiskerLeft, mat_associator_inv_comp, mat_comp_leftUnitor_hom, mat_whiskerRight,
    if_pos rfl, if_pos rfl, Units.val_mul, Units.val_mul]
  linear_combination ((((ω.1 (Y.deg i) 1 1)⁻¹ : kˣ) : k) *
    (((ω.1 (Y.deg i) (Y.deg i) (Y.deg i))⁻¹ : kˣ) : k) *
      (((ω.1 1 1 (Y.deg i))⁻¹ : kˣ) : k)) * hφ

/-- The 3-cocycle on the group with two elements that is `-1` on the triple of generators
and `1` elsewhere, with values in the units of `ZMod 3`. -/
def oddCocycle : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 3)ˣ :=
  ⟨fun a b c => if a = gen ∧ b = gen ∧ c = gen then -1 else 1, by
    rw [groupCohomology.mem_mulCocycles₃]
    unfold groupCohomology.IsMulCocycle₃B
    decide⟩

/-- The vector spaces graded by the group with two elements, with the trivial associator and
with the associator `-1` on the odd line, are not tensor equivalent, although the identity
functor is an equivalence of linear categories between them that commutes with the tensor
product of objects and keeps the unit object: only the compatibility of a monoidal structure
with the associators fails. The loop of an isomorphism `X ⊗ X ≅ 𝟙` on the odd line is the
identity for the first category and minus the identity for the second. -/
theorem vecGId_oddCocycle_equivalence_and_not_isTensorEquivalent :
    ((vecGId 1 oddCocycle).IsEquivalence ∧ (vecGId 1 oddCocycle).Additive ∧
        (vecGId 1 oddCocycle).Linear (ZMod 3) ∧
        (∀ X Y, (vecGId 1 oddCocycle).obj (X ⊗ Y) =
          (vecGId 1 oddCocycle).obj X ⊗ (vecGId 1 oddCocycle).obj Y) ∧
        (vecGId 1 oddCocycle).obj (𝟙_ _) = 𝟙_ _) ∧
      ¬ IsTensorEquivalent (ZMod 3)
        (VecG (ZMod 3) (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 3)ˣ))
        (VecG (ZMod 3) oddCocycle) := by
  refine ⟨⟨vecGId_isEquivalence, vecGId_additive, vecGId_linear, fun _ _ => rfl, rfl⟩, ?_⟩
  rintro ⟨F, hM, -, hE⟩
  let X : VecG (ZMod 3)
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 3)ˣ) :=
    single (ZMod 3) 1 gen
  have hgg : (1 : Multiplicative (ZMod 2)) = gen * gen := by decide
  let φ₀ : X ⊗ X ≅ 𝟙_ _ := monoIso (Equiv.prodPUnit PUnit) (fun _ => hgg) (fun _ => 1)
  have h0 : pairingLoop X φ₀ = 𝟙 X := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_pairingLoop X φ₀ PUnit.unit (fun _ => rfl), mat_id, Matrix.one_apply_eq]
    simp
  let Y := F.obj X
  let φ' : Y ⊗ Y ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso F X X ≪≫ F.mapIso φ₀ ≪≫ (Functor.Monoidal.εIso F).symm
  have h1 : pairingLoop Y φ' = 𝟙 Y := by
    rw [← map_pairingLoop, h0, F.map_id]
  have hcard : Fintype.card Y.ι * Fintype.card Y.ι = 1 := by
    have h := Matrix.square_of_invertible (mat φ'.hom) (mat φ'.inv)
      (by rw [← mat_comp, φ'.hom_inv_id, mat_id]) (by rw [← mat_comp, φ'.inv_hom_id, mat_id])
    rw [← Fintype.card_prod]
    exact h
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_left hcard)
  have hdeg : Y.deg i = gen := by
    by_contra hne
    have h1' : Y.deg i = 1 := by
      revert hne
      generalize Y.deg i = g
      revert g
      decide
    have : Unique Y.ι := ⟨⟨i⟩, hi⟩
    let e : Y ≅ 𝟙_ (VecG (ZMod 3) oddCocycle) :=
      monoIso (Equiv.equivPUnit Y.ι) (fun j => by rw [hi j, h1']; rfl) (fun _ => 1)
    have hfull : F.Full := inferInstance
    have hfaith : F.Faithful := inferInstance
    have h3 := (single_iso_iff (ZMod 3)
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 3)ˣ) gen 1).mp
      ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩
    revert h3
    decide
  have h2 := congrArg (fun f => mat f i i) h1
  rw [mat_pairingLoop Y φ' i hi, mat_id, Matrix.one_apply_eq, hdeg] at h2
  revert h2
  decide

/-- The identity functor between the vector spaces graded by the group with two elements
with the trivial associator and with the associator `-1` on the odd line admits no structure
of a tensor functor (EGNO Example 4.2.7: the identity functor for non-cohomologous
cocycles). -/
theorem not_isTensorFunctor_vecGId_oddCocycle :
    ¬ ∃ _ : (vecGId 1 oddCocycle).Monoidal,
      IsTensorFunctor (ZMod 3) (vecGId 1 oddCocycle) := by
  rintro ⟨M, hT⟩
  exact vecGId_oddCocycle_equivalence_and_not_isTensorEquivalent.2
    ⟨vecGId 1 oddCocycle, M, hT, vecGId_isEquivalence⟩

/-- The cocycle that is `-1` on the triple of generators of the group with two elements is
not the coboundary of a 2-cochain. -/
theorem oddCocycle_not_coboundary :
    ¬ ∃ ψ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 3)ˣ, ∀ a b c,
      oddCocycle.1 a b c * ψ b c * ψ a (b * c) = ψ a b * ψ (a * b) c := by
  rintro ⟨ψ, h⟩
  exact not_isTensorFunctor_vecGId_oddCocycle
    (exists_isTensorFunctor_vecGId_iff.mpr ⟨ψ, fun a b c => by
      rw [h a b c]
      change _ = 1 * ψ a b * ψ (a * b) c
      rw [one_mul]⟩)

end TwistedAssociators

end FunctorSanity

end TensorCat
