/-
Tests for direct sums of simple objects and for multifusion and fusion categories in the
presentable setting.
-/
import Canon.PrTensor.Fusion
import Canon.PrTensor.IndCompletion.Sanity
import Canon.Lemmas.Checks.PrTensorValues.FusionIndCompletion
import Canon.Lemmas.PrTensor.CompactProjectiveAbelian
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.GradedVect
import Canon.Lemmas.PrTensor.IdempotentRepSimple
import Canon.Lemmas.PrTensor.SignRep
import Canon.Lemmas.PrTensor.TensorSquareField
import Canon.Lemmas.TensorCat.SemisimpleCofan
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

section General

variable {C : Type (u + 1)} [Category.{u} C] [HasZeroMorphisms C]

/-- A zero object is the direct sum of the empty family of simple objects. -/
theorem isDirectSumOfSimples_of_isZero {X : C} (hX : IsZero X) : IsDirectSumOfSimples X :=
  ⟨PEmpty.{u + 1}, PEmpty.elim, Cofan.mk X (fun i => i.elim), fun i => i.elim,
    ⟨Cofan.IsColimit.mk _ (fun s => hX.to_ s.pt) (fun _ i => i.elim)
      (fun _ _ _ => hX.eq_of_src _ _)⟩, ⟨Iso.refl X⟩⟩

/-- A simple object is the direct sum of the one-member family consisting of itself. -/
theorem isDirectSumOfSimples_of_simple (X : C) [Simple X] : IsDirectSumOfSimples X :=
  ⟨PUnit.{u + 1}, fun _ => X, Cofan.mk X (fun _ => 𝟙 X), fun _ => inferInstance,
    ⟨Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun s _ => Category.id_comp _)
      (fun s m hm => by simpa using hm PUnit.unit)⟩, ⟨Iso.refl X⟩⟩

/-- Being a direct sum of simple objects is invariant under isomorphism. -/
theorem isDirectSumOfSimples_of_iso {X Y : C} (e : X ≅ Y) (h : IsDirectSumOfSimples X) :
    IsDirectSumOfSimples Y := by
  obtain ⟨ι, S, c, hS, hc, ⟨e'⟩⟩ := h
  exact ⟨ι, S, c, hS, hc, ⟨e.symm ≪≫ e'⟩⟩

/-- Link with `TensorCat.IsSemisimpleObject`, the semisimple objects of the library of tensor
categories, which are the direct sums of finitely many simple objects: each of them is a direct
sum of simple objects in the present sense, where the family may be infinite. -/
theorem isDirectSumOfSimples_of_isSemisimpleObject {X : C}
    (h : TensorCat.IsSemisimpleObject X) : IsDirectSumOfSimples X :=
  h.exists_cofan

end General

section Unit

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

variable (k A) in
/-- The conditions on a fusion category in the presentable setting, one by one: it is
cp-rigid, every object is a direct sum of simple objects, the unit object is simple, some
finite list of simple objects contains an isomorphic copy of each simple object, and the
endomorphisms of the unit object form a finite-dimensional vector space. -/
theorem isPrFusion_iff :
    IsPrFusion k A ↔ IsCpRigid k A ∧ (∀ X : A, IsDirectSumOfSimples X) ∧ Simple (𝟙_ A) ∧
      (∃ (n : ℕ) (S : Fin n → A),
        (∀ i, Simple (S i)) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
      Module.Finite k (End (𝟙_ A)) :=
  ⟨fun h => ⟨h.2.1.1, h.2.1.2.1, h.2.2, h.2.1.2.2.1, h.2.1.2.2.2⟩,
    fun h => ⟨h.1.toIsPrTensor, ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.2.2.1⟩⟩

variable (k A) in
/-- Link with `IsPrMultifusion`: the fusion categories in the presentable setting are the
multifusion categories in the presentable setting whose unit object is simple; such a
category is a tensor category in the presentable setting, since it is cp-rigid. -/
theorem isPrFusion_iff_isPrMultifusion_and_simple :
    IsPrFusion k A ↔ IsPrMultifusion k A ∧ Simple (𝟙_ A) :=
  ⟨fun h => h.2, fun h => ⟨h.1.1.toIsPrTensor, h⟩⟩

/-- A multifusion category in the presentable setting in which the endomorphisms of the unit
object are the scalars is a fusion category: its unit object is a direct sum of simple
objects, and the endomorphisms of the zero object or of a direct sum of more than one simple
object are not the scalars. -/
theorem IsPrMultifusion.isPrFusion_of_bijective_algebraMap (h : IsPrMultifusion k A)
    (hb : Function.Bijective (algebraMap k (End (𝟙_ A)))) : IsPrFusion k A := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := h.2.1 (𝟙_ A)
  have := PrTensorLemmas.simple_of_bijective_algebraMap_end k c hc hS
    (PrTensorLemmas.bijective_algebraMap_end_of_iso k e hb)
  exact ⟨h.1.toIsPrTensor, h, Simple.of_iso e⟩

/-- A multifusion category in the presentable setting is abelian, for its own addition of
morphisms: it is generated under colimits by compact projective objects. The definition assumes
no kernels; they follow. -/
theorem IsPrMultifusion.exists_abelian (h : IsPrMultifusion k A) :
    ∃ hA : Abelian A, hA.toPreadditive = ‹Preadditive A› := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h.1.hasEnoughCompactProjectives
  exact ⟨PrTensorLemmas.CompactGenerators.abelian (k := k) (G := G) ⟨hG, hclosure⟩, rfl⟩

/-- A fusion category in the presentable setting is abelian, as the fusion categories of the
literature are. -/
theorem IsPrFusion.exists_abelian (h : IsPrFusion k A) :
    ∃ hA : Abelian A, hA.toPreadditive = ‹Preadditive A› :=
  h.2.1.exists_abelian

/-- Every morphism of a multifusion category in the presentable setting has a kernel. -/
theorem IsPrMultifusion.hasKernels (h : IsPrMultifusion k A) : HasKernels A := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h.1.hasEnoughCompactProjectives
  exact ⟨fun f => PrTensorLemmas.CompactGenerators.hasKernel (k := k) (G := G) ⟨hG, hclosure⟩ f⟩

/-- Schur's lemma for the unit object of a fusion category in the presentable setting: every
endomorphism of the unit object other than zero is invertible. -/
theorem IsPrFusion.isIso_of_ne_zero (h : IsPrFusion k A) {f : 𝟙_ A ⟶ 𝟙_ A}
    (hf : f ≠ 0) : IsIso f :=
  have := h.2.1.hasKernels
  have := h.2.2
  isIso_of_hom_simple hf

/-- Schur's lemma between simple objects of a multifusion category in the presentable setting:
every morphism between them other than zero is invertible. -/
theorem IsPrMultifusion.isIso_of_ne_zero (h : IsPrMultifusion k A) {X Y : A} [Simple X]
    [Simple Y] {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f :=
  have := h.hasKernels
  isIso_of_hom_simple hf

/-- Over an algebraically closed field, the endomorphisms of the unit object of a fusion
category in the presentable setting are the scalars: the map `k → End (𝟙_ A)`, `a ↦ a • 𝟙`,
is a bijection. -/
theorem IsPrFusion.bijective_algebraMap [IsAlgClosed k] (h : IsPrFusion k A) :
    Function.Bijective (algebraMap k (End (𝟙_ A))) := by
  have := h.2.1.hasKernels
  have := h.2.2
  have hfin : FiniteDimensional k (𝟙_ A ⟶ 𝟙_ A) := h.2.1.2.2.2
  have : Nontrivial (End (𝟙_ A)) := nontrivial_of_ne _ _ (id_nonzero (𝟙_ A))
  refine ⟨(algebraMap k (End (𝟙_ A))).injective, fun f => ?_⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩

variable (k A) in
/-- Over an algebraically closed field the fusion categories in the presentable setting are
the multifusion categories in the presentable setting in which the endomorphisms of the unit
object are the scalars, as in the fusion categories of the literature. -/
theorem isPrFusion_iff_of_isAlgClosed [IsAlgClosed k] :
    IsPrFusion k A ↔
      IsPrMultifusion k A ∧ Function.Bijective (algebraMap k (End (𝟙_ A))) :=
  ⟨fun h => ⟨h.2.1, h.bijective_algebraMap⟩,
    fun h => h.1.isPrFusion_of_bijective_algebraMap h.2⟩

/-- A fusion category in the presentable setting is locally presentable, and tensoring with
an object on either side preserves small colimits. -/
theorem IsPrFusion.isLocallyPresentable_and_preservesColimits (h : IsPrFusion k A) :
    IsLocallyPresentable.{u} A ∧
      (∀ x : A, PreservesColimitsOfSize.{u, u} (tensorLeft x)) ∧
      ∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x) :=
  ⟨h.1.locallyPresentable, h.1.preservesColimits_tensorLeft,
    h.1.preservesColimits_tensorRight⟩

/-- In a multifusion category in the presentable setting, two members of any infinite
sequence of simple objects are isomorphic. -/
theorem IsPrMultifusion.exists_ne_nonempty_iso (h : IsPrMultifusion k A) (S : ℕ → A)
    (hS : ∀ m, Simple (S m)) : ∃ m m', m ≠ m' ∧ Nonempty (S m ≅ S m') := by
  obtain ⟨n, T, -, hT⟩ := h.2.2.1
  choose i hi using fun m => hT (S m) (hS m)
  obtain ⟨m, m', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite i
  obtain ⟨e⟩ := hi m
  obtain ⟨e'⟩ := hi m'
  exact ⟨m, m', hne, ⟨e ≪≫ eqToIso (by rw [heq]) ≪≫ e'.symm⟩⟩

/-- In a fusion category in the presentable setting, two members of any infinite sequence of
simple objects are isomorphic. -/
theorem IsPrFusion.exists_ne_nonempty_iso (h : IsPrFusion k A) (S : ℕ → A)
    (hS : ∀ m, Simple (S m)) : ∃ m m', m ≠ m' ∧ Nonempty (S m ≅ S m') := by
  obtain ⟨n, T, -, hT⟩ := h.2.1.2.2.1
  choose i hi using fun m => hT (S m) (hS m)
  obtain ⟨m, m', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite i
  obtain ⟨e⟩ := hi m
  obtain ⟨e'⟩ := hi m'
  exact ⟨m, m', hne, ⟨e ≪≫ eqToIso (by rw [heq]) ≪≫ e'.symm⟩⟩

/-- The compact objects of a multifusion category in the presentable setting: an object is compact
exactly when it is compact projective, a direct sum of finitely many simple objects, an object with
a right dual, or an object with a left dual. In particular every compact object is projective, as
Remark 2.28 of the source says. -/
theorem IsPrMultifusion.isFinitelyPresentable_tfae (h : IsPrMultifusion k A) (X : A) :
    List.TFAE [IsFinitelyPresentable.{u} X, IsCompactProjective k X,
      TensorCat.IsSemisimpleObject X, Nonempty (HasRightDual X), Nonempty (HasLeftDual X)] :=
  Checks.PrFusion.isFinitelyPresentable_tfae h X

variable (k A) in
/-- Compact-rigid and cp-rigid agree under semisimplicity, as Remark 2.28 of the source says: in the
definition of a multifusion category in the presentable setting the duals may be asked for the
compact projective objects or for all compact objects. -/
theorem isPrMultifusion_iff_hasDual_of_isFinitelyPresentable [IsPrTensor k A]
    (h : HasEnoughCompactProjectives k A) :
    IsPrMultifusion k A ↔
      (∀ X : A, IsFinitelyPresentable.{u} X →
          Nonempty (HasRightDual X) ∧ Nonempty (HasLeftDual X)) ∧
        (∀ X : A, IsDirectSumOfSimples X) ∧
        (∃ (n : ℕ) (S : Fin n → A),
          (∀ i, Simple (S i)) ∧ ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
        Module.Finite k (End (𝟙_ A)) :=
  Checks.isPrMultifusion_iff_of_isFinitelyPresentable k A h

/-- The multifusion categories in the presentable setting are the ind-completions of the multifusion
categories of the finite setting, along monoidal functors. -/
theorem isPrMultifusion_iff_isIndCompletion (hA : IsPrTensor k A) :
    IsPrMultifusion k A ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ A) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsMultifusion k A₀ ∧ IsIndCompletion I :=
  Checks.PrFusion.isPrMultifusion_iff_isIndCompletion hA

/-- The fusion categories in the presentable setting are the ind-completions of the multifusion
categories of the finite setting with simple unit object, along monoidal functors: this is the
relation with the literature in Remark 2.28 of the source. -/
theorem isPrFusion_iff_isIndCompletion (hA : IsPrTensor k A) :
    IsPrFusion k A ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ A) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsMultifusion k A₀ ∧ Simple (𝟙_ A₀) ∧ IsIndCompletion I :=
  Checks.PrFusion.isPrFusion_iff_isIndCompletion hA

/-- Over an algebraically closed field the fusion categories in the presentable setting are the
ind-completions of the fusion categories of the finite setting, along monoidal functors. -/
theorem isPrFusion_iff_isIndCompletion_of_isAlgClosed [IsAlgClosed k] (hA : IsPrTensor k A) :
    IsPrFusion k A ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ A) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsFusion k A₀ ∧ IsIndCompletion I :=
  Checks.PrFusion.isPrFusion_iff_isIndCompletion_of_isAlgClosed hA

end Unit

section Vect

variable (k : Type u) [Field k]

/-- Every vector space, of any dimension, is a direct sum of simple objects: it is the
coproduct of copies of the ground field indexed by a basis. -/
theorem isDirectSumOfSimples_moduleCat (V : ModuleCat.{u} k) : IsDirectSumOfSimples V := by
  obtain ⟨ι, c, hc, rfl⟩ := PrTensorLemmas.nonempty_isColimit_cofan_basis k V
  exact ⟨ι, fun _ => ModuleCat.of k k, c, fun _ => PrTensorLemmas.simple_moduleCat_unit k, hc,
    ⟨Iso.refl _⟩⟩

/-- The simple objects of the category of vector spaces are the one-dimensional spaces. -/
theorem simple_moduleCat_iff (V : ModuleCat.{u} k) : Simple V ↔ Module.finrank k V = 1 :=
  ⟨fun _ => PrTensorLemmas.finrank_eq_one_of_simple k V, fun h => simple_of_finrank_eq_one h⟩

/-- Vector spaces form a multifusion category in the presentable setting. -/
theorem isPrMultifusion_moduleCat : IsPrMultifusion k (ModuleCat.{u} k) :=
  ⟨PrTensorLemmas.isCpRigid_moduleCat k, isDirectSumOfSimples_moduleCat k,
    ⟨1, fun _ => ModuleCat.of k k, fun _ => PrTensorLemmas.simple_moduleCat_unit k,
      fun X _ => ⟨0, PrTensorLemmas.nonempty_iso_unit_of_simple k X⟩⟩,
    PrTensorLemmas.finite_end_unit_moduleCat k⟩

/-- Vector spaces form a fusion category in the presentable setting: the unit object, the
ground field, is simple. -/
theorem isPrFusion_moduleCat : IsPrFusion k (ModuleCat.{u} k) :=
  (isPrFusion_iff_isPrMultifusion_and_simple k _).2
    ⟨isPrMultifusion_moduleCat k, PrTensorLemmas.simple_moduleCat_unit k⟩

/-- In the fusion category of vector spaces the endomorphisms of the unit object are the
scalars. -/
theorem bijective_algebraMap_end_unit_moduleCat :
    Function.Bijective (algebraMap k (End (𝟙_ (ModuleCat.{u} k)))) :=
  PrTensorLemmas.bijective_algebraMap_end_unit_moduleCat k

/-- Finite-dimensional vector spaces, a fusion category in the sense of the literature on
finite tensor categories, do not form a multifusion category in the presentable setting:
only their ind-completion does. -/
theorem not_isPrMultifusion_fgModuleCat : ¬ IsPrMultifusion k (FGModuleCat.{u} k) := fun h =>
  PrTensorLemmas.not_isLocallyPresentable_fgModuleCat k h.1.locallyPresentable

/-- Finite-dimensional vector spaces do not form a fusion category in the presentable
setting. -/
theorem not_isPrFusion_fgModuleCat : ¬ IsPrFusion k (FGModuleCat.{u} k) := fun h =>
  PrTensorLemmas.not_isLocallyPresentable_fgModuleCat k h.1.locallyPresentable

end Vect

section FieldExtension

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]

/-- Vector spaces over an extension field `K` of `k`, with the tensor product over `K`, form
a multifusion category over `k` exactly when `K` is finite-dimensional over `k`: they are
always cp-rigid and semisimple with one simple object, and the endomorphisms of the unit
object are `K`. -/
theorem isPrMultifusion_moduleCat_field_iff :
    IsPrMultifusion k (ModuleCat.{u} K) ↔ Module.Finite k K :=
  ⟨fun h => (PrTensorLemmas.finite_end_unit_iff k K).1 h.2.2.2, fun h =>
    ⟨PrTensorLemmas.isCpRigid_moduleCat_algebra k K, isDirectSumOfSimples_moduleCat K,
      ⟨1, fun _ => ModuleCat.of K K, fun _ => PrTensorLemmas.simple_moduleCat_unit K,
        fun X _ => ⟨0, PrTensorLemmas.nonempty_iso_unit_of_simple K X⟩⟩,
      (PrTensorLemmas.finite_end_unit_iff k K).2 h⟩⟩

/-- Vector spaces over the field of rational functions over `k` are cp-rigid and semisimple
with one simple object, the unit object, but they do not form a multifusion category over
`k`: the endomorphisms of the unit object are not finite-dimensional over `k`. -/
theorem not_isPrMultifusion_moduleCat_ratFunc :
    ¬ IsPrMultifusion k (ModuleCat.{u} (RatFunc k)) := fun h =>
  PrTensorLemmas.not_finite_ratFunc k ((isPrMultifusion_moduleCat_field_iff k (RatFunc k)).1 h)

/-- Vector spaces over an extension field `K` of `k`, with the tensor product over `K`, form
a fusion category over `k` in the presentable setting exactly when `K` is finite-dimensional
over `k`: the unit object `K` is simple, and its endomorphisms are `K`. -/
theorem isPrFusion_moduleCat_field_iff : IsPrFusion k (ModuleCat.{u} K) ↔ Module.Finite k K :=
  ⟨fun h => (isPrMultifusion_moduleCat_field_iff k K).1 h.2.1, fun h =>
    (isPrFusion_iff_isPrMultifusion_and_simple k _).2
      ⟨(isPrMultifusion_moduleCat_field_iff k K).2 h, PrTensorLemmas.simple_moduleCat_unit K⟩⟩

/-- Vector spaces over the field of rational functions over `k` form a cp-rigid tensor
category over `k` in which every object is a direct sum of simple objects, the unit object
is simple and every simple object is isomorphic to it, but they do not form a fusion
category over `k` in the presentable setting: the endomorphisms of the unit object are not
finite-dimensional over `k`. -/
theorem isCpRigid_moduleCat_ratFunc_and_not_isPrFusion :
    IsCpRigid k (ModuleCat.{u} (RatFunc k)) ∧
      (∀ V : ModuleCat.{u} (RatFunc k), IsDirectSumOfSimples V) ∧
      Simple (𝟙_ (ModuleCat.{u} (RatFunc k))) ∧
      (∀ V : ModuleCat.{u} (RatFunc k), Simple V →
        Nonempty (V ≅ 𝟙_ (ModuleCat.{u} (RatFunc k)))) ∧
      ¬ IsPrFusion k (ModuleCat.{u} (RatFunc k)) :=
  ⟨PrTensorLemmas.isCpRigid_moduleCat_algebra k (RatFunc k),
    isDirectSumOfSimples_moduleCat (RatFunc k),
    PrTensorLemmas.simple_moduleCat_unit (RatFunc k),
    fun V _ => PrTensorLemmas.nonempty_iso_unit_of_simple (RatFunc k) V,
    fun h => not_isPrMultifusion_moduleCat_ratFunc k h.2.1⟩

end FieldExtension

section CommAlgebra

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- Every module over a ring is a direct sum of simple objects exactly when the ring is
semisimple. -/
theorem forall_isDirectSumOfSimples_moduleCat_iff (S : Type u) [Ring S] :
    (∀ M : ModuleCat.{u} S, IsDirectSumOfSimples M) ↔ IsSemisimpleRing S :=
  ⟨fun h => PrTensorLemmas.isSemisimpleRing_of_exists_cofan_simple S (h (ModuleCat.of S S)),
    fun _ M => PrTensorLemmas.exists_cofan_simple_of_isSemisimpleRing S M⟩

/-- A ring, as a module over itself, is a direct sum of simple objects exactly when it is a
semisimple ring. -/
theorem isDirectSumOfSimples_moduleCat_self_iff (S : Type u) [Ring S] :
    IsDirectSumOfSimples (ModuleCat.of S S) ↔ IsSemisimpleRing S :=
  ⟨PrTensorLemmas.isSemisimpleRing_of_exists_cofan_simple S,
    fun _ => PrTensorLemmas.exists_cofan_simple_of_isSemisimpleRing S _⟩

/-- The product `k × k`, as a module over itself, is a direct sum of simple objects and is not
simple. -/
theorem isDirectSumOfSimples_prod_and_not_simple :
    IsDirectSumOfSimples (ModuleCat.of (k × k) (k × k)) ∧
      ¬ Simple (ModuleCat.of (k × k) (k × k)) :=
  ⟨(forall_isDirectSumOfSimples_moduleCat_iff (k × k)).2 inferInstance _, fun h =>
    PrTensorLemmas.not_isField_prod k ((PrTensorLemmas.simple_regular_iff_isField (k × k)).1 h)⟩

/-- The polynomial ring `k[X]`, as a module over itself, is not a direct sum of simple
objects. -/
theorem not_isDirectSumOfSimples_polynomial :
    ¬ IsDirectSumOfSimples (ModuleCat.of (Polynomial k) (Polynomial k)) := fun h => by
  have := PrTensorLemmas.isSemisimpleRing_of_exists_cofan_simple (Polynomial k) h
  exact Polynomial.not_isField k (IsArtinianRing.isField_of_isDomain (Polynomial k))

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, form a
multifusion category in the presentable setting exactly when `R` is a semisimple ring of
finite dimension over `k`. -/
theorem isPrMultifusion_moduleCat_algebra_iff :
    IsPrMultifusion k (ModuleCat.{u} R) ↔ IsSemisimpleRing R ∧ Module.Finite k R :=
  ⟨fun h => ⟨(forall_isDirectSumOfSimples_moduleCat_iff R).1 h.2.1,
      (PrTensorLemmas.finite_end_unit_iff k R).1 h.2.2.2⟩,
    fun h => ⟨PrTensorLemmas.isCpRigid_moduleCat_algebra k R,
      (forall_isDirectSumOfSimples_moduleCat_iff R).2 h.1,
      have := h.1
      PrTensorLemmas.exists_fin_simple_of_isSemisimpleRing R,
      (PrTensorLemmas.finite_end_unit_iff k R).2 h.2⟩⟩

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, form a
fusion category in the presentable setting exactly when `R` is a field of finite dimension
over `k`. -/
theorem isPrFusion_moduleCat_algebra_iff :
    IsPrFusion k (ModuleCat.{u} R) ↔ IsField R ∧ Module.Finite k R :=
  ⟨fun h => ⟨(PrTensorLemmas.simple_regular_iff_isField R).1 h.2.2,
      ((isPrMultifusion_moduleCat_algebra_iff k R).1 h.2.1).2⟩, fun h =>
    have hs : IsSemisimpleRing R := by
      let _ := h.1.toField
      infer_instance
    (isPrFusion_iff_isPrMultifusion_and_simple k _).2
      ⟨(isPrMultifusion_moduleCat_algebra_iff k R).2 ⟨hs, h.2⟩,
        (PrTensorLemmas.simple_regular_iff_isField R).2 h.1⟩⟩

/-- Modules over a commutative `k`-algebra `R` form a fusion category in the presentable
setting in which the endomorphisms of the unit object are the scalars exactly when `R` is
`k`. -/
theorem isPrFusion_moduleCat_algebra_and_bijective_iff :
    IsPrFusion k (ModuleCat.{u} R) ∧
        Function.Bijective (algebraMap k (End (𝟙_ (ModuleCat.{u} R)))) ↔
      Function.Bijective (algebraMap k R) :=
  ⟨fun h => (PrTensorLemmas.bijective_algebraMap_end_unit_iff k R).1 h.2, fun h =>
    ⟨(isPrFusion_moduleCat_algebra_iff k R).2
        ⟨MulEquiv.isField (Field.toIsField k)
            (RingEquiv.ofBijective (algebraMap k R) h).symm.toMulEquiv,
          Module.Finite.of_surjective (Algebra.linearMap k R) h.2⟩,
      (PrTensorLemmas.bijective_algebraMap_end_unit_iff k R).2 h⟩⟩

/-- Modules over the product `k × k` form a multifusion category in the presentable setting
over `k`. -/
theorem isPrMultifusion_moduleCat_prod : IsPrMultifusion k (ModuleCat.{u} (k × k)) :=
  (isPrMultifusion_moduleCat_algebra_iff k (k × k)).2 ⟨inferInstance, inferInstance⟩

/-- The unit object of the category of modules over `k × k` is not simple: it is the direct
sum of the two factors. -/
theorem not_simple_unit_moduleCat_prod : ¬ Simple (𝟙_ (ModuleCat.{u} (k × k))) := fun h =>
  PrTensorLemmas.not_isField_prod k ((PrTensorLemmas.simple_regular_iff_isField (k × k)).1 h)

/-- Modules over `k × k` form a multifusion category that is not a fusion category: the unit
object is not simple. -/
theorem not_isPrFusion_moduleCat_prod : ¬ IsPrFusion k (ModuleCat.{u} (k × k)) := fun h =>
  PrTensorLemmas.not_isField_prod k ((isPrFusion_moduleCat_algebra_iff k (k × k)).1 h).1

/-- Modules over the dual numbers `k[ε]` form a cp-rigid tensor category over `k`. -/
theorem isCpRigid_moduleCat_dualNumber : IsCpRigid k (ModuleCat.{u} (DualNumber k)) :=
  PrTensorLemmas.isCpRigid_moduleCat_algebra k (DualNumber k)

/-- The dual numbers, as a module over themselves, are not a direct sum of simple objects. -/
theorem not_isDirectSumOfSimples_dualNumber :
    ¬ IsDirectSumOfSimples (ModuleCat.of (DualNumber k) (DualNumber k)) := fun h =>
  PrTensorLemmas.not_isSemisimpleRing_dualNumber k
    (PrTensorLemmas.isSemisimpleRing_of_exists_cofan_simple (DualNumber k) h)

/-- Modules over the dual numbers are cp-rigid with one simple object and finite-dimensional
endomorphisms of the unit object, but they do not form a multifusion category: they are not
semisimple. -/
theorem not_isPrMultifusion_moduleCat_dualNumber :
    ¬ IsPrMultifusion k (ModuleCat.{u} (DualNumber k)) := fun h =>
  PrTensorLemmas.not_isSemisimpleRing_dualNumber k
    ((isPrMultifusion_moduleCat_algebra_iff k (DualNumber k)).1 h).1

/-- Modules over the dual numbers do not form a fusion category in the presentable setting,
although they are cp-rigid with one simple object: they are not semisimple. -/
theorem not_isPrFusion_moduleCat_dualNumber :
    ¬ IsPrFusion k (ModuleCat.{u} (DualNumber k)) := fun h =>
  not_isPrMultifusion_moduleCat_dualNumber k h.2.1

end CommAlgebra

section Complex

/-- Complex vector spaces, with the tensor product over the complex numbers, form a fusion
category in the presentable setting over the real numbers, and a multifusion category; the
endomorphisms of their unit object, the complex numbers, are not the real scalars. So a
fusion category in the presentable setting over a field that is not algebraically closed
need not be one of the literature, where the endomorphisms of the unit object are the
scalars. -/
theorem isPrFusion_moduleCat_complex_and_not_bijective_algebraMap :
    IsPrFusion ℝ (ModuleCat.{0} ℂ) ∧ IsPrMultifusion ℝ (ModuleCat.{0} ℂ) ∧
      ¬ Function.Bijective (algebraMap ℝ (End (𝟙_ (ModuleCat.{0} ℂ)))) :=
  ⟨(isPrFusion_moduleCat_field_iff ℝ ℂ).2 inferInstance,
    (isPrMultifusion_moduleCat_field_iff ℝ ℂ).2 inferInstance,
    fun h => by
      obtain ⟨x, hx⟩ := ((PrTensorLemmas.bijective_algebraMap_end_unit_iff ℝ ℂ).1 h).2 Complex.I
      simpa using congrArg Complex.im hx⟩

end Complex

section TensorSquare

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]

open TensorProduct in
/-- For a proper extension field `K` of `k` of finite degree, the vector spaces over `K` form
a fusion category over `k` in the presentable setting, and the modules over `K ⊗[k] K` do
not: the ring `K ⊗[k] K` is not a field, so their unit object is not simple. -/
theorem isPrFusion_moduleCat_field_and_not_isPrFusion_moduleCat_tensorProduct
    [Module.Finite k K] (h : ¬ Function.Surjective (algebraMap k K)) :
    IsPrFusion k (ModuleCat.{u} K) ∧ ¬ IsPrFusion k (ModuleCat.{u} (K ⊗[k] K)) :=
  ⟨(isPrFusion_moduleCat_field_iff k K).2 inferInstance, fun hf =>
    PrTensorLemmas.not_isField_tensorProduct_self k K h
      ((isPrFusion_moduleCat_algebra_iff k (K ⊗[k] K)).1 hf).1⟩

open TensorProduct in
/-- The modules over `ℂ ⊗[ℝ] ℂ` do not form a fusion category in the presentable setting
over the real numbers, although the complex vector spaces do. -/
theorem not_isPrFusion_moduleCat_complex_tensorProduct_complex :
    ¬ IsPrFusion ℝ (ModuleCat.{0} (ℂ ⊗[ℝ] ℂ)) :=
  (isPrFusion_moduleCat_field_and_not_isPrFusion_moduleCat_tensorProduct ℝ ℂ (fun h => by
    obtain ⟨x, hx⟩ := h Complex.I
    simpa using congrArg Complex.im hx)).2

end TensorSquare

section Sign

variable (k : Type u) [Field k]

/-- The two lines of the group `ℤˣ = {1, -1}`: the ground field, on which `-1` acts by the
identity (the trivial representation) or by `-1` (the sign representation). -/
theorem signLine_V_and_ρ_neg_one (b : Bool) :
    (PrTensorLemmas.signLine k b).V = ModuleCat.of k k ∧
      (PrTensorLemmas.signLine k b).ρ (-1) =
        if b then 𝟙 (PrTensorLemmas.signLine k b).V else -𝟙 (PrTensorLemmas.signLine k b).V :=
  ⟨PrTensorLemmas.signLine_V k b, PrTensorLemmas.signLine_ρ_neg_one k b⟩

/-- The tensor product of two lines of `ℤˣ` is the trivial line when they are equal and the
sign line otherwise: the tensor square of the sign representation is the trivial
representation. -/
theorem nonempty_iso_signLine_tensor_signLine (b b' : Bool) :
    Nonempty (PrTensorLemmas.signLine k b ⊗ PrTensorLemmas.signLine k b' ≅
      PrTensorLemmas.signLine k (b == b')) :=
  PrTensorLemmas.nonempty_iso_signLine_tensor_signLine k b b'

variable [NeZero (2 : k)]

/-- When `2 ≠ 0` in `k`, the representations of the group `ℤˣ = {1, -1}` on vector spaces over
`k` form a cp-rigid tensor category. -/
theorem isCpRigid_action_units_int : IsCpRigid k (Action (ModuleCat.{u} k) ℤˣ) where
  locallyPresentable := PrTensorLemmas.isLocallyPresentable_action_units_int k
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := PrTensorLemmas.preservesColimits_tensorLeft_action k ℤˣ
  preservesColimits_tensorRight := PrTensorLemmas.preservesColimits_tensorRight_action k ℤˣ
  hasEnoughCompactProjectives := PrTensorLemmas.hasEnoughCompactProjectives_action_units_int k
  hasRightDual_of_isCompactProjective :=
    PrTensorLemmas.nonempty_hasRightDual_of_isCompactProjective_action_units_int k
  hasLeftDual_of_isCompactProjective :=
    PrTensorLemmas.nonempty_hasLeftDual_of_isCompactProjective_action_units_int k

/-- When `2 ≠ 0` in `k`, the representations of the group `ℤˣ = {1, -1}` on vector spaces over
`k` form a multifusion category in the presentable setting. -/
theorem isPrMultifusion_action_units_int :
    IsPrMultifusion k (Action (ModuleCat.{u} k) ℤˣ) := by
  refine ⟨isCpRigid_action_units_int k, fun Y => ?_,
    ⟨2, fun i => PrTensorLemmas.signLine k (i = 0),
      fun i => PrTensorLemmas.simple_signLine k _, fun X hX => ?_⟩,
    Module.Finite.of_surjective (Algebra.linearMap k _)
      (PrTensorLemmas.bijective_algebraMap_end_unit_action k ℤˣ).2⟩
  · obtain ⟨ι, b, c, hc, rfl⟩ := PrTensorLemmas.nonempty_isColimit_cofan_signLine k Y
    exact ⟨ι, _, c, fun x => PrTensorLemmas.simple_signLine k _, hc, ⟨Iso.refl _⟩⟩
  · obtain ⟨b, hb⟩ := PrTensorLemmas.exists_iso_signLine_of_simple k X
    cases b
    · exact ⟨1, by simpa using hb⟩
    · exact ⟨0, by simpa using hb⟩

/-- When `2 ≠ 0` in `k`, the representations of the group `ℤˣ = {1, -1}` on vector spaces over
`k` form a fusion category in the presentable setting: the unit object, the trivial
representation, is simple. -/
theorem isPrFusion_action_units_int : IsPrFusion k (Action (ModuleCat.{u} k) ℤˣ) :=
  (isPrMultifusion_action_units_int k).isPrFusion_of_bijective_algebraMap
    (PrTensorLemmas.bijective_algebraMap_end_unit_action k ℤˣ)

/-- The fusion category of representations of `ℤˣ` has two simple objects that are not
isomorphic, the trivial and the sign representation, and every simple object is isomorphic to
one of them. -/
theorem simple_signLine_and_isEmpty_iso :
    Simple (PrTensorLemmas.signLine k true) ∧ Simple (PrTensorLemmas.signLine k false) ∧
      IsEmpty (PrTensorLemmas.signLine k true ≅ PrTensorLemmas.signLine k false) ∧
      ∀ X : Action (ModuleCat.{u} k) ℤˣ, Simple X →
        Nonempty (X ≅ PrTensorLemmas.signLine k true) ∨
          Nonempty (X ≅ PrTensorLemmas.signLine k false) :=
  ⟨PrTensorLemmas.simple_signLine k true, PrTensorLemmas.simple_signLine k false,
    PrTensorLemmas.isEmpty_iso_signLine k, fun X hX => by
      obtain ⟨b, hb⟩ := PrTensorLemmas.exists_iso_signLine_of_simple k X
      cases b
      · exact Or.inr hb
      · exact Or.inl hb⟩

end Sign

section Idempotent

variable (k : Type u) [Field k]

/-- Vector spaces with an idempotent endomorphism, that is the representations on vector
spaces of the two-element monoid `WithZero Unit`, whose elements are `1` and the idempotent
`0`, satisfy every condition on a fusion category in the presentable setting apart from the
duals: they form a tensor category in the presentable setting with enough compact projectives,
every object is a direct sum of simple objects, a list of two simple objects contains an
isomorphic copy of each simple object, the unit object is simple and its endomorphisms are the
scalars. -/
theorem action_withZero_unit_isPrTensor_and_semisimple :
    IsPrTensor k (Action (ModuleCat.{u} k) (WithZero Unit)) ∧
      HasEnoughCompactProjectives k (Action (ModuleCat.{u} k) (WithZero Unit)) ∧
      (∀ X : Action (ModuleCat.{u} k) (WithZero Unit), IsDirectSumOfSimples X) ∧
      (∃ S : Fin 2 → Action (ModuleCat.{u} k) (WithZero Unit), (∀ i, Simple (S i)) ∧
        ∀ X : Action (ModuleCat.{u} k) (WithZero Unit), Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
      Simple (𝟙_ (Action (ModuleCat.{u} k) (WithZero Unit))) ∧
      Function.Bijective
        (algebraMap k (End (𝟙_ (Action (ModuleCat.{u} k) (WithZero Unit))))) := by
  have : Simple (𝟙_ (Action (ModuleCat.{u} k) (WithZero Unit))).V :=
    PrTensorLemmas.simple_moduleCat_unit k
  exact ⟨⟨PrTensorLemmas.isLocallyPresentable_action_withZero_unit k, inferInstance,
    inferInstance, PrTensorLemmas.preservesColimits_tensorLeft_action_withZero_unit k,
    PrTensorLemmas.preservesColimits_tensorRight_action_withZero_unit k⟩,
    PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit k,
    PrTensorLemmas.exists_cofan_simple_action_withZero_unit k,
    PrTensorLemmas.exists_fin_two_simple_action_withZero_unit k,
    PrTensorLemmas.simple_action_of_simple k (WithZero Unit) _,
    PrTensorLemmas.bijective_algebraMap_end_unit_action k (WithZero Unit)⟩

/-- The two lines of the monoid `WithZero Unit`, on which the idempotent acts by the identity
and by zero, are simple and not isomorphic; the line on which the idempotent acts by zero is a
compact projective object, and it has neither a right dual nor a left dual. -/
theorem simple_lineRep_and_isEmpty_hasDual :
    Simple (PrTensorLemmas.lineRep k true) ∧ Simple (PrTensorLemmas.lineRep k false) ∧
      IsEmpty (PrTensorLemmas.lineRep k true ≅ PrTensorLemmas.lineRep k false) ∧
      IsCompactProjective k (PrTensorLemmas.lineRep k false) ∧
      IsEmpty (HasRightDual (PrTensorLemmas.lineRep k false)) ∧
      IsEmpty (HasLeftDual (PrTensorLemmas.lineRep k false)) := by
  have hs := PrTensorLemmas.simple_lineRep k false
  have h0 : (PrTensorLemmas.lineRep k false).ρ 0 = 0 := PrTensorLemmas.lineRep_ρ_zero false
  exact ⟨PrTensorLemmas.simple_lineRep k true, hs, PrTensorLemmas.isEmpty_iso_lineRep k,
    PrTensorLemmas.isCompactProjective_lineRep k false,
    ⟨fun _ => Simple.not_isZero _
      (PrTensorLemmas.isZero_of_hasRightDual_of_ρ_zero_eq_zero k _ h0)⟩,
    ⟨fun _ => Simple.not_isZero _
      (PrTensorLemmas.isZero_of_hasLeftDual_of_ρ_zero_eq_zero k _ h0)⟩⟩

/-- Vector spaces with an idempotent endomorphism do not form a multifusion category in the
presentable setting, although they satisfy every other condition: the line on which the
idempotent acts by zero is a simple compact projective object, and it has no dual. -/
theorem not_isPrMultifusion_action_withZero_unit :
    ¬ IsPrMultifusion k (Action (ModuleCat.{u} k) (WithZero Unit)) := fun h => by
  obtain ⟨-, -, -, hX, hR, -⟩ := simple_lineRep_and_isEmpty_hasDual k
  obtain ⟨d⟩ := h.1.hasRightDual_of_isCompactProjective _ hX
  exact hR.false d

/-- Vector spaces with an idempotent endomorphism do not form a fusion category in the
presentable setting, although they satisfy every other condition: they are not cp-rigid. -/
theorem not_isPrFusion_action_withZero_unit :
    ¬ IsPrFusion k (Action (ModuleCat.{u} k) (WithZero Unit)) := fun h =>
  not_isPrMultifusion_action_withZero_unit k h.2.1

end Idempotent

section Graded

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

variable (k : Type u) [Field k]

/-- The vector spaces with the ground field in one degree and zero in the others are simple
objects of the category of vector spaces graded by the integers, and two of them in different
degrees are not isomorphic. -/
theorem simple_gradedLine_and_eq_of_iso (m n : ℤ) :
    Simple (PrTensorLemmas.gradedLine k m) ∧
      (Nonempty (PrTensorLemmas.gradedLine k m ≅ PrTensorLemmas.gradedLine k n) → m = n) :=
  ⟨PrTensorLemmas.simple_gradedLine k m, fun ⟨e⟩ => PrTensorLemmas.eq_of_iso_gradedLine k e⟩

/-- Vector spaces graded by the integers, with the tensor product
`(X ⊗ Y)ₙ = ⨁_{i + j = n} Xᵢ ⊗ Yⱼ`, do not form a multifusion category in the presentable
setting: they have infinitely many simple objects up to isomorphism. -/
theorem not_isPrMultifusion_gradedObject_int :
    ¬ IsPrMultifusion k (GradedObject ℤ (ModuleCat.{u} k)) := fun h =>
  PrTensorLemmas.not_exists_fin_simple_gradedObject_int k h.2.2.1

/-- Vector spaces graded by the integers do not form a fusion category in the presentable
setting: they have infinitely many simple objects up to isomorphism. -/
theorem not_isPrFusion_gradedObject_int :
    ¬ IsPrFusion k (GradedObject ℤ (ModuleCat.{u} k)) := fun h =>
  not_isPrMultifusion_gradedObject_int k h.2.1

end Graded

section Int

/-- The group of integers is not a direct sum of simple abelian groups. -/
theorem not_isDirectSumOfSimples_int :
    ¬ IsDirectSumOfSimples (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ) :=
  PrTensorLemmas.not_exists_cofan_simple_int

end Int

section FiniteSetting

variable (k : Type u) [Field k]

/-- The category of all vector spaces is not locally finite: the morphisms from the ground field
to a space of infinite dimension form a space of infinite dimension. -/
theorem not_isLocallyFinite_moduleCat : ¬ TensorCat.IsLocallyFinite k (ModuleCat.{u} k) :=
  fun h =>
    have := h.finite_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
    PrTensorLemmas.not_finite_finsupp_nat k
      (Module.Finite.equiv
        ((ModuleCat.homLinearEquiv (M := ModuleCat.of k k) (N := ModuleCat.of k (ℕ →₀ k))
          (S := k)).trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k))))

/-- Link with `TensorCat.IsFusion`, the fusion categories of the finite setting.  The
finite-dimensional vector spaces form a fusion category of the finite setting and not of the
presentable setting; all vector spaces, their ind-completion, form a fusion category of the
presentable setting and not of the finite setting. -/
theorem isFusion_fgModuleCat_and_isPrFusion_moduleCat :
    (TensorCat.IsFusion k (FGModuleCat.{u} k) ∧ ¬ IsPrFusion k (FGModuleCat.{u} k)) ∧
      (IsPrFusion k (ModuleCat.{u} k) ∧ ¬ TensorCat.IsFusion k (ModuleCat.{u} k)) ∧
      IsIndCompletion (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
  ⟨⟨TensorCat.fgModuleCat_isFusion, not_isPrFusion_fgModuleCat k⟩,
    ⟨isPrFusion_moduleCat k, fun h => not_isLocallyFinite_moduleCat k h.toIsLocallyFinite⟩,
    isIndCompletion_forget₂_fgModuleCat k⟩

/-- Link with `TensorCat.IsMultifusion`, the multifusion categories of the finite setting: the
same for multifusion categories. -/
theorem isMultifusion_fgModuleCat_and_isPrMultifusion_moduleCat :
    (TensorCat.IsMultifusion k (FGModuleCat.{u} k) ∧ ¬ IsPrMultifusion k (FGModuleCat.{u} k)) ∧
      (IsPrMultifusion k (ModuleCat.{u} k) ∧ ¬ TensorCat.IsMultifusion k (ModuleCat.{u} k)) ∧
      IsIndCompletion (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
  ⟨⟨TensorCat.fgModuleCat_isMultifusion, not_isPrMultifusion_fgModuleCat k⟩,
    ⟨isPrMultifusion_moduleCat k, fun h => not_isLocallyFinite_moduleCat k h.toIsLocallyFinite⟩,
    isIndCompletion_forget₂_fgModuleCat k⟩

end FiniteSetting

end PrTensor
