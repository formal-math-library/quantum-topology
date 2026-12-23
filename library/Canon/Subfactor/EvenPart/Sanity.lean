import Canon.Subfactor.EvenPart
import Canon.Lemmas.Subfactor.EvenPartPowers
import Canon.Lemmas.Subfactor.EvenPartSemisimple
import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Lemmas.Subfactor.IndexTwoBasicConstruction
import Canon.Lemmas.Subfactor.TwistedCentral
import Canon.Lemmas.Subfactor.TensorPowerIterate
import Canon.Lemmas.Subfactor.BimoduleLeftFinite
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Witnesses.AlgebraicData
import Canon.Subfactor.Witnesses.SchurSemisimple
import Canon.Lemmas.Subfactor.PowerClass
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.PrincipalGraph.Sanity
import Canon.VonNeumann.Hyperfinite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Tests for the even part of a subfactor

The even part of a subfactor `N ≤ M` of finite index is the category `Subfactor.EvenBimod` of the
even bimodules of `N` seen as a subalgebra of the algebra `M`. The first tests are about that
category for any subalgebra `N` of an algebra `M`, which is called here the even part of the
inclusion; the last sections are about subfactors.

The bimodules of the even part of a subalgebra `N` of `M` are closed under the operations that
generate them, they form the smallest such class, and they are the direct summands of the finite
direct sums of tensor powers of `M` over `N`. When these tensor powers are semisimple, the
bimodules of the even part are the sub-bimodules of their finite direct sums: they are then
semisimple, and the simple ones are the simple bimodules contained in a tensor power. The two
actions of `N` agree on all of them exactly when `N` is central in `M`; they are
finite-dimensional when `M` is; and for the inclusion of the ground field in a finite-dimensional
algebra they are the finite-dimensional vector spaces. For the inclusion of `ℚ × ℚ` in itself the
direct summand `ℚ × 0` of the unit object lies in the even part. When `M` is finitely generated
as a left module over `N`, so is every bimodule of the even part, and the direct sum of
infinitely many copies of `N` is not one of them.

When `N` is a simple ring and `M` is spanned over `N` by finitely many elements that normalise
it, as in a crossed product, every object of the even part is semisimple and the simple ones are
copies of `N` with the right action twisted by an automorphism. For a crossed product by the
group with two elements there are two simple objects, the unit object and an object whose tensor
square is the unit object. The other even part of such a crossed product, the even part of `M`
in its basic construction, the algebra of the endomorphisms of `M` that commute with the right
multiplications by `N`, has the same fusion rules when `2` is invertible. For a crossed product
by a finite group there are as many simple objects as the group has elements: copies of `N` with
the right action twisted by the elements of the group, pairwise different, which multiply like
the elements of the group, so that each has an inverse, the object of the inverse element.

The tensor powers `M_k = M ⊗_N ⋯ ⊗_N M` whose irreducible sub-bimodules are the vertices of the
principal graph are bimodules of the even part, and so are their sub-bimodules when they are
semisimple. Then the simple objects of the even part are the `N`-`N` vertices of the principal
graph, each up to isomorphism exactly once, and finite depth gives finitely many simple objects.
For an inclusion with a twist by an automorphism of the simple ring `N` no power of which is
inner, no finite list of objects of the even part contains every simple object up to isomorphism.

For a subfactor `N ≤ M` of finite index, the unit object of the even part is `N`, its morphisms
are the maps of bimodules over `N`, the bimodule `M` and its tensor powers over `N` are objects,
and the objects are the direct summands of the finite direct sums of these tensor powers. The
tensor powers are semisimple bimodules, whatever the depth, so the even part is a semisimple
tensor category: every object is a semisimple bimodule and a direct sum of finitely many simple
objects, the objects are the bimodules that embed in a finite direct sum of tensor powers, the
simple objects are the simple bimodules contained in a tensor power, the spaces of maps are
finite dimensional, the endomorphisms of the unit object are the scalars, and every object has
duals, the object `M` being its own dual. A principal graph exists, and the simple objects are
its `N`-`N` vertices; the endomorphisms of a simple object are the scalars; the even part is a
fusion category when the subfactor has finite depth, and when it is a fusion category the
principal graph has finitely many `N`-`N` vertices. Because the index is finite, every object is
finitely generated as a left module over `N`, and the direct sum of infinitely many copies of `N`
is not an object. For the trivial subfactor `M ≤ M` the unit object is the only simple object,
and the even part is a fusion category. For the fixed points of an automorphism of order two of
the von Neumann algebra of a group, a subfactor of index two, the even part has the fusion rules
of the group with two elements; a hyperfinite subfactor of index two and of finite depth is an
instance, and its even part is a fusion category. A subfactor of index four made from an
automorphism of a factor no power of which is inner has an even part with infinitely many simple
objects up to isomorphism: a semisimple tensor category that is not a fusion category. A
subfactor of index six, a crossed product by the symmetric group on three letters, has an even
part with six simple objects, which multiply like the permutations, each with an inverse.
-/

namespace Subfactor

namespace EvenPartSanity

universe w u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

/-- A bimodule over `N` lies in the even part of the inclusion of `N` in `M` when it is the
bimodule of one of the objects of the even part. -/
def InEvenBimod {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)
    (X : BimodCatB k N) : Prop :=
  ∃ Y : EvenBimod N, Y.obj = X

section

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-! ### The category -/

/-- The unit object of the even part is the subalgebra `N`, as the regular bimodule. -/
theorem evenBimod_unit_obj : (𝟙_ (EvenBimod N)).obj = regularBimod k N := rfl

/-- The tensor product of the even part is the tensor product of bimodules over `N`. -/
theorem evenBimod_tensor_obj (X Y : EvenBimod N) :
    (X ⊗ Y).obj = bimodTensor (A := N) (B := N) (C := N) X.obj Y.obj := rfl

/-- The morphisms of the even part are all the bimodule maps. -/
theorem evenBimod_hom_bijective (X Y : EvenBimod N) :
    Function.Bijective (fun f : X ⟶ Y => f.hom) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- Identities and composition of the even part are those of maps of bimodules. -/
theorem evenBimod_comp_hom {X Y Z : EvenBimod N} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj ∧ (f ≫ g).hom = f.hom ≫ g.hom :=
  ⟨rfl, rfl⟩

/-- Sums and scalar multiples of morphisms of the even part are those of maps of bimodules. -/
theorem evenBimod_add_smul_hom {X Y : EvenBimod N} (f g : X ⟶ Y) (c : k) :
    (f + g).hom = f.hom + g.hom ∧ (c • f).hom = c • f.hom :=
  ⟨rfl, rfl⟩

/-- The tensor product of morphisms and the associativity and unit isomorphisms of the even part
are those of bimodules over `N`. -/
theorem evenBimod_monoidal_hom {X X' Y Y' : EvenBimod N} (Z : EvenBimod N) (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom ∧ (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom ∧
      (λ_ X).hom.hom = (λ_ X.obj).hom ∧ (ρ_ X).hom.hom = (ρ_ X.obj).hom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The bimodules of the even part are those that lie in every class of bimodules which
contains `M` and is closed under the three operations. -/
theorem inEvenBimod_iff (X : BimodCatB k N) : InEvenBimod N X ↔ IsEvenBimodule N X :=
  ⟨fun ⟨Y, h⟩ => h ▸ Y.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩

/-! ### The operations that generate the even part -/

/-- The bimodule `M` lies in the even part. -/
theorem inEvenBimod_inclusionBimodule : InEvenBimod N (inclusionBimodule N) :=
  (inEvenBimod_iff N _).2 fun _ _ _ _ h => h

/-- The bimodules of the even part form the smallest class that contains `M` and is closed
under the three operations: tensor products with the unit, finite products, retracts. -/
theorem inEvenBimod_le (P : ObjectProperty (BimodCatB k N)) [P.IsMonoidal]
    [P.IsClosedUnderFiniteProducts] [P.IsStableUnderRetracts]
    (h : P (inclusionBimodule N)) {X : BimodCatB k N} (hX : InEvenBimod N X) : P X :=
  (inEvenBimod_iff N X).1 hX P inferInstance inferInstance inferInstance h

/-- The subalgebra `N`, as the regular bimodule over itself, lies in the even part. -/
theorem inEvenBimod_regularBimod : InEvenBimod N (regularBimod k N) :=
  ⟨𝟙_ (EvenBimod N), rfl⟩

/-- The tensor product over `N` of two bimodules of the even part lies in the even part. -/
theorem inEvenBimod_bimodTensor {X Y : BimodCatB k N} (hX : InEvenBimod N X)
    (hY : InEvenBimod N Y) : InEvenBimod N (bimodTensor (A := N) (B := N) (C := N) X Y) := by
  obtain ⟨X, rfl⟩ := hX
  obtain ⟨Y, rfl⟩ := hY
  exact ⟨X ⊗ Y, rfl⟩

/-- A direct summand of a bimodule of the even part lies in the even part. -/
theorem inEvenBimod_of_retract {X Y : BimodCatB k N} (r : Retract X Y)
    (hY : InEvenBimod N Y) : InEvenBimod N X :=
  (inEvenBimod_iff N X).2 fun P h₁ h₂ h₃ h =>
    h₃.of_retract r ((inEvenBimod_iff N Y).1 hY P h₁ h₂ h₃ h)

/-- A sub-bimodule of a semisimple bimodule of the even part lies in the even part. -/
theorem inEvenBimod_of_mono {X Y : BimodCatB k N} (f : X ⟶ Y) [Mono f]
    (hss : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) Y.toModuleCat) (hY : InEvenBimod N Y) :
    InEvenBimod N X := by
  have hs : IsSplitMono f := @isSplitMono_of_isSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) _ _ _ hss f ‹Mono f›
  exact inEvenBimod_of_retract N ⟨f, retraction f, IsSplitMono.id f⟩ hY

/-- A quotient of a semisimple bimodule of the even part lies in the even part. -/
theorem inEvenBimod_of_epi {X Y : BimodCatB k N} (f : X ⟶ Y) [Epi f]
    (hss : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) X.toModuleCat) (hX : InEvenBimod N X) :
    InEvenBimod N Y := by
  let f' : X.toModuleCat ⟶ Y.toModuleCat := f
  have hf : Function.Surjective f'.hom := (ModuleCat.epi_iff_surjective f').1 ‹Epi f›
  obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property f'.hom hf LinearMap.id
  let i : Y ⟶ X := ModuleCat.ofHom (X := Y.toModuleCat) (Y := X.toModuleCat) g
  exact inEvenBimod_of_retract N ⟨i, f, ModuleCat.hom_ext hg⟩ hX

/-- A bimodule isomorphic to a bimodule of the even part lies in the even part. -/
theorem inEvenBimod_of_iso {X Y : BimodCatB k N} (e : X ≅ Y) (hX : InEvenBimod N X) :
    InEvenBimod N Y :=
  inEvenBimod_of_retract N (Retract.ofIso e.symm) hX

/-- The class of even bimodules is closed under direct summands. -/
theorem isEvenBimodule_isStableUnderRetracts : (IsEvenBimodule N).IsStableUnderRetracts where
  of_retract r hY :=
    (inEvenBimod_iff N _).1 (inEvenBimod_of_retract N r ((inEvenBimod_iff N _).2 hY))

/-- The class of even bimodules is closed under finite direct sums. -/
theorem isEvenBimodule_isClosedUnderFiniteProducts :
    (IsEvenBimodule N).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩ P h₁ h₂ h₃ h
        have : P.IsClosedUnderLimitsOfShape (Discrete J) := h₂.isClosedUnderLimitsOfShape J
        exact P.prop_of_isLimit p.isLimit (fun j => p.prop_diag_obj j P h₁ h₂ h₃ h) }

/-- The direct sum of two bimodules of the even part lies in the even part. -/
theorem inEvenBimod_biprod {X Y : BimodCatB k N} (hX : InEvenBimod N X)
    (hY : InEvenBimod N Y) : InEvenBimod N (X ⊞ Y) := by
  have := isEvenBimodule_isClosedUnderFiniteProducts N
  exact (inEvenBimod_iff N _).2 ((IsEvenBimodule N).prop_of_isLimit_binaryFan
    (BinaryBiproduct.isLimit X Y) ((inEvenBimod_iff N X).1 hX) ((inEvenBimod_iff N Y).1 hY))

/-- The zero bimodule lies in the even part. -/
theorem inEvenBimod_of_isZero {X : BimodCatB k N} (hX : IsZero X) : InEvenBimod N X :=
  inEvenBimod_of_retract N (hX.retract _) (inEvenBimod_inclusionBimodule N)

/-- Every tensor power of `M` over `N` lies in the even part. -/
theorem inEvenBimod_pow (a : ℕ) :
    InEvenBimod N
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))) := by
  induction a with
  | zero => exact inEvenBimod_regularBimod N
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact inEvenBimod_bimodTensor N (inEvenBimod_inclusionBimodule N) ih

/-! ### The direct summands of the direct sums of tensor powers -/

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The bimodules of the even part are the direct summands of the finite direct sums of tensor
powers of `M` over `N`: a bimodule lies in the even part exactly when it is a retract of a direct
sum, over a finite index type, of tensor powers `M ⊗ (M ⊗ ⋯ (M ⊗ N))`. -/
theorem inEvenBimod_iff_retract (X : BimodCatB k N) :
    InEvenBimod N X ↔ ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ),
      Nonempty (Retract X (⨁ fun i =>
        (fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a i] (𝟙_ (BimodCatB k N)))) := by
  have := summandOfPowers_isMonoidal (inclusionBimodule N)
  have := summandOfPowers_isClosedUnderFiniteProducts (inclusionBimodule N)
  have := summandOfPowers_isStableUnderRetracts (inclusionBimodule N)
  have := isEvenBimodule_isClosedUnderFiniteProducts N
  have := isEvenBimodule_isStableUnderRetracts N
  exact ⟨fun hX => inEvenBimod_le N (SummandOfPowers (inclusionBimodule N))
      (summandOfPowers_self _) hX,
    fun hX => (inEvenBimod_iff N X).2 (summandOfPowers_le (inclusionBimodule N) (IsEvenBimodule N)
      ((inEvenBimod_iff N _).1 (inEvenBimod_inclusionBimodule N)) X hX)⟩

/-! ### Finite generation on the left -/

/-- If finitely many elements generate `M` as a left module over `N`, then every bimodule of the
even part is finitely generated as a left module over `N`. -/
theorem exists_left_generators_of_evenBimod {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, m = ∑ i, (a i : M) * b i) (X : EvenBimod N) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X.obj.toModuleCat), ∀ y : X.obj.toModuleCat,
      ∃ a : ι → N, y = ∑ i, (a i ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x i := by
  have hG : IsLeftFinite (inclusionBimodule N).toModuleCat := by
    let e : M ≃+ (inclusionBimodule N).toModuleCat := regularBimod.equiv k M
    have he : ∀ (a c : N) (m : M), (a ⊗ₜ[k] op c) • e m = e (a * m * c) :=
      fun a c m => regularBimod.smul_equiv (a : M) (op (c : M)) m
    refine ⟨Fin n, inferInstance, fun i => e (b i), fun y => ?_⟩
    obtain ⟨m, rfl⟩ := e.surjective y
    obtain ⟨a, ha⟩ := hb m
    refine ⟨a, ?_⟩
    have h : ∀ i, (a i ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • e (b i) = e ((a i : M) * b i) := fun i => by
      have h' := he (a i) 1 (b i)
      rwa [MulOpposite.op_one, OneMemClass.coe_one, mul_one] at h'
    rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← ha]
  exact isLeftFinite_of_summandOfPowers hG ((inEvenBimod_iff_retract N X.obj).1 ⟨X, rfl⟩)

/-- A bimodule outside the even part: if finitely many elements generate `M` as a left module
over `N` and `N` is not zero, the direct sum of countably many copies of the unit bimodule `N`
does not lie in the even part. -/
theorem not_inEvenBimod_finsupp [Nontrivial N] {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, m = ∑ i, (a i : M) * b i) :
    ¬ InEvenBimod N (ModuleCat.of (N ⊗[k] Nᵐᵒᵖ) (ℕ →₀ regularBimod k N)) := by
  rintro ⟨⟨Y, hY⟩, hY'⟩
  change Y = _ at hY'
  subst hY'
  exact not_isLeftFinite_finsupp (exists_left_generators_of_evenBimod N b hb ⟨_, hY⟩)

/-! ### The semisimple case: the bimodules contained in the tensor powers -/

/-- If every tensor power of `M` over `N` is a semisimple bimodule, as happens for a subfactor of
finite index, then the bimodules of the even part are the bimodules that embed in a finite direct
sum of tensor powers of `M` over `N`. -/
theorem inEvenBimod_iff_of_isSemisimpleModule
    (h : ∀ a : ℕ, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))).toModuleCat)
    (X : BimodCatB k N) :
    InEvenBimod N X ↔ ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ)
      (f : X ⟶ ⨁ fun i =>
        (fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a i] (𝟙_ (BimodCatB k N))),
      Mono f := by
  constructor
  · intro hX
    obtain ⟨ι, hι, a, ⟨r⟩⟩ := (inEvenBimod_iff_retract N X).1 hX
    exact ⟨ι, hι, a, r.i, inferInstance⟩
  · rintro ⟨ι, hι, a, f, hf⟩
    have hss := isSemisimpleModule_biproduct (R := N ⊗[k] Nᵐᵒᵖ)
      (fun j =>
        ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a j] (𝟙_ (BimodCatB k N))).toModuleCat)
      (fun j => h (a j))
    have hs : IsSplitMono f := @isSplitMono_of_isSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) _ _ _ hss f hf
    exact (inEvenBimod_iff_retract N X).2 ⟨ι, hι, a, ⟨⟨f, retraction f, IsSplitMono.id f⟩⟩⟩

/-- If every tensor power of `M` over `N` is a semisimple bimodule, then every bimodule of the
even part is semisimple. -/
theorem isSemisimpleModule_of_evenBimod
    (h : ∀ a : ℕ, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))).toModuleCat)
    (X : EvenBimod N) : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat := by
  obtain ⟨ι, _, a, f, hf⟩ := (inEvenBimod_iff_of_isSemisimpleModule N h X.obj).1 ⟨X, rfl⟩
  have hss := isSemisimpleModule_biproduct (R := N ⊗[k] Nᵐᵒᵖ)
    (fun j =>
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a j] (𝟙_ (BimodCatB k N))).toModuleCat)
    (fun j => h (a j))
  exact @IsSemisimpleModule.of_injective (N ⊗[k] Nᵐᵒᵖ) _ _ _ _ X.obj.toModuleCat _ _ hss
    (ModuleCat.Hom.hom f) ((ModuleCat.mono_iff_injective (X := X.obj.toModuleCat) f).1 hf)

/-- If every tensor power of `M` over `N` is a semisimple bimodule, then the simple bimodules of
the even part are the simple bimodules contained in some tensor power of `M` over `N`. -/
theorem inEvenBimod_iff_of_isSimpleModule
    (h : ∀ a : ℕ, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))).toModuleCat)
    (X : BimodCatB k N) (hX : IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) X.toModuleCat) :
    InEvenBimod N X ↔ ∃ (a : ℕ)
      (f : X ⟶ (fun Y : BimodCatB k N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB k N))),
      Mono f := by
  constructor
  · intro hE
    obtain ⟨ι, _, a, f, hf⟩ := (inEvenBimod_iff_of_isSemisimpleModule N h X).1 hE
    have hnt := IsSimpleModule.nontrivial (N ⊗[k] Nᵐᵒᵖ) X.toModuleCat
    have hinj := (ModuleCat.mono_iff_injective (X := X.toModuleCat) f).1 hf
    have hne : ∃ i, f ≫ biproduct.π _ i ≠ 0 := by
      by_contra hall
      have hf0 : f = 0 := biproduct.hom_ext _ _ (fun i => by
        rw [zero_comp]
        exact not_not.1 fun hi => hall ⟨i, hi⟩)
      obtain ⟨x, hx⟩ := exists_ne (0 : X.toModuleCat)
      exact hx (hinj (by rw [hf0]; rfl))
    obtain ⟨i, hi⟩ := hne
    refine ⟨a i, f ≫ biproduct.π _ i, ?_⟩
    generalize f ≫ biproduct.π _ i = g at hi
    refine (ModuleCat.mono_iff_injective (X := X.toModuleCat) g).2 ?_
    rcases LinearMap.injective_or_eq_zero
      (@ModuleCat.Hom.hom (N ⊗[k] Nᵐᵒᵖ) _ X.toModuleCat ((fun Y : BimodCatB k N =>
        inclusionBimodule N ⊗ Y)^[a i] (𝟙_ (BimodCatB k N))).toModuleCat g) with hk | hk
    · exact hk
    · exact absurd (ModuleCat.hom_ext hk) hi
  · rintro ⟨a, f, hf⟩
    exact inEvenBimod_of_mono N f (h a) (inEvenBimod_pow N a)

end

section

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-! ### The generating bimodule -/

/-- The even part has an object whose bimodule is `M` itself, on which `a ⊗ₜ op b` acts as
`m ↦ a * m * b` for `a`, `b` in `N`. -/
theorem exists_evenBimod_addEquiv :
    ∃ (X : EvenBimod N) (e : M ≃+ X.obj.toModuleCat), ∀ (a b : N) (m : M),
      (a ⊗ₜ[k] op b) • e m = e (a * m * b) :=
  ⟨⟨inclusionBimodule N, fun _ _ _ _ h => h⟩, regularBimod.equiv k M,
    fun a b m => regularBimod.smul_equiv (a : M) (op (b : M)) m⟩

/-! ### The two actions of `N` agree on the even part exactly when `N` is central in `M` -/

/-- If `N` commutes with every element of `M`, then the left and the right action of `N` agree
on every bimodule of the even part. -/
theorem smul_eq_smul_of_evenBimod (hN : ∀ (a : N) (m : M), (a : M) * m = m * a)
    (X : EvenBimod N) (a : N) (x : X.obj.toModuleCat) :
    (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x = ((1 : N) ⊗ₜ[k] op a) • x := by
  have hcomm : ∀ a b : N, a * b = b * a := fun a b => Subtype.ext (hN a b)
  have h1 := symmetricBimod_isMonoidal (k := k) hcomm
  have h2 := symmetricBimod_isClosedUnderFiniteProducts (k := k) (A := N)
  have h3 := symmetricBimod_isStableUnderRetracts (k := k) (A := N)
  refine X.property (symmetricBimod k N) h1 h2 h3 ?_ a x
  intro b y
  obtain ⟨m, rfl⟩ := (regularBimod.equiv k M).surjective y
  have e1 := regularBimod.smul_equiv (k := k) (b : M) (op (1 : M)) m
  have e2 := regularBimod.smul_equiv (k := k) (1 : M) (op (b : M)) m
  rw [MulOpposite.unop_op, mul_one] at e1
  rw [MulOpposite.unop_op, one_mul, ← hN b m] at e2
  exact e1.trans e2.symm

/-- If some element of `N` does not commute with some element of `M`, then the left and the
right action of `N` differ on some bimodule of the even part, namely on `M`. -/
theorem exists_evenBimod_smul_ne (a : N) (m : M) (h : (a : M) * m ≠ m * a) :
    ∃ (X : EvenBimod N) (x : X.obj.toModuleCat),
      (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x ≠ ((1 : N) ⊗ₜ[k] op a) • x := by
  refine ⟨⟨inclusionBimodule N, fun _ _ _ _ h => h⟩, regularBimod.equiv k M m, ?_⟩
  intro e
  have e1 := regularBimod.smul_equiv (k := k) (a : M) (op (1 : M)) m
  have e2 := regularBimod.smul_equiv (k := k) (1 : M) (op (a : M)) m
  rw [MulOpposite.unop_op, mul_one] at e1
  rw [MulOpposite.unop_op, one_mul] at e2
  exact h ((regularBimod.equiv k M).injective (e1.symm.trans (e.trans e2)))

end

/-- A bimodule outside the even part: for the inclusion of `ℚ × ℚ` in itself, the free bimodule
on one generator, which is the enveloping algebra of `ℚ × ℚ`, does not lie in the even part,
because the two actions of `ℚ × ℚ` on it differ. -/
theorem not_inEvenBimod_envelope :
    ¬ InEvenBimod (⊤ : Subalgebra ℚ (ℚ × ℚ))
      (ModuleCat.of ((⊤ : Subalgebra ℚ (ℚ × ℚ)) ⊗[ℚ] (⊤ : Subalgebra ℚ (ℚ × ℚ))ᵐᵒᵖ)
        ((⊤ : Subalgebra ℚ (ℚ × ℚ)) ⊗[ℚ] (⊤ : Subalgebra ℚ (ℚ × ℚ))ᵐᵒᵖ)) := by
  rintro ⟨Y, hY⟩
  have hcomm : ∀ (a : (⊤ : Subalgebra ℚ (ℚ × ℚ))) (m : ℚ × ℚ), (a : ℚ × ℚ) * m = m * a :=
    fun a m => mul_comm _ _
  let a : (⊤ : Subalgebra ℚ (ℚ × ℚ)) := ⟨(1, 0), Algebra.mem_top⟩
  have hne := tmul_one_ne_one_tmul_op (k := ℚ) (A := (⊤ : Subalgebra ℚ (ℚ × ℚ)))
    ((LinearMap.fst ℚ ℚ ℚ).comp (Subalgebra.val _).toLinearMap)
    ((LinearMap.snd ℚ ℚ ℚ).comp (Subalgebra.val _).toLinearMap) a (by simp [a])
  have key := smul_eq_smul_of_evenBimod _ hcomm Y a
  rw [hY] at key
  exact hne ((mul_one _).symm.trans
    ((key (1 : (⊤ : Subalgebra ℚ (ℚ × ℚ)) ⊗[ℚ] (⊤ : Subalgebra ℚ (ℚ × ℚ))ᵐᵒᵖ)).trans (mul_one _)))

/-- Direct summands are part of the even part. For the inclusion of `ℚ × ℚ` in itself, the even
part contains the direct summand `ℚ × 0` of the unit object: a non-zero object on which `(0, 1)`
acts as zero. It is not a direct sum of tensor powers of `ℚ × ℚ`, which are all isomorphic to
the unit object. -/
theorem exists_evenBimod_smul_eq_zero :
    ∃ X : EvenBimod (⊤ : Subalgebra ℚ (ℚ × ℚ)), Nontrivial X.obj.toModuleCat ∧
      ∀ x : X.obj.toModuleCat,
        ((⟨(0, 1), Algebra.mem_top⟩ : (⊤ : Subalgebra ℚ (ℚ × ℚ))) ⊗ₜ[ℚ]
          (1 : (⊤ : Subalgebra ℚ (ℚ × ℚ))ᵐᵒᵖ)) • x = 0 := by
  let N : Subalgebra ℚ (ℚ × ℚ) := ⊤
  let U : ModuleCat.{0} (N ⊗[ℚ] Nᵐᵒᵖ) := regularBimod ℚ N
  let e₁ : N := ⟨(1, 0), Algebra.mem_top⟩
  let e₂ : N := ⟨(0, 1), Algebra.mem_top⟩
  have hcomm : ∀ a b : N, a * b = b * a := fun a b => mul_comm a b
  have hsym : IsSymmetricBimod U := isSymmetricBimod_regularBimod hcomm
  -- the idempotent endomorphism `a ↦ a e₁` of the unit bimodule
  let p : U ⟶ U := centralHom (regularBimod.equiv ℚ N e₁) (fun a => hsym a _)
  have hpa : ∀ a : N, p.hom (regularBimod.equiv ℚ N a) = regularBimod.equiv ℚ N (a * e₁) := by
    intro a
    show ((regularBimod.equiv ℚ N).symm (regularBimod.equiv ℚ N a) ⊗ₜ[ℚ] (1 : Nᵐᵒᵖ)) •
      regularBimod.equiv ℚ N e₁ = _
    rw [AddEquiv.symm_apply_apply, regularBimod.smul_equiv, MulOpposite.unop_one, mul_one]
  have he₁ : e₁ * e₁ = e₁ := Subtype.ext (by simp [e₁])
  have hpp : p ≫ p = p := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, rfl⟩ := (regularBimod.equiv ℚ N).surjective x
    show p.hom (p.hom _) = _
    rw [hpa, hpa, mul_assoc, he₁]
  -- its image `Y` is a direct summand of the unit bimodule
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split U p hpp
  have hY : InEvenBimod N Y := inEvenBimod_of_retract N ⟨i, e, hie⟩ (inEvenBimod_regularBimod N)
  obtain ⟨X, hX⟩ := hY
  refine ⟨X, ?_, ?_⟩
  · rw [hX]
    have hne : regularBimod.equiv ℚ N e₁ ≠ 0 := fun h0 => by
      have := (regularBimod.equiv ℚ N).injective (h0.trans (map_zero _).symm)
      simpa [e₁] using congrArg (fun a : N => (a : ℚ × ℚ).1) this
    have h1 : i.hom (e.hom (regularBimod.equiv ℚ N 1)) = regularBimod.equiv ℚ N e₁ := by
      have := hpa 1
      rw [one_mul, ← hei] at this
      exact this
    refine ⟨⟨e.hom (regularBimod.equiv ℚ N 1), 0, fun h0 => hne ?_⟩⟩
    rw [← h1, h0, map_zero]
  · rw [hX]
    intro y
    have h1 : e.hom (i.hom y) = y := congrArg (fun f => f.hom y) hie
    obtain ⟨a, ha⟩ := (regularBimod.equiv ℚ N).surjective (i.hom y)
    have h2 : i.hom y = p.hom (i.hom y) := by
      rw [← hei]
      show i.hom y = i.hom (e.hom (i.hom y))
      rw [h1]
    have h3 : i.hom y = regularBimod.equiv ℚ N (a * e₁) := by rw [h2, ← ha, hpa]
    have h0 : e₂ * (a * e₁) * (1 : Nᵐᵒᵖ).unop = 0 :=
      Subtype.ext (Prod.ext (by simp [e₁, e₂]) (by simp [e₁, e₂]))
    have h4 : i.hom ((e₂ ⊗ₜ[ℚ] (1 : Nᵐᵒᵖ)) • y) = 0 := by
      rw [map_smul, h3, regularBimod.smul_equiv, h0, map_zero]
    have h5 : e.hom (i.hom ((e₂ ⊗ₜ[ℚ] (1 : Nᵐᵒᵖ)) • y)) = (e₂ ⊗ₜ[ℚ] (1 : Nᵐᵒᵖ)) • y :=
      congrArg (fun f => f.hom ((e₂ ⊗ₜ[ℚ] (1 : Nᵐᵒᵖ)) • y)) hie
    rw [← h5, h4, map_zero]

/-! ### Finite dimension -/

section

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- If `M` is finite-dimensional over the field `k`, then so is every bimodule of the even
part. -/
theorem finite_of_evenBimod [Module.Finite k M] (X : EvenBimod N) :
    Module.Finite k X.obj.toModuleCat := by
  have h1 := finiteBimod_isMonoidal (k := k) (A := N)
  have h2 := finiteBimod_isClosedUnderFiniteProducts (k := k) (A := N)
  have h3 := finiteBimod_isStableUnderRetracts (k := k) (A := N)
  refine X.property (finiteBimod k N) h1 h2 h3 ?_
  have : Module.Finite k (regularBimod k M) := isFiniteBimod_regularBimod
  show Module.Finite k
    ((restrictBimod N.val N.val).obj (regularBimod k M) : ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ))
  exact Module.Finite.equiv (restrictBimod.linearEquiv N.val N.val (regularBimod k M))

/-- The even part of the inclusion of the scalars `k` in a finite-dimensional algebra `M` over
the field `k` consists of the finite-dimensional bimodules, which here are the finite-dimensional
vector spaces. -/
theorem inEvenBimod_bot_iff [Module.Finite k M] (X : BimodCatB k (⊥ : Subalgebra k M)) :
    InEvenBimod ⊥ X ↔ Module.Finite k X.toModuleCat := by
  refine ⟨fun ⟨Y, h⟩ => h ▸ finite_of_evenBimod ⊥ Y, fun hX => (inEvenBimod_iff _ X).2 ?_⟩
  have h2 := isEvenBimodule_isClosedUnderFiniteProducts (⊥ : Subalgebra k M)
  have h3 := isEvenBimodule_isStableUnderRetracts (⊥ : Subalgebra k M)
  have hsurj : Function.Surjective (algebraMap k (⊥ : Subalgebra k M)) := by
    rintro ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 ha
    exact ⟨c, rfl⟩
  have : Module.Finite ((⊥ : Subalgebra k M) ⊗[k] (⊥ : Subalgebra k M)ᵐᵒᵖ) X.toModuleCat :=
    Module.Finite.of_restrictScalars_finite k _ _
  exact prop_of_isSymmetricBimod_of_finite (IsEvenBimodule (⊥ : Subalgebra k M)) h2 h3
    (isEvenBimodule_isMonoidal ⊥).prop_unit (isSemisimpleModule_of_algebraMap_surjective hsurj _)
    X.toModuleCat (isSymmetricBimod_of_algebraMap_surjective hsurj X.toModuleCat)

end

/-! ### Crossed products: bimodules spanned by twisted central elements -/

section

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- An element `c` of `M` with `c a = σ(a) c` for all `a` in `N` is a twisted central vector of
the bimodule `M`. -/
theorem isTwistedCentral_inclusionBimodule (σ : N ≃ₐ[k] N) (c : M)
    (hc : ∀ a : N, c * a = σ a * c) :
    IsTwistedCentral σ (X := (inclusionBimodule N).toModuleCat) (regularBimod.equiv k M c) := by
  intro a
  have e1 := regularBimod.smul_equiv (k := k) (1 : M) (op (a : M)) c
  have e2 := regularBimod.smul_equiv (k := k) (σ a : M) (op (1 : M)) c
  rw [MulOpposite.unop_op, one_mul, hc a] at e1
  rw [MulOpposite.unop_op, mul_one] at e2
  exact e1.trans e2.symm

/-- If `M` is spanned over `N` by finitely many elements `c i` with `c i * a = σ i a * c i`,
then the bimodule `M` is spanned by twisted central vectors. -/
theorem isTwistedSpanned_inclusionBimodule (S : Submonoid (N ≃ₐ[k] N)) {ι : Type} [Fintype ι]
    (c : ι → M) (σ : ι → N ≃ₐ[k] N) (hσ : ∀ i, σ i ∈ S)
    (hc : ∀ (i : ι) (a : N), c i * a = σ i a * c i)
    (hspan : ∀ m : M, ∃ a : ι → N, m = ∑ i, (a i : M) * c i) :
    IsTwistedSpanned S (inclusionBimodule N).toModuleCat := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨m, rfl⟩ := (regularBimod.equiv k M).surjective x
  obtain ⟨a, rfl⟩ := hspan m
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e := regularBimod.smul_equiv (k := k) (a i : M) (op (1 : M)) (c i)
  rw [MulOpposite.unop_op, mul_one] at e
  rw [← e]
  exact Submodule.smul_mem _ ((a i) ⊗ₜ[k] (1 : Nᵐᵒᵖ))
    (Submodule.subset_span ⟨σ i, hσ i, isTwistedCentral_inclusionBimodule N (σ i) (c i) (hc i)⟩)

/-- Let `N` be a simple ring and let `M` be spanned over `N` by finitely many elements `c i` with
`c i * a = σ i a * c i` for automorphisms `σ i` of `N`, as in a crossed product. Then every
bimodule of the even part is semisimple, and every simple one is isomorphic to `N` with the right
action twisted by a product of the `σ i`. -/
theorem evenBimod_of_twisted_generators [IsSimpleRing N] (S : Submonoid (N ≃ₐ[k] N)) {ι : Type}
    [Fintype ι] (c : ι → M) (σ : ι → N ≃ₐ[k] N) (hσ : ∀ i, σ i ∈ S)
    (hc : ∀ (i : ι) (a : N), c i * a = σ i a * c i)
    (hspan : ∀ m : M, ∃ a : ι → N, m = ∑ i, (a i : M) * c i) (X : EvenBimod N) :
    IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat ∧
      (IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat →
        ∃ τ ∈ S, Nonempty (algBimod (AlgHom.id k N) (τ : N →ₐ[k] N) ≅ X.obj.toModuleCat)) := by
  have hQ : IsTwistedSpanned S X.obj.toModuleCat :=
    X.property (twistedSpanned k S) (twistedSpanned_isMonoidal k S)
      (twistedSpanned_isClosedUnderFiniteProducts k S) (twistedSpanned_isStableUnderRetracts k S)
      (isTwistedSpanned_inclusionBimodule N S c σ hσ hc hspan)
  refine ⟨hQ.isSemisimpleModule, fun hX => ?_⟩
  have hT : IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) (⊤ : Submodule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat) :=
    IsSimpleModule.congr Submodule.topEquiv
  obtain ⟨τ, hτ, t, -, ht0, htc⟩ := hQ.exists_mem_of_isSimpleModule ⊤ hT
  exact ⟨τ, hτ, nonempty_iso_of_isTwistedCentral τ hX t htc ht0⟩

/-- Let `N` be a simple ring and let `M` be spanned over `N` by finitely many elements that
commute with `N`. Then every bimodule of the even part is semisimple, and the only simple one, up
to isomorphism, is the unit object `N`. -/
theorem evenBimod_of_central_generators [IsSimpleRing N] {ι : Type} [Fintype ι] (c : ι → M)
    (hc : ∀ (i : ι) (a : N), c i * a = a * c i)
    (hspan : ∀ m : M, ∃ a : ι → N, m = ∑ i, (a i : M) * c i) (X : EvenBimod N) :
    IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat ∧
      (IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat →
        Nonempty (X.obj ≅ 𝟙_ (BimodCatB k N))) := by
  obtain ⟨h1, h2⟩ := evenBimod_of_twisted_generators N ⊥ c (fun _ => 1)
    (fun _ => Submonoid.one_mem _) hc hspan X
  refine ⟨h1, fun hX => ?_⟩
  obtain ⟨τ, hτ, ⟨e⟩⟩ := h2 hX
  rw [Submonoid.mem_bot] at hτ
  subst hτ
  obtain ⟨e'⟩ := nonempty_iso_algBimod_one (k := k) (A := N)
  exact ⟨e.symm ≪≫ e'⟩

/-- The inclusion of a simple ring in itself: every bimodule of the even part is semisimple, and
the only simple one, up to isomorphism, is the unit object. -/
theorem evenBimod_top [IsSimpleRing (⊤ : Subalgebra k M)] (X : EvenBimod (⊤ : Subalgebra k M)) :
    IsSemisimpleModule ((⊤ : Subalgebra k M) ⊗[k] (⊤ : Subalgebra k M)ᵐᵒᵖ) X.obj.toModuleCat ∧
      (IsSimpleModule ((⊤ : Subalgebra k M) ⊗[k] (⊤ : Subalgebra k M)ᵐᵒᵖ) X.obj.toModuleCat →
        Nonempty (X.obj ≅ 𝟙_ (BimodCatB k (⊤ : Subalgebra k M)))) :=
  evenBimod_of_central_generators ⊤ (fun _ : Unit => (1 : M)) (fun _ a => by rw [one_mul, mul_one])
    (fun m => ⟨fun _ => ⟨m, Algebra.mem_top⟩, by simp⟩) X

/-- The even part has the fusion rules of the group with two elements, with the object `X` as
the element of order two: `X` is simple, it is not isomorphic to the unit object, its tensor
square is isomorphic to the unit object, every object of the even part is semisimple, and every
simple object is isomorphic to the unit object or to `X`. -/
def IsOrderTwo (X : EvenBimod N) : Prop :=
  IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat ∧ Nonempty (X ⊗ X ≅ 𝟙_ (EvenBimod N)) ∧
    ¬ Nonempty (X ≅ 𝟙_ (EvenBimod N)) ∧
    ∀ Y : EvenBimod N, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) Y.obj.toModuleCat ∧
      (IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) Y.obj.toModuleCat →
        Nonempty (Y ≅ 𝟙_ (EvenBimod N)) ∨ Nonempty (Y ≅ X))

end

section

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- A crossed product by the group with two elements. Let `N` be a simple ring with trivial
centraliser in `M = N + N u`, where the unit `u` normalises `N` and does not lie in it. Then the
even part has the fusion rules of the group with two elements: its simple objects are, up to
isomorphism, the unit object `N` and the bimodule `G` which is `N` with the right action twisted
by the conjugation with `u`; they are different, the tensor square of `G` is the unit object,
and every object of the even part is semisimple. -/
theorem evenBimod_of_normalizing_unit [IsSimpleRing N] (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : k, m = c • (1 : M)) :
    ∃ G : EvenBimod N,
      G.obj = algBimod (AlgHom.id k N) (conjAlgEquiv N u hu hu' : N →ₐ[k] N) ∧ IsOrderTwo N G := by
  set σ : N ≃ₐ[k] N := conjAlgEquiv N u hu hu' with hσ
  have hσu : ∀ a : N, (↑u : M) * a = σ a * ↑u := fun a => by
    rw [hσ, conjAlgEquiv_apply, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨hsq, hsq'⟩ := sq_mem_of_normalizing_unit N u hu hu' hdec hnot hcent
  -- the unit `u * u` of `N`
  let c : Nˣ := ⟨⟨↑u * ↑u, hsq⟩, ⟨↑u⁻¹ * ↑u⁻¹, hsq'⟩,
    Subtype.ext (by simp [mul_assoc]), Subtype.ext (by simp [mul_assoc])⟩
  have hc : ∀ a, σ (σ a) = c * a * ↑c⁻¹ := fun a => Subtype.ext (by
    rw [hσ, conjAlgEquiv_apply, conjAlgEquiv_apply]
    show (↑u : M) * (↑u * a * ↑u⁻¹) * ↑u⁻¹ = ↑u * ↑u * a * (↑u⁻¹ * ↑u⁻¹)
    simp only [mul_assoc])
  have hGs : IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) (algBimod (AlgHom.id k N) (σ : N →ₐ[k] N)) :=
    isSimpleModule_algBimod σ
  -- `G` embeds in `M`
  have : Nontrivial M := Subtype.coe_injective.nontrivial (α := N)
  have htc := isTwistedCentral_inclusionBimodule N σ (↑u : M) hσu
  have hu0 : regularBimod.equiv k M (↑u : M) ≠ 0 := fun h =>
    u.ne_zero ((regularBimod.equiv k M).injective (h.trans (map_zero _).symm))
  have hne : (twistedHom σ (X := (inclusionBimodule N).toModuleCat) _ htc).hom ≠ 0 := fun h =>
    hu0 (by
      rw [← twistedHom_one σ (X := (inclusionBimodule N).toModuleCat) _ htc, h]
      rfl)
  have hinj := (LinearMap.injective_or_eq_zero _).resolve_right hne
  have hmono : Mono (twistedHom σ (X := (inclusionBimodule N).toModuleCat) _ htc) :=
    (ModuleCat.mono_iff_injective _).2 hinj
  -- `M` is spanned over `N` by `1` and `u`, so it is a semisimple bimodule
  have hgσ : ∀ i : Fin 2, (![1, σ] : Fin 2 → N ≃ₐ[k] N) i ∈ Submonoid.powers σ := fun i => by
    fin_cases i
    · exact Submonoid.one_mem _
    · exact Submonoid.mem_powers σ
  have hgc : ∀ (i : Fin 2) (a : N), (![(1 : M), ↑u] : Fin 2 → M) i * a =
      ((![1, σ] : Fin 2 → N ≃ₐ[k] N) i a : M) * (![(1 : M), ↑u] : Fin 2 → M) i := fun i a => by
    fin_cases i
    · show (1 : M) * a = ((1 : N ≃ₐ[k] N) a : M) * 1
      rw [one_mul, mul_one, AlgEquiv.one_apply]
    · exact hσu a
  have hgs : ∀ m : M, ∃ a : Fin 2 → N,
      m = ∑ i, (a i : M) * (![(1 : M), ↑u] : Fin 2 → M) i := fun m => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
    exact ⟨![⟨a, ha⟩, ⟨b, hb⟩], by simp [Fin.sum_univ_two]⟩
  have hMss : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) (inclusionBimodule N).toModuleCat :=
    (isTwistedSpanned_inclusionBimodule N (Submonoid.powers σ) ![(1 : M), ↑u] ![1, σ]
      hgσ hgc hgs).isSemisimpleModule
  obtain ⟨G, hG⟩ := @inEvenBimod_of_mono k _ M _ _ N
    (algBimod (AlgHom.id k N) (σ : N →ₐ[k] N)) (inclusionBimodule N)
    (twistedHom σ (X := (inclusionBimodule N).toModuleCat) _ htc) hmono hMss
    (inEvenBimod_inclusionBimodule N)
  refine ⟨G, hG, hG ▸ hGs, ?_, ?_, fun X => ?_⟩
  · obtain ⟨e⟩ := nonempty_iso_bimodTensor_algBimod σ c hc
    refine ⟨ObjectProperty.isoMk _ ?_⟩
    show bimodTensor (A := N) (B := N) (C := N) G.obj G.obj ≅ regularBimod k N
    rw [hG]
    exact e
  · rintro ⟨e⟩
    have e' : regularBimod k N ≅ algBimod (AlgHom.id k N) (σ : N →ₐ[k] N) :=
      hG ▸ ((IsEvenBimodule N).ι.mapIso e).symm
    obtain ⟨r, hr0, hr⟩ := exists_mul_eq_mul_of_iso σ e'
    have hcomm : ∀ n ∈ N, (r : M) * ↑u * n = n * ((r : M) * ↑u) := fun n hn => by
      have h1 := congrArg Subtype.val (hr ⟨n, hn⟩)
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul] at h1
      rw [mul_assoc, hσu ⟨n, hn⟩, ← mul_assoc, ← h1, mul_assoc]
    obtain ⟨z, hz⟩ := hcent _ hcomm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hz
      have h0 : (r : M) = 0 := by
        have := congrArg (fun t => t * (↑u⁻¹ : M)) hz
        simpa using this
      exact hr0 (Subtype.ext h0)
    have huinv : (↑u⁻¹ : M) = z⁻¹ • (r : M) := by
      have h1 : (r : M) = z • (↑u⁻¹ : M) := by
        have := congrArg (fun t => t * (↑u⁻¹ : M)) hz
        simpa [mul_assoc] using this
      rw [h1, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    have huN : (↑u⁻¹ : M) ∈ N := huinv ▸ N.smul_mem r.2 z⁻¹
    have : (↑u : M) = ↑u * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    exact hnot (this ▸ N.mul_mem hsq huN)
  · obtain ⟨h1, h2⟩ := evenBimod_of_twisted_generators N (Submonoid.powers σ) ![(1 : M), ↑u]
      ![1, σ] hgσ hgc hgs X
    refine ⟨h1, fun hX => ?_⟩
    obtain ⟨τ, ⟨n, rfl⟩, ⟨e⟩⟩ := h2 hX
    have ht := (isTwistedCentral_algBimod_one (σ ^ n)).map e.hom.hom
    have ht0 : e.hom.hom (algBimod.equiv (AlgHom.id k N) ((σ ^ n : N ≃ₐ[k] N) : N →ₐ[k] N) 1) ≠
        0 := fun h => by
      have h2 : algBimod.equiv (AlgHom.id k N) ((σ ^ n : N ≃ₐ[k] N) : N →ₐ[k] N) 1 = 0 := by
        have := congrArg e.inv.hom h
        rwa [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id,
          ModuleCat.hom_id, LinearMap.id_apply] at this
      exact one_ne_zero ((algBimod.equiv (AlgHom.id k N) _).injective
        (h2.trans (map_zero _).symm))
    obtain ⟨t', -, ht'0, ht' | ht'⟩ := exists_isTwistedCentral_of_pow σ c hc
      (⊤ : Submodule (N ⊗[k] Nᵐᵒᵖ) X.obj.toModuleCat) n _ trivial ht0 ht
    · obtain ⟨e1⟩ := nonempty_iso_of_isTwistedCentral 1 hX t' ht' ht'0
      obtain ⟨e2⟩ := nonempty_iso_algBimod_one (k := k) (A := N)
      exact Or.inl ⟨ObjectProperty.isoMk _ (e1.symm ≪≫ e2)⟩
    · obtain ⟨e1⟩ := nonempty_iso_of_isTwistedCentral σ hX t' ht' ht'0
      exact Or.inr ⟨ObjectProperty.isoMk _ (e1.symm ≪≫ eqToIso hG.symm)⟩

end

section

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-! ### The tensor powers `M_k` and the principal graph -/

/-- The tensor powers `M_k = M ⊗_N ⋯ ⊗_N M` of the source, whose irreducible sub-bimodules label
the vertices of the principal graph, are bimodules of the even part. -/
theorem evenBimod_tensorPower (k : ℕ+) :
    ∃ X : EvenBimod N, Nonempty (X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N k) := by
  obtain ⟨e⟩ := powerBimod.nonempty_iterate_iso N k.natPred
  obtain ⟨⟨Y, hY⟩, hX⟩ := inEvenBimod_of_iso N e (inEvenBimod_pow N (k.natPred + 1))
  subst hX
  exact ⟨⟨powerBimod N k.natPred, hY⟩, ⟨LinearEquiv.refl _ _⟩⟩

/-- Every `N`-`N` sub-bimodule of a tensor power `M_k` that is a semisimple bimodule, as it is
for a subfactor of finite index, is a bimodule of the even part. -/
theorem evenBimod_of_submodule_tensorPower (k : ℕ+)
    (hss : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k)) :
    ∃ X : EvenBimod N, Nonempty (X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S) := by
  obtain ⟨e⟩ := powerBimod.nonempty_iterate_iso N k.natPred
  have hP : InEvenBimod N (powerBimod N k.natPred) :=
    inEvenBimod_of_iso N e (inEvenBimod_pow N (k.natPred + 1))
  let Y : BimodCatB ℂ N := ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S
  let f : Y ⟶ powerBimod N k.natPred := ModuleCat.ofHom S.subtype
  have hf : Mono f := (ModuleCat.mono_iff_injective (X := Y.toModuleCat) f).2 S.injective_subtype
  obtain ⟨⟨Z, hZ⟩, hX⟩ := inEvenBimod_of_mono N f hss hP
  subst hX
  exact ⟨⟨Y, hZ⟩, ⟨LinearEquiv.refl _ _⟩⟩

/-- If the tensor powers `M_k` are semisimple bimodules over `N`, as they are for a subfactor of
finite index, then every simple object of the even part is one of the irreducible `N`-`N`
sub-bimodules of the tensor powers `M_k`, the bimodules that label the vertices of the principal
graph. -/
theorem exists_submodule_tensorPower_of_isSimpleModule
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    (X : EvenBimod N) (hX : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat) :
    ∃ (k : ℕ+) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k)),
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S ∧
        Nonempty (X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S) := by
  have h : ∀ a : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      ((fun Y : BimodCatB ℂ N => inclusionBimodule N ⊗ Y)^[a] (𝟙_ (BimodCatB ℂ N))).toModuleCat :=
    powerBimod.isSemisimpleModule_iterate N fun j => hss j.succPNat
  obtain ⟨a, f, hf⟩ := (inEvenBimod_iff_of_isSimpleModule N h X.obj hX).1 ⟨X, rfl⟩
  obtain ⟨j, g, hg⟩ := powerBimod.exists_mono_iterate N a
  have hinj : Function.Injective (ModuleCat.Hom.hom (f ≫ g)) :=
    (ModuleCat.mono_iff_injective (f ≫ g)).1 (mono_comp' hf hg)
  let φ : X.obj.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N j.succPNat :=
    ModuleCat.Hom.hom (f ≫ g)
  have e : X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] LinearMap.range φ :=
    LinearEquiv.ofInjective φ hinj
  exact ⟨j.succPNat, LinearMap.range φ, IsSimpleModule.congr e.symm, ⟨e⟩⟩

/-- If the tensor powers `M_k` are semisimple bimodules over `N`, a bimodule over `N` is the
bimodule of an object of the even part that is a simple bimodule exactly when it is isomorphic
to a simple sub-bimodule of one of the tensor powers `M_k`. -/
theorem exists_evenBimod_isSimpleModule_iff
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    (X : BimodCatB ℂ N) :
    (∃ Y : EvenBimod N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y.obj.toModuleCat ∧ Y.obj = X) ↔
      ∃ (k : ℕ+) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k)),
        IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S ∧
          Nonempty (X.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S) := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact exists_submodule_tensorPower_of_isSimpleModule N hss Y hY
  · rintro ⟨k, S, hS, ⟨e⟩⟩
    obtain ⟨Z, ⟨e'⟩⟩ := evenBimod_of_submodule_tensorPower N k (hss k) S
    have i : Z.obj ≅ X := (e'.trans e.symm).toModuleIso
    obtain ⟨Y, hY⟩ := inEvenBimod_of_iso N i ⟨Z, rfl⟩
    subst hY
    exact ⟨Y, IsSimpleModule.congr (N := ↥S) e, rfl⟩

/-- The even part is semisimple exactly when the tensor powers `M_k` are semisimple bimodules
over `N`. -/
theorem forall_isSemisimpleModule_evenBimod_iff :
    (∀ X : EvenBimod N, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat) ↔
      ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k) := by
  constructor
  · intro h k
    obtain ⟨X, ⟨e⟩⟩ := evenBimod_tensorPower N k
    have := h X
    exact IsSemisimpleModule.congr e.symm
  · intro hss X
    exact isSemisimpleModule_of_evenBimod N
      (powerBimod.isSemisimpleModule_iterate N fun j => hss j.succPNat) X

/-- The `N`-`N` vertices of the principal graph are simple objects of the even part: if the
tensor powers `M_k` are semisimple bimodules over `N`, then for every labelling that exhibits a
pointed graph as the principal graph, the bimodule that labels an `N`-`N` vertex is the bimodule
of a simple object of the even part. -/
theorem evenBimod_of_vertex {V : Type*} {Γ : PointedGraph V} {L : V → Label N N}
    (hL : IsLabelling N N Γ L)
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    (v : V) (S : SubBimodule N N N) (hv : L v = Sum.inl S) :
    ∃ X : EvenBimod N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat ∧
      Nonempty (X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S.2) := by
  obtain ⟨X, ⟨e⟩⟩ := evenBimod_of_submodule_tensorPower N S.1 (hss S.1) S.2
  have hS : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S.2 := by
    have h := hL.1 v
    rw [hv] at h
    exact h
  exact ⟨X, IsSimpleModule.congr (N := ↥S.2) e, ⟨e⟩⟩

/-- The simple objects of the even part are the `N`-`N` vertices of the principal graph: if the
tensor powers `M_k` are semisimple bimodules over `N`, then for every labelling that exhibits a
pointed graph as the principal graph, every simple object of the even part is isomorphic to the
bimodule that labels exactly one `N`-`N` vertex. -/
theorem existsUnique_vertex_of_isSimpleModule {V : Type*} {Γ : PointedGraph V}
    {L : V → Label N N} (hL : IsLabelling N N Γ L)
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    (X : EvenBimod N) (hX : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat) :
    ∃! v, ∃ S : SubBimodule N N N, L v = Sum.inl S ∧
      Nonempty (X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S.2) := by
  obtain ⟨k, S, hS, ⟨e⟩⟩ := exists_submodule_tensorPower_of_isSimpleModule N hss X hX
  obtain ⟨v, hv⟩ := hL.2.2.1 (Sum.inl ⟨k, S⟩) hS
  refine ⟨v, ?_, ?_⟩
  · cases hT : L v with
    | inl T =>
      rw [hT] at hv
      obtain ⟨e'⟩ := hv
      exact ⟨T, hT, ⟨e.trans e'⟩⟩
    | inr T =>
      rw [hT] at hv
      exact hv.elim
  · rintro w ⟨T, hT, ⟨e'⟩⟩
    refine hL.2.1 w v ?_
    cases hT' : L v with
    | inl T' =>
      rw [hT'] at hv
      obtain ⟨e''⟩ := hv
      rw [hT]
      exact ⟨e'.symm.trans (e.trans e'')⟩
    | inr T' =>
      rw [hT'] at hv
      exact hv.elim

/-- The `N`-`N` vertices of the principal graph and the simple objects of the even part, up to
isomorphism of bimodules. If the tensor powers `M_k` are semisimple bimodules over `N`, then for
every labelling that exhibits a pointed graph as the principal graph, the bimodule that labels an
`N`-`N` vertex is isomorphic to the bimodule of a simple object of the even part, and the
bimodule of every simple object is isomorphic to the label of exactly one `N`-`N` vertex. -/
theorem vertex_iso_evenBimod {V : Type*} {Γ : PointedGraph V} {L : V → Label N N}
    (hL : IsLabelling N N Γ L)
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k)) :
    (∀ (v : V) (S : SubBimodule N N N), L v = Sum.inl S → ∃ X : EvenBimod N,
        IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat ∧
          Nonempty (X.obj ≅ SubBimodule.obj S)) ∧
      ∀ X : EvenBimod N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat →
        ∃! v, ∃ S : SubBimodule N N N, L v = Sum.inl S ∧
          Nonempty (X.obj ≅ SubBimodule.obj S) := by
  refine ⟨fun v S hv => ?_, fun X hX => ?_⟩
  · obtain ⟨X, hX, ⟨e⟩⟩ := evenBimod_of_vertex N hL hss v S hv
    exact ⟨X, hX, ⟨e.toModuleIso⟩⟩
  · obtain ⟨v, ⟨S, hS, ⟨e⟩⟩, huniq⟩ := existsUnique_vertex_of_isSimpleModule N hL hss X hX
    exact ⟨v, ⟨S, hS, ⟨e.toModuleIso⟩⟩, fun v' ⟨S', hS', ⟨e'⟩⟩ => huniq v' ⟨S', hS',
      ⟨Iso.toLinearEquiv (X := X.obj.toModuleCat) (Y := SubBimodule.obj S') e'⟩⟩⟩

/-- A subalgebra of finite depth whose tensor powers `M_k` are semisimple bimodules has an even
part with finitely many simple objects up to isomorphism. -/
theorem finite_simple_of_isFiniteDepth (hfd : IsFiniteDepth N)
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k)) :
    ∃ (n : ℕ) (S : Fin n → EvenBimod N), ∀ X : EvenBimod N,
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨V, hV, Γ, -, L, hL, -⟩ := hfd
  have hY : ∀ v, ∃ Y : EvenBimod N, ∀ T : SubBimodule N N N, L v = Sum.inl T →
      Nonempty (Y.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T.2) := by
    intro v
    cases hT : L v with
    | inl T =>
      obtain ⟨Y, -, hY⟩ := evenBimod_of_vertex N hL hss v T hT
      exact ⟨Y, fun T' hT' => by cases hT'; exact hY⟩
    | inr T => exact ⟨𝟙_ _, fun T' hT' => by cases hT'⟩
  choose Y hY using hY
  refine ⟨Nat.card V, fun i => Y ((Finite.equivFin V).symm i), fun X hX => ?_⟩
  obtain ⟨v, ⟨T, hT, ⟨e⟩⟩, -⟩ := existsUnique_vertex_of_isSimpleModule N hL hss X hX
  obtain ⟨e'⟩ := hY v T hT
  refine ⟨Finite.equivFin V v, ?_⟩
  show Nonempty (X ≅ Y ((Finite.equivFin V).symm (Finite.equivFin V v)))
  rw [Equiv.symm_apply_apply]
  exact ⟨ObjectProperty.isoMk _ (e.trans e'.symm).toModuleIso⟩

/-- If the tensor powers `M_k` are semisimple bimodules over `N` and the even part has finitely
many simple objects up to isomorphism, then the principal graph has finitely many `N`-`N`
vertices: for every labelling that exhibits a pointed graph as the principal graph, the vertices
labelled by bimodules over `N` form a finite set, because these bimodules are simple objects of
the even part, no two of them isomorphic. -/
theorem finite_vertices_of_finite_simple {V : Type*} {Γ : PointedGraph V} {L : V → Label N N}
    (hL : IsLabelling N N Γ L)
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    {n : ℕ} (S : Fin n → EvenBimod N)
    (hcov : ∀ X : EvenBimod N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat →
      ∃ i, Nonempty (X ≅ S i)) :
    {v : V | ∃ T : SubBimodule N N N, L v = Sum.inl T}.Finite := by
  let g : Fin n → Set V := fun i => {v | ∃ T : SubBimodule N N N, L v = Sum.inl T ∧
    Nonempty ((S i).obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T.2)}
  have hg : ∀ i, (g i).Subsingleton := by
    rintro i v ⟨T, hT, ⟨e⟩⟩ w ⟨T', hT', ⟨e'⟩⟩
    refine hL.2.1 v w ?_
    rw [hT, hT']
    exact ⟨e.symm.trans e'⟩
  refine (Set.finite_iUnion fun i => (hg i).finite).subset ?_
  rintro v ⟨T, hT⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := evenBimod_of_vertex N hL hss v T hT
  obtain ⟨i, ⟨φ⟩⟩ := hcov X hX
  exact Set.mem_iUnion.2 ⟨i, T, hT,
    ⟨(Iso.toLinearEquiv (X := (S i).obj.toModuleCat) (Y := X.obj.toModuleCat)
      ((IsEvenBimodule N).ι.mapIso φ.symm)).trans e⟩⟩

/-- An inclusion whose even part has infinitely many simple objects. Let `N` be a simple ring,
`Θ` an automorphism of `M` that maps `N` onto itself, and `w` an element of `M` with
`a w = w Θ(a)` for all `a` in `N`, with a linear map `F` on `M` such that
`F (a m) = Θ(a) F(m)`, `F (m a) = F(m) a` and `F w = 1`, and let no power `Θ^d`, `d ≥ 1`, be
inner on `N`. If the tensor powers `M_k` are semisimple bimodules, then no finite list of objects
of the even part contains every simple object up to isomorphism: the tensors `w ⊗ ⋯ ⊗ w`
generate simple objects that are pairwise not isomorphic. -/
theorem exists_simple_not_iso_of_twist [IsSimpleRing N] (Θ : M ≃ₐ[ℂ] M)
    (hΘ : ∀ a ∈ N, Θ a ∈ N) (hΘ' : ∀ a ∈ N, Θ.symm a ∈ N) (w : M)
    (hw : ∀ a ∈ N, a * w = w * Θ a) (F : M →ₗ[ℂ] M)
    (hF₁ : ∀ a ∈ N, ∀ m, F (a * m) = Θ a * F m) (hF₂ : ∀ a ∈ N, ∀ m, F (m * a) = F m * a)
    (hFw : F w = 1)
    (hout : ∀ d : ℕ, d ≠ 0 → ∀ b ∈ N, (∀ a ∈ N, a * b = b * (⇑Θ)^[d] a) → b = 0)
    (hss : ∀ k : ℕ+, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
    {n : ℕ} (S : Fin n → EvenBimod N) :
    ∃ X : EvenBimod N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.obj.toModuleCat ∧
      ∀ i, ¬ Nonempty (X ≅ S i) := by
  have hN : IsSimpleRing N := inferInstance
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  by_contra hcon
  push Not at hcon
  have hX : ∀ k : ℕ, ∃ X : EvenBimod N, Nonempty (X.obj.toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
        {TensorPowerSucc.mk N k (FreePower.tprod k fun _ => w)})) := fun k =>
    evenBimod_of_submodule_tensorPower N k.succPNat (hss k.succPNat)
      (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N k (FreePower.tprod k fun _ => w)})
  choose X hX using hX
  have hsimple : ∀ k, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (X k).obj.toModuleCat := fun k => by
    obtain ⟨e⟩ := hX k
    have := isSimpleModule_span_mk_tprod_const hN hΘ hΘ' hw hF₁ hF₂ hFw k
    exact IsSimpleModule.congr (N := ↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      {TensorPowerSucc.mk N k (FreePower.tprod k fun _ => w)})) e
  choose v hv using fun k => hcon (X k) (hsimple k)
  have key : ∀ k d : ℕ, d ≠ 0 → v (k + d) ≠ v k := by
    intro k d hd h
    obtain ⟨φ₁⟩ := hv (k + d)
    obtain ⟨φ₂⟩ := hv k
    rw [h] at φ₁
    obtain ⟨e₁⟩ := hX (k + d)
    obtain ⟨e₂⟩ := hX k
    exact not_nonempty_linearEquiv_span_mk_tprod_const_add hΘ hΘ' hw hF₁ hF₂ hFw k d
      (hout d hd) ⟨e₁.symm.trans ((Iso.toLinearEquiv (X := (X (k + d)).obj.toModuleCat)
        (Y := (X k).obj.toModuleCat)
        ((IsEvenBimodule N).ι.mapIso (φ₁ ≪≫ φ₂.symm))).trans e₂)⟩
  obtain ⟨j, k, hjk, hvjk⟩ := Finite.exists_ne_map_eq_of_infinite v
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact key j (d + 1) (Nat.succ_ne_zero d) (by rw [← add_assoc]; exact hvjk.symm)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact key k (d + 1) (Nat.succ_ne_zero d) (by rw [← add_assoc]; exact hvjk)

/-- When the even part has the fusion rules of the group with two elements, as for the
subfactors of index two below, the tensor powers `M_k` are semisimple bimodules. -/
theorem isSemisimpleModule_tensorPower_of_isOrderTwo {X : EvenBimod N} (hX : IsOrderTwo N X)
    (k : ℕ+) : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k) :=
  (forall_isSemisimpleModule_evenBimod_iff N).1 (fun Y => (hX.2.2.2 Y).1) k

end

/-! ### The even part of a subfactor of finite index -/

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
  (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)

attribute [local instance] Abelian.hasFiniteBiproducts

-- The ring structure of `N` seen as a subalgebra of `M` is found two instance problems deep.
set_option maxSynthPendingDepth 3

/-- The unit object of the even part of a subfactor `N ≤ M` is `N`, as the regular bimodule of
`N` seen as a subalgebra of `M`. -/
theorem evenPart_unit_obj : (𝟙_ (EvenPart N M hN hM hNM hfin)).obj =
    regularBimod ℂ (asSubalgebra N M) := rfl

/-- The tensor product of the even part of a subfactor is the tensor product of bimodules over
`N`. -/
theorem evenPart_tensor_obj (X Y : EvenPart N M hN hM hNM hfin) :
    (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

/-- The morphisms of the even part of a subfactor are the maps of bimodules over `N`. -/
theorem evenPart_hom_bijective (X Y : EvenPart N M hN hM hNM hfin) :
    Function.Bijective (fun f : X ⟶ Y => f.hom) :=
  evenBimod_hom_bijective _ X Y

set_option maxSynthPendingDepth 1 in
/-- The even part of a subfactor `N ≤ M` has an object whose bimodule is `M` itself, on which
`a ⊗ₜ op b` acts as `m ↦ a * m * b` for `a`, `b` in `N`. -/
theorem exists_evenPart_addEquiv :
    ∃ (X : EvenPart N M hN hM hNM hfin) (e : M.toSubalgebra ≃+ X.obj.toModuleCat),
      ∀ (a b : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (m : M.toSubalgebra),
        (a ⊗ₜ[ℂ] op b) • e m = e (a * m * b) :=
  exists_evenBimod_addEquiv _

/-- The objects of the even part of a subfactor `N ≤ M` are the direct summands of the finite
direct sums of tensor powers of `M` over `N`: a bimodule over `N` is the bimodule of an object of
the even part exactly when it is a retract of a direct sum, over a finite index type, of tensor
powers `M ⊗ (M ⊗ ⋯ (M ⊗ N))`. -/
theorem evenPart_obj_iff_retract (X : BimodCatB ℂ (asSubalgebra N M)) :
    (∃ Y : EvenPart N M hN hM hNM hfin, Y.obj = X) ↔ ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ),
      Nonempty (Retract X (⨁ fun i =>
        (fun Y : BimodCatB ℂ (asSubalgebra N M) => inclusionBimodule (asSubalgebra N M) ⊗ Y)^[a i]
          (𝟙_ (BimodCatB ℂ (asSubalgebra N M))))) :=
  inEvenBimod_iff_retract _ X

/-- The tensor powers `M_k = M ⊗_N ⋯ ⊗_N M` of a subfactor `N ≤ M`, whose irreducible
sub-bimodules label the vertices of the principal graph, are bimodules of its even part. -/
theorem evenPart_tensorPower (k : ℕ+) :
    ∃ X : EvenPart N M hN hM hNM hfin,
      Nonempty (X.obj.toModuleCat ≃ₗ[↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ]
        TensorPower (asSubalgebra N M) k) :=
  evenBimod_tensorPower _ k

/-- The tensor powers `M_k = M ⊗_N ⋯ ⊗_N M` of a subfactor `N ≤ M` of finite index are semisimple
bimodules over `N`. -/
theorem isSemisimpleModule_tensorPower_of_jonesIndex_ne_top (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (k : ℕ+) :
    IsSemisimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ)
      (TensorPower (asSubalgebra N M) k) :=
  ((isSchurSemisimple_tensorPowerSucc N M hN hM hNM hfin).1 k.natPred).1

/-- **The even part of a subfactor of finite index is semisimple.** Every object of the even
part of a subfactor `N ≤ M` of finite index, of any depth, is a semisimple bimodule over `N`: a
direct sum of simple bimodules. -/
theorem evenPart_isSemisimpleModule (X : EvenPart N M hN hM hNM hfin) :
    IsSemisimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ) X.obj.toModuleCat :=
  (forall_isSemisimpleModule_evenBimod_iff _).2
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin) X

/-- The objects of the even part of a subfactor `N ≤ M` of finite index are the bimodules over
`N` that embed in a finite direct sum of tensor powers of `M` over `N`. -/
theorem evenPart_obj_iff_exists_mono (X : BimodCatB ℂ (asSubalgebra N M)) :
    (∃ Y : EvenPart N M hN hM hNM hfin, Y.obj = X) ↔ ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ)
      (f : X ⟶ ⨁ fun i =>
        (fun Y : BimodCatB ℂ (asSubalgebra N M) => inclusionBimodule (asSubalgebra N M) ⊗ Y)^[a i]
          (𝟙_ (BimodCatB ℂ (asSubalgebra N M)))), Mono f :=
  inEvenBimod_iff_of_isSemisimpleModule _
    (powerBimod.isSemisimpleModule_iterate _ fun j =>
      isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin j.succPNat) X

/-- A simple object of the even part of a subfactor `N ≤ M` of finite index, in the sense of
categories, is an object whose bimodule is a simple bimodule over `N`. -/
theorem evenPart_simple_iff (X : EvenPart N M hN hM hNM hfin) :
    Simple X ↔
      IsSimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ) X.obj.toModuleCat := by
  have := isEvenBimodule_isStableUnderRetracts (asSubalgebra N M)
  exact simple_bimodClass_iff (IsEvenBimodule (asSubalgebra N M))
    (fun Y hY => evenPart_isSemisimpleModule N M hN hM hNM hfin ⟨Y, hY⟩) X

/-- **The simple objects of the even part are the simple bimodules contained in the tensor
powers.** For a subfactor `N ≤ M` of finite index, a bimodule over `N` is the bimodule of a
simple object of the even part exactly when it is isomorphic to a simple sub-bimodule of one of
the tensor powers `M_k = M ⊗_N ⋯ ⊗_N M`, `k ≥ 1`. -/
theorem evenPart_simple_iff_submodule_tensorPower (X : BimodCatB ℂ (asSubalgebra N M)) :
    (∃ Y : EvenPart N M hN hM hNM hfin, Simple Y ∧ Y.obj = X) ↔
      ∃ (k : ℕ+) (S : Submodule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ)
        (TensorPower (asSubalgebra N M) k)),
        IsSimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ) S ∧
          Nonempty (X.toModuleCat ≃ₗ[↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ] S) := by
  refine Iff.trans ?_ (exists_evenBimod_isSimpleModule_iff _
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin) X)
  exact exists_congr fun Y => and_congr_left fun _ => evenPart_simple_iff N M hN hM hNM hfin Y

/-- The conditional expectation and a Pimsner–Popa basis of a subfactor `N ≤ M` of finite index,
as algebraic data: a linear map `E` of `M` into `N` that commutes with the multiplications by
`N` on both sides, and finitely many elements `b j`, `bs j` of `M` with
`x = ∑ j, b j * E (bs j * x) = ∑ j, E (x * b j) * bs j` for all `x` in `M`. -/
theorem exists_expectation_dualBasis (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra) (n : ℕ) (b bs : Fin n → ↥M.toSubalgebra),
      (∀ x, E x ∈ asSubalgebra N M) ∧ (∀ a ∈ asSubalgebra N M, ∀ x, E (a * x) = a * E x) ∧
        (∀ a ∈ asSubalgebra N M, ∀ x, E (x * a) = E x * a) ∧
          (∀ x, ∑ j, b j * E (bs j * x) = x) ∧ ∀ x, ∑ j, E (x * b j) * bs j = x := by
  obtain ⟨τ, E₀, n, b₀, r, -, -, -, -, -, -, E, b, bs, tr, -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  exact ⟨E, n, b, bs, hEN, hEl, hEr, hb, hbs⟩

/-- The centre of a factor `N`, seen as a subalgebra of `M`, is `ℂ`. -/
theorem exists_eq_smul_one_of_forall_mul_comm (hN : N.IsIIOneFactor) (hNM : N ≤ M)
    (z : ↥(asSubalgebra N M)) (hz : ∀ a : ↥(asSubalgebra N M), a * z = z * a) :
    ∃ c : ℂ, z = c • (1 : ↥(asSubalgebra N M)) := by
  have hcomm : ((z : ↥M.toSubalgebra) : H →L[ℂ] H) ∈ N.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact congrArg (fun w : ↥(asSubalgebra N M) => ((w : ↥M.toSubalgebra) : H →L[ℂ] H))
      (hz ⟨⟨g, hNM hg⟩, hg⟩)
  obtain ⟨c, hcz⟩ := hN.1 _ z.2 hcomm
  exact ⟨c, Subtype.ext (Subtype.ext hcz)⟩

/-- **The even part of a subfactor of finite index is a semisimple tensor category.** For a
subfactor `N ≤ M` of finite index, of any depth, the even part is a tensor category over `ℂ`:
it is abelian with finite-dimensional spaces of maps and objects of finite length, every object
has a left and a right dual, the tensor product is bilinear, and the endomorphisms of the unit
object `N` are the scalars. It is semisimple: each of its objects is a direct sum of simple
objects. -/
theorem evenPart_isTensor_and_isSemisimple :
    TensorCat.IsTensor ℂ (EvenPart N M hN hM hNM hfin) ∧
      TensorCat.IsSemisimple (EvenPart N M hN hM hNM hfin) := by
  obtain ⟨E, n, b, bs, hEN, hEl, hEr, hb, hbs⟩ := exists_expectation_dualBasis N M hN hM hNM hfin
  have hsimple : IsSimpleRing ↥M.toSubalgebra := hM.isSimpleRing
  have := isEvenBimodule_isClosedUnderFiniteProducts (asSubalgebra N M)
  have := isEvenBimodule_isStableUnderRetracts (asSubalgebra N M)
  exact isTensor_isSemisimple_bimodClass (asSubalgebra N M) (IsEvenBimodule (asSubalgebra N M))
    (fun X hX => (inEvenBimod_iff_retract _ X).1 ((inEvenBimod_iff _ X).2 hX))
    ((inEvenBimod_iff _ _).1 (inEvenBimod_inclusionBimodule _)) hEN hEl hEr b bs hb hbs
    (isSchurSemisimple_tensorPowerSucc N M hN hM hNM hfin).1
    (exists_eq_smul_one_of_forall_mul_comm N M hN hNM)

/-- The even part of a subfactor `N ≤ M` of finite index, of any depth, is a tensor category
over `ℂ`. -/
theorem evenPart_isTensor : TensorCat.IsTensor ℂ (EvenPart N M hN hM hNM hfin) :=
  (evenPart_isTensor_and_isSemisimple N M hN hM hNM hfin).1

/-- The even part of a subfactor `N ≤ M` of finite index is a semisimple category: each of its
objects is a direct sum of simple objects. -/
theorem evenPart_isSemisimple : TensorCat.IsSemisimple (EvenPart N M hN hM hNM hfin) :=
  (evenPart_isTensor_and_isSemisimple N M hN hM hNM hfin).2

/-- Every object of the even part of a subfactor `N ≤ M` of finite index is the direct sum of
finitely many simple objects of the even part. -/
theorem evenPart_exists_bicone_simple (X : EvenPart N M hN hM hNM hfin) :
    ∃ (n : ℕ) (S : Fin n → EvenPart N M hN hM hNM hfin) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  have h1 := evenPart_isTensor N M hN hM hNM hfin
  have h2 := evenPart_isSemisimple N M hN hM hNM hfin
  exact TensorCat.exists_bicone_simple ℂ X

/-- **Schur's lemma.** Every endomorphism of a simple object of the even part of a subfactor
`N ≤ M` of finite index is a scalar multiple of the identity. -/
theorem evenPart_end_simple (X : EvenPart N M hN hM hNM hfin) (hX : Simple X) (f : X ⟶ X) :
    ∃ z : ℂ, f = z • 𝟙 X := by
  have hs : Simple X.obj :=
    (simple_iff_isSimpleModule' X.obj.toModuleCat).2
      ((evenPart_simple_iff N M hN hM hNM hfin X).1 hX)
  obtain ⟨z, hz⟩ := exists_eq_smul_id_of_simple_of_summandOfPowers (asSubalgebra N M)
    (fun j => ((isSchurSemisimple_tensorPowerSucc N M hN hM hNM hfin).1 j).2.2)
    ((inEvenBimod_iff_retract _ X.obj).1 ⟨X, rfl⟩) hs f.hom
  exact ⟨z, ObjectProperty.hom_ext _ hz⟩

/-- **Duals.** Every object of the even part of a subfactor `N ≤ M` of finite index has a right
dual and a left dual in the even part. -/
theorem evenPart_rigid : Nonempty (RigidCategory (EvenPart N M hN hM hNM hfin)) :=
  (evenPart_isTensor N M hN hM hNM hfin).rigid

/-- The spaces of maps of the even part of a subfactor `N ≤ M` of finite index are
finite dimensional, and the endomorphisms of the unit object `N` are the scalars. -/
theorem evenPart_finite_hom_and_end_unit :
    (∀ X Y : EvenPart N M hN hM hNM hfin, Module.Finite ℂ (X ⟶ Y)) ∧
      Function.Bijective (algebraMap ℂ (End (𝟙_ (EvenPart N M hN hM hNM hfin)))) :=
  ⟨fun X Y => (evenPart_isTensor N M hN hM hNM hfin).finite_hom X Y,
    (evenPart_isTensor N M hN hM hNM hfin).unit_end⟩

/-- **The generating object is its own dual.** In the even part of a subfactor `N ≤ M` of finite
index, the object whose bimodule is `M` has an exact pairing with itself: the evaluation is
`[x ⊗ y] ↦ E (x * y)` for the conditional expectation `E`, and the coevaluation is
`1 ↦ ∑ j, [b j ⊗ bs j]` for a Pimsner–Popa basis. -/
theorem exists_evenPart_exactPairing_self :
    ∃ X : EvenPart N M hN hM hNM hfin, X.obj = inclusionBimodule (asSubalgebra N M) ∧
      Nonempty (ExactPairing X X) := by
  obtain ⟨E, n, b, bs, hEN, hEl, hEr, hb, hbs⟩ := exists_expectation_dualBasis N M hN hM hNM hfin
  let _ : ExactPairing (inclusionBimodule (asSubalgebra N M))
      (inclusionBimodule (asSubalgebra N M)) :=
    subalgebraBimod.exactPairing (asSubalgebra N M) hEN hEl hEr b bs hb hbs
  exact ⟨⟨inclusionBimodule (asSubalgebra N M),
      (inEvenBimod_iff _ _).1 (inEvenBimod_inclusionBimodule _)⟩, rfl,
    ⟨(IsEvenBimodule (asSubalgebra N M)).exactPairingFullSubcategory _ _⟩⟩

/-- **Finite depth.** The even part of a subfactor `N ≤ M` of finite index and of finite depth,
that is, with a finite principal graph, is a fusion category. -/
theorem isFusion_evenPart_of_isFiniteDepth (hfd : IsFiniteDepth (asSubalgebra N M)) :
    TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin) := by
  obtain ⟨E, n, b, bs, hEN, hEl, hEr, hb, hbs⟩ := exists_expectation_dualBasis N M hN hM hNM hfin
  have hsimple : IsSimpleRing ↥M.toSubalgebra := hM.isSimpleRing
  have := isEvenBimodule_isClosedUnderFiniteProducts (asSubalgebra N M)
  have := isEvenBimodule_isStableUnderRetracts (asSubalgebra N M)
  exact isFusion_bimodClass (asSubalgebra N M) (IsEvenBimodule (asSubalgebra N M))
    (fun X hX => (inEvenBimod_iff_retract _ X).1 ((inEvenBimod_iff _ X).2 hX))
    ((inEvenBimod_iff _ _).1 (inEvenBimod_inclusionBimodule _)) hEN hEl hEr b bs hb hbs
    (isSchurSemisimple_tensorPowerSucc N M hN hM hNM hfin).1
    (exists_eq_smul_one_of_forall_mul_comm N M hN hNM) hfd

/-- The `N`-`N` vertices of the principal graph of a subfactor `N ≤ M` of finite index are simple
objects of its even part: for every labelling that exhibits a pointed graph as the principal
graph, the bimodule that labels an `N`-`N` vertex is the bimodule of a simple object of the even
part. -/
theorem evenPart_of_vertex {V : Type*} {Γ : PointedGraph V}
    {L : V → Label (asSubalgebra N M) (asSubalgebra N M)}
    (hL : IsLabelling (asSubalgebra N M) (asSubalgebra N M) Γ L)
    (v : V) (S : SubBimodule (asSubalgebra N M) (asSubalgebra N M) (asSubalgebra N M))
    (hv : L v = Sum.inl S) :
    ∃ X : EvenPart N M hN hM hNM hfin,
      IsSimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ) X.obj.toModuleCat ∧
        Nonempty (X.obj.toModuleCat ≃ₗ[↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ] S.2) :=
  evenBimod_of_vertex _ hL
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin) v S hv

/-- The simple objects of the even part of a subfactor `N ≤ M` of finite index are the `N`-`N`
vertices of its principal graph: for every labelling that exhibits a pointed graph as the
principal graph, every simple object of the even part is isomorphic to the bimodule that labels
exactly one `N`-`N` vertex. -/
theorem existsUnique_vertex_of_isSimpleModule_evenPart {V : Type*} {Γ : PointedGraph V}
    {L : V → Label (asSubalgebra N M) (asSubalgebra N M)}
    (hL : IsLabelling (asSubalgebra N M) (asSubalgebra N M) Γ L)
    (X : EvenPart N M hN hM hNM hfin)
    (hX : IsSimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ)
      X.obj.toModuleCat) :
    ∃! v, ∃ S : SubBimodule (asSubalgebra N M) (asSubalgebra N M) (asSubalgebra N M),
      L v = Sum.inl S ∧
        Nonempty (X.obj.toModuleCat ≃ₗ[↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ] S.2) :=
  existsUnique_vertex_of_isSimpleModule _ hL
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin) X hX

/-- The principal graph and the simple objects. A subfactor `N ≤ M` of finite index has a
principal graph: a pointed graph with a labelling of its vertices by the irreducible
sub-bimodules of the tensor powers, the base vertex being labelled by `N`. The bimodules that
label its `N`-`N` vertices are, up to isomorphism, the bimodules of simple objects of the even
part, and every simple object of the even part is isomorphic, as a bimodule, to the label of
exactly one `N`-`N` vertex. -/
theorem exists_isLabelling_evenPart :
    ∃ (V : Type u) (Γ : PointedGraph V)
      (L : V → Label (asSubalgebra N M) (asSubalgebra N M)),
      IsLabelling (asSubalgebra N M) (asSubalgebra N M) Γ L ∧
      (L Γ.base).Iso (Sum.inl (unitSubBimodule (asSubalgebra N M) (asSubalgebra N M)
        (asSubalgebra N M))) ∧
      (∀ (v : V) (S : SubBimodule (asSubalgebra N M) (asSubalgebra N M) (asSubalgebra N M)),
        L v = Sum.inl S → ∃ X : EvenPart N M hN hM hNM hfin, Simple X ∧
          Nonempty (X.obj ≅ SubBimodule.obj S)) ∧
      ∀ X : EvenPart N M hN hM hNM hfin, Simple X →
        ∃! v, ∃ S : SubBimodule (asSubalgebra N M) (asSubalgebra N M) (asSubalgebra N M),
          L v = Sum.inl S ∧ Nonempty (X.obj ≅ SubBimodule.obj S) := by
  obtain ⟨V, Γ, hΓ⟩ := (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM hfin).1
  obtain ⟨-, L, hL, hbase⟩ := hΓ
  obtain ⟨h₁, h₂⟩ := vertex_iso_evenBimod _ hL
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin)
  exact ⟨V, Γ, L, hL, hbase,
    fun v S hv => (h₁ v S hv).imp fun X h =>
      ⟨(evenPart_simple_iff N M hN hM hNM hfin X).2 h.1, h.2⟩,
    fun X hX => h₂ X ((evenPart_simple_iff N M hN hM hNM hfin X).1 hX)⟩

/-- A subfactor `N ≤ M` of finite index and of finite depth has an even part with finitely many
simple objects up to isomorphism. -/
theorem evenPart_finite_simple_of_isFiniteDepth (hfd : IsFiniteDepth (asSubalgebra N M)) :
    ∃ (n : ℕ) (S : Fin n → EvenPart N M hN hM hNM hfin), ∀ X : EvenPart N M hN hM hNM hfin,
      IsSimpleModule (↥(asSubalgebra N M) ⊗[ℂ] (↥(asSubalgebra N M))ᵐᵒᵖ) X.obj.toModuleCat →
        ∃ i, Nonempty (X ≅ S i) :=
  finite_simple_of_isFiniteDepth _ hfd
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin)

/-- A partial converse: if the even part of a subfactor `N ≤ M` of finite index is a fusion
category, then the principal graph has finitely many `N`-`N` vertices. For every labelling that
exhibits a pointed graph as the principal graph, the vertices labelled by bimodules over `N`
form a finite set: they are simple objects of the even part, no two of them isomorphic. -/
theorem finite_vertices_of_isFusion_evenPart {V : Type*} {Γ : PointedGraph V}
    {L : V → Label (asSubalgebra N M) (asSubalgebra N M)}
    (hL : IsLabelling (asSubalgebra N M) (asSubalgebra N M) Γ L)
    (hF : TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin)) :
    {v : V | ∃ S : SubBimodule (asSubalgebra N M) (asSubalgebra N M) (asSubalgebra N M),
      L v = Sum.inl S}.Finite := by
  obtain ⟨n, S, -, hcov⟩ := hF.finite_simples
  exact finite_vertices_of_finite_simple _ hL
    (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin) S
    fun X hX => hcov X ((evenPart_simple_iff N M hN hM hNM hfin X).2 hX)

set_option maxSynthPendingDepth 1 in
/-- Finite index: every object of the even part of a subfactor `N ≤ M` of finite index is
finitely generated as a left module over `N`, as `M` itself is. -/
theorem exists_left_generators_of_evenPart (X : EvenPart N M hN hM hNM hfin) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X.obj.toModuleCat), ∀ y : X.obj.toModuleCat,
      ∃ a : ι → Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
        y = ∑ i, (a i ⊗ₜ[ℂ]
          (1 : (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))ᵐᵒᵖ)) • x i := by
  have hbasis := not_not.1 fun h =>
    hfin (VonNeumannAlgebra.IndexSanity.jonesIndex_eq_top_iff.2 h)
  obtain ⟨-, n, b, f, hb, hf, -, -, hsum⟩ := hbasis
  exact exists_left_generators_of_evenBimod _ (fun i => (⟨b i, hb i⟩ : M.toSubalgebra))
    (fun m => ⟨fun i => ⟨⟨f i m, hNM (hf i m m.2)⟩, hf i m m.2⟩,
      Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (hsum m m.2).symm)⟩) X

/-- A bimodule over `N` outside the even part of a subfactor `N ≤ M` of finite index: the direct
sum of countably many copies of the unit bimodule `N` is not the bimodule of an object of the
even part. -/
theorem not_evenPart_finsupp :
    ¬ ∃ Y : EvenPart N M hN hM hNM hfin, Y.obj =
      ModuleCat.of (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
          (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))ᵐᵒᵖ)
        (ℕ →₀ regularBimod ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) := by
  rintro ⟨⟨Y, hY⟩, hY'⟩
  change Y = _ at hY'
  subst hY'
  have := hM.isSimpleRing
  exact not_isLeftFinite_finsupp
    (exists_left_generators_of_evenPart N M hN hM hNM hfin ⟨_, hY⟩)

end

/-! ### Examples: the trivial subfactor and subfactors of index two -/

set_option maxSynthPendingDepth 3 in
/-- The trivial subfactor `M ≤ M` of a factor `M` of type II₁, which has index one: every object
of its even part is semisimple, and the only simple one, up to isomorphism, is the unit
object. -/
theorem evenPart_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (hM : M.IsIIOneFactor) :
    VonNeumannAlgebra.jonesIndex M M = 1 ∧
      ∀ (hfin : VonNeumannAlgebra.jonesIndex M M ≠ ⊤) (X : EvenPart M M hM hM le_rfl hfin),
        IsSemisimpleModule (↥(asSubalgebra M M) ⊗[ℂ] (↥(asSubalgebra M M))ᵐᵒᵖ)
            X.obj.toModuleCat ∧
          (IsSimpleModule (↥(asSubalgebra M M) ⊗[ℂ] (↥(asSubalgebra M M))ᵐᵒᵖ)
            X.obj.toModuleCat → Nonempty (X ≅ 𝟙_ (EvenPart M M hM hM le_rfl hfin))) := by
  refine ⟨VonNeumannAlgebra.IndexSanity.jonesIndex_self hM.2.2, fun hfin X => ?_⟩
  have := hM.isSimpleRing_comap (le_refl M)
  obtain ⟨h1, h2⟩ := evenBimod_of_central_generators (asSubalgebra M M)
    (fun _ : Unit => (1 : M.toSubalgebra)) (fun _ a => by rw [one_mul, mul_one])
    (fun m => ⟨fun _ => ⟨m, m.2⟩, by simp⟩) X
  exact ⟨h1, fun hX => (h2 hX).map fun e => ObjectProperty.isoMk _ e⟩

/-- The even part of the trivial subfactor `M ≤ M` of a factor `M` of type II₁ is a fusion
category. -/
theorem isFusion_evenPart_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (hM : M.IsIIOneFactor)
    (hfin : VonNeumannAlgebra.jonesIndex M M ≠ ⊤) :
    TensorCat.IsFusion ℂ (EvenPart M M hM hM le_rfl hfin) :=
  isFusion_evenPart_of_isFiniteDepth M M hM hM le_rfl hfin
    ⟨Fin 2, inferInstance, _, isPrincipalGraph_self_of_isIIOneFactor M hM⟩

/-- The even part of the fixed points of an automorphism of order two. Let `Λ` be a subgroup of
index two of a group `G` such that every nontrivial element of `G` has infinitely many conjugates
under `Λ`, and let `N` be the fixed points of the automorphism of the von Neumann algebra `M` of
`G` that changes the sign of the translations by the elements outside `Λ`. Then `N ≤ M` is a
subfactor of type II₁ of finite index, and its even part has the fusion rules of the group with
two elements. -/
theorem evenPart_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ∃ (hN : (GroupVonNeumann.fixedVN Λ).IsIIOneFactor)
      (hM : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsIIOneFactor)
      (hfin : VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN Λ)
        (GroupVonNeumann.groupVN (⊤ : Subgroup G)) ≠ ⊤)
      (X : EvenPart (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) hN hM
        (GroupVonNeumann.fixedVN_le Λ) hfin), IsOrderTwo _ X := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  have hN := GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC
  have := GroupVonNeumann.isSimpleRing_comap_fixedVN Λ hN
  obtain ⟨X, -, hX⟩ := evenBimod_of_normalizing_unit _ u h3 h4 h5 h6 h7
  obtain ⟨g₀, hg₀, hg₀1⟩ := hne
  refine ⟨hN, GroupVonNeumann.isIIOneFactor_groupVN ⊤ ⟨g₀, Subgroup.mem_top _, hg₀1⟩
    (fun g _ hg1 => (hICC g hg1).mono (by
      rintro k ⟨h, -, e⟩
      exact ⟨h, Subgroup.mem_top _, e⟩)), ?_, X, hX⟩
  rw [VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN Λ h2 hg]
  exact ENNReal.ofNat_ne_top

/-- A hyperfinite subfactor of index two and of finite depth, and its even part. In the von
Neumann algebra `M` of the group of finitary permutations of `ℕ`, which is a hyperfinite factor
of type II₁, let `N` be the fixed points of the automorphism of order two that changes the sign
of the translations by the odd permutations. Then `N` is a factor of type II₁ of index
`[M : N] = 2` and of finite depth, and its even part has the fusion rules of the group with two
elements: it is semisimple with two simple objects up to isomorphism, the unit object and an
object whose tensor square is the unit object. -/
theorem exists_isHyperfinite_evenPart :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        IsFiniteDepth (asSubalgebra N M) ∧
        ∃ X : EvenPart N M hN hM hNM hfin, IsOrderTwo _ X := by
  have h2 : ∀ a b : ↥GroupVonNeumann.finitaryPerm, a ∉ GroupVonNeumann.evenFinitaryPerm →
      b ∉ GroupVonNeumann.evenFinitaryPerm → a * b ∈ GroupVonNeumann.evenFinitaryPerm :=
    fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb
  have hg := GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide)
  obtain ⟨h3, -⟩ := isPrincipalGraph_fixedVN GroupVonNeumann.evenFinitaryPerm h2 hg
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  obtain ⟨hN, hM, hfin, X, hX⟩ := evenPart_fixedVN GroupVonNeumann.evenFinitaryPerm h2 hg
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm,
    GroupVonNeumann.groupVN ⊤, hN, hM, GroupVonNeumann.fixedVN_le _, hfin,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN _ h2 hg, ⟨Fin 3, inferInstance, _, h3⟩,
    X, hX⟩

/-- A hyperfinite subfactor of index two whose even part is a fusion category: the fixed points
of the automorphism of order two of the von Neumann algebra of the group of finitary
permutations of `ℕ` that changes the sign of the translations by the odd permutations. -/
theorem exists_isHyperfinite_isFusion_evenPart :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin) := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hhyp, hidx, hfd, -⟩ :=
    exists_isHyperfinite_evenPart
  exact ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hhyp, hidx,
    isFusion_evenPart_of_isFiniteDepth N M hN hM hNM hfin hfd⟩

set_option maxSynthPendingDepth 3 in
/-- A subfactor of index four whose even part is a semisimple tensor category but not a fusion
category. In the affine group of the rational line let `Λ` be the normal subgroup of the maps
`x ↦ a x + b` whose ratio `a` has `2`-adic valuation `0`, and let `θ` be the automorphism of the
factor `L(Λ)` of type II₁ given by conjugation with the left translation by the homothety of
ratio `2`; no power of `θ` is inner. The image `N` of the inclusion `x ↦ diag(x, θ(x))` of `L(Λ)`
in the `2 × 2` matrices `M` over `L(Λ)` is a subfactor of type II₁ of index `4`. Its even part
is a tensor category and is semisimple, but no finite list of its objects contains every simple
object up to isomorphism, so it is not a fusion category. -/
theorem exists_isIIOneFactor_evenPart_not_isFusion :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), VonNeumannAlgebra.jonesIndex N M = 4 ∧
        TensorCat.IsTensor ℂ (EvenPart N M hN hM hNM hfin) ∧
        TensorCat.IsSemisimple (EvenPart N M hN hM hNM hfin) ∧
        (∀ (n : ℕ) (S : Fin n → EvenPart N M hN hM hNM hfin),
          ∃ X : EvenPart N M hN hM hNM hfin, Simple X ∧ ∀ i, ¬ Nonempty (X ≅ S i)) ∧
        ¬ TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin) := by
  obtain ⟨N, M, hN, hM, hNM, hidx, Θ, w, F, hΘ, hΘ', hw, hF₁, hF₂, hFw, hout⟩ :=
    GroupVonNeumann.exists_twist_groupVN_valAffine
  have hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  have hsr : IsSimpleRing ↥(asSubalgebra N M) := hN.isSimpleRing_comap hNM
  have key : ∀ (n : ℕ) (S : Fin n → EvenPart N M hN hM hNM hfin),
      ∃ X : EvenPart N M hN hM hNM hfin, Simple X ∧ ∀ i, ¬ Nonempty (X ≅ S i) := fun n S => by
    obtain ⟨X, hX, hXS⟩ := exists_simple_not_iso_of_twist (asSubalgebra N M) Θ hΘ hΘ' w hw F hF₁
      hF₂ hFw hout (isSemisimpleModule_tensorPower_of_jonesIndex_ne_top N M hN hM hNM hfin) S
    exact ⟨X, (evenPart_simple_iff N M hN hM hNM hfin X).2 hX, hXS⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, hN, hM, hNM, hfin, hidx,
    evenPart_isTensor N M hN hM hNM hfin, evenPart_isSemisimple N M hN hM hNM hfin, key,
    fun hF => ?_⟩
  obtain ⟨n, S, -, hcov⟩ := hF.finite_simples
  obtain ⟨X, hX, hXS⟩ := key n S
  obtain ⟨i, hi⟩ := hcov X hX
  exact hXS i hi

set_option maxSynthPendingDepth 3 in
/-- The trivial subfactor of a hyperfinite factor. There is a hyperfinite factor `M` of type II₁
such that the even part of the trivial subfactor `M ≤ M` has an object whose bimodule is the
direct sum of two copies of the unit bimodule `M`: here `M` is the von Neumann algebra of the
group of finitary permutations of `ℕ`. -/
theorem exists_isHyperfinite_evenPart_self :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (hM : M.IsIIOneFactor)
      (hfin : VonNeumannAlgebra.jonesIndex M M ≠ ⊤), M.IsHyperfiniteB ∧
        ∃ Y : EvenPart M M hM hM le_rfl hfin,
          Y.obj = (𝟙_ (BimodCatB ℂ (asSubalgebra M M)) ⊞ 𝟙_ (BimodCatB ℂ (asSubalgebra M M))) := by
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_top_finitaryPerm
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, GroupVonNeumann.groupVN ⊤, hM,
    (VonNeumannAlgebra.IndexSanity.jonesIndex_self hM.2.2).trans_ne ENNReal.one_ne_top,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    inEvenBimod_biprod _ (inEvenBimod_regularBimod _) (inEvenBimod_regularBimod _)⟩

/-! ### Crossed products by a finite group -/

section

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- The even part has the fusion rules of the group `G`, with the objects `X g` as the elements
of the group: `X 1` is the unit object, `X g ⊗ X h` is isomorphic to `X (g * h)`, each `X g` is
simple, different elements give non-isomorphic objects, every object of the even part is
semisimple, and every simple object is isomorphic to one of the `X g`. -/
def IsGroupLike {G : Type} [Group G] (X : G → EvenBimod N) : Prop :=
  Nonempty (X 1 ≅ 𝟙_ (EvenBimod N)) ∧ (∀ g h, Nonempty (X g ⊗ X h ≅ X (g * h))) ∧
    (∀ g, IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) (X g).obj.toModuleCat) ∧
    (∀ g h, Nonempty (X g ≅ X h) → g = h) ∧
    ∀ Y : EvenBimod N, IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) Y.obj.toModuleCat ∧
      (IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) Y.obj.toModuleCat → ∃ g, Nonempty (Y ≅ X g))

/-- A crossed product by a finite group. Let `N` be a simple ring with trivial centraliser in
`M`, and let `u g` be units of `M`, multiplicative in the element `g` of the finite group `G`,
that normalise `N`, with `M` the direct sum of the left `N`-modules `N u g`. Then the even part
has the fusion rules of the group: its simple objects are, up to isomorphism, the bimodules
`X g`, one for each element of the group, where `X g` is `N` with the right action twisted by the
conjugation with `u g`; they are pairwise different, `X g ⊗ X h` is `X (g * h)`, and every object
of the even part is semisimple. There are as many simple objects as the group has elements. -/
theorem evenBimod_of_normalizing_units [IsSimpleRing N] {G : Type} [Group G] [Fintype G]
    (u : G →* Mˣ) (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : k, m = c • (1 : M)) :
    ∃ (σ : G → N ≃ₐ[k] N) (X : G → EvenBimod N),
      (∀ g (a : N), (σ g a : M) = ↑(u g) * a * ↑(u g)⁻¹) ∧
        (∀ g, (X g).obj = algBimod (AlgHom.id k N) (σ g : N →ₐ[k] N)) ∧ IsGroupLike N X := by
  classical
  have hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N := fun g n hn => by
    have h := hu g⁻¹ n hn
    rwa [map_inv, inv_inv] at h
  let σ : G → N ≃ₐ[k] N := fun g => conjAlgEquiv N (u g) (hu g) (hu' g)
  have hσu : ∀ g (a : N), (↑(u g) : M) * a = σ g a * ↑(u g) := fun g a => by
    show _ = (↑(u g) * a * ↑(u g)⁻¹ : M) * ↑(u g)
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hσmul : ∀ g h, σ (g * h) = σ g * σ h := fun g h => AlgEquiv.ext fun a => Subtype.ext (by
    show (↑(u (g * h)) : M) * a * ↑(u (g * h))⁻¹ = ↑(u g) * (↑(u h) * a * ↑(u h)⁻¹) * ↑(u g)⁻¹
    rw [map_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc])
  have hσ1 : σ 1 = 1 := AlgEquiv.ext fun a => Subtype.ext (by
    show (↑(u 1) : M) * a * ↑(u 1)⁻¹ = a
    rw [map_one, inv_one, Units.val_one, one_mul, mul_one])
  -- the automorphisms `σ g` form a submonoid
  let S : Submonoid (N ≃ₐ[k] N) :=
    { carrier := Set.range σ
      mul_mem' := by
        rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨g * h, hσmul g h⟩
      one_mem' := ⟨1, hσ1⟩ }
  have hgs : ∀ m : M, ∃ a : G → N, m = ∑ g, (a g : M) * ↑(u g) := fun m => by
    obtain ⟨a, ha, rfl⟩ := hdec m
    exact ⟨fun g => ⟨a g, ha g⟩, rfl⟩
  have hMss : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ) (inclusionBimodule N).toModuleCat :=
    (isTwistedSpanned_inclusionBimodule N S (fun g => (↑(u g) : M)) σ (fun g => ⟨g, rfl⟩)
      hσu hgs).isSemisimpleModule
  have : Nontrivial M := Subtype.coe_injective.nontrivial (α := N)
  -- each twisted bimodule embeds in `M`
  have hX : ∀ g, InEvenBimod N (algBimod (AlgHom.id k N) (σ g : N →ₐ[k] N)) := fun g => by
    have hGs : IsSimpleModule (N ⊗[k] Nᵐᵒᵖ) (algBimod (AlgHom.id k N) (σ g : N →ₐ[k] N)) :=
      isSimpleModule_algBimod (σ g)
    have htc := isTwistedCentral_inclusionBimodule N (σ g) (↑(u g) : M) (hσu g)
    have hu0 : regularBimod.equiv k M (↑(u g) : M) ≠ 0 := fun h =>
      (u g).ne_zero ((regularBimod.equiv k M).injective (h.trans (map_zero _).symm))
    have hne : (twistedHom (σ g) (X := (inclusionBimodule N).toModuleCat) _ htc).hom ≠ 0 :=
      fun h => hu0 (by
        rw [← twistedHom_one (σ g) (X := (inclusionBimodule N).toModuleCat) _ htc, h]
        rfl)
    have hinj := (LinearMap.injective_or_eq_zero _).resolve_right hne
    have hmono : Mono (twistedHom (σ g) (X := (inclusionBimodule N).toModuleCat) _ htc) :=
      (ModuleCat.mono_iff_injective _).2 hinj
    exact @inEvenBimod_of_mono k _ M _ _ N
      (algBimod (AlgHom.id k N) (σ g : N →ₐ[k] N)) (inclusionBimodule N)
      (twistedHom (σ g) (X := (inclusionBimodule N).toModuleCat) _ htc) hmono hMss
      (inEvenBimod_inclusionBimodule N)
  choose X hXobj using hX
  refine ⟨σ, X, fun g a => rfl, hXobj, ?_, fun g h => ?_, fun g => ?_, fun g h => ?_, fun Y => ?_⟩
  · obtain ⟨e⟩ := nonempty_iso_algBimod_one (k := k) (A := N)
    refine ⟨ObjectProperty.isoMk _ ?_⟩
    show (X 1).obj ≅ regularBimod k N
    rw [hXobj 1, hσ1]
    exact e
  · refine ⟨ObjectProperty.isoMk _ ?_⟩
    show bimodTensor (A := N) (B := N) (C := N) (X g).obj (X h).obj ≅ (X (g * h)).obj
    rw [hXobj g, hXobj h, hXobj (g * h), hσmul g h]
    exact algBimod.twistIso (k := k) (σ g : N →ₐ[k] N) (σ h : N →ₐ[k] N)
  · rw [hXobj g]
    exact isSimpleModule_algBimod (σ g)
  · rintro ⟨e⟩
    by_contra hgh
    have e' : algBimod (AlgHom.id k N) (σ g : N →ₐ[k] N) ≅
        algBimod (AlgHom.id k N) (σ h : N →ₐ[k] N) :=
      eqToIso (hXobj g).symm ≪≫ (IsEvenBimodule N).ι.mapIso e ≪≫ eqToIso (hXobj h)
    obtain ⟨r, hr⟩ := (algBimod.equiv (AlgHom.id k N) (σ h : N →ₐ[k] N)).surjective
      (e'.hom.hom (algBimod.equiv (AlgHom.id k N) (σ g : N →ₐ[k] N) 1))
    have hr0 : r ≠ 0 := fun h0 => by
      have h1 : e'.hom.hom (algBimod.equiv (AlgHom.id k N) (σ g : N →ₐ[k] N) 1) = 0 := by
        rw [← hr, h0, map_zero]
      have h2 : algBimod.equiv (AlgHom.id k N) (σ g : N →ₐ[k] N) (1 : N) = 0 := by
        have := congrArg e'.inv.hom h1
        rwa [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e'.hom_inv_id,
          ModuleCat.hom_id, LinearMap.id_apply] at this
      exact one_ne_zero ((algBimod.equiv (AlgHom.id k N) _).injective
        (h2.trans (map_zero _).symm))
    have hrσ : ∀ a : N, r * σ h a = σ g a * r := fun a => by
      have h1 := (isTwistedCentral_algBimod_one (k := k) (σ g)).map e'.hom.hom a
      rw [← hr, algBimod.smul_equiv, algBimod.smul_equiv] at h1
      have h2 := (algBimod.equiv (AlgHom.id k N) (σ h : N →ₐ[k] N)).injective h1
      simpa using h2
    -- `(u g)⁻¹ r (u h)` commutes with `N`, so it is a scalar
    have hcomm : ∀ n ∈ N, (↑(u g)⁻¹ : M) * r * ↑(u h) * n = n * ((↑(u g)⁻¹ : M) * r * ↑(u h)) :=
      fun n hn => by
        have h1 := congrArg Subtype.val (hrσ ⟨n, hn⟩)
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul] at h1
        have h2 : (↑(u g)⁻¹ : M) * (σ g ⟨n, hn⟩ : M) = n * ↑(u g)⁻¹ := by
          show (↑(u g)⁻¹ : M) * (↑(u g) * n * ↑(u g)⁻¹) = n * ↑(u g)⁻¹
          rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
        rw [mul_assoc, hσu h ⟨n, hn⟩, ← mul_assoc, mul_assoc (↑(u g)⁻¹ : M), h1, ← mul_assoc, h2]
        simp only [mul_assoc]
    obtain ⟨z, hz⟩ := hcent _ hcomm
    have hz' : (r : M) * ↑(u h) = z • (↑(u g) : M) := by
      have := congrArg (fun t => (↑(u g) : M) * t) hz
      simpa [← mul_assoc] using this
    -- independence of the `u g`
    have h0 := hind (fun x => if x = h then (r : M) else if x = g then -(z • (1 : M)) else 0)
      (fun x => by
        by_cases hx : x = h
        · rw [if_pos hx]
          exact r.2
        · rw [if_neg hx]
          by_cases hx' : x = g
          · rw [if_pos hx']
            exact N.neg_mem (N.smul_mem N.one_mem z)
          · rw [if_neg hx']
            exact N.zero_mem)
      (by
        rw [Fintype.sum_eq_add h g (fun hh => hgh hh.symm) (fun x hx => by
          simp only [hx.1, hx.2, if_false, zero_mul])]
        simp only [if_true, if_neg hgh, hz']
        simp) h
    simp only [if_true] at h0
    exact hr0 (Subtype.ext h0)
  · obtain ⟨h1, h2⟩ := evenBimod_of_twisted_generators N S (fun g => (↑(u g) : M)) σ
      (fun g => ⟨g, rfl⟩) hσu hgs Y
    refine ⟨h1, fun hY => ?_⟩
    obtain ⟨τ, ⟨g, rfl⟩, ⟨e⟩⟩ := h2 hY
    exact ⟨g, ⟨ObjectProperty.isoMk _ (e.symm ≪≫ eqToIso (hXobj g).symm)⟩⟩

end

section

/-- The even part of a crossed product of a factor by a finite group. Let `π` be a homomorphism
from a group `G` onto a finite group `Q`, split by `r`, such that every nontrivial element of
`G` has infinitely many conjugates under the kernel of `π`, so that the von Neumann algebra
`M = L(G)` is the crossed product of the factor `N = L(ker π)` by `Q`. Then the even part of
`N` in `M` has the fusion rules of `Q`: as many simple objects as `Q` has elements, multiplying
like the elements of `Q`. -/
theorem evenBimod_groupVN_ker {G : Type*} [Group G] {Q : Type} [Group Q] [Fintype Q]
    (π : G →* Q) (r : Q →* G) (hr : ∀ q, π (r q) = q) (hne : ∃ g ∈ π.ker, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ π.ker, k = h * g * h⁻¹}.Infinite) :
    ∃ X : Q → EvenBimod (Subalgebra.comap
        (GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (GroupVonNeumann.groupVN π.ker).toSubalgebra),
      IsGroupLike _ X := by
  have hN : IsSimpleRing (Subalgebra.comap
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (GroupVonNeumann.groupVN π.ker).toSubalgebra) :=
    (GroupVonNeumann.isIIOneFactor_groupVN π.ker hne
      (fun g _ hg => hICC g hg)).isSimpleRing_comap (GroupVonNeumann.groupVN_mono le_top)
  obtain ⟨σ, X, -, -, hX⟩ := evenBimod_of_normalizing_units _
    (MonoidHom.mk' (fun q => GroupVonNeumann.leftRegularUnit (r q)) (fun a b => by
      rw [map_mul, GroupVonNeumann.leftRegularUnit_mul]))
    (fun q a ha => (GroupVonNeumann.leftRegularUnit_mul_mul_inv_mem π.ker (r q) (x := a) ha).1)
    (fun m => by
      obtain ⟨a, ha, -, h⟩ := GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit π.ker r
        (GroupVonNeumann.existsUnique_mul_inv_mem_ker_of_section π r hr) (Λ := ⊤) le_top
        (m := m) m.2
      exact ⟨a, ha, h⟩)
    (fun a ha h => GroupVonNeumann.eq_zero_of_sum_mul_leftRegularUnit_eq_zero π.ker r
      (GroupVonNeumann.existsUnique_mul_inv_mem_ker_of_section π r hr) a ha h)
    (GroupVonNeumann.exists_eq_smul_one_of_comm_comap_groupVN π.ker hICC)
  exact ⟨X, hX⟩

/-- A crossed product by the symmetric group on three letters. There are factors `N ≤ M` of
type II₁ on one Hilbert space, of index `[M : N] = 6`, whose even part has the fusion rules of
the symmetric group on three letters: six simple objects up to isomorphism, one for each
permutation, which multiply like the permutations; in particular each of them has an inverse for
the tensor product, the object of the inverse permutation. Here `M` is the von Neumann algebra of
the wreath product of the group of the permutations of `ℕ` by the symmetric group on three
letters and `N` that of the subgroup of the elements whose permutation of the three letters is
trivial. -/
theorem exists_isIIOneFactor_evenPart_perm_three :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), VonNeumannAlgebra.jonesIndex N M = 6 ∧
        ∃ X : Equiv.Perm (Fin 3) → EvenPart N M hN hM hNM hfin,
          IsGroupLike _ X ∧ ∀ g, Nonempty (X g ⊗ X g⁻¹ ≅ 𝟙_ _) := by
  have hN := GroupVonNeumann.isIIOneFactor_groupVN_of_le (le_refl (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker)
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_of_le le_top
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  obtain ⟨X, hX⟩ := evenBimod_groupVN_ker
    (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
    SemidirectProduct.inr SemidirectProduct.rightHom_inr
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  refine ⟨GroupVonNeumann.GroupL2 ((Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)),
    inferInstance, inferInstance, inferInstance, GroupVonNeumann.groupVN _,
    GroupVonNeumann.groupVN ⊤, hN, hM, GroupVonNeumann.groupVN_mono le_top,
    GroupVonNeumann.jonesIndex_groupVN_ker_rightHom_perm.trans_ne (by norm_num),
    GroupVonNeumann.jonesIndex_groupVN_ker_rightHom_perm, X, hX, fun g => ?_⟩
  obtain ⟨e1⟩ := hX.2.1 g g⁻¹
  obtain ⟨e2⟩ := hX.1
  rw [mul_inv_cancel] at e1
  exact ⟨e1 ≪≫ e2⟩

end

section

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-! ### The other even part -/

/-- The other even part of a crossed product by the group with two elements: the even part of
`M` in the basic construction. Let `N` be a simple ring with trivial centraliser in
`M = N + N u`, where the unit `u` normalises `N` and does not lie in it, and let `2` be
invertible. Let the algebra `B` act faithfully on `M` as the algebra of all the linear
endomorphisms of `M` that commute with the right multiplications by `N`, with `M` mapped into
`B` as the left multiplications: the basic construction of `N` in `M`. Then the even part of `M`
in `B`, the category of `M`-`M`-bimodules generated by `B`, has again the fusion rules of the
group with two elements. -/
theorem evenBimod_basicConstruction_of_normalizing_unit [IsSimpleRing N] (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : k, m = c • (1 : M)) (h2 : (2 : k) ≠ 0)
    {B : Type u} [Ring B] [Algebra k B] (ρ : B →ₐ[k] Module.End k M) (hρ : Function.Injective ρ)
    (hB : ∀ T : Module.End k M, T ∈ ρ.range ↔ ∀ m : M, ∀ n ∈ N, T (m * n) = T m * n)
    (L : M →ₐ[k] B) (hL : ∀ m x, ρ (L m) x = m * x) :
    ∃ G : EvenBimod L.range, IsOrderTwo L.range G := by
  obtain ⟨_, v, hv, hv', hd, hn, hc⟩ :=
    IndexTwo.exists_unit_basicConstruction N u hu hu' hdec hnot hcent h2 ρ hρ hB L hL
  obtain ⟨G, -, hG⟩ := evenBimod_of_normalizing_unit L.range v hv hv' hd hn hc
  exact ⟨G, hG⟩

/-- The basic construction exists. For a crossed product `M` of `N` by the group with two
elements, with `2` invertible, there is an algebra `B` that acts faithfully on `M` as the algebra
of all the linear endomorphisms of `M` that commute with the right multiplications by `N`, with
`M` mapped into `B` as the left multiplications, such that the even part of `M` in `B` has the
fusion rules of the group with two elements. -/
theorem exists_evenBimod_basicConstruction_of_normalizing_unit [IsSimpleRing N] (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : k, m = c • (1 : M)) (h2 : (2 : k) ≠ 0) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra k B) (ρ : B →ₐ[k] Module.End k M) (L : M →ₐ[k] B),
      Function.Injective ρ ∧
      (∀ T : Module.End k M, T ∈ ρ.range ↔ ∀ m : M, ∀ n ∈ N, T (m * n) = T m * n) ∧
      (∀ m x, ρ (L m) x = m * x) ∧ ∃ G : EvenBimod L.range, IsOrderTwo L.range G := by
  obtain ⟨B, _, _, ρ, L, hρ, hB, hL⟩ := IndexTwo.exists_basicConstruction N
  exact ⟨B, _, _, ρ, L, hρ, hB, hL,
    evenBimod_basicConstruction_of_normalizing_unit N u hu hu' hdec hnot hcent h2 ρ hρ hB L hL⟩

end

end EvenPartSanity

end Subfactor
