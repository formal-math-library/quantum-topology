/-
Tests for the notions of `Canon.TensorCat.Basic`.
-/
import Canon.TensorCat.Basic
import Canon.PrTensor.Fusion
import Canon.Lemmas.Comodule.OneSidedDual
import Canon.Lemmas.Links.TensorCategory.FusionCategory
import Canon.Lemmas.PrTensor.ReverseRigid
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.SemisimpleAbelian.Schur
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.DimLEOne
import Canon.Lemmas.TensorCat.EndPairVec
import Canon.Lemmas.TensorCat.EndRing
import Canon.Lemmas.TensorCat.EventuallyIso
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.HomSymm
import Canon.Lemmas.TensorCat.JordanHolder
import Canon.Lemmas.TensorCat.KrullSchmidt
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.ModuleLength
import Canon.Lemmas.TensorCat.ModuleRetraction
import Canon.Lemmas.TensorCat.ModuleValues
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.NilpotentModules
import Canon.Lemmas.TensorCat.OneSidedLinear
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.PrimeCyclicProduct
import Canon.Lemmas.TensorCat.ParityLinear
import Canon.Lemmas.TensorCat.ProjectiveCover
import Canon.Lemmas.TensorCat.RegularRep
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SemisimpleCofan
import Canon.Lemmas.TensorCat.SemisimpleModuleCat
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecExtension
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Tests for tensor and fusion categories

The notions of `Canon.TensorCat.Basic` are tested on

* the category of modules over a ring, where finite length and semisimplicity of objects are
  Mathlib's notions for modules, finitely generated or not, where the semisimple objects are
  the modules all of whose submodules are direct summands and are closed under subobjects and
  quotients, and where the category is semisimple exactly when the ring is; the abelian
  groups `ℤ` and `ℤ/4` tell the two notions apart, the space of finitely supported sequences
  over a field is semisimple of infinite length, and the product of the cyclic groups of
  prime order is an infinite product of simple objects that is not semisimple;
* abelian categories in general, where the objects of finite length are the Artinian and
  Noetherian objects and are closed under subobjects, quotients and extensions by the
  Jordan–Hölder theorem, where all Jordan–Hölder series of an object have the same length
  and the same multiplicities (`HasSeries`; for modules the length is Mathlib's), where an
  object of finite length is a direct sum of indecomposable objects, unique up to order and
  isomorphism (the Krull–Schmidt theorem), and an endomorphism of an indecomposable object of
  finite length is invertible or nilpotent, where the simple objects are those with exactly
  two subobjects, where a semisimple object is simple exactly when it is indecomposable and
  its morphisms to a simple object are zero or split epimorphisms, where the semisimple
  objects have finite length, are the objects of finite length all of whose subobjects are
  direct summands, and are closed under subobjects and quotients, where the decomposition of
  a semisimple object into simple objects is
  unique and its morphisms from a simple object are zero or split monomorphisms, where
  every short exact sequence of a semisimple category splits and every morphism has a
  quasi-inverse, where a category is semisimple exactly when its objects have finite length
  and its short exact sequences split, and exactly when all its endomorphism rings are
  semisimple rings, and where enough projectives amounts to projective covers of the simple
  objects when the category is locally finite;
* preadditive categories and categories with zero morphisms, where semisimple objects are
  closed under binary direct sums, are the finite coproducts of simple objects, and are direct
  sums of simple objects in the wider sense of `Canon.PrTensor.Fusion`;
* linear monoidal categories in general, where the condition on the unit object of a tensor
  or fusion category says that its algebra of endomorphisms is isomorphic to the ground
  field, where, over an algebraically closed field, a multifusion category is fusion
  exactly when its unit object is simple, and where the tensor product of a locally finite
  rigid category is additive in each variable of itself, so that only its compatibility
  with scalars is a condition;
* finite-dimensional vector spaces over a field, a fusion category;
* finitely generated modules over a semisimple ring, a semisimple category;
* finitely generated modules over a finite-dimensional algebra, a finite abelian category;
* all vector spaces over a field, which are neither semisimple nor locally finite;
* the vector spaces of dimension at most one, which have finite-dimensional morphism spaces
  and objects of finite length but no direct sums;
* the sequences `V₀ ⟶ V₁ ⟶ ⋯` of finite-dimensional vector spaces whose maps are eventually
  invertible, an abelian category with finite-dimensional morphism spaces in which the
  constant sequence has infinite length, hence not locally finite;
* the category with the single object `K²`, which is semisimple as defined without being
  abelian;
* the finite-dimensional modules over a polynomial ring `K[X]` on which `X` acts nilpotently,
  a locally finite category with a single simple object and without enough projectives, hence
  not finite;
* the finite-dimensional representations of the monoid `{0, 1}`, which satisfy every
  clause of a multitensor category except rigidity;
* the finite-dimensional comodules over Takeuchi's Hopf algebra, which satisfy every clause of a
  multitensor category except that some of them have no left dual;
* the 2 × 2 matrices of complex vector spaces, with a complex number acting on the second column
  as its conjugate, which satisfy every clause of a multitensor category except that the tensor
  product is linear in the second variable only;
* finite-dimensional vector spaces over a field `K`, as a linear category over a subfield
  `k`: multifusion when `K` is finite over `k`, with unit endomorphisms `K`, so a tensor
  category only when `K = k`; not locally finite for the real numbers over the rationals;
* the finite-dimensional representations of a group, a tensor category; for a finite group
  whose order is invertible in the field it is fusion; for the group of order two it is
  fusion in characteristic other than two, with the trivial and the sign representation as
  simple objects, and in characteristic two it is finite but not semisimple, hence not
  fusion; for the infinite group `ℕ → ℤˣ` of sequences of signs, in characteristic other
  than two, it is semisimple but has infinitely many simple objects, hence is not finite and
  not fusion;
* the finite-dimensional complex representations of the group of order two, with a complex
  number acting on morphisms as its conjugate where the generator acts by `-1`: finite,
  semisimple and rigid, with an additive tensor product that is not bilinear, hence not a
  multitensor category;
* pairs of finite-dimensional vector spaces with the componentwise tensor product, a
  multifusion category whose unit object has endomorphisms `k × k`, hence not fusion;
* the category with only zero morphisms, in which the scalars do not embed into the
  endomorphisms of the unit object, hence neither tensor nor fusion;
* the category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with associator
  twisted by a 3-cocycle `ω` (`TensorCat.VecG`): a tensor category for every group `G`,
  locally finite and semisimple with the one-dimensional objects `δ_g` as simple objects,
  and finite, hence fusion, exactly when `G` is finite.
-/

namespace TensorCat.BasicSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-! ### Objects of finite length -/

section FiniteLength

open ZeroObject

/-- Property. A simple object has finite length: its series is `0 ⊂ X`. -/
theorem hasFiniteLength_of_simple {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] (X : C) [Simple X] : HasFiniteLength X :=
  HasFiniteLength.step (0 : (0 : C) ⟶ X) (𝟙 X) (by simp) inferInstance
    ⟨CokernelCofork.IsColimit.ofId _ rfl⟩ (HasFiniteLength.zero _ (isZero_zero C)) inferInstance

/-- Property. In the category of modules over a ring, the objects of finite length are the
modules of finite length in Mathlib's sense. -/
theorem hasFiniteLength_moduleCat_iff {R : Type u} [Ring R] (M : ModuleCat.{v} R) :
    HasFiniteLength M ↔ IsFiniteLength R M := by
  constructor
  · intro h
    induction h with
    | zero X hX => exact moduleCat_isFiniteLength_of_isZero hX
    | step i p w hi hp _ hZ ih =>
      exact moduleCat_isFiniteLength_of_simple_cokernel i p w hi hp ih hZ
  · intro h
    exact moduleCat_induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step h

/-- Example. Every finite-dimensional vector space has finite length. -/
theorem hasFiniteLength_fgModuleCat {k : Type u} [Field k] (V : FGModuleCat.{u} k) :
    HasFiniteLength V :=
  fgModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step V

/-- Example. The cyclic group of order four has finite length as an abelian group: its
series is `0 ⊂ {0, 2} ⊂ ℤ/4`. -/
theorem hasFiniteLength_zmod_four : HasFiniteLength (ModuleCat.of ℤ (ZMod 4)) :=
  (hasFiniteLength_moduleCat_iff _).2 isFiniteLength_zmod_four

/-- Non-example. The abelian group of integers does not have finite length. -/
theorem not_hasFiniteLength_int : ¬ HasFiniteLength (ModuleCat.of ℤ ℤ) :=
  fun h => not_isFiniteLength_int ((hasFiniteLength_moduleCat_iff _).1 h)

/-- Example. A module over an algebra over a field that is finite dimensional over the
field has finite length. -/
theorem hasFiniteLength_of_finiteDimensional (k : Type w) [Field k] {A : Type u} [Ring A]
    [Algebra k A] (M : ModuleCat.{v} A) [Module k M] [IsScalarTower k A M]
    [FiniteDimensional k M] : HasFiniteLength M :=
  (hasFiniteLength_moduleCat_iff M).2 (isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩)

/-- Property. In an abelian category, an object has finite length exactly when it is Artinian
and Noetherian: its subobjects satisfy the descending and the ascending chain condition. -/
theorem hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject {C : Type u}
    [Category.{v} C] [Abelian C] (X : C) :
    HasFiniteLength X ↔ IsArtinianObject X ∧ IsNoetherianObject X := by
  have key : HasFiniteLength X ↔ ∃ n : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) X n :=
    ⟨fun h => exists_compositionValue_of_induction _ fun P zero step => by
      induction h with
      | zero X hX => exact zero X hX
      | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ,
    fun ⟨_, hn⟩ => hn.induction HasFiniteLength.zero HasFiniteLength.step⟩
  rw [key]
  exact exists_compositionValue_iff_isArtinianObject_and_isNoetherianObject X

/-- Property. In an abelian category, the middle term of a short exact sequence has finite
length exactly when both ends have finite length: objects of finite length are closed under
subobjects, quotients and extensions. -/
theorem hasFiniteLength_shortExact_iff {C : Type u} [Category.{v} C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) :
    HasFiniteLength S.X₂ ↔ HasFiniteLength S.X₁ ∧ HasFiniteLength S.X₃ := by
  have key : ∀ X : C, HasFiniteLength X ↔
      ∃ n : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) X n :=
    fun X => ⟨fun h => exists_compositionValue_of_induction _ fun P zero step => by
      induction h with
      | zero X hX => exact zero X hX
      | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ,
    fun ⟨_, hn⟩ => hn.induction HasFiniteLength.zero HasFiniteLength.step⟩
  simp only [key]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨a, c, ha, hc, -⟩ := CompositionValue.exists_of_shortExact (fun _ _ _ => rfl) hS hn
    exact ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    exact ⟨a + c, CompositionValue.of_shortExact hS ha hc⟩

/-- Property. In an abelian category, a monomorphism from an object of finite length to
itself is an isomorphism: its cokernel has length zero, because the length is the same for
all Jordan–Hölder series and adds up on short exact sequences. -/
theorem isIso_of_mono_of_hasFiniteLength {C : Type u} [Category.{v} C] [Abelian C] {X : C}
    (h : HasFiniteLength X) (f : X ⟶ X) [Mono f] : IsIso f := by
  have key : ∀ Y : C, HasFiniteLength Y →
      ∃ n : ℕ, CompositionValue (fun _ : C => (1 : ℕ)) Y n :=
    fun Y hY => exists_compositionValue_of_induction _ fun P zero step => by
      induction hY with
      | zero X hX => exact zero X hX
      | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ
  obtain ⟨n, hn⟩ := key X h
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  obtain ⟨a, c, ha, hc, hac⟩ := CompositionValue.exists_of_shortExact (fun _ _ _ => rfl) hS hn
  have han : a = n := CompositionValue.length_unique ha hn
  have hc0 : c = 0 := by omega
  subst hc0
  have hz : IsZero (cokernel f) := CompositionValue.length_zero_iff.1 hc
  have : Epi f := Preadditive.epi_of_isZero_cokernel f hz
  exact isIso_of_mono_of_epi f

end FiniteLength

/-! ### Jordan–Hölder series and the length of an object -/

section Series

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {A : Type w} [AddCommMonoid A]

/-- `HasSeries φ X a`: the object `X` has a Jordan–Hölder series, built step by step as for
`HasFiniteLength`, and the values of `φ` on the simple quotients of the series add up to `a`.
For `φ = 1` the sum is the length of the series; for `φ` the indicator of the isomorphism
class of a simple object it is the multiplicity of that object in the series. -/
inductive HasSeries (φ : C → A) : C → A → Prop
  | zero (X : C) (h : IsZero X) : HasSeries φ X 0
  | step {X Y Z : C} {a : A} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) (hi : Mono i)
      (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (hX : HasSeries φ X a)
      (hZ : Simple Z) : HasSeries φ Y (a + φ Z)

/-- The series of this file are those of the lemmas on Jordan–Hölder series. -/
theorem hasSeries_iff_compositionValue (φ : C → A) (X : C) (a : A) :
    HasSeries φ X a ↔ CompositionValue φ X a := by
  constructor
  · intro h
    induction h with
    | zero X hX => exact .zero X hX
    | step i p w hi hp _ hZ ih => exact .step i p w hi hp ih hZ
  · intro h
    induction h with
    | zero X hX => exact .zero X hX
    | step i p w hi hp _ hZ ih => exact .step i p w hi hp ih hZ

/-- Property. An object has finite length exactly when it has a Jordan–Hölder series of some
length. -/
theorem hasFiniteLength_iff_exists_hasSeries (X : C) :
    HasFiniteLength X ↔ ∃ n : ℕ, HasSeries (fun _ : C => (1 : ℕ)) X n := by
  constructor
  · intro h
    induction h with
    | zero X hX => exact ⟨0, .zero X hX⟩
    | step i p w hi hp _ hZ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .step i p w hi hp hn hZ⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero X hX => exact .zero X hX
    | step i p w hi hp _ hZ ih => exact .step i p w hi hp ih hZ

end Series

section SeriesAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] {A : Type w} [AddCommMonoid A]

/-- Property (the Jordan–Hölder theorem). In an abelian category let `φ` take the same value
on isomorphic simple objects. For an object of finite length the sum of the values of `φ` on
the simple quotients is the same for all Jordan–Hölder series: all series have the same
length (`φ = 1`), and every simple object occurs in them with the same multiplicity (`φ` the
indicator of its isomorphism class). -/
theorem existsUnique_hasSeries_of_hasFiniteLength (φ : C → A)
    (hφ : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → φ S = φ T) {X : C}
    (h : HasFiniteLength X) : ∃! a : A, HasSeries φ X a := by
  have hex : ∃ a : A, HasSeries φ X a := by
    induction h with
    | zero X hX => exact ⟨0, .zero X hX⟩
    | step i p w hi hp _ hZ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨_, .step i p w hi hp ha hZ⟩
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb => ?_⟩
  exact CompositionValue.unique (fun hS hT e => hφ _ _ hS hT ⟨e⟩)
    ((hasSeries_iff_compositionValue φ X b).1 hb) ((hasSeries_iff_compositionValue φ X a).1 ha)

/-- Property. The weight of Jordan–Hölder series is additive on short exact sequences: if the
middle term has finite length, both ends have series, and their weights add up to the weight
of a series of the middle term. For `φ = 1` the lengths add up. -/
theorem exists_hasSeries_shortExact_of_hasFiniteLength (φ : C → A)
    (hφ : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → φ S = φ T) {S : ShortComplex C}
    (hS : S.ShortExact) (h : HasFiniteLength S.X₂) :
    ∃ a c : A, HasSeries φ S.X₁ a ∧ HasSeries φ S.X₃ c ∧ HasSeries φ S.X₂ (a + c) := by
  obtain ⟨b, hb, -⟩ := existsUnique_hasSeries_of_hasFiniteLength φ hφ h
  obtain ⟨a, c, ha, hc, hac⟩ := CompositionValue.exists_of_shortExact
    (fun hS hT e => hφ _ _ hS hT ⟨e⟩) hS ((hasSeries_iff_compositionValue φ _ b).1 hb)
  exact ⟨a, c, (hasSeries_iff_compositionValue φ _ a).2 ha,
    (hasSeries_iff_compositionValue φ _ c).2 hc, hac ▸ hb⟩

end SeriesAbelian

section Decomposition

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] {A : Type w}
  [AddCommMonoid A]

/-- The partial sums of a direct sum of simple objects form a Jordan–Hölder series, whose
weight is the sum of the values of `φ` on the summands. -/
theorem hasSeries_of_isBilimit (φ : C → A) {n : ℕ} {S : Fin n → C} (b : Bicone S)
    (hb : b.IsBilimit) (hS : ∀ i, Simple (S i)) : HasSeries φ b.pt (∑ i, φ (S i)) := by
  induction n with
  | zero =>
    have h0 : IsZero b.pt := by
      rw [IsZero.iff_id_eq_zero]
      have := IsBilimit.total hb
      simpa using this.symm
    simpa using HasSeries.zero (φ := φ) b.pt h0
  | succ n ih =>
    obtain ⟨i, w, hi, hp⟩ := exists_mono_isColimit_cokernelCofork_of_bicone b hb
    rw [Fin.sum_univ_castSucc]
    exact .step i (b.π (Fin.last n)) w hi hp
      (ih (biproduct.bicone _) (biproduct.isBilimit _) fun j => hS _) (hS _)

end Decomposition

/-- Value. For a module of finite length over a ring, the length of its Jordan–Hölder series
is Mathlib's length of the module. -/
theorem hasSeries_length_of_hasFiniteLength_moduleCat {R : Type u} [Ring R]
    (M : ModuleCat.{v} R) (h : HasFiniteLength M) :
    HasSeries (fun _ : ModuleCat.{v} R => (1 : ℕ)) M (Module.length R M).toNat := by
  obtain ⟨n, hn⟩ := (hasFiniteLength_iff_exists_hasSeries M).1 h
  have key : ∀ (N : ModuleCat.{v} R) (m : ℕ),
      HasSeries (fun _ : ModuleCat.{v} R => (1 : ℕ)) N m → Module.length R N = m := by
    intro N m hm
    induction hm with
    | zero X hX =>
      have := ModuleCat.subsingleton_of_isZero hX
      simp [Module.length_eq_zero]
    | step i p w hi hp _ hZ ih =>
      rw [moduleCat_length_of_simple_cokernel i p w hi hp hZ, ih]
      simp
  rw [key M n hn]
  exact hn

/-- Value. A vector space of finite dimension `n` has finite length, and its Jordan–Hölder
series have length `n`. -/
theorem hasSeries_finrank_moduleCat (k : Type u) [Field k] (V : ModuleCat.{v} k)
    [Module.Finite k V] :
    HasFiniteLength V ∧
      HasSeries (fun _ : ModuleCat.{v} k => (1 : ℕ)) V (Module.finrank k V) := by
  have h : HasFiniteLength V := (hasFiniteLength_moduleCat_iff V).2
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
  have h2 := hasSeries_length_of_hasFiniteLength_moduleCat V h
  rw [Module.length_eq_finrank] at h2
  exact ⟨h, h2⟩

/-! ### Indecomposable objects and the Krull–Schmidt theorem -/

section KrullSchmidt

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Property (Fitting's lemma). In an abelian category, an endomorphism of an indecomposable
object of finite length is invertible or nilpotent: the endomorphism ring is local. -/
theorem isUnit_or_isNilpotent_of_hasFiniteLength {X : C} (hX : HasFiniteLength X)
    (hind : Indecomposable X) (f : End X) : IsUnit f ∨ IsNilpotent f := by
  obtain ⟨N, hN⟩ := (hasFiniteLength_iff_exists_hasSeries X).1 hX
  rw [isUnit_iff_isIso]
  exact isIso_or_isNilpotent_of_indecomposable ((hasSeries_iff_compositionValue _ X N).1 hN)
    hind f

/-- Property (the Krull–Schmidt theorem, existence). In an abelian category, an object of
finite length is a direct sum of finitely many indecomposable objects. -/
theorem exists_indecomposable_sum_of_hasFiniteLength {X : C} (hX : HasFiniteLength X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Indecomposable (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨N, hN⟩ := (hasFiniteLength_iff_exists_hasSeries X).1 hX
  exact exists_bicone_indecomposable_of_length N ((hasSeries_iff_compositionValue _ X N).1 hN)

/-- Property (the Krull–Schmidt theorem, uniqueness). In an abelian category, two
decompositions of an object of finite length into direct sums of indecomposable objects have
the same summands, up to order and isomorphism. -/
theorem exists_equiv_of_indecomposable_sum_of_hasFiniteLength {X : C} (hX : HasFiniteLength X)
    {m n : ℕ} {S : Fin m → C} {T : Fin n → C} (b : Bicone S) (c : Bicone T)
    (hb : b.IsBilimit) (hc : c.IsBilimit) (hS : ∀ i, Indecomposable (S i))
    (hT : ∀ j, Indecomposable (T j)) (eb : X ≅ b.pt) (ec : X ≅ c.pt) :
    ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (S i ≅ T (e i)) := by
  obtain ⟨N, hN⟩ := (hasFiniteLength_iff_exists_hasSeries X).1 hX
  exact exists_equiv_of_bicone_indecomposable_of_length
    ((hasSeries_iff_compositionValue _ X N).1 hN) b c hb hc eb ec hS hT

end KrullSchmidt

/-! ### Semisimple objects -/

section SemisimpleObject

/-- Property. A simple object is semisimple. -/
theorem isSemisimpleObject_of_simple {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (X : C) [Simple X] : IsSemisimpleObject X :=
  exists_bicone_simple_of_simple X

/-- Degenerate case. A zero object is semisimple: it is the empty direct sum. -/
theorem isSemisimpleObject_of_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X : C} (h : IsZero X) : IsSemisimpleObject X :=
  exists_bicone_simple_of_isZero h

/-- Property. An object isomorphic to a semisimple object is semisimple. -/
theorem isSemisimpleObject_of_iso {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (e : X ≅ Y) (h : IsSemisimpleObject X) : IsSemisimpleObject Y :=
  h.of_iso e

/-- Property. The direct sum of two semisimple objects is semisimple. -/
theorem isSemisimpleObject_biprod {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {Y Z : C} (hY : IsSemisimpleObject Y)
    (hZ : IsSemisimpleObject Z) : IsSemisimpleObject (Y ⊞ Z) :=
  IsSemisimpleObject.of_binaryBicone (BinaryBiproduct.bicone Y Z)
    (BinaryBiproduct.isBilimit Y Z) hY hZ

/-- Property. A direct sum of finitely many simple objects, given as a biproduct, is
semisimple. -/
theorem isSemisimpleObject_of_isBilimit {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit) (hS : ∀ i, Simple (S i)) :
    IsSemisimpleObject b.pt :=
  .of_bicone ⟨n, S, b, hS, ⟨hb⟩, ⟨Iso.refl _⟩⟩

/-- Property. In a preadditive category the semisimple objects are the finite coproducts, and
dually the finite products, of simple objects: for a finite family the three notions of direct
sum agree. -/
theorem isSemisimpleObject_iff_exists_cofan_fin {C : Type u} [Category.{v} C]
    [Preadditive C] (X : C) :
    IsSemisimpleObject X ↔
      ∃ (n : ℕ) (S : Fin n → C) (c : Cofan S),
        (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  constructor
  · rintro ⟨n, S, b, hS, ⟨hb⟩, e⟩
    exact ⟨n, S, b.toCocone, hS, ⟨hb.isColimit⟩, e⟩
  · rintro ⟨n, S, c, hS, ⟨hc⟩, e⟩
    exact ⟨n, S, Bicone.ofColimitCocone hc, hS,
      ⟨biconeIsBilimitOfColimitCoconeOfIsColimit hc⟩, e⟩

/-- Link. In a category whose objects lie one universe above its morphisms, a semisimple object
is a direct sum of simple objects in the sense of the presentable setting,
`PrTensor.IsDirectSumOfSimples`, where the family may be infinite. The converse fails:
`not_isSemisimpleObject_finsupp_nat`. -/
theorem isDirectSumOfSimples_of_isSemisimpleObject {C : Type (u + 1)} [Category.{u} C]
    [HasZeroMorphisms C] {X : C} (h : IsSemisimpleObject X) : PrTensor.IsDirectSumOfSimples X :=
  h.exists_cofan

/-- Property. In an abelian category a simple object is one that is not a zero object and
whose only subobjects are the zero subobject and the whole object. -/
theorem simple_iff_not_isZero_and_forall_subobject {C : Type u} [Category.{v} C] [Abelian C]
    (S : C) : Simple S ↔ ¬ IsZero S ∧ ∀ P : Subobject S, P = ⊥ ∨ P = ⊤ := by
  rw [simple_iff_subobject_isSimpleOrder]
  constructor
  · intro h
    refine ⟨fun hz => ?_, h.eq_bot_or_eq_top⟩
    obtain ⟨P, Q, hPQ⟩ := h.toNontrivial
    have hbot : ∀ R : Subobject S, R = ⊥ := fun R => by
      rw [← Subobject.mk_arrow R, Subobject.mk_eq_bot_iff_zero]
      exact hz.eq_of_tgt _ _
    exact hPQ ((hbot P).trans (hbot Q).symm)
  · rintro ⟨hz, h⟩
    have := Subobject.nontrivial_of_not_isZero hz
    exact ⟨h⟩

/-- Property. In an abelian category this is the notion of the source, spelled out: an object
is semisimple exactly when it is a direct sum of finitely many objects none of which is a zero
object and each of which has no subobjects other than the zero subobject and itself. -/
theorem isSemisimpleObject_iff_exists_bicone_forall_subobject {C : Type u} [Category.{v} C]
    [Abelian C] (X : C) :
    IsSemisimpleObject X ↔
      ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
        (∀ i, ¬ IsZero (S i) ∧ ∀ P : Subobject (S i), P = ⊥ ∨ P = ⊤) ∧
          Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  constructor
  · rintro ⟨n, S, b, hS, hb, e⟩
    exact ⟨n, S, b, fun i => (simple_iff_not_isZero_and_forall_subobject _).1 (hS i), hb, e⟩
  · rintro ⟨n, S, b, hS, hb, e⟩
    exact ⟨n, S, b, fun i => (simple_iff_not_isZero_and_forall_subobject _).2 (hS i), hb, e⟩

/-- Property. A semisimple object that is not a zero object has a simple direct summand. -/
theorem exists_simple_retract_of_isSemisimpleObject {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] {X : C} (h : IsSemisimpleObject X) (hX : ¬ IsZero X) :
    ∃ (S : C) (i : S ⟶ X) (p : X ⟶ S), Simple S ∧ i ≫ p = 𝟙 S := by
  obtain ⟨S, hS, i, p, hip⟩ := h.exists_simple_retract hX
  exact ⟨S, i, p, hS, hip⟩

/-- Property (Schur's lemma for semisimple objects). A morphism from a semisimple object to a
simple object is zero or a split epimorphism: it is not zero on some simple summand, and a
nonzero morphism between simple objects is invertible. -/
theorem exists_section_of_isSemisimpleObject_of_simple {C : Type u} [Category.{v} C]
    [Preadditive C] [HasKernels C] {X T : C} (h : IsSemisimpleObject X) [Simple T] (f : X ⟶ T)
    (hf : f ≠ 0) : ∃ s : T ⟶ X, s ≫ f = 𝟙 T := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ f ≠ 0 := by
    by_contra hall
    refine hf ?_
    have h0 : e.inv ≫ f = 0 := hb.isColimit.hom_ext fun ⟨i⟩ => by
      simpa using not_not.1 fun hi => hall ⟨i, hi⟩
    rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h0, comp_zero]
  have := hS i
  have : IsIso (b.ι i ≫ e.inv ≫ f) := isIso_of_hom_simple hi
  exact ⟨inv (b.ι i ≫ e.inv ≫ f) ≫ b.ι i ≫ e.inv, by simp⟩

/-- Property. A semisimple object is simple exactly when it is indecomposable, that is, not a
zero object and without idempotent endomorphisms other than zero and the identity: the
projection onto a simple summand is such an idempotent, and the endomorphisms of a simple
object other than zero are invertible. -/
theorem simple_iff_of_isSemisimpleObject {C : Type u} [Category.{v} C] [Preadditive C]
    [HasKernels C] {X : C} (h : IsSemisimpleObject X) :
    Simple X ↔ ¬ IsZero X ∧ ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X := by
  constructor
  · intro hX
    refine ⟨Simple.not_isZero X, fun e he => ?_⟩
    by_cases h0 : e = 0
    · exact Or.inl h0
    · have : IsIso e := isIso_of_hom_simple h0
      exact Or.inr ((cancel_mono e).1 (by rw [he, Category.id_comp]))
  · rintro ⟨hX, hidem⟩
    obtain ⟨S, i, p, hS, hip⟩ := exists_simple_retract_of_isSemisimpleObject h hX
    have hpi : (p ≫ i) ≫ p ≫ i = p ≫ i := by
      rw [Category.assoc, ← Category.assoc i, hip, Category.id_comp]
    rcases hidem _ hpi with h0 | h1
    · have h2 : 𝟙 S = 0 := by
        calc 𝟙 S = i ≫ (p ≫ i) ≫ p := by
              rw [Category.assoc, ← Category.assoc i, hip, Category.id_comp]
          _ = 0 := by rw [h0, zero_comp, comp_zero]
      exact absurd ((IsZero.iff_id_eq_zero _).2 h2) (Simple.not_isZero S)
    · exact Simple.of_iso ⟨p, i, h1, hip⟩

/-- Property. A semisimple object has finite length: the partial sums of a decomposition into
simple objects form a Jordan–Hölder series. -/
theorem hasFiniteLength_of_isSemisimpleObject {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {X : C} (h : IsSemisimpleObject X) : HasFiniteLength X :=
  induction_simple_extension_of_exists_bicone HasFiniteLength.zero HasFiniteLength.step h

/-- Property (Schur's lemma for semisimple objects). In an abelian category, a morphism other
than zero from a simple object to a semisimple object is a split
monomorphism: it is invertible onto one of the simple summands. -/
theorem exists_retraction_of_simple_of_isSemisimpleObject {C : Type u} [Category.{v} C]
    [Abelian C] {S X : C} [Simple S] (h : IsSemisimpleObject X)
    (f : S ⟶ X) (hf : f ≠ 0) : ∃ r : X ⟶ S, f ≫ r = 𝟙 S := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, f ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra hall
    refine hf ?_
    have h0 : f ≫ e.hom = 0 := hb.isLimit.hom_ext fun ⟨i⟩ => by
      have hi : f ≫ e.hom ≫ b.π i = 0 := not_not.1 fun hi => hall ⟨i, hi⟩
      simpa using hi
    rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h0, zero_comp]
  have := hT i
  have : IsIso (f ≫ e.hom ≫ b.π i) := isIso_of_hom_simple hi
  exact ⟨e.hom ≫ b.π i ≫ inv (f ≫ e.hom ≫ b.π i), by
    rw [← Category.assoc, ← Category.assoc, Category.assoc f, IsIso.hom_inv_id]⟩


/-- Property. In an abelian category, a subobject of a semisimple object is
semisimple: unless it is zero it contains a simple object, which by Schur's lemma is a direct
summand of it, with a complement of smaller length. -/
theorem isSemisimpleObject_of_mono {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}
    (h : IsSemisimpleObject X) (j : Y ⟶ X) [Mono j] :
    IsSemisimpleObject Y := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨N, hN⟩ := (hasFiniteLength_iff_exists_hasSeries X).1
    (hasFiniteLength_of_isSemisimpleObject h)
  obtain ⟨m, hm, -⟩ := ((hasSeries_iff_compositionValue _ X N).1 hN).exists_length_le_of_mono j
  clear hN N
  induction m using Nat.strong_induction_on generalizing Y with
  | _ m ih =>
    by_cases hY : IsZero Y
    · exact isSemisimpleObject_of_isZero hY
    · have := hm.isArtinianObject_and_isNoetherianObject.1
      obtain ⟨P, hP⟩ := exists_simple_subobject hY
      have ht : P.arrow ≫ j ≠ 0 := fun h0 =>
        Simple.not_isZero (P : C) (IsZero.of_mono_eq_zero P.arrow
          (by rw [← cancel_mono j, h0, zero_comp]))
      obtain ⟨r, hr⟩ := exists_retraction_of_simple_of_isSemisimpleObject h (P.arrow ≫ j) ht
      have : IsSplitEpi (j ≫ r) := ⟨⟨⟨P.arrow, by rw [← Category.assoc, hr]⟩⟩⟩
      obtain ⟨a, ha, -, hlt⟩ := hm.exists_length_le_of_mono (kernel.ι (j ≫ r))
      have hlt' : a < m := hlt fun hiso => by
        have h0 : j ≫ r = 0 := by
          rw [← cancel_epi (kernel.ι (j ≫ r)), kernel.condition, comp_zero]
        have h1 : 𝟙 (P : C) = 0 := by rw [← hr, Category.assoc, h0, comp_zero]
        exact Simple.not_isZero (P : C) ((IsZero.iff_id_eq_zero _).2 h1)
      have hK : IsSemisimpleObject (kernel (j ≫ r)) := ih a hlt' (kernel.ι (j ≫ r) ≫ j) ha
      exact IsSemisimpleObject.of_binaryBicone
        (binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel (j ≫ r)))
        (isBilimitBinaryBiconeOfIsSplitEpiOfKernel _) hK (isSemisimpleObject_of_simple _)

/-- Property. In an abelian category, a subobject of a semisimple object is a
direct summand: both are direct sums of finitely many simple objects, and a matrix of
morphisms that are zero or invertible has a generalised inverse. -/
theorem exists_retraction_of_mono_of_isSemisimpleObject {C : Type u} [Category.{v} C]
    [Abelian C] {X Y : C} (h : IsSemisimpleObject X) (j : Y ⟶ X)
    [Mono j] : ∃ r : X ⟶ Y, j ≫ r = 𝟙 Y := by
  have hY : IsSemisimpleObject Y := isSemisimpleObject_of_mono h j
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨m, U, c, hU, ⟨hc⟩, ⟨e'⟩⟩ := hY
  obtain ⟨n', T', ι, π, hT', hX⟩ := SemisimpleAbelian.exists_cover_of_bicone Simple b hb e hT
  obtain ⟨m', U', ι', π', hU', hY'⟩ := SemisimpleAbelian.exists_cover_of_bicone Simple c hc e' hU
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_cover ι' π' hY' ι π hX
    (fun a b t ht => by
      have := hU' a
      have := hT' b
      exact isIso_of_hom_simple ht) j
  exact ⟨g, SemisimpleAbelian.comp_eq_id_of_mono hg⟩

/-- Property. In an abelian category, a quotient of a semisimple object is
semisimple: the kernel is a direct summand, and the quotient is isomorphic to a
complement. -/
theorem isSemisimpleObject_of_epi {C : Type u} [Category.{v} C] [Abelian C] {X Z : C}
    (h : IsSemisimpleObject X) (p : X ⟶ Z) [Epi p] :
    IsSemisimpleObject Z := by
  obtain ⟨r, hr⟩ := exists_retraction_of_mono_of_isSemisimpleObject h (kernel.ι p)
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  let σ := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact r hr hS.epi_g
  have : IsSplitMono σ.s := ⟨⟨⟨p, σ.s_g⟩⟩⟩
  exact isSemisimpleObject_of_mono h σ.s

/-- Property. In an abelian category, an object is semisimple exactly when it has finite length
and each of its subobjects is a direct summand. -/
theorem isSemisimpleObject_iff_hasFiniteLength_and_forall_mono {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} :
    IsSemisimpleObject X ↔
      HasFiniteLength X ∧ ∀ (Y : C) (j : Y ⟶ X), Mono j → ∃ r : X ⟶ Y, j ≫ r = 𝟙 Y := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  constructor
  · intro h
    refine ⟨hasFiniteLength_of_isSemisimpleObject h, fun Y j hj => ?_⟩
    exact exists_retraction_of_mono_of_isSemisimpleObject h j
  · rintro ⟨hfl, hsplit⟩
    obtain ⟨N, hN'⟩ := (hasFiniteLength_iff_exists_hasSeries X).1 hfl
    have hN := (hasSeries_iff_compositionValue _ X N).1 hN'
    clear hfl hN'
    induction N using Nat.strong_induction_on generalizing X with
    | _ N ih =>
      by_cases hX : IsZero X
      · exact isSemisimpleObject_of_isZero hX
      · have := hN.isArtinianObject_and_isNoetherianObject.1
        obtain ⟨P, hP⟩ := exists_simple_subobject hX
        obtain ⟨r, hr⟩ := hsplit _ P.arrow inferInstance
        have : IsSplitEpi r := ⟨⟨⟨P.arrow, hr⟩⟩⟩
        obtain ⟨a, ha, -, hlt⟩ := hN.exists_length_le_of_mono (kernel.ι r)
        have hlt' : a < N := hlt fun hiso => by
          have h0 : r = 0 := by rw [← cancel_epi (kernel.ι r), kernel.condition, comp_zero]
          have h1 : 𝟙 (P : C) = 0 := by rw [← hr, h0, comp_zero]
          exact Simple.not_isZero (P : C) ((IsZero.iff_id_eq_zero _).2 h1)
        have hK : IsSemisimpleObject (kernel r) := ih a hlt' (fun Y j hj => by
          obtain ⟨ρ, hρ⟩ := hsplit Y (j ≫ kernel.ι r) (mono_comp _ _)
          exact ⟨kernel.ι r ≫ ρ, by rw [← Category.assoc, hρ]⟩) ha
        exact IsSemisimpleObject.of_binaryBicone
          (binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel r))
          (isBilimitBinaryBiconeOfIsSplitEpiOfKernel _) hK (isSemisimpleObject_of_simple _)

/-- Property (Krull–Schmidt for semisimple objects). In an abelian category the decomposition
of a semisimple object into simple objects is unique: if `φ` takes the same
value on isomorphic simple objects, the sum of the values of `φ` on the summands is the same
for all decompositions. So all decompositions have the same number of summands (`φ = 1`), and
every simple object occurs in them the same number of times up to isomorphism (`φ` the
indicator of its isomorphism class). -/
theorem existsUnique_sum_of_isSemisimpleObject {C : Type u} [Category.{v} C] [Abelian C]
    {A : Type w} [AddCommMonoid A] (φ : C → A)
    (hφ : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → φ S = φ T) {X : C}
    (h : IsSemisimpleObject X) :
    ∃! a : A, ∀ (n : ℕ) (S : Fin n → C) (b : Bicone S), (∀ i, Simple (S i)) →
      Nonempty b.IsBilimit → Nonempty (X ≅ b.pt) → ∑ i, φ (S i) = a := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨a, ha, huniq⟩ := existsUnique_hasSeries_of_hasFiniteLength φ hφ
    (hasFiniteLength_of_isSemisimpleObject h)
  have key : ∀ (n : ℕ) (S : Fin n → C) (b : Bicone S), (∀ i, Simple (S i)) →
      Nonempty b.IsBilimit → Nonempty (X ≅ b.pt) → ∑ i, φ (S i) = a := by
    rintro n S b hS ⟨hb⟩ ⟨e⟩
    refine huniq _ ((hasSeries_iff_compositionValue φ X _).2 ?_)
    exact CompositionValue.of_iso e.symm
      ((hasSeries_iff_compositionValue φ _ _).1 (hasSeries_of_isBilimit φ b hb hS))
  refine ⟨a, key, fun a' ha' => ?_⟩
  obtain ⟨n, S, b, hS, hb, e⟩ := h
  rw [← ha' n S b hS hb e, key n S b hS hb e]

/-- Property. In the category of modules over a ring, the semisimple objects are the finitely
generated semisimple modules. -/
theorem isSemisimpleObject_moduleCat_iff {R : Type u} [Ring R] (M : ModuleCat.{v} R) :
    IsSemisimpleObject M ↔ IsSemisimpleModule R M ∧ Module.Finite R M :=
  ⟨fun ⟨_, _, b, hS, ⟨hb⟩, ⟨e⟩⟩ => moduleCat_isSemisimpleModule_of_bicone b hS hb e,
    fun ⟨_, _⟩ => moduleCat_exists_bicone_simple M⟩

/-- Property. A module over a ring is a semisimple object exactly when it is finitely generated
and each of its subobjects is a direct summand. -/
theorem isSemisimpleObject_moduleCat_iff_forall_mono_exists_retraction {R : Type u} [Ring R]
    (M : ModuleCat.{v} R) :
    IsSemisimpleObject M ↔
      (∀ (N : ModuleCat.{v} R) (f : N ⟶ M), Mono f → ∃ r : M ⟶ N, f ≫ r = 𝟙 N) ∧
        Module.Finite R M :=
  (isSemisimpleObject_moduleCat_iff M).trans
    (and_congr_left' (moduleCat_isSemisimpleModule_iff_forall_mono_exists_retraction M))

/-- Property. In an abelian category, the endomorphism ring of a semisimple object
is a semisimple ring: it is the sum of the left ideals generated by the projections
onto the simple summands, and these are simple modules by Schur's lemma. -/
theorem isSemisimpleRing_end_of_isSemisimpleObject {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} (h : IsSemisimpleObject X) :
    IsSemisimpleRing (End X) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨b', ⟨hb'⟩, rfl⟩ := exists_bicone_eq_of_iso b hb e
  exact isSemisimpleRing_end_of_bicone b' hb' hS

/-- Example. Every finite-dimensional vector space is semisimple: a basis makes it a direct
sum of copies of the ground field. -/
theorem isSemisimpleObject_fgModuleCat {k : Type u} [Field k] (V : FGModuleCat.{u} k) :
    IsSemisimpleObject V :=
  .of_bicone (fgModuleCat_exists_bicone_simple V)

/-- Example. A finite-dimensional vector space is a semisimple object of the category of all
vector spaces. -/
theorem isSemisimpleObject_moduleCat_of_finite (k : Type u) [Field k] (V : ModuleCat.{v} k)
    [Module.Finite k V] : IsSemisimpleObject V :=
  (isSemisimpleObject_moduleCat_iff V).2 ⟨inferInstance, ‹_›⟩

/-- Non-example. Over a field, the space of finitely supported sequences is the direct sum of
countably many copies of the field and of no finite number of them. So it is not semisimple,
although it is a semisimple module, and it is a direct sum of simple objects in the sense of the
presentable setting. -/
theorem not_isSemisimpleObject_finsupp_nat (k : Type u) [Field k] :
    ¬ IsSemisimpleObject (ModuleCat.of k (ℕ →₀ k)) ∧ IsSemisimpleModule k (ℕ →₀ k) ∧
      PrTensor.IsDirectSumOfSimples (ModuleCat.of k (ℕ →₀ k)) :=
  ⟨fun h => not_isFiniteLength_finsupp_nat k ((hasFiniteLength_moduleCat_iff _).1
      (hasFiniteLength_of_isSemisimpleObject h)),
    isSemisimpleModule_finsupp_nat k, moduleCat_exists_cofan_simple_of_isSemisimpleRing _⟩

/-- Non-example. The abelian group of integers is not semisimple. -/
theorem not_isSemisimpleObject_int : ¬ IsSemisimpleObject (ModuleCat.of ℤ ℤ) :=
  fun h => not_isSemisimpleModule_int ((isSemisimpleObject_moduleCat_iff _).1 h).1

/-- Non-example. The cyclic group of order four is not semisimple, although it has finite
length: the subgroup `{0, 2}` has no complement. -/
theorem not_isSemisimpleObject_zmod_four : ¬ IsSemisimpleObject (ModuleCat.of ℤ (ZMod 4)) :=
  fun h => not_isSemisimpleModule_zmod_four ((isSemisimpleObject_moduleCat_iff _).1 h).1

/-- Non-example. The product of the cyclic groups of prime order, over all primes, is not
semisimple: a direct sum of simple abelian groups is a torsion group, and the element
`(1, 1, …)` of the product has infinite order. -/
theorem not_isSemisimpleObject_pi_zmod :
    ¬ IsSemisimpleObject (ModuleCat.of ℤ (∀ p : Nat.Primes, ZMod p)) :=
  fun h => not_isSemisimpleModule_pi_zmod ((isSemisimpleObject_moduleCat_iff _).1 h).1

end SemisimpleObject

/-! ### Semisimple categories -/

section SemisimpleCategory

/-- Example. The category of finite-dimensional vector spaces is semisimple. -/
theorem isSemisimple_fgModuleCat {k : Type u} [Field k] : IsSemisimple (FGModuleCat.{u} k) :=
  ⟨isSemisimpleObject_fgModuleCat⟩

/-- Non-example. The category of all vector spaces over a field is not semisimple: a space of
infinite dimension is no direct sum of finitely many simple objects. -/
theorem not_isSemisimple_moduleCat_field (k : Type u) [Field k] :
    ¬ IsSemisimple (ModuleCat.{u} k) :=
  fun h => (not_isSemisimpleObject_finsupp_nat k).1 (h.isSemisimpleObject _)

/-- Value. The category of all modules over a ring is semisimple only for the zero ring, all
modules over which are zero. -/
theorem isSemisimple_moduleCat_iff (R : Type u) [Ring R] :
    IsSemisimple (ModuleCat.{u} R) ↔ Subsingleton R := by
  refine ⟨fun h => ?_, fun _ => ⟨fun M =>
    have := Module.subsingleton R M
    isSemisimpleObject_of_isZero (ModuleCat.isZero_of_subsingleton M)⟩⟩
  have hfin : Module.Finite R (ℕ →₀ R) := ((isSemisimpleObject_moduleCat_iff _).1
    (h.isSemisimpleObject (ModuleCat.of R (ℕ →₀ R)))).2
  exact (Module.finite_finsupp_self_iff.1 hfin).resolve_right fun h' => not_finite ℕ

/-- Non-example. The category of abelian groups is not semisimple. -/
theorem not_isSemisimple_moduleCat_int : ¬ IsSemisimple (ModuleCat.{0} ℤ) :=
  fun h => not_isSemisimpleObject_int (h.isSemisimpleObject _)

/-- Property. In a semisimple abelian category every object is projective. -/
theorem projective_of_isSemisimple {C : Type u} [Category.{v} C] [Abelian C] [IsSemisimple C]
    (X : C) : Projective X :=
  Semisimple.projective_of_isSemisimple IsSemisimple.isSemisimpleObject X

/-- Property. In a semisimple abelian category every short exact sequence splits. -/
theorem nonempty_splitting_of_isSemisimple {C : Type u} [Category.{v} C] [Abelian C]
    [IsSemisimple C] (S : ShortComplex C) (hS : S.ShortExact) : Nonempty S.Splitting :=
  Semisimple.nonempty_splitting_of_shortExact IsSemisimple.isSemisimpleObject S hS

/-- Property. In a semisimple category every object that is not a zero object has a simple
direct summand. -/
theorem exists_simple_retract_of_isSemisimple {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [IsSemisimple C] (X : C) (hX : ¬ IsZero X) :
    ∃ (S : C) (i : S ⟶ X) (p : X ⟶ S), Simple S ∧ i ≫ p = 𝟙 S :=
  exists_simple_retract_of_isSemisimpleObject (IsSemisimple.isSemisimpleObject X) hX

/-- Property. In a semisimple locally finite linear abelian category the spaces of morphisms
from `X` to `Y` and from `Y` to `X` have the same dimension: both are the products of the
spaces of morphisms between the simple summands, and by Schur's lemma these vanish in both
directions unless the two summands are isomorphic. For instance `𝟙 ⟶ V ⊗ X` and
`V ⊗ X ⟶ 𝟙` have the same dimension in a fusion category. -/
theorem finrank_hom_comm_of_isSemisimple {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] (X Y : C) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) :=
  TensorCat.finrank_hom_comm_of_isSemisimple X Y

/-- Property. Every morphism `f` of a semisimple abelian category has a quasi-inverse `g`,
with `f ≫ g ≫ f = f`: the image of `f` is a direct summand of its source and of its target. -/
theorem exists_comp_comp_eq_of_isSemisimple {C : Type u} [Category.{v} C] [Abelian C]
    [IsSemisimple C] {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨s, hs⟩ := Semisimple.exists_section_of_epi IsSemisimple.isSemisimpleObject
    (Abelian.factorThruImage f)
  obtain ⟨σ⟩ := nonempty_splitting_of_isSemisimple
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π (Abelian.image.ι f))
      (cokernel.condition _)) { exact := ShortComplex.exact_cokernel _ }
  refine ⟨σ.r ≫ s, ?_⟩
  have h1 : Abelian.image.ι f ≫ σ.r = 𝟙 _ := σ.f_r
  have hf : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  calc f ≫ (σ.r ≫ s) ≫ f
      = (Abelian.factorThruImage f ≫ Abelian.image.ι f) ≫ (σ.r ≫ s) ≫
          (Abelian.factorThruImage f ≫ Abelian.image.ι f) := by rw [hf]
    _ = Abelian.factorThruImage f ≫ (Abelian.image.ι f ≫ σ.r) ≫
          (s ≫ Abelian.factorThruImage f) ≫ Abelian.image.ι f := by
        simp only [Category.assoc]
    _ = f := by
        rw [h1, hs, Category.id_comp, Category.id_comp, hf]

/-- Property. An abelian category is semisimple exactly when its objects have finite length and
each of its short exact sequences splits. -/
theorem isSemisimple_iff_hasFiniteLength_and_splitting {C : Type u} [Category.{v} C]
    [Abelian C] :
    IsSemisimple C ↔ (∀ X : C, HasFiniteLength X) ∧
      ∀ S : ShortComplex C, S.ShortExact → Nonempty S.Splitting := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  constructor
  · intro h
    exact ⟨fun X => hasFiniteLength_of_isSemisimpleObject (h.isSemisimpleObject X),
      fun S hS => nonempty_splitting_of_isSemisimple S hS⟩
  · rintro ⟨hfl, hsplit⟩
    refine ⟨fun X => ?_⟩
    induction hfl X with
    | zero X h => exact isSemisimpleObject_of_isZero h
    | step i p w hi hp hX hZ ih =>
      obtain ⟨hp⟩ := hp
      have hS : (ShortComplex.mk i p w).ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ hp
          mono_f := hi
          epi_g := Cofork.IsColimit.epi hp }
      obtain ⟨s⟩ := hsplit _ hS
      exact isSemisimpleObject_of_iso s.isoBinaryBiproduct.symm
        (isSemisimpleObject_biprod ih (isSemisimpleObject_of_simple _))

/-- Example. The finitely generated modules over a semisimple ring, for instance over a
finite-dimensional semisimple algebra, are a semisimple category: they have finite length and
they are projective, so that short exact sequences split. -/
theorem isSemisimple_fgModuleCat_of_isSemisimpleRing (A : Type u) [Ring A]
    [IsSemisimpleRing A] : IsSemisimple (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := inferInstance
  have hA : IsArtinianRing A := inferInstance
  refine isSemisimple_iff_hasFiniteLength_and_splitting.2 ⟨fun X => ?_, fun S hS => ?_⟩
  · exact FiniteModules.induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step X
      (isFiniteLength_iff_isNoetherian_isArtinian.2
        ⟨isNoetherian_of_isNoetherianRing_of_finite A X, isArtinian_of_fg_of_artinian'⟩)
  · have := hS.epi_g
    have : Module.Projective A S.X₃ := Module.projective_of_isSemisimpleRing A S.X₃
    have : Projective S.X₃ := FiniteModules.projective_of_module_projective S.X₃
    exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact
      (Projective.factorThru (𝟙 S.X₃) S.g) (Projective.factorThru_comp _ _) hS.mono_f⟩

/-- Property. An abelian category is semisimple exactly when the endomorphism ring of each of
its objects is a semisimple ring. If the rings are semisimple, every monomorphism `A ⟶ B`
splits, because the endomorphism `A ⊞ B ⟶ A ⟶ B ⟶ A ⊞ B` has a quasi-inverse, and every object
has finite length, because its subobjects are direct summands and so correspond to left ideals
of its endomorphism ring. -/
theorem isSemisimple_iff_isSemisimpleRing_end {C : Type u} [Category.{v} C] [Abelian C] :
    IsSemisimple C ↔ ∀ X : C, IsSemisimpleRing (End X) := by
  refine ⟨fun h X => isSemisimpleRing_end_of_isSemisimpleObject (h.isSemisimpleObject X),
    fun h => ?_⟩
  have hsplit : ∀ {A B : C} (i : A ⟶ B) [Mono i], ∃ r : B ⟶ A, i ≫ r = 𝟙 A :=
    fun {A B} i _ =>
      have := h (A ⊞ B)
      exists_retraction_of_isSemisimpleRing_end i
  have hfl : ∀ X : C, HasFiniteLength X := fun X => by
    have := h X
    exact (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
      (isArtinianObject_and_isNoetherianObject_of_end X fun Y => hsplit Y.arrow)
  refine isSemisimple_iff_hasFiniteLength_and_splitting.2 ⟨hfl, fun S hS => ?_⟩
  have := hS.mono_f
  obtain ⟨r, hr⟩ := hsplit S.f
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩

/-- Example. Without the abelian hypothesis the notion gives this: the category with the one
object `K²`, whose endomorphisms are the 2 × 2 matrices, is semisimple. Its object is simple
in it, since a monomorphism of this category is an injective, hence invertible, matrix,
although the projection onto the first coordinate is an idempotent endomorphism other than
zero and the identity. -/
theorem isSemisimple_fullSubcategory_plane (K : Type u) [Field K]
    (P : ObjectProperty (ModuleCat.{u} K))
    (hP : P = fun V : ModuleCat.{u} K => V = ModuleCat.of K (Fin 2 → K)) :
    IsSemisimple P.FullSubcategory ∧
      ∃ (X : P.FullSubcategory) (e : X ⟶ X), Simple X ∧ e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 X := by
  subst hP
  have hsimple : ∀ X : ObjectProperty.FullSubcategory
      fun V : ModuleCat.{u} K => V = ModuleCat.of K (Fin 2 → K), Simple X := by
    rintro ⟨V, hV⟩
    have hV' : V = ModuleCat.of K (Fin 2 → K) := hV
    subst hV'
    refine ⟨fun {Y} f _ => ?_⟩
    obtain ⟨W, hW⟩ := Y
    have hW' : W = ModuleCat.of K (Fin 2 → K) := hW
    subst hW'
    have hinj : Function.Injective f.hom.hom := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      let g : (⟨ModuleCat.of K (Fin 2 → K), hW⟩ : ObjectProperty.FullSubcategory
          fun V : ModuleCat.{u} K => V = ModuleCat.of K (Fin 2 → K)) ⟶
          ⟨ModuleCat.of K (Fin 2 → K), hW⟩ :=
        ObjectProperty.homMk (ModuleCat.ofHom
          ((LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 0).smulRight v))
      have hg : g ≫ f = 0 ≫ f := by
        rw [zero_comp]
        refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun w => ?_))
        show f.hom.hom ((w 0) • v) = 0
        rw [map_smul, hv, smul_zero]
      have hg0 : g = 0 := (cancel_mono f).1 hg
      have h1 := congrArg (fun t => t.hom.hom (Pi.single 0 1 : Fin 2 → K)) hg0
      have h2 : ((Pi.single 0 1 : Fin 2 → K) 0) • v = 0 := h1
      simpa using h2
    constructor
    · rintro hiso rfl
      have h1 : Function.Injective (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) := hinj
      have h2 := @h1 (Pi.single 0 1) 0 (by simp)
      have h3 := congrFun h2 0
      simp at h3
    · intro _
      have hbij : Function.Bijective f.hom.hom :=
        ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
      have : IsIso f.hom := (ConcreteCategory.isIso_iff_bijective f.hom).2 hbij
      exact (ObjectProperty.isIso_hom_iff f).1 this
  refine ⟨⟨fun X => ?_⟩, ⟨ModuleCat.of K (Fin 2 → K), rfl⟩,
    ObjectProperty.homMk (ModuleCat.ofHom
      ((LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 0).smulRight (Pi.single 0 1))),
    hsimple _, ?_, ?_, ?_⟩
  · have := hsimple X
    exact isSemisimpleObject_of_simple X
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun w => ?_))
    show ((w 0 • (Pi.single 0 1 : Fin 2 → K)) 0) • (Pi.single 0 1 : Fin 2 → K) =
      w 0 • (Pi.single 0 1 : Fin 2 → K)
    simp
  · intro h
    have h1 := congrArg (fun t => t.hom.hom (Pi.single 0 1 : Fin 2 → K) 0) h
    have h2 : ((Pi.single 0 1 : Fin 2 → K) 0 • (Pi.single 0 1 : Fin 2 → K)) 0 = 0 := h1
    simp at h2
  · intro h
    have h1 := congrArg (fun t => t.hom.hom (Pi.single 1 1 : Fin 2 → K) 1) h
    have h2 : ((Pi.single 1 1 : Fin 2 → K) 0 • (Pi.single 0 1 : Fin 2 → K)) 1 =
      (Pi.single 1 1 : Fin 2 → K) 1 := h1
    simp at h2

end SemisimpleCategory

/-! ### Locally finite and finite categories -/

section LocallyFinite

variable {k : Type u} [Field k]

/-- Example. The category of finite-dimensional vector spaces is locally finite. -/
theorem isLocallyFinite_fgModuleCat : IsLocallyFinite k (FGModuleCat.{u} k) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom _ _ := inferInstance
  hasFiniteLength := hasFiniteLength_fgModuleCat

/-- Non-example. The category of all vector spaces over a field is not locally finite: the
endomorphisms of a space of countably infinite dimension are not finite dimensional. -/
theorem not_isLocallyFinite_moduleCat : ¬ IsLocallyFinite k (ModuleCat.{u} k) := by
  intro h
  let V : ModuleCat.{u} k := ModuleCat.of k (ℕ →₀ k)
  have h1 : Module.Finite k (V ⟶ V) := h.finite_hom V V
  exact not_finite_end_finsupp_nat k
    (Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k) (M := V) (N := V)))

/-- Property. A linear abelian category is locally finite exactly when its morphism spaces
are finite-dimensional and each of its objects is Artinian and Noetherian; locally finite
categories are also called artinian. -/
theorem isLocallyFinite_iff_isArtinianObject_and_isNoetherianObject (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] :
    IsLocallyFinite k C ↔ (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧
      ∀ X : C, IsArtinianObject X ∧ IsNoetherianObject X :=
  ⟨fun h => ⟨h.finite_hom, fun X =>
    (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 (h.hasFiniteLength X)⟩,
  fun h =>
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := h.1
      hasFiniteLength := fun X =>
        (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2 (h.2 X) }⟩

/-- Property. A locally finite category has direct sums of two objects. -/
theorem isLocallyFinite_hasBinaryBiproducts (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] : HasBinaryBiproducts C := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  infer_instance

/-- Non-example. The vector spaces of dimension at most one, with all linear maps between
them, have finite-dimensional morphism spaces and objects of finite length, but a line has
no direct sum with itself there: they are not an abelian category, hence not locally
finite. -/
theorem not_isLocallyFinite_dimLEOne (K : Type u) [Field K]
    (P : ObjectProperty (ModuleCat.{u} K))
    (hP : P = fun V : ModuleCat.{u} K => Module.Finite K V ∧ Module.finrank K V ≤ 1) :
    (∀ X Y : P.FullSubcategory, Module.Finite K (X ⟶ Y)) ∧
      (∀ X : P.FullSubcategory, HasFiniteLength X) ∧ ¬ IsLocallyFinite K P.FullSubcategory := by
  subst hP
  exact ⟨ModuleSub.dimLEOne_finite_hom K, fun X =>
    ModuleSub.induction_of_isFiniteLength (ModuleSub.dimLEOne_isSubquotientClosed K)
      HasFiniteLength (fun X h => .zero X h)
      (fun i p w hi hp hX hZ => .step i p w hi hp hX hZ) X
      (ModuleSub.dimLEOne_isFiniteLength K X),
    fun h => ModuleSub.dimLEOne_not_hasBinaryBiproducts K
      (@isLocallyFinite_hasBinaryBiproducts K _ _ _ _ _ h)⟩

/-- Non-example. Finite length does not follow from the other two clauses. The sequences
`V₀ ⟶ V₁ ⟶ V₂ ⟶ ⋯` of finite-dimensional vector spaces whose maps are isomorphisms from
some index on, with the commuting ladders as morphisms, are an abelian category with
finite-dimensional morphism spaces. But the constant sequence `K ⟶ K ⟶ ⋯` contains the
sequences `0 ⟶ ⋯ ⟶ 0 ⟶ K ⟶ K ⟶ ⋯` as a strictly decreasing chain of subobjects, so it is
not of finite length, and the category is not locally finite. -/
theorem not_isLocallyFinite_eventuallyIso (K : Type u) [Field K]
    (P : ObjectProperty (ℕ ⥤ FGModuleCat.{u} K))
    (hP : P = fun F : ℕ ⥤ FGModuleCat.{u} K =>
      ∃ N : ℕ, ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)))) :
    (∃ a : Abelian P.FullSubcategory,
        a.toPreadditive = (inferInstance : Preadditive P.FullSubcategory)) ∧
      (∀ X Y : P.FullSubcategory, Module.Finite K (X ⟶ Y)) ∧
      ¬ IsLocallyFinite K P.FullSubcategory := by
  subst hP
  refine ⟨Sequences.eventuallyIso_abelian K, Sequences.eventuallyIso_finite_hom, fun h => ?_⟩
  have h' : IsLocallyFinite K (Sequences.eventuallyIso K).FullSubcategory := h
  exact Sequences.not_isArtinianObject_tail K
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (Sequences.tail K 0)).1
      (h'.hasFiniteLength _)).1

/-- Property (Schur's lemma). Over an algebraically closed field, the endomorphisms of a
simple object of a locally finite category are the scalars. -/
theorem finrank_end_simple_eq_one [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [h : IsLocallyFinite k C] (X : C) [Simple X] :
    Module.finrank k (X ⟶ X) = 1 := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have := h.finite_hom X X
  exact finrank_endomorphism_simple_eq_one k X

/-- Property (Schur's lemma). Over an algebraically closed field, two simple objects of a
locally finite category have no nonzero morphism between them exactly when they are not
isomorphic. -/
theorem finrank_hom_simple_eq_zero_iff [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [h : IsLocallyFinite k C] (X Y : C) [Simple X] [Simple Y] :
    Module.finrank k (X ⟶ Y) = 0 ↔ IsEmpty (X ≅ Y) := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have := h.finite_hom X X
  have := h.finite_hom X Y
  exact finrank_hom_simple_simple_eq_zero_iff k X Y

/-- Property (the Krull–Schmidt theorem in a locally finite category). Every object of a
locally finite category is a direct sum of finitely many indecomposable objects, and any
other such decomposition has the same summands up to order and isomorphism. -/
theorem exists_indecomposable_sum_of_isLocallyFinite (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [HasBinaryBiproducts C]
    [h : IsLocallyFinite k C] (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      ((∀ i, Indecomposable (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) ∧
        ∀ (m : ℕ) (T : Fin m → C) (c : Bicone T), (∀ j, Indecomposable (T j)) →
          c.IsBilimit → (X ≅ c.pt) → ∃ e : Fin n ≃ Fin m, ∀ i, Nonempty (S i ≅ T (e i)) := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨eb⟩⟩ := exists_indecomposable_sum_of_hasFiniteLength
    (h.hasFiniteLength X)
  exact ⟨n, S, b, ⟨hS, ⟨hb⟩, ⟨eb⟩⟩, fun m T c hT hc ec =>
    exists_equiv_of_indecomposable_sum_of_hasFiniteLength (h.hasFiniteLength X) b c hb hc hS hT
      eb ec⟩

/-- Example. The category of finite-dimensional vector spaces is a finite abelian category:
every object is projective and the ground field is the only simple object. -/
theorem isFiniteAbelian_fgModuleCat : IsFiniteAbelian k (FGModuleCat.{u} k) where
  toIsLocallyFinite := isLocallyFinite_fgModuleCat
  enoughProjectives := fgModuleCat_enoughProjectives
  finite_simples := fgModuleCat_finite_simples

/-- Example. The finitely generated modules over a finite-dimensional algebra over a field
form a finite abelian category: they are finite dimensional, free modules of finite rank
are projective and map onto every module, and every simple module is a composition factor
of the algebra. -/
theorem isFiniteAbelian_fgModuleCat_algebra (k : Type w) [Field k] (A : Type u) [Ring A]
    [Algebra k A] [Module.Finite k A] : IsFiniteAbelian k (FGModuleCat.{u} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := FiniteModules.finite_hom k A
      hasFiniteLength := fun X =>
        FiniteModules.induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step X
          (FiniteModules.isFiniteLength_of_fgModuleCat k A X)
      enoughProjectives := FiniteModules.enoughProjectives
      finite_simples := FiniteModules.finite_simples }

/-- Property. In a finite abelian category every object is a quotient of a projective
object. -/
theorem exists_projective_epi {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [h : IsFiniteAbelian k C] (X : C) : ∃ (P : C) (f : P ⟶ X), Projective P ∧ Epi f := by
  have := h.enoughProjectives
  exact ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩

/-- Property. A locally finite category has enough projectives exactly when each of its
simple objects `S` has a projective cover: a projective object `P` with an epimorphism
`p : P ⟶ S` such that every epimorphism `g : Q ⟶ S` from a projective object is `h ≫ p` for
an epimorphism `h : Q ⟶ P`. -/
theorem enoughProjectives_iff_projectiveCover {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [h : IsLocallyFinite k C] :
    EnoughProjectives C ↔
      ∀ S : C, Simple S → ∃ (P : C) (p : P ⟶ S), Projective P ∧ Epi p ∧
        ∀ (Q : C) (g : Q ⟶ S), Projective Q → Epi g → ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  refine enoughProjectives_iff_forall_simple_exists_projectiveCover k h.finite_hom
    (fun P zero step X => ?_)
  induction h.hasFiniteLength X with
  | zero X hX => exact zero X hX
  | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ

/-- Property. In a finite abelian category every object `X` has a projective cover: an
epimorphism `p : P ⟶ X` from a projective object such that a morphism `q` to `P` is an
epimorphism as soon as `q ≫ p` is one. -/
theorem exists_projectiveCover_of_isFiniteAbelian {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [h : IsFiniteAbelian k C] (X : C) :
    ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have := h.enoughProjectives
  exact exists_projectiveCover k h.finite_hom
    ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩

/-- Property. A finite abelian category has a projective generator: a projective object
that maps onto every simple object. -/
theorem exists_projective_generator {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [h : IsFiniteAbelian k C] :
    ∃ P : C, Projective P ∧ ∀ S : C, Simple S → ∃ f : P ⟶ S, Epi f := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have := h.enoughProjectives
  obtain ⟨n, S, -, hS⟩ := h.finite_simples
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine ⟨⨁ fun i => Projective.over (S i), ⟨fun {E X} f e _ => ?_⟩, fun X hX => ?_⟩
  · exact ⟨biproduct.desc fun i =>
      Projective.factorThru (biproduct.ι (fun i => Projective.over (S i)) i ≫ f) e, by
      ext i
      simp⟩
  · obtain ⟨i, ⟨e⟩⟩ := hS X hX
    exact ⟨biproduct.π (fun i => Projective.over (S i)) i ≫ Projective.π (S i) ≫ e.inv,
      epi_comp _ _⟩

/-- Property. A projective generator `P` of a finite abelian category detects morphisms: for
every non-zero morphism `f : X ⟶ Y` there is a morphism `g : P ⟶ X` with `g ≫ f ≠ 0`, so
that the functor of morphisms from `P` is faithful. -/
theorem exists_projective_generator_comp_ne_zero {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [h : IsFiniteAbelian k C] :
    ∃ P : C, Projective P ∧ (∀ S : C, Simple S → ∃ f : P ⟶ S, Epi f) ∧
      ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∃ g : P ⟶ X, g ≫ f ≠ 0 := by
  obtain ⟨P, hP, hS⟩ := exists_projective_generator (k := k) (C := C)
  refine ⟨P, hP, hS, fun {X Y} f hf => ?_⟩
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have hne : ¬ IsZero (Abelian.image f) := fun hz => hf (by
    rw [← Abelian.image.fac f, hz.eq_of_tgt (Abelian.factorThruImage f) 0, zero_comp])
  obtain ⟨S, q, hSimple, hq⟩ : ∃ (S : C) (q : Abelian.image f ⟶ S), Simple S ∧ Epi q := by
    cases h.hasFiniteLength (Abelian.image f) with
    | zero _ hz => exact absurd hz hne
    | step i p w hi hp _ hZ =>
      obtain ⟨hp⟩ := hp
      exact ⟨_, p, hZ, Cofork.IsColimit.epi hp⟩
  obtain ⟨π, hπ⟩ := hS S hSimple
  refine ⟨Projective.factorThru π (Abelian.factorThruImage f ≫ q), fun h0 => ?_⟩
  have h1 : Projective.factorThru π (Abelian.factorThruImage f ≫ q) ≫
      Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, h0, zero_comp]
  have h2 : π = 0 := by
    rw [← Projective.factorThru_comp π (Abelian.factorThruImage f ≫ q), ← Category.assoc, h1,
      zero_comp]
  subst h2
  exact Simple.not_isZero S (IsZero.of_epi_eq_zero (0 : P ⟶ S) rfl)

/-- Property. A locally finite category is a finite abelian category exactly when each of
its simple objects is a quotient of a projective object and some finite set of objects
contains an isomorphic copy of every simple object. -/
theorem isFiniteAbelian_iff_of_isLocallyFinite {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [h : IsLocallyFinite k C] :
    IsFiniteAbelian k C ↔
      (∀ S : C, Simple S → ∃ (P : C) (π : P ⟶ S), Projective P ∧ Epi π) ∧
        ∃ s : Finset C, ∀ X : C, Simple X → ∃ Y ∈ s, Nonempty (X ≅ Y) := by
  classical
  constructor
  · intro hf
    have := hf.enoughProjectives
    obtain ⟨n, S, -, hS⟩ := hf.finite_simples
    refine ⟨fun S _ => ⟨Projective.over S, Projective.π S, inferInstance, inferInstance⟩,
      Finset.univ.image S, fun X hX => ?_⟩
    obtain ⟨i, hi⟩ := hS X hX
    exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩
  · rintro ⟨hP, s, hs⟩
    refine { h with enoughProjectives := ?_, finite_simples := ?_ }
    · obtain ⟨a, ha⟩ := h.abelian
      subst ha
      refine enoughProjectives_of_simple (fun P zero step X => ?_) hP
      induction h.hasFiniteLength X with
      | zero X hX => exact zero X hX
      | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ
    · let t : Finset C := s.filter fun Y => Simple Y
      refine ⟨t.card, fun i => (t.equivFin.symm i).1, fun i => ?_, fun X hX => ?_⟩
      · exact (Finset.mem_filter.1 (t.equivFin.symm i).2).2
      · obtain ⟨Y, hY, ⟨e⟩⟩ := hs X hX
        have hYt : Y ∈ t := Finset.mem_filter.2 ⟨hY, Simple.of_iso e.symm⟩
        exact ⟨t.equivFin ⟨Y, hYt⟩, ⟨by simpa using e⟩⟩

/-- Non-example. The category of all vector spaces over a field is not a finite abelian
category. -/
theorem not_isFiniteAbelian_moduleCat : ¬ IsFiniteAbelian k (ModuleCat.{u} k) :=
  fun h => not_isLocallyFinite_moduleCat h.toIsLocallyFinite

open scoped Polynomial ModuleCat in
/-- Non-example. Enough projectives do not follow from the other clauses of a finite abelian
category. The modules over the polynomial ring `K[X]` that are finite dimensional over `K`
and on which `X` acts nilpotently are a locally finite category with a single simple object
up to isomorphism, the line on which `X` acts by zero; but they do not have enough
projectives, since a projective object mapping onto that line would map onto `K[X] / (X ^ n)`
for every `n` although some power of `X` kills it. So they are not a finite abelian
category. -/
theorem not_isFiniteAbelian_nilpotent (K : Type u) [Field K]
    (P : ObjectProperty (ModuleCat.{u} K[X]))
    (hP : P = fun M : ModuleCat.{u} K[X] =>
      Module.Finite K M ∧ ∃ n : ℕ, ∀ m : M, (Polynomial.X ^ n : K[X]) • m = 0) :
    IsLocallyFinite K P.FullSubcategory ∧
      (∃ S : P.FullSubcategory, Simple S ∧
        ∀ T : P.FullSubcategory, Simple T → Nonempty (T ≅ S)) ∧
      ¬ EnoughProjectives P.FullSubcategory ∧ ¬ IsFiniteAbelian K P.FullSubcategory := by
  subst hP
  refine ⟨?_, ⟨ModuleSub.nilpotentQuotient K 1, ModuleSub.nilpotentQuotient_one_simple K,
    fun T hT => @ModuleSub.nilpotent_simple_iso K _ T hT⟩,
    ModuleSub.nilpotent_not_enoughProjectives K,
    fun h => ModuleSub.nilpotent_not_enoughProjectives K h.enoughProjectives⟩
  exact
    { abelian := ModuleSub.nilpotent_abelian K
      finite_hom := ModuleSub.nilpotent_finite_hom K
      hasFiniteLength := fun X =>
        ModuleSub.induction_of_isFiniteLength (ModuleSub.nilpotent_isSubquotientClosed K)
          HasFiniteLength (fun X h => .zero X h)
          (fun i p w hi hp hX hZ => .step i p w hi hp hX hZ) X
          (ModuleSub.nilpotent_isFiniteLength K X) }

/-- Property. In a finite abelian category every family of pairwise non-isomorphic simple
objects is finite. -/
theorem isFiniteAbelian_finite_of_simple_family (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C] (ι : Type w) (L : ι → C)
    (hL : ∀ a, Simple (L a)) (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b) : Finite ι :=
  finite_of_finite_simples (IsFiniteAbelian.finite_simples k) L hL hinj

end LocallyFinite

/-! ### Multitensor and tensor categories -/

section Tensor

variable {k : Type u} [Field k]

/-- Example. The category of finite-dimensional vector spaces is a multitensor category. -/
theorem isMultitensor_fgModuleCat : IsMultitensor k (FGModuleCat.{u} k) where
  toIsLocallyFinite := isLocallyFinite_fgModuleCat
  rigid := fgModuleCat_nonempty_rigidCategory
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance

/-- Non-example. The finite-dimensional representations of the monoid `{0, 1}` under
multiplication are a locally finite linear abelian monoidal category with bilinear tensor
product, but not a multitensor category: the line on which `0` acts by zero has no dual. -/
theorem not_isMultitensor_fdRep_monoid (K : Type u) [Field K] :
    ¬ IsMultitensor K (FDRep K (ZMod 2)) :=
  fun h => fdRep_zmod_two_not_rigid K h.rigid

/-- Property. In a multitensor category every object has a right dual. -/
theorem exists_rightDual {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsMultitensor k C] (X : C) :
    ∃ Y : C, Nonempty (ExactPairing X Y) := by
  obtain ⟨r⟩ := h.rigid
  exact ⟨Xᘁ, ⟨inferInstance⟩⟩

/-- Property. In a multitensor category every object has a left dual. -/
theorem exists_leftDual {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsMultitensor k C] (X : C) :
    ∃ Y : C, Nonempty (ExactPairing Y X) := by
  obtain ⟨r⟩ := h.rigid
  exact ⟨ᘁX, ⟨inferInstance⟩⟩

/-- Property. In a multitensor category the tensor product of morphisms is bilinear. -/
theorem tensorHom_bilinear {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsMultitensor k C] {W X Y Z : C} (a : k) (f f' : W ⟶ X)
    (g g' : Y ⟶ Z) :
    (a • f + f') ⊗ₘ g = a • (f ⊗ₘ g) + f' ⊗ₘ g ∧
      f ⊗ₘ (a • g + g') = a • (f ⊗ₘ g) + f ⊗ₘ g' := by
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp, Preadditive.comp_add,
    MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

/-- Property. In a multitensor category the tensor product is exact in each variable:
tensoring with an object on either side preserves finite limits and finite colimits,
because it has a left and a right adjoint, tensoring with the duals. -/
theorem tensor_biexact {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsMultitensor k C] (X : C) :
    (PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X)) ∧
      PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X) := by
  obtain ⟨r⟩ := h.rigid
  have h1 : PreservesLimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction X (Xᘁ)).rightAdjoint_preservesLimits
  have h2 : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have h3 : PreservesLimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  have h4 : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
  exact ⟨⟨⟨fun J _ _ => inferInstance⟩, ⟨fun J _ _ => inferInstance⟩⟩,
    ⟨fun J _ _ => inferInstance⟩, ⟨fun J _ _ => inferInstance⟩⟩

/-- Property. In a rigid monoidal abelian category the tensor product is additive in each
variable, because tensoring with an object has an adjoint, tensoring with its dual. So the
additivity of the tensor product follows from the other clauses of a multitensor category:
a locally finite rigid monoidal linear category is a multitensor category exactly when its
tensor product commutes with scalar multiplication in each variable. -/
theorem isMultitensor_iff_smul_whisker {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] :
    IsMultitensor k C ↔ IsLocallyFinite k C ∧ Nonempty (RigidCategory C) ∧
      (∀ (a : k) (X : C) {Y Z : C} (f : Y ⟶ Z), X ◁ (a • f) = a • (X ◁ f)) ∧
      ∀ (a : k) {Y Z : C} (f : Y ⟶ Z) (X : C), (a • f) ▷ X = a • (f ▷ X) := by
  refine ⟨fun h => ⟨h.toIsLocallyFinite, h.rigid, fun a X _ _ f => ?_, fun a _ _ f X => ?_⟩, ?_⟩
  · have := h.monoidalPreadditiveB
    have := h.monoidalLinear
    exact MonoidalLinear.whiskerLeft_smul X a f
  · have := h.monoidalPreadditiveB
    have := h.monoidalLinear
    exact MonoidalLinear.smul_whiskerRight a f X
  · rintro ⟨hlf, ⟨r⟩, hl, hr⟩
    have hb : HasBinaryBiproducts C := by
      obtain ⟨a, ha⟩ := hlf.abelian
      subst ha
      infer_instance
    have hL : ∀ X : C, (tensorLeft X).Additive := fun X => by
      have : (tensorLeft X).IsRightAdjoint := (tensorLeftAdjunction X (Xᘁ)).isRightAdjoint
      exact Functor.additive_of_preserves_binary_products _
    have hR : ∀ X : C, (tensorRight X).Additive := fun X => by
      have : (tensorRight X).IsRightAdjoint := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
      exact Functor.additive_of_preserves_binary_products _
    have hadd : MonoidalPreadditive C :=
      { whiskerLeft_zero := fun {X Y Z} => (tensorLeft X).map_zero Y Z
        zero_whiskerRight := fun {X Y Z} => (tensorRight X).map_zero Y Z
        whiskerLeft_add := fun {X Y Z} f g => (tensorLeft X).map_add
        add_whiskerRight := fun {X Y Z} f g => (tensorRight X).map_add }
    exact
      { hlf with
        rigid := ⟨r⟩
        monoidalPreadditiveB := hadd
        monoidalLinear := { whiskerLeft_smul := fun X _ _ a f => hl a X f
                            smul_whiskerRight := fun a _ _ f X => hr a f X } }

/-- Non-example. Bilinearity of the tensor product does not follow from the other clauses
of a multitensor category, nor from those of a fusion category: there is a monoidal linear
category over the complex numbers that is finite abelian, semisimple and rigid, whose tensor
product is additive in each variable and whose unit object has only the scalars as
endomorphisms, but which is not a multitensor category. Such are the finite-dimensional
complex representations of the group of order two, when a complex number acts on morphisms as
itself where the generator acts trivially and as its complex conjugate where the generator
acts by `-1`: on the identity of the sign line the scalar `i` acts as `-i` before tensoring
with the sign line and as `i` after. -/
theorem exists_rigid_not_isMultitensor :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C),
      IsFiniteAbelian ℂ C ∧ IsSemisimple C ∧ Nonempty (RigidCategory C) ∧
        MonoidalPreadditive C ∧ Function.Bijective (algebraMap ℂ (End (𝟙_ C))) ∧
        ¬ IsMultitensor ℂ C := by
  refine ⟨FDRep ℂ ℤˣ, inferInstance, inferInstance, parityLinear, inferInstance, ?_⟩
  let _ : Linear ℂ (FDRep ℂ ℤˣ) := parityLinear
  exact ⟨
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := parityLinear_finite_hom
      hasFiniteLength :=
        fdRep_induction_simple_extension ℂ ℤˣ HasFiniteLength.zero HasFiniteLength.step
      enoughProjectives := fdRep_enoughProjectives_of_mul_self Int.units_mul_self two_ne_zero
      finite_simples := fdRep_intUnits_finite_simples ℂ },
    ⟨fun X => .of_bicone
      (fdRep_exists_bicone_simple_of_mul_self Int.units_mul_self two_ne_zero X)⟩,
    fdRep_nonempty_rigidCategory ℂ ℤˣ, inferInstance, parityLinear_unit_end_bijective,
    fun h => parityLinear_not_monoidalLinear h.monoidalPreadditiveB h.monoidalLinear⟩

/-- Property. The two sides of the tensor product play the same part in the notion: a multitensor
category is one for the reversed tensor product as well. -/
theorem isMultitensor_reverseMonoidal {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (h : IsMultitensor k C) :
    @IsMultitensor k _ C _ _ _ (PrTensorLemmas.reverseMonoidal C) :=
  @IsMultitensor.mk k _ C _ _ _ (PrTensorLemmas.reverseMonoidal C) h.toIsLocallyFinite
    (PrTensorLemmas.nonempty_rigidCategory_reverseMonoidal h.rigid)
    (PrTensorLemmas.monoidalPreadditive_reverseMonoidal h.monoidalPreadditiveB)
    (PrTensorLemmas.monoidalLinear_reverseMonoidal k h.monoidalPreadditiveB h.monoidalLinear)

/-- Non-example. Right duals alone do not make a multitensor category: the finite-dimensional
comodules over Takeuchi's Hopf algebra are a locally finite monoidal category with a bilinear tensor
product in which every object has a right dual, but some object has no left dual. -/
theorem exists_hasRightDual_not_isMultitensor :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℚ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C),
      IsLocallyFinite ℚ C ∧ MonoidalLinear ℚ C ∧ (∀ X : C, Nonempty (HasRightDual X)) ∧
        ¬ IsMultitensor ℚ C := by
  obtain ⟨X, hX⟩ := FDComod.exists_isEmpty_exactPairing ℚ
  refine ⟨FDComod ℚ (TakeuchiHopf ℚ 0), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨⟨inferInstance, rfl⟩,
      fun M N => inferInstanceAs (Module.Finite ℚ (FDComod.homSubmodule M N)),
      FDComod.induction_simple_extension .zero .step⟩, inferInstance,
    FDComod.nonempty_hasRightDual, fun h => ?_⟩
  obtain ⟨r⟩ := h.rigid
  exact (hX _).false (r.leftDual X).exact

/-- Non-example. Left duals alone do not make a multitensor category: such is the category of
`exists_hasRightDual_not_isMultitensor` with the reversed tensor product. -/
theorem exists_hasLeftDual_not_isMultitensor :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℚ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C),
      IsLocallyFinite ℚ C ∧ MonoidalLinear ℚ C ∧ (∀ X : C, Nonempty (HasLeftDual X)) ∧
        ¬ IsMultitensor ℚ C := by
  obtain ⟨C, _, _, _, _, hp, h1, h2, h3, h4⟩ := exists_hasRightDual_not_isMultitensor
  exact ⟨C, ‹_›, ‹_›, ‹_›, PrTensorLemmas.reverseMonoidal C,
    PrTensorLemmas.monoidalPreadditive_reverseMonoidal hp, h1,
    PrTensorLemmas.monoidalLinear_reverseMonoidal ℚ hp h2,
    fun X => PrTensorLemmas.nonempty_hasLeftDual_reverseMonoidal (h3 X),
    fun h => h4 (@isMultitensor_reverseMonoidal ℚ _ C _ _ _ (PrTensorLemmas.reverseMonoidal C) h)⟩

/-- Non-example. Linearity in one variable does not make a multitensor category: on the 2 × 2
matrices of complex vector spaces let a complex number act on the entries of the first column as
itself and on those of the second column as its conjugate. Then `X ◁ f` is linear in `f`, and all
other clauses of a multitensor category hold, but `f ▷ X` is not linear in `f`. -/
theorem exists_whiskerLeft_smul_not_isMultitensor :
    ∃ (C : Type 1) (_ : Category.{1} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C),
      IsLocallyFinite ℂ C ∧ Nonempty (RigidCategory C) ∧ MonoidalPreadditive C ∧
        (∀ (a : ℂ) (X : C) {Y Z : C} (f : Y ⟶ Z), X ◁ (a • f) = a • (X ◁ f)) ∧
          ¬ IsMultitensor ℂ C := by
  have h := EndPair.isMultifusion
  have hp := h.monoidalPreadditiveB
  have hl := h.monoidalLinear
  have he : EndPair.mulEnd (1, -1) ≫ EndPair.mulEnd (1, -1) = 𝟙 (𝟙_ EndPair.Cat) := by
    apply EndPair.eq_of_value
    change ((1, -1) : ℂ × ℂ) • (((1, -1) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ)) = (1, 1)
    simp
  refine ⟨EndPair.Cat, inferInstance, inferInstance, unitLinear he, inferInstance,
    @IsLocallyFinite.mk ℂ _ _ _ _ (unitLinear he) h.abelian
      (fun X Y => @unitLinear_finite_hom _ _ _ _ _ _ he X Y (h.finite_hom X Y)) h.hasFiniteLength,
    h.rigid, hp, whiskerLeft_unitLinear he, fun h' => ?_⟩
  have hm := @IsMultitensor.monoidalLinear ℂ _ _ _ _ (unitLinear he) _ h'
  have hs := EndPair.value_snd_eq_fst (leftUnitAction_eq_of_smul_whiskerRight he
    (fun a _ _ f X => @MonoidalLinear.smul_whiskerRight ℂ _ _ _ _ (unitLinear he) _ _ hm a _ _ f X)
    EndPair.swap)
  rw [EndPair.value_mulEnd] at hs
  norm_num at hs

/-- Non-example. Linearity in the other variable alone does not make a multitensor category either:
such is the category of `exists_whiskerLeft_smul_not_isMultitensor` with the reversed tensor
product. -/
theorem exists_smul_whiskerRight_not_isMultitensor :
    ∃ (C : Type 1) (_ : Category.{1} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C),
      IsLocallyFinite ℂ C ∧ Nonempty (RigidCategory C) ∧ MonoidalPreadditive C ∧
        (∀ (a : ℂ) {Y Z : C} (f : Y ⟶ Z) (X : C), (a • f) ▷ X = a • (f ▷ X)) ∧
          ¬ IsMultitensor ℂ C := by
  obtain ⟨C, _, _, _, _, h1, h2, h3, h4, h5⟩ := exists_whiskerLeft_smul_not_isMultitensor
  exact ⟨C, ‹_›, ‹_›, ‹_›, PrTensorLemmas.reverseMonoidal C, h1,
    PrTensorLemmas.nonempty_rigidCategory_reverseMonoidal h2,
    PrTensorLemmas.monoidalPreadditive_reverseMonoidal h3, fun a _ _ f X => h4 a X f,
    fun h => h5 (@isMultitensor_reverseMonoidal ℂ _ C _ _ _ (PrTensorLemmas.reverseMonoidal C) h)⟩

/-- Example. The category of finite-dimensional vector spaces is a tensor category. -/
theorem isTensor_fgModuleCat : IsTensor k (FGModuleCat.{u} k) where
  toIsMultitensor := isMultitensor_fgModuleCat
  unit_end := fgModuleCat_unit_end

/-- Property. In a tensor category the endomorphisms of the unit object form a vector
space of dimension one. -/
theorem finrank_end_unit {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsTensor k C] : Module.finrank k (End (𝟙_ C)) = 1 := by
  have e : k ≃ₗ[k] End (𝟙_ C) :=
    LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) h.unit_end
  rw [← e.finrank_eq, Module.finrank_self]

/-- Property. The condition on the unit object of a tensor category says that its algebra of
endomorphisms is isomorphic to the ground field. -/
theorem isTensor_iff_nonempty_algEquiv {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] :
    IsTensor k C ↔ IsMultitensor k C ∧ Nonempty (End (𝟙_ C) ≃ₐ[k] k) := by
  refine ⟨fun h => ⟨h.toIsMultitensor,
    ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) h.unit_end).symm⟩⟩, ?_⟩
  rintro ⟨h, ⟨e⟩⟩
  refine { h with unit_end := ?_ }
  have : ⇑(algebraMap k (End (𝟙_ C))) = ⇑e.symm := by
    ext a
    rw [← e.symm.commutes a]
    rfl
  rw [this]
  exact e.symm.bijective

/-- Property. Over an algebraically closed field, a multitensor category whose unit object is
simple is a tensor category. -/
theorem isTensor_of_simple_unit [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [h : IsMultitensor k C] [Simple (𝟙_ C)] :
    IsTensor k C := by
  refine { h with unit_end := ?_ }
  have hf : Module.Finite k (End (𝟙_ C)) := h.finite_hom (𝟙_ C) (𝟙_ C)
  have h1 : Module.finrank k (End (𝟙_ C)) = 1 := finrank_end_simple_eq_one (𝟙_ C)
  have : Nontrivial (End (𝟙_ C)) := ⟨⟨𝟙 _, 0, id_nonzero (𝟙_ C)⟩⟩
  have hinj : Function.Injective (Algebra.linearMap k (End (𝟙_ C))) :=
    (algebraMap k (End (𝟙_ C))).injective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h1, Module.finrank_self])).1 hinj⟩

end Tensor

/-! ### Multifusion and fusion categories -/

section Fusion

variable {k : Type u} [Field k]

/-- Example. The category of finite-dimensional vector spaces is a multifusion category. -/
theorem isMultifusion_fgModuleCat : IsMultifusion k (FGModuleCat.{u} k) where
  toIsMultitensor := isMultitensor_fgModuleCat
  enoughProjectives := fgModuleCat_enoughProjectives
  finite_simples := fgModuleCat_finite_simples
  isSemisimpleObject := isSemisimpleObject_fgModuleCat

/-- Example. The category of finite-dimensional vector spaces is a fusion category. -/
theorem isFusion_fgModuleCat : IsFusion k (FGModuleCat.{u} k) where
  toIsMultifusion := isMultifusion_fgModuleCat
  unit_end := fgModuleCat_unit_end

/-- Property. In a multifusion category every object is projective. -/
theorem projective_of_isMultifusion {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [h : IsMultifusion k C] (X : C) : Projective X := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  exact Semisimple.projective_of_isSemisimple IsSemisimple.isSemisimpleObject X

/-- Property (Proposition 4.8.1 of Etingof, Gelaki, Nikshych and Ostrik). In a semisimple
multitensor category the right and the left dual of a simple object are isomorphic, so the
object is isomorphic to its double dual. -/
theorem nonempty_iso_rightDual_leftDual_of_isSemisimple (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C]
    [IsSemisimple C] (X Y Z : C) [Simple X] [ExactPairing X Y] [ExactPairing Z X] :
    Nonempty (Y ≅ Z) :=
  IsMultitensor.nonempty_iso_of_exactPairing k X Y Z

/-- Property (Proposition 4.8.4 of Etingof, Gelaki, Nikshych and Ostrik). In a semisimple
tensor category over an algebraically closed field neither trace of a simple object is zero:
for an object `X'` that is both a right and a left dual of a simple object `X`, the composites
of the coevaluation of the one pairing and the evaluation of the other are not zero. -/
theorem trace_ne_zero_of_isSemisimple (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    [IsSemisimple C] (X X' : C) [Simple X] [ExactPairing X X'] [ExactPairing X' X] :
    Pivotal.rightTrace X X' (𝟙 X) ≠ 0 ∧ Pivotal.leftTrace X X' (𝟙 X) ≠ 0 := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have hsplit : ∀ Y : C, Simple Y → ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y := fun Y _ f =>
    have := IsLocallyFinite.finite_hom (k := k) Y Y
    (endomorphism_simple_eq_smul_id k f).imp fun _ hc => hc.symm
  exact ⟨rightTrace_id_ne_zero_of_simple k hsplit X X',
    leftTrace_id_ne_zero_of_simple k hsplit X X'⟩

/-- Property. The unit object of a fusion category is simple. -/
theorem simple_unit_of_isFusion {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsFusion k C] : Simple (𝟙_ C) :=
  simple_of_exists_bicone_simple_of_bijective k (exists_bicone_simple k (𝟙_ C)) h.unit_end

/-- Property. Over an algebraically closed field, a fusion category is the same as a
multifusion category whose unit object is simple. -/
theorem isFusion_iff_simple_unit [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] :
    IsFusion k C ↔ IsMultifusion k C ∧ Simple (𝟙_ C) := by
  refine ⟨fun h => ⟨h.toIsMultifusion, simple_unit_of_isFusion (k := k)⟩, ?_⟩
  rintro ⟨h, h1⟩
  exact { h with unit_end := (isTensor_of_simple_unit (k := k) (C := C)).unit_end }

/-- Property. The condition on the unit object of a fusion category says that its algebra of
endomorphisms is isomorphic to the ground field. -/
theorem isFusion_iff_nonempty_algEquiv {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] :
    IsFusion k C ↔ IsMultifusion k C ∧ Nonempty (End (𝟙_ C) ≃ₐ[k] k) := by
  refine ⟨fun h => ⟨h.toIsMultifusion, (isTensor_iff_nonempty_algEquiv.1 h.toIsTensor).2⟩, ?_⟩
  rintro ⟨h, he⟩
  exact { h with unit_end := (isTensor_iff_nonempty_algEquiv.2 ⟨h.toIsMultitensor, he⟩).unit_end }

/-- Property. A multifusion category is the same as a multitensor category that is finite
and semisimple. -/
theorem isMultifusion_iff {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] :
    IsMultifusion k C ↔ IsMultitensor k C ∧ IsFiniteAbelian k C ∧ IsSemisimple C :=
  ⟨fun h => ⟨h.toIsMultitensor, h.toIsFiniteAbelian, h.toIsSemisimple⟩,
    fun ⟨h₁, h₂, h₃⟩ => { h₁, h₂, h₃ with }⟩

/-- Property. A fusion category is the same as a tensor category that is finite and
semisimple. -/
theorem isFusion_iff {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] :
    IsFusion k C ↔ IsTensor k C ∧ IsFiniteAbelian k C ∧ IsSemisimple C :=
  ⟨fun h => ⟨h.toIsTensor, h.toIsFiniteAbelian, h.toIsSemisimple⟩,
    fun ⟨h₁, h₂, h₃⟩ => { h₁, h₂, h₃ with }⟩

/-- Non-example. The category of all vector spaces over a field, with its tensor product,
is not a multifusion category. -/
theorem not_isMultifusion_moduleCat : ¬ IsMultifusion k (ModuleCat.{u} k) :=
  fun h => not_isLocallyFinite_moduleCat h.toIsLocallyFinite

/-- Non-example. The finite-dimensional representations of the monoid `{0, 1}` are not a
fusion category. -/
theorem not_isFusion_fdRep_monoid (K : Type u) [Field K] : ¬ IsFusion K (FDRep K (ZMod 2)) :=
  fun h => not_isMultitensor_fdRep_monoid K h.toIsMultitensor

end Fusion

/-! ### Vector spaces over a field extension -/

section Extension

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- Example. For a finite field extension `K / k`, the finite-dimensional vector spaces over
`K` are a multitensor category over `k`. -/
theorem isMultitensor_fgModuleCat_of_finite [Module.Finite k K] :
    IsMultitensor k (FGModuleCat.{u} K) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := fgModuleCat_finite_hom_of_finite k K
  hasFiniteLength :=
    fgModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step
  rigid := fgModuleCat_nonempty_rigidCategory
  monoidalPreadditiveB := inferInstance
  monoidalLinear := fgModuleCat_monoidalLinear_of_algebra k K

/-- Example. For a finite field extension `K / k`, the finite-dimensional vector spaces over
`K` are a multifusion category over `k`. -/
theorem isMultifusion_fgModuleCat_of_finite [Module.Finite k K] :
    IsMultifusion k (FGModuleCat.{u} K) where
  toIsMultitensor := isMultitensor_fgModuleCat_of_finite k K
  enoughProjectives := fgModuleCat_enoughProjectives
  finite_simples := fgModuleCat_finite_simples
  isSemisimpleObject := fun X => .of_bicone (fgModuleCat_exists_bicone_simple X)

/-- Value. The finite-dimensional vector spaces over a finite extension `K` of `k` are a
tensor category over `k` exactly when `K = k`: the endomorphisms of the unit object are
`K`. -/
theorem isTensor_fgModuleCat_iff [Module.Finite k K] :
    IsTensor k (FGModuleCat.{u} K) ↔ Function.Bijective (algebraMap k K) :=
  ⟨fun h => (fgModuleCat_unit_end_bijective_iff k K).1 h.unit_end, fun h =>
    { toIsMultitensor := isMultitensor_fgModuleCat_of_finite k K
      unit_end := (fgModuleCat_unit_end_bijective_iff k K).2 h }⟩

/-- Value. The finite-dimensional vector spaces over a finite extension `K` of `k` are a
fusion category over `k` exactly when `K = k`. -/
theorem isFusion_fgModuleCat_iff [Module.Finite k K] :
    IsFusion k (FGModuleCat.{u} K) ↔ Function.Bijective (algebraMap k K) :=
  ⟨fun h => (fgModuleCat_unit_end_bijective_iff k K).1 h.unit_end, fun h =>
    { toIsMultifusion := isMultifusion_fgModuleCat_of_finite k K
      unit_end := (fgModuleCat_unit_end_bijective_iff k K).2 h }⟩

/-- Example. Finite-dimensional complex vector spaces are a multifusion category over the
real numbers. -/
theorem isMultifusion_real_complex : IsMultifusion ℝ (FGModuleCat.{0} ℂ) :=
  have := finite_real_complex
  isMultifusion_fgModuleCat_of_finite ℝ ℂ

/-- Non-example. Finite-dimensional complex vector spaces are not a tensor category over
the real numbers: the endomorphisms of the unit object are the complex numbers. -/
theorem not_isTensor_real_complex : ¬ IsTensor ℝ (FGModuleCat.{0} ℂ) :=
  fun h => not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.unit_end).2

/-- Non-example. Finite-dimensional complex vector spaces are not a fusion category over
the real numbers. -/
theorem not_isFusion_real_complex : ¬ IsFusion ℝ (FGModuleCat.{0} ℂ) :=
  fun h => not_isTensor_real_complex h.toIsTensor

/-- Non-example. Finite-dimensional real vector spaces are not locally finite as a linear
category over the rational numbers: the endomorphisms of the line are the real numbers. -/
theorem not_isLocallyFinite_rat_real : ¬ IsLocallyFinite ℚ (FGModuleCat.{0} ℝ) :=
  fun h => fgModuleCat_not_finite_end ℚ ℝ not_finite_rat_real (h.finite_hom _ _)

/-- Non-example. Finite-dimensional real vector spaces are a rigid monoidal abelian category
with a tensor product that is bilinear over the rational numbers, but not a multitensor
category over the rational numbers, because they are not locally finite over them. -/
theorem not_isMultitensor_rat_real :
    Nonempty (RigidCategory (FGModuleCat.{0} ℝ)) ∧ MonoidalLinear ℚ (FGModuleCat.{0} ℝ) ∧
      ¬ IsMultitensor ℚ (FGModuleCat.{0} ℝ) :=
  ⟨fgModuleCat_nonempty_rigidCategory, fgModuleCat_monoidalLinear_of_algebra ℚ ℝ,
    fun h => not_isLocallyFinite_rat_real h.toIsLocallyFinite⟩

end Extension

/-! ### Representations of groups -/

section Rep

variable (k : Type u) [Field k]

/-- Example. The finite-dimensional representations of a group are a tensor category. -/
theorem isTensor_fdRep (G : Type v) [Group G] : IsTensor k (FDRep k G) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := fun _ _ => inferInstance
  hasFiniteLength :=
    fdRep_induction_simple_extension k G HasFiniteLength.zero HasFiniteLength.step
  rigid := fdRep_nonempty_rigidCategory k G
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  unit_end := fdRep_unit_end_bijective k G

/-- Example (Maschke). The finite-dimensional representations of a finite group whose order
is not zero in `k` are a fusion category: every short exact sequence of representations
splits, and every simple representation is a direct summand of the regular representation. -/
theorem isFusion_fdRep_of_finite (G : Type u) [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsFusion k (FDRep k G) := by
  have hT : IsTensor k (FDRep k G) := isTensor_fdRep k G
  have hss : IsSemisimple (FDRep k G) :=
    isSemisimple_iff_hasFiniteLength_and_splitting.2 ⟨hT.hasFiniteLength, fun S hS => by
      have := hS.epi_g
      exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact
        (Projective.factorThru (𝟙 S.X₃) S.g) (Projective.factorThru_comp _ _) hS.mono_f⟩⟩
  exact
    { hT with
      isSemisimpleObject := hss.isSemisimpleObject
      enoughProjectives := ⟨fun X => ⟨⟨X, 𝟙 X⟩⟩⟩
      finite_simples := by
        obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ :=
          (hss.isSemisimpleObject (FDRep.of (Representation.leftRegular k G))).exists_bicone
        refine ⟨n, S, hS, fun X hX => ?_⟩
        obtain ⟨φ, hφ⟩ := RegularRep.exists_hom_ne_zero X (Simple.not_isZero X)
        exact RegularRep.exists_iso_of_hom_ne_zero b hb hS (e.inv ≫ φ) fun h => hφ (by
          rw [← cancel_epi e.inv, h, comp_zero]) }

/-- Example (Maschke). The category of finite-dimensional representations of a finite group
whose order is not zero in `k` is semisimple. -/
theorem isSemisimple_fdRep_of_finite (G : Type u) [Group G] [Finite G]
    [NeZero (Nat.card G : k)] : IsSemisimple (FDRep k G) :=
  (isFusion_fdRep_of_finite k G).toIsSemisimple

/-- Example. Over a field of characteristic two, the finite-dimensional representations of
the group of order two are a finite abelian category: the regular representation is
projective and maps onto the trivial representation, the only simple object. -/
theorem isFiniteAbelian_fdRep_cyclicTwo [CharP k 2] :
    IsFiniteAbelian k (FDRep k (Multiplicative (ZMod 2))) where
  toIsLocallyFinite := (isTensor_fdRep k (Multiplicative (ZMod 2))).toIsLocallyFinite
  enoughProjectives := fdRep_cyclicTwo_enoughProjectives
  finite_simples := fdRep_cyclicTwo_finite_simples k

/-- Non-example. Over a field of characteristic two, the regular representation of the
group of order two, the plane `k × k` on which the generator swaps the two coordinates, is
not semisimple, although it has finite length. -/
theorem not_isSemisimpleObject_swapPlane [CharP k 2]
    (ρ : Representation k (Multiplicative (ZMod 2)) (k × k))
    (hρ : ∀ p : k × k, ρ (Multiplicative.ofAdd 1) p = (p.2, p.1)) :
    HasFiniteLength (FDRep.of ρ) ∧ ¬ IsSemisimpleObject (FDRep.of ρ) := by
  have h : ρ = swapRep k := by
    refine MonoidHom.ext fun g => LinearMap.ext fun p => ?_
    rcases cyclicTwo_eq_one_or g with rfl | rfl
    · rw [map_one, map_one]
    · rw [hρ, swapRep_generator]
  subst h
  exact ⟨(isTensor_fdRep k _).hasFiniteLength _,
    fun h => swapPlane_not_exists_bicone_simple k h.exists_bicone⟩

/-- Non-example. Over a field of characteristic two, the category of finite-dimensional
representations of the group of order two is not semisimple, although each of its objects
has finite length. -/
theorem not_isSemisimple_fdRep_cyclicTwo [CharP k 2] :
    ¬ IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  fun h => (not_isSemisimpleObject_swapPlane k (swapRep k) (swapRep_generator k)).2
    (h.isSemisimpleObject _)

/-- Non-example. Over a field of characteristic two, the finite-dimensional representations
of the group of order two are a finite tensor category that is not multifusion. -/
theorem not_isMultifusion_fdRep_cyclicTwo [CharP k 2] :
    ¬ IsMultifusion k (FDRep k (Multiplicative (ZMod 2))) :=
  fun h => not_isSemisimple_fdRep_cyclicTwo k h.toIsSemisimple

/-- Non-example. Over a field of characteristic two, the finite-dimensional representations
of the group of order two are not a fusion category. -/
theorem not_isFusion_fdRep_cyclicTwo [CharP k 2] :
    ¬ IsFusion k (FDRep k (Multiplicative (ZMod 2))) :=
  fun h => not_isMultifusion_fdRep_cyclicTwo k h.toIsMultifusion

/-- Example. Over a field of characteristic other than two, the finite-dimensional
representations of the group `ℤˣ` of order two are a fusion category: every representation is
the direct sum of its two eigenspaces, hence of copies of the trivial line and the sign line,
which are the only simple objects. -/
theorem isFusion_fdRep_intUnits (h2 : ringChar k ≠ 2) : IsFusion k (FDRep k ℤˣ) where
  toIsMultitensor := (isTensor_fdRep k ℤˣ).toIsMultitensor
  isSemisimpleObject := fun X => .of_bicone
    (fdRep_exists_bicone_simple_of_mul_self Int.units_mul_self (Ring.two_ne_zero h2) X)
  enoughProjectives :=
    fdRep_enoughProjectives_of_mul_self Int.units_mul_self (Ring.two_ne_zero h2)
  finite_simples := fdRep_intUnits_finite_simples k
  unit_end := (isTensor_fdRep k ℤˣ).unit_end

/-- Example. Over a field of characteristic other than two, the category of
finite-dimensional representations of the group `ℕ → ℤˣ` of sequences of signs is
semisimple. -/
theorem isSemisimple_fdRep_signs (h2 : ringChar k ≠ 2) : IsSemisimple (FDRep k (ℕ → ℤˣ)) :=
  ⟨fun X => .of_bicone
    (fdRep_exists_bicone_simple_of_mul_self signs_mul_self (Ring.two_ne_zero h2) X)⟩

/-- Non-example. Over a field of characteristic other than two, the finite-dimensional
representations of the infinite group `ℕ → ℤˣ` of sequences of signs are locally finite and
all projective, but they are not a finite abelian category: the lines on which a sequence
acts by its `n`-th sign are infinitely many pairwise non-isomorphic simple objects. -/
theorem not_isFiniteAbelian_fdRep_signs (h2 : ringChar k ≠ 2) :
    ¬ IsFiniteAbelian k (FDRep k (ℕ → ℤˣ)) :=
  fun h => fdRep_signs_not_finite_simples k (Ring.two_ne_zero h2) h.finite_simples

/-- Non-example. A semisimple multitensor category need not be multifusion: over a field of
characteristic other than two, the representations of the group of sequences of signs have
infinitely many simple objects. -/
theorem not_isMultifusion_fdRep_signs (h2 : ringChar k ≠ 2) :
    ¬ IsMultifusion k (FDRep k (ℕ → ℤˣ)) :=
  fun h => not_isFiniteAbelian_fdRep_signs k h2 h.toIsFiniteAbelian

/-- Non-example. A semisimple tensor category need not be a fusion category: over a field of
characteristic other than two, the representations of the group of sequences of signs are
not finite. -/
theorem not_isFusion_fdRep_signs (h2 : ringChar k ≠ 2) : ¬ IsFusion k (FDRep k (ℕ → ℤˣ)) :=
  fun h => not_isMultifusion_fdRep_signs k h2 h.toIsMultifusion

end Rep

/-! ### Pairs of vector spaces -/

section Pair

variable (k : Type u) [Field k]

/-- Example. Pairs of finite-dimensional vector spaces, with the componentwise tensor
product, are a multifusion category: the simple objects are `(k, 0)` and `(0, k)`. -/
theorem isMultifusion_pairFGModuleCat :
    IsMultifusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := pairFGModuleCat_finite_hom
  hasFiniteLength :=
    pairFGModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step
  rigid := pairFGModuleCat_nonempty_rigidCategory
  monoidalPreadditiveB := functorCategory_monoidalPreadditive _
  monoidalLinear := functorCategory_monoidalLinear k _
  enoughProjectives := pairFGModuleCat_enoughProjectives
  finite_simples := pairFGModuleCat_finite_simples
  isSemisimpleObject := fun X => .of_bicone (pairFGModuleCat_exists_bicone_simple X)

/-- Non-example. Pairs of finite-dimensional vector spaces are not a tensor category: the
endomorphisms of the unit object `(k, k)` are `k × k`. -/
theorem not_isTensor_pairFGModuleCat :
    ¬ IsTensor k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  fun h => pairFGModuleCat_unit_end_not_surjective h.unit_end.2

/-- Non-example. Pairs of finite-dimensional vector spaces are a multifusion category that
is not a fusion category. -/
theorem not_isFusion_pairFGModuleCat :
    ¬ IsFusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  fun h => not_isTensor_pairFGModuleCat k h.toIsTensor

end Pair

/-! ### The category with only zero morphisms -/

section Zero

variable (k : Type u) [Field k]

/-- Non-example. The category with only zero morphisms, the functors from the empty category to
the finite-dimensional vector spaces, is not a tensor category: `k` does not embed into the
endomorphisms of its unit object. -/
theorem not_isTensor_emptyFunctor :
    ¬ IsTensor k (Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k) :=
  fun h => zero_ne_one (h.unit_end.1 (NatTrans.ext (funext fun j => j.as.elim)))

/-- Non-example. The category with only zero morphisms is not a fusion category. -/
theorem not_isFusion_emptyFunctor :
    ¬ IsFusion k (Discrete PEmpty.{1} ⥤ FGModuleCat.{u} k) :=
  fun h => not_isTensor_emptyFunctor k h.toIsTensor

end Zero

/-! ### Graded vector spaces -/

section Graded

/-- Property (recognition). Let `C` be a `k`-linear category with finite direct sums and
finite-dimensional morphism spaces, and `s` a family of non-zero objects such that every
non-zero morphism between members of the family is an isomorphism and every object is a
finite direct sum of members. Then `C` is locally finite and semisimple, it has enough
projectives, and its simple objects are the members of the family up to isomorphism. -/
theorem isLocallyFinite_isSemisimple_of_schur_family (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] {ι : Type*}
    (s : ι → C) (hne : ∀ i, ¬ IsZero (s i))
    (schur : ∀ (i j : ι) (f : s i ⟶ s j), f = 0 ∨ IsIso f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → ι) (b : Bicone fun a => s (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    IsLocallyFinite k C ∧ IsSemisimple C ∧ EnoughProjectives C ∧ (∀ i, Simple (s i)) ∧
      ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ s i) := by
  let P : C → Prop := fun X => ∃ i, X = s i
  have schur' : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ t ht
    exact (schur i j t).resolve_left ht
  have cover : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
    intro X
    obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩⟩ := hdec X
    exact SemisimpleAbelian.exists_cover_of_bicone P b hb e fun a => ⟨c a, rfl⟩
  have hsimple : ∀ i, Simple (s i) := fun i =>
    SemisimpleAbelian.simple_of_schur P schur' cover ⟨i, rfl⟩ (hne i)
  have hss : IsSemisimple C := ⟨fun X => by
    obtain ⟨n, c, b, hb, e⟩ := hdec X
    exact .of_bicone ⟨n, fun a => s (c a), b, fun a => hsimple (c a), hb, e⟩⟩
  have hall : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ s i) := by
    intro X hX
    obtain ⟨_, ⟨i, rfl⟩, ⟨e⟩⟩ := SemisimpleAbelian.exists_iso_of_simple P schur' cover X
    exact ⟨i, ⟨e.symm⟩⟩
  have hab := SemisimpleAbelian.exists_abelian_of_schur C P schur' cover
  have hlf : IsLocallyFinite k C :=
    { abelian := hab
      finite_hom := hfin
      hasFiniteLength := fun X =>
        hasFiniteLength_of_isSemisimpleObject (hss.isSemisimpleObject X) }
  refine ⟨hlf, hss, ?_, hsimple, hall⟩
  obtain ⟨a, ha⟩ := hab
  subst ha
  refine ⟨fun X => ?_⟩
  have := projective_of_isSemisimple X
  exact ⟨⟨X, 𝟙 X⟩⟩

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Example. For every group `G` and every 3-cocycle `ω` on `G` with values in `kˣ`, the
category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with associator twisted by
`ω` is locally finite and semisimple, every object being a finite direct sum of the
one-dimensional objects `δ_g`; these are simple, and every simple object is isomorphic to
one of them. -/
theorem isLocallyFinite_isSemisimple_vecG :
    IsLocallyFinite k (VecG k ω) ∧ IsSemisimple (VecG k ω) ∧ EnoughProjectives (VecG k ω) ∧
      (∀ g : G, Simple (VecG.single k ω g)) ∧
      ∀ X : VecG k ω, Simple X → ∃ g : G, Nonempty (X ≅ VecG.single k ω g) :=
  isLocallyFinite_isSemisimple_of_schur_family k (VecG.single k ω)
    (fun g h => VecG.id_single_ne_zero g ((IsZero.iff_id_eq_zero _).1 h))
    (fun _ _ f => or_iff_not_imp_left.2 fun hf => VecG.isIso_of_ne_zero_single f hf)
    (fun _ _ => VecG.finite_hom _ _) VecG.exists_bicone_single

/-- Example. For every group `G` and every 3-cocycle `ω`, the category `Vec_G^ω` is a tensor
category: it is rigid, its tensor product is bilinear, and the endomorphisms of its unit
object `δ_1` are the scalars. -/
theorem isTensor_vecG : IsTensor k (VecG k ω) :=
  { (isLocallyFinite_isSemisimple_vecG k ω).1 with
    rigid := ⟨inferInstance⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    unit_end := VecG.unit_end }

/-- Example and non-example. The category `Vec_G^ω` is a finite abelian category exactly
when the group `G` is finite: its simple objects `δ_g` are pairwise non-isomorphic. So the
`ℤ`-graded vector spaces are locally finite and semisimple, with enough projectives, but not
finite. -/
theorem isFiniteAbelian_vecG_iff : IsFiniteAbelian k (VecG k ω) ↔ Finite G := by
  obtain ⟨hlf, -, hproj, hsimple, hall⟩ := isLocallyFinite_isSemisimple_vecG k ω
  constructor
  · intro h
    obtain ⟨n, S, -, hS⟩ := h.finite_simples
    choose f hf using fun g : G => hS (VecG.single k ω g) (hsimple g)
    refine Finite.of_injective f fun g g' hgg' => ?_
    obtain ⟨e⟩ := hf g
    obtain ⟨e'⟩ := hf g'
    exact VecG.single_iso_iff.1 ⟨e ≪≫ eqToIso (congrArg S hgg') ≪≫ e'.symm⟩
  · intro hG
    refine { hlf with enoughProjectives := hproj, finite_simples := ?_ }
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
    refine ⟨n, fun i => VecG.single k ω (e.symm i), fun i => hsimple _, fun X hX => ?_⟩
    obtain ⟨g, ⟨φ⟩⟩ := hall X hX
    exact ⟨e g, ⟨φ ≪≫ eqToIso (by simp)⟩⟩

/-- Example and non-example. The tensor category `Vec_G^ω` is a fusion category exactly when
the group `G` is finite. -/
theorem isFusion_vecG_iff : IsFusion k (VecG k ω) ↔ Finite G := by
  constructor
  · intro h
    exact (isFiniteAbelian_vecG_iff k ω).1 inferInstance
  · intro hG
    have hfa := (isFiniteAbelian_vecG_iff k ω).2 hG
    exact
      { isTensor_vecG k ω with
        isSemisimpleObject := (isLocallyFinite_isSemisimple_vecG k ω).2.1.isSemisimpleObject
        enoughProjectives := hfa.enoughProjectives
        finite_simples := hfa.finite_simples }

end Graded

section GivenStructures

/-! ### Given abelian and rigid structures

`CategoryTheory.IsMultifusionCategory` and `CategoryTheory.IsFusionCategory` speak of an abelian
linear category with a given rigid structure. There they are the notions tested here. -/

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- Link. On an abelian linear monoidal category with a bilinear tensor product and a rigid
structure, `TensorCat.IsMultifusion` and `CategoryTheory.IsMultifusionCategory` are the same
notion. -/
theorem isMultifusion_iff_isMultifusionCategory :
    TensorCat.IsMultifusion k C ↔ CategoryTheory.IsMultifusionCategory k C := by
  have := Abelian.hasFiniteBiproducts (C := C)
  refine ⟨fun h => ⟨fun X Y => h.finite_hom X Y, fun X => ?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h.isSemisimpleObject X
    exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩
  · obtain ⟨n, S, -, hS⟩ := h.finite_simples
    exact ⟨n, S, hS⟩
  · obtain ⟨m, R, hR⟩ := h.exists_simple_representatives
    exact SemisimpleAbelian.isMultifusion_of_schur k (fun X : C => Simple X)
      (fun {S T} hS hT t ht => isIso_of_hom_simple ht)
      (fun S T _ _ => h.finiteDimensional_hom S T)
      (fun X => by
        obtain ⟨n, S, hS, ⟨e⟩⟩ := h.exists_iso_biproduct_simple X
        exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e⟩⟩)
      R (fun A hA => Or.inr (hR A hA)) ⟨inferInstance⟩ inferInstance inferInstance

/-- Link. On an abelian linear monoidal category with a bilinear tensor product and a rigid
structure, `TensorCat.IsFusion` and `CategoryTheory.IsFusionCategory` are the same notion. -/
theorem isFusion_iff_isFusionCategory :
    TensorCat.IsFusion k C ↔ CategoryTheory.IsFusionCategory k C :=
  ⟨fun _ => Published.TensorCategory.isFusionCategory_of_isFusion k C,
    fun _ => Published.TensorCategory.isFusion_of_isFusionCategory k C⟩

end GivenStructures

end TensorCat.BasicSanity
