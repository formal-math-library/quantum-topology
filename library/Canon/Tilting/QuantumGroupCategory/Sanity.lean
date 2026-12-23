import Canon.Tilting.QuantumGroupCategory
import Canon.Lemmas.Tilting.QuantumGroupNegligible
import Canon.Lemmas.Tilting.QuantumGroupUnit
import Canon.Lemmas.TensorCat.TensorIdeal
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.RankOneAndersen
import Canon.Lemmas.Tilting.RankOneUnique
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.Highest
import Canon.RootSystem.Alcove.Sanity
import Canon.RootSystem.Multiplicity.Sanity
import Canon.QuantumGroup.LevelParameter
import Canon.Lemmas.Tilting.LowRank.Rank
import Canon.Lemmas.Tilting.LowRank.SelfDual
import Canon.Lemmas.TensorCat.QuotientExactPairing
import Canon.Tilting.QuantumGroupRibbon
import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.QuotientRibbonTrace
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.Tilting.RankOneBraidedNatural
import Canon.Lemmas.Tilting.LowRank.Dimension
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron

/-!
# Tests for the category of a quantum group

* A representation that is no object: the Weyl module of highest weight `2` of quantum `sl₂` at a
  fourth root of unity, of type 1 and not tilting.
* The objects, `Tilting.quantumGroupCategory.tilting`: tilting modules and the trivial
  representation are objects, tensor products of objects are objects, every class of
  representations with these closure properties contains the objects, and the objects are
  exactly the tilting modules as soon as these are closed under tensor products.
* The quantum trace, `Tilting.quantumGroupCategory.trace`: the identity of the unit object has
  trace `1`; for quantum `sl₂` the Weyl module of highest weight `n` has quantum dimension the
  quantum integer `[n + 1]`, so the natural module has quantum dimension `ζ + ζ⁻¹`; when `K_{2ρ}`
  is a pivotal element the trace is the right trace of its pivotal structure, the trace
  `Tr (ρ (g) ∘ f)` at the group-like element `g` whose conjugation is the square of the antipode.
* The negligible tensor ideal, `Tilting.quantumGroupCategory.negligible`: its members are
  negligible, every tensor ideal whose members are negligible is contained in it, and when the
  negligible homomorphisms form a tensor ideal it is that ideal; in general a homomorphism
  belongs to it exactly when all its tensor multiples are negligible.
* The category, `Tilting.quantumGroupCategory`: the class of a homomorphism is zero exactly
  when it belongs to the negligible tensor ideal; the unit object is not a zero object and its
  endomorphisms are the scalars; objects that are isomorphic in the category have the same
  quantum dimension and an object of non-zero quantum dimension is not a zero object.  For
  quantum `sl₂` the class of the Weyl module of highest weight `n` is not a zero object when
  `[n + 1]` is not zero, and the class of the natural module is not isomorphic to the unit
  object when `ζ + ζ⁻¹ ≠ 1`.
* Quantum `sl₂`, at every parameter: the negligible homomorphisms form a tensor ideal, so that
  the class of `f : X ⟶ Y` is zero exactly when the quantum trace of `f ≫ g` vanishes for every
  `g : Y ⟶ X`.
* Quantum `sl₂` at a root of unity: when `ζ ^ 2` has order `ℓ ≥ 2`, the classes of the Weyl
  modules of highest weights `0, …, ℓ - 2` are not zero objects, and the class of the Weyl
  module of highest weight `ℓ - 1`, a tilting module of quantum dimension zero whose
  endomorphisms are the scalars, is a zero object.
* The quotient of the tilting modules: for a Cartan datum of finite type whose tilting modules
  are closed under tensor products and duals and form a spherical category, the homomorphisms
  with class zero are exactly the negligible morphisms of the pivotal category of tilting
  modules, `TensorIdeal.negligible`.  For quantum `sl₂`, at every parameter, these conditions
  hold: the objects are exactly the tilting modules and the category of the quantum group is
  the quotient of the spherical category of tilting modules by its negligible morphisms.
* Finite type: for every Cartan datum of finite type the objects are exactly the tilting
  modules and form a Karoubian category, and over the complex numbers, or wherever `ζ = s ^ D`
  for the index of connection `D`, the negligible homomorphisms form a tensor ideal, so that
  the class of `f : X ⟶ Y` is zero exactly when the
  quantum trace of `f ≫ g` vanishes for every `g : Y ⟶ X`, two homomorphisms `f, g : X ⟶ Y`
  have the same class exactly when the quantum traces of `f ≫ h` and `g ≫ h` agree for every
  `h : Y ⟶ X`, the relation of the source, and the category of the quantum group is the
  quotient of the category of tilting modules by the negligible morphisms of its pivotal
  structure.
* The fusion category of the Weyl alcove: for a simple Lie algebra with lacing number `d` and a
  complex root of unity `ζ` with `ζ ^ 2` of order `ℓ`, where `ℓ` is at least the Coxeter number
  if `d` does not divide `ℓ` and `ℓ / d` is at least the dual Coxeter number if it does, the
  category of the quantum group is a fusion category.  Its simple objects are, up to
  isomorphism and without repetition, the classes of the indecomposable tilting modules with
  highest weight in the Weyl alcove, and its rank is the number of weights of the alcove.  The
  quantum dimension of an indecomposable tilting module is not zero exactly when its highest
  weight lies in the alcove, and the class of an indecomposable tilting module with dominant
  highest weight outside the alcove is a zero object.  At an odd root of unity the fusion rules
  are given by the quantum Racah formula.
* Quantum `sl₂` at a complex root of unity with `ζ ^ 2` of order `ℓ ≥ 2`: the category is a
  fusion category of rank `ℓ - 1`, whose simple objects are the classes of the Weyl modules of
  highest weights `0, …, ℓ - 2`; for `ℓ = 8` it has seven simple objects.  When `ζ` has odd
  order `ℓ`, the class of the Weyl module of highest weight `c` occurs in the tensor product of
  those of highest weights `a` and `b` exactly when `|a - b| ≤ c ≤ a + b`,
  `a + b + c ≤ 2 (ℓ - 2)` and `a + b + c` is even, and then once: the rule of Clebsch and
  Gordan truncated at the level `ℓ - 2`.  For `ℓ = 5` the class of highest weight `2` does not
  occur in the square of the class of highest weight `3`, while it does for the Lie algebra.
* Duals and higher rank: for a Cartan datum of finite type the category of the quantum group
  has duals.  `SU(n + 1)` at the level `1`, where `q ^ 2` has order `n + 2`, has rank `n + 1`,
  and `SO(8)` at the level `1`, where `q ^ 2` has order `7`, has rank `4`.  Every simple object
  of `SU(2)` at a level `k` is isomorphic to its dual, and `SU(4)` at the level `1` has a simple
  object that is not.
* The braiding, the duality and the twist: the functor to the category of the quantum group
  carries dualities of modules to dualities of their classes.  For a Cartan datum of finite
  type and a complex unit `s`, the category at `q = s ^ D`, `D` the determinant of the Cartan
  matrix, has a braiding, duals and a twist that are the classes of those of the R-matrix on
  the tilting modules, the condition `Tilting.quantumGroupCategory.IsRMatrixRibbon`, and they
  form a ribbon structure.  Over every field of characteristic zero such a braiding and such a
  twist are unique, and the trace that they define, with any duals, sends the class of an
  endomorphism to its quantum trace.  For a simple Lie algebra the twist at the class of the
  indecomposable tilting module of a weight `x` of the Weyl alcove is the scalar
  `q ^ (x, x + 2ρ)`, and at `q = exp (π i / (d κ))` the dimension of that class is Weyl's
  quotient of sines and the dimensions of the simple objects are positive.  For quantum `sl₂`
  at `q = s ^ 2` the twist at the class of the natural module is `s ^ 3`, the braiding `c` of
  that class with itself satisfies `c ∘ c = (s - s⁻³) c + s⁻² 1`, and `c ∘ c` is not the
  identity when `(s - s⁻³)² ≠ (1 - s⁻²)²` and `s ^ 2 + s ^ (-2) ≠ 0`: the braiding is not a
  symmetry.
-/

namespace Tilting

namespace QuantumGroupCategorySanity

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

section Objects

variable {I : Type v} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A tilting module is an object of the category of the quantum group. -/
theorem tilting_of_isTilting {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) : quantumGroupCategory.tilting C ζ M :=
  fun _ _ hle => hle _ hM

/-- The trivial representation is an object. -/
theorem tilting_unit :
    quantumGroupCategory.tilting C ζ
      (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  (quantumGroupCategory.tilting C ζ).prop_unit

/-- The tensor product of two objects is an object. -/
theorem tilting_tensor {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : quantumGroupCategory.tilting C ζ M) (hN : quantumGroupCategory.tilting C ζ N) :
    quantumGroupCategory.tilting C ζ (M ⊗ N) :=
  (quantumGroupCategory.tilting C ζ).prop_tensor hM hN

/-- The objects form the smallest class that contains the tilting modules and the trivial
representation and is closed under tensor products. -/
theorem tilting_le (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
    [P.IsMonoidal] (h : isTilting C ζ ≤ P) : quantumGroupCategory.tilting C ζ ≤ P :=
  fun _ hM => hM P inferInstance h

/-- When the tilting modules contain the trivial representation and are closed under tensor
products, the objects are exactly the tilting modules. -/
theorem tilting_eq_isTilting [(isTilting C ζ).IsMonoidal] :
    quantumGroupCategory.tilting C ζ = isTilting C ζ :=
  le_antisymm (tilting_le C ζ _ le_rfl) fun _ hM => tilting_of_isTilting C ζ hM

end Objects

section Quotient

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- Every object of the category of the quantum group is the class of a tensor product of
tilting modules. -/
theorem functor_obj_surjective : Function.Surjective (quantumGroupCategory.functor C ζ).obj :=
  TensorIdeal.quotientFunctor_obj_surjective _

/-- Every morphism of the category of the quantum group is the class of a homomorphism. -/
theorem functor_map_surjective (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) :
    Function.Surjective ((quantumGroupCategory.functor C ζ).map : (X ⟶ Y) → _) :=
  TensorIdeal.quotientFunctor_map_surjective _ X Y

/-- The members of the negligible tensor ideal are negligible: the quantum trace of `f ≫ g`
vanishes for every `g` in the opposite direction. -/
theorem trace_comp_eq_zero_of_mem_negligible
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} {f : X ⟶ Y}
    (hf : f ∈ (quantumGroupCategory.negligible C ζ).hom X Y) (g : Y ⟶ X) :
    quantumGroupCategory.trace C ζ X (f ≫ g) = 0 :=
  quantumGroupCategory.trace_comp_eq_zero_of_mem_negligible C ζ hf g

/-- Every tensor ideal whose members are negligible is contained in the negligible tensor
ideal, which is therefore the largest such tensor ideal. -/
theorem le_negligible (J : TensorIdeal k (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hJ : ∀ (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y → ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0)
    (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) :
    J.hom X Y ≤ (quantumGroupCategory.negligible C ζ).hom X Y :=
  quantumGroupCategory.le_negligible C ζ J hJ X Y

/-- When the negligible homomorphisms form a tensor ideal, that ideal is the negligible tensor
ideal: its members are then exactly the negligible homomorphisms. -/
theorem negligible_eq_of_forall_mem_iff
    (J : TensorIdeal k (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hJ : ∀ (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0) :
    quantumGroupCategory.negligible C ζ = J :=
  TensorIdeal.ext' fun X Y => le_antisymm
    (fun _ hf => (hJ X Y _).2 fun g => trace_comp_eq_zero_of_mem_negligible C ζ hf g)
    (le_negligible C ζ J (fun X Y f hf => (hJ X Y f).1 hf) X Y)

/-- The class of a homomorphism is zero exactly when it belongs to the negligible tensor
ideal. -/
theorem functor_map_eq_zero_iff_mem
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    (quantumGroupCategory.functor C ζ).map f = 0 ↔
      f ∈ (quantumGroupCategory.negligible C ζ).hom X Y :=
  TensorIdeal.quotientFunctor_map_eq_zero_iff _ f

/-- The class of a homomorphism `f` is zero exactly when the quantum trace of
`(W ⊗ f ⊗ Z) ≫ g` vanishes for all objects `W`, `Z` and all `g`: when every tensor multiple of
`f` is negligible. -/
theorem functor_map_eq_zero_iff
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    (quantumGroupCategory.functor C ζ).map f = 0 ↔
      ∀ (W Z : (quantumGroupCategory.tilting C ζ).FullSubcategory)
        (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z),
        quantumGroupCategory.trace C ζ _ ((W ◁ f) ▷ Z ≫ g) = 0 :=
  (functor_map_eq_zero_iff_mem C ζ f).trans (quantumGroupCategory.mem_negligible_iff C ζ f)

/-- A homomorphism whose class is zero is negligible: it has quantum trace zero against every
homomorphism in the opposite direction. -/
theorem trace_comp_eq_zero_of_map_eq_zero
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} {f : X ⟶ Y}
    (hf : (quantumGroupCategory.functor C ζ).map f = 0) (g : Y ⟶ X) :
    quantumGroupCategory.trace C ζ X (f ≫ g) = 0 :=
  trace_comp_eq_zero_of_mem_negligible C ζ ((functor_map_eq_zero_iff_mem C ζ f).1 hf) g

/-- The quantum trace of the identity of the unit object is `1`. -/
theorem trace_id_unit :
    quantumGroupCategory.trace C ζ (𝟙_ (quantumGroupCategory.tilting C ζ).FullSubcategory)
      (𝟙 _) = 1 :=
  quantumGroupCategory.trace_id_unit C ζ

/-- The identity of the unit object of the category of the quantum group is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (quantumGroupCategory C ζ)) ≠ 0 :=
  quantumGroupCategory.id_unit_ne_zero C ζ

/-- The unit object of the category of the quantum group is not a zero object. -/
theorem not_isZero_unit : ¬ Limits.IsZero (𝟙_ (quantumGroupCategory C ζ)) := fun h =>
  id_unit_ne_zero C ζ ((Limits.IsZero.iff_id_eq_zero _).1 h)

/-- Every endomorphism of the unit object of the category of the quantum group is a scalar
multiple of the identity. -/
theorem exists_eq_smul_id_unit
    (f : 𝟙_ (quantumGroupCategory C ζ) ⟶ 𝟙_ (quantumGroupCategory C ζ)) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (quantumGroupCategory C ζ)) := by
  obtain ⟨a, rfl⟩ := functor_map_surjective C ζ
    (𝟙_ (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (𝟙_ (quantumGroupCategory.tilting C ζ).FullSubcategory) f
  refine ⟨a.hom.1 (1 : k), ?_⟩
  have ha : a = a.hom.1 (1 : k) • 𝟙 (𝟙_ (quantumGroupCategory.tilting C ζ).FullSubcategory) := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    apply LinearMap.ext_ring
    change a.hom.1 (1 : k) = a.hom.1 (1 : k) • (1 : k)
    rw [smul_eq_mul, mul_one]
  have : (quantumGroupCategory.functor C ζ).Linear k := TensorIdeal.quotientFunctor_linear _
  conv_lhs => rw [ha]
  exact ((quantumGroupCategory.functor C ζ).map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- Objects whose classes are isomorphic in the category of the quantum group have the same
quantum dimension. -/
theorem trace_id_eq_of_iso {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (e : (quantumGroupCategory.functor C ζ).obj X ≅ (quantumGroupCategory.functor C ζ).obj Y) :
    quantumGroupCategory.trace C ζ X (𝟙 X) = quantumGroupCategory.trace C ζ Y (𝟙 Y) :=
  quantumGroupCategory.trace_id_eq_of_iso C ζ e

/-- The class of an object of non-zero quantum dimension is not a zero object. -/
theorem not_isZero_obj_of_trace_ne_zero {X : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (h : quantumGroupCategory.trace C ζ X (𝟙 X) ≠ 0) :
    ¬ Limits.IsZero ((quantumGroupCategory.functor C ζ).obj X) :=
  quantumGroupCategory.not_isZero_obj_of_trace_ne_zero C ζ h

end Quotient

section RankOne

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- For quantum `sl₂` the Weyl module of highest weight `n` is a tilting module, hence an object
of the category of the quantum group, when the quantum factorial `[n]!` at `ζ` is not zero. -/
theorem tilting_rankOneWeyl (n : ℕ) (h : qFactorial ζ n ≠ 0) :
    quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  refine tilting_of_isTilting (CartanDatum.typeA 1) ζ
    ⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ _ n rfl,
      isTilting_weylModule_of_qFactorial_ne_zero (CartanDatum.typeA 1) k ζ _ n rfl ?_⟩
  rwa [hd, pow_one]

/-- For quantum `sl₂` the natural module, the Weyl module of highest weight `1`, is an object of
the category of the quantum group at every value of the parameter. -/
theorem tilting_rankOneWeyl_one :
    quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ 1) :=
  tilting_of_isTilting (CartanDatum.typeA 1) ζ
    ⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ _ 1 rfl,
      isTilting_natural (CartanDatum.typeA 1) k ζ _ Nat.cast_one⟩

/-- For quantum `sl₂` the quantum dimension of the Weyl module of highest weight `n`, the
quantum trace of its identity, is the quantum integer `[n + 1]` at `ζ`. -/
theorem trace_id_rankOneWeyl (n : ℕ)
    (h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n)) :
    quantumGroupCategory.trace (CartanDatum.typeA 1) ζ
      ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩ (𝟙 _) = qInt ζ ((n : ℤ) + 1) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have e := trace_K_root_comp_eq (CartanDatum.typeA 1) ζ 0
    (rankOneWeyl (CartanDatum.typeA 1) ζ n) (𝟙 _)
  change LinearMap.trace k _ (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ))
    (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (CartanDatum.typeA 1).twoRho) ∘ₗ LinearMap.id) = _
  rw [CartanDatum.twoRho_typeA_one]
  refine e.trans ?_
  change LinearMap.trace k _ (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ))
    (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ∘ₗ LinearMap.id) = _
  rw [LinearMap.comp_id,
    trace_K_neg_root_weylModule (CartanDatum.typeA 1) k ζ (fun _ => (n : ℤ)) n rfl 0, hd, pow_one]

/-- For quantum `sl₂` the natural module is an object of the category of the quantum group and
its quantum dimension is `ζ + ζ⁻¹`. -/
theorem trace_id_rankOneWeyl_one :
    ∃ h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ 1),
      quantumGroupCategory.trace (CartanDatum.typeA 1) ζ
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, h⟩ (𝟙 _) = (ζ : k) + ((ζ⁻¹ : kˣ) : k) := by
  refine ⟨tilting_rankOneWeyl_one ζ, ?_⟩
  rw [trace_id_rankOneWeyl ζ 1 (tilting_rankOneWeyl_one ζ)]
  have h2 : ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) := rfl
  rw [h2, qInt_natCast]
  simp [Finset.sum_range_succ]

/-- For quantum `sl₂` the class of the Weyl module of highest weight `n` is not a zero object of
the category of the quantum group when the quantum integer `[n + 1]` at `ζ` is not zero. -/
theorem not_isZero_obj_rankOneWeyl (n : ℕ)
    (h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (hn : qInt ζ ((n : ℤ) + 1) ≠ 0) :
    ¬ Limits.IsZero ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
      ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) :=
  not_isZero_obj_of_trace_ne_zero (CartanDatum.typeA 1) ζ
    (by rwa [trace_id_rankOneWeyl ζ n h])

/-- For quantum `sl₂` the class of the natural module is not isomorphic to the unit object of
the category of the quantum group when `ζ + ζ⁻¹ ≠ 1`: the two have different quantum
dimensions. -/
theorem not_iso_unit_rankOneWeyl_one (hζ : (ζ : k) + ((ζ⁻¹ : kˣ) : k) ≠ 1) :
    IsEmpty ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, tilting_rankOneWeyl_one ζ⟩ ≅
      (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        (𝟙_ (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory)) :=
  ⟨fun e => hζ (by
    rw [← (trace_id_rankOneWeyl_one ζ).choose_spec, trace_id_eq_of_iso (CartanDatum.typeA 1) ζ e,
      trace_id_unit])⟩

end RankOne

section Pivotal

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- When `K_{2ρ}` is a pivotal element, the quantum trace of an endomorphism is its right trace
for the pivotal structure that `K_{2ρ}` gives to the finite-dimensional representations: the
trace `Tr (ρ (g) ∘ f)` at the group-like element `g` whose conjugation is the square of the
antipode. -/
theorem rightTrace_eq_trace_smul
    (hg : Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho))
    (X : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f : X ⟶ X) :
    @PivotalCategoryB.rightTrace _ _ _ _ (Hopf.FDRep.pivotalCategory hg) X.obj f.hom =
      quantumGroupCategory.trace C ζ X f • 𝟙 (𝟙_ _) :=
  Hopf.FDRep.rightTrace_eq hg f.hom

end Pivotal

section Negligible

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType] [(isTilting C ζ).IsMonoidal]
  [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]

/-- For a Cartan datum of finite type whose tilting modules contain the trivial representation,
are closed under tensor products and duals and form a spherical category, a homomorphism of
tilting modules is negligible for the pivotal structure of the category of tilting modules
exactly when its class in the category of the quantum group is zero: the category of the
quantum group is then the quotient of the category of tilting modules by its negligible
morphisms. -/
theorem mem_negligible_iff_map_eq_zero [IsSpherical (isTilting C ζ).FullSubcategory]
    {X Y : (isTilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom X Y ↔
      (quantumGroupCategory.functor C ζ).map (ObjectProperty.homMk f.hom :
        (⟨X.obj, tilting_of_isTilting C ζ X.property⟩ :
          (quantumGroupCategory.tilting C ζ).FullSubcategory) ⟶
        ⟨Y.obj, tilting_of_isTilting C ζ Y.property⟩) = 0 := by
  have hg : Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) :=
    RestrictedUq.isPivotalElem_K_twoRho C ζ Fact.out
  constructor
  · intro hf
    rw [functor_map_eq_zero_iff]
    intro W Z g
    have hW : isTilting C ζ W.obj := tilting_eq_isTilting C ζ ▸ W.property
    have hZ : isTilting C ζ Z.obj := tilting_eq_isTilting C ζ ▸ Z.property
    have h := (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero _).1
      (TensorIdeal.whiskerRight_mem _ (TensorIdeal.whiskerLeft_mem _ ⟨W.obj, hW⟩ hf)
        ⟨Z.obj, hZ⟩) (ObjectProperty.homMk g.hom)
    rw [IsSpherical.leftTrace_eq_rightTrace] at h
    have h' := congrArg (fun t => t.hom) h
    have h'' : @PivotalCategoryB.rightTrace _ _ _ _ (Hopf.FDRep.pivotalCategory hg) _
        ((W.obj ◁ f.hom) ▷ Z.obj ≫ g.hom) = 0 := h'
    rw [Hopf.FDRep.rightTrace_eq hg] at h''
    exact TensorCat.smul_id_injective k Hopf.FDRep.id_unit_ne_zero
      (h''.trans (zero_smul k _).symm)
  · intro hf
    rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
    intro g
    have h := trace_comp_eq_zero_of_map_eq_zero C ζ hf (ObjectProperty.homMk g.hom)
    have h' : Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) (f.hom ≫ g.hom).1 = 0 := h
    rw [IsSpherical.leftTrace_eq_rightTrace]
    ext : 1
    change @PivotalCategoryB.rightTrace _ _ _ _ (Hopf.FDRep.pivotalCategory hg) _
        (f.hom ≫ g.hom) = 0
    rw [Hopf.FDRep.rightTrace_eq hg, h', zero_smul]

end Negligible

section NegligibleRankOne

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- For quantum `sl₂`, at every parameter, the objects of the category of the quantum group are
exactly the tilting modules: these contain the trivial representation and are closed under
tensor products. -/
theorem tilting_typeA_one_eq_isTilting :
    quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ = isTilting (CartanDatum.typeA 1) ζ :=
  tilting_eq_isTilting (CartanDatum.typeA 1) ζ

/-- For quantum `sl₂`, at every parameter, the tilting modules form a spherical pivotal
category, and a homomorphism of tilting modules is a negligible morphism of that category, a
member of `TensorIdeal.negligible`, exactly when its class in the category of the quantum group
is zero: the category of the quantum group of `sl₂` is the quotient of the category of tilting
modules by its negligible morphisms. -/
theorem mem_negligible_iff_map_eq_zero_typeA_one
    {X Y : (isTilting (CartanDatum.typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (TensorIdeal.negligible k (isTilting (CartanDatum.typeA 1) ζ).FullSubcategory).hom X Y ↔
      (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).map (ObjectProperty.homMk f.hom :
        (⟨X.obj, tilting_of_isTilting (CartanDatum.typeA 1) ζ X.property⟩ :
          (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory) ⟶
        ⟨Y.obj, tilting_of_isTilting (CartanDatum.typeA 1) ζ Y.property⟩) = 0 :=
  haveI : IsSpherical (Hopf.FDRep k
      (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) :=
    isSpherical_typeA_one ζ _
  haveI : IsSpherical (isTilting (CartanDatum.typeA 1) ζ).FullSubcategory :=
    (isTilting (CartanDatum.typeA 1) ζ).isSpherical_fullSubcategory Fact.out
  mem_negligible_iff_map_eq_zero (CartanDatum.typeA 1) ζ f

end NegligibleRankOne

section Steinberg

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- For quantum `sl₂`, at every parameter, the negligible homomorphisms form a tensor ideal:
the class of a homomorphism `f : X ⟶ Y` is zero exactly when `f` is negligible, that is when
the quantum trace of `f ≫ g` vanishes for every homomorphism `g : Y ⟶ X`.  The quantum traces
at `K_{2ρ}` and at its inverse agree, so the trace of `(W ⊗ f ⊗ Z) ≫ g` is the trace of `f`
composed with a partial trace of `g`, and the tensor multiples of a negligible homomorphism are
negligible. -/
theorem functor_map_eq_zero_iff_forall_trace_comp_eq_zero
    {X Y : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).map f = 0 ↔
      ∀ g : Y ⟶ X, quantumGroupCategory.trace (CartanDatum.typeA 1) ζ X (f ≫ g) = 0 := by
  refine ⟨fun hf g => trace_comp_eq_zero_of_map_eq_zero _ ζ hf g, fun hf => ?_⟩
  have hg : Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1))
      k ζ (CartanDatum.typeA 1).twoRho) :=
    RestrictedUq.isPivotalElem_K_twoRho (CartanDatum.typeA 1) ζ isFiniteType_typeA_one
  let _ := Hopf.FDRep.pivotalCategory hg
  have := isSpherical_typeA_one ζ hg
  have hneg : f.hom ∈ (TensorIdeal.negligible k
      (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ))).hom
        _ _ := by
    rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
    intro g
    have h : Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (CartanDatum.typeA 1).twoRho) (f.hom ≫ g).1 = 0 :=
      hf (ObjectProperty.homMk g)
    rw [IsSpherical.leftTrace_eq_rightTrace, Hopf.FDRep.rightTrace_eq hg, h, zero_smul]
  rw [functor_map_eq_zero_iff]
  intro W Z g
  have h : @PivotalCategoryB.leftTrace _ _ _ _ (Hopf.FDRep.pivotalCategory hg) _
      ((W.obj ◁ f.hom) ▷ Z.obj ≫ g.hom) = 0 :=
    (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero _).1
      (TensorIdeal.whiskerRight_mem _ (TensorIdeal.whiskerLeft_mem _ W.obj hneg) Z.obj) g.hom
  rw [IsSpherical.leftTrace_eq_rightTrace, Hopf.FDRep.rightTrace_eq hg] at h
  exact TensorCat.smul_id_injective k Hopf.FDRep.id_unit_ne_zero (h.trans (zero_smul k _).symm)

/-- For quantum `sl₂` the class of the Weyl module of highest weight `n` is a zero object of the
category of the quantum group when the quantum factorial `[n]!` is not zero and the quantum
integer `[n + 1]` is zero: the module is then a tilting module whose endomorphisms are the
scalars and whose quantum dimension is zero, so that its identity is negligible. -/
theorem isZero_obj_rankOneWeyl (n : ℕ) (hn : qFactorial ζ n ≠ 0)
    (h0 : qInt ζ ((n : ℤ) + 1) = 0) :
    Limits.IsZero ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
      ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, tilting_rankOneWeyl ζ n hn⟩) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    functor_map_eq_zero_iff_forall_trace_comp_eq_zero]
  intro g
  rw [Category.id_comp]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isRepHom_weylModule (CartanDatum.typeA 1) k ζ
    (fun _ => (n : ℤ)) n rfl g.hom.2
  have hg : g = c • 𝟙 _ := by
    ext : 1
    exact Hopf.FDRep.hom_ext hc
  rw [hg, map_smul, trace_id_rankOneWeyl ζ n (tilting_rankOneWeyl ζ n hn), h0, smul_zero]

/-- For quantum `sl₂` at a parameter `ζ` with `ζ ^ 2` of order `ℓ ≥ 2`, the class of the Weyl
module of highest weight `ℓ - 1`, the Steinberg module, is a zero object of the category of the
quantum group. -/
theorem isZero_obj_rankOneWeyl_of_orderOf (hℓ : 2 ≤ orderOf (ζ ^ 2)) :
    ∃ h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ (orderOf (ζ ^ 2) - 1)),
      Limits.IsZero ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ (orderOf (ζ ^ 2) - 1), h⟩) := by
  have hn : qFactorial ζ (orderOf (ζ ^ 2) - 1) ≠ 0 :=
    qFactorial_ne_zero_of_lt_orderOf ζ hℓ (by omega)
  refine ⟨tilting_rankOneWeyl ζ _ hn, isZero_obj_rankOneWeyl ζ _ hn ?_⟩
  have e : ((orderOf (ζ ^ 2) - 1 : ℕ) : ℤ) + 1 = ((orderOf (ζ ^ 2) : ℕ) : ℤ) := by
    have : 1 ≤ orderOf (ζ ^ 2) := by omega
    push_cast [Nat.cast_sub this]
    ring
  rw [e, qInt_natCast_eq_zero_iff_orderOf_dvd ζ hℓ]

/-- For quantum `sl₂` at a parameter `ζ` with `ζ ^ 2` of order `ℓ ≥ 2`, the classes of the Weyl
modules of highest weights `0, …, ℓ - 2` are not zero objects of the category of the quantum
group. -/
theorem not_isZero_obj_rankOneWeyl_of_lt_orderOf (hℓ : 2 ≤ orderOf (ζ ^ 2)) (n : ℕ)
    (hn : n + 1 < orderOf (ζ ^ 2)) :
    ∃ h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ n),
      ¬ Limits.IsZero ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) := by
  have hn' : qFactorial ζ n ≠ 0 := qFactorial_ne_zero_of_lt_orderOf ζ hℓ (by omega)
  refine ⟨tilting_rankOneWeyl ζ n hn', not_isZero_obj_rankOneWeyl ζ n _ ?_⟩
  have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Ne, qInt_natCast_eq_zero_iff_orderOf_dvd ζ hℓ]
  exact fun hdvd => absurd (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by omega)

end Steinberg

section FiniteType

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type, at every parameter of a field of characteristic zero, the
objects of the category of the quantum group are exactly the tilting modules: these contain the
trivial module and are closed under tensor products. -/
theorem tilting_eq_isTilting_of_isFiniteType (hC : C.IsFiniteType) :
    quantumGroupCategory.tilting C ζ = isTilting C ζ :=
  quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC

/-- For a Cartan datum of finite type the category of the tensor products of tilting modules is
Karoubian: every idempotent endomorphism of an object splits. -/
theorem isIdempotentComplete_tilting (hC : C.IsFiniteType) :
    IsIdempotentComplete (quantumGroupCategory.tilting C ζ).FullSubcategory := by
  have : Fact C.IsFiniteType := ⟨hC⟩
  rw [tilting_eq_isTilting_of_isFiniteType C ζ hC]
  infer_instance

end FiniteType

section SourceField

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- The setting of the source: a field of characteristic zero with a unit `s` and the parameter
`q = s ^ D`, `D` the index of connection, as for `ℚ(s)` and `s` a root of unity.  For a Cartan
datum of finite type two homomorphisms `f, g : X ⟶ Y` of tilting modules have the same class in
the category of the quantum group exactly when `qtr (f ≫ h) = qtr (g ≫ h)` for every
`h : Y ⟶ X`, the relation `f ∼ g`. -/
theorem functor_map_eq_iff_forall_trace_comp_eq_zpow_index (hC : C.IsFiniteType) (s : kˣ)
    {X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory} (f g : X ⟶ Y) :
    (quantumGroupCategory.functor C (s ^ C.index)).map f =
        (quantumGroupCategory.functor C (s ^ C.index)).map g ↔
      ∀ h : Y ⟶ X, quantumGroupCategory.trace C (s ^ C.index) X (f ≫ h) =
        quantumGroupCategory.trace C (s ^ C.index) X (g ≫ h) := by
  have : (quantumGroupCategory.functor C (s ^ C.index)).Additive :=
    TensorIdeal.quotientFunctor_additive _
  rw [← sub_eq_zero, ← Functor.map_sub, functor_map_eq_zero_iff_mem,
    quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero_of_exists_zpow_eq C
      (s ^ C.index) hC ⟨s, rfl⟩]
  refine forall_congr' fun h => ?_
  rw [Preadditive.sub_comp, map_sub, sub_eq_zero]

end SourceField

section NonExample

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A representation that is no object: for quantum `sl₂` at a fourth root of unity, `ζ ^ 2 = -1`,
the Weyl module of highest weight `2` is of type 1 and is not a tilting module, so it is not an
object of the category of the quantum group.  The objects are fewer than the modules of type 1. -/
theorem not_tilting_rankOneWeyl_two (hζ : (ζ : k) ^ 2 = -1) :
    RestrictedUq.IsTypeOne (rankOneWeyl (CartanDatum.typeA 1) ζ 2).ρ ∧
      ¬ quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ 2) := by
  refine ⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ _ 2 rfl, ?_⟩
  rw [tilting_typeA_one_eq_isTilting]
  exact fun h => not_isTilting_weylModule_two (CartanDatum.typeA 1) k ζ _ Nat.cast_ofNat
    (by rw [show (CartanDatum.typeA 1).d default = 1 from rfl, pow_one]; exact hζ) h.2

end NonExample

section Fusion

variable {I : Type v} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- For a Cartan datum of finite type, at every complex parameter, the negligible homomorphisms
form a tensor ideal: the class of `f : X ⟶ Y` in the category of the quantum group is zero
exactly when the quantum trace of `f ≫ g` vanishes for every `g : Y ⟶ X`. -/
theorem functor_map_eq_zero_iff_forall_trace_comp_eq_zero_of_isFiniteType (hC : C.IsFiniteType)
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    (quantumGroupCategory.functor C ζ).map f = 0 ↔
      ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0 :=
  (functor_map_eq_zero_iff_mem C ζ f).trans
    (quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C ζ hC f)

/-- The relation of the source: for a Cartan datum of finite type, at every complex parameter,
two homomorphisms `f, g : X ⟶ Y` have the same class in the category of the quantum group
exactly when the quantum traces of `f ≫ h` and `g ≫ h` agree for every `h : Y ⟶ X`. -/
theorem functor_map_eq_iff_forall_trace_comp_eq_of_isFiniteType (hC : C.IsFiniteType)
    {X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory} (f g : X ⟶ Y) :
    (quantumGroupCategory.functor C ζ).map f = (quantumGroupCategory.functor C ζ).map g ↔
      ∀ h : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ h) =
        quantumGroupCategory.trace C ζ X (g ≫ h) := by
  have : (quantumGroupCategory.functor C ζ).Additive := TensorIdeal.quotientFunctor_additive _
  rw [← sub_eq_zero, ← Functor.map_sub,
    functor_map_eq_zero_iff_forall_trace_comp_eq_zero_of_isFiniteType C ζ hC]
  refine forall_congr' fun h => ?_
  rw [Preadditive.sub_comp, map_sub, sub_eq_zero]

/-- For a Cartan datum of finite type, over the complex numbers, the category of the quantum
group is the quotient of the category of tilting modules by its negligible morphisms: the
tilting modules contain the trivial module and are closed under tensor products and duals, and a
homomorphism of tilting modules is negligible for their pivotal structure, a member of
`TensorIdeal.negligible`, exactly when its class in the category of the quantum group is
zero. -/
theorem mem_negligible_iff_map_eq_zero_of_isFiniteType (hC : C.IsFiniteType) :
    haveI : Fact C.IsFiniteType := ⟨hC⟩
    haveI := isMonoidal_isTilting_of_isFiniteType C ζ hC
    haveI : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
      ⟨fun _ h => isTilting_rightDual C ζ hC h⟩
    ∀ {X Y : (isTilting C ζ).FullSubcategory} (f : X ⟶ Y),
      f ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom X Y ↔
        (quantumGroupCategory.functor C ζ).map (ObjectProperty.homMk f.hom :
          (⟨X.obj, tilting_of_isTilting C ζ X.property⟩ :
            (quantumGroupCategory.tilting C ζ).FullSubcategory) ⟶
          ⟨Y.obj, tilting_of_isTilting C ζ Y.property⟩) = 0 := by
  intro X Y f
  have : Fact C.IsFiniteType := ⟨hC⟩
  have := isMonoidal_isTilting_of_isFiniteType C ζ hC
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC h⟩
  have : IsSpherical (isTilting C ζ).FullSubcategory := isSpherical_isTilting C ζ
  exact mem_negligible_iff_map_eq_zero C ζ f

variable (hC : C.IsSimple)
  (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
  (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
    C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber)

include hC h1 h2

/-- For a simple Lie algebra with lacing number `d` and a complex root of unity `ζ` with `ζ ^ 2`
of order `ℓ`, where `ℓ` is at least the Coxeter number if `d` does not divide `ℓ` and `ℓ / d` is
at least the dual Coxeter number if it does, the category of the quantum group is a fusion
category. -/
theorem isFusion : TensorCat.IsFusion ℂ (quantumGroupCategory C ζ) :=
  (quantumGroupCategory.isFusion C ζ hC h1 h2).1

/-- Every weight of the Weyl alcove is the highest weight of an indecomposable tilting module,
an object of the category of the quantum group. -/
theorem exists_isIndecomposableTilting_of_mem_alcove {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) :
    ∃ T : (quantumGroupCategory.tilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj :=
  ((quantumGroupCategory.isFusion C ζ hC h1 h2).2.1 x hx).1

/-- The class of an indecomposable tilting module with highest weight in the Weyl alcove is a
simple object of the category of the quantum group. -/
theorem simple_obj_of_mem_alcove {x : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    Simple ((quantumGroupCategory.functor C ζ).obj T) :=
  ((quantumGroupCategory.isFusion C ζ hC h1 h2).2.1 x hx).2 T hT

/-- The classes of indecomposable tilting modules with different highest weights in the Weyl
alcove are not isomorphic. -/
theorem eq_of_iso_obj {x y : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    (hy : y ∈ C.alcove (orderOf (ζ ^ 2)))
    (T T' : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) (hT' : IsIndecomposableTilting C ζ y T'.obj)
    (e : (quantumGroupCategory.functor C ζ).obj T ≅ (quantumGroupCategory.functor C ζ).obj T') :
    x = y :=
  (quantumGroupCategory.isFusion C ζ hC h1 h2).2.2.1 x hx y hy T T' hT hT' ⟨e⟩

/-- Every simple object of the category of the quantum group is isomorphic to the class of an
indecomposable tilting module with highest weight in the Weyl alcove. -/
theorem exists_iso_obj_of_simple (X : quantumGroupCategory C ζ) (hX : Simple X) :
    ∃ x ∈ C.alcove (orderOf (ζ ^ 2)),
      ∃ T : (quantumGroupCategory.tilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x T.obj ∧
          Nonempty (X ≅ (quantumGroupCategory.functor C ζ).obj T) :=
  (quantumGroupCategory.isFusion C ζ hC h1 h2).2.2.2 X hX

/-- The rank of the category of the quantum group, the number of isomorphism classes of its
simple objects, is the number of weights of the Weyl alcove. -/
theorem rank_eq_ncard_alcove :
    TensorCat.rank (quantumGroupCategory C ζ) = (C.alcove (orderOf (ζ ^ 2))).ncard :=
  quantumGroupCategory.rank_eq_ncard_alcove C ζ hC h1 h2

/-- The quantum dimension of an indecomposable tilting module of dominant highest weight `x`,
the quantum trace of its identity, is not zero exactly when `x` lies in the Weyl alcove. -/
theorem trace_id_ne_zero_iff_mem_alcove {x : I → ℤ} (hx : C.IsDominant x)
    (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    quantumGroupCategory.trace C ζ T (𝟙 T) ≠ 0 ↔ x ∈ C.alcove (orderOf (ζ ^ 2)) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have : IsSpherical (isTilting C ζ).FullSubcategory := isSpherical_isTilting C ζ
  rw [← (dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ (hC.zero_mem_alcove h1 h2) hx
    ⟨T.obj, hT.1⟩ hT).1]
  have e : PivotalCategoryB.dim (⟨T.obj, hT.1⟩ : (isTilting C ζ).FullSubcategory) =
      quantumGroupCategory.trace C ζ T (𝟙 T) • 𝟙 _ := by
    rw [PivotalCategoryB.dim, IsSpherical.leftTrace_eq_rightTrace,
      RestrictedUq.rightTrace_eq_smul]
    rfl
  rw [e]
  exact ⟨fun h h' => h (TensorCat.smul_id_injective ℂ
      (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C ζ (isTilting C ζ))
      (h'.trans (zero_smul ℂ _).symm)), fun h h' => h (by rw [h', zero_smul])⟩

/-- The class of an indecomposable tilting module whose highest weight is dominant and outside
the Weyl alcove is a zero object of the category of the quantum group. -/
theorem isZero_obj_of_not_mem_alcove {x : I → ℤ} (hx : C.IsDominant x)
    (hxa : x ∉ C.alcove (orderOf (ζ ^ 2)))
    (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    Limits.IsZero ((quantumGroupCategory.functor C ζ).obj T) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have : IsSpherical (isTilting C ζ).FullSubcategory := isSpherical_isTilting C ζ
  have h := ((dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ (hC.zero_mem_alcove h1 h2) hx
    ⟨T.obj, hT.1⟩ hT).2 hxa).1
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  exact (mem_negligible_iff_map_eq_zero C ζ _).1 h

end Fusion

section Racah

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂˣ)

/-- **The quantum Racah formula.**  For a simple Lie algebra and a complex root of unity `ζ` of
odd order `ℓ`, at least the Coxeter number and not divisible by `3` in type `G₂`, the
multiplicity of the class of `T(z)` in the tensor product of the classes of `T(x)` and `T(y)`,
for weights `x`, `y`, `z` of the Weyl alcove, is the sum over the elements `w` of the affine
Weyl group of the sign of `w` times the multiplicity of the simple module of highest weight
`w · z` in the tensor product of the simple modules of highest weights `x` and `y` of the Lie
algebra. -/
theorem fusionCoeff_eq_finsum (hC : C.IsSimple) (hodd : Odd (orderOf ζ))
    (hh : C.coxeterNumber ≤ orderOf ζ) (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) {x y z : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ζ)) (hy : y ∈ C.alcove (orderOf ζ))
    (hz : z ∈ C.alcove (orderOf ζ))
    (Tx Ty Tz : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hTx : IsIndecomposableTilting C ζ x Tx.obj) (hTy : IsIndecomposableTilting C ζ y Ty.obj)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj) :
    (TensorCat.fusionCoeff ℂ ((quantumGroupCategory.functor C ζ).obj Tx)
        ((quantumGroupCategory.functor C ζ).obj Ty)
        ((quantumGroupCategory.functor C ζ).obj Tz) : ℤ) =
      ∑ᶠ w : C.affineWeylGroup (orderOf ζ),
        ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
          C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) :=
  (quantumGroupCategory.fusionCoeff_eq_finsum C ζ hC hodd hh hG x hx y hy z hz Tx Ty Tz
    hTx hTy hTz).2

end Racah

section RankOneFusion

variable (ζ : ℂˣ)

/-- For quantum `sl₂` the lacing number is `1` and the Coxeter number and the dual Coxeter number
are `2`: the bounds on the order `ℓ` of `ζ ^ 2` read `2 ≤ ℓ`. -/
private theorem bounds_typeA_one (hℓ : 2 ≤ orderOf (ζ ^ 2)) :
    (¬ (CartanDatum.typeA 1).lacingNumber ∣ orderOf (ζ ^ 2) →
        (CartanDatum.typeA 1).coxeterNumber ≤ orderOf (ζ ^ 2)) ∧
      ((CartanDatum.typeA 1).lacingNumber ∣ orderOf (ζ ^ 2) →
        (CartanDatum.typeA 1).dualCoxeterNumber ≤
          orderOf (ζ ^ 2) / (CartanDatum.typeA 1).lacingNumber) := by
  rw [CartanDatum.typeA1_lacingNumber, CartanDatum.typeA1_dualCoxeterNumber,
    CartanDatum.typeA1_coxeterNumber, Nat.div_one]
  exact ⟨fun _ => hℓ, fun _ => hℓ⟩

/-- For quantum `sl₂` with `ζ ^ 2` of order `ℓ ≥ 2`, the Weyl module of highest weight
`n ≤ ℓ - 2` is the indecomposable tilting module of highest weight `n`, a weight of the Weyl
alcove. -/
private theorem isIndecomposableTilting_rankOneWeyl (hℓ : 2 ≤ orderOf (ζ ^ 2)) (n : ℕ)
    (hn : n + 1 < orderOf (ζ ^ 2)) :
    (fun _ => (n : ℤ) : Fin 1 → ℤ) ∈ (CartanDatum.typeA 1).alcove (orderOf (ζ ^ 2)) ∧
      IsIndecomposableTilting (CartanDatum.typeA 1) ζ (fun _ => (n : ℤ))
        (rankOneWeyl (CartanDatum.typeA 1) ζ n) := by
  refine ⟨?_, isIndecomposableTilting_rankOneWeyl_of_qFactorial_ne_zero ζ n ?_⟩
  · rw [CartanDatum.AlcoveSanity.alcove_rank_one _ rfl]
    exact ⟨Int.natCast_nonneg n, by show (n : ℤ) + 2 ≤ _; omega⟩
  · have hd : (CartanDatum.typeA 1).d default = 1 := rfl
    rw [hd, pow_one]
    exact qFactorial_ne_zero_of_lt_orderOf ζ hℓ (by omega)

/-- For quantum `sl₂` at a complex root of unity `ζ` with `ζ ^ 2` of order `ℓ ≥ 2`, the category
of the quantum group is a fusion category. -/
theorem isFusion_typeA_one (hℓ : 2 ≤ orderOf (ζ ^ 2)) :
    TensorCat.IsFusion ℂ (quantumGroupCategory (CartanDatum.typeA 1) ζ) :=
  isFusion (CartanDatum.typeA 1) ζ QuantumInvariant.isSimple_typeA_one
    (bounds_typeA_one ζ hℓ).1 (bounds_typeA_one ζ hℓ).2

/-- For quantum `sl₂` with `ζ ^ 2` of order `ℓ ≥ 2`, the classes of the Weyl modules of highest
weights `0, …, ℓ - 2` are simple objects of the category of the quantum group. -/
theorem simple_obj_rankOneWeyl (hℓ : 2 ≤ orderOf (ζ ^ 2)) (n : ℕ)
    (hn : n + 1 < orderOf (ζ ^ 2)) :
    ∃ h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ n),
      Simple ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) := by
  obtain ⟨hx, hT⟩ := isIndecomposableTilting_rankOneWeyl ζ hℓ n hn
  exact ⟨tilting_of_isTilting _ ζ hT.1, simple_obj_of_mem_alcove (CartanDatum.typeA 1) ζ
    QuantumInvariant.isSimple_typeA_one (bounds_typeA_one ζ hℓ).1 (bounds_typeA_one ζ hℓ).2 hx
    ⟨_, tilting_of_isTilting _ ζ hT.1⟩ hT⟩

/-- For quantum `sl₂` with `ζ ^ 2` of order `ℓ ≥ 2`, the classes of the Weyl modules of two
different highest weights among `0, …, ℓ - 2` are not isomorphic. -/
theorem eq_of_iso_obj_rankOneWeyl (hℓ : 2 ≤ orderOf (ζ ^ 2)) {m n : ℕ}
    (hm : m + 1 < orderOf (ζ ^ 2)) (hn : n + 1 < orderOf (ζ ^ 2))
    (h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ m))
    (h' : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ n))
    (e : (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ m, h⟩ ≅
      (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h'⟩) : m = n := by
  obtain ⟨hx, hT⟩ := isIndecomposableTilting_rankOneWeyl ζ hℓ m hm
  obtain ⟨hy, hT'⟩ := isIndecomposableTilting_rankOneWeyl ζ hℓ n hn
  have := eq_of_iso_obj (CartanDatum.typeA 1) ζ QuantumInvariant.isSimple_typeA_one
    (bounds_typeA_one ζ hℓ).1 (bounds_typeA_one ζ hℓ).2 hx hy ⟨_, h⟩ ⟨_, h'⟩ hT hT' e
  exact Nat.cast_injective (R := ℤ) (congrFun this 0)

/-- For quantum `sl₂` with `ζ ^ 2` of order `ℓ ≥ 2`, every simple object of the category of the
quantum group is isomorphic to the class of the Weyl module of a highest weight among
`0, …, ℓ - 2`. -/
theorem exists_iso_obj_rankOneWeyl_of_simple (hℓ : 2 ≤ orderOf (ζ ^ 2))
    (X : quantumGroupCategory (CartanDatum.typeA 1) ζ) (hX : Simple X) :
    ∃ n : ℕ, n + 1 < orderOf (ζ ^ 2) ∧
      ∃ h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
          (rankOneWeyl (CartanDatum.typeA 1) ζ n),
        Nonempty (X ≅ (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
          ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h⟩) := by
  obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := exists_iso_obj_of_simple (CartanDatum.typeA 1) ζ
    QuantumInvariant.isSimple_typeA_one (bounds_typeA_one ζ hℓ).1 (bounds_typeA_one ζ hℓ).2 X hX
  rw [CartanDatum.AlcoveSanity.alcove_rank_one _ rfl] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hn : (x 0).toNat + 1 < orderOf (ζ ^ 2) := by omega
  have hxn : x = fun _ => ((x 0).toNat : ℤ) := by
    funext i
    rw [Subsingleton.elim i 0, Int.toNat_of_nonneg hx0]
  obtain ⟨-, hW⟩ := isIndecomposableTilting_rankOneWeyl ζ hℓ _ hn
  rw [hxn] at hT
  obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting (CartanDatum.typeA 1) ζ hT hW
  exact ⟨(x 0).toNat, hn, tilting_of_isTilting _ ζ hW.1, ⟨e ≪≫
    (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).mapIso
      ((quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).isoMk e')⟩⟩

/-- For quantum `sl₂` with `ζ ^ 2` of order `ℓ ≥ 2`, the category of the quantum group has rank
`ℓ - 1`: its simple objects are the classes of the Weyl modules of highest weights
`0, …, ℓ - 2`. -/
theorem rank_typeA_one (hℓ : 2 ≤ orderOf (ζ ^ 2)) :
    TensorCat.rank (quantumGroupCategory (CartanDatum.typeA 1) ζ) = orderOf (ζ ^ 2) - 1 := by
  rw [rank_eq_ncard_alcove (CartanDatum.typeA 1) ζ QuantumInvariant.isSimple_typeA_one
    (bounds_typeA_one ζ hℓ).1 (bounds_typeA_one ζ hℓ).2,
    CartanDatum.AlcoveSanity.ncard_alcove_rank_one _ rfl]

/-- There is a complex root of unity `ζ` with `ζ ^ 2` of order `8`, and at such a `ζ` the
category of the quantum group of `sl₂` is a fusion category with seven simple objects up to
isomorphism: it is the category of `SU(2)` at level `6`. -/
theorem rank_typeA_one_eq_seven :
    (∃ ζ : ℂˣ, orderOf (ζ ^ 2) = 8) ∧ ∀ ζ : ℂˣ, orderOf (ζ ^ 2) = 8 →
      TensorCat.IsFusion ℂ (quantumGroupCategory (CartanDatum.typeA 1) ζ) ∧
        TensorCat.rank (quantumGroupCategory (CartanDatum.typeA 1) ζ) = 7 := by
  refine ⟨?_, fun ζ hζ => ⟨isFusion_typeA_one ζ (by omega), ?_⟩⟩
  · have hp := Complex.isPrimitiveRoot_exp 16 (by norm_num)
    obtain ⟨ζ, hζ⟩ := hp.isUnit (by norm_num)
    have hp' : IsPrimitiveRoot ζ (2 * 8) := IsPrimitiveRoot.coe_units_iff.1 (hζ ▸ hp)
    exact ⟨ζ, ((hp'.pow (by norm_num) rfl).eq_orderOf).symm⟩
  · rw [rank_typeA_one ζ (by omega), hζ]

end RankOneFusion

section RankOneRacah

open CartanDatum

/-- An affine automorphism `x ↦ ε x + m` of the integers has determinant `ε`. -/
private theorem det_linear_of_apply {s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)} {ε : ℤˣ} {m : ℤ}
    (h : ∀ x : Fin 1 → ℤ, s x 0 = ε * x 0 + m) : LinearEquiv.det s.linear = ε := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  have hl : (s.linear : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)) = (ε : ℤ) • LinearMap.id := by
    refine LinearMap.ext fun v => funext fun i => ?_
    have h1 := s.map_vadd 0 v
    rw [vadd_eq_add, vadd_eq_add, add_zero] at h1
    have h2 := congrFun h1 0
    rw [Pi.add_apply, h v, h 0] at h2
    rw [Subsingleton.elim i 0]
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.zero_apply, mul_zero, zero_add] at h2
    exact (add_right_cancel h2).symm
  rw [hl, LinearMap.det_smul, LinearMap.det_id, Module.finrank_pi]
  simp

/-- Rank one, the datum of `sl₂`: every element of the affine Weyl group at `ℓ` is a map
`x ↦ ε x + 2 ℓ m` with `ε = ± 1`, in the coordinate of the fundamental weight. -/
private theorem exists_apply_eq_of_mem_affineWeylGroup (ℓ : ℕ)
    {s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)} (hs : s ∈ (typeA 1).affineWeylGroup ℓ) :
    ∃ (ε : ℤˣ) (m : ℤ), ∀ x : Fin 1 → ℤ, s x 0 = ε * x 0 + 2 * ℓ * m := by
  refine Subgroup.closure_induction (p := fun s _ => ∃ (ε : ℤˣ) (m : ℤ),
    ∀ x : Fin 1 → ℤ, s x 0 = ε * x 0 + 2 * ℓ * m) ?_ ?_ ?_ ?_ hs
  · rintro s ⟨β, hβ, n, hs⟩
    have hβ' := (mem_roots_typeA1 β).1 hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ'
    rcases hβ' with rfl | rfl
    · refine ⟨-1, n, fun x => ?_⟩
      have h2 : (typeA 1).corootPairing ![1] x = x 0 := by
        have h3 : (typeA 1).form ![1] x = x 0 := by simp [form, typeA, ofSymm]
        have h4 : (typeA 1).rootNorm ![1] = 2 := by decide
        rw [corootPairing, h3, h4]
        exact Int.mul_ediv_cancel_left _ two_ne_zero
      have h5 : (typeA 1).toWeight ![1] 0 = 2 := by decide
      rw [hs x]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, h5, Units.val_neg, Units.val_one]
      ring
    · refine ⟨-1, -n, fun x => ?_⟩
      have h2 : (typeA 1).corootPairing ![-1] x = -x 0 := by
        have h3 : (typeA 1).form ![-1] x = -x 0 := by simp [form, typeA, ofSymm]
        have h4 : (typeA 1).rootNorm ![-1] = 2 := by decide
        rw [corootPairing, h3, h4]
        exact Int.mul_ediv_cancel_left _ two_ne_zero
      have h5 : (typeA 1).toWeight ![-1] 0 = -2 := by decide
      rw [hs x]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, h5, Units.val_neg, Units.val_one]
      ring
  · exact ⟨1, 0, fun x => by simp⟩
  · rintro s t _ _ ⟨ε, m, hs⟩ ⟨ε', m', ht⟩
    refine ⟨ε * ε', ε * m' + m, fun x => ?_⟩
    rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, hs, ht, Units.val_mul]
    ring
  · rintro s _ ⟨ε, m, hs⟩
    refine ⟨ε, -ε * m, fun x => ?_⟩
    have h1 := hs (s⁻¹ x)
    rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at h1
    rw [AffineEquiv.inv_def]
    have hε : (ε : ℤ) * ε = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    linear_combination (-(ε : ℤ)) * h1 - (s.symm x 0) * hε

/-- **The fusion rules of `SU(2)` at level `ℓ - 2`, from the quantum Racah formula.**  In rank
one, for weights `a`, `b`, `c` of the alcove at `ℓ`, the alternating sum over the affine Weyl
group of the multiplicities of Clebsch and Gordan is `1` when `|a - b| ≤ c ≤ a + b`,
`a + b + c ≤ 2 (ℓ - 2)` and `a + b + c` is even, and `0` otherwise: two elements of the group
contribute, the identity and the reflection `x ↦ 2 ℓ - x`. -/
theorem finsum_affineWeylGroup_typeA_one (ℓ a b c : ℕ) (ha : a + 2 ≤ ℓ) (hb : b + 2 ≤ ℓ)
    (hc : c + 2 ≤ ℓ) :
    ∑ᶠ w : (typeA 1).affineWeylGroup ℓ,
        ((LinearEquiv.det (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)).linear : ℤˣ) : ℤ) *
          (typeA 1).tensorMultiplicity (fun _ => (a : ℤ)) (fun _ => (b : ℤ))
            ((typeA 1).dotAction (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) fun _ => (c : ℤ)) =
      if (a : ℤ) - b ≤ c ∧ (b : ℤ) - a ≤ c ∧ (c : ℤ) ≤ a + b ∧ (a : ℤ) + b + c + 4 ≤ 2 * ℓ ∧
        (2 : ℤ) ∣ a + b + c then 1 else 0 := by
  classical
  let r : (typeA 1).affineWeylGroup ℓ := ⟨AlcoveSanity.wallReflection (typeA 1) ℓ 0 1,
    AlcoveSanity.wallReflection_mem (typeA 1) ℓ 0 1⟩
  have hr : ∀ x : Fin 1 → ℤ, (r : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x 0 = -x 0 + 2 * ℓ := by
    intro x
    have h2 : (typeA 1).simpleRoot 0 0 = 2 := by decide
    show AlcoveSanity.wallReflection (typeA 1) ℓ 0 1 x 0 = _
    rw [AlcoveSanity.wallReflection_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2]
    ring
  have h1r : (1 : (typeA 1).affineWeylGroup ℓ) ≠ r := by
    intro h
    have h0 := hr 0
    rw [← h] at h0
    simp at h0
    omega
  have hdot : ∀ (w : (typeA 1).affineWeylGroup ℓ) (ε : ℤˣ) (m : ℤ),
      (∀ x : Fin 1 → ℤ, (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x 0 = ε * x 0 + m) →
      (typeA 1).dotAction (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) (fun _ => (c : ℤ)) =
        fun _ => (ε : ℤ) * (c + 1) + m - 1 := by
    intro w ε m h
    funext i
    rw [Subsingleton.elim i 0]
    simp [dotAction, rho, h]
  have hsupp : (Function.support fun w : (typeA 1).affineWeylGroup ℓ =>
      ((LinearEquiv.det (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)).linear : ℤˣ) : ℤ) *
        (typeA 1).tensorMultiplicity (fun _ => (a : ℤ)) (fun _ => (b : ℤ))
          ((typeA 1).dotAction (w : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) fun _ => (c : ℤ))) ⊆
      ↑({1, r} : Finset ((typeA 1).affineWeylGroup ℓ)) := by
    intro w hw
    rw [Function.mem_support] at hw
    have hw' := right_ne_zero_of_mul hw
    obtain ⟨ε, m, hε⟩ := exists_apply_eq_of_mem_affineWeylGroup ℓ w.2
    rw [hdot w ε (2 * ℓ * m) hε] at hw'
    by_cases he : 0 ≤ (ε : ℤ) * (c + 1) + 2 * ℓ * m - 1
    · obtain ⟨e, he'⟩ := Int.eq_ofNat_of_zero_le he
      rw [he', tensorMultiplicity_of_unique] at hw'
      have hcond := of_not_not fun hn => hw' (if_neg hn)
      have hle : (e : ℤ) ≤ a + b := hcond.2.2.1
      rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · left
        have hm : m = 0 := by
          rcases lt_trichotomy m 0 with h | h | h
          · exfalso
            have : 2 * (ℓ : ℤ) * m ≤ -(2 * ℓ) := by nlinarith
            simp only [Units.val_one, one_mul] at he'
            omega
          · exact h
          · exfalso
            have : 2 * (ℓ : ℤ) ≤ 2 * ℓ * m := by nlinarith
            simp only [Units.val_one, one_mul] at he'
            omega
        refine Subtype.ext (AffineEquiv.ext fun x => funext fun i => ?_)
        rw [Subsingleton.elim i 0, hε x, hm]
        simp
      · right
        have hm : m = 1 := by
          rcases lt_trichotomy m 1 with h | h | h
          · exfalso
            have : 2 * (ℓ : ℤ) * m ≤ 0 := by nlinarith
            simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at he'
            omega
          · exact h
          · exfalso
            have : 4 * (ℓ : ℤ) ≤ 2 * ℓ * m := by nlinarith
            simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at he'
            omega
        refine Subtype.ext (AffineEquiv.ext fun x => funext fun i => ?_)
        rw [Subsingleton.elim i 0, hε x, hm, hr x]
        simp
    · exact absurd (tensorMultiplicity_of_not_isDominant _ _ _ fun h => he (h 0)) hw'
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair h1r]
  have e1 : ∀ x : Fin 1 → ℤ,
      ((1 : (typeA 1).affineWeylGroup ℓ) : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x 0 =
        ((1 : ℤˣ) : ℤ) * x 0 + 0 := fun x => by simp
  have er : ∀ x : Fin 1 → ℤ, (r : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) x 0 =
      ((-1 : ℤˣ) : ℤ) * x 0 + 2 * ℓ := fun x => by rw [hr x]; simp
  have hc' : (((-1 : ℤˣ) : ℤ) * ((c : ℤ) + 1) + 2 * ℓ - 1) = ((2 * ℓ - 2 - c : ℕ) : ℤ) := by
    simp only [Units.val_neg, Units.val_one]
    omega
  rw [det_linear_of_apply e1, det_linear_of_apply er, hdot 1 1 0 e1, hdot r (-1) (2 * ℓ) er, hc']
  have hc1 : (((1 : ℤˣ) : ℤ) * ((c : ℤ) + 1) + 0 - 1) = (c : ℤ) := by simp
  rw [hc1, tensorMultiplicity_of_unique, tensorMultiplicity_of_unique]
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul]
  split_ifs <;> omega

variable (ζ : ℂˣ)

/-- **The fusion rules of quantum `sl₂` at an odd root of unity.**  Let `ζ` be a complex root of
unity of odd order `ℓ`, and `a`, `b`, `c` among the highest weights `0, …, ℓ - 2`.  In the
category of the quantum group of `sl₂` at `ζ`, the class of the Weyl module of highest weight
`c` occurs in the tensor product of the classes of the Weyl modules of highest weights `a` and
`b` exactly when `|a - b| ≤ c ≤ a + b`, `a + b + c ≤ 2 (ℓ - 2)` and `a + b + c` is even, and then
once: the rule of Clebsch and Gordan, truncated at the level `ℓ - 2`. -/
theorem fusionCoeff_rankOneWeyl (hodd : Odd (orderOf ζ)) (a b c : ℕ) (ha : a + 2 ≤ orderOf ζ)
    (hb : b + 2 ≤ orderOf ζ) (hc : c + 2 ≤ orderOf ζ)
    (h1 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ a))
    (h2 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ b))
    (h3 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ c)) :
    TensorCat.fusionCoeff ℂ
        ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ a, h1⟩)
        ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ b, h2⟩)
        ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ c, h3⟩) =
      if (a : ℤ) - b ≤ c ∧ (b : ℤ) - a ≤ c ∧ (c : ℤ) ≤ a + b ∧
        (a : ℤ) + b + c + 4 ≤ 2 * orderOf ζ ∧ (2 : ℤ) ∣ a + b + c then 1 else 0 := by
  have hsq : orderOf (ζ ^ 2) = orderOf ζ :=
    Nat.Coprime.orderOf_pow (Nat.coprime_two_right.2 hodd)
  have hℓ : 2 ≤ orderOf (ζ ^ 2) := by omega
  have hT : ∀ n : ℕ, n + 2 ≤ orderOf ζ →
      (fun _ => (n : ℤ) : Fin 1 → ℤ) ∈ (typeA 1).alcove (orderOf ζ) ∧
        IsIndecomposableTilting (typeA 1) ζ (fun _ => (n : ℤ)) (rankOneWeyl (typeA 1) ζ n) := by
    intro n hn
    have h := isIndecomposableTilting_rankOneWeyl ζ hℓ n (by omega)
    rwa [hsq] at h
  have hG : (typeA 1).HasFactorG2 → ¬ 3 ∣ orderOf ζ := by
    rintro ⟨i, j, h, -⟩
    exact absurd h (by fin_cases i; fin_cases j; decide)
  have h := fusionCoeff_eq_finsum (typeA 1) ζ QuantumInvariant.isSimple_typeA_one hodd
    (by rw [typeA1_coxeterNumber]; omega) hG (hT a ha).1 (hT b hb).1 (hT c hc).1
    ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ (hT a ha).2 (hT b hb).2 (hT c hc).2
  rw [finsum_affineWeylGroup_typeA_one (orderOf ζ) a b c ha hb hc] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- Quantum `sl₂` at a complex root of unity `ζ` of order `5`, the level `3`.  There is such a
root of unity, and at each of them the class of the Weyl module of highest weight `2` occurs
once in the square of the class of the natural module. -/
theorem fusionCoeff_rankOneWeyl_one_one_two :
    (∃ ζ : ℂˣ, orderOf ζ = 5) ∧ ∀ ζ : ℂˣ, orderOf ζ = 5 →
      ∃ (h1 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ 1))
        (h2 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ 2)),
        TensorCat.fusionCoeff ℂ
          ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ 1, h1⟩)
          ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ 1, h1⟩)
          ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ 2, h2⟩) =
          1 := by
  refine ⟨?_, fun ζ hζ => ?_⟩
  · have hp := Complex.isPrimitiveRoot_exp 5 (by norm_num)
    obtain ⟨ζ, hζ⟩ := hp.isUnit (by norm_num)
    exact ⟨ζ, ((IsPrimitiveRoot.coe_units_iff.1 (hζ ▸ hp)).eq_orderOf).symm⟩
  · have hodd : Odd (orderOf ζ) := hζ ▸ by decide
    have hsq : orderOf (ζ ^ 2) = orderOf ζ :=
      Nat.Coprime.orderOf_pow (Nat.coprime_two_right.2 hodd)
    have hq : ∀ n : ℕ, n < 5 → qFactorial ζ n ≠ 0 := fun n hn =>
      qFactorial_ne_zero_of_lt_orderOf ζ (by omega) (by omega)
    refine ⟨tilting_rankOneWeyl ζ 1 (hq 1 (by norm_num)),
      tilting_rankOneWeyl ζ 2 (hq 2 (by norm_num)), ?_⟩
    rw [fusionCoeff_rankOneWeyl ζ hodd 1 1 2 (by omega) (by omega) (by omega), hζ]
    norm_num

/-- Quantum `sl₂` at a complex root of unity `ζ` of order `5`: the class of the Weyl module of
highest weight `2` does not occur in the square of the class of the Weyl module of highest
weight `3`, although for the Lie algebra `V(2)` occurs once in `V(3) ⊗ V(3)`: the fusion rules
are truncated. -/
theorem fusionCoeff_rankOneWeyl_three_three_two (hζ : orderOf ζ = 5) :
    ∃ (h2 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ 2))
      (h3 : quantumGroupCategory.tilting (typeA 1) ζ (rankOneWeyl (typeA 1) ζ 3)),
      TensorCat.fusionCoeff ℂ
          ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ 3, h3⟩)
          ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ 3, h3⟩)
          ((quantumGroupCategory.functor (typeA 1) ζ).obj ⟨rankOneWeyl (typeA 1) ζ 2, h2⟩) =
          0 ∧
        (typeA 1).tensorMultiplicity (fun _ => 3) (fun _ => 3) (fun _ => 2) = 1 := by
  have hodd : Odd (orderOf ζ) := hζ ▸ by decide
  have hsq : orderOf (ζ ^ 2) = orderOf ζ :=
    Nat.Coprime.orderOf_pow (Nat.coprime_two_right.2 hodd)
  have hq : ∀ n : ℕ, n < 5 → qFactorial ζ n ≠ 0 := fun n hn =>
    qFactorial_ne_zero_of_lt_orderOf ζ (by omega) (by omega)
  refine ⟨tilting_rankOneWeyl ζ 2 (hq 2 (by norm_num)),
    tilting_rankOneWeyl ζ 3 (hq 3 (by norm_num)), ?_, ?_⟩
  · rw [fusionCoeff_rankOneWeyl ζ hodd 3 3 2 (by omega) (by omega) (by omega), hζ]
    norm_num
  · have h := tensorMultiplicity_of_unique (typeA 1) 3 3 2
    norm_num at h
    exact h

end RankOneRacah

section Duals

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type the category of the quantum group has duals: the dual of
a tilting module is a tilting module, and the classes of its coevaluation and of its evaluation
make its class a dual of the class of the module. -/
theorem nonempty_rightRigidCategory (hC : C.IsFiniteType) :
    Nonempty (RightRigidCategory (quantumGroupCategory C ζ)) := by
  have hd : ∀ M, quantumGroupCategory.tilting C ζ M → quantumGroupCategory.tilting C ζ Mᘁ := by
    rw [tilting_eq_isTilting_of_isFiniteType C ζ hC]
    exact fun _ h => isTilting_rightDual C ζ hC h
  exact ⟨{ rightDual := fun A =>
    { rightDual := (quantumGroupCategory.functor C ζ).obj ⟨A.as.objᘁ, hd _ A.as.property⟩
      exact := (TensorIdeal.exists_exactPairing_quotientFunctor_obj
        (quantumGroupCategory.negligible C ζ)
        ((quantumGroupCategory.tilting C ζ).exactPairingFullSubcategory A.as
          ⟨A.as.objᘁ, hd _ A.as.property⟩)).choose } }⟩

end Duals

section LevelOne

open CartanDatum

/-- `SU(n + 1)` at the level `1`.  The datum `typeA n` has Mathlib's Cartan matrix of type `A_n`
and all symmetrizers `1`.  For `n ≥ 1` there is a complex root of unity `ζ` with `ζ ^ 2` of
order `n + 2`, and at every such `ζ` the category of the quantum group has rank `n + 1`: the
Weyl alcove consists of the zero weight and the `n` fundamental weights. -/
theorem rank_typeA_add_two {n : ℕ} (hn : 1 ≤ n) :
    (typeA n).cartan = CartanMatrix.A n ∧ (∀ i, (typeA n).d i = 1) ∧
      (∃ ζ : ℂˣ, orderOf (ζ ^ 2) = n + 2) ∧ ∀ ζ : ℂˣ, orderOf (ζ ^ 2) = n + 2 →
        TensorCat.rank (quantumGroupCategory (typeA n) ζ) = n + 1 := by
  refine ⟨rfl, fun _ => rfl, ⟨(typeA n).levelRMatrixRoot 1 ^ (typeA n).index, ?_⟩,
    fun ζ h => quantumGroupCategory.rank_typeA_add_two hn ζ h⟩
  rw [(isSimple_typeA hn).orderOf_levelRMatrixRoot_zpow_index_sq 1, typeA_lacingNumber hn,
    typeA_dualCoxeterNumber]
  omega

/-- `SO(8)` at the level `1`.  The datum `typeD4` has Mathlib's Cartan matrix of type `D₄` and
all symmetrizers `1`.  There is a complex root of unity `ζ` with `ζ ^ 2` of order `7`, and at
every such `ζ` the category of the quantum group has rank `4`: the Weyl alcove consists of the
zero weight and the three fundamental weights at the ends of the diagram. -/
theorem rank_typeD4 :
    typeD4.cartan = CartanMatrix.D 4 ∧ (∀ i, typeD4.d i = 1) ∧
      (∃ ζ : ℂˣ, orderOf (ζ ^ 2) = 7) ∧ ∀ ζ : ℂˣ, orderOf (ζ ^ 2) = 7 →
        TensorCat.rank (quantumGroupCategory typeD4 ζ) = 4 := by
  refine ⟨rfl, fun _ => rfl, ⟨typeD4.levelRMatrixRoot 1 ^ typeD4.index, ?_⟩,
    fun ζ h => quantumGroupCategory.rank_typeD4 ζ h⟩
  rw [isSimple_typeD4.orderOf_levelRMatrixRoot_zpow_index_sq 1, typeD4_lacingNumber,
    typeD4_dualCoxeterNumber]

/-- `SU(2)` at the level `k`, the category of the quantum group of `sl₂` at
`q = exp (π i / (k + 2))`: it has duals, and every simple object is isomorphic to its dual,
whatever duals are chosen. -/
theorem nonempty_iso_rightDual_typeA_one (k : ℕ) :
    Nonempty (RightRigidCategory
        (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))) ∧
      ∀ (_ : RightRigidCategory
          (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)))
        (X : quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)),
        Simple X → Nonempty (X ≅ Xᘁ) :=
  ⟨nonempty_rightRigidCategory _ _ (isSimple_typeA le_rfl).1, fun _ X hX =>
    quantumGroupCategory.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot k X hX⟩

/-- `SU(4)` at the level `1`, the category of the quantum group of `sl₄` at
`q = exp (π i / 5)`: it has duals, and it has a simple object that is not isomorphic to its
dual, whatever duals are chosen. -/
theorem exists_simple_isEmpty_iso_rightDual_typeA_three :
    Nonempty (RightRigidCategory
        (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index))) ∧
      ∀ _ : RightRigidCategory
          (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)),
        ∃ X : quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index),
          Simple X ∧ IsEmpty (X ≅ Xᘁ) :=
  ⟨nonempty_rightRigidCategory _ _ (isSimple_typeA (by norm_num)).1, fun _ =>
    quantumGroupCategory.exists_simple_isEmpty_iso_rightDual_typeA_three_levelRMatrixRoot_one⟩

end LevelOne

section Ribbon

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The category of the quantum group at `q = s ^ D`, where `D` is the determinant of the Cartan
matrix: the parameter at which the braiding and the twist of the R-matrix are defined from a
`D`-th root `s` of `q`. -/
noncomputable abbrev ribbonCategory {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ) :=
  quantumGroupCategory C (s ^ C.index)

/-- The tensor products of tilting modules at `q = s ^ D`, with the homomorphisms of modules. -/
abbrev TiltingProduct {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ) :=
  (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory

/-- The class of a tensor product of tilting modules in the category of the quantum group at
`q = s ^ D`. -/
noncomputable abbrev classOf {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)
    (X : TiltingProduct C s) : ribbonCategory C s :=
  (quantumGroupCategory.functor C (s ^ C.index)).obj X

/-- Weyl's quotient `∏ β > 0, sin (π (β, x + ρ) / ℓ) / sin (π (β, ρ) / ℓ)` of products of sines
over the positive roots, at a weight `x` and a natural number `ℓ`. -/
noncomputable abbrev sinQuotient (ℓ : ℕ) (x : I → ℤ) : ℝ :=
  (∏ᶠ β ∈ C.positiveRoots, Real.sin (Real.pi * C.form β (x + C.rho) / ℓ)) /
    ∏ᶠ β ∈ C.positiveRoots, Real.sin (Real.pi * C.form β C.rho / ℓ)

/-- The duality morphisms of the modules are duality morphisms of the category: the functor to
the category of the quantum group carries every duality between two tensor products `X` and `Y`
of tilting modules, a coevaluation `𝟙 ⟶ X ⊗ Y` and an evaluation `Y ⊗ X ⟶ 𝟙` that satisfy the
two triangle identities, to a duality of the classes whose coevaluation and evaluation are the
classes of the two maps. -/
theorem exists_exactPairing_classOf {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)
    (X Y : TiltingProduct C s) (p : ExactPairing X Y) :
    ∃ e : ExactPairing (classOf C s X) (classOf C s Y),
      e.coevaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map p.coevaluation' ∧
        e.evaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map p.evaluation' :=
  TensorIdeal.exists_exactPairing_quotientFunctor_obj _ p

/-- The category of the quantum group is a ribbon category whose braiding and twist are the
images of those of the modules.  For a Cartan datum of finite type and every complex unit `s`,
the category at `q = s ^ D` has a braiding, duals and an automorphism `θ` of its identity
functor with these properties.  For every reduced word `w` of the longest element of the Weyl
group and all tensor products `X` and `Y` of tilting modules, the braiding of the classes of
`X` and `Y` is the class of a homomorphism of modules `X ⊗ Y ⟶ Y ⊗ X` that acts as the universal
R-matrix followed by the exchange of the factors, and the component of `θ` at the class of `X`
is the class of an endomorphism of the module `X` that acts as the inverse of the ribbon
element.  And `θ` is a ribbon structure: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, and the
component of `θ` at the dual of an object is the dual of its component at the object. -/
theorem exists_braiding_twist_isRibbon (hC : C.IsFiniteType) (s : ℂˣ) :
    ∃ (_ : BraidedCategory (ribbonCategory C s)) (_ : RightRigidCategory (ribbonCategory C s))
      (θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)),
      (∀ w : List I, C.IsLongestWord w → ∀ X Y : TiltingProduct C s,
        (∃ b : X ⊗ Y ⟶ Y ⊗ X, b.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
          (β_ (classOf C s X) (classOf C s Y)).hom =
            (quantumGroupCategory.functor C (s ^ C.index)).map b) ∧
        ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
          θ.hom.app (classOf C s X) = (quantumGroupCategory.functor C (s ^ C.index)).map t) ∧
      TensorCat.IsRibbon θ := by
  obtain ⟨b, r, θ, hθ, hrib⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC s
  exact ⟨b, r, θ, hθ.forall_isLongestWord, hrib⟩

/-- For a Cartan datum of finite type and every complex unit `s`, the category of the quantum
group at `q = s ^ D` has a braiding, duals and an automorphism `θ` of its identity functor such
that the braiding and `θ` satisfy `Tilting.quantumGroupCategory.IsRMatrixRibbon`, the condition
that they are the classes of the braidings and of the twists of the R-matrix, and `θ` is a
ribbon structure. -/
theorem exists_isRMatrixRibbon_isRibbon (hC : C.IsFiniteType) (s : ℂˣ) :
    ∃ (_ : BraidedCategory (ribbonCategory C s)) (_ : RightRigidCategory (ribbonCategory C s))
      (θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsRibbon θ :=
  quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC s

/-- What the condition says of a braiding and an automorphism `θ` of the identity functor of the
category of the quantum group at `q = s ^ D`, over every field of characteristic zero: for
every reduced word `w` of the longest element of the Weyl group and all tensor products `X` and
`Y` of tilting modules, the braiding of the classes of `X` and `Y` is the class of a
homomorphism of modules that acts as the universal R-matrix followed by the exchange of the
factors, and the component of `θ` at the class of `X` is the class of an endomorphism of `X`
that acts as the inverse of the ribbon element. -/
theorem braiding_and_twist_of_isRMatrixRibbon {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)
    [BraidedCategory (ribbonCategory C s)]
    {θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {w : List I} (hw : C.IsLongestWord w)
    (X Y : TiltingProduct C s) :
    (∃ b : X ⊗ Y ⟶ Y ⊗ X, b.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
        (β_ (classOf C s X) (classOf C s Y)).hom =
          (quantumGroupCategory.functor C (s ^ C.index)).map b) ∧
      ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
        θ.hom.app (classOf C s X) = (quantumGroupCategory.functor C (s ^ C.index)).map t :=
  hθ.forall_isLongestWord w hw X Y

/-- The braiding and the twist of the category of the quantum group are determined.  Over every
field of characteristic zero, two braidings of the category at `q = s ^ D`, each with an
automorphism of the identity functor, whose braiding isomorphisms and whose components are the
classes of the braidings and of the twists of the R-matrix, are the same braiding and the same
automorphism. -/
theorem braidedCategory_eq_and_twist_eq {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)
    (b₁ b₂ : BraidedCategory (ribbonCategory C s))
    (θ₁ θ₂ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s))
    (h₁ : @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b₁ θ₁)
    (h₂ : @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b₂ θ₂) :
    b₁ = b₂ ∧ θ₁ = θ₂ := by
  obtain ⟨w, hw⟩ := (quantumGroupCategory.IsRMatrixRibbon.isFiniteType (b := b₁) h₁).exists_isLongestWord
  refine ⟨BraidedCategory.eq_of_braiding_eq _ _ fun X Y => ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := (quantumGroupCategory.IsRMatrixRibbon.forall_isLongestWord (b := b₁) h₁ w hw X.as Y.as).1
    obtain ⟨b', hb', e'⟩ := (h₂.forall_isLongestWord w hw X.as Y.as).1
    have hbb : b = b' := by
      ext : 1
      apply Hopf.FDRep.hom_ext
      exact hb.trans hb'.symm
    apply Iso.ext
    exact e.trans ((congrArg _ hbb).trans e'.symm)
  · ext X
    obtain ⟨t, ht, e⟩ := (quantumGroupCategory.IsRMatrixRibbon.forall_isLongestWord (b := b₁) h₁ w hw X.as X.as).2
    obtain ⟨t', ht', e'⟩ := (h₂.forall_isLongestWord w hw X.as X.as).2
    have htt : t = t' := by
      ext : 1
      apply Hopf.FDRep.hom_ext
      exact ht.trans ht'.symm
    exact e.trans ((congrArg _ htt).trans e'.symm)

/-- The trace of the ribbon structure is the quantum trace.  Over every field of characteristic
zero, for a braiding and an automorphism `θ` of the identity functor that are those of the
R-matrix and any duals, the trace of the class of an endomorphism `f` of a tensor product of
tilting modules, taken for the pivotal structure `u ∘ θ` where `u` is the Drinfeld morphism of
the braiding, is the multiplication by the trace of `K_{2ρ} ∘ f`, the quantum trace by which
the negligible morphisms are defined. -/
theorem ribbonTrace_functor_map {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)
    [BraidedCategory (ribbonCategory C s)] [RightRigidCategory (ribbonCategory C s)]
    {θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {X : TiltingProduct C s} (f : X ⟶ X) :
    TensorCat.ribbonTrace θ ((quantumGroupCategory.functor C (s ^ C.index)).map f) =
      quantumGroupCategory.trace C (s ^ C.index) X f • 𝟙 (𝟙_ (ribbonCategory C s)) :=
  quantumGroupCategory.ribbonTrace_functor_map C s hθ f

/-- The twist of a simple object.  For a simple Lie algebra and a complex unit `s`, with
`q = s ^ D`, the twist of the R-matrix at the class of an indecomposable tilting module whose
highest weight `x` lies in the Weyl alcove at the order of `q ^ 2` is the scalar
`s ^ (D (x, x) + 2 D (x, ρ))`, that is `q ^ (x, x + 2ρ)`. -/
theorem twist_app_classOf_of_mem_alcove (hC : C.IsSimple) (s : ℂˣ)
    [BraidedCategory (ribbonCategory C s)]
    {θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {T : TiltingProduct C s}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    θ.hom.app (classOf C s T) =
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) •
        𝟙 (classOf C s T) :=
  quantumGroupCategory.twist_app_functor_obj C s hC hθ hx hT

/-- The dimensions of the simple objects.  For a simple Lie algebra with lacing number `d`, an
integer `κ` at least the dual Coxeter number and `s = exp (π i / (d κ D))`, so that
`q = s ^ D = exp (π i / (d κ))`: for a braiding and a twist that are those of the R-matrix and
any duals, the dimension of the class of an indecomposable tilting module whose highest weight
`x` lies in the Weyl alcove at `ℓ = d κ` is Weyl's quotient
`∏ β > 0, sin (π (β, x + ρ) / ℓ) / sin (π (β, ρ) / ℓ)`. -/
theorem ribbonScalarDim_classOf_eq_sinQuotient (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (ribbonCategory C s)] [RightRigidCategory (ribbonCategory C s)]
    {θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ)) {T : TiltingProduct C s}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    TensorCat.ribbonScalarDim ℂ θ (classOf C s T) =
      (sinQuotient C (C.lacingNumber * κ) x : ℂ) :=
  quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs hθ hx hT

/-- At `q = exp (π i / (d κ))` the ribbon structure of the R-matrix is positive: for a braiding
and a twist that are those of the R-matrix and duals for which the twist is a ribbon structure,
the category of the quantum group is a ribbon fusion category in which the dimension of every
simple object is a positive real number. -/
theorem isPositiveTwist (hC : C.IsSimple) {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (ribbonCategory C s)] [RightRigidCategory (ribbonCategory C s)]
    {θ : 𝟭 (ribbonCategory C s) ≅ 𝟭 (ribbonCategory C s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (hrib : TensorCat.IsRibbon θ) :
    TensorCat.IsPositiveTwist (RingHom.id ℂ) θ :=
  quantumGroupCategory.isPositiveTwist C hC hκ hs hθ hrib

end Ribbon

section RankOneRibbon

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The category of quantum `sl₂` at `q = s ^ 2`: the category of the quantum group of type
`A₁` at `s ^ D`, where `D = 2` is the determinant of the Cartan matrix. -/
noncomputable abbrev sl2Category :=
  quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)

/-- The class of the natural module, the Weyl module of highest weight `1`, in the category of
quantum `sl₂` at `q = s ^ 2`; the natural module is an object at every parameter. -/
noncomputable abbrev naturalObj : sl2Category s :=
  (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).obj
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩

variable [BraidedCategory (sl2Category s)] {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
  (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)

include hθ

/-- Quantum `sl₂` at `q = s ^ 2`, over every field of characteristic zero: the twist of the
R-matrix at the class of the natural module is the scalar `s ^ 3 = q^(3/2)`, the value
`q ^ (x, x + 2ρ)` at its highest weight. -/
theorem twist_app_naturalObj : θ.hom.app (naturalObj s) = (s : k) ^ 3 • 𝟙 (naturalObj s) := by
  obtain ⟨t, ht, e⟩ := (hθ.forall_isLongestWord [0] (CartanDatum.isLongestWord_singleton _ 0)
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩).2
  have ht' : t = (s : k) ^ 3 • 𝟙 _ := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    rw [ht]
    exact RestrictedUq.twist_typeA_one_natural k s _ Nat.cast_one
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Linear k := TensorIdeal.quotientFunctor_linear _
  rw [e, ht']
  exact ((quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- Quantum `sl₂` at `q = s ^ 2`: the braiding `c` of the R-matrix of the class of the natural
module with itself satisfies the Hecke relation `c ∘ c = (s - s⁻³) c + s⁻² 1`, that is
`(c - s) (c + s⁻³) = 0`: its eigenvalues are `s = q^(1/2)` and `-s⁻³ = -q^(-3/2)`. -/
theorem braiding_naturalObj_hecke :
    (β_ (naturalObj s) (naturalObj s)).hom ≫ (β_ (naturalObj s) (naturalObj s)).hom =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (β_ (naturalObj s) (naturalObj s)).hom +
        ((s⁻¹ : kˣ) : k) ^ 2 • 𝟙 (naturalObj s ⊗ naturalObj s) := by
  obtain ⟨b, hb, e⟩ := (hθ.forall_isLongestWord [0] (CartanDatum.isLongestWord_singleton _ 0)
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩).1
  have hb' : b ≫ b = ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • b + ((s⁻¹ : kˣ) : k) ^ 2 • 𝟙 _ := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    change b.hom.1 ∘ₗ b.hom.1 =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • b.hom.1 + ((s⁻¹ : kˣ) : k) ^ 2 • LinearMap.id
    rw [hb]
    exact RestrictedUq.braiding_typeA_one_natural_hecke k s _ Nat.cast_one
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Linear k := TensorIdeal.quotientFunctor_linear _
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Additive := TensorIdeal.quotientFunctor_additive _
  have key := congrArg (quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map hb'
  rw [Functor.map_comp, Functor.map_add, Functor.map_smul, Functor.map_smul,
    CategoryTheory.Functor.map_id] at key
  rw [e]
  exact key

/-- Quantum `sl₂` at `q = s ^ 2` with `[2] = s ^ 2 + s ^ (-2) ≠ 0` and
`(s - s⁻³)² ≠ (1 - s⁻²)²`: the braiding of the R-matrix is not a symmetry.  The square of the
braiding of the class of the natural module with itself is not the identity. -/
theorem braiding_naturalObj_comp_self_ne
    (hs : ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2 ≠ (1 - ((s⁻¹ : kˣ) : k) ^ 2) ^ 2)
    (h2 : qInt (s ^ (CartanDatum.typeA 1).index) ((1 : ℕ) + 1 : ℤ) ≠ 0) :
    (β_ (naturalObj s) (naturalObj s)).hom ≫ (β_ (naturalObj s) (naturalObj s)).hom ≠
      𝟙 (naturalObj s ⊗ naturalObj s) := by
  obtain ⟨b, hb, e⟩ := (hθ.forall_isLongestWord [0] (CartanDatum.isLongestWord_singleton _ 0)
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
      tilting_rankOneWeyl_one _⟩).1
  have hb' : b = (quantumGroupCategory.rankOneBraiding s
      ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
        tilting_rankOneWeyl_one _⟩
      ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
        tilting_rankOneWeyl_one _⟩).hom := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    exact hb
  rw [e, hb']
  exact fun hc => quantumGroupCategory.map_rankOneBraiding_natural_comp_self_ne s hs h2
    (tilting_rankOneWeyl_one _)
    (((quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).map_comp _ _).trans hc)

end RankOneRibbon

end QuantumGroupCategorySanity

end Tilting
