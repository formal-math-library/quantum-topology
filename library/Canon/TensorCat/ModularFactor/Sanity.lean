import Canon.TensorCat.ModularFactor
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.UnitFactor.Invariance
import Canon.Lemmas.TensorCat.UnitFactor.Pair
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.Lemmas.TensorCat.UnitFactor.Splitting
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.ToricCharacterTwist
import Canon.Lemmas.TensorCat.VecG.TwistSum
import Canon.Lemmas.TensorCat.VecTwistSum
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.TensorCat.Witnesses.PairCategory

/-!
# Tests for factors of the unit object, their Gauss sums and anomalies

The notions of `Canon.TensorCat.ModularFactor` are tested on

* categories with simple unit object, where there is exactly one factor, it preserves every
  simple object, and Gauss sums, S-matrix, modularity and freedom from anomaly are those of
  `Canon.TensorCat.Modular` and `Canon.TensorCat.GaussSum`;
* finite-dimensional vector spaces, with anomaly `1`;
* the fusion categories `TensorCat.VecG k ω` of graded vector spaces of an abelian 3-cocycle
  `(ω, c)` with the twist `c(g, g)`, where the Gauss sums of the factor are the Gauss sums
  `∑ c(g, g)^(±1)` of the quadratic function: the semion, a modular category with Gauss sums
  `1 ± i` and anomaly `i` that is not anomaly-free; the toric code, which is anomaly-free;
  the toric code with a second twist, again anomaly-free, with Gauss sums `-2`;
  super vector spaces, which are not modular and have both Gauss sums `0`;
* super vector spaces with the trivial twist, where the odd simple object has dimension `-1`
  and the dimensions enter the Gauss sums through their squares;
* the direct sum `C ⊕ C` of a fusion category with itself, the category
  `Discrete WalkingPair ⥤ C` of pairs of objects of `C`, whose unit object `(𝟙, 𝟙)` is not
  simple: it has the two factors `(𝟙, 0)` and `(0, 𝟙)`, and with a twist on each summand the
  Gauss sums, the anomaly, modularity and freedom from anomaly are read summand by summand;
  pairs of vector spaces, two copies of the semion, and two copies of super vector spaces with
  different twists, where the Gauss sums of the two factors differ;
* multifusion categories in general, where the factors are the summands of any decomposition
  of the unit object into simple objects, the unit object is the direct sum of its factors,
  every class of simple objects is preserved by exactly one factor, and tensor products of
  simple objects of distinct factors vanish;
* ribbon equivalent categories, which are modular, and anomaly-free, together;
* the zero category, which has no factor.
-/

namespace TensorCat

namespace ModularFactorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v' u u'

/-! ### Factors -/

section Factors

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Property. When the unit object is simple there is exactly one factor, and its inclusion
into the unit object is an isomorphism: the unit object is its own only factor. -/
theorem unitFactor_unique_of_simple_unit [Simple (𝟙_ C)] :
    Nonempty (Unique (UnitFactor C)) ∧ ∀ s : UnitFactor C, IsIso s.subobject.arrow :=
  ⟨⟨UnitFactor.uniqueOfSimpleUnit⟩, fun s => s.isIso_arrow⟩

/-- Property. A factor is the whole unit object only when the unit object is simple: if the
inclusion of a factor is an isomorphism, the unit object is simple. -/
theorem simple_unit_of_unitFactor_isIso (s : UnitFactor C) (h : IsIso s.subobject.arrow) :
    Simple (𝟙_ C) :=
  s.simple_unit_of_isIso_arrow

/-- Degenerate case. A monoidal category whose unit object is a zero object has no factor. -/
theorem isEmpty_unitFactor_of_isZero_unit (h : IsZero (𝟙_ C)) : IsEmpty (UnitFactor C) :=
  UnitFactor.isEmpty_of_isZero_unit h

/-- Property. Every monomorphism from a simple object `X` into the unit object is, up to an
isomorphism of `X` with the underlying object, the inclusion of a factor. -/
theorem exists_unitFactor_of_mono {X : C} [Simple X] (f : X ⟶ 𝟙_ C) [Mono f] :
    ∃ (s : UnitFactor C) (e : (s.subobject : C) ≅ X), e.hom ≫ f = s.subobject.arrow :=
  ⟨UnitFactor.ofMono f, UnitFactor.ofMonoIso f, UnitFactor.ofMonoIso_hom_comp f⟩

/-- Property. Factors are simple subobjects up to isomorphism of subobjects: two factors whose
underlying objects are isomorphic compatibly with the inclusions are equal. -/
theorem unitFactor_eq_of_iso (s t : UnitFactor C) (e : (s.subobject : C) ≅ (t.subobject : C))
    (h : e.hom ≫ t.subobject.arrow = s.subobject.arrow) : s = t :=
  UnitFactor.ext (Subobject.eq_of_comm e h)

/-- Property. Membership of a class of simple objects in the set `[s]` does not depend on the
representative: the class of a simple object `X` is preserved by the factor `s` exactly when
`s ⊗ X ≅ X`. -/
theorem mem_simples_iff (s : UnitFactor C) (X : C) [Simple X] :
    SimpleClass.mk X ∈ s.simples ↔ Nonempty ((s.subobject : C) ⊗ X ≅ X) :=
  s.mem_simples_iff X

/-- Property. With a simple unit object, the factor preserves every simple object. -/
theorem simples_eq_univ_of_simple_unit [Simple (𝟙_ C)] (s : UnitFactor C) :
    s.simples = Set.univ :=
  s.simples_eq_univ

end Factors

/-! ### The splitting of a multifusion category along its factors -/

section Splitting

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. In a multifusion category the factors are the summands of any decomposition of
the unit object into simple objects: for a direct sum `𝟙 ≅ T 1 ⊕ ⋯ ⊕ T n` with simple
summands there is a bijection from the indices to the factors under which the inclusion of
the factor of `i` is the inclusion of the summand `T i`. -/
theorem unitFactor_bijective_summands [IsMultifusion k C] {n : ℕ} {T : Fin n → C}
    (hT : ∀ i, Simple (T i)) (b : Bicone T) (hb : b.IsBilimit) (e : 𝟙_ C ≅ b.pt) :
    ∃ f : Fin n → UnitFactor C, Function.Bijective f ∧
      ∀ i, ∃ φ : ((f i).subobject : C) ≅ T i, φ.hom ≫ b.ι i ≫ e.inv = (f i).subobject.arrow := by
  have := IsLocallyFinite.hasKernels k C
  have hm : ∀ i, Mono (b.ι i ≫ e.inv) := fun i =>
    (SplitMono.mk (e.hom ≫ b.π i) (by simp)).mono
  exact ⟨fun i => UnitFactor.ofMono (b.ι i ≫ e.inv),
    UnitFactor.bijective_ofMono_of_bicone hb e,
    fun i => ⟨UnitFactor.ofMonoIso _, UnitFactor.ofMonoIso_hom_comp _⟩⟩

/-- Property. In a multifusion category there are finitely many factors and the unit object
is their direct sum: the inclusions `ι s` of the factors have retractions `π s` that vanish on
the other factors, and `∑ s, π s ≫ ι s` is the identity of the unit object. -/
theorem unit_eq_sum_unitFactor [IsMultifusion k C] :
    Finite (UnitFactor C) ∧ ∃ π : ∀ s : UnitFactor C, 𝟙_ C ⟶ (s.subobject : C),
      (∀ s, s.subobject.arrow ≫ π s = 𝟙 _) ∧
      (∀ s s', s ≠ s' → s.subobject.arrow ≫ π s' = 0) ∧
      ∑ᶠ s, π s ≫ s.subobject.arrow = 𝟙 (𝟙_ C) := by
  have := IsLocallyFinite.hasKernels k C
  have h := exists_bicone_simple k (𝟙_ C)
  choose π hπ using UnitFactor.exists_arrow_comp_eq_id h
  exact ⟨UnitFactor.finite h, π, hπ,
    fun s s' hss' => UnitFactor.arrow_comp_eq_zero_of_ne h hss' _,
    UnitFactor.finsum_comp_arrow_eq_id h π hπ⟩

/-- Property. In a multifusion category every class of simple objects is preserved by exactly
one factor: the sets `[s]` of the factors partition the classes of simple objects. -/
theorem existsUnique_mem_simples [IsMultifusion k C] (i : SimpleClass C) :
    ∃! s : UnitFactor C, i ∈ s.simples :=
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  UnitFactor.existsUnique_mem_simples (exists_bicone_simple k (𝟙_ C)) i

/-- Property. In a multifusion category every factor preserves itself, the tensor product of
two distinct factors is zero, and a factor annihilates the simple objects that another factor
preserves. -/
theorem tensor_unitFactor [IsMultifusion k C] (s s' : UnitFactor C) :
    Nonempty ((s.subobject : C) ⊗ (s.subobject : C) ≅ (s.subobject : C)) ∧
      (s ≠ s' → IsZero ((s.subobject : C) ⊗ (s'.subobject : C))) ∧
      (s ≠ s' → ∀ i ∈ s.simples, IsZero ((s'.subobject : C) ⊗ i.out)) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have h := exists_bicone_simple k (𝟙_ C)
  exact ⟨UnitFactor.nonempty_tensor_self_iso h s,
    fun hss' => UnitFactor.isZero_tensor_of_ne h hss',
    fun hss' i hi => UnitFactor.isZero_tensor_of_preserved h hss' hi⟩

/-- Property. In a multifusion category a simple object that occurs in a tensor product
`X ⊗ Y` of simple objects, with `X` preserved by the factor `s`, is preserved by `s`: if the
class `m` has a non-zero morphism to the product of the classes `i` in `[s]` and `j`, then `m`
is in `[s]`. -/
theorem mem_simples_of_hom_tensor_ne_zero [IsMultifusion k C] (s : UnitFactor C)
    {i j m : SimpleClass C} (hi : i ∈ s.simples) (f : m.out ⟶ i.out ⊗ j.out) (hf : f ≠ 0) :
    m ∈ s.simples :=
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  UnitFactor.nonempty_tensor_iso_of_hom_ne_zero (exists_bicone_simple k (𝟙_ C)) s hi hf

/-- Property. In a braided multifusion category the tensor product of simple objects preserved
by distinct factors is zero: the category is the direct sum of the parts cut out by its
factors. -/
theorem isZero_tensor_of_mem_simples_of_ne [BraidedCategory C] [IsMultifusion k C]
    {s s' : UnitFactor C}
    (hss' : s ≠ s') {i j : SimpleClass C} (hi : i ∈ s.simples) (hj : j ∈ s'.simples) :
    IsZero (i.out ⊗ j.out) :=
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  UnitFactor.isZero_tensor_out_of_mem_simples (exists_bicone_simple k (𝟙_ C)) hss' hi hj

end Splitting

/-! ### The scalar of an endomorphism of the unit object on a factor -/

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. The scalar on a factor is well defined: if an endomorphism `f` of the unit
object satisfies `ι ≫ f = a • ι` for the inclusion `ι` of the factor, its scalar is `a`. -/
theorem scalar_eq_of_arrow_comp (s : UnitFactor C) (f : End (𝟙_ C)) (a : k)
    (h : s.subobject.arrow ≫ f = a • s.subobject.arrow) : s.scalar k f = a :=
  s.scalar_eq k h

/-- Value. The scalar of `a • 𝟙` on every factor is `a`; in particular the identity has
scalar `1` and the zero endomorphism has scalar `0`. -/
theorem scalar_smul_id (s : UnitFactor C) (a : k) :
    s.scalar k (a • 𝟙 (𝟙_ C)) = a ∧ s.scalar k (𝟙 (𝟙_ C)) = 1 ∧ s.scalar k 0 = 0 :=
  ⟨s.scalar_smul_id k a, s.scalar_id k, s.scalar_zero k⟩

/-- Property. With a simple unit object, the scalar of an endomorphism of the unit object on
the factor is the scalar `endScalar` by which it acts on the unit object. -/
theorem scalar_eq_endScalar_of_simple_unit [Simple (𝟙_ C)] (s : UnitFactor C)
    (f : End (𝟙_ C)) : s.scalar k f = endScalar k f :=
  s.scalar_eq_endScalar k f

end Scalar

/-! ### Gauss sums and anomalies with a simple unit object -/

section SimpleUnit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Property. In a pre-modular category, whose unit object is simple, the Gauss sums of the
factor are the Gauss sums of the category. -/
theorem gaussSum_eq_gaussSum_of_isPremodular (h : IsPremodular k θ) (s : UnitFactor C)
    (ε : ℤˣ) : s.gaussSum k θ ε = gaussSum k θ ε :=
  s.gaussSum_eq_gaussSum k h ε

/-- Property. With a simple unit object, a category is modular in the sense that allows a
unit object that is not simple exactly when it is a modular category. -/
theorem isMultimodular_iff_isModular_of_simple_unit [Simple (𝟙_ C)] :
    IsMultimodular k θ ↔ IsModular k θ :=
  isMultimodular_iff_isModular k θ

/-- Property. With a simple unit object, a category is anomaly-free exactly when it is a
modular category whose two Gauss sums are equal. -/
theorem isAnomalyFree_iff_of_simple_unit [Simple (𝟙_ C)] :
    IsAnomalyFree k θ ↔ IsModular k θ ∧ gaussSum k θ 1 = gaussSum k θ (-1) :=
  isAnomalyFree_iff_isModular_and_gaussSum_eq k θ

/-- Property. In a modular category over an algebraically closed field the Gauss sum `p^-` of
the factor is not zero, so the quotient in the anomaly is a quotient by a non-zero scalar,
and the anomaly `a` satisfies `a · (p^-)^2 = dim C`, the global dimension `p^+ p^-`. -/
theorem anomaly_mul_gaussSum_sq_of_isModular [IsAlgClosed k] (h : IsModular k θ)
    (s : UnitFactor C) :
    s.gaussSum k θ (-1) ≠ 0 ∧
      s.anomaly k θ * s.gaussSum k θ (-1) ^ 2 = premodularDim k θ := by
  have hd := h.premodularDim_ne_zero k
  have hm := h.gaussSum_mul_gaussSum k
  rw [← hm] at hd
  have h0 : s.gaussSum k θ (-1) ≠ 0 := by
    rw [s.gaussSum_eq_gaussSum k h.1]
    exact right_ne_zero_of_mul hd
  refine ⟨h0, ?_⟩
  rw [UnitFactor.anomaly, ← hm, ← s.gaussSum_eq_gaussSum k h.1, ← s.gaussSum_eq_gaussSum k h.1]
  field_simp

/-- Property. A modular category over an algebraically closed field is anomaly-free exactly
when the anomaly of its factor is `1`. -/
theorem isAnomalyFree_iff_anomaly_eq_one [IsAlgClosed k] (h : IsModular k θ) :
    IsAnomalyFree k θ ↔ ∀ s : UnitFactor C, s.anomaly k θ = 1 := by
  have hm := h.isMultimodular k
  refine ⟨fun hf s => ?_, fun ha => ⟨hm, fun s => ?_⟩⟩
  · have h0 := (anomaly_mul_gaussSum_sq_of_isModular k θ h s).1
    rw [UnitFactor.anomaly, hf.2 s, div_self h0]
  · have h0 := (anomaly_mul_gaussSum_sq_of_isModular k θ h s).1
    have h1 := ha s
    rw [UnitFactor.anomaly, div_eq_one_iff_eq h0] at h1
    exact h1

end SimpleUnit

/-! ### Equivalences that preserve the twists -/

section Equivalence

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- Property. Modularity with a unit object that need not be simple is a property of the
ribbon equivalence class: categories related by a braided tensor equivalence that preserves
the twists are modular together. -/
theorem isMultimodular_iff_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') :
    IsMultimodular k θ ↔ IsMultimodular k θ' :=
  h.isMultimodular_iff

/-- Property. Freedom from anomaly is a property of the ribbon equivalence class: categories
related by a braided tensor equivalence that preserves the twists are anomaly-free modular
categories together. -/
theorem isAnomalyFree_iff_of_isRibbonEquivalent (h : IsRibbonEquivalent k θ θ') :
    IsAnomalyFree k θ ↔ IsAnomalyFree k θ' :=
  h.isAnomalyFree_iff

end Equivalence

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Example. Finite-dimensional vector spaces have exactly one factor, their unit object. -/
theorem unique_unitFactor_vec : Nonempty (Unique (UnitFactor (FGModuleCat.{u} k))) :=
  have : Simple (𝟙_ (FGModuleCat.{u} k)) := fgModuleCat_simple_field
  ⟨UnitFactor.uniqueOfSimpleUnit⟩

/-- Example. Finite-dimensional vector spaces with the trivial twist are a modular category
with one factor; both Gauss sums of the factor are `1`, its anomaly is `1`, and the category
is anomaly-free. -/
theorem isAnomalyFree_vec (s : UnitFactor (FGModuleCat.{u} k)) (ε : ℤˣ) :
    IsMultimodular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ∧
      s.gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ε = 1 ∧
      s.anomaly k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 ∧
      IsAnomalyFree k (Iso.refl (𝟭 (FGModuleCat.{u} k))) := by
  have hmod := fgModuleCat_isModular_refl k
  have := hmod.1.1
  have := IsFusion.simple_unit k (FGModuleCat.{u} k)
  have hg : ∀ (t : UnitFactor (FGModuleCat.{u} k)) (ε : ℤˣ),
      t.gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ε = 1 := by
    intro t ε
    rw [t.gaussSum_eq_gaussSumAux k, gaussSumAux,
      fgModuleCat_finsum_simpleClass_refl k fun t d => t ^ (ε : ℤ) * d ^ 2]
    simp
  refine ⟨hmod.isMultimodular k, hg s ε, ?_, hmod.isMultimodular k, fun t => ?_⟩
  · rw [UnitFactor.anomaly, hg, hg, div_one]
  · rw [hg, hg]

end Vec

/-! ### Graded vector spaces -/

section GradedVectorSpaces

open groupCohomology

variable {k : Type u} [Field k]

/-- Example. For an abelian 3-cocycle `(ω, c)` on a finite abelian group `G`, the fusion
category `Vec_G^(ω,c)` of graded vector spaces with the twist `c(g, g)` has one factor, whose
Gauss sums are the Gauss sums `∑ q(g)^(±1)` of the quadratic function `q(g) = c(g, g)`. -/
theorem gaussSum_vecG {G : Type v} [CommGroup G] [Fintype G] (ζ : mulAbelianCocycles₃ G kˣ)
    (s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (ε : ℤˣ) :
    s.gaussSum k (VecG.twist ζ) ε = ∑ g : G, ((ζ.1.2 g g : kˣ) : k) ^ (ε : ℤ) := by
  have := (VecG.isPremodular_twist ζ).1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
  rw [s.gaussSum_eq_gaussSumAux k, gaussSumAux,
    VecG.finsum_simpleClass_twist ζ fun t d => t ^ (ε : ℤ) * d ^ 2]
  simp

/-- Value. Graded vector spaces of `ℤ/2` with the cyclic abelian 3-cocycle of a fourth root
of unity `ξ`, whose twists are `1` and `ξ`: the Gauss sums of the factor are `1 + ξ` and
`1 + ξ⁻¹`, and its anomaly is `ξ` unless `ξ = -1`.  For `ξ = -1`, super vector spaces, both
Gauss sums are `0` and the anomaly takes the value `0` of a quotient by zero. -/
theorem anomaly_vecG_cyclic_two (ξ : kˣ) (h₁ : ξ ^ (2 * 2) = 1) (h₂ : ξ ^ (2 * 2) = 1)
    (s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))) :
    s.gaussSum k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) 1 = 1 + (ξ : k) ∧
      s.gaussSum k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) (-1) =
        1 + (ξ : k)⁻¹ ∧
      ((ξ : k) ≠ -1 →
        s.anomaly k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) = ξ) ∧
      ((ξ : k) = -1 →
        s.anomaly k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) = 0) := by
  have := (VecG.isPremodular_twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)).1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle
    (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))
  have hg : ∀ ε : ℤˣ,
      s.gaussSum k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) ε =
        1 + (ξ : k) ^ (ε : ℤ) := by
    intro ε
    rw [s.gaussSum_eq_gaussSumAux k, gaussSumAux,
      VecG.finsum_simpleClass_twist_cyclic_two ξ h₁ h₂ fun t d => t ^ (ε : ℤ) * d ^ 2]
    simp
  have h1 := hg 1
  have h2 := hg (-1)
  simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg] at h1 h2
  have hξ : (ξ : k) ≠ 0 := ξ.ne_zero
  refine ⟨h1, h2, fun hne => ?_, fun he => ?_⟩
  · have h3 : (1 : k) + ξ ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
    rw [UnitFactor.anomaly, h1, h2]
    field_simp
    rw [div_eq_one_iff_eq (by rwa [add_comm])]
    ring
  · rw [UnitFactor.anomaly, h1, h2, he]
    simp

/-- Non-example. Graded vector spaces of `ℤ/2` with the cyclic abelian 3-cocycle of a fourth
root of unity `ξ` are modular exactly when `ξ ^ 2 ≠ 1`, that is for the semion and its mirror
image, with twists `1` and `ξ = ±i`; and they are never anomaly-free: where they are modular
the two Gauss sums `1 + ξ` and `1 + ξ⁻¹` differ. -/
theorem not_isAnomalyFree_vecG_cyclic_two (ξ : kˣ) (h₁ : ξ ^ (2 * 2) = 1)
    (h₂ : ξ ^ (2 * 2) = 1) :
    (IsMultimodular k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) ↔ ξ ^ 2 ≠ 1) ∧
      ¬ IsAnomalyFree k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) := by
  have := (VecG.isPremodular_twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)).1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle
    (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))
  have hiff : IsMultimodular k (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) ↔
      ξ ^ 2 ≠ 1 := by
    rw [isMultimodular_iff_isModular, VecG.isModular_twist_cyclic_iff]
    constructor
    · intro h h1
      rw [h1, orderOf_one] at h
      exact absurd h (by norm_num)
    · intro h
      exact orderOf_eq_prime (by rw [← pow_mul]; exact h₁) h
  refine ⟨hiff, fun hf => ?_⟩
  have hne := hiff.1 hf.1
  have s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂))) := UnitFactor.unit _
  have h := hf.2 s
  rw [(anomaly_vecG_cyclic_two ξ h₁ h₂ s).1, (anomaly_vecG_cyclic_two ξ h₁ h₂ s).2.1] at h
  have h3 : (ξ : k) = (ξ : k)⁻¹ := add_left_cancel h
  have h4 : (ξ : k) * ξ = 1 := by
    nth_rewrite 1 [h3]
    exact inv_mul_cancel₀ ξ.ne_zero
  exact hne (Units.ext (by rw [Units.val_pow_eq_pow_val, sq, h4, Units.val_one]))

/-- Example. The semion: graded vector spaces of `ℤ/2` over the complex numbers with the
cyclic abelian 3-cocycle of `i`, whose twist on the non-trivial simple object is `i`, are a
modular category whose factor has the anomaly `i`. -/
theorem anomaly_semion (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (s : UnitFactor (VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic (n := 2)
      (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)))) :
    IsMultimodular ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
        (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) ∧
      s.anomaly ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
        (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) = Complex.I := by
  refine ⟨(not_isAnomalyFree_vecG_cyclic_two _ h₁ h₂).1.2 fun h => ?_,
    (anomaly_vecG_cyclic_two _ h₁ h₂ s).2.2.1 fun h => ?_⟩
  · have h1 := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, Units.val_one] at h1
    norm_num at h1
  · rw [Units.val_mk0] at h
    have h1 := congrArg Complex.im h
    simp at h1

/-- Example. The toric code as a category of graded vector spaces (`ℤ/2 × ℤ/2`, braiding
`(-1)^(a b')`), over a field in which `2 ≠ 0`, is an anomaly-free modular category: both Gauss
sums of its factor are `1 + 1 + 1 - 1 = 2` and the anomaly is `1`. -/
theorem isAnomalyFree_toric (h2 : (2 : k) ≠ 0)
    (s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))) (ε : ℤˣ) :
    s.gaussSum k (VecG.twist (VecG.toricCocycle k)) ε = 2 ∧
      s.anomaly k (VecG.twist (VecG.toricCocycle k)) = 1 ∧
      IsAnomalyFree k (VecG.twist (VecG.toricCocycle k)) := by
  have hmod : IsModular k (VecG.twist (VecG.toricCocycle k)) :=
    (VecG.isModular_twist_iff _).2 (VecG.toricCocycle_nondegenerate h2)
  have hg : ∀ (t : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))))
      (ε : ℤˣ), t.gaussSum k (VecG.twist (VecG.toricCocycle k)) ε = 2 := by
    intro t ε
    rw [gaussSum_vecG, VecG.sum_multiplicative_zmod_two_prod]
    simp only [VecG.toricCocycle_braid_self, toAdd_ofAdd]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  refine ⟨hg s ε, ?_, hmod.isMultimodular k, fun t => by rw [hg, hg]⟩
  rw [UnitFactor.anomaly, hg, hg, div_self h2]

/-- Example. The toric code carries a second twist, the twist `c(g, g)` multiplied by the
character `(a, b) ↦ (-1)^(a + b)`: the twists of the four simple objects are `1, -1, -1, -1`
and their dimensions `1, -1, -1, 1`.  Over a field in which `2 ≠ 0` it is again an anomaly-free
modular category, and both Gauss sums of its factor are `1 - 1 - 1 - 1 = -2`: the Gauss sums
depend on the twist, not only on the braided category. -/
theorem isAnomalyFree_toric_trans_charAut (h2 : (2 : k) ≠ 0)
    (s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))) (ε : ℤˣ) :
    s.gaussSum k (VecG.twist (VecG.toricCocycle k) ≪≫
        VecG.charAut (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
          (VecG.toricSumCharacter k)) ε = -2 ∧
      s.anomaly k (VecG.twist (VecG.toricCocycle k) ≪≫
        VecG.charAut (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
          (VecG.toricSumCharacter k)) = 1 ∧
      IsAnomalyFree k (VecG.twist (VecG.toricCocycle k) ≪≫
        VecG.charAut (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
          (VecG.toricSumCharacter k)) := by
  have := (VecG.isPremodular_twist (VecG.toricCocycle k)).1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))
  have hg : ∀ (t : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))))
      (ε : ℤˣ), t.gaussSum k (VecG.twist (VecG.toricCocycle k) ≪≫
        VecG.charAut (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
          (VecG.toricSumCharacter k)) ε = -2 := fun t ε =>
    (t.gaussSum_eq_gaussSumAux k _ ε).trans (VecG.gaussSumAux_toric_trans_charAut ε)
  refine ⟨hg s ε, ?_, (VecG.isModular_toric_trans_charAut h2).isMultimodular k,
    fun t => by rw [hg, hg]⟩
  rw [UnitFactor.anomaly, hg, hg, div_self (neg_ne_zero.2 h2)]

/-- Non-example. Super vector spaces, as graded vector spaces of `ℤ/2` with the braiding
`(-1)^(a b)` and the twist `-1` on the odd simple object, are not modular: the double
braiding with the odd simple object is trivial. -/
theorem not_isMultimodular_sVec : ¬ IsMultimodular k (VecG.twist (VecG.sVecCocycle k)) := by
  have := (VecG.isPremodular_twist (VecG.sVecCocycle k)).1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))
  rw [isMultimodular_iff_isModular]
  intro hmod
  have h1 := (VecG.isModular_twist_iff _).1 hmod (Multiplicative.ofAdd 1)
    (fun _ => VecG.sVecCocycle_pairing _ _)
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Non-example. Super vector spaces with the twist `-1` on the odd simple object: both Gauss
sums of the factor are `1 + (-1) = 0`, hence equal, but the category is not anomaly-free, as
it is not modular. -/
theorem not_isAnomalyFree_sVec
    (s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))) (ε : ℤˣ) :
    s.gaussSum k (VecG.twist (VecG.sVecCocycle k)) ε = 0 ∧
      ¬ IsAnomalyFree k (VecG.twist (VecG.sVecCocycle k)) := by
  refine ⟨?_, fun h => not_isMultimodular_sVec h.1⟩
  rw [gaussSum_vecG, Fintype.sum_equiv Multiplicative.toAdd
    (fun g => (((VecG.sVecCocycle k).1.2 g g : kˣ) : k) ^ (ε : ℤ))
    (fun x : ZMod 2 => (((VecG.sVecCocycle k).1.2 (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd x) : kˣ) : k) ^ (ε : ℤ)) (fun _ => rfl), Pointed.sum_zmod_two]
  simp only [VecG.sVecCocycle_braid, toAdd_ofAdd, mul_zero, mul_one, VecG.zsign_zero,
    VecG.zsign_one]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

/-- Value. Super vector spaces with the trivial twist, for which the odd simple object has
twist `1` and dimension `-1`: the dimensions enter the Gauss sums of the factor through their
squares, and both Gauss sums are `1 · 1^2 + 1 · (-1)^2 = 2`. -/
theorem gaussSum_sVec_refl
    (s : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))) (ε : ℤˣ) :
    s.gaussSum k (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))))) ε =
      2 := by
  have := (VecG.isPremodular_twist (VecG.sVecCocycle k)).1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))
  rw [s.gaussSum_eq_gaussSumAux k, gaussSumAux,
    VecG.finsum_simpleClass_refl (VecG.sVecCocycle k) fun t d => t ^ (ε : ℤ) * d ^ 2,
    Fintype.sum_equiv Multiplicative.toAdd
      (fun g => (1 : k) ^ (ε : ℤ) * ((((VecG.sVecCocycle k).1.2 g g)⁻¹ : kˣ) : k) ^ 2)
      (fun x : ZMod 2 => (1 : k) ^ (ε : ℤ) *
        ((((VecG.sVecCocycle k).1.2 (Multiplicative.ofAdd x) (Multiplicative.ofAdd x))⁻¹ : kˣ) :
          k) ^ 2) (fun _ => rfl), Pointed.sum_zmod_two]
  simp only [VecG.sVecCocycle_braid, toAdd_ofAdd, mul_zero, mul_one, VecG.zsign_zero,
    VecG.zsign_one]
  norm_num

end GradedVectorSpaces

/-! ### The direct sum of a fusion category with itself -/

section Pair

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Example. The direct sum `C ⊕ C` of a fusion category with itself, the category of pairs of
objects of `C`, whose unit object `(𝟙, 𝟙)` is not simple, has exactly two factors, `(𝟙, 0)`
and `(0, 𝟙)`: for each of the two indices `j` exactly one factor has a zero object as its
component at the other index, and every factor is one of these two. -/
theorem unitFactor_pair [IsFusion k C] :
    Nat.card (UnitFactor (Discrete WalkingPair ⥤ C)) = 2 ∧
      ∃ e : WalkingPair ≃ UnitFactor (Discrete WalkingPair ⥤ C), ∀ (j : WalkingPair)
        (s : UnitFactor (Discrete WalkingPair ⥤ C)),
        IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) ↔
          s = e j := by
  obtain ⟨e, he⟩ := UnitFactor.exists_pairEquiv k (C := C)
  refine ⟨?_, e, he⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- Property. In `C ⊕ C` the factor at the index `j` preserves exactly the simple objects of
its own summand, those whose component at the other index is zero; and an endomorphism of the
unit object `(𝟙, 𝟙)` acts on it by the scalar of its component at `j`. -/
theorem simples_scalar_pair [IsFusion k C] (s : UnitFactor (Discrete WalkingPair ⥤ C))
    (j : WalkingPair)
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩)) :
    (∀ (X : Discrete WalkingPair ⥤ C) [Simple X],
      SimpleClass.mk X ∈ s.simples ↔ IsZero (X.obj ⟨WalkingPair.swap j⟩)) ∧
      ∀ f : End (𝟙_ (Discrete WalkingPair ⥤ C)), s.scalar k f = endScalar k (f.app ⟨j⟩) :=
  ⟨fun X _ => s.mem_simples_pair_iff k hz X, fun f => s.scalar_pair k hz f⟩

variable [BraidedCategory C] [RightRigidCategory C]

/-- Property. For a fusion category `C` with two ribbon structures `θ j`, the direct sum
`C ⊕ C` with the ribbon structure `θ j` on the summand `j`: the Gauss sums and the anomaly of
the factor at `j` are the Gauss sums of `C` with `θ j` and their quotient. -/
theorem gaussSum_pair [IsFusion k C] (θ : WalkingPair → (𝟭 C ≅ 𝟭 C))
    (hθ : ∀ j, IsRibbon (θ j)) (s : UnitFactor (Discrete WalkingPair ⥤ C)) (j : WalkingPair)
    (hz : IsZero ((s.subobject : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩)) :
    (∀ ε : ℤˣ, s.gaussSum k (familyTwist θ) ε = gaussSum k (θ j) ε) ∧
      s.anomaly k (familyTwist θ) = gaussSum k (θ j) 1 / gaussSum k (θ j) (-1) := by
  have hp : IsPremodular k (θ j) := ⟨inferInstance, hθ j⟩
  refine ⟨fun ε => ?_, ?_⟩
  · rw [s.gaussSum_pair k θ hz, hp.gaussSum_eq]
  · rw [s.anomaly_pair k θ hz, hp.gaussSum_eq, hp.gaussSum_eq]

/-- Property. The direct sum `C ⊕ C` of a fusion category with itself, with the automorphism
`θ j` on the summand `j`, is modular in the sense that allows a unit object that is not
simple exactly when `C` is a modular category with both `θ j`, and anomaly-free exactly when
`C` is anomaly-free with both; it is never a modular category with simple unit object. -/
theorem isMultimodular_pair_iff [IsFusion k C] (θ : WalkingPair → (𝟭 C ≅ 𝟭 C)) :
    (IsMultimodular k (familyTwist θ) ↔ ∀ j, IsModular k (θ j)) ∧
      (IsAnomalyFree k (familyTwist θ) ↔ ∀ j, IsAnomalyFree k (θ j)) ∧
      ¬ IsModular k (familyTwist θ) :=
  ⟨isMultimodular_familyTwist_iff k (isMultifusion_pair k C) θ,
    isAnomalyFree_familyTwist_iff k (isMultifusion_pair k C) θ,
    fun h => not_isFusion_pair_of_isFusion k C h.1.1⟩

end Pair

section PairExamples

open groupCohomology

variable (k : Type u) [Field k]

/-- Example. Pairs of finite-dimensional vector spaces with the trivial twist are a modular
category whose unit object is not simple: it has two factors, both Gauss sums of each factor
are `1`, the anomaly of each factor is `1`, and the category is anomaly-free. -/
theorem isAnomalyFree_pair_vec (s : UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{u} k))
    (ε : ℤˣ) :
    ¬ Simple (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) ∧
      Nat.card (UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) = 2 ∧
      IsMultimodular k (Iso.refl (𝟭 (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) ∧
      s.gaussSum k (Iso.refl (𝟭 (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) ε = 1 ∧
      s.anomaly k (Iso.refl (𝟭 (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) = 1 ∧
      IsAnomalyFree k (Iso.refl (𝟭 (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) := by
  have hmod := fgModuleCat_isModular_refl k
  have := hmod.1.1
  have hv := fun t => isAnomalyFree_vec k t
  have t : UnitFactor (FGModuleCat.{u} k) := (unique_unitFactor_vec k).some.default
  obtain ⟨e, he⟩ := (unitFactor_pair k (C := FGModuleCat.{u} k)).2
  obtain ⟨j, rfl⟩ := e.surjective s
  have hz := (he j (e j)).2 rfl
  have hg := fun ε => ((gaussSum_pair k (fun _ => Iso.refl (𝟭 (FGModuleCat.{u} k)))
    (fun _ => hmod.1.2) (e j) j hz).1 ε).trans
      ((gaussSum_eq_gaussSum_of_isPremodular k _ hmod.1 t ε).symm.trans (hv t ε).2.1)
  rw [familyTwist_refl] at hg
  have hm := ((isMultimodular_pair_iff k fun _ => Iso.refl (𝟭 (FGModuleCat.{u} k))).1).2
    fun _ => hmod
  have ha := ((isMultimodular_pair_iff k fun _ => Iso.refl (𝟭 (FGModuleCat.{u} k))).2.1).2
    fun _ => (hv t 1).2.2.2
  rw [familyTwist_refl] at hm ha
  refine ⟨pair_not_simple_unit, (unitFactor_pair k).1, hm, hg ε, ?_, ha⟩
  rw [UnitFactor.anomaly, hg, hg, div_one]

variable {k}

/-- Example. Two copies of the graded vector spaces of `ℤ/2` with the cyclic abelian
3-cocycle of a fourth root of unity `ξ`: each of the two factors has the Gauss sums `1 + ξ`
and `1 + ξ⁻¹` and, unless `ξ = -1`, the anomaly `ξ`; the direct sum is modular exactly when
`ξ ^ 2 ≠ 1`, two copies of the semion or of its mirror image, and it is never
anomaly-free. -/
theorem anomaly_pair_vecG_cyclic_two (ξ : kˣ) (h₁ : ξ ^ (2 * 2) = 1) (h₂ : ξ ^ (2 * 2) = 1)
    (s : UnitFactor (Discrete WalkingPair ⥤ VecG k (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))) :
    s.gaussSum k (familyTwist fun _ =>
        VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) 1 = 1 + (ξ : k) ∧
      s.gaussSum k (familyTwist fun _ =>
        VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) (-1) = 1 + (ξ : k)⁻¹ ∧
      ((ξ : k) ≠ -1 → s.anomaly k (familyTwist fun _ =>
        VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) = ξ) ∧
      (IsMultimodular k (familyTwist fun _ : WalkingPair =>
        VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) ↔ ξ ^ 2 ≠ 1) ∧
      ¬ IsAnomalyFree k (familyTwist fun _ : WalkingPair =>
        VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)) := by
  have hp := VecG.isPremodular_twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)
  have := hp.1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle
    (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))
  have t : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle
    (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂))) := UnitFactor.unit _
  have hv := anomaly_vecG_cyclic_two ξ h₁ h₂ t
  have hn := not_isAnomalyFree_vecG_cyclic_two ξ h₁ h₂
  obtain ⟨e, he⟩ := (unitFactor_pair k (C := VecG k (mulAbelianCocycles₃.toCocycle
    (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)))).2
  obtain ⟨j, rfl⟩ := e.surjective s
  have hz := (he j (e j)).2 rfl
  have hg := gaussSum_pair k (fun _ => VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂))
    (fun _ => hp.2) (e j) j hz
  have hi := isMultimodular_pair_iff k fun _ : WalkingPair =>
    VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) ξ h₁ h₂)
  have ht := fun ε => gaussSum_eq_gaussSum_of_isPremodular k _ hp t ε
  refine ⟨?_, ?_, fun hne => ?_, ?_, fun h => hn.2 (hi.2.1.1 h WalkingPair.left)⟩
  · rw [hg.1, ← ht, hv.1]
  · rw [hg.1, ← ht, hv.2.1]
  · rw [hg.2, ← ht, ← ht]
    exact hv.2.2.1 hne
  · rw [hi.1, ← hn.1, isMultimodular_iff_isModular]
    exact ⟨fun h => h WalkingPair.left, fun h _ => h⟩

/-- Example. Two copies of the semion, graded vector spaces of `ℤ/2` over the complex numbers
with the cyclic abelian 3-cocycle of `i`: a modular category whose unit object is not simple,
in which each of the two factors has the anomaly `i`. -/
theorem anomaly_pair_semion (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (s : UnitFactor (Discrete WalkingPair ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)))) :
    IsMultimodular ℂ (familyTwist fun _ : WalkingPair => VecG.twist
        (mulAbelianCocycles₃.cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) ∧
      s.anomaly ℂ (familyTwist fun _ => VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
        (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) = Complex.I := by
  have h := anomaly_pair_vecG_cyclic_two _ h₁ h₂ s
  refine ⟨h.2.2.2.1.2 fun h' => ?_, h.2.2.1 fun h' => ?_⟩
  · have h1 := congrArg Units.val h'
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, Units.val_one] at h1
    norm_num at h1
  · rw [Units.val_mk0] at h'
    have h1 := congrArg Complex.im h'
    simp at h1

/-- Value. Two copies of super vector spaces, the first with the twist `-1` on the odd simple
object and the second with the trivial twist: the Gauss sums of the factor `(𝟙, 0)` are those
of the first copy, `1 + (-1) = 0`, and the Gauss sums of the factor `(0, 𝟙)` are those of
the second copy, `1 + 1 = 2`.  So the Gauss sums depend on the factor. -/
theorem gaussSum_pair_sVec
    (s : UnitFactor (Discrete WalkingPair ⥤
      VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))) (ε : ℤˣ) :
    (IsZero ((s.subobject : Discrete WalkingPair ⥤
        VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))).obj ⟨WalkingPair.right⟩) →
      s.gaussSum k (familyTwist fun j => WalkingPair.casesOn j (VecG.twist (VecG.sVecCocycle k))
        (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))))) ε = 0) ∧
    (IsZero ((s.subobject : Discrete WalkingPair ⥤
        VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))).obj ⟨WalkingPair.left⟩) →
      s.gaussSum k (familyTwist fun j => WalkingPair.casesOn j (VecG.twist (VecG.sVecCocycle k))
        (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))))) ε = 2) := by
  have hp := VecG.isPremodular_twist (VecG.sVecCocycle k)
  have := hp.1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)))
  have t : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))) :=
    UnitFactor.unit _
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [s.gaussSum_pair k _ (j := WalkingPair.left) hz, ← t.gaussSum_eq_gaussSumAux k]
    exact (not_isAnomalyFree_sVec t ε).1
  · rw [s.gaussSum_pair k _ (j := WalkingPair.right) hz, ← t.gaussSum_eq_gaussSumAux k]
    exact gaussSum_sVec_refl t ε

/-- Example. Two copies of the toric code, over a field in which `2 ≠ 0`, the first with the twist
`c(g, g)` and the second with that twist multiplied by the character `(a, b) ↦ (-1)^(a + b)`: the
Gauss sums of the factor `(𝟙, 0)` are `2` and `2`, those of the factor `(0, 𝟙)` are `-2` and
`-2`, and the direct sum is anomaly-free.  Freedom from anomaly compares the two Gauss sums of one
factor, not those of different factors. -/
theorem isAnomalyFree_pair_toric (h2 : (2 : k) ≠ 0)
    (θ : WalkingPair → (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))) ≅ 𝟭 _))
    (hl : θ WalkingPair.left = VecG.twist (VecG.toricCocycle k))
    (hr : θ WalkingPair.right = VecG.twist (VecG.toricCocycle k) ≪≫
      VecG.charAut (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
        (VecG.toricSumCharacter k)) :
    (∀ (s : UnitFactor (Discrete WalkingPair ⥤
        VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))) (ε : ℤˣ),
      (IsZero ((s.subobject : Discrete WalkingPair ⥤
          VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))).obj ⟨WalkingPair.right⟩) →
        s.gaussSum k (familyTwist θ) ε = 2) ∧
      (IsZero ((s.subobject : Discrete WalkingPair ⥤
          VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))).obj ⟨WalkingPair.left⟩) →
        s.gaussSum k (familyTwist θ) ε = -2)) ∧
    IsAnomalyFree k (familyTwist θ) := by
  have hp := VecG.isPremodular_twist (VecG.toricCocycle k)
  have := hp.1
  have := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))
  have t : UnitFactor (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))) :=
    UnitFactor.unit _
  refine ⟨fun s ε => ⟨fun hz => ?_, fun hz => ?_⟩, (isMultimodular_pair_iff k θ).2.1.2 ?_⟩
  · rw [s.gaussSum_pair k _ (j := WalkingPair.left) hz, hl, ← t.gaussSum_eq_gaussSumAux k]
    exact (isAnomalyFree_toric h2 t ε).1
  · rw [s.gaussSum_pair k _ (j := WalkingPair.right) hz, hr, ← t.gaussSum_eq_gaussSumAux k]
    exact (isAnomalyFree_toric_trans_charAut h2 t ε).1
  · rintro (_ | _)
    · rw [hl]
      exact (isAnomalyFree_toric h2 t 1).2.2
    · rw [hr]
      exact (isAnomalyFree_toric_trans_charAut h2 t 1).2.2

end PairExamples

/-! ### The zero category -/

section Zero

variable (k : Type w) [Field k]

/-- Degenerate case. The zero category, with one object and one morphism, has no factor; it is
a modular category in the sense that allows a unit object that is not simple, the direct sum
of no modular category at all, and it is anomaly-free. -/
theorem isAnomalyFree_zeroCat :
    IsEmpty (UnitFactor ZeroCat.{v, u}) ∧ IsMultimodular k (Iso.refl (𝟭 ZeroCat.{v, u})) ∧
      IsAnomalyFree k (Iso.refl (𝟭 ZeroCat.{v, u})) := by
  have he : IsEmpty (UnitFactor ZeroCat.{v, u}) :=
    UnitFactor.isEmpty_of_isZero_unit (ZeroCat.isZero _)
  have hm : IsMultimodular k (Iso.refl (𝟭 ZeroCat.{v, u})) :=
    ⟨ZeroCat.isMultifusion k, ZeroCat.isRibbon_refl, fun s => he.elim s⟩
  exact ⟨he, hm, hm, fun s => he.elim s⟩

end Zero

end ModularFactorSanity

end TensorCat
