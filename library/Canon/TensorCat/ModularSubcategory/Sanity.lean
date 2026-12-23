import Canon.TensorCat.ModularSubcategory
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.Subcategory
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.ModularSubcategoryReplete
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.SubgroupModular

/-!
# Tests for modular subcategories

A modular subcategory is a class of objects that contains the unit object and is closed under
tensor products, retracts, direct sums of two objects and duals, and whose full subcategory is
a modular category for the braiding and the twist of the ambient category, which need not be
modular itself.

* Examples: the whole of a modular category, in particular the finite-dimensional vector
  spaces; the Müger centre of a modular category and, more generally, every fusion subcategory
  of a pre-modular category whose simple objects are isomorphic to the unit object; the
  centralizer of a modular subcategory of a modular category (Müger, Corollary 3.5); the
  representations with trivial action inside the representations of the group with two
  elements, a category that is not modular; in the pointed modular category of the cyclic
  group of order `6` with braiding `c(a, b) = 2 ^ (a b)` over `ℤ/13`, the objects graded by
  the elements of order dividing `2` and those graded by the elements of order dividing `3`,
  two modular subcategories that are the centralizers of each other; the image of a modular
  category in its Drinfeld centre (Müger, Remark 4.3); in the modules of the quantum double of
  the cyclic group of order `3`, in pointed form over `ℤ/7`, the objects graded by the graph
  of an isomorphism of the group onto its characters (Müger, Theorem 4.7).
* Non-examples: the whole of a pre-modular category that is not modular, such as the
  representations of the group with two elements with the trivial twist; a subcategory that
  contains a simple object, not isomorphic to the unit object, centralizing all its objects;
  in the pointed modular category of the cyclic group of order `4` with braiding
  `c(a, b) = 2 ^ (a b)` over `ℤ/17`, the objects graded by the elements of order dividing `2`:
  a fusion subcategory of a modular category that is not modular; in the modules of the
  quantum double of the cyclic group of order `3`, the objects graded by the group elements
  alone.
* Values: the vector spaces have one modular subcategory, and so do the representations of the
  group with two elements; for a finite abelian group `G` with an abelian 3-cocycle `(ω, c)`
  and a subgroup `H`, the graded vector spaces with degrees in `H` are a modular subcategory
  exactly when `c g h * c h g` is non-degenerate on `H`.
* Properties: a modular subcategory is replete and closed under direct summands and direct
  sums, the last two being consequences of the first; in a fusion category it is a fusion
  subcategory; the criterion by the block of the S-matrix of the ambient category; the Müger
  centre of a modular subcategory is trivial; the double centralizer of a modular subcategory of a
  modular category is the subcategory (Müger, Theorem 3.2); a modular subcategory is a direct
  factor: the category is the Deligne product of the subcategory and its centralizer (Müger,
  Theorem 4.2).
-/

namespace TensorCat

namespace ModularSubcategorySanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### General properties -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The whole category is a modular subcategory of itself exactly when it is modular. -/
theorem isModularSubcategory_top_iff : IsModularSubcategory k θ ⊤ ↔ IsModular k θ := by
  have hdual : ∀ X : C, (⊤ : ObjectProperty C) X → (⊤ : ObjectProperty C) Xᘁ :=
    fun _ _ => trivial
  let _ := (⊤ : ObjectProperty C).rightRigidFullSubcategory hdual
  have hE : (⊤ : ObjectProperty C).ι.IsEquivalence :=
    { essSurj := ⟨fun X => ⟨⟨X, trivial⟩, ⟨Iso.refl _⟩⟩⟩ }
  have key : IsModular k (restrictTwist ⊤ θ) ↔ IsModular k θ :=
    isModular_iff_of_preservesTwist k (⊤ : ObjectProperty C).ι fun _ => rfl
  rw [isModularSubcategory_iff_isThickMonoidal]
  exact ⟨fun ⟨_, _, hm⟩ => key.1 hm, fun hm => ⟨inferInstance, hdual, key.2 hm⟩⟩

/-- A replete class of objects that contains the unit object, tensor products and duals is a modular
subcategory exactly when its full subcategory is modular: it then has direct sums and summands. -/
theorem isModularSubcategory_iff_replete (P : ObjectProperty C) :
    IsModularSubcategory k θ P ↔
      ∃ (_ : P.IsClosedUnderIsomorphisms) (_ : P.IsMonoidal) (h : ∀ X : C, P X → P Xᘁ),
        letI := P.rightRigidFullSubcategory h
        IsModular k (restrictTwist P θ) :=
  isModularSubcategory_iff_isClosedUnderIsomorphisms k θ P

/-- A modular subcategory contains the unit object, the tensor product of two of its objects
and the dual of each of its objects. -/
theorem prop_unit_tensor_rightDual (P : ObjectProperty C) (hP : IsModularSubcategory k θ P) :
    P (𝟙_ C) ∧ (∀ X Y : C, P X → P Y → P (X ⊗ Y)) ∧ ∀ X : C, P X → P Xᘁ := by
  obtain ⟨_, h, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  exact ⟨P.prop_unit, fun X Y => P.prop_tensor, h⟩

/-- A modular subcategory is replete, it contains every direct summand of each of its objects
(in the form of a retract), and it contains every direct sum of two of its objects: an object
`Z` with inclusions `i₁`, `i₂` and projections `r₁`, `r₂` such that `i₁ ≫ r₁ = 𝟙`,
`i₂ ≫ r₂ = 𝟙` and `r₁ ≫ i₁ + r₂ ≫ i₂ = 𝟙`. -/
theorem prop_iso_retract_directSum (P : ObjectProperty C) (hP : IsModularSubcategory k θ P) :
    (∀ X Y : C, Nonempty (X ≅ Y) → P X → P Y) ∧
      (∀ (X Y : C) (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → P Y → P X) ∧
      ∀ (X Y Z : C) (i₁ : X ⟶ Z) (i₂ : Y ⟶ Z) (r₁ : Z ⟶ X) (r₂ : Z ⟶ Y),
        i₁ ≫ r₁ = 𝟙 X → i₂ ≫ r₂ = 𝟙 Y → r₁ ≫ i₁ + r₂ ≫ i₂ = 𝟙 Z → P X → P Y → P Z := by
  obtain ⟨_, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  refine ⟨fun X Y ⟨e⟩ => IsThickMonoidal.prop_of_iso P e,
    fun X Y i r hir => P.prop_of_retract ⟨i, r, hir⟩, ?_⟩
  intro X Y Z i₁ i₂ r₁ r₂ h₁ h₂ htot hX hY
  have h₁₂ : i₁ ≫ r₂ = 0 := by
    have h := congrArg (fun f => i₁ ≫ f ≫ r₂) htot
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      reassoc_of% h₁, h₂, Category.comp_id] at h
    exact add_eq_left.1 h
  have h₂₁ : i₂ ≫ r₁ = 0 := by
    have h := congrArg (fun f => i₂ ≫ f ≫ r₁) htot
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      reassoc_of% h₂, h₁, Category.comp_id] at h
    exact add_eq_right.1 h
  have hb := Limits.isBinaryBilimitOfTotal
    { pt := Z, fst := r₁, snd := r₂, inl := i₁, inr := i₂, inl_fst := h₁, inl_snd := h₁₂,
      inr_fst := h₂₁, inr_snd := h₂ } htot
  exact IsThickMonoidal.prop_biprod _ hb hX hY

/-- A modular subcategory of a fusion category is a fusion subcategory. -/
theorem isFusionSubcategory_of_isModularSubcategory [IsFusion k C] (P : ObjectProperty C)
    (hP : IsModularSubcategory k θ P) : IsFusionSubcategory k P := by
  obtain ⟨_, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
  exact IsThickMonoidal.isFusionSubcategory k P

/-- A fusion subcategory of a pre-modular category (a fusion category with a ribbon structure)
that contains the duals of its objects is a modular subcategory exactly when the block of the
S-matrix of the ambient category on the classes of its simple objects is invertible. -/
theorem isModularSubcategory_iff_isUnit_det_sMatrix [DecidableEq (SimpleClass C)]
    [IsFusion k C] (hθ : IsRibbon θ) (P : ObjectProperty C) [IsFusionSubcategory k P]
    (h : ∀ X : C, P X → P Xᘁ) (K : Finset (SimpleClass C)) (hK : ∀ a, a ∈ K ↔ P a.out) :
    IsModularSubcategory k θ P ↔ IsUnit (Matrix.of fun a b : K => sMatrix k θ a b).det :=
  haveI := IsFusionSubcategory.isThickMonoidal k P
  isModularSubcategory_iff_isUnit_det k θ P h ⟨inferInstance, hθ⟩ K hK

/-- The trivial subcategory: a fusion subcategory of a pre-modular category that contains the
duals of its objects and whose simple objects are all isomorphic to the unit object is a
modular subcategory, whether the ambient category is modular or not. -/
theorem isModularSubcategory_of_simple_iso_unit [IsFusion k C] (hθ : IsRibbon θ)
    (P : ObjectProperty C) [IsFusionSubcategory k P] (h : ∀ X : C, P X → P Xᘁ)
    (hP : ∀ X : C, Simple X → P X → Nonempty (X ≅ 𝟙_ C)) : IsModularSubcategory k θ P :=
  haveI := IsFusionSubcategory.isThickMonoidal k P
  (isModularSubcategory_iff_isThickMonoidal k θ P).2
    ⟨inferInstance, h, isModular_restrictTwist_of_simple_iso_unit k θ P h ⟨inferInstance, hθ⟩ hP⟩

/-- The Müger centre of a modular subcategory is trivial: a simple object of a modular
subcategory `D` of a pre-modular category with split simple objects that centralizes `D` is
isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_centralizer (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hD : IsModularSubcategory k θ D) (X : C) (hX : Simple X)
    (hDX : D X) (hcX : centralizer D X) : Nonempty (X ≅ 𝟙_ C) :=
  IsModularSubcategory.nonempty_iso_unit_of_centralizer k θ hC hsplit D hD hX hDX hcX

/-- A subcategory of a pre-modular category with split simple objects whose objects centralize
each other, and which contains a simple object not isomorphic to the unit object, is not a
modular subcategory. -/
theorem not_isModularSubcategory_of_le_centralizer (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hsym : D ≤ centralizer D) (X : C) (hX : Simple X) (hDX : D X)
    (hne : IsEmpty (X ≅ 𝟙_ C)) : ¬ IsModularSubcategory k θ D := fun hD =>
  hne.false (nonempty_iso_unit_of_centralizer k θ hC hsplit D hD X hX hDX (hsym X hDX)).some

/-- The centralizer of a modular subcategory of a modular category with split simple objects
is a modular subcategory (Müger, Corollary 3.5). -/
theorem isModularSubcategory_centralizer (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hD : IsModularSubcategory k θ D) :
    IsModularSubcategory k θ (centralizer D) :=
  IsModularSubcategory.centralizer k θ hC hsplit D hD

/-- A modular subcategory of a modular category with split simple objects is the centralizer
of its centralizer (Müger, Theorem 3.2). -/
theorem centralizer_centralizer_eq (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hD : IsModularSubcategory k θ D) :
    centralizer (centralizer D) = D := by
  obtain ⟨_, h, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  exact centralizer_centralizer_eq_of_isModular k θ hC hsplit D h

/-- A modular subcategory is a direct factor (Müger, Theorem 4.2): the tensor product
`(Y, X) ↦ Y ⊗ X` exhibits a pre-modular category with split simple objects, in particular a
modular one, as the Deligne product of any modular subcategory and its centralizer. -/
theorem isDeligneProduct_tensor_centralizer (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [D.IsMonoidal] (hD : IsModularSubcategory k θ D) :
    IsDeligneProduct k ((D.ι.prod (centralizer D).ι) ⋙ tensor C) := by
  classical
  obtain ⟨_, h, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  have hF := hC.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  exact TensorCat.isDeligneProduct_tensor_centralizer k θ hC hsplit D
    (Finset.univ.filter fun a => D a.out) (fun a => by simp)
    ((isModularSubcategory_iff_isUnit_det k θ D h hC _ (fun a => by simp)).mp hD)

/-- The Müger centre of a modular category with split simple objects is a modular
subcategory: it is the centralizer of the whole category. -/
theorem isModularSubcategory_mugerCenter (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsModularSubcategory k θ (mugerCenter C) :=
  isModularSubcategory_centralizer k θ hC hsplit ⊤ ((isModularSubcategory_top_iff k θ).2 hC)

end General

/-! ### The Drinfeld centre of a modular category -/

section Center

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- The image of a modular category in its Drinfeld centre (Müger, Remark 4.3): for a modular
category `C` with twist `θ` and an automorphism `θZ` of the identity functor of the Drinfeld
centre that restricts to `θ`, the objects of the centre isomorphic to some `(X, c_{X,–})` form
a modular subcategory, and its centralizer consists of the objects isomorphic to some
`(Y, c_{–,Y}⁻¹)`. -/
theorem isModularSubcategory_essImage_ofBraided (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (θZ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C))
    (hθ : ∀ X : C, (DrinfeldCenter.ofBraided C).map (θ.hom.app X) =
      θZ.hom.app ((DrinfeldCenter.ofBraided C).obj X)) :
    IsModularSubcategory k θZ (DrinfeldCenter.ofBraided C).essImage ∧
      centralizer (DrinfeldCenter.ofBraided C).essImage =
        (DrinfeldCenter.ofReverseBraided C).essImage := by
  have hF : IsFusion k C := hC.1.1
  have hbi : Limits.HasBinaryBiproducts C := by
    have := IsLocallyFinite.hasFiniteBiproducts k C
    exact Limits.hasBinaryBiproducts_of_finite_biproducts C
  have hic : IsIdempotentComplete C := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact Idempotents.isIdempotentComplete_of_abelian C
  have := DrinfeldCenter.faithful_ofBraided (C := C)
  have := DrinfeldCenter.full_ofBraided (C := C)
  have := DrinfeldCenter.additive_ofBraided (C := C)
  have := DrinfeldCenter.linear_ofBraided (C := C) k
  let K : ObjectProperty (DrinfeldCenter C) := (DrinfeldCenter.ofBraided C).essImage
  have hKfus : IsThickMonoidal K := isThickMonoidal_essImage (DrinfeldCenter.ofBraided C)
  have hKdual : ∀ W : DrinfeldCenter C, K W → K Wᘁ := fun W hW =>
    essImage_rightDual (DrinfeldCenter.ofBraided C) hW
  let _ := K.rightRigidFullSubcategory hKdual
  let I₀ : C ⥤ K.FullSubcategory :=
    K.lift (DrinfeldCenter.ofBraided C) (DrinfeldCenter.ofBraided C).obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal K (DrinfeldCenter.ofBraided C) _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact DrinfeldCenter.μ_comp_map_braiding_ofBraided X Y }
  have hI₀a : I₀.Additive := SubcategoryLift.additive K (DrinfeldCenter.ofBraided C) _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear K (DrinfeldCenter.ofBraided C) _
  have hI₀e : I₀.EssSurj := ⟨fun W => ⟨W.property.witness, ⟨K.isoMk W.property.getIso⟩⟩⟩
  have hI₀eq : I₀.IsEquivalence := { }
  have hrib : PreservesTwist I₀ θ (restrictTwist K θZ) := fun X => by
    ext
    exact hθ X
  exact ⟨(isModularSubcategory_iff_isThickMonoidal k θZ K).2
      ⟨hKfus, hKdual, (isModular_iff_of_preservesTwist k I₀ hrib).mp hC⟩,
    DrinfeldCenter.centralizer_essImage_ofBraided⟩

end Center

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces, with the trivial twist, has exactly one
modular subcategory: itself. -/
theorem isModularSubcategory_vec_iff (P : ObjectProperty (FGModuleCat.{u} k)) :
    IsModularSubcategory k (Iso.refl (𝟭 (FGModuleCat.{u} k))) P ↔ P = ⊤ := by
  constructor
  · intro hP
    obtain ⟨_, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k _ P).1 hP
    ext V
    simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := fgModuleCat_exists_bicone_simple V
    refine IsThickMonoidal.prop_of_iso P e.symm
      (IsThickMonoidal.prop_of_bicone P b hb fun i => ?_)
    have := hS i
    obtain ⟨e'⟩ := fgModuleCat_simple_iso (S i)
    exact IsThickMonoidal.prop_of_iso P e'.symm P.prop_unit
  · rintro rfl
    exact (isModularSubcategory_top_iff k _).2 (fgModuleCat_isModular_refl k)

end Vec

/-! ### Representations of the group with two elements -/

section Rep

variable (k : Type) [Field k]

/-- Over a field in which `2 ≠ 0`, the representations of the group `{1, -1}` on which `-1`
acts as the identity are a modular subcategory of the category of all representations, with
the trivial twist, although that category is not modular. -/
theorem isModularSubcategory_rep_two_trivial (h2 : (2 : k) ≠ 0) :
    IsModularSubcategory k (Iso.refl (𝟭 (FDRep k ℤˣ)))
      (fun X : FDRep k ℤˣ => Action.ρ X (-1) = 𝟙 X.V) := by
  have h : (fun X : FDRep k ℤˣ => Action.ρ X (-1) = 𝟙 X.V)
      = Witnesses.trivialOn ({-1} : Set ℤˣ) := by
    ext X
    simp [Witnesses.trivialOn_iff]
  rw [h, isModularSubcategory_iff_isThickMonoidal]
  exact ⟨inferInstance, fdRep_intUnits_trivialOn_rightDual k,
    fdRep_intUnits_isModular_restrictTwist_trivialOn k h2 _⟩

/-- Over a field in which `2 ≠ 0`, the category of all representations of the group `{1, -1}`,
with the trivial twist, is not a modular subcategory of itself: it is symmetric, and the sign
representation is not trivial. -/
theorem not_isModularSubcategory_rep_two_top (h2 : (2 : k) ≠ 0) :
    ¬ IsModularSubcategory k (Iso.refl (𝟭 (FDRep k ℤˣ))) ⊤ := fun h =>
  fdRep_intUnits_not_isModular_refl k h2 ((isModularSubcategory_top_iff k _).1 h)

/-- Over a field in which `2 ≠ 0`, the representations of the group `{1, -1}`, with the trivial
twist, have exactly one modular subcategory: the representations on which `-1` acts as the
identity. -/
theorem isModularSubcategory_rep_two_iff (h2 : (2 : k) ≠ 0)
    (P : ObjectProperty (FDRep k ℤˣ)) :
    IsModularSubcategory k (Iso.refl (𝟭 (FDRep k ℤˣ))) P ↔
      P = fun X : FDRep k ℤˣ => Action.ρ X (-1) = 𝟙 X.V := by
  have h : (fun X : FDRep k ℤˣ => Action.ρ X (-1) = 𝟙 X.V)
      = Witnesses.trivialOn ({-1} : Set ℤˣ) := by
    ext X
    simp [Witnesses.trivialOn_iff]
  constructor
  · intro hP
    obtain ⟨_, -, -⟩ := (isModularSubcategory_iff_isThickMonoidal k _ P).1 hP
    rcases IsThickMonoidal.eq_trivialOn_or_eq_top h2 P with rfl | rfl
    · exact h.symm
    · exact absurd hP (not_isModularSubcategory_rep_two_top k h2)
  · rintro rfl
    exact isModularSubcategory_rep_two_trivial k h2

end Rep

/-! ### Graded vector spaces of a finite abelian group -/

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The twist of the graded vector spaces of an abelian group `G` with the associator and the
braiding of an abelian 3-cocycle `(ω, c)`: a basis vector of degree `g` is multiplied by
`c g g`. -/
def quadTwist : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≅
    𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  NatIso.ofComponents
    (fun X => VecG.monoIso (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X)
      fun i => ζ.1.2 (X.deg i) (X.deg i))
    (fun f => VecG.twistIso_naturality ζ f)

/-- For a finite abelian group `G` with an abelian 3-cocycle `(ω, c)` and a subgroup `H`, the
graded vector spaces with all degrees in `H` are a modular subcategory of `Vec_G^(ω,c)`, with
the twist `c g g`, exactly when no element of `H` other than `1` has trivial double braiding
scalar `c g h * c h g` with every element `h` of `H`. -/
theorem isModularSubcategory_vecG_subgroup_iff [Finite G] (H : Subgroup G) :
    IsModularSubcategory k (quadTwist ζ)
        (fun X : VecG k (mulAbelianCocycles₃.toCocycle ζ) => ∀ i : X.ι, X.deg i ∈ H) ↔
      ∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  change IsModularSubcategory k (VecG.twist ζ) (VecG.supportedOn H) ↔ _
  rw [isModularSubcategory_iff_isThickMonoidal]
  constructor
  · rintro ⟨_, h, hm⟩
    exact (VecG.isModular_restrictTwist_supportedOn_iff ζ H h).1 hm
  · intro hnd
    exact ⟨inferInstance, VecG.supportedOn_rightDual H,
      (VecG.isModular_restrictTwist_supportedOn_iff ζ H _).2 hnd⟩

end VecG

/-! ### Two pointed modular categories -/

section Cyclic

open groupCohomology

attribute [local instance] VecG.fact_prime_thirteen VecG.fact_prime_seventeen

/-- The unit `2` of the field `ℤ/13`, an element of order `12`. -/
def two13 : (ZMod 13)ˣ :=
  ⟨2, 7, by decide, by decide⟩

/-- The abelian 3-cocycle `(ω, c)` on the cyclic group of order `6` with values in the units
of `ℤ/13` with `ω(a, b, c) = 2 ^ (6 a ⌊(b + c) / 6⌋)` and `c(a, b) = 2 ^ (a b)`, for the
representatives `0 ≤ a, b, c < 6`. -/
def zeta6 : mulAbelianCocycles₃ (Multiplicative (ZMod 6)) (ZMod 13)ˣ :=
  ⟨(fun a b c => two13 ^ (6 * (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 6))),
      fun a b => two13 ^ (a.toAdd.val * b.toAdd.val)),
    isAbelianMulCocycle₃_cyclic two13 (by decide) (by decide)⟩

/-- The unit `2` of the field `ℤ/17`, an element of order `8`. -/
def two17 : (ZMod 17)ˣ :=
  ⟨2, 9, by decide, by decide⟩

/-- The abelian 3-cocycle `(ω, c)` on the cyclic group of order `4` with values in the units
of `ℤ/17` with `ω(a, b, c) = 2 ^ (4 a ⌊(b + c) / 4⌋)` and `c(a, b) = 2 ^ (a b)`, for the
representatives `0 ≤ a, b, c < 4`. -/
def zeta4 : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) (ZMod 17)ˣ :=
  ⟨(fun a b c => two17 ^ (4 * (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 4))),
      fun a b => two17 ^ (a.toAdd.val * b.toAdd.val)),
    isAbelianMulCocycle₃_cyclic two17 (by decide) (by decide)⟩

/-- The graded vector spaces of the cyclic group of order `6` over `ℤ/13`, with the braiding
`c(a, b) = 2 ^ (a b)` and the twist `c(a, a)`, are a modular subcategory of themselves. -/
theorem isModularSubcategory_zeta6_top :
    IsModularSubcategory (ZMod 13) (quadTwist zeta6) ⊤ :=
  (isModularSubcategory_top_iff _ _).2 ((VecG.isModular_twist_iff zeta6).2 (by decide))

/-- In that category the objects graded by the elements of order dividing `2` are a modular
subcategory: the double braiding of the element of order `2` with itself is `2 ^ 18 = -1`. -/
theorem isModularSubcategory_zeta6_two :
    IsModularSubcategory (ZMod 13) (quadTwist zeta6)
      (fun X : VecG (ZMod 13) (mulAbelianCocycles₃.toCocycle zeta6) =>
        ∀ i : X.ι, orderOf (X.deg i) ∣ 2) := by
  rw [VecG.orderOf_dvd_eq_supportedOn]
  refine (isModularSubcategory_vecG_subgroup_iff zeta6 _).2 ?_
  simp only [MonoidHom.mem_ker, powMonoidHom_apply]
  decide

/-- In that category the objects graded by the elements of order dividing `3` are a modular
subcategory. -/
theorem isModularSubcategory_zeta6_three :
    IsModularSubcategory (ZMod 13) (quadTwist zeta6)
      (fun X : VecG (ZMod 13) (mulAbelianCocycles₃.toCocycle zeta6) =>
        ∀ i : X.ι, orderOf (X.deg i) ∣ 3) := by
  rw [VecG.orderOf_dvd_eq_supportedOn]
  refine (isModularSubcategory_vecG_subgroup_iff zeta6 _).2 ?_
  simp only [MonoidHom.mem_ker, powMonoidHom_apply]
  decide

/-- The centralizer of the first of these two modular subcategories is the second, which is
therefore a modular subcategory, as Müger's Corollary 3.5 predicts. -/
theorem isModularSubcategory_centralizer_zeta6_two :
    centralizer (fun X : VecG (ZMod 13) (mulAbelianCocycles₃.toCocycle zeta6) =>
        ∀ i : X.ι, orderOf (X.deg i) ∣ 2) = (fun X => ∀ i : X.ι, orderOf (X.deg i) ∣ 3) ∧
      IsModularSubcategory (ZMod 13) (quadTwist zeta6)
        (centralizer (fun X : VecG (ZMod 13) (mulAbelianCocycles₃.toCocycle zeta6) =>
          ∀ i : X.ι, orderOf (X.deg i) ∣ 2)) := by
  have h : centralizer (fun X : VecG (ZMod 13) (mulAbelianCocycles₃.toCocycle zeta6) =>
      ∀ i : X.ι, orderOf (X.deg i) ∣ 2) = fun X => ∀ i : X.ι, orderOf (X.deg i) ∣ 3 := by
    ext X
    rw [VecG.centralizer_iff]
    simp only [orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro hX i
      have h1 : ∀ g : Multiplicative (ZMod 6),
          zeta6.1.2 g (Multiplicative.ofAdd 3) * zeta6.1.2 (Multiplicative.ofAdd 3) g = 1 →
            g ^ 3 = 1 := by decide
      have h2 : (Multiplicative.ofAdd 3 : Multiplicative (ZMod 6)) ^ 2 = 1 := by decide
      exact h1 _ (hX (VecG.single (ZMod 13) (mulAbelianCocycles₃.toCocycle zeta6)
        (Multiplicative.ofAdd 3)) (fun _ => h2) i PUnit.unit)
    · intro hX Y hY i j
      have h1 : ∀ g h : Multiplicative (ZMod 6), g ^ 3 = 1 → h ^ 2 = 1 →
          zeta6.1.2 g h * zeta6.1.2 h g = 1 := by decide
      exact h1 _ _ (hX i) (hY j)
  exact ⟨h, h ▸ isModularSubcategory_zeta6_three⟩

/-- The graded vector spaces of the cyclic group of order `4` over `ℤ/17`, with the braiding
`c(a, b) = 2 ^ (a b)` and the twist `c(a, a)`, are a modular subcategory of themselves. -/
theorem isModularSubcategory_zeta4_top :
    IsModularSubcategory (ZMod 17) (quadTwist zeta4) ⊤ :=
  (isModularSubcategory_top_iff _ _).2 ((VecG.isModular_twist_iff zeta4).2 (by decide))

/-- In that modular category the objects graded by the elements of order dividing `2` form a
fusion subcategory, closed under duals, that is not a modular subcategory: the double braiding
of the element of order `2` with itself is `2 ^ 8 = 1`. -/
theorem not_isModularSubcategory_zeta4_two :
    ¬ IsModularSubcategory (ZMod 17) (quadTwist zeta4)
      (fun X : VecG (ZMod 17) (mulAbelianCocycles₃.toCocycle zeta4) =>
        ∀ i : X.ι, orderOf (X.deg i) ∣ 2) := by
  rw [VecG.orderOf_dvd_eq_supportedOn]
  refine fun h => absurd ((isModularSubcategory_vecG_subgroup_iff zeta4 _).1 h) ?_
  simp only [MonoidHom.mem_ker, powMonoidHom_apply]
  decide

end Cyclic

/-! ### The quantum double of the cyclic group of order three -/

section Double

open groupCohomology

attribute [local instance] VecG.fact_prime_seven

/-- The unit `2` of the field `ℤ/7`, an element of order `3`. -/
def two7 : (ZMod 7)ˣ :=
  ⟨2, 4, by decide, by decide⟩

/-- The abelian 3-cocycle `(1, c)` on `ℤ/3 × ℤ/3` with values in the units of `ℤ/7` of the
modules of the quantum double of the cyclic group of order `3`: a pair `(g, χ)` stands for the
element `g` of the group and the character `h ↦ 2 ^ (χ h)`, and `c((g, χ), (h, σ)) = 2 ^ (g σ)`
is the value of the character `σ` at `g`. -/
def double3 : mulAbelianCocycles₃ (Multiplicative (ZMod 3 × ZMod 3)) (ZMod 7)ˣ :=
  mulAbelianCocycles₃.ofBicharacter
    (fun x y => two7 ^ (x.toAdd.1.val * y.toAdd.2.val)) (by decide) (by decide)

/-- The graph of multiplication by `u` on `ℤ/3`, as a subgroup of `ℤ/3 × ℤ/3`. -/
def graph3 (u : ZMod 3) : Subgroup (Multiplicative (ZMod 3 × ZMod 3)) where
  carrier := {x | x.toAdd.2 = u * x.toAdd.1}
  mul_mem' := fun {x y} hx hy => by
    have hx' : x.toAdd.2 = u * x.toAdd.1 := hx
    have hy' : y.toAdd.2 = u * y.toAdd.1 := hy
    change (x.toAdd + y.toAdd).2 = u * (x.toAdd + y.toAdd).1
    rw [Prod.snd_add, Prod.fst_add, mul_add, hx', hy']
  one_mem' := (mul_zero u).symm
  inv_mem' := fun {x} hx => by
    have hx' : x.toAdd.2 = u * x.toAdd.1 := hx
    change (-x.toAdd).2 = u * (-x.toAdd).1
    rw [Prod.snd_neg, Prod.fst_neg, mul_neg, hx']

/-- The modules of the quantum double of the cyclic group of order `3` are a modular
subcategory of themselves. -/
theorem isModularSubcategory_double3_top :
    IsModularSubcategory (ZMod 7) (quadTwist double3) ⊤ :=
  (isModularSubcategory_top_iff _ _).2 ((VecG.isModular_twist_iff double3).2 (by decide))

/-- Müger's Theorem 4.7 for the cyclic group of order `3`: the modules of the quantum double
graded by the pairs `(g, α(g))`, for the homomorphism `α(g) = u g` from the group to its group
of characters, form a modular subcategory exactly when `u ≠ 0`, that is, when `α` is an
isomorphism. For `u = 0` these are the objects graded by the group elements alone. -/
theorem isModularSubcategory_double3_graph_iff (u : ZMod 3) :
    IsModularSubcategory (ZMod 7) (quadTwist double3)
        (fun X : VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle double3) =>
          ∀ i : X.ι, (X.deg i).toAdd.2 = u * (X.deg i).toAdd.1) ↔ u ≠ 0 := by
  have key : ∀ u : ZMod 3, (∀ g : Multiplicative (ZMod 3 × ZMod 3), g.toAdd.2 = u * g.toAdd.1 →
      (∀ h : Multiplicative (ZMod 3 × ZMod 3), h.toAdd.2 = u * h.toAdd.1 →
        double3.1.2 g h * double3.1.2 h g = 1) → g = 1) ↔ u ≠ 0 := by
    decide
  exact (isModularSubcategory_vecG_subgroup_iff double3 (graph3 u)).trans (key u)

/-- The centralizer of the modules of the quantum double graded by the pairs `(g, α(g))` is
the class of those graded by the pairs `(g, α(g)⁻¹)` (Müger, Theorem 4.7): for an isomorphism
`α` these are two modular subcategories that are the centralizers of each other. -/
theorem centralizer_double3_graph (u : ZMod 3) :
    centralizer (fun X : VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle double3) =>
        ∀ i : X.ι, (X.deg i).toAdd.2 = u * (X.deg i).toAdd.1) =
      fun X => ∀ i : X.ι, (X.deg i).toAdd.2 = -u * (X.deg i).toAdd.1 := by
  have h1 : ∀ (u : ZMod 3) (g : Multiplicative (ZMod 3 × ZMod 3)),
      double3.1.2 g (Multiplicative.ofAdd (1, u)) *
        double3.1.2 (Multiplicative.ofAdd (1, u)) g = 1 → g.toAdd.2 = -u * g.toAdd.1 := by
    decide
  have h2 : ∀ (u : ZMod 3) (g h : Multiplicative (ZMod 3 × ZMod 3)),
      g.toAdd.2 = -u * g.toAdd.1 → h.toAdd.2 = u * h.toAdd.1 →
        double3.1.2 g h * double3.1.2 h g = 1 := by
    decide
  ext X
  rw [VecG.centralizer_iff]
  constructor
  · intro hX i
    exact h1 u _ (hX (VecG.single (ZMod 7) (mulAbelianCocycles₃.toCocycle double3)
      (Multiplicative.ofAdd (1, u))) (fun _ => (mul_one u).symm) i PUnit.unit)
  · intro hX Y hY i j
    exact h2 u _ _ (hX i) (hY j)

end Double

end ModularSubcategorySanity

end TensorCat
