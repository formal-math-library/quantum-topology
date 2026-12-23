import Canon.Lemmas.NumberTheory.GoldenSquareRoot
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup
import Canon.Lemmas.TensorCat.WittGroup.SuperClasses
import Canon.Lemmas.TensorCat.WittGroup.SuperWittDimension
import Canon.Lemmas.TensorCat.WittGroup.SuperWittMap
import Canon.TensorCat.SuperWitt.Sanity
import Canon.TensorCat.SuperWittGroup

/-!
# Tests for the super Witt group

* **The relations and the universal property.**  Super Witt equivalent categories have the same
  class, tensor products over `sVec` multiply the classes, the classes generate, and if the
  classes form a group under the tensor product that group is this one.
* **The group consists of the classes.**  Every element is the class of a category, two classes
  are equal exactly when the categories are Witt equivalent over `sVec`, and relative centres
  are neutral.
* **The product is defined on the classes.**  Tensor products over `sVec` exist among the
  categories over `sVec`, and the group is commutative.
* **Values.**  The class of `sVec` is the neutral element; half the dimension modulo squares of
  totally positive numbers is a homomorphism, and separates `Fib ⊠ sVec` from `Vec ⊠ sVec`, so
  the group is not trivial.
* **Superizations.**  They exist, their image of `sVec` is the Müger centre, they respect Witt
  equivalence and Deligne products.  The toric code, with `sVec` along the diagonal, is none.
-/

namespace TensorCat

namespace SuperWittGroupSanity

open CategoryTheory MonoidalCategory groupCohomology

universe w v u

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

section Relations

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- The class of a generator. -/
abbrev cls (D : SuperBraidedFusionCat.{w, v} k) : SuperWittGroup.{w, v} k :=
  PresentedGroup.of D

/-- Property. Categories that are Witt equivalent over `sVec` have the same class. -/
theorem cls_eq_of_isSuperWittEquivalent {D D' : SuperBraidedFusionCat.{w, v} k}
    (h : IsSuperWittEquivalent k D.emb D'.emb) : cls D = cls D' :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨D, D', h, rfl⟩)

/-- Property. The class of a tensor product over `sVec` is the product of the classes. -/
theorem cls_eq_mul_of_isSuperTensorProduct {D D' P : SuperBraidedFusionCat.{w, v} k}
    (h : IsSuperTensorProduct k D.emb D'.emb P.Obj) : cls P = cls D * cls D' :=
  (PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := FreeGroup.of P)
    (y := FreeGroup.of D * FreeGroup.of D') (Or.inr ⟨D, D', P, h, rfl⟩)).trans (map_mul _ _ _)

/-- Property. The classes generate the group. -/
theorem closure_range_cls :
    Subgroup.closure (Set.range (cls (k := k))) = (⊤ : Subgroup (SuperWittGroup.{w, v} k)) :=
  PresentedGroup.closure_range_of _

/-- Property. A function into a group that is constant on super Witt classes and multiplicative
on tensor products over `sVec` factors through the classes by exactly one homomorphism. -/
theorem existsUnique_lift {G : Type*} [Group G] (f : SuperBraidedFusionCat.{w, v} k → G)
    (hW : ∀ D D' : SuperBraidedFusionCat.{w, v} k,
      IsSuperWittEquivalent k D.emb D'.emb → f D = f D')
    (hP : ∀ D D' P : SuperBraidedFusionCat.{w, v} k,
      IsSuperTensorProduct k D.emb D'.emb P.Obj → f P = f D * f D') :
    ∃! φ : SuperWittGroup.{w, v} k →* G, ∀ D, φ (cls D) = f D := by
  have h : ∀ r ∈ superWittRelators.{w, v} k, FreeGroup.lift f r = 1 := by
    rintro r (⟨D, D', hD, rfl⟩ | ⟨D, D', P, hD, rfl⟩)
    · simp [hW D D' hD]
    · simp [hP D D' P hD]
  refine ⟨PresentedGroup.toGroup h, fun D => PresentedGroup.toGroup.of h, fun φ hφ => ?_⟩
  exact PresentedGroup.ext fun D => (hφ D).trans (PresentedGroup.toGroup.of h).symm

/-- Property. If the super Witt classes form a group under the tensor product over `sVec`, that
group is this one. -/
theorem existsUnique_mulEquiv {G : Type*} [Group G]
    (f : SuperBraidedFusionCat.{w, v} k → G) (hf : Function.Surjective f)
    (hW : ∀ D D' : SuperBraidedFusionCat.{w, v} k,
      f D = f D' ↔ IsSuperWittEquivalent k D.emb D'.emb)
    (hP : ∀ D D' P : SuperBraidedFusionCat.{w, v} k,
      IsSuperTensorProduct k D.emb D'.emb P.Obj → f P = f D * f D')
    (hE : ∀ D D' : SuperBraidedFusionCat.{w, v} k, ∃ P : SuperBraidedFusionCat.{w, v} k,
      IsSuperTensorProduct k D.emb D'.emb P.Obj) :
    ∃! e : SuperWittGroup.{w, v} k ≃* G, ∀ D, e (cls D) = f D := by
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_lift f (fun D D' => (hW D D').2) hP
  let g : G → SuperBraidedFusionCat.{w, v} k := fun x => (hf x).choose
  have hg : ∀ x, f (g x) = x := fun x => (hf x).choose_spec
  let ψ : G →* SuperWittGroup.{w, v} k := MonoidHom.mk' (fun x => cls (g x)) fun x y => by
    obtain ⟨P, h⟩ := hE (g x) (g y)
    rw [← cls_eq_mul_of_isSuperTensorProduct h]
    refine cls_eq_of_isSuperWittEquivalent ((hW _ _).1 ?_)
    rw [hg, hP _ _ _ h, hg, hg]
  have h1 : ψ.comp φ = MonoidHom.id _ := PresentedGroup.ext fun D =>
    cls_eq_of_isSuperWittEquivalent ((hW _ _).1 ((hg _).trans (hφ D)))
  have h2 : φ.comp ψ = MonoidHom.id _ := MonoidHom.ext fun x => (hφ _).trans (hg x)
  refine ⟨φ.toMulEquiv ψ h1 h2, hφ, fun e he => ?_⟩
  exact MulEquiv.toMonoidHom_injective (hφ' e.toMonoidHom he)

/-- Link. The class of a category with its embedding is the class of its generator. -/
theorem superWittClass_eq_cls (D : SuperBraidedFusionCat.{w, v} k)
    (h : D.emb.essImage = mugerCenter D.Obj) : superWittClass k D.emb h = cls D :=
  rfl

/-- Property, the universal property read on the classes of the categories with their embeddings:
a function on the categories over `sVec` with values in a group which is constant on Witt
equivalence over `sVec` and multiplicative on tensor products over `sVec` is the composite of
`superWittClass` with exactly one homomorphism. -/
theorem existsUnique_lift_superWittClass {G : Type*} [Group G]
    (f : SuperBraidedFusionCat.{w, v} k → G)
    (hW : ∀ D D' : SuperBraidedFusionCat.{w, v} k,
      IsSuperWittEquivalent k D.emb D'.emb → f D = f D')
    (hP : ∀ D D' P : SuperBraidedFusionCat.{w, v} k,
      IsSuperTensorProduct k D.emb D'.emb P.Obj → f P = f D * f D') :
    ∃! φ : SuperWittGroup.{w, v} k →* G,
      ∀ (D : SuperBraidedFusionCat.{w, v} k) (h : D.emb.essImage = mugerCenter D.Obj),
        φ (superWittClass k D.emb h) = f D := by
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_lift f hW hP
  exact ⟨φ, fun D h => hφ D, fun ψ hψ => hφ' ψ fun D =>
    hψ D D.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Relations

section Products

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- Property. The product of two classes is the class of a tensor product over `sVec`, and the
classes commute. -/
theorem exists_cls_eq_mul (D E : SuperBraidedFusionCat.{v, v} k) :
    ∃ P : SuperBraidedFusionCat.{v, v} k,
      IsSuperTensorProduct k D.emb E.emb P.Obj ∧ cls D * cls E = cls P ∧
        cls E * cls D = cls P := by
  obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct D E
  exact ⟨P, hP, (cls_eq_mul_of_isSuperTensorProduct hP).symm,
    (cls_eq_mul_of_isSuperTensorProduct
      (SuperBraidedFusionCat.isSuperTensorProduct_comm hP)).symm⟩

/-- Property. The super Witt group is commutative. -/
protected theorem mul_comm (x y : SuperWittGroup.{v, v} k) : x * y = y * x := by
  have key : ∀ D : SuperBraidedFusionCat.{v, v} k, Subgroup.centralizer {cls D} = ⊤ := fun D => by
    rw [eq_top_iff, ← closure_range_cls, Subgroup.closure_le]
    rintro _ ⟨E, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    obtain ⟨P, -, h1, h2⟩ := exists_cls_eq_mul D E
    exact h1.trans h2.symm
  have hc : Subgroup.center (SuperWittGroup.{v, v} k) = ⊤ := by
    rw [eq_top_iff, ← closure_range_cls, Subgroup.closure_le]
    rintro _ ⟨D, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro z
    have hz : z ∈ Subgroup.centralizer {cls D} := by
      rw [key]
      trivial
    exact (Subgroup.mem_centralizer_iff.1 hz _ rfl).symm
  have hy : y ∈ Subgroup.center (SuperWittGroup.{v, v} k) := by
    rw [hc]
    trivial
  exact (Subgroup.mem_center_iff.1 hy x)

/-- Property. Every element of the super Witt group is the class of a category over `sVec`. -/
theorem cls_surjective : Function.Surjective
    (cls : SuperBraidedFusionCat.{v, v} k → SuperWittGroup.{v, v} k) :=
  SuperBraidedFusionCat.of_surjective

/-- Property. Two categories over `sVec` have the same class exactly when they are Witt
equivalent over `sVec`: the elements of the group are the super Witt classes. -/
theorem cls_eq_iff (D E : SuperBraidedFusionCat.{v, v} k) :
    cls D = cls E ↔ IsSuperWittEquivalent k D.emb E.emb :=
  SuperBraidedFusionCat.of_eq_of_iff

/-- Property. The class of a category with the reversed braiding is the inverse class. -/
theorem cls_reverse (D : SuperBraidedFusionCat.{v, v} k) : cls D.reverse = (cls D)⁻¹ := by
  obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct D D.reverse
  refine eq_inv_of_mul_eq_one_right ((cls_eq_mul_of_isSuperTensorProduct hP).symm.trans ?_)
  exact SuperBraidedFusionCat.of_eq_one
    (SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hP)

/-- Property. `[C] · [C^rev] = 1` for the super Witt classes. -/
theorem superWittClass_mul_reverse (D : SuperBraidedFusionCat.{v, v} k)
    (h : D.emb.essImage = mugerCenter D.Obj)
    (h' : D.reverse.emb.essImage = mugerCenter D.reverse.Obj) :
    superWittClass k D.emb h * superWittClass k D.reverse.emb h' = 1 := by
  rw [superWittClass_eq_cls D h, superWittClass_eq_cls D.reverse h', cls_reverse, mul_inv_cancel]

/-- Value. The class of a relative centre of a fusion category over `sVec` is neutral. -/
theorem cls_eq_one_of_isRelativeCenter (D : SuperBraidedFusionCat.{v, v} k)
    (h : IsSuperWittEquivalent.IsRelativeCenter k D.emb) : cls D = 1 :=
  SuperBraidedFusionCat.of_eq_one h

variable {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D] (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive]
  [e.Linear k] [e.Full] [e.Faithful]
  {D' : Type (v + 1)} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [IsFusion k D'] (e' : (SuperVec k).1 ⥤ D') [e'.Braided] [e'.Additive]
  [e'.Linear k] [e'.Full] [e'.Faithful]

/-- Property. Two categories over `sVec` have the same super Witt class exactly when they are
Witt equivalent over `sVec`. -/
theorem superWittClass_eq_iff (h : e.essImage = mugerCenter D)
    (h' : e'.essImage = mugerCenter D') :
    superWittClass k e h = superWittClass k e' h' ↔ IsSuperWittEquivalent k e e' :=
  cls_eq_iff _ _

/-- Property. The class of a category over `sVec` is that of the generator of any category over
`sVec` braided equivalent to it, whatever the embeddings of `sVec`. -/
theorem superWittClass_eq_of_isBraidedEquivalent (h : e.essImage = mugerCenter D)
    (E : SuperBraidedFusionCat.{v, v} k) (hE : IsBraidedEquivalent k D E.Obj) :
    superWittClass k e h = PresentedGroup.of E :=
  (cls_eq_iff _ _).2 (SuperBraidedFusionCat.superClass_eq_iff.1
    (SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent hE))

/-- Property. Every element of the super Witt group is the super Witt class of some category
over `sVec`. -/
theorem exists_superWittClass_eq (x : SuperWittGroup.{v, v} k) :
    ∃ (D : SuperBraidedFusionCat.{v, v} k) (h : D.emb.essImage = mugerCenter D.Obj),
      superWittClass k D.emb h = x := by
  obtain ⟨D, rfl⟩ := cls_surjective x
  exact ⟨D, SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D, rfl⟩

end Products

section Superizations

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]
  {C' : Type (v + 1)} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [IsFusion k C']
  {P' : Type (v + 1)} [Category.{v} P'] [Preadditive P'] [Linear k P'] [MonoidalCategory P']
  [BraidedCategory P'] [IsFusion k P']

/-- Example. Every non-degenerate braided fusion category has a superization, a braided fusion
category over `sVec`. -/
theorem exists_isSuperization (hC : HasTrivialMugerCenter C) :
    ∃ D : SuperBraidedFusionCat.{v, v} k, IsSuperization k C D.emb := by
  obtain ⟨P, _, _, _, _, _, hP, e, _, ha, hl, hf, hi, h, hT⟩ := exists_superization k C hC
  exact ⟨⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e,
    inferInstance, hP, ha, hl, hf, hi, h⟩, hT⟩

omit [CharZero k] [IsFusion k P] in
/-- Property. In a superization of a non-degenerate category `sVec` is the Müger centre. -/
theorem essImage_of_isSuperization [IsFusion k P] (hC : HasTrivialMugerCenter C)
    {e : (SuperVec k).1 ⥤ P} (h : IsSuperization k C e) : e.essImage = mugerCenter P := by
  obtain ⟨T, _, hT, hb, he⟩ := h
  exact essImage_eq_mugerCenter_of_iso_sectR k hC hT hb he

variable (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (e' : (SuperVec k).1 ⥤ P') [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- Property. Superizations of Witt equivalent categories have the same super Witt class. -/
theorem superWittClass_eq_of_isWittEquivalent (hC : HasTrivialMugerCenter C)
    (hC' : HasTrivialMugerCenter C') (hs : IsSuperization k C e) (hs' : IsSuperization k C' e')
    (h : IsWittEquivalent k C C') :
    superWittClass k e (essImage_of_isSuperization hC hs) =
      superWittClass k e' (essImage_of_isSuperization hC' hs') :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (Or.inl ⟨⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      essImage_of_isSuperization hC hs⟩, ⟨P', inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, e', inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, essImage_of_isSuperization hC' hs'⟩,
      isSuperWittEquivalent_of_isWittEquivalent k e e' hC hC' hs hs' h, rfl⟩)

/-- Property. The class of the superization of a Deligne product is the product of the classes
of the superizations. -/
theorem superWittClass_mul {X : Type (v + 1)} [Category.{v} X] [Preadditive X] [Linear k X]
    [MonoidalCategory X] [BraidedCategory X] [IsFusion k X] (hX : HasTrivialMugerCenter X)
    {Q : Type (v + 1)} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion k Q] (f : (SuperVec k).1 ⥤ Q) [f.Braided] [f.Additive]
    [f.Linear k] [f.Full] [f.Faithful] (hC : HasTrivialMugerCenter C)
    (hC' : HasTrivialMugerCenter C') {S : C × C' ⥤ X} [S.Monoidal] (hS : IsDeligneProduct k S)
    (hSb : IsProdBraided S) (hs : IsSuperization k C e) (hs' : IsSuperization k C' e')
    (hf : IsSuperization k X f) :
    superWittClass k e (essImage_of_isSuperization hC hs) *
        superWittClass k e' (essImage_of_isSuperization hC' hs') =
      superWittClass k f (essImage_of_isSuperization hX hf) :=
  (cls_eq_mul_of_isSuperTensorProduct
    (D := ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      essImage_of_isSuperization hC hs⟩)
    (D' := ⟨P', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e',
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      essImage_of_isSuperization hC' hs'⟩)
    (P := ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      essImage_of_isSuperization hX hf⟩)
    (isSuperTensorProduct_of_isSuperization k e e' hC hC' hS hSb hs hs' hf)).symm

end Superizations

section Values

/-- Value. The class of `sVec`, over itself by the identity, is the neutral element. -/
theorem superWittClass_superVec [IsFusion ℂ (SuperVec ℂ).1]
    (h : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1) :
    superWittClass ℂ (𝟭 (SuperVec ℂ).1) h = 1 := by
  let D : SuperBraidedFusionCat.{0, 0} ℂ :=
    ⟨(SuperVec ℂ).1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, h⟩
  have h1 : cls D = cls D * cls D := cls_eq_mul_of_isSuperTensorProduct (D := D) (D' := D)
    (P := D) SuperTensorProductSanity.isSuperTensorProduct_superVec
  exact left_eq_mul.1 h1

section Dimension

open FSymbol.Fibonacci

/-- Value. The classes of `Fib ⊠ sVec` and of `Vec ⊠ sVec` are different: the super Witt group is
not trivial. -/
theorem superWittClass_fib_ne
    {P : Type 1} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [IsFusion ℂ P] (e : (SuperVec ℂ).1 ⥤ P) [e.Braided] [e.Additive]
    [e.Linear ℂ] [e.Full] [e.Faithful]
    {Q : Type 1} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion ℂ Q] (e' : (SuperVec ℂ).1 ⥤ Q) [e'.Braided] [e'.Additive]
    [e'.Linear ℂ] [e'.Full] [e'.Faithful]
    (T : Fib complexDatum × (SuperVec ℂ).1 ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (T' : FGModuleCat.{0} ℂ × (SuperVec ℂ).1 ⥤ Q) [T'.Monoidal] (hT' : IsDeligneProduct ℂ T')
    (h : e.essImage = mugerCenter P) (h' : e'.essImage = mugerCenter Q) :
    superWittClass ℂ e h ≠ superWittClass ℂ e' h' := by
  intro heq
  have : IsFusion ℂ (Fib complexDatum) := Fib.isFusion complexDatum
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  have hS : IsFusion ℂ (SuperVec ℂ).1 := VecG.isFusion
  obtain ⟨φ, hφ⟩ := exists_hom_superWittGroup_halfDim ℂ
  have h1 : (QuotientGroup.mk (halfDimUnit ℂ P) : ℝˣ ⧸ totallyPositiveSquareUnits ℝ) =
      QuotientGroup.mk (halfDimUnit ℂ Q) :=
    (hφ _).symm.trans ((congrArg φ heq).trans (hφ _))
  rw [QuotientGroup.eq, mem_totallyPositiveSquareUnits] at h1
  obtain ⟨a, b, ha, hb, hab⟩ := h1
  have hs : FPdimCat ℂ (SuperVec ℂ).1 ≠ 0 :=
    (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ _)).ne'
  rw [halfDimUnit, halfDimUnit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
    Units.val_mk0, hT.FPdimCat_eq_mul, hT'.FPdimCat_eq_mul, FrobeniusPerron.FPdimCat_fgModuleCat,
    FPdimSanity.FPdimCat_fibonacci, one_mul] at hab
  have hg : Real.goldenRatio + 2 ≠ 0 := by positivity
  refine MinpolyRoots.mul_sq_ne_sq_of_quadratic (x := Real.goldenRatio + 2) ?_ hb ha ?_
  · linear_combination Real.goldenRatio_sq
  · have hq : ∀ g s : ℝ, g ≠ 0 → s ≠ 0 → (g * s / 2)⁻¹ * (s / 2) = g⁻¹ := fun g s hg hs => by
      field_simp
    rw [hq _ _ hg hs] at hab
    rw [← hab, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]

/-- Value. `sVec` lies over itself, so its class, the neutral element, exists. -/
theorem exists_superWittClass_superVec :
    haveI : IsFusion ℂ (SuperVec ℂ).1 := SuperVecSanity.isFusion ℂ
    ∃ h : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1,
      superWittClass ℂ (𝟭 (SuperVec ℂ).1) h = 1 := by
  have : IsFusion ℂ (SuperVec ℂ).1 := SuperVecSanity.isFusion ℂ
  have h : (𝟭 (SuperVec ℂ).1).essImage = mugerCenter (SuperVec ℂ).1 := by
    rw [SuperVecSanity.mugerCenter_eq_top]
    exact top_unique fun X _ => ⟨X, ⟨Iso.refl _⟩⟩
  exact ⟨h, superWittClass_superVec h⟩

/-- Value. `Fib ⊠ sVec` and `Vec ⊠ sVec` exist and their classes differ: the super Witt group is
not trivial. -/
theorem exists_cls_fib_ne :
    ∃ D E : SuperBraidedFusionCat.{0, 0} ℂ, IsSuperization ℂ (Fib complexDatum) D.emb ∧
      IsSuperization ℂ (FGModuleCat.{0} ℂ) E.emb ∧ cls D ≠ cls E := by
  have : IsFusion ℂ (Fib complexDatum) := Fib.isFusion complexDatum
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  obtain ⟨D, hD⟩ := exists_isSuperization (k := ℂ) (C := Fib complexDatum) Fib.hasTrivialMugerCenter
  obtain ⟨E, hE⟩ := exists_isSuperization (k := ℂ) (C := FGModuleCat.{0} ℂ)
    (fun V _ =>
      ⟨_, fgModuleCatBasisBicone V, ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl _⟩⟩)
  refine ⟨D, E, hD, hE, ?_⟩
  obtain ⟨T, _, hT, -, -⟩ := hD
  obtain ⟨T', _, hT', -, -⟩ := hE
  exact superWittClass_fib_ne D.emb E.emb T hT T' hT'
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D)
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter E)

end Dimension

/-- Value. Some class is not its own inverse: that of the superization of the lines of `ℤ/3` with
`q(x) = ζ ^ (x²)`.  So the sign of the class matters. -/
theorem exists_superWittClass_ne_inv :
    ∃ (D : SuperBraidedFusionCat.{0, 0} ℂ) (h : D.emb.essImage = mugerCenter D.Obj),
      superWittClass ℂ D.emb h ≠ (superWittClass ℂ D.emb h)⁻¹ := by
  obtain ⟨C, P, P', hP, hP', hne⟩ := SuperWittSanity.exists_not_isSuperWittEquivalent_reverse
  obtain ⟨S, hS⟩ := exists_hom_superWitt ℂ
  refine ⟨P, SuperBraidedFusionCat.essImage_emb_eq_mugerCenter P, fun h => hne ?_⟩
  refine (cls_eq_iff P P').1 ((h : cls P = (cls P)⁻¹).trans ?_)
  show (PresentedGroup.of P : SuperWittGroup.{0, 0} ℂ)⁻¹ = PresentedGroup.of P'
  rw [← hS C P hP, ← map_inv, ← WittGroup.mk_reverse, hS _ _ hP']

attribute [local instance] SuperTensorProductSanity.toricEmbedding_braided

/-- Non-example. The toric code, with super vector spaces embedded along the diagonal, is the
superization of no non-degenerate braided fusion category: its fermion is not transparent. -/
theorem not_isSuperization_toric (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] (hC : HasTrivialMugerCenter C) :
    ¬ IsSuperization ℂ C SuperTensorProductSanity.toricEmbedding := by
  intro h
  have : IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ))) :=
    VecG.isFusion
  have h0 : mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ)))
      (SuperTensorProductSanity.toricEmbedding.obj (SuperVec.fermionLine ℂ)) :=
    essImage_of_isSuperization hC h ▸ Functor.obj_mem_essImage _ _
  have h1 := (VecG.mugerCenter_iff _).1 h0 PUnit.unit
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  rw [VecG.toricCocycle_pairing, VecG.zsign_eq_one_iff ℂ two_ne_zero] at h1
  exact absurd h1 (by decide)

end Values

end SuperWittGroupSanity

end TensorCat
