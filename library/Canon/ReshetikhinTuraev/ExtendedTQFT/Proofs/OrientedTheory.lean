/-
The extended Reshetikhin–Turaev theory of a modular category without anomaly.
-/
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.CircleTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.GenusSpaces

/-!
# The extended theory of a modular category without anomaly

Over an algebraically closed field a modular category whose two Gauss sums are the chosen root of
its dimension has an extended Reshetikhin–Turaev theory on oriented bordisms, and only one up to
equivalence.  The category of the circle determines it: a homomorphism with this category on the
circle has the state spaces on closed surfaces and the surgery invariants on closed 3-manifolds.

## Main results

* `ReshetikhinTuraev.hasSurgeryValues_of_isBalancedCategoryOfImage`: the closed 3-manifolds.
* `ReshetikhinTuraev.isExtendedTheory_iff_hasCircleCategory`: the circle determines the theory.
* `ReshetikhinTuraev.exists_isExtendedTheory`, `ReshetikhinTuraev.IsExtendedTheory.isEquivalentTo`:
  existence and uniqueness.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat
open BordismPresentation BordismPresentation.Classification BordismPresentation.Comparison
open BordismPresentation.SignatureTheory BordismPresentation.ModularObjectOfCategory
open FurtherProofs.PlanarBook
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace ReshetikhinTuraev

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] {θ : 𝟭 A ≅ 𝟭 A}
  {D : k} {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}

omit [IsAlgClosed k] in
/-- A modular category without anomaly has equal Gauss sums. -/
theorem HasTrivialAnomaly.isAnomalyFree (h : HasTrivialAnomaly k θ D) : IsAnomalyFree k θ := by
  have := h.1.1.1
  have := IsFusion.simple_unit k A
  exact (isAnomalyFree_iff_isModular_and_gaussSum_eq k θ).2
    ⟨h.1, (h.2.2 1).trans (h.2.2 (-1)).symm⟩

/-- **The numbers of closed 3-manifolds.**  A homomorphism with the category `A` on a circle gives
a connected closed 3-manifold its surgery invariant. -/
theorem hasSurgeryValues_of_isBalancedCategoryOfImage (h : HasTrivialAnomaly k θ D)
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hZ : V.IsBalancedCategoryOfImage Z P A θ) : HasSurgeryValues θ D Z := by
  classical
  obtain ⟨hA, hD, hs⟩ := h
  have := hA.1.1
  have := hA.2.1
  let := Fintype.ofFinite (TensorCat.SimpleClass A)
  have := IsLocallyFinite.hasFiniteBiproducts k A
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  obtain ⟨φ, hφ, hC⟩ := exists_model_of_homomorphism hI Z
  obtain ⟨K, cop, cap, adjm, adje, tA, t₂, t₁, h0, htA, ht₂, ht₁, hmod, -, hbub, -⟩ :=
    exists_modelData.{0, v, u, 0} hA hD V
  let T := data K θ adjm adje tA t₂ t₁
  have hfree : T.IsAnomalyFree := by
    refine ⟨hmod, ?_⟩
    have hb : T.bubble T.twist.hom (𝟙 _) = 𝟙 _ := by
      refine hbub.trans ?_
      rw [hs 1, div_self h0, one_smul]
      rfl
    rw [ModularObjectData.anomaly, hb]
    simp [bicategoricalComp]
  let ψ := modelOfData.{max u v, max u v, max (u + 1) (v + 1), 0} T hfree
  have hψ : dataOfModel ψ = T := dataOfModel_modelOfData T hfree
  have hd : IsCategoryOfData V (dataOfModel ψ) A θ := by
    rw [hψ]
    exact ⟨hA.1.2.1, CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A).Additive,
      inferInstanceAs ((𝟭 A).Linear k), K.isBraidedEquivalenceOf_refl, fun _ => rfl⟩
  let C : ModularCat.{0, v, u} k :=
    { carrier := A, twist := θ, isMultimodular := hA.isMultimodular }
  have he := (SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := anomalyFreeModularPresentation.{0}.freeQuotient) (M' := V.toSymMonBicat)).trans hφ
    (isEquivalentTo_of_isRibbonEquivalent V φ ψ C C ((hC A θ).1 hZ) hd
      (.refl _ hA.isMultimodular.2.1))
  intro η W hη hW z hz
  have : IsEmpty (cylinder (ClosedOrientedManifold.empty 1)).carrier := isEmpty_cylinder_carrier _
  have := TwoBordism.boundarylessManifold_of_isEmpty W
  obtain ⟨X, Φ, hΦ⟩ := exists_closedOrientedManifold (by simp) (-W.orientation)
  have : ConnectedSpace X.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨n, b, hb⟩ := exists_isSurgery X
  have hbW : b.IsSurgery W.carrier (-W.orientation) :=
    hb.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩
  obtain ⟨x, hx, -⟩ := Export.exists_forall_isInvariant_iff (o := X.orientation) hA hz.1.2 hD
  have hg : braidClosureValue.gaussSumInv k θ (fun a : TensorCat.SimpleClass A => a.out) = D := by
    rw [← hs (-1), hA.1.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype,
      braidClosureValue.gaussSumInv]
    simp
  let r : k := D ^ (-(Fintype.card (Component b.closure) : ℤ) - 1) *
    b.kirbySum k θ fun a : TensorCat.SimpleClass A => a.out
  have hr : z = r := by
    refine ((hx z).1 (hz.map_diffeomorph Φ hΦ finrank_euclideanSpace_fin)).trans
      (((hx _).1 (hb.isInvariant hA hD)).symm.trans ?_)
    rw [hg, ← zpow_add₀ h0]
    congr 2
    ring
  subst hr
  have hW₀ := carriesTo_freeCoordinates anomalyFreeModularPresentation.{0}
    (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
  have hψT : ψ.paragraph (closedPara b) = r • 𝟙 _ :=
    (dataValue_closedPara b).trans (closed_lift_cell (A := linCatObject k A) K adjm adje tA t₂ t₁
      hA.1 h0 htA ht₂ ht₁ b)
  have key := linearValues_map₂_paragraph_eq_smul Z hW₀
    (carriesTo_freeCoordinates anomalyFreeModularPresentation.{0} ψ) he (closedPara b) hψT
  have hη' : (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph (closedPara b) = η :=
    (dataValue_closedPara b).trans ((closed_lift_cell_eq_mk hI b W hbW).trans hη)
  rw [hη'] at key
  exact fun y => congrArg (fun t => NatTrans.app t y) key

/-- **The circle determines the theory.**  For a modular category without anomaly a homomorphism
with this category on the circle is the extended Reshetikhin–Turaev theory: the state spaces and
the surgery invariants follow. -/
theorem isExtendedTheory_iff_hasCircleCategory
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat} :
    IsExtendedTheory A θ D Z ↔ HasTrivialAnomaly k θ D ∧ HasCircleCategory A θ Z := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨h, hc⟩ => ?_⟩
  obtain ⟨P, hP⟩ := hc.1
  have hP' := FurtherNotions.isCirclePseudomonoid_iff.1 hP
  have := h.1.1.1
  have hb := IsLocallyFinite.hasFiniteBiproducts k A
  exact ⟨h, hc, ⟨hb, h.1.2.1, fun f g hf => @nonempty_surfaceImage_equiv_stateSpace k _ _ V Z P hP'
    { carrier := A, twist := θ, isMultimodular := h.1.isMultimodular } h.isAnomalyFree (hc.2 P hP)
    hb h.1.2.1 f g hf⟩, hasSurgeryValues_of_isBalancedCategoryOfImage h hP' (hc.2 P hP)⟩

/-- **Two theories of one category are equivalent.** -/
theorem IsExtendedTheory.isEquivalentTo {D' : k}
    {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (h : IsExtendedTheory A θ D Z) (h' : IsExtendedTheory A θ D' Z') : Z.IsEquivalentTo Z' := by
  obtain ⟨P, hP⟩ := h.2.1.1
  let C : ModularCat.{0, v, u} k :=
    { carrier := A, twist := θ, isMultimodular := h.1.1.isMultimodular }
  exact isEquivalentTo_of_isRibbonEquivalent_image (FurtherNotions.isCirclePseudomonoid_iff.1 hP)
    (C := C) (.refl _ h.1.1.isMultimodular.2.1) (h.2.1.2 P hP) (h'.2.1.2 P hP)

variable (V) in
/-- **Every modular category without anomaly has its theory.** -/
theorem exists_isExtendedTheory (h : HasTrivialAnomaly k θ D) :
    ∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
      IsExtendedTheory A θ D Z := by
  obtain ⟨P, hP⟩ := exists_isCirclePseudomonoid
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  obtain ⟨ψ, hψ⟩ := exists_model_of_modularCat V
    { carrier := A, twist := θ, isMultimodular := h.1.isMultimodular } h.isAnomalyFree
  obtain ⟨Z, hZ⟩ := exists_isBalancedCategoryOfImage_of_faithful hI ψ hψ
    (paragraph_eq_of_isCircleInput hI ψ)
  exact ⟨Z, isExtendedTheory_iff_hasCircleCategory.2
    ⟨h, ⟨_, FurtherNotions.isCirclePseudomonoid_iff.2 hP⟩, fun _ hP' =>
      isBalancedCategoryOfImage_of_isCirclePseudomonoid hP
        (FurtherNotions.isCirclePseudomonoid_iff.1 hP') hZ⟩⟩

end ReshetikhinTuraev

end
