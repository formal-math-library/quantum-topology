/-
The modular object of a modular category with a square root of its dimension.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Assembly
import Canon.Lemmas.DelignePseudomonoid.BraidedEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit

/-!
# The modular object of a modular category and a root

Let `C` be a modular category with twist `θ` and `D ^ 2` its dimension.  As an object of
`LinCat^ss_k` it carries cells, adjoints and traces which make a modular object with both
hexagons; the trace of the category is the ribbon trace divided by `D`, and the bubble with the
twist on one side is the scalar `p⁺ / D` on the whole category.

## Main results

* `SignatureTheory.bubbleSum_twist_one`: the weights of the bubble with one twist.
* `SignatureTheory.linCatObject`: a modular category as an object of `LinCat^ss_k`.
* `SignatureTheory.exists_modelData`: the data.
-/

universe w v u u₂

open CategoryTheory Bicategory MonoidalCategory Module TensorCat
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory

section Weights

open RibbonWeights FactorScalars

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsAlgClosed k]
  [IsMultifusion k C] [Fintype (TensorCat.SimpleClass C)] [Fintype (UnitFactor C)]
  {θ : 𝟭 C ≅ 𝟭 C} (ν : UnitFactor C → k)

/-- The bubble with the twist on one side is the Gauss sum of the factor divided by `ν`, times
the weight, at every simple object. -/
theorem bubbleSum_twist_one (hθ : TensorCat.IsRibbon θ) (l : TensorCat.SimpleClass C) :
    bubbleSum k θ ν (fun i => twistScalar k θ i.out) (fun _ => 1) l =
      (factorOf k l).gaussSum k θ 1 / ν (factorOf k l) * weight k θ ν l.out := by
  rw [bubbleSum_eq, weight_out, (gaussSum_eq k θ _).1]
  set s := factorOf k l
  simp only [mul_one]
  have h : ∀ i : TensorCat.SimpleClass C,
      ∑ j : TensorCat.SimpleClass C, dimAt k θ s i.out * dimAt k θ s j.out *
          twistScalar k θ i.out * (finrank k (i.out ⊗ j.out ⟶ l.out) : k) =
        twistScalar k θ i.out * dimAt k θ s i.out * (dimAt k θ s l.out * dimAt k θ s i.out) := by
    intro i
    rw [← sum_dimAt_mul_finrank k θ s hθ l i.out, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finrank_hom_comm_multifusion k (i.out ⊗ j.out) l.out, finrank_hom_tensor_comm k]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Weights

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A fusion category is finite semisimple with finite-dimensional spaces of morphisms. -/
theorem homFinite_and_isFiniteSemisimpleCategory [IsFusion k C] :
    Linear.HomFinite k C ∧ IsFiniteSemisimpleCategory C k := by
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k C
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact ⟨⟨hfin⟩, isFiniteSemisimpleCategory_of_family hfin TensorCat.SimpleClass.homOrthogonal_out
    TensorCat.SimpleClass.id_out_ne_zero
    (fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f)
    fun X => nonempty_decomposition_out k (C := C) X⟩

variable (k C) in
/-- A fusion category as an object of `LinCat^ss_k`. -/
abbrev linCatObject [IsFusion k C] : FinSemisimpleLinCat.{w, v, u} k where
  carrier := C
  homFinite := homFinite_and_isFiniteSemisimpleCategory.1
  finiteSemisimple := homFinite_and_isFiniteSemisimpleCategory.2

/-- **The data of a modular category and a square root of its dimension.** -/
theorem exists_modelData (hC : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = premodularDim k θ) (V : DeligneSymMonBicat.{w, v, u} k) :
    haveI := hC.1.1
    ∃ (K : V.BraidedCells (linCatObject k C))
      (Δ : linCatObject k C ⟶ V.monoidal.tensorObj (linCatObject k C) (linCatObject k C))
      (cap : linCatObject k C ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace k C)
      (t₂ : LinearTrace k (V.monoidal.tensorObj (linCatObject k C) (linCatObject k C)).carrier)
      (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier),
      D ≠ 0 ∧
      (∀ (x : C) (f : x ⟶ x), ribbonTrace θ f = (D * tA.tr x f) • 𝟙 (𝟙_ C)) ∧
      (∀ {x y : C} (f : x ⟶ x) (g : y ⟶ y),
        t₂.tr (V.box.pure (C := linCatObject k C) (D := linCatObject k C) x y)
            (V.box.pureHom f g) = tA.tr x f * tA.tr y g) ∧
      (∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a) ∧
      (data K θ adjm adje tA t₂ t₁).IsModular ∧
      BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c ∧
      (data K θ adjm adje tA t₂ t₁).bubble (twistCell θ).hom (𝟙 _) =
        (TensorCat.gaussSum k θ 1 / D) • 𝟙 (𝟙 (linCatObject k C)) ∧
      ∃ φ : braidedPresentation.{u₂}.Model V.toSymMonBicat,
        φ.braidedData = data K θ adjm adje tA t₂ t₁ := by
  classical
  have := hC.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨hfin, -⟩ := hC.2
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have : Unique (UnitFactor C) := UnitFactor.uniqueOfSimpleUnit
  have hθ : TensorCat.IsRibbon θ := hC.1.2
  have hmm : IsMultimodular k θ := TensorCat.IsModular.isMultimodular k hC
  have hs : ∀ s : UnitFactor C, ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate :=
    fun s => (hmm.2.2 s).2
  have hν : ∀ s : UnitFactor C, (fun _ => D) s ^ 2 = FactorScalars.globalDim k θ s := fun s => by
    rw [← FactorScalars.gauss_mul_gauss k θ s hθ (hs s), UnitFactor.gaussSum_eq_gaussSum k hC.1,
      UnitFactor.gaussSum_eq_gaussSum k hC.1, hC.gaussSum_mul_gaussSum k]
    exact hD
  have hD0 : D ≠ 0 :=
    RibbonWeights.normaliser_ne_zero k θ (fun _ => D) hθ hs hν (UnitFactor.unit C)
  let A := linCatObject k C
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨Δ, ⟨adjm⟩⟩ := exists_rightAdjoint K.m
  obtain ⟨cap, ⟨adje⟩⟩ := exists_rightAdjoint K.e
  obtain ⟨tA, htA⟩ := RibbonWeights.exists_trace (k := k) (C := C) θ (fun _ => D) hθ hs hν
  obtain ⟨t₂, ht₂⟩ := LinearTrace.exists_product V.box (C := A) (D := A) tA tA
  obtain ⟨t₁, ht₁⟩ := LinearTrace.exists_unit V
  have hbal : ∀ x y : A, NatTrans.app (twistCell θ).hom (MonoidalCategoryStruct.tensorObj x y) =
      (β_ x y).hom ≫ (β_ y x).hom ≫ MonoidalCategoryStruct.tensorHom
        (NatTrans.app (twistCell θ).hom x) (NatTrans.app (twistCell θ).hom y) :=
    fun x y => hθ.1 x y
  have hmod : (data K θ adjm adje tA t₂ t₁).IsModular :=
    ⟨isRibbon_of_laws K.pentagonLaw K.triangleLaw K.hexagonLaw K.hexagonLaw'
      (K.balanceLaw (twistCell θ) hbal) (K.twistUnitLaw (twistCell θ) hbal)
      (rigidityLaw K θ adjm adje tA t₂ t₁ hθ.1
        (RibbonWeights.normalisedScalar k fun _ => D) htA ht₂)
      (ribbonLaw K θ adjm adje tA t₂ t₁ hθ)
      (biadjointLaw K θ adjm adje tA t₂ t₁)
      (pivotalityLaw K adjm adje tA t₂ t₁ hθ hs _ hν htA ht₂ ht₁),
      modularityLaw K adjm adje tA t₂ t₁ hθ hs _ hν htA ht₂ ht₁⟩
  refine ⟨K, Δ, cap, adjm, adje, tA, t₂, t₁, hD0, fun x f => ?_, ht₂, ht₁, hmod, K.hexagonLaw',
    ?_, ⟨modularModelOfData _ hmod, ?_⟩⟩
  · rw [htA, RibbonWeights.normalisedScalar, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique,
      mul_inv_cancel_left₀ hD0, UnitFactor.scalar_eq_endScalar]
    exact (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (𝟙_ C))
      (ribbonTrace θ f)).symm
  · have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
      obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
      exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
    let c := bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))
    refine hgen.natTrans_ext (F := 𝟭 A.carrier) (F' := 𝟭 A.carrier) fun i => ?_
    change (NatTrans.app c i.out : i.out ⟶ i.out) = (TensorCat.gaussSum k θ 1 / D) • 𝟙 i.out
    have h1 : cellScalar (A := A) (𝟙 (𝟙 A)) = fun _ : TensorCat.SimpleClass A.carrier => (1 : k) :=
      funext fun j => endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero j)
    rw [app_out c]
    congr 1
    refine mul_right_cancel₀
      (RibbonWeights.weight_out_ne_zero k θ (fun _ => D) hθ hs hν i) ?_
    rw [← tr_app_out tA _ htA, tr_bubble_out K adjm tA t₂ hθ hs _ hν htA ht₂,
      (cellScalar_twistCell (A := A) θ).1, h1]
    exact (bubbleSum_twist_one k _ hθ i).trans (by rw [UnitFactor.gaussSum_eq_gaussSum k hC.1])
  · rfl

end BordismPresentation.SignatureTheory
