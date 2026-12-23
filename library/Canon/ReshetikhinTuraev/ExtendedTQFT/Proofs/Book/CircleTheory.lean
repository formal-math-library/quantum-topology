/-
The closed values of the theory of a modular category through open books.
-/
import Canon.Lemmas.Bordism.SignatureTwoHomSum
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Manifold.Orientation.ModelChange
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.ClosedSurgery
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Forwarded
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Presented
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Shift
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.TheoryValue
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.BookWeight
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryInvariant
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.CircleHomomorphism

/-!
# The theory of a modular category with the invariants as closed values

For a modular category with a root of its dimension, a componentwise-signature bordism bicategory
has a homomorphism with the category on every circle whose values on connected closed manifolds
of weight zero are the invariants, for the reversed orientation.  Every such manifold is the result
of surgery on a framed pure braid and so an open book whose page is a sphere with holes.  The open
book is made of the cells of the circle, so the homomorphism has on it the value that the category
gives, the sum over the colourings of the braid.

## Main results

* `PlanarBook.exists_isClosedValue_circle`.
-/

universe v u

open CategoryTheory Bicategory FinSemisimpleLinCat TensorCat BordismB
open BordismPresentation BordismPresentation.Signature BordismPresentation.SignatureTheory
open ReshetikhinTuraev ReshetikhinTuraev.ExtendedTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}

/-- A compact oriented 3-manifold without boundary, over any model, is diffeomorphic to one over
Euclidean space. -/
theorem exists_closedOrientedManifold {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (hE : Module.finrank ℝ E = 3) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) :
    ∃ X : ClosedOrientedManifold 3, o.Diffeomorphic X.orientation := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  let ψ := (Manifold.interiorModel I).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ∀ k : WithTop ℕ∞, ContMDiffOn I (𝓡 3) k ψ ψ.source := fun k =>
    Manifold.contMDiffOn_of_model_eq ψ.continuousOn L.contDiff.contDiffOn (Set.subset_univ _)
      fun _ _ => rfl
  have hψ' : ∀ k : WithTop ℕ∞, ContMDiffOn (𝓡 3) I k ψ.symm ψ.target := fun k =>
    Manifold.contMDiffOn_of_model_eq ψ.continuousOn_symm L.symm.contDiff.contDiffOn
      (Set.subset_univ _) fun x hx => I.right_inv (interior_subset hx.2)
  have h : ∀ x : M, chartAt H x x ∈ ψ.source := fun x =>
    ⟨Manifold.chartAt_mem_source_interiorModel I M x, Set.mem_univ _⟩
  have := Manifold.ModelChange.isManifold I (𝓡 3) (hψ ∞) (hψ' ∞) M h
  exact ⟨{ carrier := Manifold.ModelChange ψ M h
           orientation := Manifold.ModelChange.orientation (hψ 1) (hψ' 1) o },
    Manifold.ModelChange.diffeomorph I (𝓡 3) (hψ ∞) (hψ' ∞) M h,
    Manifold.ModelChange.preserves_equiv (hψ 1) (hψ' 1) o⟩

/-- The bordism of a closed 2-cell has no boundary. -/
theorem boundarylessManifold_bordism
    (x : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))) :
    BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.bordism.carrier := by
  have : IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier := by
    rw [B.cells.obj_monoidal.2]
    exact inferInstanceAs (IsEmpty Empty)
  obtain ⟨c, -⟩ := B.cells.hom_id B.toSymMonBicat.monoidal.tensorUnit.unit
  have : IsEmpty (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bordism.carrier :=
    ⟨fun p => isEmptyElim (c.symm p).2⟩
  exact TwoBordism.boundarylessManifold_of_isEmpty x.bordism

/-- For a square root `d` of the dimension of a modular category `p⁺ / d = d / p⁻`, and this is not
zero. -/
theorem gaussSum_div_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : ℂ}
    [Fintype (TensorCat.SimpleClass C)] (hC : TensorCat.IsModular ℂ θ)
    (hd : d ^ 2 = premodularDim ℂ θ) :
    gaussSum ℂ θ 1 / d =
        d / braidClosureValue.gaussSumInv ℂ θ (fun a : TensorCat.SimpleClass C => a.out) ∧
      gaussSum ℂ θ 1 / d ≠ 0 := by
  have := hC.1.1
  have h := ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hC.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).1 hC).1
  have hp := hC.gaussSum_mul_gaussSum ℂ
  have hi : braidClosureValue.gaussSumInv ℂ θ (fun a : TensorCat.SimpleClass C => a.out) =
      gaussSum ℂ θ (-1) := by
    rw [hC.1.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype, braidClosureValue.gaussSumInv]
    simp
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h (by rw [← hd]; simp)
  have h1 : gaussSum ℂ θ 1 ≠ 0 := fun h0 => h (by rw [← hp, h0, zero_mul])
  have h2 : gaussSum ℂ θ (-1) ≠ 0 := fun h0 => h (by rw [← hp, h0, mul_zero])
  rw [hi]
  exact ⟨by rw [div_eq_div_iff hd0 h2, hp, ← hd, sq], div_ne_zero h1 hd0⟩

/-- The value on a closed 2-cell of weight zero with the powers of `d` collected. -/
theorem scalar_eq {g d S : ℂ} (hd : d ≠ 0) (σ m : ℤ) :
    (d / g) ^ (-σ) * (d ^ (-m - 1) * S) = g ^ σ * d ^ (-σ - m - 1) * S := by
  rw [← inv_zpow', inv_div, div_zpow, div_eq_mul_inv, ← zpow_neg, mul_assoc, mul_assoc,
    ← mul_assoc (d ^ (-σ)), ← zpow_add₀ hd]
  congr 3
  ring

/-- **The theory of a modular category**: a homomorphism with the category on every circle and
the invariants, for the reversed orientation, as its values on closed manifolds. -/
theorem exists_isClosedValue_circle {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : ℂ}
    (hC : TensorCat.IsModular ℂ θ) (hd : d ^ 2 = premodularDim ℂ θ)
    (V : DeligneSymMonBicat.{0, v, u} ℂ) :
    ∃ Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat,
      (∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P C θ) ∧
      ∀ (η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
            𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
          (x : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
            (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))),
          Quot.mk _ x = B.hom₂ η → (B.hom₂ η).HasZeroSignature →
          ConnectedSpace x.bordism.carrier →
          ∃ z : ℂ,
            ReshetikhinTuraev.IsInvariant ℂ θ d x.bordism.carrier (-x.bordism.orientation) z ∧
            FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_circlePseudomonoid B
  obtain ⟨D, hext, hD, hG, I, hI, hx, em, ec, eu, ee, hF, hcmp⟩ := exists_isModular_data hP₀
  have hfus := hC.1.1
  obtain ⟨K, cop, cap, adjm, adje, tA, t₂, t₁, φ, Z, hd0, htA, ht₂, ht₁, -, -, hbub, hφ, hZ,
    hball⟩ := exists_circleHomomorphism hG hF hI hcmp hD hext hP₀ hC hd V
  refine ⟨Z, hball, fun η x hη h0 hcon => ?_⟩
  have hfin := hC.2.1
  let := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have := boundarylessManifold_bordism x
  obtain ⟨X, Φ, hΦ⟩ := exists_closedOrientedManifold (by simp) (-x.bordism.orientation)
  have : ConnectedSpace X.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨n, b, hb⟩ := exists_isSurgery X
  have hbx : b.IsSurgery x.bordism.carrier (-x.bordism.orientation) :=
    hb.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩
  obtain ⟨W, ⟨Ψ, hΨ⟩, hcls⟩ := exists_bordismClass_eq hF hη
  have hbW : b.IsSurgery W.carrier (-W.orientation) :=
    hbx.of_diffeomorphic ⟨Ψ, Manifold.Orientation.preserves_neg_neg_iff.2 hΨ⟩
  have hclass := hcls (closedPara b)
    ((dataValue_closedPara b).trans (closed_lift_cell_eq_mk hI b W hbW))
  rw [dataValue_closedPara] at hclass
  obtain ⟨y, hy, hyw⟩ := exists_weight_closed hG hF hI hcmp b
  obtain ⟨hr, hr0⟩ := gaussSum_div_eq hC hd
  have hK := Classification.carriesTo_freeCoordinates _ (modularModelOfData D hD)
  have hH := Classification.carriesTo_freeCoordinates _ φ
  have hv := isClosedValue_closed_lift (A := linCatObject ℂ C) K θ adjm adje tA t₂ t₁ Z hK hH hZ hφ
    hC.1 hd0 htA ht₂ ht₁ b
  obtain ⟨ξ, hξ, hξZ⟩ := exists_anomalyAut_value Z hK hH hZ (r := gaussSum ℂ θ 1 / d)
    (by rw [hφ]; exact hbub)
  obtain ⟨ζ, hζ⟩ := Quot.exists_rep (B.hom₂ ξ.hom)
  have hζw : ζ.weight ⊤ = -1 := ζ.weight_eq (D := ⊤) isClosed_univ (fun _ => Iff.rfl)
    (hG.isSignature_bubble_twist (fun _ _ => weightsDetermine _ _) (hasGoodStructureCells B) hF hI
      hcmp (hζ.trans (congrArg B.hom₂ hξ)))
  have hξc : (B.hom₂ ξ.hom).bordismClass = (B.hom₂ (𝟙 (𝟙 D.obj))).bordismClass :=
    (congrArg (fun c => (B.hom₂ c).bordismClass) hξ).trans (bordismClass_bubble_twist hF hI)
  have hc := close_eq D (traceCell D (lift D (b.cell D)).hom)
  have key := isClosedValue_of_bordismClass_eq Z hr0 ξ hξc hξZ hζ hζw _ _ h0 hη
    (hy.trans (congrArg B.hom₂ hc)) (hclass.trans (congrArg (fun c => (B.hom₂ c).bordismClass) hc))
    (hc.subst (motive := fun c => IsClosedValue (linearValues Z) c _) hv)
  rw [hr, hyw, scalar_eq hd0] at key
  exact ⟨_, hbx.isInvariant hC hd, key⟩

end FurtherProofs.PlanarBook

end
