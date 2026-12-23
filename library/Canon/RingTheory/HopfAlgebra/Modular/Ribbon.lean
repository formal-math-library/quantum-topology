import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.RingTheory.HopfAlgebra.Modular
import Canon.RingTheory.HopfAlgebra.Representation.Braided
import Canon.RingTheory.HopfAlgebra.Representation.Rigid

/-!
# Modular Hopf algebras

A ribbon structure `(R, v, g)` on a Hopf algebra `U` makes the representations of `U` a ribbon
category, and so gives invariants of ribbon tangles that are coloured by representations. A modular
Hopf algebra is a ribbon Hopf algebra with a finite set of labels, subject to Walker's axioms
(8.7)–(8.11), the last of which is about these invariants.

## Main definitions

* `HopfAlgebra.ModularHopfAlgebra`: modular Hopf algebras.
* `HopfAlgebra.ModularHopfAlgebra.modularTangleFunctor`: the good part of the tangle functor.
-/

universe u v w₁ w₃

open CategoryTheory MonoidalCategory Limits Coalgebra
open scoped TensorProduct

noncomputable section

namespace HopfAlgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

open Algebra.TensorProduct (includeLeft includeRight) in
/-- The `R`-matrix and the ribbon element of a ribbon structure satisfy the laws of
`HopfAlgebra.IsRibbon`. -/
theorem RibbonStructure.toIsRibbon (S : RibbonStructure k U) : IsRibbon S.rMatrix S.ribbon :=
  .of_antipode_eq
    { isUnit := S.isUnit_rMatrix
      comul_op := S.comul_comm
      comul_left := S.comul_map_left
      comul_right := by
        have hA (t : U ⊗[k] U) : (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := U)
            (C := U) (D := U)).symm (Algebra.TensorProduct.map (AlgHom.id k U)
              (includeRight : U →ₐ[k] U ⊗[k] U) t) =
                Algebra.TensorProduct.map (includeLeft (S := k)) (AlgHom.id k U) t ∧
            (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := U) (C := U)
              (D := U)).symm (Algebra.TensorProduct.map (AlgHom.id k U)
                (includeLeft : U →ₐ[k] U ⊗[k] U) t) = includeLeft (S := k) t := by
          induction t using TensorProduct.induction_on with
          | zero => simp only [map_zero, and_self]
          | tmul a b => exact ⟨rfl, rfl⟩
          | add s t hs ht => simp only [map_add, hs.1, hs.2, ht.1, ht.2, and_self]
        rw [S.comul_map_right, map_mul, (hA _).1, (hA _).2] }
    S.ribbon.isUnit S.ribbon_mul_comm S.comul_ribbon S.antipode_ribbon

namespace FDRep

/-- The product `X × Y` of two representations with its projections and inclusions. -/
def prodBicone (X Y : FDRep k U) : Limits.BinaryBicone X Y where
  pt := X.prod Y
  fst := ⟨LinearMap.fst k X Y, fun _ => LinearMap.ext fun _ => rfl⟩
  snd := ⟨LinearMap.snd k X Y, fun _ => LinearMap.ext fun _ => rfl⟩
  inl := ⟨LinearMap.inl k X Y, fun a => LinearMap.ext fun _ =>
    Prod.ext rfl (map_zero (Y.ρ a)).symm⟩
  inr := ⟨LinearMap.inr k X Y, fun a => LinearMap.ext fun _ =>
    Prod.ext (map_zero (X.ρ a)).symm rfl⟩
  inl_fst := Hom.ext (LinearMap.ext fun _ => rfl)
  inl_snd := Hom.ext (LinearMap.ext fun _ => rfl)
  inr_fst := Hom.ext (LinearMap.ext fun _ => rfl)
  inr_snd := Hom.ext (LinearMap.ext fun _ => rfl)

/-- The product `X × Y` is the direct sum of `X` and `Y`. -/
def prodBiconeIsBilimit (X Y : FDRep k U) : (prodBicone X Y).IsBilimit :=
  Limits.isBinaryBilimitOfTotal _ (Hom.ext (LinearMap.ext fun x =>
    Prod.ext (add_zero x.1) (zero_add x.2)))

/-- Representations have direct sums. -/
theorem hasBinaryBiproducts : Limits.HasBinaryBiproducts (FDRep k U) :=
  ⟨fun X Y => Limits.HasBinaryBiproduct.mk ⟨prodBicone X Y, prodBiconeIsBilimit X Y⟩⟩

end FDRep

namespace BalancedFDRep

variable {R : U ⊗[k] U} {v : U} (h : IsRibbon R v)

/-- The duals of representations, taken through the antipode. -/
@[instance_reducible]
noncomputable def rightRigidOfDual : RightRigidCategory (BalancedFDRep h) :=
  inferInstanceAs (RightRigidCategory (FDRep k U))

attribute [local instance] rightRigidOfDual

/-- The ribbon category of the representations: its braiding is given by `R` and its twist by the
ribbon element. -/
@[instance_reducible]
noncomputable def ribbonOfTranspose : RibbonCategory (BalancedFDRep h) where
  toBalancedCategory := inferInstance
  twist_rightDual X := FDRep.Hom.ext <| by
    have hS : antipode k (↑h.isUnit.unit⁻¹ : U) = ↑h.isUnit.unit⁻¹ := by
      have h1 : antipode k (↑h.isUnit.unit⁻¹ : U) * antipode k v = 1 := by
        rw [← antipode_mul_antidistrib, h.isUnit.mul_val_inv, antipode_one]
      rw [h.antipode_eq] at h1
      calc antipode k (↑h.isUnit.unit⁻¹ : U)
          = antipode k (↑h.isUnit.unit⁻¹ : U) * (v * ↑h.isUnit.unit⁻¹) := by
            rw [h.isUnit.mul_val_inv, mul_one]
        _ = ↑h.isUnit.unit⁻¹ := by rw [← mul_assoc, h1, one_mul]
    have hm (Y : FDRep k U) (f : Y ⟶ Y) : (fᘁ).toLinearMap = f.toLinearMap.dualMap := by
      refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
      exact LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap
        (rightAdjointMate_comp_evaluation f)) (φ ⊗ₜ[k] y)
    let Y : FDRep k U := X
    exact (congrArg (fun a => (Y.ρ a).dualMap) hS).trans (hm Y (BalancedCategory.twist X).hom).symm

/-- Representations have direct sums. -/
theorem hasBinaryBiproducts : Limits.HasBinaryBiproducts (BalancedFDRep h) :=
  FDRep.hasBinaryBiproducts (k := k) (U := U)

end BalancedFDRep

attribute [local instance] FDRep.hasBinaryBiproducts BalancedFDRep.rightRigidOfDual
  BalancedFDRep.ribbonOfTranspose BalancedFDRep.hasBinaryBiproducts

variable {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]

/-- The *tangle functors of a ribbon Hopf algebra* `U`: the functors `[·] : Tang → Rep U` of Reshetikhin
and Turaev, for the braiding given by the `R`-matrix of `U`, the twist given by its ribbon element and
the duals taken through the antipode. -/
abbrev RibbonStructure.TangleFunctor (S : RibbonStructure k U)
    (Tang : RibbonTangleCategory (FDRep k U) C) :=
  RibbonTangleFunctor (D := BalancedFDRep S.toIsRibbon) Tang

variable (k U) in
/-- A *modular Hopf algebra*: a ribbon Hopf algebra `U` and a label set `L`, a finite set of
irreducible representations with an involution, subject to the axioms (8.7)–(8.11): the duality
isomorphisms `w_a`, the good/bad decomposition of `R(L)`, the two conditions of nondegeneracy, and
the separation of distinct labels by the tangle invariants of `U`. The invariants are those of the
`R`-matrix and the ribbon element of `U` (`RibbonStructure.TangleFunctor`).
See more: walker-1991-tqft-notes, §8, unnumbered Definition (p. 76).
Catalogue: qt-def-modular-hopf-algebra. -/
structure ModularHopfAlgebra (Tang : RibbonTangleCategory (FDRep k U) C) where
  /-- The ribbon structure of `U`. -/
  ribbonStructure : RibbonStructure k U
  /-- The label set `L`. -/
  labelSet : ModularLabels k U
  /-- Axiom (8.7). -/
  hasDualityIsos : labelSet.HasDualityIsos ribbonStructure.pivotal
  /-- Axiom (8.8). -/
  hasGoodBadDecomposition : HasGoodBadDecomposition ribbonStructure.pivotal labelSet.labels
  /-- Axiom (8.9). -/
  globalDimension_ne_zero : globalDimension ribbonStructure.pivotal labelSet.labels ≠ 0
  /-- Axiom (8.10). -/
  framingSum_ne_zero :
    framingSum ribbonStructure.pivotal ribbonStructure.ribbon labelSet.labels ≠ 0 ∧
    framingSum ribbonStructure.pivotal ↑ribbonStructure.ribbon⁻¹ labelSet.labels ≠ 0
  /-- Axiom (8.11): for each label `a ≠ 1` there are tangles `t`, `t'` with a closed ribbon
  labelled `a`, isotopic once that ribbon is deleted, and `[t] ≠ [t']` for the tangle functor `[·]`
  of `U`. -/
  separatesLabels : ∀ a ∈ labelSet.labels, a ≠ FDRep.trivial k →
    ∃ (T T' T₀ T₀' : RibbonTangle (FDRep k U)) (j : Fin T.annuli) (j' : Fin T'.annuli)
      (hx : T'.source = T.source) (hy : T'.target = T.target),
      T.label (.inr j) = a ∧ T'.label (.inr j') = a ∧ T.IsDeletion j T₀ ∧
      T'.IsDeletion j' T₀' ∧ T₀.Isotopic T₀' ∧
      ∃ F : ribbonStructure.TangleFunctor Tang, F.toFunctor.map (Tang.toHom T) ≠
        eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) hx.symm) ≫
          F.toFunctor.map (Tang.toHom T') ≫ eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) hy)

namespace ModularHopfAlgebra

variable {Tang : RibbonTangleCategory (FDRep k U) C} (M : ModularHopfAlgebra k U Tang)

/-- The *modular tangle functor* `[·]_G` of a tangle functor `[·]` of `U`: `x ↦ [x]_G`, `t ↦ [t]_G`,
the (8.8) good summands relative to `R(L)` (`FDRep.goodSummand`: the trace good part modulo `K_x`),
a functor by (8.12).
See more: walker-1991-tqft-notes, §8, unnumbered (p. 78).
Catalogue: qt-def-modular-tangle-functor. -/
def modularTangleFunctor (F : M.ribbonStructure.TangleFunctor Tang) : C ⥤ FDRep k U where
  obj X := FDRep.goodSummand M.ribbonStructure.pivotal
    (RepresentationSemiring.closure M.labelSet.labels) (F.toFunctor.obj X)
  map f := FDRep.goodSummandMap _ _ (F.toFunctor.map f)
  map_id X := by
    rw [CategoryTheory.Functor.map_id]
    exact FDRep.Hom.ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
  map_comp f h := by
    rw [CategoryTheory.Functor.map_comp]
    exact FDRep.Hom.ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- `X ∈ kˣ` is a *normalisation constant*: `X² = Σ_{a ∈ L} (dimq a)²` (`X` is a chosen root).
See more: walker-1991-tqft-notes, §8, unnumbered (p. 78).
Catalogue: qt-def-normalization-constant-x-and-the-function-s-a. -/
def IsNormalization (X : kˣ) : Prop :=
  (X : k) ^ 2 = globalDimension M.ribbonStructure.pivotal M.labelSet.labels

/-- `s(a) = dimq a / X`.
See more: walker-1991-tqft-notes, §8, unnumbered (p. 78).
Catalogue: qt-def-normalization-constant-x-and-the-function-s-a. -/
def normalizedDimension (X : kˣ) (a : FDRep k U) : k :=
  FDRep.quantumTrace M.ribbonStructure.pivotal (𝟙 a) / X

end ModularHopfAlgebra

end HopfAlgebra
