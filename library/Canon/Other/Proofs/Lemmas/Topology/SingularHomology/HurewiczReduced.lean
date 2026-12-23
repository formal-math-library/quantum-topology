import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# The Hurewicz isomorphism to reduced homology

For a path-connected space the abelianised fundamental group at a point is the first reduced
homology, naturally and independently of the base point.
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Hurewicz map, with values in the first reduced homology. -/
def toReducedHomology (x : X) : AbelianizedFundamentalGroup X x →+ ReducedHomology X (0 + 1) :=
  (reducedHomologyEquiv X 0).symm.toAddMonoidHom.comp
    (Hurewicz.toHomology x).hom.toAddMonoidHom

/-- On a path-connected space the Hurewicz map to reduced homology is bijective. -/
theorem bijective_toReducedHomology [PathConnectedSpace X] (x : X) :
    Function.Bijective (toReducedHomology x) :=
  (reducedHomologyEquiv X 0).symm.bijective.comp
    (Hurewicz.hurewiczIso x).toLinearEquiv.bijective

/-- The Hurewicz map to reduced homology commutes with continuous maps. -/
theorem reducedMap_toReducedHomology (f : C(X, Y)) (x : X) (a : AbelianizedFundamentalGroup X x) :
    reducedMap f (0 + 1) (toReducedHomology x a) =
      toReducedHomology (f x) (AbelianizedFundamentalGroup.map f x a) := by
  refine (reducedHomologyEquiv Y 0).injective ((reducedHomologyEquiv_naturality f _).trans ?_)
  exact ((congrArg (singularHomologyMap 1 f) ((reducedHomologyEquiv X 0).apply_symm_apply _)).trans
    (Hurewicz.toHomology_naturality x f a)).trans
      ((reducedHomologyEquiv Y 0).apply_symm_apply _).symm

/-- The Hurewicz map to reduced homology does not depend on the base point. -/
theorem toReducedHomology_conj {x y : X} (p : Path x y) (a : AbelianizedFundamentalGroup X x) :
    toReducedHomology y (AbelianizedFundamentalGroup.conj p a) = toReducedHomology x a := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul a)
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  refine congrArg (reducedHomologyEquiv X 0).symm ?_
  apply (ModuleCat.mono_iff_injective ((singularChainComplex X).homologyι 1)).1 inferInstance
  rw [AbelianizedFundamentalGroup.conj_homologyClass]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Hurewicz.toHomology_ι y)) _).trans
    (Eq.trans ?_
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Hurewicz.toHomology_ι x)) _).symm)
  show Hurewicz.quotientClass (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
    Hurewicz.quotientClass g
  obtain ⟨q, rfl⟩ : ∃ q : Path x x, FundamentalGroup.fromPath (.mk q) = g :=
    Quotient.inductionOn g fun q => ⟨q, rfl⟩
  show Hurewicz.quotientClass ((Path.Homotopic.Quotient.mk p).symm.trans
      ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk p))) = _
  rw [Hurewicz.quotientClass_trans, Hurewicz.quotientClass_trans, Hurewicz.quotientClass_symm]
  show -_ + (Hurewicz.quotientClass (Path.Homotopic.Quotient.mk q) + _) =
    Hurewicz.quotientClass (Path.Homotopic.Quotient.mk q)
  abel

end Canon
