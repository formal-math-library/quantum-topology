import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Lemmas.Published5.FusionModel
import Canon.Lemmas.Published5.ProductStrings
import Canon.Published5.OpenStringBimodule

/-!
# The bimodule of a product of connections

## Main definitions

* `Published5.Connection.prodIso`: the tensor product of the bimodules of two connections is the
  bimodule of their product.
* `Published5.Connection.unitIso`: the standard bimodule is the bimodule of the trivial connection.
-/

open CategoryTheory Filter
open scoped InnerProductSpace Matrix

noncomputable section

namespace Published5.Connection

open PointedGraph PathSystem VonNeumannAlgebra

variable {K L M : PointedGraph} {α : Connection K L} {β : Connection L M}

/-- Open strings as bounded vectors. -/
def bounded (x : L.paths.intertwiners α.paths) : L.standardForm.boundedVectors α.toBimodule :=
  ⟨toCLM x, fun y => (right_comp_toCLM y x).symm⟩

theorem innerN_bounded (x y : L.paths.intertwiners α.paths) :
    StandardForm.innerN (bounded x) (bounded y) = ⟨toCLM (comp (dagger x) y), toCLM_mem _⟩ := by
  refine L.standardForm.rep_injective ((StandardForm.rep_innerN _ _).trans ?_)
  exact adjoint_toCLM_comp_toCLM x y

theorem adjoint_mulOpen_comp (x y : L.paths.intertwiners α.paths) :
    ContinuousLinearMap.adjoint (toCLM (mulOpen β x)) ∘L toCLM (mulOpen β y) =
      β.left (StandardForm.innerN (bounded x) (bounded y)) := by
  rw [adjoint_toCLM_comp_toCLM, comp_dagger_mulOpen, innerN_bounded, left_toCLM]

/-- The product of open strings gives the tensor product of the bimodules, in exactly one way. -/
theorem existsUnique_iso_prod (F : RelativeTensorProduct L.standardForm α.toBimodule β.toBimodule) :
    ∃! i : F.toBimodule ≅ (α.prod β).toBimodule,
      ∀ x η, i.hom.toCLM (F.tmul (bounded x) η) = toCLM (mulOpen β x) η := by
  obtain ⟨ι, _, b, hb⟩ := exists_basis α.exists_nonempty_path
  have h1 := transfer_toCLM_one hb
  obtain ⟨Φ, hΦ⟩ := F.exists_unitary (ξ := bounded) (b := b) (T := fun x => toCLM (mulOpen β x)) h1
    (transfer_toCLM_one (sum_mulOpen_mul_conjTranspose β hb)) adjoint_mulOpen_comp
  refine existsUnique_of_exists_of_unique
    ⟨Bimodule.isoOfUnitary Φ (fun k v => ?_) (fun z v => ?_), hΦ⟩
    fun i j hi hj => Iso.ext <| Bimodule.Hom.ext <|
      F.ext_of_basis (ξ := bounded) (b := b) h1 fun x η => (hi x η).trans (hj x η).symm
  · refine DFunLike.congr_fun (comp_eq_comp_of_strings F.toBimodule.left_normal
      (α.prod β).left_normal (T := Φ.toContinuousLinearEquiv.toContinuousLinearMap) (fun a =>
        F.ext_of_basis (ξ := bounded) (b := b) h1 fun x η => ?_) k) v
    refine (congrArg Φ (F.left_tmul _ (bounded x) (bounded (comp (α.leftMul a) x)) η ?_)).trans ?_
    · exact (toCLM_comp _ _).trans (congrArg (· ∘L toCLM x) (α.left_toCLM a).symm)
    · refine (hΦ _ η).trans (Eq.trans ?_ (congrArg ((α.prod β).left ⟨toCLM a, toCLM_mem a⟩)
        (hΦ x η)).symm)
      rw [mulOpen_leftMul, toCLM_comp, left_toCLM]
      rfl
  · refine DFunLike.congr_fun (F.ext_of_basis (ξ := bounded) (b := b) h1
      (A := Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L (F.toBimodule.right z).unop)
      (B := ((α.prod β).right z).unop ∘L Φ.toContinuousLinearEquiv.toContinuousLinearMap)
      fun x η => ?_) v
    refine (congrArg Φ (F.tmul_right z (bounded x) η)).trans ((hΦ x _).trans ?_)
    refine Eq.trans ?_ (congrArg ((α.prod β).right z).unop (hΦ x η)).symm
    exact DFunLike.congr_fun (toCLM_comp_right (mulOpen β x) z) η

variable (α β)

theorem existsUnique_prodIso :
    ∃! i : (BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
      (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
        α.toBimodule β.toBimodule).toBimodule ≅ (α.prod β).toBimodule,
      ∀ x η, i.hom.toCLM ((BimoduleBicategory.fusion _ _).tmul (bounded x) η) =
        toCLM (mulOpen β x) η :=
  existsUnique_iso_prod _

/-- The tensor product of the bimodules of two connections is the bimodule of their product: the
tensor `x ⊗ y` of open strings is sent to their product `x · y`. This determines the isomorphism,
since the tensors of open strings span a dense subspace.

See more: asaeda-haagerup-exotic-subfactors p.18
See more: asaeda-haagerup-exotic-subfactors p.19 -/
def prodIso : (BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
      α.toBimodule β.toBimodule).toBimodule ≅ (α.prod β).toBimodule :=
  Classical.choose (existsUnique_prodIso α β)

variable {α β}

theorem prodIso_tmul (x : L.paths.intertwiners α.paths) (η : β.paths.Space) :
    (prodIso α β).hom.toCLM ((BimoduleBicategory.fusion _ _).tmul (bounded x) η) =
      toCLM (mulOpen β x) η :=
  (Classical.choose_spec (existsUnique_prodIso α β)).1 x η

theorem unitOpen_comp (a : K.Strings) : toCLM (unitOpen K) ∘L toCLM a =
    (one K).left ⟨toCLM a, toCLM_mem a⟩ ∘L toCLM (unitOpen K) := by
  rw [left_toCLM, ← toCLM_comp, comp_unitOpen, toCLM_comp]

variable (K) in
/-- The standard bimodule is the bimodule of the trivial connection: strings are open strings of the
trivial connection. -/
def unitIso : K.standardForm.toBimodule ≅ (one K).toBimodule :=
  Bimodule.isoOfUnitary (unitary (unitOpen K) comp_dagger_unitOpen comp_unitOpen_dagger)
    (fun k v => DFunLike.congr_fun (comp_eq_comp_of_strings K.standardForm.rep_normal
      (one K).left_normal unitOpen_comp k) v)
    fun y v => (DFunLike.congr_fun (right_comp_toCLM y (unitOpen K)) v).symm

end Published5.Connection
