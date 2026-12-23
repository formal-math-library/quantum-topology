import Canon.Lemmas.Links2.GradedVect.FiberDual
import Canon.Lemmas.TensorCat.VecEndofunctor
import Canon.Published2.GradedVect.FiberDual

/-!
# Tests for the functor from graded vector spaces to the dual category of `Rep(G)`

The functor is monoidal and faithful, and it is full as soon as `G` has a faithful
finite-dimensional representation, which the regular one is for a finite group. So the
one-dimensional graded spaces of different degrees give module endofunctors that are not isomorphic,
although each of them is the identity functor of vector spaces when the module structure is
forgotten. -/

namespace Published2.GradedVect.FiberDual.Sanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCat
open Functor.LaxLeftLinear Functor.LeftLinear

open scoped TensorProduct

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G]

attribute [local instance] fiberAction

/-- The endofunctor of a graded space sends a vector space to the families indexed by the basis. -/
theorem fiberEndofunctor_obj (V : UntwistedVecG k G) (m : FGModuleCat.{u} k) :
    (fiberEndofunctor V).toFunctor.obj m = FGModuleCat.of k (V.1.ι → m) := rfl

/-- In a place of degree `g` the element `g` of the group acts on the representation. -/
theorem fiberEndofunctor_tmul (V : UntwistedVecG k G) (X : FDRep k G) (m : FGModuleCat.{u} k)
    (x : X.V) (w : V.1.ι → m) (i : V.1.ι) :
    (μₗ (fiberEndofunctor V).toFunctor X m).hom.hom (x ⊗ₜ[k] w) i =
      X.ρ (V.1.deg i) x ⊗ₜ[k] w i := rfl

/-- A morphism of graded spaces acts on families by its matrix. -/
theorem fiberDual_map {V W : UntwistedVecG k G} (f : V ⟶ W) (m : FGModuleCat.{u} k) (w : V.1.ι → m)
    (j : W.1.ι) : ((ModuleEnd.natTrans ((fiberDual k G).map f).unmop).app m).hom.hom w j =
      ∑ i, VecG.mat f i j • w i :=
  VecG.matAct_apply _ _ _

/-- The functor is monoidal: tensor products go to composites, in the opposite order. -/
theorem fiberDual_monoidal : Nonempty (fiberDual k G).Monoidal :=
  ⟨fiberDualMonoidal k G⟩

/-- The functor is faithful. -/
theorem fiberDual_faithful : (fiberDual k G).Faithful where
  map_injective {V W} f f' h := VecG.hom_ext fun i j => by
    have e := congrFun (congrArg (fun φ : (fiberDual k G).obj V ⟶ (fiberDual k G).obj W =>
      ((ModuleEnd.natTrans φ.unmop).app (FGModuleCat.of k k)).hom.hom (Pi.single i 1)) h) j
    have e' := (fiberDual_map f _ _ _).symm.trans (e.trans (fiberDual_map f' _ _ _))
    simpa [Pi.single_apply] using e'

/-- The matrix of a morphism of module endofunctors. -/
private noncomputable def entry {V W : UntwistedVecG k G}
    (ν : fiberEndofunctor V ⟶ fiberEndofunctor W) (i : V.1.ι) (j : W.1.ι) : k :=
  (show W.1.ι → k from ((ModuleEnd.natTrans ν).app (FGModuleCat.of k k)).hom.hom
    (show V.1.ι → k from Pi.single i 1)) j

private theorem app_single {V W : UntwistedVecG k G} (ν : fiberEndofunctor V ⟶ fiberEndofunctor W)
    (m : FGModuleCat.{u} k) (i : V.1.ι) (x : m) (j : W.1.ι) :
    (show W.1.ι → m from ((ModuleEnd.natTrans ν).app m).hom.hom
      (show V.1.ι → m from Pi.single i x)) j = entry ν i j • x := by
  have h := congrFun (congrArg (fun φ => φ.hom.hom (show V.1.ι → k from Pi.single i (1 : k)))
    ((ModuleEnd.natTrans ν).naturality (pointHom m x))) j
  refine Eq.trans (congrFun (congrArg ((ModuleEnd.natTrans ν).app m).hom.hom
    (funext fun i' => ?_)) j) h
  change (Pi.single i x : V.1.ι → m) i' = (Pi.single i (1 : k) : V.1.ι → k) i' • x
  by_cases h : i' = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_smul]

private theorem entry_smul {V W : UntwistedVecG k G} (ν : fiberEndofunctor V ⟶ fiberEndofunctor W)
    (X : FDRep k G) (x : X.V) (i : V.1.ι) (j : W.1.ι) :
    entry ν i j • X.ρ (V.1.deg i) x = entry ν i j • X.ρ (W.1.deg j) x := by
  have h := congrFun (congrArg (fun φ => φ.hom.hom (x ⊗ₜ[k] (show V.1.ι → k from Pi.single i 1)))
    (ModuleEnd.natTrans_μₗ ν X (FGModuleCat.of k k))) j
  have e : (μₗ (fiberEndofunctor V).toFunctor X (FGModuleCat.of k k)).hom.hom
      (x ⊗ₜ[k] (show V.1.ι → k from Pi.single i (1 : k))) =
      (show V.1.ι → X.V ⊗[k] k from Pi.single i (X.ρ (V.1.deg i) x ⊗ₜ[k] (1 : k))) := by
    funext i'
    change X.ρ (V.1.deg i') x ⊗ₜ[k] (Pi.single i (1 : k) : V.1.ι → k) i' =
      (Pi.single i (X.ρ (V.1.deg i) x ⊗ₜ[k] (1 : k)) : V.1.ι → X.V ⊗[k] k) i'
    by_cases h : i' = i
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, TensorProduct.tmul_zero]
  have h' : X.ρ (W.1.deg j) x ⊗ₜ[k] entry ν i j =
      entry ν i j • (X.ρ (V.1.deg i) x ⊗ₜ[k] (1 : k)) :=
    h.trans ((congrFun (congrArg ((ModuleEnd.natTrans ν).app
      (X ⊙ₗ FGModuleCat.of k k)).hom.hom e) j).trans (app_single ν _ i _ j))
  have h'' := congrArg (TensorProduct.rid k X.V) h'
  rw [map_smul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul] at h''
  exact h''.symm

/-- The functor is full when some finite-dimensional representation of `G` is faithful. -/
theorem fiberDual_full (X : FDRep k G) (hX : Function.Injective X.ρ) : (fiberDual k G).Full where
  map_surjective {V W} ν := by
    have hd : VecG.PreservesDeg V.1.deg W.1.deg (Matrix.of (entry ν.unmop)) := fun i j hij => by
      by_contra h0
      exact hij (hX (LinearMap.ext fun x =>
        smul_right_injective _ h0 (entry_smul ν.unmop X x i j)))
    refine ⟨VecG.ofMat (Matrix.of (entry ν.unmop)) hd, Quiver.Hom.unmop_inj (ModuleEnd.hom_ext
      fun m => FGModuleCat.hom_ext (LinearMap.pi_ext fun i x => funext fun j => ?_))⟩
    refine Eq.trans ?_ (app_single ν.unmop m i x j).symm
    refine (VecG.matAct_apply (Matrix.of (entry ν.unmop)) (Pi.single i x) j).trans ?_
    rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, smul_zero])
      fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same]
    rfl

/-- The regular representation of a finite group is faithful, so the functor is full. -/
theorem fiberDual_full_of_finite (k G : Type u) [Field k] [Group G] [Finite G] :
    (fiberDual k G).Full :=
  fiberDual_full (FDRep.of (Representation.leftRegular k G)) fun g h e => by
    have h1 := congrArg MonoidAlgebra.coeff (LinearMap.congr_fun e (MonoidAlgebra.single 1 1))
    simpa [Finsupp.single_left_inj] using h1

private theorem eq_of_iso {g h : G}
    (e : (VecG.single k 1 g : UntwistedVecG k G) ≅ VecG.single k 1 h) : g = h := by
  by_contra hg
  have h0 : VecG.mat (𝟙 (VecG.single k 1 g : VecG k 1)) PUnit.unit PUnit.unit = 0 := by
    rw [← e.hom_inv_id, VecG.mat_comp_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [VecG.mat_eq_zero e.hom hg, zero_mul]
  simp at h0

/-- One-dimensional spaces of different degrees give module endofunctors that are not isomorphic. -/
theorem fiberDual_single_iso_iff (k G : Type u) [Field k] [Group G] [Finite G] (g h : G) :
    Nonempty ((fiberDual k G).obj (VecG.single k 1 g) ≅ (fiberDual k G).obj (VecG.single k 1 h)) ↔
      g = h := by
  have := fiberDual_full_of_finite k G
  have := fiberDual_faithful (k := k) (G := G)
  refine ⟨fun ⟨e⟩ => eq_of_iso ((fiberDual k G).preimageIso e), ?_⟩
  rintro rfl
  exact ⟨Iso.refl _⟩

end Published2.GradedVect.FiberDual.Sanity
