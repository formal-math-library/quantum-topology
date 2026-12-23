/-
The tensor product of a p-DG module and a p-complex, with shifts and with cones.
-/
import Canon.Algebra.PDG.Cone
import Canon.Published3.PDG.TensorFunctor
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Tensor products of shifts and cones

The tensor product `M ⊗ V` of a p-DG module `M` and a p-complex `V` commutes with the shifts of the
grading on either factor, and with cones of morphisms of p-complexes.

## Main definitions

* `Published3.PDG.tensorShiftIso M V t`: the isomorphism of `M ⊗ V{t}` with `(M ⊗ V){t}`.
* `Published3.PDG.shiftTensorIso M V t`: the isomorphism of `M{t} ⊗ V` with `(M ⊗ V){t}`.
* `Published3.PDG.tensorConeIso M f`: the isomorphism of `M ⊗ cone f` with the cone of `id ⊗ f`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.PDG

universe u

section Equiv

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ} {M N : PDG.Mod A}

/-- An element is homogeneous if its image under an injective morphism is. -/
theorem mem_of_map_mem (f : M ⟶ N) (hf : Function.Injective f.toLinearMap) {i : ℤ} {m : M.carrier}
    (h : f.toLinearMap m ∈ N.grading i) : m ∈ M.grading i := by
  let _ := M.isInternal.chooseDecomposition
  let _ := N.isInternal.chooseDecomposition
  have key (x : M.carrier) : (DirectSum.decompose N.grading (f.toLinearMap x) i : N.carrier) =
      f.toLinearMap (DirectSum.decompose M.grading x i) := by
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | @homogeneous j x =>
      rcases eq_or_ne j i with rfl | hj
      · rw [DirectSum.decompose_of_mem_same _ (f.map_mem j x x.2),
          DirectSum.decompose_of_mem_same _ x.2]
      · rw [DirectSum.decompose_of_mem_ne _ (f.map_mem j x x.2) hj,
          DirectSum.decompose_of_mem_ne _ x.2 hj, map_zero]
    | add x y hx hy => simp [DirectSum.decompose_add, hx, hy]
  rw [hf ((DirectSum.decompose_of_mem_same _ h).symm.trans (key m))]
  exact SetLike.coe_mem _

/-- The isomorphism of p-DG modules given by a linear equivalence that has degree zero and commutes
with the differentials. -/
def isoOfEquiv (e : M.carrier ≃ₗ[A.carrier] N.carrier)
    (he : ∀ i, ∀ m ∈ M.grading i, e m ∈ N.grading i) (hd : ∀ m, e (M.d m) = N.d (e m)) :
    M ≅ N where
  hom := ⟨e, he, hd⟩
  inv := ⟨e.symm, fun i n hn => mem_of_map_mem (N := N) ⟨e, he, hd⟩ e.injective
    (show e (e.symm n) ∈ N.grading i by rwa [e.apply_symm_apply]), fun n =>
      e.symm_apply_eq.2 (by rw [hd, LinearEquiv.coe_coe, e.apply_symm_apply])⟩
  hom_inv_id := PDG.Mod.Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := PDG.Mod.Hom.ext (LinearMap.ext e.apply_symm_apply)

end Equiv

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]
  (M : PDG.Mod A)

/-- The isomorphism of `M ⊗ V{t}` with `(M ⊗ V){t}` that sends `m ⊗ v` to `m ⊗ v`: a shift of the
grading on the second factor of a tensor product is a shift of the tensor product.

See more: standard textbooks -/
def tensorShiftIso (V : PDG.Mod B) (t : ℤ) : tensor M (V.shift t) ≅ (tensor M V).shift t :=
  isoOfEquiv (LinearEquiv.refl A.carrier (M.carrier ⊗[k] V.carrier))
    (fun i x hx => by
      refine Submodule.tensorGrading_induction (p := (· ∈ ((tensor M V).shift t).grading i))
        (zero_mem _) (fun a b hab m hm v hv => ?_) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) hx
      have h := Submodule.tmul_mem_tensorGrading (Q := V.grading) hm hv
      rwa [← add_sub_assoc, hab] at h)
    fun _ => rfl

/-- The isomorphism of `M{t} ⊗ V` with `(M ⊗ V){t}` that sends `m ⊗ v` to `m ⊗ v`: a shift of the
grading on the first factor of a tensor product is a shift of the tensor product.

See more: standard textbooks -/
def shiftTensorIso (V : PDG.Mod B) (t : ℤ) : tensor (M.shift t) V ≅ (tensor M V).shift t :=
  isoOfEquiv (LinearEquiv.refl A.carrier (M.carrier ⊗[k] V.carrier))
    (fun i x hx => by
      refine Submodule.tensorGrading_induction (p := (· ∈ ((tensor M V).shift t).grading i))
        (zero_mem _) (fun a b hab m hm v hv => ?_) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) hx
      have h := Submodule.tmul_mem_tensorGrading (P := M.grading) hm hv
      rwa [sub_add_eq_add_sub, hab] at h)
    fun _ => rfl

/-- The tensor product of `M` with `W × Vⁿ`, component by component. -/
def tensorProdEquiv (V W : PDG.Mod B) (n : ℕ) :
    M.carrier ⊗[k] (W.carrier × (Fin n → V.carrier)) ≃ₗ[A.carrier]
      (M.carrier ⊗[k] W.carrier) × (Fin n → M.carrier ⊗[k] V.carrier) :=
  TensorProduct.prodRight k A.carrier M.carrier W.carrier (Fin n → V.carrier) ≪≫ₗ
    (LinearEquiv.refl A.carrier _).prodCongr
      ((TensorProduct.piRight k k M.carrier fun _ : Fin n => V.carrier).toAddEquiv.toLinearEquiv
        fun a t => by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul m v => rfl
          | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add])

/-- The equivalence takes the pieces of `M ⊗ cone f` to those of the cone of `id ⊗ f`. -/
theorem tensorProdEquiv_mem {V W : PDG.Mod B} (i : ℤ)
    {t : M.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier))}
    (ht : t ∈ Submodule.tensorGrading M.grading (PDG.Mod.coneGrading V W) i) :
    tensorProdEquiv M V W (p - 1) t ∈ PDG.Mod.coneGrading (tensor M V) (tensor M W) i := by
  refine Submodule.tensorGrading_induction (p := fun t => tensorProdEquiv M V W (p - 1) t ∈
      PDG.Mod.coneGrading (tensor M V) (tensor M W) i)
    (by rw [map_zero]; exact zero_mem _) (fun a b hab m hm x hx => ?_)
    (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
    (fun c t ht => by
      rw [← algebraMap_smul A.carrier c t, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c ht) ht
  obtain ⟨hw, hv⟩ := Submodule.mem_prod.1 hx
  rw [← hab]
  refine Submodule.mem_prod.2 ⟨Submodule.tmul_mem_tensorGrading hm hw,
    Submodule.mem_pi.2 fun j _ => ?_⟩
  rw [add_assoc]
  exact Submodule.tmul_mem_tensorGrading hm (Submodule.mem_pi.1 hv j (Set.mem_univ j))

/-- The equivalence commutes with the differentials of `M ⊗ cone f` and of the cone of `id ⊗ f`. -/
theorem tensorProdEquiv_d {V W : PDG.Mod B} (f : V ⟶ W)
    (t : M.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier))) :
    tensorProdEquiv M V W (p - 1) ((tensor M (PDG.Mod.cone f)).d t) =
      (PDG.Mod.cone ((tensorFunctor.obj M).map f)).d (tensorProdEquiv M V W (p - 1) t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact (congrArg (tensorProdEquiv M V W (p - 1)) (map_zero _)).trans
      ((map_zero _).trans (map_zero _).symm)
  | tmul m x =>
    refine Prod.ext ?_ (funext fun i => ?_)
    · change M.d m ⊗ₜ[k] x.1 + m ⊗ₜ[k] (W.d x.1 + ∑ i : Fin (p - 1),
          if i.val + 1 = p - 1 then f.toLinearMap (x.2 i) else 0) =
        M.d m ⊗ₜ[k] x.1 + m ⊗ₜ[k] W.d x.1 + ∑ i : Fin (p - 1),
          if i.val + 1 = p - 1 then m ⊗ₜ[k] f.toLinearMap (x.2 i) else 0
      simp only [tmul_add, tmul_sum, tmul_ite, add_assoc]
    · change M.d m ⊗ₜ[k] x.2 i + m ⊗ₜ[k] (V.d (x.2 i) +
          if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) =
        M.d m ⊗ₜ[k] x.2 i + m ⊗ₜ[k] V.d (x.2 i) +
          if _ : (i : ℕ) = 0 then 0 else m ⊗ₜ[k] x.2 ⟨i - 1, by omega⟩
      rw [tmul_add, add_assoc]
      split_ifs
      · rw [tmul_zero]
      · rfl
  | add s t hs ht =>
    rw [map_add (tensorProdEquiv M V W (p - 1))]
    exact (congrArg (tensorProdEquiv M V W (p - 1)) (map_add _ s t)).trans
      ((map_add _ _ _).trans ((congrArg₂ _ hs ht).trans (map_add _ _ _).symm))

/-- The isomorphism of `M ⊗ cone f` with the cone of `id ⊗ f : M ⊗ V ⟶ M ⊗ W`, for a morphism
`f : V ⟶ W`.  It sends `m ⊗ w` to `m ⊗ w` and `m ⊗ (∂ⁱ ⊗ v)` to `∂ⁱ ⊗ (m ⊗ v)`.

See more: standard textbooks -/
def tensorConeIso {V W : PDG.Mod B} (f : V ⟶ W) :
    tensor M (PDG.Mod.cone f) ≅ PDG.Mod.cone ((tensorFunctor.obj M).map f) :=
  isoOfEquiv (tensorProdEquiv M V W (p - 1)) (fun i _ => tensorProdEquiv_mem M i)
    (tensorProdEquiv_d M f)

end Published3.PDG
