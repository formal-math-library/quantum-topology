import Canon.Other.Proofs.TQFT.LabelledTensor

/-!
# Functoriality of labelled tensors in the module

The map of labelled tensors induced by a linear map commutes with transport, juxtaposition and
with the identifications for no component and for one component.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.TQFT

universe u v v' w w'

variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]
  {B : Type v'} [AddCommGroup B] [Module k B] {M : Type w} [TopologicalSpace M]
  {N : Type w'} [TopologicalSpace N] (h : A →ₗ[k] B)

theorem map_cast {m n : ℕ} (e : m = n) (x : ⨂[k]^m A) :
    PiTensorProduct.map (fun _ => h) (TensorPower.cast k A e x) =
      TensorPower.cast k B e (PiTensorProduct.map (fun _ => h) x) :=
  PiTensorProduct.map_reindex (fun _ => h) (finCongr e) x

theorem map_mulEquiv {m n : ℕ} (x : ⨂[k]^m A ⊗[k] ⨂[k]^n A) :
    PiTensorProduct.map (fun _ => h) (TensorPower.mulEquiv x) =
      TensorPower.mulEquiv (TensorProduct.map (PiTensorProduct.map fun _ => h)
        (PiTensorProduct.map fun _ => h) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    induction a using PiTensorProduct.induction_on with
    | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
    | smul_tprod r f =>
      induction b using PiTensorProduct.induction_on with
      | add b b' hb hb' => simp only [map_add, TensorProduct.tmul_add, hb, hb']
      | smul_tprod s g =>
        simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
          TensorProduct.map_tmul, TensorPower.mulEquiv, LinearEquiv.trans_apply,
          PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod,
          PiTensorProduct.map_tprod]
        congr 3
        funext i
        cases finSumFinEquiv.symm i <;> rfl

theorem map_mulEquiv_symm {m n : ℕ} (x : ⨂[k]^(m + n) A) :
    TensorProduct.map (PiTensorProduct.map fun _ => h) (PiTensorProduct.map fun _ => h)
        (TensorPower.mulEquiv.symm x) =
      TensorPower.mulEquiv.symm (PiTensorProduct.map (fun _ => h) x) := by
  rw [LinearEquiv.eq_symm_apply, ← map_mulEquiv, LinearEquiv.apply_symm_apply]

theorem map_subsingletonEquiv_symm (x : A) :
    PiTensorProduct.map (fun _ => h) ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm x) =
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm (h x) := by
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', PiTensorProduct.map_tprod,
    PiTensorProduct.subsingletonEquiv_symm_apply']

theorem subsingletonEquiv_map {ι : Type*} [Subsingleton ι] (i : ι) (x : ⨂[k] _ : ι, A) :
    PiTensorProduct.subsingletonEquiv i (PiTensorProduct.map (fun _ => h) x) =
      h (PiTensorProduct.subsingletonEquiv i x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]

theorem isEmptyEquiv_map {ι : Type*} [IsEmpty ι] (x : ⨂[k] _ : ι, A) :
    PiTensorProduct.isEmptyEquiv ι (PiTensorProduct.map (fun _ => h) x) =
      PiTensorProduct.isEmptyEquiv ι x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]

namespace labelledTensor

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

theorem map_mapHomeomorph (d : M ≃ₜ N) (a : labelledTensor k A M) :
    map h (mapHomeomorph d a) = mapHomeomorph d (map h a) :=
  Subtype.ext <| funext fun _ => map_cast h _ _

theorem mapHomeomorph_mapHomeomorph_symm (d : M ≃ₜ N) (a : labelledTensor k A N) :
    mapHomeomorph d (mapHomeomorph d.symm a) = a := by
  refine Subtype.ext <| funext fun ψ => ?_
  change TensorPower.cast k A _
    (TensorPower.cast k A _ (a.1 (Labelling.pull d.symm (Labelling.pull d ψ)))) = _
  have : Labelling.pull d.symm (Labelling.pull d ψ) = ψ := Equiv.ext fun i => by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (ψ i)
    simp only [Labelling.pull, Labelling.componentsEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, ← hx, Homeomorph.symm_symm]
    erw [Continuous.connectedComponentsMap_mk]
    exact congrArg ConnectedComponents.mk (d.apply_symm_apply x)
  rw [TensorPower.cast_cast, this, TensorPower.cast_refl]
  rfl

theorem map_sumEquiv (x : labelledTensor k A M ⊗[k] labelledTensor k A N) :
    map h (sumEquiv k A M N x) = sumEquiv k B M N (TensorProduct.map (map h) (map h) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    refine ext_of_apply (Labelling.append (Classical.arbitrary _) (Classical.arbitrary _)) ?_
    rw [TensorProduct.map_tmul, map_apply, sumEquiv_tmul_apply, sumEquiv_tmul_apply, map_cast,
      map_mulEquiv, TensorProduct.map_tmul, map_apply, map_apply]

theorem emptyEquiv_map [IsEmpty M] (a : labelledTensor k A M) :
    emptyEquiv k B M (map h a) = emptyEquiv k A M a :=
  have : IsEmpty (ConnectedComponents M) := ConnectedComponents.surjective_coe.isEmpty
  have : IsEmpty (Fin (componentCount M)) := Equiv.isEmpty (Classical.arbitrary (Labelling M))
  isEmptyEquiv_map h _

theorem connectedEquiv_map [ConnectedSpace M] (a : labelledTensor k A M) :
    connectedEquiv k B M (map h a) = h (connectedEquiv k A M a) := by
  exact (congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) (map_cast h _ _).symm).trans
    (subsingletonEquiv_map h _ _)

end labelledTensor

end Canon.TQFT
