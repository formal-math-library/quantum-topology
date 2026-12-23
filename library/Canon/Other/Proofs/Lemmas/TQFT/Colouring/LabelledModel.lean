import Canon.Other.Proofs.Lemmas.TQFT.Colouring.LabelledTensorMap
import Canon.Other.Proofs.TQFT.Frobenius.Constructed

/-!
# Identifications with labelled tensors

An identification of a theory with labelled tensors respects the structure maps of the unit and
of the tensor product.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct Manifold ContDiff

namespace Canon.TQFT

universe u v w

namespace labelledTensor

variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]
  {M N P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
  [Finite (ConnectedComponents P)]

theorem mapHomeomorph_refl (a : labelledTensor k A M) :
    mapHomeomorph (Homeomorph.refl M) a = a := by
  refine Subtype.ext <| funext fun ψ => ?_
  change TensorPower.cast k A _ (a.1 (Labelling.pull (Homeomorph.refl M) ψ)) = _
  have : Labelling.pull (Homeomorph.refl M) ψ = ψ := Equiv.ext fun i => by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (ψ i)
    simp only [Labelling.pull, Labelling.componentsEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
      finCongr_apply, Fin.cast_eq_self, ← hx]
    erw [Continuous.connectedComponentsMap_mk]
    rfl
  rw [this, TensorPower.cast_refl]
  rfl

theorem emptyEquiv_eq [IsEmpty M] (a : labelledTensor k A M) (l : Labelling M)
    [IsEmpty (Fin (componentCount M))] :
    emptyEquiv k A M a = PiTensorProduct.isEmptyEquiv (Fin (componentCount M)) (a.1 l) := by
  have : IsEmpty (ConnectedComponents M) := ConnectedComponents.surjective_coe.isEmpty
  show PiTensorProduct.isEmptyEquiv (Fin (componentCount M))
    (a.1 (Classical.arbitrary (Labelling M))) = _
  rw [show Classical.arbitrary (Labelling M) = l from Equiv.ext fun i => isEmptyElim i]

theorem isEmptyEquiv_cast {m n : ℕ} [IsEmpty (Fin m)] [IsEmpty (Fin n)] (e : m = n)
    (x : ⨂[k]^m A) :
    PiTensorProduct.isEmptyEquiv (Fin n) (TensorPower.cast k A e x) =
      PiTensorProduct.isEmptyEquiv (Fin m) x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, TensorPower.cast_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]

theorem isEmptyEquiv_mulEquiv {m n : ℕ} [IsEmpty (Fin m)] [IsEmpty (Fin n)]
    [IsEmpty (Fin (m + n))] (x : ⨂[k]^m A) (y : ⨂[k]^n A) :
    PiTensorProduct.isEmptyEquiv (Fin (m + n)) (TensorPower.mulEquiv (x ⊗ₜ y)) =
      PiTensorProduct.isEmptyEquiv (Fin m) x * PiTensorProduct.isEmptyEquiv (Fin n) y := by
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', add_mul]
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy', mul_add]
    | smul_tprod s g =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
        TensorPower.mulEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
        PiTensorProduct.reindex_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul]
      ring

theorem emptyEquiv_sumEquiv [IsEmpty M] [IsEmpty N] [IsEmpty P] (d : M ⊕ N ≃ₜ P)
    (a : labelledTensor k A M) (b : labelledTensor k A N) :
    emptyEquiv k A P (mapHomeomorph d (sumEquiv k A M N (a ⊗ₜ b))) =
      emptyEquiv k A M a * emptyEquiv k A N b := by
  have : IsEmpty (ConnectedComponents M) := ConnectedComponents.surjective_coe.isEmpty
  have : IsEmpty (ConnectedComponents N) := ConnectedComponents.surjective_coe.isEmpty
  have : IsEmpty (ConnectedComponents P) := ConnectedComponents.surjective_coe.isEmpty
  have : IsEmpty (ConnectedComponents (M ⊕ N)) := ConnectedComponents.surjective_coe.isEmpty
  let l := Classical.arbitrary (Labelling M)
  let l' := Classical.arbitrary (Labelling N)
  let l'' := Labelling.push d (Labelling.append l l')
  have : IsEmpty (Fin (componentCount M)) := Equiv.isEmpty l
  have : IsEmpty (Fin (componentCount N)) := Equiv.isEmpty l'
  have : IsEmpty (Fin (componentCount P)) := Equiv.isEmpty l''
  have : IsEmpty (Fin (componentCount (M ⊕ N))) := Equiv.isEmpty (Labelling.append l l')
  have : IsEmpty (Fin (componentCount M + componentCount N)) :=
    (finCongr (Labelling.componentCount_sum M N).symm).isEmpty
  rw [emptyEquiv_eq _ l'', mapHomeomorph_apply_push, sumEquiv_tmul_apply, isEmptyEquiv_cast,
    isEmptyEquiv_cast, isEmptyEquiv_mulEquiv, emptyEquiv_eq a l, emptyEquiv_eq b l']

end labelledTensor

variable {k : Type u} [CommRing k] {F : TQFT k 1} {C : CommFrobeniusAlgebra k}
  {ψ : ∀ X, F.toFunctor.obj X ≃ₗ[k] labelledTensor k C.obj.X X.manifold.carrier}

/-- Juxtaposition is the structure map of the tensor product. -/
theorem IsLabelledModel.tensor (h : IsLabelledModel F C ψ) (X Y : Bord 1)
    (a : F.toFunctor.obj X) (b : F.toFunctor.obj Y) :
    ψ (X ⊗ Y) (Functor.LaxMonoidal.μ F.toFunctor X Y (a ⊗ₜ b)) =
      labelledTensor.sumEquiv k C.obj.X X.manifold.carrier Y.manifold.carrier
        (ψ X a ⊗ₜ ψ Y b) := by
  have h₁ := h X Y (X ⊗ Y) (Diffeomorph.refl (𝓡 1) _ ∞) (isOrientationPreserving_id _) a b
  have hid : Bord.ofDiffeomorph (Diffeomorph.refl (𝓡 1) (X ⊗ Y).manifold.carrier ∞)
      (isOrientationPreserving_id (X ⊗ Y).manifold.orientation) = 𝟙 (X ⊗ Y) :=
    Bord.ofDiffeomorph_eq_id fun x => rfl
  erw [hid, F.toFunctor.map_id] at h₁
  exact h₁.trans (labelledTensor.mapHomeomorph_refl _)

/-- The structure map of the unit is the identification of the space of the empty manifold with
the ground ring. -/
theorem IsLabelledModel.unit (h : IsLabelledModel F C ψ) (r : k) :
    ψ (𝟙_ (Bord 1)) (Functor.LaxMonoidal.ε F.toFunctor r) =
      (labelledTensor.emptyEquiv k C.obj.X (ClosedOrientedManifold.empty 1).carrier).symm r := by
  let L := labelledTensor.emptyEquiv k C.obj.X (ClosedOrientedManifold.empty 1).carrier
  let e : F.toFunctor.obj (𝟙_ (Bord 1)) := Functor.LaxMonoidal.ε F.toFunctor (1 : k)
  have he (s : k) : (Functor.LaxMonoidal.ε F.toFunctor s : F.toFunctor.obj (𝟙_ (Bord 1))) = s • e :=
    (congrArg _ (mul_one s).symm).trans (map_smul (Functor.LaxMonoidal.ε F.toFunctor).hom s 1)
  let c : k := L (ψ _ e)
  -- the unit is idempotent for the structure map
  have hcc : c = c * c := by
    have : IsEmpty (𝟙_ (Bord 1)).manifold.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
    have h₂ : F.toFunctor.map (λ_ (𝟙_ (Bord 1))).hom
        (Functor.LaxMonoidal.μ F.toFunctor _ _ (e ⊗ₜ e)) = e := by
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (Functor.LaxMonoidal.left_unitality F.toFunctor (𝟙_ (Bord 1)))) ((1 : k) ⊗ₜ e)
      exact this.symm.trans (one_smul k e)
    have h₁ : ψ _ (F.toFunctor.map (λ_ (𝟙_ (Bord 1))).hom
        (Functor.LaxMonoidal.μ F.toFunctor _ _ (e ⊗ₜ e))) = _ := h _ _ _ _ _ e e
    rw [h₂] at h₁
    exact (congrArg L h₁).trans (labelledTensor.emptyEquiv_sumEquiv _ _ _)
  -- it is also invertible
  obtain ⟨s, hs⟩ : ∃ s : k, s * c = 1 := by
    let x₀ := (ψ (𝟙_ (Bord 1))).symm (L.symm 1)
    let s : k := (Functor.Monoidal.εIso F.toFunctor).inv x₀
    have hs : Functor.LaxMonoidal.ε F.toFunctor s = x₀ :=
      LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (Functor.Monoidal.εIso F.toFunctor).inv_hom_id) x₀
    refine ⟨s, ?_⟩
    have h₁ : s * c = L (ψ _ (s • e)) :=
      ((congrArg L (map_smul (ψ _) s e)).trans (map_smul L s _)).symm
    refine h₁.trans ((congrArg (fun x => L (ψ _ x)) ((he s).symm.trans hs)).trans ?_)
    exact (congrArg L ((ψ _).apply_symm_apply _)).trans (L.apply_symm_apply 1)
  have hc : c = 1 := by
    calc c = s * c * c := by rw [hs, one_mul]
      _ = 1 := by rw [mul_assoc, ← hcc, hs]
  apply L.injective
  rw [he, map_smul, map_smul, LinearEquiv.apply_symm_apply]
  exact (congrArg (r • ·) hc).trans (mul_one r)

end Canon.TQFT
