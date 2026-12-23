/-
Tests for the monoidal category of comodules.
-/
import Canon.Comodule.Category
import Canon.Lemmas.Hopf.Cop
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal
import Canon.RingTheory.Coalgebra.ComoduleCategory.Sanity
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `ComodCat.monoidalCategory`

The lines graded by group-likes multiply as the elements do, the unit is graded by `1`, the
constraints are those of modules, and for a non-commutative group the flip is no morphism. Over
`A(R)` the tensor square of the vector comodule has the coaction of the tensor square of the
matrix of generators. Left comodules over a bialgebra are the right comodules over its co-opposite,
and this takes one tensor product to the other.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace ComodMonoidalSanity

variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]

/-- The line graded by a group-like element. -/
def line (g : GroupLike k H) : ComodCat.{u} k H := ⟨ModuleCat.of k k, LeftComodule.trivial k g⟩

/-- The tensor product of the lines of `g` and `h` is graded by `g h`, in this order. -/
theorem coact_line_tensor_line (g h : GroupLike k H) :
    (line g ⊗ line h).comodule.coact ((1 : k) ⊗ₜ (1 : k)) =
      ((g : H) * h) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) := by
  show ComoduleBraiding.mulTensor (((g : H) ⊗ₜ[k] (1 : k)) ⊗ₜ ((h : H) ⊗ₜ[k] (1 : k))) = _
  rw [ComoduleBraiding.mulTensor_tmul]

/-- The unit is `k`, graded by `1`. -/
theorem coact_tensorUnit (r : k) :
    (𝟙_ (ComodCat.{u} k H)).comodule.coact r = (1 : H) ⊗ₜ[k] r := rfl

/-- On vectors with coactions `a ⊗ x` and `b ⊗ y` the coaction is `a b ⊗ (x ⊗ y)`. -/
theorem coact_tensor_of_graded (P Q : ComodCat.{u} k H) {a b : H} {x : P.carrier} {y : Q.carrier}
    (hx : P.comodule.coact x = a ⊗ₜ x) (hy : Q.comodule.coact y = b ⊗ₜ y) :
    (P ⊗ Q).comodule.coact (x ⊗ₜ y) = (a * b) ⊗ₜ[k] (x ⊗ₜ[k] y) := by
  show ComoduleBraiding.mulTensor (P.comodule.coact x ⊗ₜ Q.comodule.coact y) = _
  rw [hx, hy, ComoduleBraiding.mulTensor_tmul]

/-- The constraints are those of modules. -/
theorem constraints_apply (P Q S : ComodCat.{u} k H) (x : P.carrier) (y : Q.carrier)
    (z : S.carrier) (r : k) :
    (α_ P Q S).hom.1 ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) ∧
      (λ_ P).hom.1 (r ⊗ₜ[k] x) = r • x ∧ (ρ_ P).hom.1 (x ⊗ₜ[k] r) = r • x :=
  ⟨rfl, rfl, rfl⟩

/-- The tensor product of morphisms is the tensor product of maps. -/
theorem tensorHom_apply {P P' Q Q' : ComodCat.{u} k H} (f : P ⟶ P') (g : Q ⟶ Q')
    (x : P.carrier) (y : Q.carrier) : (f ⊗ₘ g).1 (x ⊗ₜ[k] y) = f.1 x ⊗ₜ[k] g.1 y := rfl

/-- When two group-likes do not commute, the flip is not a morphism between their lines. -/
theorem not_flip_mem_hom (g h : GroupLike k H) (hgh : (g : H) * h ≠ h * g) :
    (TensorProduct.comm k k k).toLinearMap ∉
      (line g ⊗ line h).comodule.hom (line h ⊗ line g).comodule := fun hf => hgh <| by
  have e : ((h : H) * g) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) =
      ((g : H) * h) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) := by
    have h1 : (line h ⊗ line g).comodule.coact ((1 : k) ⊗ₜ (1 : k)) =
        ((TensorProduct.comm k k k).toLinearMap).lTensor H
          ((line g ⊗ line h).comodule.coact ((1 : k) ⊗ₜ (1 : k))) :=
      LinearMap.congr_fun hf ((1 : k) ⊗ₜ (1 : k))
    rw [coact_line_tensor_line, coact_line_tensor_line] at h1
    simp at h1
    exact h1
  simpa using congrArg (fun z => TensorProduct.rid k H
    (((TensorProduct.lid k k).toLinearMap).lTensor H z)) e.symm

/-- The inverse constraints are those of modules. -/
theorem constraints_inv_apply (P Q S : ComodCat.{u} k H) (x : P.carrier) (y : Q.carrier)
    (z : S.carrier) :
    (α_ P Q S).inv.1 (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (x ⊗ₜ[k] y) ⊗ₜ[k] z ∧
      (λ_ P).inv.1 x = (1 : k) ⊗ₜ[k] x ∧ (ρ_ P).inv.1 x = x ⊗ₜ[k] (1 : k) :=
  ⟨rfl, rfl, rfl⟩

/-- Whiskering a morphism tensors it with the identity map. -/
theorem whisker_apply {P Q Q' : ComodCat.{u} k H} (g : Q ⟶ Q') (x : P.carrier) (y : Q.carrier) :
    (P ◁ g).1 (x ⊗ₜ[k] y) = x ⊗ₜ[k] g.1 y ∧ (g ▷ P).1 (y ⊗ₜ[k] x) = g.1 y ⊗ₜ[k] x :=
  ⟨rfl, rfl⟩

/-- The lines of two transpositions in three letters do not commute by the flip. -/
theorem exists_not_flip_mem_hom :
    ∃ g h : GroupLike ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))),
      (TensorProduct.comm ℚ ℚ ℚ).toLinearMap ∉
        (line g ⊗ line h).comodule.hom (line h ⊗ line g).comodule := by
  refine ⟨⟨MonoidAlgebra.single (Equiv.swap 0 1) 1, MonoidAlgebra.isGroupLikeElem_single_one _⟩,
    ⟨MonoidAlgebra.single (Equiv.swap 1 2) 1, MonoidAlgebra.isGroupLikeElem_single_one _⟩,
    not_flip_mem_hom _ _ ?_⟩
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  exact fun e => absurd ((MonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 e) (by decide)

/-- Over `A(R)`, not cocommutative, the tensor square of the vector comodule has the coaction
`e_i ⊗ e_j ↦ ∑ t i a t j b ⊗ e_a ⊗ e_b`. -/
theorem coact_vector_tensor_vector {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix (ι × ι) (ι × ι) K) (i j : ι) :
    (ComodCatModel.vectorObj R ⊗ ComodCatModel.vectorObj R).comodule.coact
        (ComodCatModel.vectorBasis R i ⊗ₜ ComodCatModel.vectorBasis R j) =
      ∑ a, ∑ b, (FRTBialgebra.gen R i a * FRTBialgebra.gen R j b) ⊗ₜ[K]
        (ComodCatModel.vectorBasis R a ⊗ₜ[K] ComodCatModel.vectorBasis R b) := by
  show ComoduleBraiding.mulTensor ((ComodCatModel.vectorObj R).comodule.coact
    (ComodCatModel.vectorBasis R i) ⊗ₜ (ComodCatModel.vectorObj R).comodule.coact
      (ComodCatModel.vectorBasis R j)) = _
  rw [ComodCatModel.coact_vectorObj, ComodCatModel.coact_vectorObj]
  simp only [sum_tmul, tmul_sum, map_sum, ComoduleBraiding.mulTensor_tmul]
  exact Finset.sum_comm

/-- The regular comodule squared over `A(R)`: the left legs of the two coproducts are multiplied
and the right legs stay apart. -/
theorem coact_regular_tensor_regular {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix (ι × ι) (ι × ι) K) (i j a b : ι) :
    let A : ComodCat.{0} K (FRTBialgebra R) :=
      ⟨ModuleCat.of K (FRTBialgebra R), LeftComodule.self K (FRTBialgebra R)⟩
    (A ⊗ A).comodule.coact (FRTBialgebra.gen R i j ⊗ₜ FRTBialgebra.gen R a b) =
      ∑ l, ∑ m, (FRTBialgebra.gen R i l * FRTBialgebra.gen R a m) ⊗ₜ[K]
        (FRTBialgebra.gen R l j ⊗ₜ[K] FRTBialgebra.gen R m b) := by
  show ComoduleBraiding.mulTensor (Coalgebra.comul (R := K) (FRTBialgebra.gen R i j) ⊗ₜ
    Coalgebra.comul (R := K) (FRTBialgebra.gen R a b)) = _
  rw [FRTBialgebra.comul_gen, FRTBialgebra.comul_gen]
  simp only [sum_tmul, tmul_sum, map_sum, ComoduleBraiding.mulTensor_tmul]
  exact Finset.sum_comm

section RightComodules

variable {F A : Type u} [Field F] [Ring A] [Bialgebra F A]

/-- A right comodule over the co-opposite bialgebra is, after flipping its coaction, a left
comodule over the bialgebra. -/
theorem exists_leftComodule_of_cop (M : Comod.{u, u, u} F (Hopf.Cop F A)) :
    ∃ ρ : LeftComodule F A M.carrier,
      ∀ m, ρ.coact m = TensorProduct.comm F M.carrier A (M.coact m) := by
  let c : M.carrier ⊗[F] A ≃ₗ[F] A ⊗[F] M.carrier := TensorProduct.comm F M.carrier A
  let γ : M.carrier →ₗ[F] M.carrier ⊗[F] A := M.coact
  refine ⟨⟨c.toLinearMap ∘ₗ γ, ?_, ?_⟩, fun m => rfl⟩
  · let σ : M.carrier ⊗[F] (A ⊗[F] A) →ₗ[F] A ⊗[F] (A ⊗[F] M.carrier) :=
      (TensorProduct.assoc F A A M.carrier).toLinearMap ∘ₗ
        (TensorProduct.comm F A A).toLinearMap.rTensor M.carrier ∘ₗ
          (TensorProduct.comm F M.carrier (A ⊗[F] A)).toLinearMap
    ext m
    have hc : TensorProduct.assoc F M.carrier A A (γ.rTensor A (γ m)) =
        ((TensorProduct.comm F A A).toLinearMap ∘ₗ Coalgebra.comul (R := F) (A := A)).lTensor
          M.carrier (γ m) := M.coassoc_apply m
    have h1 : ∀ z : M.carrier ⊗[F] A,
        TensorProduct.assoc F A A M.carrier
            ((Coalgebra.comul (R := F) (A := A)).rTensor M.carrier (c z)) =
          σ (((TensorProduct.comm F A A).toLinearMap ∘ₗ
            Coalgebra.comul (R := F) (A := A)).lTensor M.carrier z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a =>
        simp only [c, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.comp_apply]
        induction Coalgebra.comul (R := F) (A := A) a using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
        | tmul a b => simp [σ]
    have h2 : ∀ z : M.carrier ⊗[F] A, (c.toLinearMap ∘ₗ γ).lTensor A (c z) =
        σ (TensorProduct.assoc F M.carrier A A (γ.rTensor A z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a =>
        simp only [c, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.comp_apply, LinearEquiv.coe_coe]
        induction γ x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
        | tmul x b => simp [σ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 ⊢
    rw [h1, h2, hc]
  · ext m
    have hc : (Coalgebra.counit (R := F) (A := A)).lTensor M.carrier (γ m) = m ⊗ₜ[F] (1 : F) :=
      M.counit_apply m
    have h1 : ∀ z : M.carrier ⊗[F] A, TensorProduct.lid F M.carrier
        ((Coalgebra.counit (R := F) (A := A)).rTensor M.carrier (c z)) =
          TensorProduct.rid F M.carrier
            ((Coalgebra.counit (R := F) (A := A)).lTensor M.carrier z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a => simp [c]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [h1, hc, TensorProduct.rid_tmul, one_smul]

/-- Every left comodule arises in this way from a right comodule over the co-opposite. -/
theorem exists_cop_of_comodCat (P : ComodCat.{u} F A) :
    ∃ (M : Comod.{u, u, u} F (Hopf.Cop F A)) (e : M.carrier ≃ₗ[F] P.carrier),
      ∀ m, P.comodule.coact (e m) =
        e.toLinearMap.lTensor A (TensorProduct.comm F M.carrier A (M.coact m)) := by
  let c : A ⊗[F] P.carrier ≃ₗ[F] P.carrier ⊗[F] A := TensorProduct.comm F A P.carrier
  let ρ : P.carrier →ₗ[F] A ⊗[F] P.carrier := P.comodule.coact
  let γ : P.carrier →ₗ[F] P.carrier ⊗[F] A := c.toLinearMap ∘ₗ ρ
  refine ⟨{ carrier := P.carrier, coact := γ, coassoc := ?_, counit := ?_ },
    LinearEquiv.refl F P.carrier, fun m => ?_⟩
  · let τ : A ⊗[F] (A ⊗[F] P.carrier) →ₗ[F] P.carrier ⊗[F] (A ⊗[F] A) :=
      (TensorProduct.assoc F P.carrier A A).toLinearMap ∘ₗ c.toLinearMap.rTensor A ∘ₗ
        (TensorProduct.comm F A (A ⊗[F] P.carrier)).toLinearMap
    have h1 : ∀ z : A ⊗[F] P.carrier, TensorProduct.assoc F P.carrier A A (γ.rTensor A (c z)) =
        τ (ρ.lTensor A z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a x => simp [τ, γ, c]
    have h2 : ∀ z : A ⊗[F] P.carrier,
        τ (TensorProduct.assoc F A A P.carrier
          ((Coalgebra.comul (R := F) (A := A)).rTensor P.carrier z)) =
          ((TensorProduct.comm F A A).toLinearMap ∘ₗ Coalgebra.comul (R := F) (A := A)).lTensor
            P.carrier (c z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a x =>
        simp only [c, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.comp_apply]
        induction Coalgebra.comul (R := F) (A := A) a using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
        | tmul a b => simp [τ, c]
    refine LinearMap.ext fun m => ?_
    exact (h1 (ρ m)).trans ((congrArg τ (LinearMap.congr_fun P.comodule.coassoc m).symm).trans
      (h2 (ρ m)))
  · refine LinearMap.ext fun m => ?_
    have hc : TensorProduct.lid F P.carrier
        ((Coalgebra.counit (R := F) (A := A)).rTensor P.carrier (ρ m)) = m :=
      LinearMap.congr_fun P.comodule.counit_coact m
    show (Coalgebra.counit (R := F) (A := A)).lTensor P.carrier (c (ρ m)) = m ⊗ₜ[F] (1 : F)
    apply (TensorProduct.rid F P.carrier).injective
    rw [TensorProduct.rid_tmul, one_smul]
    refine Eq.trans ?_ hc
    induction ρ m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => simp [c]
  · show ρ m = (LinearMap.id).lTensor A (TensorProduct.comm F P.carrier A (c (ρ m)))
    rw [LinearMap.lTensor_id, LinearMap.id_apply]
    exact ((TensorProduct.comm F A P.carrier).symm_apply_apply (ρ m)).symm

/-- The link with right comodules, for any bialgebra: if left comodules have the flipped
coactions of right comodules over the co-opposite, then their tensor product has the flipped
coaction of the tensor product of right comodules over the co-opposite. -/
theorem coact_tensor_eq_cop (M N : Comod.{u, u, u} F (Hopf.Cop F A))
    (ρM : LeftComodule F A M.carrier) (ρN : LeftComodule F A N.carrier)
    (hM : ∀ m, ρM.coact m = TensorProduct.comm F M.carrier A (M.coact m))
    (hN : ∀ n, ρN.coact n = TensorProduct.comm F N.carrier A (N.coact n))
    (m : M.carrier) (n : N.carrier) :
    ((⟨ModuleCat.of F M.carrier, ρM⟩ : ComodCat.{u} F A) ⊗
        ⟨ModuleCat.of F N.carrier, ρN⟩).comodule.coact (m ⊗ₜ n) =
      TensorProduct.comm F (M.carrier ⊗[F] N.carrier) A
        (Comod.tensorCoact M N (m ⊗ₜ n)) := by
  show ComoduleBraiding.mulTensor (ρM.coact m ⊗ₜ ρN.coact n) =
    TensorProduct.comm F (M.carrier ⊗[F] N.carrier) A (Comod.tensorCoact M N (m ⊗ₜ n))
  rw [hM, hN, Comod.tensorCoact_tmul]
  have key : ∀ (u : M.carrier ⊗[F] A) (v : N.carrier ⊗[F] A),
      ComoduleBraiding.mulTensor
          (TensorProduct.comm F M.carrier A u ⊗ₜ TensorProduct.comm F N.carrier A v) =
        TensorProduct.comm F (M.carrier ⊗[F] N.carrier) A
          (Comod.mulTensor F M.carrier N.carrier A (u ⊗ₜ[F] v)) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [add_tmul, map_add, hu, hw]
    | tmul x a =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [tmul_add, map_add, hv, hw]
      | tmul y b => simp [ComoduleBraiding.mulTensor_tmul]
  exact key (M.coact m) (N.coact n)

end RightComodules

end ComodMonoidalSanity

end
