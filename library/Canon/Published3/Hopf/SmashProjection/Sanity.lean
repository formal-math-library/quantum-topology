import Canon.Published3.Hopf.SmashProduct.Sanity
import Canon.Published3.Hopf.SmashProjection
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Tests for the projection of a smash product

The projection is the identity on the group and the counit on the first factor, which consists of
its coinvariants. For the group algebra of a semidirect product it is induced by the projection of
the groups. Smash products for the same action are isomorphic, compatibly with the projections.
-/

namespace Published3.SmashProduct

open Coalgebra Bialgebra MonoidAlgebra
open scoped TensorProduct

variable {k K A Γ : Type*} [CommRing k] [Ring K] [Bialgebra k K] [Ring A] [Bialgebra k A]
  [Group Γ] (S : SmashProduct k K A Γ)

theorem projection_mulElt (g : Γ) (x : K) :
    S.projection (S.mulElt g x) = single g (counit (R := k) x) :=
  S.counitCoeff_mulElt g x

/-- The projection is the identity on the group. -/
theorem projection_elt (g : Γ) : S.projection (S.elt g : A) = single g 1 := by
  simpa [mulElt_apply] using S.projection_mulElt g 1

/-- The projection is the counit on the first factor. -/
theorem projection_incl (x : K) :
    S.projection (S.incl x) = algebraMap k (MonoidAlgebra k Γ) (counit x) := by
  simpa [mulElt_apply] using S.projection_mulElt 1 x

theorem lTensor_projection_comul (g : Γ) (x : K) :
    (S.projection : A →ₗ[k] MonoidAlgebra k Γ).lTensor A (comul (S.mulElt g x)) =
      S.mulElt g x ⊗ₜ single g 1 := by
  have h : (S.projection : A →ₗ[k] MonoidAlgebra k Γ) ∘ₗ S.mulElt g = lsingle g ∘ₗ counit :=
    S.counitCoeff_comp_mulElt g
  rw [comul_mulElt, LinearMap.lTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp, h,
    LinearMap.id_comp, ← LinearMap.comp_id (S.mulElt g), TensorProduct.map_comp,
    LinearMap.comp_apply, ← LinearMap.lTensor, Coalgebra.lTensor_counit_comul]
  simp

/-- The first factor consists of the coinvariants of the projection `π`, the elements `a` with
`(id ⊗ π) Δ(a) = a ⊗ 1`. -/
theorem lTensor_projection_comul_eq_iff (a : A) :
    (S.projection : A →ₗ[k] MonoidAlgebra k Γ).lTensor A (comul a) = a ⊗ₜ 1 ↔
      a ∈ Set.range S.incl := by
  constructor
  · intro h
    let c : MonoidAlgebra k Γ →ₗ[k] k := Finsupp.lapply 1 ∘ₗ (coeffLinearEquiv k).toLinearMap
    let P : A →ₗ[k] A :=
      (S.incl : K →ₗ[k] A) ∘ₗ Finsupp.lapply 1 ∘ₗ S.combination.symm.toLinearMap
    have hP : (TensorProduct.rid k A).toLinearMap ∘ₗ c.lTensor A ∘ₗ
        (S.projection : A →ₗ[k] MonoidAlgebra k Γ).lTensor A ∘ₗ comul = P := by
      refine S.linearMap_ext fun g x => ?_
      simp only [LinearMap.comp_apply, lTensor_projection_comul]
      by_cases hg : g = 1
      · have hx : S.combination.symm (S.incl x) = Finsupp.single 1 x := by
          simpa [mulElt_apply] using S.combination_symm_mulElt 1 x
        simp [c, P, hg, hx, mulElt_apply]
      · simp [c, P, combination_symm_mulElt, hg]
    have := LinearMap.congr_fun hP a
    simp [h, c, one_def] at this
    exact ⟨_, this.symm⟩
  · rintro ⟨x, rfl⟩
    simpa [one_def, mulElt_apply] using S.lTensor_projection_comul 1 x

/-- When the group algebra of a semidirect product `N ⋊ G` is written as the smash product of `k[N]`
with `G`, the projection is induced by the homomorphism `N ⋊ G → G`. -/
theorem projection_semidirectProduct {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (T : SmashProduct k (MonoidAlgebra k N) (MonoidAlgebra k (N ⋊[φ] G)) G)
    (hN : ∀ n, T.incl (single n 1) = single (SemidirectProduct.inl n) 1)
    (hG : ∀ g, (T.elt g : MonoidAlgebra k (N ⋊[φ] G)) = single (SemidirectProduct.inr g) 1) :
    T.projection = mapDomainBialgHom k SemidirectProduct.rightHom := by
  refine BialgHom.coe_linearMap_injective (T.linearMap_ext fun g x => ?_)
  simp only [BialgHom.coe_toLinearMap, projection_mulElt]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, ← hx, ← hy, single_add]
  | single n r =>
    have hr : single n r = r • single n (1 : k) := by simp
    rw [hr, map_smul, map_smul, mulElt_apply, hN, hG, single_mul_single, map_smul]
    simp

/-- Example: the group algebra of a semidirect product `N ⋊ G` is a smash product of `k[N]` with
`G`, for the action of `G` on `N`, and its projection is induced by the homomorphism `N ⋊ G → G`. -/
theorem exists_projection_semidirectProduct {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) :
    ∃ T : SmashProduct k (MonoidAlgebra k N) (MonoidAlgebra k (N ⋊[φ] G)) G,
      (∀ g n, T.action g (single n 1) = single (φ g n) 1) ∧
      (∀ n, T.incl (single n 1) = single (SemidirectProduct.inl n) 1) ∧
      (∀ g, (T.elt g : MonoidAlgebra k (N ⋊[φ] G)) = single (SemidirectProduct.inr g) 1) ∧
      T.projection = mapDomainBialgHom k SemidirectProduct.rightHom := by
  obtain ⟨T, h, hN, hG⟩ := exists_semidirectProduct k φ
  exact ⟨T, h, hN, hG, projection_semidirectProduct φ T hN hG⟩

/-- Two smash products for the same action are isomorphic bialgebras, compatibly with the factors
and the projections. -/
theorem exists_bialgEquiv {B : Type*} [Ring B] [Bialgebra k B] (T : SmashProduct k K B Γ)
    (h : S.action = T.action) :
    ∃ e : A ≃ₐc[k] B, (∀ x, e (S.incl x) = T.incl x) ∧ (∀ g, e (S.elt g : A) = T.elt g) ∧
      ∀ a, T.projection (e a) = S.projection a := by
  let F : A ≃ₗ[k] B := S.combination.symm.trans T.combination
  have hF (g : Γ) (x : K) : F (S.mulElt g x) = T.mulElt g x := by
    simp [F, ← combination_single]
  have hincl (x : K) : F (S.incl x) = T.incl x := by simpa [mulElt_apply] using hF 1 x
  have helt (g : Γ) : F (S.elt g : A) = T.elt g := by simpa [mulElt_apply] using hF g 1
  have hmul (a b : A) : F (a * b) = F a * F b := by
    have : (LinearMap.mul k A).compr₂ F.toLinearMap =
        (LinearMap.mul k B).compl₁₂ F.toLinearMap F.toLinearMap :=
      S.linearMap_ext fun g x => S.linearMap_ext fun g' y => by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearEquiv.coe_coe, mulElt_mul_mulElt, hF, h]
    exact LinearMap.congr_fun₂ this a b
  have hcounit : counit ∘ₗ F.toLinearMap = (counit : A →ₗ[k] k) :=
    S.linearMap_ext fun g x => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hF]
      simp [mulElt_apply]
  have hcomul : TensorProduct.map F.toLinearMap F.toLinearMap ∘ₗ comul = comul ∘ₗ F.toLinearMap :=
    S.linearMap_ext fun g x => by
      have hc : F.toLinearMap ∘ₗ S.mulElt g = T.mulElt g := LinearMap.ext (hF g)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_mulElt, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, hc, LinearEquiv.coe_coe, hF, comul_mulElt]
  refine ⟨BialgEquiv.ofAlgEquiv (AlgEquiv.ofLinearEquiv F (by simpa using hincl 1) hmul)
    (AlgHom.toLinearMap_injective hcounit) (AlgHom.toLinearMap_injective hcomul), hincl, helt,
    fun a => ?_⟩
  · have : (T.projection : B →ₗ[k] MonoidAlgebra k Γ) ∘ₗ F.toLinearMap = S.projection :=
      S.linearMap_ext fun g x => by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hF,
        BialgHom.coe_toLinearMap, projection_mulElt]
    exact LinearMap.congr_fun this a

end Published3.SmashProduct
