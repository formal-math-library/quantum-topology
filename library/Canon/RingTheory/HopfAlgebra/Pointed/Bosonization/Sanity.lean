import Canon.RingTheory.HopfAlgebra.Pointed.Bosonization
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.HopfAlgebra.GroupLike

noncomputable section

open Coalgebra TensorProduct WithConv

namespace BosonizationSanity

section Bosonization

variable {k H R : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
  (Y : YetterDrinfeldModule k H R)

/-- Characterisation (eq. (1.17)): `(r # h)(s # f) = ∑ r (h₍₁₎.s) # h₍₂₎ f` for any Sweedler
representation `Δ h = ∑ h₍₁₎ ⊗ h₍₂₎`.
Catalogue: rt-con-radford-majid-bosonization. -/
theorem smashMul_tmul (r s : R) (h f : H) {ι : Type*} (ℛh : Coalgebra.Repr k h ι) :
    Y.smashMul ((r ⊗ₜ h) ⊗ₜ (s ⊗ₜ f)) =
      ∑ i ∈ ℛh.index, (r * Y.act (ℛh.left i) s) ⊗ₜ[k] (ℛh.right i * f) := by
  simp [YetterDrinfeldModule.smashMul, YetterDrinfeldModule.smashSwap, ← ℛh.eq,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]

variable [Coalgebra k R]

/-- Characterisation: for a braided bialgebra `R`, `h ↦ 1 # h` is comultiplicative,
`Δ(1 # h) = ∑ (1 # h₍₁₎) ⊗ (1 # h₍₂₎)`.
Catalogue: rt-con-radford-majid-bosonization. -/
theorem bosonizationComul_one_tmul (hY : Y.IsBraidedBialgebra) (h : H) {ι : Type*}
    (ℛh : Coalgebra.Repr k h ι) :
    Y.bosonizationComul (1 ⊗ₜ h) =
      ∑ i ∈ ℛh.index, ((1 : R) ⊗ₜ[k] ℛh.left i) ⊗ₜ[k] ((1 : R) ⊗ₜ[k] ℛh.right i) := by
  simp [YetterDrinfeldModule.bosonizationComul, hY.comul_one, hY.isAlgebra.coact_one, ← ℛh.eq,
    TensorProduct.tmul_sum, map_sum]

/-- Characterisation: a primitive `r` of a braided bialgebra `R` with coaction `δ(r) = g ⊗ r`
becomes the `(1, g)`-skew-primitive `Δ(r # 1) = (r # 1) ⊗ (1 # 1) + (1 # g) ⊗ (r # 1)` of `R # H`.
Catalogue: rt-con-radford-majid-bosonization. -/
theorem bosonizationComul_tmul_one (hY : Y.IsBraidedBialgebra) {r : R} {g : H}
    (hr : comul (R := k) r = r ⊗ₜ 1 + 1 ⊗ₜ r) (hδ : Y.coact r = g ⊗ₜ r) :
    Y.bosonizationComul (r ⊗ₜ 1) =
      (r ⊗ₜ[k] (1 : H)) ⊗ₜ[k] ((1 : R) ⊗ₜ[k] (1 : H)) +
        ((1 : R) ⊗ₜ[k] g) ⊗ₜ[k] (r ⊗ₜ[k] (1 : H)) := by
  simp [YetterDrinfeldModule.bosonizationComul, hr, hδ, hY.isAlgebra.coact_one,
    Algebra.TensorProduct.one_def, TensorProduct.add_tmul]

end Bosonization

section Twist

variable {k H R : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
  (Y : YetterDrinfeldModule k H R)

/-- Characterisation (eq. (2.11)) on homogeneous elements: if `δ(x) = g ⊗ x` and `δ(y) = f ⊗ y`
then `x ·_σ y = σ(g, f) xy` (first argument from `x`).
Catalogue: rt-con-twisted-braided-hopf-algebra-r-obtained-twisting-bosonizatio. -/
theorem cocycleTwistMul_tmul_of_coact (σ : (WithConv (H ⊗[k] H →ₗ[k] k))ˣ) {x y : R} {g f : H}
    (hx : Y.coact x = g ⊗ₜ x) (hy : Y.coact y = f ⊗ₜ y) :
    Y.cocycleTwistMul σ (x ⊗ₜ y) = σ.val.ofConv (g ⊗ₜ f) • (x * y) := by
  simp [YetterDrinfeldModule.cocycleTwistMul, hx, hy]

/-- Degenerate case: the trivial cocycle `σ = ε ⊗ ε` (the unit of the convolution algebra) gives
back the product of `R`, `x ·₁ y = xy`.
Catalogue: rt-con-twisted-braided-hopf-algebra-r-obtained-twisting-bosonizatio. -/
theorem cocycleTwistMul_one (x y : R) : Y.cocycleTwistMul 1 (x ⊗ₜ y) = x * y := by
  have key : (TensorProduct.lid k R).toLinearMap ∘ₗ
      map (1 : (WithConv (H ⊗[k] H →ₗ[k] k))ˣ).val.ofConv (LinearMap.mul' k R) ∘ₗ
        (tensorTensorTensorComm k H R H R).toLinearMap =
      LinearMap.mul' k R ∘ₗ
        map ((TensorProduct.lid k R).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor R)
          ((TensorProduct.lid k R).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor R) := by
    ext h a h' b
    simp [smul_smul, Algebra.smul_mul_assoc, mul_comm]
  have hx := LinearMap.congr_fun Y.counit_coact x
  have hy := LinearMap.congr_fun Y.counit_coact y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  calc Y.cocycleTwistMul 1 (x ⊗ₜ y)
      = (LinearMap.mul' k R ∘ₗ
          map ((TensorProduct.lid k R).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor R)
            ((TensorProduct.lid k R).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor R))
          (map Y.coact Y.coact (x ⊗ₜ y)) := by
        rw [← key]; rfl
    _ = x * y := by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hx, hy, LinearMap.mul'_apply]

end Twist

section Projection

variable {k : Type*} [CommSemiring k]

/-- A bialgebra map between Hopf algebras commutes with the antipodes (both `f ∘ S` and
`S ∘ f` are convolution inverses of `f`). -/
theorem bialgHom_antipode {A B : Type*} [Semiring A] [Semiring B] [HopfAlgebra k A]
    [HopfAlgebra k B] (f : A →ₐc[k] B) (a : A) :
    f (HopfAlgebra.antipode k a) = HopfAlgebra.antipode k (f a) := by
  have hl : toConv ((f : A →ₗ[k] B) ∘ₗ HopfAlgebra.antipode k) * toConv (f : A →ₗ[k] B) = 1 := by
    have h := LinearMap.algHom_comp_convMul_distrib (f : A →ₐ[k] B)
      (toConv (HopfAlgebra.antipode k)) (toConv (LinearMap.id : A →ₗ[k] A))
    simp only [LinearMap.antipode_mul_id, LinearMap.comp_id] at h
    change toConv ((f : A →ₐ[k] B).toLinearMap ∘ₗ HopfAlgebra.antipode k) *
      toConv (f : A →ₐ[k] B).toLinearMap = 1
    apply WithConv.ofConv_injective
    rw [WithConv.ofConv_toConv, ← h]
    ext x
    simp [AlgHomClass.commutes]
  have hr : toConv (f : A →ₗ[k] B) * toConv (HopfAlgebra.antipode k ∘ₗ (f : A →ₗ[k] B)) = 1 := by
    have h := LinearMap.convMul_comp_coalgHom_distrib (toConv (LinearMap.id : B →ₗ[k] B))
      (toConv (HopfAlgebra.antipode k)) (f : A →ₗc[k] B)
    simp only [LinearMap.id_mul_antipode, LinearMap.id_comp] at h
    change toConv (f : A →ₗc[k] B).toLinearMap *
      toConv (HopfAlgebra.antipode k ∘ₗ (f : A →ₗc[k] B).toLinearMap) = 1
    apply WithConv.ofConv_injective
    rw [WithConv.ofConv_toConv, ← h]
    ext x
    simp
  exact LinearMap.congr_fun (congrArg WithConv.ofConv (left_inv_eq_right_inv hl hr)) a

variable {A H : Type*} [Semiring A] [Semiring H] [HopfAlgebra k A] [HopfAlgebra k H]

/-- Characterisation: `ϑ` fixes the coinvariants, `ϑ(r) = r` for `r ∈ A^{co π}` (so `ϑ` is onto
`R` once it lands in `R`).
Catalogue: rt-con-projection-map-r. -/
theorem coinvariantsProjection_apply_of_mem (π : A →ₐc[k] H) (ι : H →ₐc[k] A) {r : A}
    (hr : r ∈ π.coinvariants) : π.coinvariantsProjection ι r = r := by
  rw [BialgHom.mem_coinvariants] at hr
  have hr' : (π : A →ₗ[k] H).lTensor A (comul r) = r ⊗ₜ 1 := hr
  have key : (ι : H →ₗ[k] A) ∘ₗ (π : A →ₗ[k] H) ∘ₗ HopfAlgebra.antipode k =
      ((ι : H →ₗ[k] A) ∘ₗ HopfAlgebra.antipode k) ∘ₗ (π : A →ₗ[k] H) := by
    ext x; simp [bialgHom_antipode]
  calc π.coinvariantsProjection ι r
      = LinearMap.mul' k A ((((ι : H →ₗ[k] A) ∘ₗ HopfAlgebra.antipode k).lTensor A)
          ((π : A →ₗ[k] H).lTensor A (comul r))) := by
        rw [← LinearMap.comp_apply (LinearMap.lTensor A _), ← LinearMap.lTensor_comp, ← key]; rfl
    _ = r := by rw [hr']; simp

/-- Characterisation: `ϑ` kills the group-likes coming from `H`: if `a` is group-like and
`ιπ(a) = a` then `ϑ(a) = a ιπ(S a) = 1`.
Catalogue: rt-con-projection-map-r. -/
theorem coinvariantsProjection_apply_of_isGroupLikeElem (π : A →ₐc[k] H) (ι : H →ₐc[k] A) {a : A}
    (ha : IsGroupLikeElem k a) (hfix : ι (π a) = a) : π.coinvariantsProjection ι a = 1 := by
  have h : a * ι (π (HopfAlgebra.antipode k a)) = 1 := by
    calc a * ι (π (HopfAlgebra.antipode k a)) = ι (π a) * ι (π (HopfAlgebra.antipode k a)) := by
          rw [hfix]
      _ = 1 := by rw [← map_mul, ← map_mul, ha.mul_antipode_cancel, map_one, map_one]
  simpa [BialgHom.coinvariantsProjection, ha.comul_eq_tmul_self] using h

end Projection

section Diagram

variable {k G : Type*} [Field k] [Ring G] [HopfAlgebra k G] (𝒢 : ℕ → Submodule k G)
  [GradedBialgebra 𝒢]

/-- The degree-zero projection kills elements of positive degree. -/
theorem proj_zero_of_mem_succ {x : G} {n : ℕ} (hx : x ∈ 𝒢 (n + 1)) :
    GradedAlgebra.proj 𝒢 0 x = 0 := by
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒢 hx (Nat.succ_ne_zero n)]

/-- The degree-zero projection fixes elements of degree zero. -/
theorem proj_zero_of_mem_zero {x : G} (hx : x ∈ 𝒢 0) : GradedAlgebra.proj 𝒢 0 x = x := by
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒢 hx]

/-- Characterisation: a homogeneous element of positive degree with `Δx = x ⊗ 1 + g ⊗ x` (as the
elements of `R(1)` in the source) lies in the diagram `R` (right coinvariants).
Catalogue: rt-def-diagram-pointed-hopf-algebra. -/
theorem mem_diagram_of_comul_eq {x g : G} {n : ℕ} (hx : x ∈ 𝒢 (n + 1))
    (hΔ : comul (R := k) x = x ⊗ₜ 1 + g ⊗ₜ x) : x ∈ GradedBialgebra.diagram 𝒢 := by
  rw [GradedBialgebra.diagram, LinearMap.mem_eqLocus]
  simp [hΔ, proj_zero_of_mem_succ 𝒢 hx,
    proj_zero_of_mem_zero 𝒢 (SetLike.GradedOne.one_mem (A := 𝒢))]

/-- Non-instance: a group-like element of degree `0` lies in the diagram only if it is `1`
(`R ∩ G(0) = k1`).
Catalogue: rt-def-diagram-pointed-hopf-algebra. -/
theorem eq_one_of_isGroupLikeElem_mem_diagram {g : G} (hg : IsGroupLikeElem k g) (h0 : g ∈ 𝒢 0)
    (hR : g ∈ GradedBialgebra.diagram 𝒢) : g = 1 := by
  rw [GradedBialgebra.diagram, LinearMap.mem_eqLocus] at hR
  simp only [LinearMap.comp_apply, hg.comul_eq_tmul_self, LinearMap.lTensor_tmul,
    proj_zero_of_mem_zero 𝒢 h0, LinearMap.flip_apply, TensorProduct.mk_apply] at hR
  have := congrArg ((TensorProduct.lid k G) ∘ (counit (R := k) (A := G)).rTensor G) hR
  simpa [hg.counit_eq_one] using this

/-- Characterisation: for `x ∈ V` with `Δx = x ⊗ 1 + g ⊗ x`, `g ∈ G(0)` group-like,
`c(x ⊗ y) = g y S(g) ⊗ x = (g · y) ⊗ x`.
Catalogue: rt-def-infinitesimal-braiding. -/
theorem infinitesimalBraiding_tmul {x y : GradedBialgebra.diagramDegreeOne 𝒢} {g : G}
    (hg : IsGroupLikeElem k g) (h0 : g ∈ 𝒢 0)
    (hΔ : comul (R := k) (x : G) = (x : G) ⊗ₜ 1 + g ⊗ₜ (x : G)) :
    GradedBialgebra.infinitesimalBraiding 𝒢 (x ⊗ₜ y) =
      (g * ((y : G) * HopfAlgebra.antipode k g)) ⊗ₜ (x : G) := by
  have hx1 : (x : G) ∈ 𝒢 (0 + 1) := x.2.2
  simp [GradedBialgebra.infinitesimalBraiding, HopfAlgebra.adjointRepresentation, hΔ,
    hg.comul_eq_tmul_self, proj_zero_of_mem_succ 𝒢 hx1, proj_zero_of_mem_zero 𝒢 h0]

/-- Characterisation: on a primitive `x ∈ V` (`g = 1`) the infinitesimal braiding is the flip,
`c(x ⊗ y) = y ⊗ x`.
Catalogue: rt-def-infinitesimal-braiding. -/
theorem infinitesimalBraiding_tmul_of_primitive {x y : GradedBialgebra.diagramDegreeOne 𝒢}
    (hΔ : comul (R := k) (x : G) = (x : G) ⊗ₜ 1 + 1 ⊗ₜ (x : G)) :
    GradedBialgebra.infinitesimalBraiding 𝒢 (x ⊗ₜ y) = (y : G) ⊗ₜ (x : G) := by
  rw [infinitesimalBraiding_tmul 𝒢 IsGroupLikeElem.one SetLike.GradedOne.one_mem hΔ]
  simp

/-- Degenerate case: if `G(1) = 0` then `V = 0` and the rank is `0`.
Catalogue: rt-def-rank-pointed-hopf-algebra. -/
theorem rank_eq_zero_of_eq_bot (h : 𝒢 1 = ⊥) : GradedBialgebra.rank 𝒢 = 0 := by
  have hV : GradedBialgebra.diagramDegreeOne 𝒢 = ⊥ := by
    rw [GradedBialgebra.diagramDegreeOne, h, inf_bot_eq]
  rw [GradedBialgebra.rank, hV, rank_bot]

/-- Characterisation: `V = R(1)` is a subspace of the diagram, so the rank is at most `dim R`.
Catalogue: rt-def-rank-pointed-hopf-algebra. -/
theorem rank_le_rank_diagram :
    GradedBialgebra.rank 𝒢 ≤ Module.rank k (GradedBialgebra.diagram 𝒢) :=
  Submodule.rank_mono inf_le_left

/-- Characterisation: a nonzero `x ∈ G(1)` with `Δx = x ⊗ 1 + g ⊗ x` makes the rank positive.
Catalogue: rt-def-rank-pointed-hopf-algebra. -/
theorem rank_pos_of_comul_eq {x g : G} (hx : x ∈ 𝒢 1) (hx0 : x ≠ 0)
    (hΔ : comul (R := k) x = x ⊗ₜ 1 + g ⊗ₜ x) : 0 < GradedBialgebra.rank 𝒢 := by
  have hR : x ∈ GradedBialgebra.diagram 𝒢 := mem_diagram_of_comul_eq 𝒢 (n := 0) hx hΔ
  exact rank_pos_iff_exists_ne_zero.2
    ⟨⟨x, hR, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩

end Diagram

/-- A group algebra `k[G]` is generated in degree one (by its group-likes).
Catalogue: rt-def-generated-degree-one. -/
theorem isGeneratedInDegreeOne_monoidAlgebra (k G : Type*) [CommSemiring k] [Monoid G] :
    Bialgebra.IsGeneratedInDegreeOne k (MonoidAlgebra k G) := by
  rw [Bialgebra.IsGeneratedInDegreeOne, eq_top_iff]
  rintro x -
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single g r =>
    have h : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) := by simp
    rw [h]
    have hg : IsGroupLikeElem k (MonoidAlgebra.single g (1 : k)) :=
      MonoidAlgebra.isGroupLikeElem_single_one g
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ hg)) r

/-- The symmetric algebra `S(M)` (with `M` primitive) is generated in degree one, by the
`(1, 1)`-skew-primitives `ι(m)`.
Catalogue: rt-def-generated-degree-one. -/
theorem isGeneratedInDegreeOne_symmetricAlgebra (k M : Type*) [CommSemiring k] [AddCommMonoid M]
    [Module k M] : Bialgebra.IsGeneratedInDegreeOne k (SymmetricAlgebra k M) := by
  rw [Bialgebra.IsGeneratedInDegreeOne, eq_top_iff]
  rintro a -
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι m =>
    refine Algebra.subset_adjoin (Or.inr (Set.mem_iUnion₂.2 ⟨1, 1, ?_⟩))
    rw [SetLike.mem_coe, Coalgebra.mem_skewPrimitive, IsSkewPrimitiveElem]
    simp [add_comm]
  | mul a b ha hb => exact mul_mem ha hb
  | add a b ha hb => exact add_mem ha hb

/-- Non-instance: a bialgebra generated in degree one whose only group-like is `1` and which has no
nonzero skew-primitives is `k·1`, `(⊤ : Subalgebra k A) = ⊥` (so e.g. `k^G` for a perfect group
`G ≠ 1` over `ℂ` is not generated in degree one).
Catalogue: rt-def-generated-degree-one. -/
theorem eq_bot_of_isGeneratedInDegreeOne {k A : Type*} [CommSemiring k] [Semiring A]
    [Bialgebra k A] (hA : Bialgebra.IsGeneratedInDegreeOne k A)
    (hG : ∀ a : A, IsGroupLikeElem k a → a = 1)
    (hP : ∀ (g h : GroupLike k A) (x : A), IsSkewPrimitiveElem k g h x → x = 0) :
    (⊤ : Subalgebra k A) = ⊥ := by
  rw [eq_bot_iff, ← hA, Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · rw [hG x hx]; exact one_mem _
  · obtain ⟨g, h, hx⟩ := Set.mem_iUnion₂.1 hx
    rw [SetLike.mem_coe, Coalgebra.mem_skewPrimitive] at hx
    rw [hP g h x hx]; exact zero_mem _

end BosonizationSanity
