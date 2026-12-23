import Canon.Other.Proofs.QuantumGroup.IntegralRepresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Restriction
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Torsion.Free

/-!
# The standard braiding is triangular

The standard braiding sends `w ⊗ x`, for `x` of weight `l`, to `x ⊗ q^(B(ν, l)) w`, for `w` of
weight `ν`, up to tensors whose left factor has a lower weight. This is read off the highest weight
vectors and propagates along the `F i`.

## Main definitions

* `Canon.WeightRepresentation.IsGeneratedUnderF`: a submodule lies in every saturated submodule
  that contains a vector and is stable under the `F i`.

## Main statements

* `Canon.RepQFd.highProj_braiding_of_mem`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

namespace WeightRepresentation

universe u

variable {S : Type u} [CommRing S] {q : Sˣ} (V : WeightRepresentation R q)

/-- The projection on the weights at which a functional is at least `c`. -/
def highProj (f : X →ₗ[ℤ] ℤ) (c : ℤ) : Module.End S V.space :=
  V.weightScalar fun μ => if c ≤ f μ then 1 else 0

theorem highProj_apply (f : X →ₗ[ℤ] ℤ) (c : ℤ) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.highProj f c v = if c ≤ f μ then v else 0 := by
  simp only [highProj, V.weightScalar_apply _ hv]
  split_ifs <;> simp

theorem highProj_mul_highProj {f : X →ₗ[ℤ] ℤ} {c c' : ℤ} (h : c' ≤ c) :
    V.highProj f c * V.highProj f c' = V.highProj f c :=
  V.ext_weight fun μ v hv => by
    rw [Module.End.mul_apply, V.highProj_apply f c' hv]
    split_ifs with h'
    · rfl
    · rw [map_zero, V.highProj_apply f c hv, if_neg (fun e => h' (h.trans e))]

theorem highProj_mul_Kinv (f : X →ₗ[ℤ] ℤ) (c : ℤ) (i : I) :
    V.highProj f c * V.Kinv i = V.Kinv i * V.highProj f c :=
  V.ext_weight fun μ v hv => by
    simp only [Module.End.mul_apply, V.highProj_apply f c hv, V.Kinv_apply i hv, map_smul]
    split_ifs <;> simp [V.Kinv_apply i hv]

theorem highProj_mul_F_mul_highProj (f : X →ₗ[ℤ] ℤ) (c : ℤ) {i : I} (hi : 0 ≤ f (R.root i)) :
    V.highProj f c * V.F i * V.highProj f c = V.highProj f c * V.F i :=
  V.ext_weight fun μ v hv => by
    simp only [Module.End.mul_apply, V.highProj_apply f c hv]
    split_ifs with h
    · rfl
    · rw [map_zero, map_zero, V.highProj_apply f c (V.F_mem i μ v hv), if_neg]
      rw [map_sub]
      omega

/-- The vectors whose weight components lie in a submodule. -/
def componentsIn (N : Submodule S V.space) : Submodule S V.space :=
  ⨅ μ, N.comap (V.weightProj μ)

theorem mem_componentsIn {N : Submodule S V.space} {v : V.space} :
    v ∈ V.componentsIn N ↔ ∀ μ, V.weightProj μ v ∈ N := by
  simp [componentsIn]

theorem componentsIn_le (N : Submodule S V.space) : V.componentsIn N ≤ N := fun v hv => by
  obtain ⟨s, hs⟩ := V.exists_weights
  have e := LinearMap.congr_fun (V.sum_weightProj hs) v
  simp only [LinearMap.sum_apply, Module.End.one_apply] at e
  rw [← e]
  exact N.sum_mem fun μ _ => V.mem_componentsIn.1 hv μ

theorem mem_componentsIn_of_mem {N : Submodule S V.space} {μ : X} {v : V.space}
    (hv : v ∈ V.weightSpace μ) (hN : v ∈ N) : v ∈ V.componentsIn N :=
  V.mem_componentsIn.2 fun ν => by
    rcases eq_or_ne μ ν with rfl | h
    · rwa [V.weightProj_self hv]
    · rw [V.weightProj_ne h hv]
      exact N.zero_mem

theorem F_mem_componentsIn {N : Submodule S V.space} (i : I)
    (h : ∀ μ, ∀ v ∈ V.weightSpace μ, v ∈ N → V.F i v ∈ N) {v : V.space}
    (hv : v ∈ V.componentsIn N) : V.F i v ∈ V.componentsIn N :=
  V.mem_componentsIn.2 fun ν => by
    have e := LinearMap.congr_fun (V.weightProj_mul_F i (ν + R.root i)) v
    simp only [Module.End.mul_apply, add_sub_cancel_right] at e
    rw [e]
    exact h _ _ (V.weightProj_mem _ v) (V.mem_componentsIn.1 hv _)

theorem mem_componentsIn_of_smul_mem {N : Submodule S V.space}
    (hN : ∀ (c : S) (v : V.space), c ≠ 0 → c • v ∈ N → v ∈ N) {c : S} {v : V.space} (hc : c ≠ 0)
    (hv : c • v ∈ V.componentsIn N) : v ∈ V.componentsIn N :=
  V.mem_componentsIn.2 fun μ => hN c _ hc (by
    rw [← map_smul]
    exact V.mem_componentsIn.1 hv μ)

/-- The submodule `N` lies in every saturated submodule that contains `v₀` and is stable under
every `F i`: over the field of fractions `v₀` generates it under the `F i`. -/
def IsGeneratedUnderF (v₀ : V.space) (N : Submodule S V.space) : Prop :=
  ∀ U : Submodule S V.space, v₀ ∈ U → (∀ i, ∀ v ∈ U, V.F i v ∈ U) →
    (∀ (c : S) (v : V.space), c ≠ 0 → c • v ∈ U → v ∈ U) → N ≤ U

/-- To prove a property of all weight components of the vectors of a generated submodule, it is
enough that the property holds at the generator and passes along each `F i`. -/
theorem IsGeneratedUnderF.le_componentsIn {v₀ : V.space} {N M : Submodule S V.space}
    (hgen : V.IsGeneratedUnderF v₀ N) {μ : X} (hv₀ : v₀ ∈ V.weightSpace μ) (h₀ : v₀ ∈ M)
    (hF : ∀ i ν, ∀ v ∈ V.weightSpace ν, v ∈ M → V.F i v ∈ M)
    (hsat : ∀ (c : S) (v : V.space), c ≠ 0 → c • v ∈ M → v ∈ M) : N ≤ V.componentsIn M :=
  hgen _ (V.mem_componentsIn_of_mem hv₀ h₀) (fun i _ hv => V.F_mem_componentsIn i (hF i) hv)
    fun _ _ hc hv => V.mem_componentsIn_of_smul_mem hsat hc hv

end WeightRepresentation

namespace RepQFd

open WeightRepresentation

variable {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} [BraidedCategory (RepQFd R d)]

/-- The braiding as a linear map. -/
abbrev braidingLinearMap (V W : RepQFd R d) :
    V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space →ₗ[ℤ[T;T⁻¹]] W.obj.space ⊗[ℤ[T;T⁻¹]] V.obj.space :=
  (β_ V W).hom.hom.toLinearMap

omit [BraidedCategory (RepQFd R d)] in
theorem KValue_eq (hb : R.IsBraidingForm d b) (i : I) (l : X) :
    KValue R (rootVariable ^ d) i l = rootVariable ^ b (R.root i) l := by
  rw [KValue, ← pow_mul, hb.root_left, ← zpow_natCast, ← zpow_mul]
  push_cast
  ring_nf

variable (b) in
/-- The operator `w ↦ q^(B(ν, l)) w` on vectors of weight `ν`. -/
def weightPower (W : RepQFd R d) (l : X) : Module.End ℤ[T;T⁻¹] W.obj.space :=
  W.obj.weightScalar fun ν => ((rootVariable ^ b ν l : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])

variable (b) in
/-- The vectors `w` for which the braiding of `w ⊗ x`, `x` of any weight `l`, is `x ⊗ q^(B(ν, l)) w`
up to left weights at which `f` is below its value at `l`. -/
def triangularVectors (f : X →ₗ[ℤ] ℤ) (W V : RepQFd R d) :
    Submodule ℤ[T;T⁻¹] W.obj.space :=
  ⨅ (l : X), ⨅ x : V.obj.weightSpace l,
    LinearMap.eqLocus
      (TensorProduct.map (V.obj.highProj f (f l)) LinearMap.id ∘ₗ braidingLinearMap W V ∘ₗ
        (TensorProduct.mk ℤ[T;T⁻¹] W.obj.space V.obj.space).flip x.1)
      (TensorProduct.mk ℤ[T;T⁻¹] V.obj.space W.obj.space x.1 ∘ₗ weightPower b W l)

theorem mem_triangularVectors {f : X →ₗ[ℤ] ℤ} {W V : RepQFd R d} {w : W.obj.space} :
    w ∈ triangularVectors b f W V ↔ ∀ l, ∀ x ∈ V.obj.weightSpace l,
      TensorProduct.map (V.obj.highProj f (f l)) LinearMap.id
        (braidingLinearMap W V (w ⊗ₜ x)) = x ⊗ₜ weightPower b W l w := by
  simp [triangularVectors]

variable (hb : R.IsBraidingForm d b) (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b)
  {f : X →ₗ[ℤ] ℤ} {W V : RepQFd R d}

include hbr in
/-- Highest weight vectors are triangular. -/
theorem mem_triangularVectors_of_highest {μ : X} {w : W.obj.space}
    (hw : w ∈ W.obj.weightSpace μ) (hE : ∀ i, W.obj.E i w = 0) :
    w ∈ triangularVectors b f W V :=
  mem_triangularVectors.2 fun l x hx => by
    rw [braidingLinearMap, hbr.braiding_tmul W V μ l w hw hE x hx, map_smul, TensorProduct.map_tmul,
      V.obj.highProj_apply f _ hx, if_pos le_rfl, weightPower, W.obj.weightScalar_apply _ hw,
      TensorProduct.tmul_smul]
    rfl

include hb in
/-- An `F i` passes the triangularity on. -/
theorem F_mem_triangularVectors (hf : ∀ i, 0 < f (R.root i)) {μ : X} {w : W.obj.space}
    (hw : w ∈ W.obj.weightSpace μ) (h : w ∈ triangularVectors b f W V) (i : I) :
    W.obj.F i w ∈ triangularVectors b f W V := mem_triangularVectors.2 fun l x hx => by
  set P := V.obj.highProj f (f l)
  have hh := mem_triangularVectors.1 h
  have e₁ : W.obj.tensorF V.obj i (w ⊗ₜ x) =
      W.obj.F i w ⊗ₜ x + W.obj.Kinv i w ⊗ₜ V.obj.F i x := W.obj.tensorF_tmul V.obj i w x
  have e₂ : braidingLinearMap W V (W.obj.tensorF V.obj i (w ⊗ₜ x)) =
      V.obj.tensorF W.obj i (braidingLinearMap W V (w ⊗ₜ x)) :=
    (β_ W V).hom.hom.comm_F i (w ⊗ₜ x)
  rw [e₁, map_add, W.obj.Kinv_apply i hw, ← TensorProduct.smul_tmul', map_smul] at e₂
  have e₃ : TensorProduct.map P LinearMap.id (braidingLinearMap W V (w ⊗ₜ V.obj.F i x)) = 0 := by
    have hl : f (l - R.root i) ≤ f l := by
      rw [map_sub]
      linarith [hf i]
    have e : TensorProduct.map P (LinearMap.id : _ →ₗ[ℤ[T;T⁻¹]] W.obj.space) =
        TensorProduct.map P LinearMap.id ∘ₗ
          TensorProduct.map (V.obj.highProj f (f (l - R.root i))) LinearMap.id := by
      rw [← TensorProduct.map_comp, LinearMap.id_comp, ← Module.End.mul_eq_comp,
        V.obj.highProj_mul_highProj hl]
    rw [e, LinearMap.comp_apply, hh _ _ (V.obj.F_mem i l x hx), TensorProduct.map_tmul,
      V.obj.highProj_apply f _ (V.obj.F_mem i l x hx), if_neg, TensorProduct.zero_tmul]
    rw [map_sub]
    linarith [hf i]
  have e₄ : ∀ t, TensorProduct.map P LinearMap.id (V.obj.tensorF W.obj i t) =
      TensorProduct.map P LinearMap.id (V.obj.tensorF W.obj i
        (TensorProduct.map P LinearMap.id t)) :=
    fun t => by
    refine LinearMap.congr_fun (f := TensorProduct.map P LinearMap.id ∘ₗ V.obj.tensorF W.obj i)
      (g := TensorProduct.map P LinearMap.id ∘ₗ V.obj.tensorF W.obj i ∘ₗ
        TensorProduct.map P LinearMap.id) (TensorProduct.ext' fun y z => ?_) t
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, tensorF_tmul, map_add,
      LinearMap.id_apply]
    simp only [← Module.End.mul_apply, P, ← V.obj.highProj_mul_Kinv]
    simp only [← mul_assoc, V.obj.highProj_mul_highProj le_rfl,
      V.obj.highProj_mul_F_mul_highProj f _ (hf i).le]
  have e₅ := congrArg (TensorProduct.map P LinearMap.id) e₂
  rw [map_add, map_smul, e₃, smul_zero, add_zero, e₄, hh l x hx] at e₅
  rw [e₅, weightPower, W.obj.weightScalar_apply _ hw, TensorProduct.tmul_smul, map_smul, map_smul,
    tensorF_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    V.obj.highProj_apply f _ (V.obj.F_mem i l x hx), if_neg (by rw [map_sub]; linarith [hf i]),
    TensorProduct.zero_tmul, zero_add, V.obj.Kinv_apply i hx, map_smul,
    V.obj.highProj_apply f _ hx, if_pos le_rfl,
    W.obj.weightScalar_apply _ (W.obj.F_mem i μ w hw), LinearMap.id_apply,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← Units.val_mul]
  rw [KValue_eq hb, ← zpow_neg, ← zpow_add, map_sub, LinearMap.sub_apply]
  ring_nf

/-- Triangularity is saturated. -/
theorem mem_triangularVectors_of_smul_mem (c : ℤ[T;T⁻¹]) (w : W.obj.space) (hc : c ≠ 0)
    (h : c • w ∈ triangularVectors b f W V) : w ∈ triangularVectors b f W V :=
  mem_triangularVectors.2 fun l x hx => smul_right_injective _ hc (by
    have := mem_triangularVectors.1 h l x hx
    simpa [TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      map_smul] using this)

include hb hbr in
/-- On a submodule generated by a highest weight vector the standard braiding is triangular. -/
theorem highProj_braiding_of_mem (hf : ∀ i, 0 < f (R.root i)) {μ : X} {w₀ : W.obj.space}
    (hw₀ : w₀ ∈ W.obj.weightSpace μ) (hE : ∀ i, W.obj.E i w₀ = 0)
    {N : Submodule ℤ[T;T⁻¹] W.obj.space} (hgen : W.obj.IsGeneratedUnderF w₀ N) {w : W.obj.space}
    (hw : w ∈ N) {l : X} {x : V.obj.space} (hx : x ∈ V.obj.weightSpace l) :
    TensorProduct.map (V.obj.highProj f (f l)) LinearMap.id
      (braidingLinearMap W V (w ⊗ₜ x)) = x ⊗ₜ weightPower b W l w :=
  mem_triangularVectors.1 (W.obj.componentsIn_le _ (hgen.le_componentsIn (V := W.obj) hw₀
    (mem_triangularVectors_of_highest hbr hw₀ hE)
    (fun i _ _ hv hN => F_mem_triangularVectors hb hf hv hN i)
    mem_triangularVectors_of_smul_mem hw)) l x hx

end RepQFd

end Canon

end
