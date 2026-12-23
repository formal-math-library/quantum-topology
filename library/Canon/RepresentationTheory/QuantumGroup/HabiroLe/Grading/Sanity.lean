import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Grading
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.ZMod.Defs

noncomputable section

open Set QuantumGroup QuantumGroup.GradingGroup
open scoped commutatorElement

namespace QuantumGroup.GradingSanity

/-- A map on generators satisfying the defining relations kills every relator. -/
theorem lift_relations {ι : Type*} (A : Matrix ι ι ℤ) {H : Type*} [Group H] (f : Generator ι → H)
    (h1 : f .v ^ 2 = 1) (h2 : ∀ x, f .v * f x = f x * f .v) (h3 : ∀ i, f (.K i) ^ 2 = 1)
    (h4 : ∀ i j, f (.K i) * f (.K j) = f (.K j) * f (.K i))
    (h5 : ∀ i j, ⁅f (.K i), f (.e j)⁆ = f .v ^ A i j)
    (h6 : ∀ i j, ⁅f (.e i), f (.e j)⁆ = f .v ^ A i j) :
    ∀ r ∈ relations A, FreeGroup.lift f r = 1 := by
  rintro r (((((rfl | ⟨x, rfl⟩) | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) <;>
    simp [map_commutatorElement, FreeGroup.lift_apply_of, commutatorElement_eq_one_iff_mul_comm,
      h1, h2, h3, h4, h5, h6]

/-- The Gram matrix `(2)` of type `A₁`. -/
def A1 : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2

/-- The character of `G(A₁)` with `v̇ ↦ 1 ∈ ℤ/2`, `K̇, ė ↦ 0`. -/
def chiV : GradingGroup A1 →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun x => match x with | .v => .ofAdd 1 | _ => 1) <|
    lift_relations A1 _ (by decide) (fun _ => mul_comm _ _) (by decide) (fun _ _ => mul_comm _ _)
      (by decide) (by decide)

theorem chiV_vDot : chiV (vDot A1) = .ofAdd 1 := PresentedGroup.toGroup.of _
theorem chiV_eDot (i : Fin 1) : chiV (eDot A1 i) = 1 := PresentedGroup.toGroup.of _

theorem vDot_ne_one_A1 : vDot A1 ≠ 1 := fun h => by
  have := congrArg chiV h
  rw [chiV_vDot, map_one chiV] at this
  exact absurd this (by decide)

section Tensor

variable {ι : Type*} {A : Matrix ι ι ℤ} {R U : Type*} (S : Type*) [CommRing R] [CommRing S]
  [Algebra R S] [Ring U] [Algebra S U] [Algebra R U] [IsScalarTower R S U]
  (𝒰 : GradingGroup A → Submodule R U)

/-- `1 ∈ [C(v)]_1` for any `G`-grading with `1 ∈ [U]_1`.
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
theorem one_mem_scalarGradedPiece
    [SetLike.GradedOne fun a : Additive (GradingGroup A) => 𝒰 a.toMul] :
    (1 : S) ∈ scalarGradedPiece S 𝒰 1 := by
  show IsScalarTower.toAlgHom R S U 1 ∈ 𝒰 1
  rw [map_one]
  exact SetLike.GradedOne.one_mem (A := fun a : Additive (GradingGroup A) => 𝒰 a.toMul)

/-- `G^{⊗0} = N` makes no identifications, so `p ↦ ι₀(n)` forces `p = (n, 1)`. -/
theorem eq_of_mk_eq_zero {p : centralSubgroup A × (Fin 0 → GradingGroup A)}
    {n : centralSubgroup A}
    (hp : (QuotientGroup.mk p : TensorPower A 0) = tensorPowerEmbedding A 0 n) : p = (n, 1) := by
  have hp' : (QuotientGroup.mk p : TensorPower A 0) = QuotientGroup.mk (n, 1) := hp
  exact inv_mul_eq_one.1 (Subgroup.mem_bot.1
    (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, _⟩; exact i.elim0) (QuotientGroup.eq.1 hp')))

/-- For `m = 0`: `c · 1 ∈ [U^{⊗0}]_{ι₀(n)}` iff `c ∈ [C(v)]_n` (the `N`-grading of `C(v)`).
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
theorem smul_tprod_mem_tensorPowerGradedPiece_zero_iff (n : centralSubgroup A) (c : S) :
    c • PiTensorProduct.tprod S (isEmptyElim : Fin 0 → U) ∈
      tensorPowerGradedPiece S 𝒰 0 (tensorPowerEmbedding A 0 n) ↔
      c ∈ scalarGradedPiece S 𝒰 n := by
  constructor
  · intro h
    have key : tensorPowerGradedPiece S 𝒰 0 (tensorPowerEmbedding A 0 n) ≤
        (scalarGradedPiece S 𝒰 n).comap ((PiTensorProduct.isEmptyEquiv (R := S)
          (s := fun _ : Fin 0 => U) (Fin 0)).toLinearMap.restrictScalars R) := by
      unfold tensorPowerGradedPiece
      refine iSup₂_le fun p hp => Submodule.span_le.2 ?_
      rintro _ ⟨c', hc', y, -, rfl⟩
      obtain rfl := eq_of_mk_eq_zero hp
      simpa using hc'
    simpa using key h
  · intro hc
    unfold tensorPowerGradedPiece
    exact Submodule.mem_iSup_of_mem (n, 1) <| Submodule.mem_iSup_of_mem rfl <|
      Submodule.subset_span ⟨c, hc, isEmptyElim, fun i => i.elim0, rfl⟩

/-- A pure tensor `y₁ ⊗ ⋯ ⊗ y_m` with `y_i ∈ [U]_{g_i}` lies in `[U^{⊗m}]_{g₁ ⊗ ⋯ ⊗ g_m}`.
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
theorem tprod_mem_tensorPowerGradedPiece
    [SetLike.GradedOne fun a : Additive (GradingGroup A) => 𝒰 a.toMul] {m : ℕ}
    (g : Fin m → GradingGroup A) (y : Fin m → U) (hy : ∀ i, y i ∈ 𝒰 (g i)) :
    PiTensorProduct.tprod S y ∈
      tensorPowerGradedPiece S 𝒰 m (QuotientGroup.mk ((1 : centralSubgroup A), g)) := by
  unfold tensorPowerGradedPiece
  exact Submodule.mem_iSup_of_mem (1, g) <| Submodule.mem_iSup_of_mem rfl <|
    Submodule.subset_span ⟨1, one_mem_scalarGradedPiece S 𝒰, y, hy, (one_smul _ _).symm⟩

/-- For `m = 0`, `[U^{⊗0}]_g = 0` when `g ∉ N`.
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
theorem totalGradedPiece_zero_of_not_mem {g : GradingGroup A} (hg : g ∉ centralSubgroup A) :
    totalGradedPiece S 𝒰 0 g = ⊥ := by
  unfold totalGradedPiece
  refine le_bot_iff.1 <| iSup₂_le fun p hp => ?_
  simp only [List.ofFn_zero, List.prod_nil, mul_one] at hp
  exact absurd (hp ▸ p.1.2) hg

/-- For `m = 0` and `n ∈ N`, the total piece `[U^{⊗0}]_n` is the `N`-graded piece `[C(v)]_n`.
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
theorem totalGradedPiece_zero_of_mem (n : centralSubgroup A) :
    totalGradedPiece S 𝒰 0 n = tensorPowerGradedPiece S 𝒰 0 (tensorPowerEmbedding A 0 n) := by
  unfold totalGradedPiece
  refine le_antisymm (iSup₂_le fun p hp => ?_) (le_iSup₂_of_le (n, 1) (by simp) le_rfl)
  simp only [List.ofFn_zero, List.prod_nil, mul_one] at hp
  obtain rfl : p = (n, 1) := Prod.ext (Subtype.ext hp) (Subsingleton.elim _ _)
  exact le_rfl

/-- A pure tensor with `y_i ∈ [U]_{g_i}` has total degree `g₁ g₂ ⋯ g_m` (in this order).
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
theorem tprod_mem_totalGradedPiece
    [SetLike.GradedOne fun a : Additive (GradingGroup A) => 𝒰 a.toMul] {m : ℕ}
    (g : Fin m → GradingGroup A) (y : Fin m → U) (hy : ∀ i, y i ∈ 𝒰 (g i)) :
    PiTensorProduct.tprod S y ∈ totalGradedPiece S 𝒰 m (List.ofFn g).prod := by
  unfold totalGradedPiece
  exact Submodule.mem_iSup_of_mem (1, g) <| Submodule.mem_iSup_of_mem (by simp) <|
    tprod_mem_tensorPowerGradedPiece S 𝒰 g y hy

end Tensor

/-- The trivial `G(A₁)`-grading of `ℤ`: everything in degree `1`. -/
def trivialGrading : GradingGroup A1 → Submodule ℤ ℤ := fun g => by
  classical exact if g = 1 then ⊤ else ⊥

/-- For the trivially graded `ℤ`, `[ℤ]_1 = ℤ`.
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
theorem scalarGradedPiece_trivialGrading_one : scalarGradedPiece ℤ trivialGrading 1 = ⊤ := by
  ext c
  simp [scalarGradedPiece, trivialGrading]

/-- For the trivially graded `ℤ`, `[ℤ]_{v̇} = 0` (`v̇ ≠ 1` in `G(A₁)`).
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
theorem scalarGradedPiece_trivialGrading_vDot :
    scalarGradedPiece ℤ trivialGrading ⟨vDot A1, Subgroup.mem_zpowers _⟩ = ⊥ := by
  ext c
  simp [scalarGradedPiece, trivialGrading, vDot_ne_one_A1]

/-- The identity of `ℤ` (grading trivial, `L = ℤ`, `L' = 2ℤ`) does not preserve the grading.
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
theorem not_preservesGrading_top_evens :
    ¬ PreservesGrading (G := Unit) (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ)
      (fun _ => (⊤ : Submodule ℤ ℤ)) (fun _ => ⊤) ⊤ (AddSubgroup.zmultiples 2)
      (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := fun h => by
  obtain ⟨y, -, hy, hfy⟩ := h () 1 Submodule.mem_top (AddSubgroup.mem_top _)
  have : y = 1 := by simpa using hfy.symm
  rw [this] at hy
  exact absurd (Int.mem_zmultiples_iff.1 hy) (by omega)

/-- The identity of `ℤ` preserves the grading when `L = L' = 2ℤ`, although it moves elements of
`[ℤ]_1 \ 2ℤ` outside `2ℤ`: only integral elements are constrained.
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
theorem preservesGrading_evens :
    PreservesGrading (G := Unit) (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ)
      (fun _ => (⊤ : Submodule ℤ ℤ)) (fun _ => ⊤) (AddSubgroup.zmultiples 2)
      (AddSubgroup.zmultiples 2) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) :=
  fun _ x _ hx => ⟨x, Submodule.mem_top, hx, rfl⟩

/-- In type `A₁`, `φ̇(ė_α) = v̇ ė_α⁻¹ ≠ ė_α⁻¹` (`d_α = 1`).
Catalogue: qt-def-the-automorphism-of-g-compatible-with-the-mirror-automorphis. -/
theorem mirror_eDot_ne_inv_A1 : mirror A1 (eDot A1 0) ≠ (eDot A1 0)⁻¹ := fun h => by
  have he : mirror A1 (eDot A1 0) = vDot A1 ^ (A1 0 0 / 2) * (eDot A1 0)⁻¹ := by
    simp only [mirror, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of, vDot, kDot, eDot]
  have := congrArg chiV h
  rw [he, map_mul, map_inv, map_zpow, chiV_vDot, chiV_eDot, show A1 0 0 / 2 = 1 by decide,
    zpow_one] at this
  exact absurd this (by decide)

variable {ι : Type*} (A : Matrix ι ι ℤ)

/-- `φ̇` negates weights: `|φ̇(g)| = -|g|`.
Catalogue: qt-def-the-automorphism-of-g-compatible-with-the-mirror-automorphis. -/
theorem weight_mirror {Y : Type*} [AddCommGroup Y] (α : ι → Y) (g : GradingGroup A) :
    weight A α (mirror A g) = (weight A α g)⁻¹ := by
  have h : (weight A α).comp (mirror A).toMonoidHom = (weight A α)⁻¹ := by
    refine PresentedGroup.ext fun x => ?_
    have hm : mirror A (PresentedGroup.of x) = match x with
        | .v => vDot A | .K i => kDot A i | .e i => vDot A ^ (A i i / 2) * (eDot A i)⁻¹ := by
      simp only [mirror, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of]
      cases x <;> rfl
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inv_apply]
    rw [hm]
    cases x <;> simp [weight, vDot, kDot, eDot]
  exact DFunLike.congr_fun h g

/-- `φ̇` is an involution.
Catalogue: qt-def-the-automorphism-of-g-compatible-with-the-mirror-automorphis. -/
theorem mirror_mirror (g : GradingGroup A) : mirror A (mirror A g) = g :=
  (mirror A).apply_symm_apply g

/-- `φ̇` maps `G^ev` into itself.
Catalogue: qt-def-the-automorphism-of-g-compatible-with-the-mirror-automorphis. -/
theorem mirror_mem_evenSubgroup {g : GradingGroup A} (hg : g ∈ evenSubgroup A) :
    mirror A g ∈ evenSubgroup A := by
  unfold evenSubgroup at hg ⊢
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [show mirror A (vDot A) = vDot A by
        simp only [mirror, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of, vDot, kDot, eDot]]
      exact Subgroup.subset_closure (mem_insert _ _)
    · rw [show mirror A (eDot A i) = vDot A ^ (A i i / 2) * (eDot A i)⁻¹ by
        simp only [mirror, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup.of, vDot, kDot, eDot]]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (mem_insert _ _)) _)
        (inv_mem (Subgroup.subset_closure (mem_insert_of_mem _ ⟨i, rfl⟩)))
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx

/-- With `U_Z = ⊥ = ℤ(1, 1)` and `X_Z = ℤ × ℤ`, `(1, 0) ∉ X_A`: `X_A` lies in `U_Z`.
Catalogue: qt-def-the-a-algebra-x-a-and-its-box-tensor-product. -/
theorem not_mem_integralCore_bot_top :
    ((1, 0) : ℤ × ℤ) ∉ integralCore (R := ℤ) (R' := ℤ) ⊥ ⊤ := by
  rintro ⟨-, h⟩
  obtain ⟨k, hk⟩ : ((1, 0) : ℤ × ℤ) ∈ range (algebraMap ℤ (ℤ × ℤ)) := h
  simp [Prod.ext_iff] at hk; omega

/-- With `U_Z = ℤ × ℤ` and `X_Z = ⊥ = ℤ(1, 1)`, `(1, 0) ∉ X_A`: `X_A` lies in `X_Z`.
Catalogue: qt-def-the-a-algebra-x-a-and-its-box-tensor-product. -/
theorem not_mem_integralCore_top_bot :
    ((1, 0) : ℤ × ℤ) ∉ integralCore (R := ℤ) (R' := ℤ) ⊤ ⊥ := by
  rintro ⟨h, -⟩
  obtain ⟨k, hk⟩ : ((1, 0) : ℤ × ℤ) ∈ range (algebraMap ℤ (ℤ × ℤ)) := h
  simp [Prod.ext_iff] at hk; omega

section Core

variable {R R' W : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Ring W] [Algebra R' W]
  [Algebra R W]

/-- `(X_A)^{⊠0} = A`: the `A`-span of the unit `1 ∈ W^{⊗0} = Ã`, not `Ã`.
Catalogue: qt-def-the-a-algebra-x-a-and-its-box-tensor-product. -/
theorem integralCoreBoxPower_zero (UZ : Subalgebra R W) (XZ : Subalgebra R' W) :
    integralCoreBoxPower UZ XZ 0 =
      Submodule.span R {PiTensorProduct.tprod R' (isEmptyElim : Fin 0 → W)} := by
  have hX : (range fun x : Fin 0 → XZ => PiTensorProduct.tprod R' fun i => (x i : W)) =
      {PiTensorProduct.tprod R' (isEmptyElim : Fin 0 → W)} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨isEmptyElim, congrArg _ (funext fun i => i.elim0)⟩,
      by rintro _ ⟨x, rfl⟩; exact congrArg _ (funext fun i => i.elim0)⟩
  have hU : (range fun x : Fin 0 → UZ => PiTensorProduct.tprod R' fun i => (x i : W)) =
      {PiTensorProduct.tprod R' (isEmptyElim : Fin 0 → W)} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨isEmptyElim, congrArg _ (funext fun i => i.elim0)⟩,
      by rintro _ ⟨x, rfl⟩; exact congrArg _ (funext fun i => i.elim0)⟩
  rw [integralCoreBoxPower, hX, hU]
  exact inf_eq_right.2 (Submodule.span_le.2
    (singleton_subset_iff.2 (Submodule.subset_span (mem_singleton _))))

/-- Pure tensors of elements of `X_A` lie in `(X_A)^{⊠n}`.
Catalogue: qt-def-the-a-algebra-x-a-and-its-box-tensor-product. -/
theorem tprod_mem_integralCoreBoxPower [IsScalarTower R R' W] (UZ : Subalgebra R W)
    (XZ : Subalgebra R' W) {n : ℕ}
    (x : Fin n → W) (hx : ∀ i, x i ∈ integralCore UZ XZ) :
    PiTensorProduct.tprod R' x ∈ integralCoreBoxPower UZ XZ n :=
  Submodule.mem_inf.2 ⟨Submodule.subset_span ⟨fun i => ⟨x i, (hx i).1⟩, rfl⟩,
    Submodule.subset_span ⟨fun i => ⟨x i, (hx i).2⟩, rfl⟩⟩

end Core

end QuantumGroup.GradingSanity
