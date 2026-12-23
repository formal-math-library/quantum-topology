import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Coalgebra.TensorProduct

noncomputable section

open TensorProduct CategoryTheory
open Coalgebra hiding TensorProduct.map TensorProduct.map_tmul TensorProduct.lid TensorProduct.rid
  TensorProduct.assoc TensorProduct.assoc_tmul TensorProduct.lid_tmul TensorProduct.rid_tmul

universe u

section Construction

variable (R : Type u) [CommRing R] (C : Type u) [AddCommGroup C] [Module R C]
  {C' M N : Type u} [AddCommGroup C'] [Module R C'] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- `Γ^{⊗p} ⊗ X`, built as `Γ ⊗ (Γ ⊗ (⋯ ⊗ X))`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def Coalgebra.cobarTensor (X : Type u) [AddCommGroup X] [Module R X] : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R X
  | p + 1 => ModuleCat.of R (C ⊗[R] cobarTensor X p)

/-- `C^p(M, Γ, N) = M ⊗ Γ^{⊗p} ⊗ N`, cosimplicial degree `p` of the cobar construction.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
abbrev Coalgebra.cobarObj (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (p : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (M ⊗[R] cobarTensor R C N p)

variable {R C} in
/-- `φ^{⊗p} ⊗ f : Γ^{⊗p} ⊗ X → Γ'^{⊗p} ⊗ Y`, factor by factor.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def Coalgebra.cobarTensorMap {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (φ : C →ₗ[R] C') (f : X →ₗ[R] Y) :
    (p : ℕ) → cobarTensor R C X p →ₗ[R] cobarTensor R C' Y p
  | 0 => f
  | p + 1 => _root_.TensorProduct.map φ (cobarTensorMap φ f p)

variable [Coalgebra R C]

variable {R C} in
/-- The cofaces `Γ^{⊗p} ⊗ N → Γ^{⊗(p+1)} ⊗ N` on the right-hand factors: for `j < p`, `Δ` on the
`(j+1)`-st factor `Γ`; for `j ≥ p`, the coaction `ν_N` on `N`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def LeftComodule.cobarTensorCoface (Q : LeftComodule R C N) :
    (p j : ℕ) → cobarTensor R C N p →ₗ[R] cobarTensor R C N (p + 1)
  | 0, _ => Q.coact
  | p + 1, 0 => (TensorProduct.assoc R C C (cobarTensor R C N p)).toLinearMap ∘ₗ
      (comul (R := R) (A := C)).rTensor (cobarTensor R C N p)
  | p + 1, j + 1 => (cobarTensorCoface Q p j).lTensor C

/-- The codegeneracies `Γ^{⊗(p+1)} ⊗ X → Γ^{⊗p} ⊗ X`: `ε` on the `(j+1)`-st factor `Γ` (on the
last one for `j > p`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def Coalgebra.cobarTensorCodegeneracy (X : Type u) [AddCommGroup X] [Module R X] :
    (p j : ℕ) → cobarTensor R C X (p + 1) →ₗ[R] cobarTensor R C X p
  | p, 0 => (_root_.TensorProduct.lid R (cobarTensor R C X p)).toLinearMap ∘ₗ
      (counit (R := R) (A := C)).rTensor (cobarTensor R C X p)
  | 0, _ + 1 => (_root_.TensorProduct.lid R (cobarTensor R C X 0)).toLinearMap ∘ₗ
      (counit (R := R) (A := C)).rTensor (cobarTensor R C X 0)
  | p + 1, j + 1 => (cobarTensorCodegeneracy X p j).lTensor C

variable {R C}

/-- The zeroth coface `ν_M ⊗ 1 : M ⊗ X → M ⊗ Γ ⊗ X` of a right `Γ`-comodule `M`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def RightComodule.cobarCofaceZero (P : RightComodule R C M) (X : Type u) [AddCommGroup X]
    [Module R X] : M ⊗[R] X →ₗ[R] M ⊗[R] (C ⊗[R] X) :=
  (TensorProduct.assoc R M C X).toLinearMap ∘ₗ P.coact.rTensor X

/-- The coface `d_i : C^p(M, Γ, N) → C^{p+1}(M, Γ, N)`, `0 ≤ i ≤ p + 1`: `ν_M ⊗ 1` for `i = 0`,
`1^{⊗i} ⊗ ψ ⊗ 1^{⊗p+1-i}` for `0 < i ≤ p`, `1^{⊗p+1} ⊗ ν_N` for `i = p + 1`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def RightComodule.cobarCoface (P : RightComodule R C M) (Q : LeftComodule R C N) (p : ℕ)
    (i : Fin (p + 2)) : cobarObj R C M N p →ₗ[R] cobarObj R C M N (p + 1) :=
  Fin.cases (motive := fun _ ↦ cobarObj R C M N p →ₗ[R] cobarObj R C M N (p + 1))
    (P.cobarCofaceZero (cobarTensor R C N p))
    (fun j ↦ (Q.cobarTensorCoface p j).lTensor M) i

variable (R C M N) in
/-- The codegeneracy `s_j = 1^{⊗j+1} ⊗ ε ⊗ 1^{⊗p-j+1} : C^{p+1}(M, Γ, N) → C^p(M, Γ, N)`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def Coalgebra.cobarCodegeneracy (p : ℕ) (j : Fin (p + 1)) :
    cobarObj R C M N (p + 1) →ₗ[R] cobarObj R C M N p :=
  (cobarTensorCodegeneracy R C N p j).lTensor M

/-- The coaugmentation `η : M □_Γ N → M ⊗ N = C^0(M, Γ, N)`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-construction. -/
def RightComodule.cobarCoaugmentation (P : RightComodule R C M) (Q : LeftComodule R C N) :
    P.cotensor Q →ₗ[R] cobarObj R C M N 0 :=
  (P.cotensor Q).subtype

/-- The cobar coboundary `δ = Σ_{i=0}^{p+1} (-1)^i d_i : C^p(M, Γ, N) → C^{p+1}(M, Γ, N)`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
def RightComodule.cobarDifferential (P : RightComodule R C M) (Q : LeftComodule R C N) (p : ℕ) :
    cobarObj R C M N p →ₗ[R] cobarObj R C M N (p + 1) :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • P.cobarCoface Q p i

variable (R C M N) in
/-- The normalized cobar complex in degree `p`: `∩_{j<p} ker s_j = M ⊗ Γ̄^{⊗p} ⊗ N` (over a field).
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
def Coalgebra.normalizedCobar : (p : ℕ) → Submodule R (cobarObj R C M N p)
  | 0 => ⊤
  | p + 1 => ⨅ j : Fin (p + 1), LinearMap.ker (cobarCodegeneracy R C M N p j)

end Construction

section DefinitionObligations

variable {R C C' M N M' N' : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup C'] [Module R C'] [Coalgebra R C'] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- Obligation of `RightComodule.cobarComplex` and `RightComodule.normalizedCobarComplex`:
`d_0 = ν ⊗ 1` is natural in the right-hand factor.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCofaceZero_natural (P : RightComodule R C M) {X Y : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
    (f.lTensor C).lTensor M ∘ₗ P.cobarCofaceZero X = P.cobarCofaceZero Y ∘ₗ f.lTensor M := by
  refine TensorProduct.ext' fun m x ↦ ?_
  simp only [RightComodule.cobarCofaceZero, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | tmul a c => simp only [assoc_tmul, LinearMap.lTensor_tmul]
  | add a b ha hb => simp_all only [add_tmul, map_add]

/-- Obligation of `RightComodule.cobarComplex`: `1 ⊗ d_0` after `d_0 = ν ⊗ 1`, on `M ⊗ C ⊗ X`,
is `(1 ⊗ Δ ⊗ 1)` after reassociating (one side of coassociativity).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCofaceZero_self_lTensor_apply (X : Type u) [AddCommGroup X]
    [Module R X] (x : X) (u : M ⊗[R] C) :
    ((RightComodule.self R C).cobarCofaceZero X).lTensor M
      (TensorProduct.assoc R M C X (u ⊗ₜ x)) =
    ((TensorProduct.assoc R C C X).toLinearMap ∘ₗ
      (TensorProduct.mk R (C ⊗[R] C) X).flip x).lTensor M
        ((comul (R := R) (A := C)).lTensor M u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | tmul m c => simp only [RightComodule.cobarCofaceZero, RightComodule.self, assoc_tmul,
      LinearMap.lTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.flip_apply, mk_apply]
  | add a b ha hb => simp_all only [add_tmul, map_add]

/-- Obligation of `RightComodule.cobarComplex`: `d_0` after `d_0 = ν ⊗ 1`, on `M ⊗ C ⊗ X`, is
`(ν ⊗ 1 ⊗ 1)` after reassociating (the other side of coassociativity).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCofaceZero_cobarCofaceZero_apply (P : RightComodule R C M)
    (X : Type u) [AddCommGroup X] [Module R X] (x : X) (u : M ⊗[R] C) :
    P.cobarCofaceZero (C ⊗[R] X) (TensorProduct.assoc R M C X (u ⊗ₜ x)) =
    ((TensorProduct.assoc R C C X).toLinearMap ∘ₗ
      (TensorProduct.mk R (C ⊗[R] C) X).flip x).lTensor M
        (TensorProduct.assoc R M C C (P.coact.rTensor C u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | tmul m c =>
    simp only [RightComodule.cobarCofaceZero, LinearMap.comp_apply, LinearEquiv.coe_coe,
      assoc_tmul, LinearMap.rTensor_tmul]
    induction P.coact m using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | tmul a b => simp only [assoc_tmul, LinearMap.lTensor_tmul, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply, mk_apply]
    | add a b ha hb => simp_all only [add_tmul, map_add]
  | add a b ha hb => simp_all only [add_tmul, map_add]

/-- For `RightComodule.cobarComplex`: `(1 ⊗ d_0) ∘ d_0 = d_0 ∘ d_0` for `d_0 = ν ⊗ 1`
(coassociativity of a right coaction).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCofaceZero_comp_cobarCofaceZero (P : RightComodule R C M)
    (X : Type u) [AddCommGroup X] [Module R X] :
    ((RightComodule.self R C).cobarCofaceZero X).lTensor M ∘ₗ P.cobarCofaceZero X =
      P.cobarCofaceZero (C ⊗[R] X) ∘ₗ P.cobarCofaceZero X := by
  refine TensorProduct.ext' fun m x ↦ ?_
  have e : P.cobarCofaceZero X (m ⊗ₜ x) = TensorProduct.assoc R M C X (P.coact m ⊗ₜ x) := by
    simp only [RightComodule.cobarCofaceZero, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.rTensor_tmul]
  have h := LinearMap.congr_fun P.coassoc m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e,
    RightComodule.cobarCofaceZero_self_lTensor_apply,
    RightComodule.cobarCofaceZero_cobarCofaceZero_apply, h]

/-- Obligation of `RightComodule.cobarComplex`: `d_{j+1} d_i = d_i d_j` (`i ≤ j ≤ p`) on
`Γ^{⊗p} ⊗ N`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem LeftComodule.cobarTensorCoface_comp_cobarTensorCoface (Q : LeftComodule R C N) :
    ∀ (q i j : ℕ), i ≤ j → j ≤ q →
      Q.cobarTensorCoface (q + 1) (j + 1) ∘ₗ Q.cobarTensorCoface q i =
        Q.cobarTensorCoface (q + 1) i ∘ₗ Q.cobarTensorCoface q j := by
  intro q
  induction q with
  | zero =>
    intro i j hij hj
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    change Q.coact.lTensor C ∘ₗ Q.coact = ((TensorProduct.assoc R C C N).toLinearMap ∘ₗ
      (comul (R := R) (A := C)).rTensor N) ∘ₗ Q.coact
    rw [LinearMap.comp_assoc]
    exact Q.coassoc.symm
  | succ q ih =>
    intro i j hij hj
    rcases i with _ | i <;> rcases j with _ | j
    · exact RightComodule.cobarCofaceZero_comp_cobarCofaceZero (RightComodule.self R C)
        (cobarTensor R C N q)
    · exact RightComodule.cobarCofaceZero_natural (RightComodule.self R C)
        (Q.cobarTensorCoface q j)
    · omega
    · change (Q.cobarTensorCoface (q + 1) (j + 1)).lTensor C ∘ₗ
          (Q.cobarTensorCoface q i).lTensor C =
        (Q.cobarTensorCoface (q + 1) i).lTensor C ∘ₗ (Q.cobarTensorCoface q j).lTensor C
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ih i j (by omega) (by omega)]

/-- Obligation of `RightComodule.cobarComplex`: the cosimplicial identity `d_{j+1} d_i = d_i d_j`
(`i ≤ j`) of the cobar construction.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCoface_comp_cobarCoface (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) {i j : Fin (p + 2)} (h : i ≤ j) :
    P.cobarCoface Q (p + 1) j.succ ∘ₗ P.cobarCoface Q p i =
      P.cobarCoface Q (p + 1) i.castSucc ∘ₗ P.cobarCoface Q p j := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact RightComodule.cobarCofaceZero_comp_cobarCofaceZero P (cobarTensor R C N p)
    | succ j => exact RightComodule.cobarCofaceZero_natural P (Q.cobarTensorCoface p j)
  | succ a =>
    induction j using Fin.cases with
    | zero => exact absurd h (by simp only [nonpos_iff_eq_zero, Fin.succ_ne_zero,
        not_false_eq_true])
    | succ b =>
      rw [← Fin.succ_castSucc]
      change (Q.cobarTensorCoface (p + 1) (b + 1)).lTensor M ∘ₗ
          (Q.cobarTensorCoface p a).lTensor M =
        (Q.cobarTensorCoface (p + 1) a).lTensor M ∘ₗ (Q.cobarTensorCoface p b).lTensor M
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
        LeftComodule.cobarTensorCoface_comp_cobarTensorCoface Q p a b
          (Fin.succ_le_succ_iff.1 h) (by omega)]

/-- Obligation of `RightComodule.cobarComplex`: the pairs `(j, i)` with `i < j` of the double sum
`Σ (-1)^{i+j} d_j d_i` match those with `j ≤ i` under `(j, i) ↦ (i + 1, j)`, with opposite signs.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarDifferential_sum_pairs (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) :
    ∑ ji ∈ ({ji | (ji.1 : ℕ) ≤ ji.2} : Finset (Fin (p + 3) × Fin (p + 2))),
        ((-1 : ℤ) ^ (ji.2 : ℕ) * (-1 : ℤ) ^ (ji.1 : ℕ)) •
          (P.cobarCoface Q (p + 1) ji.1 ∘ₗ P.cobarCoface Q p ji.2) =
      -∑ ji ∈ ({ji | (ji.1 : ℕ) ≤ ji.2} : Finset (Fin (p + 3) × Fin (p + 2)))ᶜ,
        ((-1 : ℤ) ^ (ji.2 : ℕ) * (-1 : ℤ) ^ (ji.1 : ℕ)) •
          (P.cobarCoface Q (p + 1) ji.1 ∘ₗ P.cobarCoface Q p ji.2) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ji hji ↦ (ji.2.succ, ji.1.castLT (by
      have := (Finset.mem_filter.1 hji).2
      omega))) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hji
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.compl_filter, not_le,
      Fin.val_succ, Fin.val_castLT] at hji ⊢
    omega
  · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castLT] at h ⊢
    omega
  · rintro ⟨a, b⟩ hab
    simp only [Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hab
    have ha : a ≠ 0 := by rintro rfl; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      not_lt_zero] at hab
    refine ⟨(b.castSucc, a.pred ha), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp only [Fin.succ_pred, Fin.castSucc_ne_last, not_false_eq_true,
        Fin.castLT_eq_castPred, Fin.castPred_castSucc]
  · rintro ⟨j, i⟩ hji
    have hle : (j : ℕ) ≤ i := (Finset.mem_filter.1 hji).2
    dsimp only
    rw [RightComodule.cobarCoface_comp_cobarCoface P Q p (i := j.castLT (by omega)) (j := i)
        (Fin.le_def.2 (by simpa only [Fin.val_castLT] using hle)),
      Fin.castSucc_castLT, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

/-- Obligation of `RightComodule.cobarComplex`: `δ ∘ δ = 0`, the terms `(-1)^{i+j} d_j d_i`
cancelling in pairs.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarDifferential_comp_cobarDifferential (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) :
    P.cobarDifferential Q (p + 1) ∘ₗ P.cobarDifferential Q p = 0 := by
  have hs (f : Fin (p + 3) → cobarObj R C M N (p + 1) →ₗ[R] cobarObj R C M N (p + 2))
      (g : cobarObj R C M N p →ₗ[R] cobarObj R C M N (p + 1)) :
      (∑ j, f j) ∘ₗ g = ∑ j, f j ∘ₗ g :=
    LinearMap.ext fun x ↦ by simp only [LinearMap.coe_comp, LinearMap.coe_sum,
      Function.comp_apply, Finset.sum_apply, LinearMap.sum_apply]
  have hc (f : cobarObj R C M N (p + 1) →ₗ[R] cobarObj R C M N (p + 2))
      (g : Fin (p + 2) → cobarObj R C M N p →ₗ[R] cobarObj R C M N (p + 1)) :
      f ∘ₗ (∑ i, g i) = ∑ i, f ∘ₗ g i :=
    LinearMap.ext fun x ↦ by simp only [LinearMap.coe_comp, LinearMap.coe_sum,
      Function.comp_apply, Finset.sum_apply, map_sum, LinearMap.sum_apply]
  simp only [RightComodule.cobarDifferential]
  rw [hs]
  simp only [LinearMap.smul_comp, hc, LinearMap.comp_smul, smul_smul]
  rw [← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_add_sum_compl {ji | (ji.1 : ℕ) ≤ ji.2}, ← eq_neg_iff_add_eq_zero]
  exact RightComodule.cobarDifferential_sum_pairs P Q p

/-- Obligation of `RightComodule.cobarComplex`: `δ ∘ δ = 0` in `ModuleCat R`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarDifferential_comp_cobarDifferential_ofHom
    (P : RightComodule R C M) (Q : LeftComodule R C N) (p : ℕ) :
    ModuleCat.ofHom (P.cobarDifferential Q p) ≫ ModuleCat.ofHom (P.cobarDifferential Q (p + 1)) =
      0 :=
  ModuleCat.hom_ext (RightComodule.cobarDifferential_comp_cobarDifferential P Q p)

variable (R C) in
/-- Obligation of `RightComodule.normalizedCobarComplex`: `s_0 = ε ⊗ 1` in every degree.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem Coalgebra.cobarTensorCodegeneracy_zero (X : Type u) [AddCommGroup X] [Module R X]
    (q : ℕ) : cobarTensorCodegeneracy R C X q 0 =
      (_root_.TensorProduct.lid R (cobarTensor R C X q)).toLinearMap ∘ₗ
        (counit (R := R) (A := C)).rTensor (cobarTensor R C X q) := by
  cases q <;> rfl

variable (C) in
/-- Obligation of `RightComodule.normalizedCobarComplex`: `ε ⊗ 1 : Γ ⊗ X → X` is natural in `X`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem Coalgebra.counit_rTensor_natural {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
    ((_root_.TensorProduct.lid R Y).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor Y) ∘ₗ
      f.lTensor C = f ∘ₗ ((_root_.TensorProduct.lid R X).toLinearMap ∘ₗ
        (counit (R := R) (A := C)).rTensor X) := by
  refine TensorProduct.ext' fun c x ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, lid_tmul, map_smul]

/-- Obligation of `RightComodule.normalizedCobarComplex`: `(1 ⊗ ε ⊗ 1) ∘ d_0 = 1` for
`d_0 = ν ⊗ 1` (counit law of a right coaction).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.counit_comp_cobarCofaceZero (P : RightComodule R C M)
    (X : Type u) [AddCommGroup X] [Module R X] :
    ((TensorProduct.lid R X).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor X).lTensor M ∘ₗ
      P.cobarCofaceZero X = LinearMap.id := by
  refine TensorProduct.ext' fun m x ↦ ?_
  have h := LinearMap.congr_fun P.coact_counit m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
  simp only [RightComodule.cobarCofaceZero, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.rTensor_tmul, LinearMap.id_apply]
  conv_rhs => rw [← h]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | tmul a c => simp only [assoc_tmul, LinearMap.lTensor_tmul, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul, lid_tmul, tmul_smul,
        smul_tmul', rid_tmul]
  | add a b ha hb => simp_all only [add_tmul, map_add]

variable (C) in
/-- Obligation of `RightComodule.normalizedCobarComplex`: `(ε ⊗ 1) ∘ (Δ ⊗ 1) = 1` on `Γ ⊗ X`
(left counit law of `Δ`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem Coalgebra.counit_comp_cobarCofaceZero_self (X : Type u) [AddCommGroup X]
    [Module R X] :
    ((_root_.TensorProduct.lid R (C ⊗[R] X)).toLinearMap ∘ₗ
      (counit (R := R) (A := C)).rTensor (C ⊗[R] X)) ∘ₗ
      (RightComodule.self R C).cobarCofaceZero X = LinearMap.id := by
  refine TensorProduct.ext' fun c x ↦ ?_
  have key (u : C ⊗[R] C) : _root_.TensorProduct.lid R (C ⊗[R] X)
      ((counit (R := R) (A := C)).rTensor (C ⊗[R] X)
        (_root_.TensorProduct.assoc R C C X (u ⊗ₜ[R] x))) =
      _root_.TensorProduct.lid R C ((counit (R := R) (A := C)).rTensor C u) ⊗ₜ[R] x := by
    induction u using TensorProduct.induction_on <;> simp_all only [zero_tmul, map_zero,
      assoc_tmul, LinearMap.rTensor_tmul, lid_tmul, smul_tmul', add_tmul, map_add]
  simp only [RightComodule.cobarCofaceZero, RightComodule.self, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.rTensor_tmul, LinearMap.id_apply]
  rw [key, Coalgebra.rTensor_counit_comul]
  simp only [lid_tmul, one_smul]

/-- Obligation of `RightComodule.normalizedCobarComplex`: on `Γ^{⊗q} ⊗ N`, `s_j d_j = 1`
(`j ≤ q`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem LeftComodule.cobarTensorCodegeneracy_comp_cobarTensorCoface_self
    (Q : LeftComodule R C N) : ∀ (q j : ℕ), j ≤ q →
      cobarTensorCodegeneracy R C N q j ∘ₗ Q.cobarTensorCoface q j = LinearMap.id := by
  intro q
  induction q with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    change ((TensorProduct.lid R N).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor N) ∘ₗ
      Q.coact = _
    rw [LinearMap.comp_assoc]
    exact Q.counit_coact
  | succ q ih =>
    intro j hj
    rcases j with _ | j
    · exact Coalgebra.counit_comp_cobarCofaceZero_self C (cobarTensor R C N q)
    · change (cobarTensorCodegeneracy R C N q j).lTensor C ∘ₗ
        (Q.cobarTensorCoface q j).lTensor C = _
      rw [← LinearMap.lTensor_comp, ih j (by omega)]
      exact LinearMap.lTensor_id ..

/-- Obligation of `RightComodule.normalizedCobarComplex`: on `Γ^{⊗q} ⊗ N`, `s_{j+1} d_j = 1`
(`j < q`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem LeftComodule.cobarTensorCodegeneracy_succ_comp_cobarTensorCoface
    (Q : LeftComodule R C N) : ∀ (q j : ℕ), j < q →
      cobarTensorCodegeneracy R C N q (j + 1) ∘ₗ Q.cobarTensorCoface q j = LinearMap.id := by
  intro q
  induction q with
  | zero => intro j hj; omega
  | succ q ih =>
    intro j hj
    rcases j with _ | j
    · change (cobarTensorCodegeneracy R C N q 0).lTensor C ∘ₗ
        (RightComodule.self R C).cobarCofaceZero (cobarTensor R C N q) = _
      rw [Coalgebra.cobarTensorCodegeneracy_zero]
      exact RightComodule.counit_comp_cobarCofaceZero (RightComodule.self R C) _
    · change (cobarTensorCodegeneracy R C N q (j + 1)).lTensor C ∘ₗ
        (Q.cobarTensorCoface q j).lTensor C = _
      rw [← LinearMap.lTensor_comp, ih j (by omega)]
      exact LinearMap.lTensor_id ..

/-- Obligation of `RightComodule.normalizedCobarComplex`: on `Γ^{⊗q} ⊗ N`,
`s_{j+1} d_i = d_i s_j` (`i < j ≤ q`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem LeftComodule.cobarTensorCodegeneracy_comp_cobarTensorCoface_of_lt
    (Q : LeftComodule R C N) : ∀ (q i j : ℕ), i < j → j ≤ q →
      cobarTensorCodegeneracy R C N (q + 1) (j + 1) ∘ₗ Q.cobarTensorCoface (q + 1) i =
        Q.cobarTensorCoface q i ∘ₗ cobarTensorCodegeneracy R C N q j := by
  intro q
  induction q with
  | zero => intro i j h h'; omega
  | succ q ih =>
    intro i j h h'
    rcases i with _ | i <;> rcases j with _ | j
    · omega
    · exact RightComodule.cobarCofaceZero_natural (RightComodule.self R C)
        (cobarTensorCodegeneracy R C N q j)
    · omega
    · change (cobarTensorCodegeneracy R C N (q + 1) (j + 1)).lTensor C ∘ₗ
          (Q.cobarTensorCoface (q + 1) i).lTensor C =
        (Q.cobarTensorCoface q i).lTensor C ∘ₗ (cobarTensorCodegeneracy R C N q j).lTensor C
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ih i j (by omega) (by omega)]

/-- Obligation of `RightComodule.normalizedCobarComplex`: on `Γ^{⊗q} ⊗ N`,
`s_j d_{i+1} = d_i s_j` (`j ≤ i ≤ q`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem LeftComodule.cobarTensorCodegeneracy_comp_cobarTensorCoface_of_le
    (Q : LeftComodule R C N) : ∀ (q j i : ℕ), j ≤ i → i ≤ q →
      cobarTensorCodegeneracy R C N (q + 1) j ∘ₗ Q.cobarTensorCoface (q + 1) (i + 1) =
        Q.cobarTensorCoface q i ∘ₗ cobarTensorCodegeneracy R C N q j := by
  have h0 (q i : ℕ) :
      cobarTensorCodegeneracy R C N (q + 1) 0 ∘ₗ Q.cobarTensorCoface (q + 1) (i + 1) =
        Q.cobarTensorCoface q i ∘ₗ cobarTensorCodegeneracy R C N q 0 := by
    rw [Coalgebra.cobarTensorCodegeneracy_zero, Coalgebra.cobarTensorCodegeneracy_zero]
    exact Coalgebra.counit_rTensor_natural C (Q.cobarTensorCoface q i)
  intro q
  induction q with
  | zero =>
    intro j i h h'
    obtain rfl : j = 0 := by omega
    exact h0 0 i
  | succ q ih =>
    intro j i h h'
    rcases j with _ | j
    · exact h0 (q + 1) i
    rcases i with _ | i
    · omega
    change (cobarTensorCodegeneracy R C N (q + 1) j).lTensor C ∘ₗ
        (Q.cobarTensorCoface (q + 1) (i + 1)).lTensor C =
      (Q.cobarTensorCoface q i).lTensor C ∘ₗ (cobarTensorCodegeneracy R C N q j).lTensor C
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ih j i (by omega) (by omega)]

/-- Obligation of `RightComodule.normalizedCobarComplex`: the cosimplicial identity `s_j d_j = 1`
of the cobar construction.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_comp_cobarCoface_castSucc
    (P : RightComodule R C M) (Q : LeftComodule R C N) (q : ℕ) (j : Fin (q + 1)) :
    cobarCodegeneracy R C M N q j ∘ₗ P.cobarCoface Q q j.castSucc = LinearMap.id := by
  induction j using Fin.cases with
  | zero =>
    change (cobarTensorCodegeneracy R C N q 0).lTensor M ∘ₗ
      P.cobarCofaceZero (cobarTensor R C N q) = _
    rw [Coalgebra.cobarTensorCodegeneracy_zero]
    exact RightComodule.counit_comp_cobarCofaceZero P (cobarTensor R C N q)
  | succ k =>
    rw [← Fin.succ_castSucc]
    change (cobarTensorCodegeneracy R C N q (k + 1)).lTensor M ∘ₗ
      (Q.cobarTensorCoface q k).lTensor M = _
    rw [← LinearMap.lTensor_comp,
      LeftComodule.cobarTensorCodegeneracy_succ_comp_cobarTensorCoface Q q k k.isLt]
    exact LinearMap.lTensor_id ..

/-- Obligation of `RightComodule.normalizedCobarComplex`: the cosimplicial identity
`s_j d_{j+1} = 1` of the cobar construction.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_comp_cobarCoface_succ (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q : ℕ) (j : Fin (q + 1)) :
    cobarCodegeneracy R C M N q j ∘ₗ P.cobarCoface Q q j.succ = LinearMap.id := by
  change (cobarTensorCodegeneracy R C N q j).lTensor M ∘ₗ
    (Q.cobarTensorCoface q j).lTensor M = _
  rw [← LinearMap.lTensor_comp,
    LeftComodule.cobarTensorCodegeneracy_comp_cobarTensorCoface_self Q q j (by omega)]
  exact LinearMap.lTensor_id ..

/-- Obligation of `RightComodule.normalizedCobarComplex`: the cosimplicial identity
`s_{j+1} d_i = d_i s_j` (`i ≤ j`) of the cobar construction.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_succ_comp_cobarCoface (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q : ℕ) {i : Fin (q + 2)} {j : Fin (q + 1)} (h : i ≤ j.castSucc) :
    cobarCodegeneracy R C M N (q + 1) j.succ ∘ₗ P.cobarCoface Q (q + 1) i.castSucc =
      P.cobarCoface Q q i ∘ₗ cobarCodegeneracy R C M N q j := by
  induction i using Fin.cases with
  | zero => exact RightComodule.cobarCofaceZero_natural P (cobarTensorCodegeneracy R C N q j)
  | succ a =>
    rw [← Fin.succ_castSucc]
    change (cobarTensorCodegeneracy R C N (q + 1) (j + 1)).lTensor M ∘ₗ
        (Q.cobarTensorCoface (q + 1) a).lTensor M =
      (Q.cobarTensorCoface q a).lTensor M ∘ₗ (cobarTensorCodegeneracy R C N q j).lTensor M
    have : (a : ℕ) < j := by
      have := Fin.le_def.1 h
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      LeftComodule.cobarTensorCodegeneracy_comp_cobarTensorCoface_of_lt Q q a j this (by omega)]

/-- Needed for `RightComodule.normalizedCobarComplex`: the cosimplicial identity
`s_j d_{i+1} = d_i s_j` (`j < i`) of the cobar construction.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_castSucc_comp_cobarCoface
    (P : RightComodule R C M) (Q : LeftComodule R C N) (q : ℕ) {i : Fin (q + 2)}
    {j : Fin (q + 1)} (h : j.castSucc < i) :
    cobarCodegeneracy R C M N (q + 1) j.castSucc ∘ₗ P.cobarCoface Q (q + 1) i.succ =
      P.cobarCoface Q q i ∘ₗ cobarCodegeneracy R C M N q j := by
  induction i using Fin.cases with
  | zero => exact absurd h (by simp only [not_lt_zero, not_false_eq_true])
  | succ a =>
    change (cobarTensorCodegeneracy R C N (q + 1) j).lTensor M ∘ₗ
        (Q.cobarTensorCoface (q + 1) (a + 1)).lTensor M =
      (Q.cobarTensorCoface q a).lTensor M ∘ₗ (cobarTensorCodegeneracy R C N q j).lTensor M
    have : (j : ℕ) ≤ a := by
      have := Fin.lt_def.1 h
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      LeftComodule.cobarTensorCodegeneracy_comp_cobarTensorCoface_of_le Q q j a this (by omega)]

/-- Obligation of `RightComodule.normalizedCobarComplex`: below the two faces `d_j`, `d_{j+1}`
that `s_j` splits, `s_j d_i x = d_i s_{j-1} x = 0` for `x` in the normalized term.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_cobarCoface_of_lt (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) (x : cobarObj R C M N p)
    (hx : x ∈ normalizedCobar R C M N p) (j : Fin (p + 1)) (i : Fin (p + 2))
    (h : i < j.castSucc) : cobarCodegeneracy R C M N p j (P.cobarCoface Q p i x) = 0 := by
  cases p with
  | zero => exact absurd h (by simp only [Nat.reduceAdd, Fin.fin_one_eq_zero j, Fin.isValue,
      Fin.castSucc_zero, not_lt_zero, not_false_eq_true])
  | succ q =>
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp only
      [Fin.castSucc_zero, not_lt_zero] at h)
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_le (Fin.le_last _)).ne
    have hj' := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx j')
    rw [← LinearMap.comp_apply, RightComodule.cobarCodegeneracy_succ_comp_cobarCoface P Q q
      (by rw [← Fin.succ_castSucc] at h; exact Fin.le_castSucc_iff.2 h),
      LinearMap.comp_apply, hj', map_zero]

/-- Obligation of `RightComodule.normalizedCobarComplex`: above the two faces `d_j`, `d_{j+1}`
that `s_j` splits, `s_j d_i x = d_{i-1} s_j x = 0` for `x` in the normalized term.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_cobarCoface_of_gt (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) (x : cobarObj R C M N p)
    (hx : x ∈ normalizedCobar R C M N p) (j : Fin (p + 1)) (i : Fin (p + 2))
    (h' : j.succ < i) : cobarCodegeneracy R C M N p j (P.cobarCoface Q p i x) = 0 := by
  cases p with
  | zero => exact absurd h' (by simp only [Nat.reduceAdd, Fin.fin_one_eq_zero j,
      Fin.isValue, Fin.succ_zero_eq_one, not_lt]; omega)
  | succ q =>
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (show i ≠ 0 by
      rintro rfl; simp only [not_lt_zero] at h')
    have hj : j ≠ Fin.last _ := by
      rintro rfl
      exact absurd h' (by
        simp only [Fin.succ_last, Nat.succ_eq_add_one, Fin.lt_def, Fin.val_last,
          Fin.val_succ, Order.lt_add_one_iff, Order.add_one_le_iff, not_lt]
        omega)
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
    have hj' := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx j')
    rw [← LinearMap.comp_apply, RightComodule.cobarCodegeneracy_castSucc_comp_cobarCoface P Q q
      (Fin.succ_lt_succ_iff.1 h'), LinearMap.comp_apply, hj', map_zero]

/-- Obligation of `RightComodule.normalizedCobarComplex`: `s_j d_i x` for `x` in the normalized
term is `x` for `i = j, j + 1` and `0` otherwise.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarCodegeneracy_cobarCoface_of_mem (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) (x : cobarObj R C M N p)
    (hx : x ∈ normalizedCobar R C M N p) (j : Fin (p + 1)) (i : Fin (p + 2)) :
    cobarCodegeneracy R C M N p j (P.cobarCoface Q p i x) =
      (if i = j.castSucc then x else 0) + (if i = j.succ then x else 0) := by
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne
  rcases lt_trichotomy i j.castSucc with h | rfl | h
  · rw [if_neg h.ne, if_neg (h.trans Fin.castSucc_lt_succ).ne, add_zero]
    exact RightComodule.cobarCodegeneracy_cobarCoface_of_lt P Q p x hx j i h
  · rw [if_pos rfl, if_neg hne, add_zero, ← LinearMap.comp_apply,
      RightComodule.cobarCodegeneracy_comp_cobarCoface_castSucc, LinearMap.id_apply]
  · rcases (Fin.castSucc_lt_iff_succ_le.1 h).eq_or_lt with h' | h'
    · subst h'
      rw [if_neg hne.symm, if_pos rfl, zero_add, ← LinearMap.comp_apply,
        RightComodule.cobarCodegeneracy_comp_cobarCoface_succ, LinearMap.id_apply]
    · rw [if_neg h.ne', if_neg h'.ne', add_zero]
      exact RightComodule.cobarCodegeneracy_cobarCoface_of_gt P Q p x hx j i h'

/-- Obligation of `RightComodule.normalizedCobarComplex`: `δ` maps `∩_{j<p} ker s_j` into
`∩_{j<p+1} ker s_j`, as `s_j δ x = (-1)^j x + (-1)^{j+1} x = 0` when every `s_k x = 0`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.cobarDifferential_mem_normalizedCobar (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) (x : cobarObj R C M N p)
    (hx : x ∈ normalizedCobar R C M N p) :
    P.cobarDifferential Q p x ∈ normalizedCobar R C M N (p + 1) := by
  refine (Submodule.mem_iInf _).2 fun j ↦ LinearMap.mem_ker.2 ?_
  simp only [RightComodule.cobarDifferential, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_zsmul, RightComodule.cobarCodegeneracy_cobarCoface_of_mem P Q p x hx,
    smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    add_neg_cancel]

variable (R C M N) in
/-- Auxiliary for `RightComodule.normalizedCobarComplex`: its term `C^p_Γ(M, N)`, the submodule
`Coalgebra.normalizedCobar`, as an object of `ModuleCat R`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private def Coalgebra.normalizedCobarObj (p : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (normalizedCobar R C M N p)

/-- Auxiliary for `RightComodule.normalizedCobarComplex`: the differential `δ` restricted to the
normalized terms, `C^p_Γ(M, N) → C^{p+1}_Γ(M, N)`, as a morphism of `ModuleCat R`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private def RightComodule.normalizedCobarDifferential (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) :
    normalizedCobarObj R C M N p ⟶ normalizedCobarObj R C M N (p + 1) :=
  ModuleCat.ofHom ((P.cobarDifferential Q p).restrict
    (RightComodule.cobarDifferential_mem_normalizedCobar P Q p))

/-- Obligation of `RightComodule.normalizedCobarComplex`: `δ ∘ δ = 0` on the normalized terms,
read off `RightComodule.cobarDifferential_comp_cobarDifferential`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
private theorem RightComodule.normalizedCobarDifferential_comp (P : RightComodule R C M)
    (Q : LeftComodule R C N) (p : ℕ) :
    P.normalizedCobarDifferential Q p ≫ P.normalizedCobarDifferential Q (p + 1) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext
    (LinearMap.congr_fun (RightComodule.cobarDifferential_comp_cobarDifferential P Q p) x.1))

/-- Auxiliary for the obligations of `RightComodule.externalTensor`: the shuffle
`(M ⊗ (C ⊗ C)) ⊗ (M' ⊗ (C' ⊗ C')) → (M ⊗ M') ⊗ ((C ⊗ C') ⊗ (C ⊗ C'))`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def RightComodule.externalTensorShuffle (R C C' M M' : Type u) [CommRing R]
    [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] :
    (M ⊗[R] (C ⊗[R] C)) ⊗[R] (M' ⊗[R] (C' ⊗[R] C')) →ₗ[R]
      (M ⊗[R] M') ⊗[R] ((C ⊗[R] C') ⊗[R] (C ⊗[R] C')) :=
  (tensorTensorTensorComm R C C C' C').toLinearMap.lTensor (M ⊗[R] M') ∘ₗ
    (tensorTensorTensorComm R M (C ⊗[R] C) M' (C' ⊗[R] C')).toLinearMap

/-- Obligation of `RightComodule.externalTensor`: `(ν ⊗ 1) ∘ ν` on `M ⊗ M'` is the shuffle of
`(ν_M ⊗ 1) ∘ ν_M` and `(ν_M' ⊗ 1) ∘ ν_M'`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.externalTensor_coassoc_left (P : RightComodule R C M)
    (P' : RightComodule R C' M') (u : M ⊗[R] C) (v : M' ⊗[R] C') :
    TensorProduct.assoc R (M ⊗[R] M') (C ⊗[R] C') (C ⊗[R] C')
      (((tensorTensorTensorComm R M C M' C').toLinearMap ∘ₗ
        TensorProduct.map P.coact P'.coact).rTensor (C ⊗[R] C')
          (tensorTensorTensorComm R M C M' C' (u ⊗ₜ v))) =
      RightComodule.externalTensorShuffle R C C' M M'
        (TensorProduct.assoc R M C C (P.coact.rTensor C u) ⊗ₜ
          TensorProduct.assoc R M' C' C' (P'.coact.rTensor C' v)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u u' hu hu' => simp_all only [add_tmul, map_add]
  | tmul m a =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul]
    | add v v' hv hv' => simp_all only [LinearMap.rTensor_tmul, tmul_add, map_add]
    | tmul m' a' =>
      simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearEquiv.coe_coe]
      induction P.coact m using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x x' hx hx' => simp_all only [add_tmul, map_add]
      | tmul m₀ c =>
        induction P'.coact m' using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, zero_tmul, assoc_tmul]
        | add y y' hy hy' => simp_all only [assoc_tmul, tmul_add, map_add, add_tmul]
        | tmul m₀' c' => simp only [tensorTensorTensorComm_tmul, assoc_tmul,
            LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
              LinearMap.lTensor_tmul, RightComodule.externalTensorShuffle]

/-- Obligation of `RightComodule.externalTensor`: `(1 ⊗ Δ)` on `(M ⊗ M') ⊗ (C ⊗ C')` is the
shuffle of `1 ⊗ Δ_C` and `1 ⊗ Δ_C'`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.externalTensor_coassoc_right (u : M ⊗[R] C) (v : M' ⊗[R] C') :
    (comul (R := R) (A := C ⊗[R] C')).lTensor (M ⊗[R] M')
      (tensorTensorTensorComm R M C M' C' (u ⊗ₜ v)) =
      RightComodule.externalTensorShuffle R C C' M M'
        ((comul (R := R) (A := C)).lTensor M u ⊗ₜ (comul (R := R) (A := C')).lTensor M' v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u u' hu hu' => simp_all only [add_tmul, map_add]
  | tmul m a =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul]
    | add v v' hv hv' => simp_all only [LinearMap.lTensor_tmul, tmul_add, map_add]
    | tmul m' a' => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
        comul_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          RightComodule.externalTensorShuffle]; rfl

/-- Obligation of `RightComodule.externalTensor`: coassociativity of
`m ⊗ m' ↦ (m₀ ⊗ m'₀) ⊗ (m₁ ⊗ m'₁)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.externalTensor_coassoc (P : RightComodule R C M)
    (P' : RightComodule R C' M') :
    TensorProduct.assoc R (M ⊗[R] M') (C ⊗[R] C') (C ⊗[R] C') ∘ₗ
        ((tensorTensorTensorComm R M C M' C').toLinearMap ∘ₗ
          TensorProduct.map P.coact P'.coact).rTensor (C ⊗[R] C') ∘ₗ
        ((tensorTensorTensorComm R M C M' C').toLinearMap ∘ₗ
          TensorProduct.map P.coact P'.coact) =
      (comul (R := R) (A := C ⊗[R] C')).lTensor (M ⊗[R] M') ∘ₗ
        ((tensorTensorTensorComm R M C M' C').toLinearMap ∘ₗ
          TensorProduct.map P.coact P'.coact) := by
  refine TensorProduct.ext' fun m m' ↦ ?_
  have h := LinearMap.congr_fun P.coassoc m
  have h' := LinearMap.congr_fun P'.coassoc m'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h h' ⊢
  rw [TensorProduct.map_tmul, RightComodule.externalTensor_coassoc_left,
    RightComodule.externalTensor_coassoc_right, h, h']

/-- Obligation of `RightComodule.externalTensor`: `1 ⊗ ε` on `(M ⊗ M') ⊗ (C ⊗ C')` is
`(1 ⊗ ε_C) ⊗ (1 ⊗ ε_C')` after the shuffle.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.externalTensor_counit_apply (u : M ⊗[R] C) (v : M' ⊗[R] C') :
    TensorProduct.rid R (M ⊗[R] M') ((counit (R := R) (A := C ⊗[R] C')).lTensor (M ⊗[R] M')
      (tensorTensorTensorComm R M C M' C' (u ⊗ₜ v))) =
      TensorProduct.rid R M ((counit (R := R) (A := C)).lTensor M u) ⊗ₜ
        TensorProduct.rid R M' ((counit (R := R) (A := C')).lTensor M' v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u u' hu hu' => simp_all only [add_tmul, map_add]
  | tmul m a =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul, rid_tmul]
    | add v v' hv hv' => simp_all only [LinearMap.lTensor_tmul, rid_tmul, tmul_add, map_add]
    | tmul m' a' =>
      simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, counit_tmul,
          smul_eq_mul, mul_comm, rid_tmul, smul_tmul', tmul_smul, smul_smul]

/-- Obligation of `RightComodule.externalTensor`: counitality of
`m ⊗ m' ↦ (m₀ ⊗ m'₀) ⊗ (m₁ ⊗ m'₁)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.externalTensor_coact_counit (P : RightComodule R C M)
    (P' : RightComodule R C' M') :
    TensorProduct.rid R (M ⊗[R] M') ∘ₗ (counit (R := R) (A := C ⊗[R] C')).lTensor (M ⊗[R] M') ∘ₗ
        ((tensorTensorTensorComm R M C M' C').toLinearMap ∘ₗ
          TensorProduct.map P.coact P'.coact) = LinearMap.id := by
  refine TensorProduct.ext' fun m m' ↦ ?_
  have h := LinearMap.congr_fun P.coact_counit m
  have h' := LinearMap.congr_fun P'.coact_counit m'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h h' ⊢
  rw [TensorProduct.map_tmul, RightComodule.externalTensor_counit_apply, h, h']

/-- Auxiliary for the obligations of `LeftComodule.externalTensor`: the shuffle
`(C ⊗ (C ⊗ N)) ⊗ (C' ⊗ (C' ⊗ N')) → (C ⊗ C') ⊗ ((C ⊗ C') ⊗ (N ⊗ N'))`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def LeftComodule.externalTensorShuffle (R C C' N N' : Type u) [CommRing R]
    [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C'] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] :
    (C ⊗[R] (C ⊗[R] N)) ⊗[R] (C' ⊗[R] (C' ⊗[R] N')) →ₗ[R]
      (C ⊗[R] C') ⊗[R] ((C ⊗[R] C') ⊗[R] (N ⊗[R] N')) :=
  (tensorTensorTensorComm R C N C' N').toLinearMap.lTensor (C ⊗[R] C') ∘ₗ
    (tensorTensorTensorComm R C (C ⊗[R] N) C' (C' ⊗[R] N')).toLinearMap

/-- Obligation of `LeftComodule.externalTensor`: `(Δ ⊗ 1)` on `(C ⊗ C') ⊗ (N ⊗ N')` is the
shuffle of `Δ_C ⊗ 1` and `Δ_C' ⊗ 1`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.externalTensor_coassoc_left (u : C ⊗[R] N) (v : C' ⊗[R] N') :
    TensorProduct.assoc R (C ⊗[R] C') (C ⊗[R] C') (N ⊗[R] N')
      ((comul (R := R) (A := C ⊗[R] C')).rTensor (N ⊗[R] N')
        (tensorTensorTensorComm R C N C' N' (u ⊗ₜ v))) =
      LeftComodule.externalTensorShuffle R C C' N N'
        (TensorProduct.assoc R C C N ((comul (R := R) (A := C)).rTensor N u) ⊗ₜ
          TensorProduct.assoc R C' C' N' ((comul (R := R) (A := C')).rTensor N' v)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u u' hu hu' => simp_all only [add_tmul, map_add]
  | tmul c n =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul]
    | add v v' hv hv' => simp_all only [LinearMap.rTensor_tmul, tmul_add, map_add]
    | tmul c' n' =>
      simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
        TensorProduct.comul_tmul]
      induction comul (R := R) c using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x x' hx hx' => simp_all only [add_tmul, map_add]
      | tmul a b =>
        induction comul (R := R) c' using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, zero_tmul, assoc_tmul]
        | add y y' hy hy' => simp_all only [assoc_tmul, tmul_add, map_add, add_tmul]
        | tmul a' b' => simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul,
            assoc_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
              tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
                LeftComodule.externalTensorShuffle]

/-- Obligation of `LeftComodule.externalTensor`: `1 ⊗ ν` after `ν` on `N ⊗ N'` is the shuffle of
`(1 ⊗ ν_N) ∘ ν_N` and `(1 ⊗ ν_N') ∘ ν_N'`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.externalTensor_coassoc_right (Q : LeftComodule R C N)
    (Q' : LeftComodule R C' N') (u : C ⊗[R] N) (v : C' ⊗[R] N') :
    (((tensorTensorTensorComm R C N C' N').toLinearMap ∘ₗ
      TensorProduct.map Q.coact Q'.coact)).lTensor (C ⊗[R] C')
        (tensorTensorTensorComm R C N C' N' (u ⊗ₜ v)) =
      LeftComodule.externalTensorShuffle R C C' N N'
        (Q.coact.lTensor C u ⊗ₜ Q'.coact.lTensor C' v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u u' hu hu' => simp_all only [add_tmul, map_add]
  | tmul c n =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul]
    | add v v' hv hv' => simp_all only [LinearMap.lTensor_tmul, tmul_add, map_add]
    | tmul c' n' => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_tmul,
          LeftComodule.externalTensorShuffle]

/-- Obligation of `LeftComodule.externalTensor`: coassociativity of
`n ⊗ n' ↦ (n₋₁ ⊗ n'₋₁) ⊗ (n₀ ⊗ n'₀)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.externalTensor_coassoc (Q : LeftComodule R C N)
    (Q' : LeftComodule R C' N') :
    TensorProduct.assoc R (C ⊗[R] C') (C ⊗[R] C') (N ⊗[R] N') ∘ₗ
        (comul (R := R) (A := C ⊗[R] C')).rTensor (N ⊗[R] N') ∘ₗ
        ((tensorTensorTensorComm R C N C' N').toLinearMap ∘ₗ
          TensorProduct.map Q.coact Q'.coact) =
      ((tensorTensorTensorComm R C N C' N').toLinearMap ∘ₗ
          TensorProduct.map Q.coact Q'.coact).lTensor (C ⊗[R] C') ∘ₗ
        ((tensorTensorTensorComm R C N C' N').toLinearMap ∘ₗ
          TensorProduct.map Q.coact Q'.coact) := by
  refine TensorProduct.ext' fun n n' ↦ ?_
  have h := LinearMap.congr_fun Q.coassoc n
  have h' := LinearMap.congr_fun Q'.coassoc n'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h h' ⊢
  rw [TensorProduct.map_tmul, LeftComodule.externalTensor_coassoc_left,
    LeftComodule.externalTensor_coassoc_right, h, h']

/-- Obligation of `LeftComodule.externalTensor`: `ε ⊗ 1` on `(C ⊗ C') ⊗ (N ⊗ N')` is
`(ε_C ⊗ 1) ⊗ (ε_C' ⊗ 1)` after the shuffle.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.externalTensor_counit_apply (u : C ⊗[R] N) (v : C' ⊗[R] N') :
    TensorProduct.lid R (N ⊗[R] N') ((counit (R := R) (A := C ⊗[R] C')).rTensor (N ⊗[R] N')
      (tensorTensorTensorComm R C N C' N' (u ⊗ₜ v))) =
      TensorProduct.lid R N ((counit (R := R) (A := C)).rTensor N u) ⊗ₜ
        TensorProduct.lid R N' ((counit (R := R) (A := C')).rTensor N' v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u u' hu hu' => simp_all only [add_tmul, map_add]
  | tmul c n =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul, lid_tmul]
    | add v v' hv hv' => simp_all only [LinearMap.rTensor_tmul, lid_tmul, tmul_add, map_add]
    | tmul c' n' =>
      simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, counit_tmul,
          smul_eq_mul, mul_comm, lid_tmul, smul_tmul', tmul_smul, smul_smul]

/-- Obligation of `LeftComodule.externalTensor`: counitality of
`n ⊗ n' ↦ (n₋₁ ⊗ n'₋₁) ⊗ (n₀ ⊗ n'₀)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.externalTensor_counit_coact (Q : LeftComodule R C N)
    (Q' : LeftComodule R C' N') :
    TensorProduct.lid R (N ⊗[R] N') ∘ₗ (counit (R := R) (A := C ⊗[R] C')).rTensor (N ⊗[R] N') ∘ₗ
        ((tensorTensorTensorComm R C N C' N').toLinearMap ∘ₗ
          TensorProduct.map Q.coact Q'.coact) = LinearMap.id := by
  refine TensorProduct.ext' fun n n' ↦ ?_
  have h := LinearMap.congr_fun Q.counit_coact n
  have h' := LinearMap.congr_fun Q'.counit_coact n'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h h' ⊢
  rw [TensorProduct.map_tmul, LeftComodule.externalTensor_counit_apply, h, h']

end DefinitionObligations

section Complex

variable {R C M N : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The cobar complex `C^•(M, Γ, N)`, `p ↦ M ⊗ Γ^{⊗p} ⊗ N` with `δ = Σ (-1)^i d_i`. The
obligation `δ ∘ δ = 0` is proved from the cosimplicial identity `d_{j+1} d_i = d_i d_j` (`i ≤ j`).
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
def RightComodule.cobarComplex (P : RightComodule R C M) (Q : LeftComodule R C N) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun p ↦ cobarObj R C M N p)
    (fun p ↦ ModuleCat.ofHom (P.cobarDifferential Q p))
    (RightComodule.cobarDifferential_comp_cobarDifferential_ofHom P Q)

/-- The normalized cobar complex `C^•_Γ(M, N)`, `p ↦ ∩_{j<p} ker s_j` with `δ` restricted. The
obligation that `δ` preserves `∩ ker s_j` is proved from the codegeneracy–coface identities
`s_j d_j = s_j d_{j+1} = 1`, `s_{j+1} d_i = d_i s_j` (`i ≤ j`), `s_j d_{i+1} = d_i s_j` (`j < i`).
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
def RightComodule.normalizedCobarComplex (P : RightComodule R C M) (Q : LeftComodule R C N) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (normalizedCobarObj R C M N) (P.normalizedCobarDifferential Q)
    (RightComodule.normalizedCobarDifferential_comp P Q)

/-- The inclusion of the normalized cobar complex into the cobar complex.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-cobar-complex. -/
def RightComodule.normalizedCobarInclusion (P : RightComodule R C M) (Q : LeftComodule R C N) :
    P.normalizedCobarComplex Q ⟶ P.cobarComplex Q :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (normalizedCobar R C M N p).subtype) fun p ↦ by
    ext x
    simp only [RightComodule.cobarComplex, RightComodule.normalizedCobarComplex,
      RightComodule.normalizedCobarDifferential, CochainComplex.of_d]
    rfl

end Complex

section AlexanderWhitney

variable {R C C' M N M' N' : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup C'] [Module R C'] [Coalgebra R C'] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- The external right `Γ ⊗ Γ'`-comodule `M ⊗ M'` of a right `Γ`-comodule `M` and a right
`Γ'`-comodule `M'`, over Mathlib's tensor-product coalgebra: `m ⊗ m' ↦ (m₀ ⊗ m'₀) ⊗ (m₁ ⊗ m'₁)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def RightComodule.externalTensor (P : RightComodule R C M) (P' : RightComodule R C' M') :
    RightComodule R (C ⊗[R] C') (M ⊗[R] M') where
  coact := (tensorTensorTensorComm R M C M' C').toLinearMap ∘ₗ TensorProduct.map P.coact P'.coact
  coassoc := RightComodule.externalTensor_coassoc P P'
  coact_counit := RightComodule.externalTensor_coact_counit P P'

/-- The external left `Γ ⊗ Γ'`-comodule `N ⊗ N'` of a left `Γ`-comodule `N` and a left
`Γ'`-comodule `N'`, over Mathlib's tensor-product coalgebra: `n ⊗ n' ↦ (n₋₁ ⊗ n'₋₁) ⊗ (n₀ ⊗ n'₀)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def LeftComodule.externalTensor (Q : LeftComodule R C N) (Q' : LeftComodule R C' N') :
    LeftComodule R (C ⊗[R] C') (N ⊗[R] N') where
  coact := (tensorTensorTensorComm R C N C' N').toLinearMap ∘ₗ TensorProduct.map Q.coact Q'.coact
  coassoc := LeftComodule.externalTensor_coassoc Q Q'
  counit_coact := LeftComodule.externalTensor_counit_coact Q Q'

/-- The front `p`-coface `d_0^p : M ⊗ X → M ⊗ Γ^{⊗p} ⊗ X`, `m ⊗ x ↦ m_0 ⊗ m_1 ⊗ ⋯ ⊗ m_p ⊗ x`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def RightComodule.cobarFront (P : RightComodule R C M) (X : Type u) [AddCommGroup X]
    [Module R X] : (p : ℕ) → M ⊗[R] X →ₗ[R] M ⊗[R] cobarTensor R C X p
  | 0 => LinearMap.id
  | p + 1 => P.cobarCofaceZero (cobarTensor R C X p) ∘ₗ cobarFront P X p

/-- The back `q`-coface `N → Γ^{⊗q} ⊗ N`, `n ↦ n_1 ⊗ ⋯ ⊗ n_q ⊗ n_{q+1}` (last coface `q` times).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def LeftComodule.cobarBack (Q : LeftComodule R C N) : (q : ℕ) → N →ₗ[R] cobarTensor R C N q
  | 0 => LinearMap.id
  | q + 1 => Q.cobarTensorCoface q q ∘ₗ cobarBack Q q

variable (R C C') in
/-- The shuffle `(Γ^{⊗p} ⊗ X) ⊗ (Γ'^{⊗p} ⊗ X') → (Γ ⊗ Γ')^{⊗p} ⊗ (X ⊗ X')` pairing factors.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def Coalgebra.cobarTensorZip (X X' : Type u) [AddCommGroup X] [Module R X] [AddCommGroup X']
    [Module R X'] : (p : ℕ) →
      cobarTensor R C X p ⊗[R] cobarTensor R C' X' p →ₗ[R] cobarTensor R (C ⊗[R] C') (X ⊗[R] X') p
  | 0 => LinearMap.id
  | p + 1 => (cobarTensorZip X X' p).lTensor (C ⊗[R] C') ∘ₗ
      (tensorTensorTensorComm R C (cobarTensor R C X p) C' (cobarTensor R C' X' p)).toLinearMap

variable (R C) in
/-- The regrouping `Γ^{⊗p} ⊗ (Γ^{⊗q} ⊗ X) ≅ Γ^{⊗(q+p)} ⊗ X`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def Coalgebra.cobarTensorAdd (X : Type u) [AddCommGroup X] [Module R X] (q : ℕ) :
    (p : ℕ) → cobarTensor R C (cobarTensor R C X q) p ≃ₗ[R] cobarTensor R C X (q + p)
  | 0 => LinearEquiv.refl R (cobarTensor R C X q)
  | p + 1 => (cobarTensorAdd X q p).lTensor C

/-- The Alexander–Whitney pairing
`C^p(M, Γ, N) ⊗ C^q(M', Γ', N') → C^{q+p}(M ⊗ M', Γ ⊗ Γ', N ⊗ N')` (degree `q + p`, the
order in which `Coalgebra.cobarTensorAdd` regroups the factors),
`m[γ₁|⋯|γ_p]n ⊗ m'[γ'₁|⋯|γ'_q]n' ↦`
`m ⊗ m'₀ [γ₁ ⊗ m'₁|⋯|γ_p ⊗ m'_p|n₁ ⊗ γ'₁|⋯|n_q ⊗ γ'_q] n_{q+1} ⊗ n'`
(back `q`-coface on `N`, front `p`-coface on `M'`, then the shuffle; no sign, being ungraded).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def LeftComodule.alexanderWhitney (Q : LeftComodule R C N) (P' : RightComodule R C' M')
    (M N' : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N'] [Module R N'] (p q : ℕ) :
    cobarObj R C M N p ⊗[R] cobarObj R C' M' N' q →ₗ[R]
      cobarObj R (C ⊗[R] C') (M ⊗[R] M') (N ⊗[R] N') (q + p) :=
  ((cobarTensorAdd R (C ⊗[R] C') (N ⊗[R] N') q p).toLinearMap ∘ₗ
      cobarTensorMap LinearMap.id (cobarTensorZip R C C' N N' q) p ∘ₗ
      cobarTensorZip R C C' (cobarTensor R C N q) (cobarTensor R C' N' q) p).lTensor (M ⊗[R] M') ∘ₗ
    (tensorTensorTensorComm R M _ M' _).toLinearMap ∘ₗ
    TensorProduct.map ((cobarTensorMap LinearMap.id (Q.cobarBack q) p).lTensor M)
      (P'.cobarFront (cobarTensor R C' N' q) p)

/-- A family `f p q : K₁^p ⊗ K₂^q → K^{p+q}` of linear maps is a pairing of cochain complexes: it
satisfies the Leibniz identity `d(f(x ⊗ y)) = f(dx ⊗ y) + (-1)^p f(x ⊗ dy)` (ungraded: no Koszul
sign), so that it is a map of complexes `K₁ ⊗ K₂ → K`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def CochainComplex.IsLeibnizPairing (K₁ K₂ K : CochainComplex (ModuleCat.{u} R) ℕ)
    (f : (p q : ℕ) → K₁.X p ⊗[R] K₂.X q →ₗ[R] K.X (p + q)) : Prop :=
  ∀ p q, (K.d (p + q) (p + q + 1)).hom ∘ₗ f p q =
    (K.XIsoOfEq (Nat.succ_add p q)).hom.hom ∘ₗ f (p + 1) q ∘ₗ
        (K₁.d p (p + 1)).hom.rTensor (K₂.X q) +
      (-1 : ℤ) ^ p • (f p (q + 1) ∘ₗ (K₂.d q (q + 1)).hom.lTensor (K₁.X p))

section DefinitionObligations

/-- Auxiliary for `RightComodule.cobarAlexanderWhitney`: transport along `a = b` in a family of
modules.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def cobarCast {R : Type u} [CommRing R] (X : ℕ → ModuleCat.{u} R) {a b : ℕ} (h : a = b) :
    X a →ₗ[R] X b :=
  (eqToHom (congrArg X h)).hom

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: transport along `a = a` is the identity.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarCast_self {R : Type u} [CommRing R] (X : ℕ → ModuleCat.{u} R) {a : ℕ}
    (h : a = a) : cobarCast X h = LinearMap.id := by
  simp only [cobarCast, eqToHom_refl, ModuleCat.hom_id]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: transports compose.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarCast_comp {R : Type u} [CommRing R] (X : ℕ → ModuleCat.{u} R) {a b c : ℕ}
    (h : a = b) (h' : b = c) : cobarCast X h' ∘ₗ cobarCast X h = cobarCast X (h.trans h') := by
  subst h h'
  simp only [cobarCast_self, LinearMap.id_comp]

omit [Coalgebra R C] in
/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `1 ⊗ -` commutes with transport.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarCast_lTensor (X : Type u) [AddCommGroup X] [Module R X] {a b : ℕ}
    (h : a = b) : (cobarCast (cobarTensor R C X) h).lTensor C =
      cobarCast (cobarTensor R C X) (a := a + 1) (b := b + 1) (by omega) := by
  subst h
  simp only [cobarCast_self, LinearMap.lTensor_id]
  rfl

omit [Coalgebra R C] in
/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `1_M ⊗ -` commutes with transport.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarCast_lTensor_obj {a b : ℕ} (h : a = b) :
    (cobarCast (cobarTensor R C N) h).lTensor M = cobarCast (cobarObj R C M N) h := by
  subst h
  simp only [cobarCast_self, LinearMap.lTensor_id]

/-- Auxiliary for `RightComodule.cobarAlexanderWhitney`: the coface `d_k` indexed by `k : ℕ`
(`d_{p+1}` for every `k ≥ p + 1`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def RightComodule.cobarCofaceNat (P : RightComodule R C M) (Q : LeftComodule R C N)
    (n : ℕ) : ℕ → (cobarObj R C M N n →ₗ[R] cobarObj R C M N (n + 1))
  | 0 => P.cobarCofaceZero (cobarTensor R C N n)
  | k + 1 => (Q.cobarTensorCoface n k).lTensor M

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_i = d_{(i : ℕ)}`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCoface_eq_cobarCofaceNat (P : RightComodule R C M)
    (Q : LeftComodule R C N) (n : ℕ) (i : Fin (n + 2)) :
    P.cobarCoface Q n i = P.cobarCofaceNat Q n i := by
  cases i using Fin.cases <;> rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `δ = Σ_{k < n+2} (-1)^k d_k`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarDifferential_eq_sum_range (P : RightComodule R C M)
    (Q : LeftComodule R C N) (n : ℕ) :
    P.cobarDifferential Q n =
      ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k • P.cobarCofaceNat Q n k := by
  simp only [RightComodule.cobarDifferential, RightComodule.cobarCoface_eq_cobarCofaceNat]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℤ) ^ k • P.cobarCofaceNat Q n k) (n + 2)

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `δ` commutes with transport.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarDifferential_cobarCast (P : RightComodule R C M)
    (Q : LeftComodule R C N) {a b : ℕ} (h : a = b) :
    P.cobarDifferential Q b ∘ₗ cobarCast (cobarObj R C M N) h =
      cobarCast (cobarObj R C M N) (congrArg (· + 1) h) ∘ₗ P.cobarDifferential Q a := by
  subst h
  simp only [cobarCast_self, LinearMap.comp_id, LinearMap.id_comp]

/-- Needed for `RightComodule.cobarAlexanderWhitney`: `d_k` commutes with transport.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCofaceNat_cobarCast (P : RightComodule R C M)
    (Q : LeftComodule R C N) {a b : ℕ} (h : a = b) (k : ℕ) :
    P.cobarCofaceNat Q b k ∘ₗ cobarCast (cobarObj R C M N) h =
      cobarCast (cobarObj R C M N) (congrArg (· + 1) h) ∘ₗ P.cobarCofaceNat Q a k := by
  subst h
  simp only [cobarCast_self, LinearMap.comp_id, LinearMap.id_comp]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_{n+2} d_k = d_k d_{n+1}`
(`k ≤ n + 1`).
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCofaceNat_last_comp (P : RightComodule R C M)
    (Q : LeftComodule R C N) (n k : ℕ) (hk : k ≤ n + 1) :
    P.cobarCofaceNat Q (n + 1) (n + 1 + 1) ∘ₗ P.cobarCofaceNat Q n k =
      P.cobarCofaceNat Q (n + 1) k ∘ₗ P.cobarCofaceNat Q n (n + 1) := by
  rcases k with _ | k
  · exact RightComodule.cobarCofaceZero_natural P (Q.cobarTensorCoface n n)
  · change (Q.cobarTensorCoface (n + 1) (n + 1)).lTensor M ∘ₗ
        (Q.cobarTensorCoface n k).lTensor M =
      (Q.cobarTensorCoface (n + 1) k).lTensor M ∘ₗ (Q.cobarTensorCoface n n).lTensor M
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      LeftComodule.cobarTensorCoface_comp_cobarTensorCoface Q n k n (by omega) le_rfl]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_{k+1} d_0 = d_0 d_k`.
See more: bruner-rognes-ass-tmf, Definition 2.12.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCofaceNat_succ_comp_zero (P : RightComodule R C M)
    (Q : LeftComodule R C N) (n k : ℕ) :
    P.cobarCofaceNat Q (n + 1) (k + 1) ∘ₗ P.cobarCofaceNat Q n 0 =
      P.cobarCofaceNat Q (n + 1) 0 ∘ₗ P.cobarCofaceNat Q n k := by
  rcases k with _ | k
  · exact RightComodule.cobarCofaceZero_comp_cobarCofaceZero P (cobarTensor R C N n)
  · exact RightComodule.cobarCofaceZero_natural P (Q.cobarTensorCoface n k)

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the back `(q+1)`-coface is `ν_N` followed
by the back `q`-coface.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarBack_succ (Q : LeftComodule R C N) (q : ℕ) :
    Q.cobarBack (q + 1) = (Q.cobarBack q).lTensor C ∘ₗ Q.coact := by
  induction q with
  | zero =>
    change Q.coact ∘ₗ LinearMap.id = (LinearMap.id : N →ₗ[R] N).lTensor C ∘ₗ Q.coact
    rw [LinearMap.lTensor_id]
    rfl
  | succ q ih =>
    change Q.cobarTensorCoface (q + 1) (q + 1) ∘ₗ Q.cobarBack (q + 1) =
      (Q.cobarTensorCoface q q ∘ₗ Q.cobarBack q).lTensor C ∘ₗ Q.coact
    rw [ih, LinearMap.lTensor_comp, LinearMap.comp_assoc]
    rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: every coface after the back `q`-coface
is the back `(q+1)`-coface.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarTensorCoface_cobarBack (Q : LeftComodule R C N) :
    ∀ (q j : ℕ), j ≤ q → Q.cobarTensorCoface q j ∘ₗ Q.cobarBack q = Q.cobarBack (q + 1) := by
  intro q
  induction q with
  | zero => intro j _; rfl
  | succ q ih =>
    intro j hj
    rcases Nat.lt_or_ge j (q + 1) with h | h
    · change Q.cobarTensorCoface (q + 1) j ∘ₗ (Q.cobarTensorCoface q q ∘ₗ Q.cobarBack q) =
        Q.cobarTensorCoface (q + 1) (q + 1) ∘ₗ Q.cobarBack (q + 1)
      rw [← LinearMap.comp_assoc, ← LeftComodule.cobarTensorCoface_comp_cobarTensorCoface Q q j q
        (by omega) le_rfl, LinearMap.comp_assoc, ih j (by omega)]
    · obtain rfl : j = q + 1 := by omega
      rfl

/-- Auxiliary for `RightComodule.cobarAlexanderWhitney` (the tensor part of `L`):
`Γ^{⊗p} ⊗ N → Γ^{⊗(q+p)} ⊗ N`, the back `q`-coface on `N`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def LeftComodule.cobarBackAdd (Q : LeftComodule R C N) (q : ℕ) :
    (p : ℕ) → cobarTensor R C N p →ₗ[R] cobarTensor R C N (q + p)
  | 0 => Q.cobarBack q
  | p + 1 => (cobarBackAdd Q q p).lTensor C

variable (M) in
/-- Auxiliary for `RightComodule.cobarAlexanderWhitney`: `L = (d_last)^q :
C^p(M, Γ, N) → C^{q+p}(M, Γ, N)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def LeftComodule.cobarLast (Q : LeftComodule R C N) (q p : ℕ) :
    cobarObj R C M N p →ₗ[R] cobarObj R C M N (q + p) :=
  (Q.cobarBackAdd q p).lTensor M

variable (N) in
/-- Auxiliary for `RightComodule.cobarAlexanderWhitney`: `F = (d_0)^p :
C^q(M, Γ, N) → C^{q+p}(M, Γ, N)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def RightComodule.cobarFirst (P : RightComodule R C M) (q : ℕ) :
    (p : ℕ) → cobarObj R C M N q →ₗ[R] cobarObj R C M N (q + p)
  | 0 => LinearMap.id
  | p + 1 => P.cobarCofaceZero (cobarTensor R C N (q + p)) ∘ₗ cobarFirst P q p

variable (R C C' M N M' N') in
/-- Auxiliary for `RightComodule.cobarAlexanderWhitney`: the levelwise product
`⊠ : C^n(M, Γ, N) ⊗ C^n(M', Γ', N') → C^n(M ⊗ M', Γ ⊗ Γ', N ⊗ N')`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private def cobarBox (n : ℕ) : cobarObj R C M N n ⊗[R] cobarObj R C' M' N' n →ₗ[R]
    cobarObj R (C ⊗[R] C') (M ⊗[R] M') (N ⊗[R] N') n :=
  (cobarTensorZip R C C' N N' n).lTensor (M ⊗[R] M') ∘ₗ
    (tensorTensorTensorComm R M (cobarTensor R C N n) M' (cobarTensor R C' N' n)).toLinearMap

omit [Coalgebra R C] [Coalgebra R C'] in
/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `⊠` commutes with transport.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarBox_cobarCast {a b : ℕ} (h : a = b) :
    cobarBox R C C' M N M' N' b ∘ₗ TensorProduct.map (cobarCast (cobarObj R C M N) h)
        (cobarCast (cobarObj R C' M' N') h) =
      cobarCast (cobarObj R (C ⊗[R] C') (M ⊗[R] M') (N ⊗[R] N')) h ∘ₗ
        cobarBox R C C' M N M' N' a := by
  subst h
  simp only [cobarCast_self, TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the middle swap is natural in the two
right-hand factors.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem tensorTensorTensorComm_comp_lTensor_map {A A' X X' Y Y' : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup X] [Module R X]
    [AddCommGroup X'] [Module R X'] [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
    [Module R Y'] (f : X →ₗ[R] Y) (g : X' →ₗ[R] Y') :
    (tensorTensorTensorComm R A Y A' Y').toLinearMap ∘ₗ TensorProduct.map (f.lTensor A)
      (g.lTensor A') =
      (TensorProduct.map f g).lTensor (A ⊗[R] A') ∘ₗ
        (tensorTensorTensorComm R A X A' X').toLinearMap :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `AW` is `⊠ ∘ (L ⊗ F)` (regrouping part).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarTensorAdd_comp_cobarTensorMap (Q : LeftComodule R C N)
    (q p : ℕ) : (cobarTensorAdd R C N q p).toLinearMap ∘ₗ
      cobarTensorMap LinearMap.id (Q.cobarBack q) p = Q.cobarBackAdd q p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change ((cobarTensorAdd R C N q p).toLinearMap).lTensor C ∘ₗ
      (cobarTensorMap LinearMap.id (Q.cobarBack q) p).lTensor C = _
    rw [← LinearMap.lTensor_comp, ih]
    rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `AW` is `⊠ ∘ (L ⊗ F)` (front part).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarTensorAdd_comp_cobarFront (P : RightComodule R C M)
    (q p : ℕ) : (cobarTensorAdd R C N q p).toLinearMap.lTensor M ∘ₗ
      P.cobarFront (cobarTensor R C N q) p = P.cobarFirst N q p := by
  induction p with
  | zero =>
    change (LinearMap.id : cobarTensor R C N q →ₗ[R] _).lTensor M ∘ₗ LinearMap.id = _
    rw [LinearMap.lTensor_id]
    rfl
  | succ p ih =>
    change (((cobarTensorAdd R C N q p).toLinearMap).lTensor C).lTensor M ∘ₗ
      (P.cobarCofaceZero _ ∘ₗ P.cobarFront (cobarTensor R C N q) p) = _
    rw [← LinearMap.comp_assoc, RightComodule.cobarCofaceZero_natural, LinearMap.comp_assoc, ih]
    rfl

omit [Coalgebra R C] [Coalgebra R C'] in
/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `AW` is `⊠ ∘ (L ⊗ F)` (shuffle part).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarTensorZip_comp_map_cobarTensorAdd (q p : ℕ) :
    cobarTensorZip R C C' N N' (q + p) ∘ₗ TensorProduct.map (cobarTensorAdd R C N q p).toLinearMap
      (cobarTensorAdd R C' N' q p).toLinearMap =
      (cobarTensorAdd R (C ⊗[R] C') (N ⊗[R] N') q p).toLinearMap ∘ₗ
        cobarTensorMap LinearMap.id (cobarTensorZip R C C' N N' q) p ∘ₗ
          cobarTensorZip R C C' (cobarTensor R C N q) (cobarTensor R C' N' q) p := by
  induction p with
  | zero =>
    change cobarTensorZip R C C' N N' q ∘ₗ TensorProduct.map LinearMap.id LinearMap.id =
      LinearMap.id ∘ₗ cobarTensorZip R C C' N N' q ∘ₗ LinearMap.id
    simp only [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]
  | succ p ih =>
    change ((cobarTensorZip R C C' N N' (q + p)).lTensor (C ⊗[R] C') ∘ₗ
        (tensorTensorTensorComm R C _ C' _).toLinearMap) ∘ₗ
        TensorProduct.map ((cobarTensorAdd R C N q p).toLinearMap.lTensor C)
          ((cobarTensorAdd R C' N' q p).toLinearMap.lTensor C') =
      ((cobarTensorAdd R (C ⊗[R] C') (N ⊗[R] N') q p).toLinearMap).lTensor (C ⊗[R] C') ∘ₗ
        (cobarTensorMap LinearMap.id (cobarTensorZip R C C' N N' q) p).lTensor (C ⊗[R] C') ∘ₗ
          (cobarTensorZip R C C' (cobarTensor R C N q) (cobarTensor R C' N' q) p).lTensor
            (C ⊗[R] C') ∘ₗ (tensorTensorTensorComm R C _ C' _).toLinearMap
    rw [LinearMap.comp_assoc, tensorTensorTensorComm_comp_lTensor_map, ← LinearMap.comp_assoc,
      ← LinearMap.lTensor_comp, ih, LinearMap.lTensor_comp, LinearMap.lTensor_comp]
    simp only [LinearMap.comp_assoc]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `AW = ⊠ ∘ (L ⊗ F)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.alexanderWhitney_eq_cobarBox (Q : LeftComodule R C N)
    (P' : RightComodule R C' M') (p q : ℕ) :
    Q.alexanderWhitney P' M N' p q = cobarBox R C C' M N M' N' (q + p) ∘ₗ
      TensorProduct.map (Q.cobarLast M q p) (P'.cobarFirst N' q p) := by
  have hT {W : Type u} [AddCommGroup W] [Module R W] (h : W →ₗ[R] _) :
      (tensorTensorTensorComm R M (cobarTensor R C N (q + p)) M'
        (cobarTensor R C' N' (q + p))).toLinearMap ∘ₗ
        TensorProduct.map ((cobarTensorAdd R C N q p).toLinearMap.lTensor M)
          ((cobarTensorAdd R C' N' q p).toLinearMap.lTensor M') ∘ₗ h =
      (TensorProduct.map (cobarTensorAdd R C N q p).toLinearMap
        (cobarTensorAdd R C' N' q p).toLinearMap).lTensor (M ⊗[R] M') ∘ₗ
        (tensorTensorTensorComm R M _ M' _).toLinearMap ∘ₗ h := by
    rw [← LinearMap.comp_assoc, tensorTensorTensorComm_comp_lTensor_map, LinearMap.comp_assoc]
  have hZ {W : Type u} [AddCommGroup W] [Module R W] (h : W →ₗ[R] _) :
      (cobarTensorZip R C C' N N' (q + p)).lTensor (M ⊗[R] M') ∘ₗ
        (TensorProduct.map (cobarTensorAdd R C N q p).toLinearMap
          (cobarTensorAdd R C' N' q p).toLinearMap).lTensor (M ⊗[R] M') ∘ₗ h =
      ((cobarTensorAdd R (C ⊗[R] C') (N ⊗[R] N') q p).toLinearMap ∘ₗ
        cobarTensorMap LinearMap.id (cobarTensorZip R C C' N N' q) p ∘ₗ
          cobarTensorZip R C C' (cobarTensor R C N q) (cobarTensor R C' N' q) p).lTensor
            (M ⊗[R] M') ∘ₗ h := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, cobarTensorZip_comp_map_cobarTensorAdd]
  rw [LeftComodule.cobarLast, ← LeftComodule.cobarTensorAdd_comp_cobarTensorMap,
    ← RightComodule.cobarTensorAdd_comp_cobarFront, LinearMap.lTensor_comp, TensorProduct.map_comp,
    cobarBox, LinearMap.comp_assoc, hT, hZ]
  rfl

omit [Coalgebra R C] [Coalgebra R C'] in
/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the shuffle commutes with `Δ ⊗ 1`
(on pure tensors, generalised over `Δc` and `Δc'`).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarTensorZip_comul_apply (n : ℕ) (t : cobarTensor R C N n)
    (t' : cobarTensor R C' N' n) (u : C ⊗[R] C) (u' : C' ⊗[R] C') :
    TensorProduct.assoc R (C ⊗[R] C') (C ⊗[R] C') (cobarTensor R (C ⊗[R] C') (N ⊗[R] N') n)
      (AlgebraTensorModule.tensorTensorTensorComm R R R R C C C' C' (u ⊗ₜ u') ⊗ₜ
        cobarTensorZip R C C' N N' n (t ⊗ₜ t')) =
      cobarTensorZip R C C' N N' (n + 1 + 1) (TensorProduct.assoc R C C _ (u ⊗ₜ t) ⊗ₜ
        TensorProduct.assoc R C' C' _ (u' ⊗ₜ t')) := by
  have key : (TensorProduct.assoc R (C ⊗[R] C') (C ⊗[R] C')
        (cobarTensor R (C ⊗[R] C') (N ⊗[R] N') n)).toLinearMap ∘ₗ
      (TensorProduct.mk R ((C ⊗[R] C') ⊗[R] (C ⊗[R] C'))
        (cobarTensor R (C ⊗[R] C') (N ⊗[R] N') n)).flip
          (cobarTensorZip R C C' N N' n (t ⊗ₜ t')) ∘ₗ
      (AlgebraTensorModule.tensorTensorTensorComm R R R R C C C' C').toLinearMap =
      cobarTensorZip R C C' N N' (n + 1 + 1) ∘ₗ TensorProduct.map
        ((TensorProduct.assoc R C C (cobarTensor R C N n)).toLinearMap ∘ₗ
          (TensorProduct.mk R (C ⊗[R] C) (cobarTensor R C N n)).flip t)
        ((TensorProduct.assoc R C' C' (cobarTensor R C' N' n)).toLinearMap ∘ₗ
          (TensorProduct.mk R (C' ⊗[R] C') (cobarTensor R C' N' n)).flip t') :=
    TensorProduct.ext_fourfold' fun _ _ _ _ ↦ rfl
  exact LinearMap.congr_fun key (u ⊗ₜ u')

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the shuffle commutes with the cofaces of
`Γ^{⊗n} ⊗ N`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarTensorCoface_externalTensor (Q : LeftComodule R C N)
    (Q' : LeftComodule R C' N') : ∀ (n j : ℕ),
    (Q.externalTensor Q').cobarTensorCoface n j ∘ₗ cobarTensorZip R C C' N N' n =
      cobarTensorZip R C C' N N' (n + 1) ∘ₗ
        TensorProduct.map (Q.cobarTensorCoface n j) (Q'.cobarTensorCoface n j) := by
  intro n
  induction n with
  | zero =>
    intro j
    change (Q.externalTensor Q').coact ∘ₗ LinearMap.id =
      ((LinearMap.id : N ⊗[R] N' →ₗ[R] _).lTensor (C ⊗[R] C') ∘ₗ
        (tensorTensorTensorComm R C N C' N').toLinearMap) ∘ₗ TensorProduct.map Q.coact Q'.coact
    rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  | succ n ih =>
    intro j
    rcases j with _ | j
    · refine TensorProduct.ext_fourfold' fun c t c' t' ↦ ?_
      simp only [LeftComodule.cobarTensorCoface, cobarTensorZip]
      exact cobarTensorZip_comul_apply n t t' _ _
    · change (((Q.externalTensor Q').cobarTensorCoface n j).lTensor (C ⊗[R] C')) ∘ₗ
          ((cobarTensorZip R C C' N N' n).lTensor (C ⊗[R] C') ∘ₗ
            (tensorTensorTensorComm R C _ C' _).toLinearMap) =
        ((cobarTensorZip R C C' N N' (n + 1)).lTensor (C ⊗[R] C') ∘ₗ
            (tensorTensorTensorComm R C _ C' _).toLinearMap) ∘ₗ
          TensorProduct.map ((Q.cobarTensorCoface n j).lTensor C)
            ((Q'.cobarTensorCoface n j).lTensor C')
      rw [LinearMap.comp_assoc, tensorTensorTensorComm_comp_lTensor_map, ← LinearMap.comp_assoc,
        ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ih j]

omit [Coalgebra R C] [Coalgebra R C'] in
/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the shuffle commutes with `ν ⊗ 1`
(on pure tensors, generalised over `ν m` and `ν m'`).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem externalTensor_cobarCofaceZero_apply {X X' : Type u} [AddCommGroup X]
    [Module R X] [AddCommGroup X'] [Module R X'] (x : X) (x' : X') (u : M ⊗[R] C)
    (u' : M' ⊗[R] C') :
    TensorProduct.assoc R (M ⊗[R] M') (C ⊗[R] C') (X ⊗[R] X')
      (tensorTensorTensorComm R M C M' C' (u ⊗ₜ u') ⊗ₜ (x ⊗ₜ x')) =
      (tensorTensorTensorComm R C X C' X').toLinearMap.lTensor (M ⊗[R] M')
        (tensorTensorTensorComm R M (C ⊗[R] X) M' (C' ⊗[R] X')
          (TensorProduct.assoc R M C X (u ⊗ₜ x) ⊗ₜ TensorProduct.assoc R M' C' X' (u' ⊗ₜ x'))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  | tmul m c =>
    induction u' using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, tmul_zero, map_zero]
    | add a' b' ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
    | tmul m' c' => simp only [tensorTensorTensorComm_tmul, assoc_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `⊠` commutes with every coface.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarBox_cobarCofaceNat (P : RightComodule R C M) (Q : LeftComodule R C N)
    (P' : RightComodule R C' M') (Q' : LeftComodule R C' N') (n k : ℕ) :
    (P.externalTensor P').cobarCofaceNat (Q.externalTensor Q') n k ∘ₗ
        cobarBox R C C' M N M' N' n =
      cobarBox R C C' M N M' N' (n + 1) ∘ₗ
        TensorProduct.map (P.cobarCofaceNat Q n k) (P'.cobarCofaceNat Q' n k) := by
  rcases k with _ | k
  · change (P.externalTensor P').cobarCofaceZero _ ∘ₗ
        ((cobarTensorZip R C C' N N' n).lTensor (M ⊗[R] M') ∘ₗ
          (tensorTensorTensorComm R M _ M' _).toLinearMap) =
      (((cobarTensorZip R C C' N N' n).lTensor (C ⊗[R] C') ∘ₗ
          (tensorTensorTensorComm R C _ C' _).toLinearMap).lTensor (M ⊗[R] M') ∘ₗ
        (tensorTensorTensorComm R M _ M' _).toLinearMap) ∘ₗ
        TensorProduct.map (P.cobarCofaceZero _) (P'.cobarCofaceZero _)
    rw [← LinearMap.comp_assoc, ← RightComodule.cobarCofaceZero_natural, LinearMap.comp_assoc,
      LinearMap.lTensor_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
    congr 1
    refine TensorProduct.ext_fourfold' fun m x m' x' ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul, RightComodule.cobarCofaceZero, LinearMap.rTensor_tmul,
      RightComodule.externalTensor, TensorProduct.map_tmul]
    exact externalTensor_cobarCofaceZero_apply x x' _ _
  · change ((Q.externalTensor Q').cobarTensorCoface n k).lTensor (M ⊗[R] M') ∘ₗ
        ((cobarTensorZip R C C' N N' n).lTensor (M ⊗[R] M') ∘ₗ
          (tensorTensorTensorComm R M _ M' _).toLinearMap) =
      ((cobarTensorZip R C C' N N' (n + 1)).lTensor (M ⊗[R] M') ∘ₗ
          (tensorTensorTensorComm R M _ M' _).toLinearMap) ∘ₗ
        TensorProduct.map ((Q.cobarTensorCoface n k).lTensor M)
          ((Q'.cobarTensorCoface n k).lTensor M')
    rw [LinearMap.comp_assoc, tensorTensorTensorComm_comp_lTensor_map, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      LeftComodule.cobarTensorCoface_externalTensor Q Q' n k]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_j L = L d_j` for `j < p`
(tensor part).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarTensorCoface_cobarBackAdd (Q : LeftComodule R C N) (q : ℕ) :
    ∀ (p j : ℕ), j < p → Q.cobarTensorCoface (q + p) j ∘ₗ Q.cobarBackAdd q p =
      Q.cobarBackAdd q (p + 1) ∘ₗ Q.cobarTensorCoface p j := by
  intro p
  induction p with
  | zero => intro j hj; omega
  | succ p ih =>
    intro j hj
    rcases j with _ | j
    · exact (RightComodule.cobarCofaceZero_natural (RightComodule.self R C)
        (Q.cobarBackAdd q p)).symm
    · change (Q.cobarTensorCoface (q + p) j).lTensor C ∘ₗ (Q.cobarBackAdd q p).lTensor C =
        (Q.cobarBackAdd q (p + 1)).lTensor C ∘ₗ (Q.cobarTensorCoface p j).lTensor C
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ih j (by omega)]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_k L = L d_k` for `k ≤ p`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarCofaceNat_cobarLast (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q p k : ℕ) (hk : k ≤ p) :
    P.cobarCofaceNat Q (q + p) k ∘ₗ Q.cobarLast M q p =
      Q.cobarLast M q (p + 1) ∘ₗ P.cobarCofaceNat Q p k := by
  rcases k with _ | k
  · exact (RightComodule.cobarCofaceZero_natural P (Q.cobarBackAdd q p)).symm
  · change (Q.cobarTensorCoface (q + p) k).lTensor M ∘ₗ (Q.cobarBackAdd q p).lTensor M =
      (Q.cobarBackAdd q (p + 1)).lTensor M ∘ₗ (Q.cobarTensorCoface p k).lTensor M
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      LeftComodule.cobarTensorCoface_cobarBackAdd Q q p k (by omega)]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_{p+1+j} L = L'` for `j ≤ q`
(tensor part).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarTensorCoface_cobarBackAdd_of_ge (Q : LeftComodule R C N)
    (q : ℕ) : ∀ (p j k : ℕ), j ≤ q → k = p + j →
    Q.cobarTensorCoface (q + p) k ∘ₗ Q.cobarBackAdd q p =
      cobarCast (cobarTensor R C N) (Nat.add_right_comm q 1 p) ∘ₗ Q.cobarBackAdd (q + 1) p := by
  intro p
  induction p with
  | zero =>
    intro j k hj hk
    obtain rfl : k = j := by omega
    rw [cobarCast_self, LinearMap.id_comp]
    exact LeftComodule.cobarTensorCoface_cobarBack Q q k hj
  | succ p ih =>
    intro j k hj hk
    obtain rfl : k = p + j + 1 := by omega
    change (Q.cobarTensorCoface (q + p) (p + j)).lTensor C ∘ₗ (Q.cobarBackAdd q p).lTensor C =
      cobarCast (cobarTensor R C N) (Nat.add_right_comm q 1 (p + 1)) ∘ₗ
        (Q.cobarBackAdd (q + 1) p).lTensor C
    rw [← LinearMap.lTensor_comp, ih j (p + j) hj rfl, LinearMap.lTensor_comp, cobarCast_lTensor]
    rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_{p+1+j} L = L'` for `j ≤ q`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarCofaceNat_cobarLast_of_ge (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q p j k : ℕ) (hj : j ≤ q) (hk : k = p + j) :
    P.cobarCofaceNat Q (q + p) (k + 1) ∘ₗ Q.cobarLast M q p =
      cobarCast (cobarObj R C M N) (Nat.add_right_comm q 1 p) ∘ₗ Q.cobarLast M (q + 1) p := by
  change (Q.cobarTensorCoface (q + p) k).lTensor M ∘ₗ (Q.cobarBackAdd q p).lTensor M = _
  rw [← LinearMap.lTensor_comp, LeftComodule.cobarTensorCoface_cobarBackAdd_of_ge Q q p j k hj hk,
    LinearMap.lTensor_comp, cobarCast_lTensor_obj]
  rfl

/-- For `RightComodule.cobarAlexanderWhitney`: `L d_{p+1} = L'` (tensor part).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarBackAdd_comp_cobarTensorCoface (Q : LeftComodule R C N)
    (q p : ℕ) : Q.cobarBackAdd q (p + 1) ∘ₗ Q.cobarTensorCoface p p =
      cobarCast (cobarTensor R C N) (Nat.add_right_comm q 1 p) ∘ₗ Q.cobarBackAdd (q + 1) p := by
  induction p with
  | zero =>
    rw [cobarCast_self, LinearMap.id_comp]
    exact (LeftComodule.cobarBack_succ Q q).symm
  | succ p ih =>
    change (Q.cobarBackAdd q (p + 1)).lTensor C ∘ₗ (Q.cobarTensorCoface p p).lTensor C =
      cobarCast (cobarTensor R C N) (Nat.add_right_comm q 1 (p + 1)) ∘ₗ
        (Q.cobarBackAdd (q + 1) p).lTensor C
    rw [← LinearMap.lTensor_comp, ih, LinearMap.lTensor_comp, cobarCast_lTensor]
    rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `L d_{p+1} = L'`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarLast_comp_cobarCofaceNat (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q p : ℕ) :
    Q.cobarLast M q (p + 1) ∘ₗ P.cobarCofaceNat Q p (p + 1) =
      cobarCast (cobarObj R C M N) (Nat.add_right_comm q 1 p) ∘ₗ Q.cobarLast M (q + 1) p := by
  change (Q.cobarBackAdd q (p + 1)).lTensor M ∘ₗ (Q.cobarTensorCoface p p).lTensor M = _
  rw [← LinearMap.lTensor_comp, LeftComodule.cobarBackAdd_comp_cobarTensorCoface,
    LinearMap.lTensor_comp, cobarCast_lTensor_obj]
  rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_k F = F'` for `k ≤ p`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCofaceNat_cobarFirst (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q : ℕ) : ∀ (p k : ℕ), k ≤ p →
    P.cobarCofaceNat Q (q + p) k ∘ₗ P.cobarFirst N q p = P.cobarFirst N q (p + 1) := by
  intro p
  induction p with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  | succ p ih =>
    intro k hk
    rcases k with _ | k
    · rfl
    · change P.cobarCofaceNat Q (q + p + 1) (k + 1) ∘ₗ
          (P.cobarCofaceNat Q (q + p) 0 ∘ₗ P.cobarFirst N q p) =
        P.cobarCofaceNat Q (q + p + 1) 0 ∘ₗ P.cobarFirst N q (p + 1)
      rw [← LinearMap.comp_assoc, RightComodule.cobarCofaceNat_succ_comp_zero,
        LinearMap.comp_assoc, ih k (by omega)]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_{p+1+j} F = F' d_{j+1}`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCofaceNat_cobarFirst_of_ge (P : RightComodule R C M)
    (Q : LeftComodule R C N) (q : ℕ) : ∀ (p j k : ℕ), k = p + j →
    P.cobarCofaceNat Q (q + p) (k + 1) ∘ₗ P.cobarFirst N q p =
      cobarCast (cobarObj R C M N) (Nat.add_right_comm q 1 p) ∘ₗ P.cobarFirst N (q + 1) p ∘ₗ
        P.cobarCofaceNat Q q (j + 1) := by
  intro p
  induction p with
  | zero =>
    intro j k hk
    obtain rfl : k = j := by omega
    rw [cobarCast_self]
    rfl
  | succ p ih =>
    intro j k hk
    obtain rfl : k = p + j + 1 := by omega
    change P.cobarCofaceNat Q (q + p + 1) (p + j + 1 + 1) ∘ₗ
        (P.cobarCofaceNat Q (q + p) 0 ∘ₗ P.cobarFirst N q p) =
      cobarCast (cobarObj R C M N) (Nat.add_right_comm q 1 (p + 1)) ∘ₗ
        (P.cobarCofaceNat Q (q + 1 + p) 0 ∘ₗ P.cobarFirst N (q + 1) p) ∘ₗ
          P.cobarCofaceNat Q q (j + 1)
    rw [← LinearMap.comp_assoc, RightComodule.cobarCofaceNat_succ_comp_zero,
      LinearMap.comp_assoc, ih j (p + j) rfl, ← LinearMap.comp_assoc,
      RightComodule.cobarCofaceNat_cobarCast]
    simp only [LinearMap.comp_assoc]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `F = F' d_0`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarFirst_succ (P : RightComodule R C M) (Q : LeftComodule R C N)
    (q p : ℕ) : P.cobarFirst N q (p + 1) =
      cobarCast (cobarObj R C M N) (Nat.add_right_comm q 1 p) ∘ₗ P.cobarFirst N (q + 1) p ∘ₗ
        P.cobarCofaceNat Q q 0 := by
  induction p with
  | zero =>
    rw [cobarCast_self]
    rfl
  | succ p ih =>
    change P.cobarCofaceNat Q (q + p + 1) 0 ∘ₗ P.cobarFirst N q (p + 1) =
      cobarCast (cobarObj R C M N) (Nat.add_right_comm q 1 (p + 1)) ∘ₗ
        (P.cobarCofaceNat Q (q + 1 + p) 0 ∘ₗ P.cobarFirst N (q + 1) p) ∘ₗ P.cobarCofaceNat Q q 0
    rw [ih, ← LinearMap.comp_assoc, RightComodule.cobarCofaceNat_cobarCast]
    simp only [LinearMap.comp_assoc]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_k AW = AW (d_k ⊗ 1)` for `k ≤ p`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarCofaceNat_alexanderWhitney (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N')
    (p q k : ℕ) (hk : k ≤ p) :
    (P.externalTensor P').cobarCofaceNat (Q.externalTensor Q') (q + p) k ∘ₗ
        Q.alexanderWhitney P' M N' p q =
      Q.alexanderWhitney P' M N' (p + 1) q ∘ₗ
        (P.cobarCofaceNat Q p k).rTensor (cobarObj R C' M' N' q) := by
  rw [LeftComodule.alexanderWhitney_eq_cobarBox, LeftComodule.alexanderWhitney_eq_cobarBox,
    ← LinearMap.comp_assoc, cobarBox_cobarCofaceNat, LinearMap.comp_assoc,
    ← TensorProduct.map_comp, LeftComodule.cobarCofaceNat_cobarLast P Q q p k hk,
    RightComodule.cobarCofaceNat_cobarFirst P' Q' q p k hk, LinearMap.comp_assoc,
    LinearMap.map_comp_rTensor]
  rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: `d_{p+1+j} AW = AW (1 ⊗ d_{j+1})`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarCofaceNat_alexanderWhitney_of_ge (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N')
    (p q j k : ℕ) (hj : j ≤ q) (hk : k = p + j) :
    (P.externalTensor P').cobarCofaceNat (Q.externalTensor Q') (q + p) (k + 1) ∘ₗ
        Q.alexanderWhitney P' M N' p q =
      cobarCast (cobarObj R (C ⊗[R] C') (M ⊗[R] M') (N ⊗[R] N')) (Nat.add_right_comm q 1 p) ∘ₗ
        Q.alexanderWhitney P' M N' p (q + 1) ∘ₗ
          (P'.cobarCofaceNat Q' q (j + 1)).lTensor (cobarObj R C M N p) := by
  rw [LeftComodule.alexanderWhitney_eq_cobarBox, LeftComodule.alexanderWhitney_eq_cobarBox,
    ← LinearMap.comp_assoc, cobarBox_cobarCofaceNat, LinearMap.comp_assoc,
    ← TensorProduct.map_comp, LeftComodule.cobarCofaceNat_cobarLast_of_ge P Q q p j k hj hk,
    RightComodule.cobarCofaceNat_cobarFirst_of_ge P' Q' q p j k hk, TensorProduct.map_comp,
    ← LinearMap.comp_assoc, cobarBox_cobarCast, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.map_comp_lTensor]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the cancellation
`AW (d_{p+1} ⊗ 1) = AW (1 ⊗ d_0)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.alexanderWhitney_cancel (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N')
    (p q : ℕ) :
    Q.alexanderWhitney P' M N' (p + 1) q ∘ₗ
        (P.cobarCofaceNat Q p (p + 1)).rTensor (cobarObj R C' M' N' q) =
      cobarCast (cobarObj R (C ⊗[R] C') (M ⊗[R] M') (N ⊗[R] N')) (Nat.add_right_comm q 1 p) ∘ₗ
        Q.alexanderWhitney P' M N' p (q + 1) ∘ₗ
          (P'.cobarCofaceNat Q' q 0).lTensor (cobarObj R C M N p) := by
  rw [LeftComodule.alexanderWhitney_eq_cobarBox, LeftComodule.alexanderWhitney_eq_cobarBox,
    LinearMap.comp_assoc, LinearMap.map_comp_rTensor,
    LeftComodule.cobarLast_comp_cobarCofaceNat P Q q p, RightComodule.cobarFirst_succ P' Q' q p,
    TensorProduct.map_comp, ← LinearMap.comp_assoc, cobarBox_cobarCast, LinearMap.comp_assoc,
    LinearMap.comp_assoc, LinearMap.map_comp_lTensor]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: sums of linear maps under composition,
`1 ⊗ -` and `- ⊗ 1`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_sum_comp {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z] (s : Finset ℕ) (c : ℕ → ℤ)
    (f : ℕ → Y →ₗ[R] Z) (g : X →ₗ[R] Y) :
    (∑ k ∈ s, c k • f k) ∘ₗ g = ∑ k ∈ s, c k • (f k ∘ₗ g) :=
  LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: as `cobar_sum_comp`, on the left.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_comp_sum {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z] (s : Finset ℕ) (c : ℕ → ℤ)
    (f : Y →ₗ[R] Z) (g : ℕ → X →ₗ[R] Y) :
    f ∘ₗ (∑ k ∈ s, c k • g k) = ∑ k ∈ s, c k • (f ∘ₗ g k) :=
  LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, map_sum, map_zsmul]

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: as `cobar_sum_comp`, for `- ⊗ 1`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_sum_rTensor {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z] (s : Finset ℕ) (c : ℕ → ℤ)
    (f : ℕ → X →ₗ[R] Y) : (∑ k ∈ s, c k • f k).rTensor Z = ∑ k ∈ s, c k • (f k).rTensor Z :=
  TensorProduct.ext' fun x z ↦ by simp only [LinearMap.rTensor_tmul, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: as `cobar_sum_comp`, for `1 ⊗ -`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_sum_lTensor {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup Z] [Module R Z] (s : Finset ℕ) (c : ℕ → ℤ)
    (f : ℕ → X →ₗ[R] Y) : (∑ k ∈ s, c k • f k).lTensor Z = ∑ k ∈ s, c k • (f k).lTensor Z :=
  TensorProduct.ext' fun z x ↦ by simp only [LinearMap.lTensor_tmul, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

/-- Obligation of `RightComodule.cobarAlexanderWhitney` and `LeftComodule.cobarInternalProduct`:
composition commutes with an integer multiple.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_comp_zsmul {X Y Z : Type u} [AddCommMonoid X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (f : Y →ₗ[R] Z) (c : ℤ)
    (g : X →ₗ[R] Y) : f ∘ₗ (c • g) = c • (f ∘ₗ g) :=
  LinearMap.ext fun x ↦ map_zsmul f c (g x)

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the sign bookkeeping of its Leibniz
identity. If `a_k = b_k` (`k ≤ p`), `a_{p+j+1} = c_{j+1}` (`j ≤ q`) and `b_{p+1} = c_0`, then
`Σ_{k<q+p+2} (-1)^k a_k = Σ_{k<p+2} (-1)^k b_k + (-1)^p Σ_{j<q+2} (-1)^j c_j`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_leibniz_sum {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (p q : ℕ) (a b c : ℕ → X →ₗ[R] Y) (h₁ : ∀ k ≤ p, a k = b k)
    (h₂ : ∀ j ≤ q, a (p + j + 1) = c (j + 1)) (h₃ : b (p + 1) = c 0) :
    ∑ k ∈ Finset.range (q + p + 2), (-1 : ℤ) ^ k • a k =
      ∑ k ∈ Finset.range (p + 2), (-1 : ℤ) ^ k • b k +
        (-1 : ℤ) ^ p • ∑ j ∈ Finset.range (q + 2), (-1 : ℤ) ^ j • c j := by
  have e₁ : ∑ k ∈ Finset.range (p + 1), (-1 : ℤ) ^ k • a k =
      ∑ k ∈ Finset.range (p + 1), (-1 : ℤ) ^ k • b k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [h₁ k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  have e₂ : ∑ j ∈ Finset.range (q + 1), (-1 : ℤ) ^ (p + 1 + j) • a (p + 1 + j) =
      ∑ j ∈ Finset.range (q + 1), (-1 : ℤ) ^ p • ((-1 : ℤ) ^ (j + 1) • c (j + 1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [show p + 1 + j = p + j + 1 by omega, h₂ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        smul_smul, ← pow_add, Nat.add_assoc]
  rw [show q + p + 2 = p + 1 + (q + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ _ (p + 1), Finset.sum_range_succ' _ (q + 1), smul_add, Finset.smul_sum,
    e₁, e₂, h₃, pow_zero, one_smul, pow_succ, mul_neg_one, neg_smul]
  abel

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: the Leibniz identity for the level-wise
pairing, `δ AW = AW (δ ⊗ 1) + (-1)^p AW (1 ⊗ δ)`, in degree `q + p`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.alexanderWhitney_leibniz (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N')
    (p q : ℕ) :
    (P.externalTensor P').cobarDifferential (Q.externalTensor Q') (q + p) ∘ₗ
        Q.alexanderWhitney P' M N' p q =
      Q.alexanderWhitney P' M N' (p + 1) q ∘ₗ
          (P.cobarDifferential Q p).rTensor (cobarObj R C' M' N' q) +
        (-1 : ℤ) ^ p • (cobarCast (cobarObj R (C ⊗[R] C') (M ⊗[R] M') (N ⊗[R] N'))
          (Nat.add_right_comm q 1 p) ∘ₗ Q.alexanderWhitney P' M N' p (q + 1) ∘ₗ
            (P'.cobarDifferential Q' q).lTensor (cobarObj R C M N p)) := by
  simp only [RightComodule.cobarDifferential_eq_sum_range, cobar_sum_comp, cobar_comp_sum,
    cobar_sum_rTensor, cobar_sum_lTensor]
  refine cobar_leibniz_sum p q _ _ _ (fun k hk ↦ ?_) (fun j hj ↦ ?_) ?_
  · exact LeftComodule.cobarCofaceNat_alexanderWhitney P Q P' Q' p q k hk
  · exact LeftComodule.cobarCofaceNat_alexanderWhitney_of_ge P Q P' Q' p q j (p + j) hj rfl
  · exact LeftComodule.alexanderWhitney_cancel P Q P' Q' p q

/-- Obligation of `RightComodule.cobarAlexanderWhitney` and `LeftComodule.cobarInternalProduct`:
the differential of `RightComodule.cobarComplex` is `δ`.
See more: bruner-rognes-ass-tmf, p. 103, prose (continuing Definition 2.12).
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarComplex_d_hom (P : RightComodule R C M)
    (Q : LeftComodule R C N) (n : ℕ) :
    ((P.cobarComplex Q).d n (n + 1)).hom = P.cobarDifferential Q n := by
  simp only [RightComodule.cobarComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  rfl

/-- Obligation of `RightComodule.cobarAlexanderWhitney` and `LeftComodule.cobarInternalProduct`:
`XIsoOfEq` of `RightComodule.cobarComplex` is the transport `cobarCast`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarComplex_XIsoOfEq_hom (P : RightComodule R C M)
    (Q : LeftComodule R C N) {a b : ℕ} (h : a = b) :
    ((P.cobarComplex Q).XIsoOfEq h).hom.hom = cobarCast (cobarObj R C M N) h := by
  subst h
  rfl

/-- Needed for `RightComodule.cobarAlexanderWhitney` and `LeftComodule.cobarInternalProduct`:
a transport is the composite of any two transports with the same ends.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarCast_comp_comp {R : Type u} [CommRing R] (X : ℕ → ModuleCat.{u} R)
    {W : Type u} [AddCommMonoid W] [Module R W] {a b c : ℕ} (h : a = c) (h₁ : a = b)
    (h₂ : b = c) (f : W →ₗ[R] X a) :
    cobarCast X h ∘ₗ f = cobarCast X h₂ ∘ₗ cobarCast X h₁ ∘ₗ f := by
  subst h₁ h₂
  simp only [cobarCast_self, LinearMap.id_comp]

/-- Obligation of `RightComodule.cobarAlexanderWhitney` and `LeftComodule.cobarInternalProduct`:
a family `g p q : C^p ⊗ C'^q → C''^{q+p}` of maps between cobar complexes satisfying the Leibniz
identity in degree `q + p` is, transported once to degree `p + q`, a pairing of complexes.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobar_isLeibnizPairing {C'' M'' N'' : Type u} [AddCommGroup C''] [Module R C'']
    [Coalgebra R C''] [AddCommGroup M''] [Module R M''] [AddCommGroup N''] [Module R N'']
    (P : RightComodule R C M) (Q : LeftComodule R C N) (P' : RightComodule R C' M')
    (Q' : LeftComodule R C' N') (P'' : RightComodule R C'' M'') (Q'' : LeftComodule R C'' N'')
    (g : (p q : ℕ) → cobarObj R C M N p ⊗[R] cobarObj R C' M' N' q →ₗ[R]
      cobarObj R C'' M'' N'' (q + p))
    (hg : ∀ p q, P''.cobarDifferential Q'' (q + p) ∘ₗ g p q =
      g (p + 1) q ∘ₗ (P.cobarDifferential Q p).rTensor (cobarObj R C' M' N' q) +
        (-1 : ℤ) ^ p • (cobarCast (cobarObj R C'' M'' N'') (Nat.add_right_comm q 1 p) ∘ₗ
          g p (q + 1) ∘ₗ (P'.cobarDifferential Q' q).lTensor (cobarObj R C M N p))) :
    CochainComplex.IsLeibnizPairing (P.cobarComplex Q) (P'.cobarComplex Q')
      (P''.cobarComplex Q'') fun p q ↦
        ((P''.cobarComplex Q'').XIsoOfEq (Nat.add_comm q p)).hom.hom ∘ₗ g p q := by
  intro p q
  simp only [RightComodule.cobarComplex_d_hom, RightComodule.cobarComplex_XIsoOfEq_hom]
  change P''.cobarDifferential Q'' (p + q) ∘ₗ
      cobarCast (cobarObj R C'' M'' N'') (Nat.add_comm q p) ∘ₗ g p q =
    cobarCast (cobarObj R C'' M'' N'') (Nat.succ_add p q) ∘ₗ
        (cobarCast (cobarObj R C'' M'' N'') (Nat.add_comm q (p + 1)) ∘ₗ g (p + 1) q) ∘ₗ
          (P.cobarDifferential Q p).rTensor (cobarObj R C' M' N' q) +
      (-1 : ℤ) ^ p • ((cobarCast (cobarObj R C'' M'' N'') (Nat.add_comm (q + 1) p) ∘ₗ
        g p (q + 1)) ∘ₗ (P'.cobarDifferential Q' q).lTensor (cobarObj R C M N p))
  rw [← LinearMap.comp_assoc, RightComodule.cobarDifferential_cobarCast, LinearMap.comp_assoc, hg,
    LinearMap.comp_add, cobar_comp_zsmul]
  refine congrArg₂ (· + ·) ?_ (congrArg ((-1 : ℤ) ^ p • ·) ?_)
  · simp only [LinearMap.comp_assoc]
    exact cobarCast_comp_comp _ _ _ _ _
  · simp only [LinearMap.comp_assoc]
    exact (cobarCast_comp_comp _ _ _ _ _).symm

/-- Obligation of `RightComodule.cobarAlexanderWhitney`: its Leibniz identity in degree `p + q`,
transported from `LeftComodule.alexanderWhitney_leibniz`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarAlexanderWhitney_leibniz (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N') :
    CochainComplex.IsLeibnizPairing (P.cobarComplex Q) (P'.cobarComplex Q')
      ((P.externalTensor P').cobarComplex (Q.externalTensor Q')) fun p q ↦
        (((P.externalTensor P').cobarComplex (Q.externalTensor Q')).XIsoOfEq
          (Nat.add_comm q p)).hom.hom ∘ₗ Q.alexanderWhitney P' M N' p q :=
  cobar_isLeibnizPairing P Q P' Q' (P.externalTensor P') (Q.externalTensor Q')
    (fun p q ↦ Q.alexanderWhitney P' M N' p q) (LeftComodule.alexanderWhitney_leibniz P Q P' Q')

/-- Obligation of `LeftComodule.cobarInternalProduct`: for `φ : Γ → Γ'` compatible with the
comultiplications and `g : N → N'` compatible with the coactions along `φ`, `φ^{⊗(p+1)} ⊗ g`
commutes with every coface of `Γ^{⊗p} ⊗ N`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarTensorMap_comp_cobarTensorCoface (Q : LeftComodule R C N)
    (Q' : LeftComodule R C' N') (φ : C →ₗ[R] C') (g : N →ₗ[R] N')
    (hφ : TensorProduct.map φ φ ∘ₗ comul = comul ∘ₗ φ)
    (hg : Q'.coact ∘ₗ g = TensorProduct.map φ g ∘ₗ Q.coact) : ∀ p j : ℕ,
    cobarTensorMap φ g (p + 1) ∘ₗ Q.cobarTensorCoface p j =
      Q'.cobarTensorCoface p j ∘ₗ cobarTensorMap φ g p := by
  intro p
  induction p with
  | zero => intro j; exact hg.symm
  | succ p ih =>
    intro j
    rcases j with _ | j
    · change TensorProduct.map φ (TensorProduct.map φ (cobarTensorMap φ g p)) ∘ₗ
          ((TensorProduct.assoc R C C (cobarTensor R C N p)).toLinearMap ∘ₗ
            (comul (R := R) (A := C)).rTensor (cobarTensor R C N p)) =
        ((TensorProduct.assoc R C' C' (cobarTensor R C' N' p)).toLinearMap ∘ₗ
            (comul (R := R) (A := C')).rTensor (cobarTensor R C' N' p)) ∘ₗ
          TensorProduct.map φ (cobarTensorMap φ g p)
      rw [← LinearMap.comp_assoc, TensorProduct.map_map_comp_assoc_eq, LinearMap.comp_assoc,
        LinearMap.map_comp_rTensor, hφ, ← LinearMap.rTensor_comp_map, LinearMap.comp_assoc]
    · change TensorProduct.map φ (cobarTensorMap φ g (p + 1)) ∘ₗ
          (Q.cobarTensorCoface p j).lTensor C =
        (Q'.cobarTensorCoface p j).lTensor C' ∘ₗ TensorProduct.map φ (cobarTensorMap φ g p)
      rw [LinearMap.map_comp_lTensor, ih j, LinearMap.lTensor_comp_map]

/-- Obligation of `LeftComodule.cobarInternalProduct`: `f ⊗ φ^{⊗n} ⊗ g` commutes with every
coface `d_k`, for `f : M → M'` and `g : N → N'` compatible with the coactions along `φ`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarCofaceNat_map (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N')
    (φ : C →ₗ[R] C') (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hφ : TensorProduct.map φ φ ∘ₗ comul = comul ∘ₗ φ)
    (hf : P'.coact ∘ₗ f = TensorProduct.map f φ ∘ₗ P.coact)
    (hg : Q'.coact ∘ₗ g = TensorProduct.map φ g ∘ₗ Q.coact) (n k : ℕ) :
    TensorProduct.map f (cobarTensorMap φ g (n + 1)) ∘ₗ P.cobarCofaceNat Q n k =
      P'.cobarCofaceNat Q' n k ∘ₗ TensorProduct.map f (cobarTensorMap φ g n) := by
  rcases k with _ | k
  · change TensorProduct.map f (TensorProduct.map φ (cobarTensorMap φ g n)) ∘ₗ
        ((TensorProduct.assoc R M C (cobarTensor R C N n)).toLinearMap ∘ₗ
          P.coact.rTensor (cobarTensor R C N n)) =
      ((TensorProduct.assoc R M' C' (cobarTensor R C' N' n)).toLinearMap ∘ₗ
          P'.coact.rTensor (cobarTensor R C' N' n)) ∘ₗ TensorProduct.map f (cobarTensorMap φ g n)
    rw [← LinearMap.comp_assoc, TensorProduct.map_map_comp_assoc_eq, LinearMap.comp_assoc,
      LinearMap.map_comp_rTensor, ← hf, ← LinearMap.rTensor_comp_map, LinearMap.comp_assoc]
  · change TensorProduct.map f (cobarTensorMap φ g (n + 1)) ∘ₗ
        (Q.cobarTensorCoface n k).lTensor M =
      (Q'.cobarTensorCoface n k).lTensor M' ∘ₗ TensorProduct.map f (cobarTensorMap φ g n)
    rw [LinearMap.map_comp_lTensor,
      LeftComodule.cobarTensorMap_comp_cobarTensorCoface Q Q' φ g hφ hg n k,
      LinearMap.lTensor_comp_map]

/-- Obligation of `LeftComodule.cobarInternalProduct`: `f ⊗ φ^{⊗n} ⊗ g` commutes with `δ`, i.e.
is a map of cobar complexes.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.cobarDifferential_map (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N')
    (φ : C →ₗ[R] C') (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hφ : TensorProduct.map φ φ ∘ₗ comul = comul ∘ₗ φ)
    (hf : P'.coact ∘ₗ f = TensorProduct.map f φ ∘ₗ P.coact)
    (hg : Q'.coact ∘ₗ g = TensorProduct.map φ g ∘ₗ Q.coact) (n : ℕ) :
    P'.cobarDifferential Q' n ∘ₗ TensorProduct.map f (cobarTensorMap φ g n) =
      TensorProduct.map f (cobarTensorMap φ g (n + 1)) ∘ₗ P.cobarDifferential Q n := by
  simp only [RightComodule.cobarDifferential_eq_sum_range, cobar_sum_comp, cobar_comp_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [RightComodule.cobarCofaceNat_map P Q P' Q' φ f g hφ hf hg n k]

/-- Obligation of `LeftComodule.cobarInternalProduct`: a level-wise map `F` of families commutes
with transport.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem cobarCast_natural {R : Type u} [CommRing R] {X Y : ℕ → ModuleCat.{u} R}
    {W : Type u} [AddCommMonoid W] [Module R W] (F : (n : ℕ) → X n →ₗ[R] Y n) {a b : ℕ}
    (h : a = b) (f : W →ₗ[R] X a) :
    F b ∘ₗ (cobarCast X h ∘ₗ f) = cobarCast Y h ∘ₗ (F a ∘ₗ f) := by
  subst h
  simp only [cobarCast_self, LinearMap.id_comp]

end DefinitionObligations

/-- The Alexander–Whitney pairing of cobar complexes
`C^p(M, Γ, N) ⊗ C^q(M', Γ', N') → C^{p+q}(M ⊗ M', Γ ⊗ Γ', N ⊗ N')`, with target the cobar complex
of the external comodules `RightComodule.externalTensor` and `LeftComodule.externalTensor`:
the family of `LeftComodule.alexanderWhitney`, indexed by `p + q` (one transport from `q + p`),
bundled with the Leibniz identity `δ(x ∪ y) = δx ∪ y + (-1)^p x ∪ δy` that makes it a map of
complexes (`CochainComplex.IsLeibnizPairing`; ungraded: no Koszul sign).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def RightComodule.cobarAlexanderWhitney (P : RightComodule R C M) (Q : LeftComodule R C N)
    (P' : RightComodule R C' M') (Q' : LeftComodule R C' N') :
    {f : (p q : ℕ) → (P.cobarComplex Q).X p ⊗[R] (P'.cobarComplex Q').X q →ₗ[R]
        ((P.externalTensor P').cobarComplex (Q.externalTensor Q')).X (p + q) //
      CochainComplex.IsLeibnizPairing (P.cobarComplex Q) (P'.cobarComplex Q')
        ((P.externalTensor P').cobarComplex (Q.externalTensor Q')) f} :=
  ⟨fun p q ↦ (((P.externalTensor P').cobarComplex (Q.externalTensor Q')).XIsoOfEq
      (Nat.add_comm q p)).hom.hom ∘ₗ Q.alexanderWhitney P' M N' p q,
    RightComodule.cobarAlexanderWhitney_leibniz P Q P' Q'⟩

end AlexanderWhitney

section Bialgebra

variable {R C N L : Type u} [CommRing R] [Ring C] [Bialgebra R C] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]

/-- The level-wise internal pairing `C^p(k, Γ, N) ⊗ C^q(k, Γ, N) → C^{q+p}(k, Γ, L)` for a
bialgebra `Γ`: the Alexander–Whitney pairing (`k` coacted on by the unit), then `φ : Γ ⊗ Γ → Γ` on
each factor, `k ⊗ k ≅ k` and `μ : N ⊗ N → L`, for any linear `μ`. When `μ` is a comodule map it is
a map of complexes, bundled as `LeftComodule.cobarInternalProduct`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def LeftComodule.cobarProduct (Q : LeftComodule R C N) (μ : N ⊗[R] N →ₗ[R] L) (p q : ℕ) :
    cobarObj R C R N p ⊗[R] cobarObj R C R N q →ₗ[R] cobarObj R C R L (q + p) :=
  TensorProduct.map (TensorProduct.lid R R).toLinearMap
      (cobarTensorMap (LinearMap.mul' R C) μ (q + p)) ∘ₗ
    Q.alexanderWhitney (RightComodule.trivial R (1 : GroupLike R C)) R N p q

section DefinitionObligations

/-- Obligation of `LeftComodule.cobarInternalProduct`: `k ⊗ k ≅ k` is a map of right comodules
along `φ : Γ ⊗ Γ → Γ`, from the external comodule `k ⊠ k` to `k` (both coacted on by the unit).
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem RightComodule.trivial_coact_comp_lid :
    (RightComodule.trivial R (1 : GroupLike R C)).coact ∘ₗ (TensorProduct.lid R R).toLinearMap =
      TensorProduct.map (TensorProduct.lid R R).toLinearMap (LinearMap.mul' R C) ∘ₗ
        ((RightComodule.trivial R (1 : GroupLike R C)).externalTensor
          (RightComodule.trivial R (1 : GroupLike R C))).coact := by
  refine TensorProduct.ext' fun r s ↦ ?_
  simp only [RightComodule.trivial, RightComodule.externalTensor, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
    tensorTensorTensorComm_tmul, TensorProduct.lid_tmul, LinearMap.mul'_apply, GroupLike.val_one,
    mul_one]

/-- Obligation of `LeftComodule.cobarInternalProduct`: a comodule map `μ : N ⊗ N → L` from the
diagonal comodule is a map along `φ : Γ ⊗ Γ → Γ` from the external comodule `N ⊠ N`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.coact_comp_externalTensor (Q : LeftComodule R C N)
    (Q'' : LeftComodule R C L) (μ : N ⊗[R] N →ₗ[R] L)
    (hμ : Q''.coact ∘ₗ μ = μ.lTensor C ∘ₗ (Q.tensor Q).coact) :
    Q''.coact ∘ₗ μ = TensorProduct.map (LinearMap.mul' R C) μ ∘ₗ (Q.externalTensor Q).coact := by
  have h : (Q.tensor Q).coact =
      (LinearMap.mul' R C).rTensor (N ⊗[R] N) ∘ₗ (Q.externalTensor Q).coact :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [hμ, h, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor]

/-- Obligation of `LeftComodule.cobarInternalProduct`: the Leibniz identity of the level-wise
`LeftComodule.cobarProduct` for a comodule map `μ`, in degree `q + p`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarProduct_leibniz (Q : LeftComodule R C N)
    (Q'' : LeftComodule R C L) (μ : N ⊗[R] N →ₗ[R] L)
    (hμ : Q''.coact ∘ₗ μ = μ.lTensor C ∘ₗ (Q.tensor Q).coact) (p q : ℕ) :
    (RightComodule.trivial R (1 : GroupLike R C)).cobarDifferential Q'' (q + p) ∘ₗ
        Q.cobarProduct μ p q =
      Q.cobarProduct μ (p + 1) q ∘ₗ
          ((RightComodule.trivial R (1 : GroupLike R C)).cobarDifferential Q p).rTensor
            (cobarObj R C R N q) +
        (-1 : ℤ) ^ p • (cobarCast (cobarObj R C R L) (Nat.add_right_comm q 1 p) ∘ₗ
          Q.cobarProduct μ p (q + 1) ∘ₗ
            ((RightComodule.trivial R (1 : GroupLike R C)).cobarDifferential Q q).lTensor
              (cobarObj R C R N p)) := by
  have hF := RightComodule.cobarDifferential_map
    ((RightComodule.trivial R (1 : GroupLike R C)).externalTensor
      (RightComodule.trivial R (1 : GroupLike R C)))
    (Q.externalTensor Q) (RightComodule.trivial R (1 : GroupLike R C)) Q''
    (LinearMap.mul' R C) (TensorProduct.lid R R).toLinearMap μ
    (Bialgebra.mulCoalgHom R C).map_comp_comul RightComodule.trivial_coact_comp_lid
    (LeftComodule.coact_comp_externalTensor Q Q'' μ hμ) (q + p)
  simp only [LeftComodule.cobarProduct]
  rw [← LinearMap.comp_assoc, hF, LinearMap.comp_assoc, LeftComodule.alexanderWhitney_leibniz,
    LinearMap.comp_add]
  have hN := cobarCast_natural (X := cobarObj R (C ⊗[R] C) (R ⊗[R] R) (N ⊗[R] N))
    (Y := cobarObj R C R L) (fun n ↦ TensorProduct.map (TensorProduct.lid R R).toLinearMap
      (cobarTensorMap (LinearMap.mul' R C) μ n)) (Nat.add_right_comm q 1 p)
    (Q.alexanderWhitney (RightComodule.trivial R (1 : GroupLike R C)) R N p (q + 1) ∘ₗ
      ((RightComodule.trivial R (1 : GroupLike R C)).cobarDifferential Q q).lTensor
        (cobarObj R C R N p))
  have hZ := cobar_comp_zsmul (TensorProduct.map (TensorProduct.lid R R).toLinearMap
      (cobarTensorMap (LinearMap.mul' R C) μ (q + p + 1))) ((-1 : ℤ) ^ p)
    (cobarCast (cobarObj R (C ⊗[R] C) (R ⊗[R] R) (N ⊗[R] N)) (Nat.add_right_comm q 1 p) ∘ₗ
      Q.alexanderWhitney (RightComodule.trivial R (1 : GroupLike R C)) R N p (q + 1) ∘ₗ
        ((RightComodule.trivial R (1 : GroupLike R C)).cobarDifferential Q q).lTensor
          (cobarObj R C R N p))
  exact congrArg₂ (· + ·) (LinearMap.comp_assoc _ _ _).symm
    (hZ.trans (congrArg ((-1 : ℤ) ^ p • ·) hN))

/-- Obligation of `LeftComodule.cobarInternalProduct`: its Leibniz identity in degree `p + q`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
private theorem LeftComodule.cobarInternalProduct_leibniz (Q : LeftComodule R C N)
    (Q'' : LeftComodule R C L) (μ : N ⊗[R] N →ₗ[R] L)
    (hμ : Q''.coact ∘ₗ μ = μ.lTensor C ∘ₗ (Q.tensor Q).coact) :
    CochainComplex.IsLeibnizPairing
      ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q)
      ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q)
      ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q'') fun p q ↦
        (((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q'').XIsoOfEq
          (Nat.add_comm q p)).hom.hom ∘ₗ Q.cobarProduct μ p q :=
  cobar_isLeibnizPairing (RightComodule.trivial R (1 : GroupLike R C)) Q
    (RightComodule.trivial R (1 : GroupLike R C)) Q (RightComodule.trivial R (1 : GroupLike R C))
    Q'' (fun p q ↦ Q.cobarProduct μ p q) (LeftComodule.cobarProduct_leibniz Q Q'' μ hμ)

end DefinitionObligations

/-- The internal product `φ f : C^p(k, Γ, N) ⊗ C^q(k, Γ, N) → C^{p+q}(k, Γ, L)` of cobar complexes
for a bialgebra `Γ` and a comodule map `μ : N ⊗ N → L` from the diagonal comodule
`LeftComodule.tensor` (`hμ`): `RightComodule.cobarAlexanderWhitney` (`k` coacted on by the unit),
then the map of cobar complexes induced by the coalgebra map `Bialgebra.mulCoalgHom`, `k ⊗ k ≅ k`
and `μ`; that is, the level-wise `LeftComodule.cobarProduct`, indexed by `p + q` (one transport
from `q + p`), bundled with its Leibniz identity (`CochainComplex.IsLeibnizPairing`). For `μ = 1`
(`Q'' = Q.tensor Q`) it is the source's `φ f : C(k, N) ⊗ C(k, N) → C(k, N ⊗ N)`; for a comodule
algebra `N` with `μ` its multiplication, the product on `C(k, N)`.
See more: bruner-rognes-ass-tmf, Definition 2.19.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
def LeftComodule.cobarInternalProduct (Q : LeftComodule R C N) (Q'' : LeftComodule R C L)
    (μ : N ⊗[R] N →ₗ[R] L) (hμ : Q''.coact ∘ₗ μ = μ.lTensor C ∘ₗ (Q.tensor Q).coact) :
    {f : (p q : ℕ) → ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q).X p ⊗[R]
        ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q).X q →ₗ[R]
          ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q'').X (p + q) //
      CochainComplex.IsLeibnizPairing
        ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q)
        ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q)
        ((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q'') f} :=
  ⟨fun p q ↦ (((RightComodule.trivial R (1 : GroupLike R C)).cobarComplex Q'').XIsoOfEq
      (Nat.add_comm q p)).hom.hom ∘ₗ Q.cobarProduct μ p q,
    LeftComodule.cobarInternalProduct_leibniz Q Q'' μ hμ⟩

end Bialgebra
