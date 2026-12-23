import Canon.Topology.Knot.FiniteType.LieWeightSystem.Universal
import Canon.Algebra.Vertex.Super
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.Tactic.NoncommRing


noncomputable section

open scoped TensorProduct DirectSum

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
  (𝓛 : ZMod 2 → Submodule k L) [DirectSum.Decomposition 𝓛]

namespace TensorProduct

def superSwap : L ⊗[k] L ≃ₗ[k] L ⊗[k] L :=
  let d := TensorProduct.congr (DirectSum.decomposeLinearEquiv 𝓛)
    (DirectSum.decomposeLinearEquiv 𝓛)
  d ≪≫ₗ gradedComm k (fun i => 𝓛 i) (fun i => 𝓛 i) ≪≫ₗ d.symm

end TensorProduct

def Equiv.Perm.superKoszulSign {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin m → ZMod 2) : ℤˣ :=
  (-1) ^ (Finset.univ.filter fun ab : Fin m × Fin m =>
    ab.1 < ab.2 ∧ σ ab.2 < σ ab.1 ∧ p ab.1 = 1 ∧ p ab.2 = 1).card

def TensorPower.superPermAction {m : ℕ} (σ : Equiv.Perm (Fin m)) : Module.End k (⨂[k]^m L) :=
  ∑ p : Fin m → ZMod 2, (((σ.superKoszulSign p : ℤˣ) : ℤ) : k) •
    ((PiTensorProduct.reindex k (fun _ => L) σ).toLinearMap ∘ₗ
      PiTensorProduct.map fun a => (𝓛 (p a)).subtype ∘ₗ
        DirectSum.component k (ZMod 2) (fun i => 𝓛 i) (p a) ∘ₗ
          (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap)

variable {𝓛}

namespace Superalgebra

variable {A : Type*} [Ring A] [Algebra k A] (𝒜 : ZMod 2 → Submodule k A) [Superalgebra 𝒜]

def lieSuperalgebra : LieSuperalgebra 𝒜 :=
  have two : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  have h : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      supercommutator 𝒜 x y = x * y - (-1 : k) ^ (i.val * j.val) • (y * x) := by
    intro i j x y hx hy
    have odd : ∀ (l : ZMod 2) (z : A), z ∈ 𝒜 l →
        ((DirectSum.decompose 𝒜 z 1 : 𝒜 1) : A) = if l = 1 then z else 0 := fun l z hz => by
      split_ifs with hl
      · exact DirectSum.decompose_of_mem_same 𝒜 (hl ▸ hz)
      · exact DirectSum.decompose_of_mem_ne 𝒜 hz hl
    simp only [supercommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
      Submodule.coe_subtype]
    erw [odd i x hx, odd j y hy]
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
      simp only [zero_ne_one, ↓reduceIte, mul_zero, zero_mul, add_zero,
        ZMod.val_zero, ZMod.val_one, mul_one, pow_zero, pow_one, one_smul, neg_smul, two_smul,
        sub_add_add_cancel, sub_neg_eq_add]
  have hm : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      supercommutator 𝒜 x y ∈ 𝒜 (i + j) := fun i j x y hx hy => by
    rw [h i j x y hx hy]
    exact sub_mem (SetLike.GradedMul.mul_mem hx hy)
      (Submodule.smul_mem _ _ (add_comm j i ▸ SetLike.GradedMul.mul_mem hy hx))
  { bracket := supercommutator 𝒜
    bracket_mem := hm
    skew := fun i j x y hx hy => by
      rw [h i j x y hx hy, h j i y x hy hx]
      rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
        simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
          neg_smul, neg_sub, sub_neg_eq_add, smul_add, neg_add_rev, neg_neg]
    jacobi := fun i j l x y z hx hy hz => by
      have e11 : (1 : ZMod 2) + 1 = 0 := rfl
      have v1 : (1 : ZMod 2).val = 1 := rfl
      rw [h _ l _ z (hm i j x y hx hy) hz, h _ i _ x (hm j l y z hy hz) hx,
        h _ j _ y (hm l i z x hz hx) hy, h i j x y hx hy, h j l y z hy hz, h l i z x hz hx]
      rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
        rcases two l with rfl | rfl <;>
        simp only [e11, zero_add, add_zero, ZMod.val_zero, v1, mul_zero, mul_one,
          pow_zero, pow_one, one_smul, neg_smul] <;>
        noncomm_ring }

end Superalgebra

namespace Matrix

variable (k) (m n : ℕ)

instance superGrading.superalgebra : Superalgebra (superGrading k m n) :=
  have key : ∀ a b c i j : ZMod 2, a + c = i → c + b = j → a + b = i + j := by decide
  have key2 : ∀ s : ZMod 2, s ≠ 1 → s = 0 := by decide
  let par := Sum.elim (fun _ : Fin m => (0 : ZMod 2)) (fun _ : Fin n => 1)
  have hmem : ∀ (i : ZMod 2) (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k),
      X ∈ superGrading k m n i ↔ ∀ a b, par a + par b ≠ i → X a b = 0 := fun _ _ => Iff.rfl
  have hcompl : IsCompl (superGrading k m n 0) (superGrading k m n 1) := by
    refine ⟨Submodule.disjoint_def.mpr fun X h0 h1 => ?_, codisjoint_iff.mpr ?_⟩
    · ext a b
      by_cases h : par a + par b = 0
      · exact (hmem 1 X).mp h1 a b fun h' => absurd (h.symm.trans h') (by decide)
      · exact (hmem 0 X).mp h0 a b h
    · refine Submodule.eq_top_iff'.mpr fun X => Submodule.mem_sup.mpr ?_
      let E : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
        of fun a b => if par a + par b = 0 then X a b else 0
      exact ⟨E, (hmem 0 E).mpr fun a b h => by simp only [E, of_apply, h, ↓reduceIte], X - E,
        (hmem 1 _).mpr fun a b h => by
          simp only [E, sub_apply, of_apply, key2 _ h, ↓reduceIte, sub_self], by abel⟩
  { mul_mem := fun {i j} X Y hX hY => (hmem _ _).mpr fun a b hab => by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : par a + par c = i
      · by_cases h2 : par c + par b = j
        · exact absurd (key _ _ _ _ _ h1 h2) hab
        · rw [(hmem j Y).mp hY c b h2, mul_zero]
      · rw [(hmem i X).mp hX a c h1, zero_mul]
    toDecomposition := DirectSum.IsInternal.chooseDecomposition _
      ((DirectSum.isInternal_submodule_iff_isCompl _ (by decide)
        (Set.ext fun x => by
          simpa only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff] using
            (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x)).mpr
          hcompl)
    smul_mul := smul_mul_assoc
    mul_smul := mul_smul_comm }

def generalLinearSuperalgebra : LieSuperalgebra (superGrading k m n) :=
  Superalgebra.lieSuperalgebra _

def superTraceForm : LinearMap.BilinForm k (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :=
  (LinearMap.mul k _).compr₂ (traceLinearMap (Fin m ⊕ Fin n) k k ∘ₗ
    LinearMap.mulLeft k (diagonal (Sum.elim (fun _ => 1) fun _ => -1)))

end Matrix
