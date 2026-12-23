import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Fixture
import Canon.Lemmas.PDG.Morita.Ground
import Canon.Published3.PDG.Tensor

/-!
# Tests for the tensor product of a p-DG module and a p-complex

The action, the degrees and the differential are computed on pure tensors.  The underlying p-complex
is that of the external tensor product, and tensoring with the ground field gives the module back.
Over `𝔽₂` the differential of `1 ⊗ 1` in the square of the dual numbers with the differential `ε` is
not zero.
-/

namespace Published3.PDG.TensorSanity

open CategoryTheory TensorProduct

universe u

section Laws

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Law. `∂ (m ⊗ v) = ∂ m ⊗ v + m ⊗ ∂ v`. -/
theorem tensor_d_tmul (M : PDG.Mod A) (V : PDG.Mod B) (m : M.carrier) (v : V.carrier) :
    (tensor M V).d (m ⊗ₜ[k] v) = M.d m ⊗ₜ[k] v + m ⊗ₜ[k] V.d v :=
  rfl

/-- Value. The algebra acts on the first factor. -/
theorem tensor_smul (M : PDG.Mod A) (V : PDG.Mod B) (a : A.carrier) (m : M.carrier)
    (v : V.carrier) :
    a • (show (tensor M V).carrier from m ⊗ₜ[k] v) = (a • m) ⊗ₜ[k] v :=
  rfl

/-- Law. Degrees add. -/
theorem tensor_mem (M : PDG.Mod A) (V : PDG.Mod B) {i j : ℤ} {m : M.carrier} {v : V.carrier}
    (hm : m ∈ M.grading i) (hv : v ∈ V.grading j) : m ⊗ₜ[k] v ∈ (tensor M V).grading (i + j) :=
  Submodule.tmul_mem_tensorGrading hm hv

/-- Link. The pieces and the differential are those of the external tensor product. -/
theorem tensor_eq_box (M : PDG.Mod A) (V : PDG.Mod B) :
    (tensor M V).grading = (M.box V).grading ∧ (tensor M V).d = (M.box V).d :=
  ⟨rfl, rfl⟩

/-- Example. Tensoring with the ground field as a p-complex gives the module back. -/
theorem nonempty_tensor_regular_iso (hB : Function.Bijective (algebraMap k B.carrier))
    (M : PDG.Mod A) : Nonempty (tensor M (PDG.Mod.regular B) ≅ M) := by
  let σ : B.carrier ≃ₗ[k] k := (LinearEquiv.ofBijective (Algebra.linearMap k B.carrier) hB).symm
  let e : M.carrier ⊗[k] B.carrier ≃ₗ[A.carrier] M.carrier :=
    (AlgebraTensorModule.congr (LinearEquiv.refl A.carrier M.carrier) σ).trans
      (AlgebraTensorModule.rid k A.carrier M.carrier)
  have he (m : M.carrier) (b : B.carrier) : e (m ⊗ₜ[k] b) = σ b • m := by simp [e]
  have he' (m : M.carrier) : e.symm m = m ⊗ₜ[k] (1 : B.carrier) := e.symm_apply_eq.2 <| by
    rw [he, show σ 1 = 1 from (LinearEquiv.symm_apply_eq _).2 (map_one (algebraMap k _)).symm,
      one_smul]
  have hd : ∀ x, e ((tensor M (PDG.Mod.regular B)).d x) = M.d (e x) := LinearMap.congr_fun <|
    show e.toLinearMap.restrictScalars k ∘ₗ (tensor M (PDG.Mod.regular B)).d =
        M.d ∘ₗ e.toLinearMap.restrictScalars k from TensorProduct.ext' fun m (b : B.carrier) => by
      show e (M.d m ⊗ₜ[k] b + m ⊗ₜ[k] B.d b) = M.d (e (m ⊗ₜ[k] b))
      rw [PDG.Ground.d_eq_zero hB, tmul_zero, add_zero, he, he, map_smul]
  refine ⟨⟨⟨e.toLinearMap, fun n x hx => ?_, hd⟩,
    ⟨e.symm.toLinearMap, fun n m hm => ?_, fun m => ?_⟩,
    PDG.Mod.Hom.ext e.symm_comp, PDG.Mod.Hom.ext e.comp_symm⟩⟩
  · refine Submodule.tensorGrading_induction (p := fun x => e x ∈ M.grading n)
      (by rw [map_zero]; exact zero_mem _) (fun i j hij m hm b hb => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => (LinearMap.map_smul_of_tower e.toLinearMap c x).symm ▸
        Submodule.smul_mem _ c hx) hx
    rw [he]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [← hij, add_zero]
      exact Submodule.smul_mem _ _ hm
    · rw [PDG.Ground.eq_zero_of_mem hB hj hb, map_zero, zero_smul]
      exact zero_mem _
  · show e.symm m ∈ Submodule.tensorGrading M.grading B.grading n
    rw [he', ← add_zero n]
    exact Submodule.tmul_mem_tensorGrading hm B.isPDGAlgebra.graded.one_mem
  · exact e.symm_apply_eq.2 ((hd (e.symm m)).trans (congrArg M.d (e.apply_symm_apply m))).symm

end Laws

section Example

open _root_.PDG.Fixture

/-- Example. In the square of the dual numbers over `𝔽₂` with the differential `ε` the differential
of `1 ⊗ 1` is `ε ⊗ 1 + 1 ⊗ ε`, which is not zero. -/
theorem tensor_d_twist :
    (tensor twistMod twistMod).d ((1 : D) ⊗ₜ[K] (1 : D)) =
        (DualNumber.eps : D) ⊗ₜ[K] (1 : D) + (1 : D) ⊗ₜ[K] (DualNumber.eps : D) ∧
      (tensor twistMod twistMod).d ((1 : D) ⊗ₜ[K] (1 : D)) ≠
        (show (tensor twistMod twistMod).carrier from (0 : D ⊗[K] D)) := by
  have e : (tensor twistMod twistMod).d ((1 : D) ⊗ₜ[K] (1 : D)) =
      (DualNumber.eps : D) ⊗ₜ[K] (1 : D) + (1 : D) ⊗ₜ[K] (DualNumber.eps : D) := by
    refine (tensor_d_tmul twistMod twistMod (1 : D) (1 : D)).trans ?_
    simp
    rfl
  refine ⟨e, fun h => ?_⟩
  let c : D ⊗[K] D →ₗ[K] K := (TensorProduct.lid K K).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom K K) (TrivSqZeroExt.fstHom K K K).toLinearMap
  have h0 := congrArg c (e.symm.trans h)
  simp [c] at h0

end Example

end Published3.PDG.TensorSanity
