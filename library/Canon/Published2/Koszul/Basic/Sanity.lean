import Canon.Lemmas.Links2.Koszul.Free
import Canon.Lemmas.Links2.Koszul.Step
import Canon.Published2.Koszul.Basic

/-!
# Tests for Koszul factorizations with coefficients

* For no pairs it is `N → 0 → N`, for one pair `N --a--> N --b--> N`, and each further pair makes
  the total factorization out of the one before.
* With coefficients in `R` it is the Koszul factorization of the library, also in its form as a free
  module with a matrix.
-/

namespace Published2.Koszul

universe v u

open CategoryTheory TensorProduct

variable {R : Type u} [CommRing R] {N : Type v} [AddCommGroup N] [Module R N] {m : ℕ}

/-- For no pairs it is `N → 0 → N`. -/
theorem factorization_zero (a b : Fin 0 → R) :
    Nonempty ((factorization N a b).X₀ ≃ₗ[R] N) ∧ Subsingleton (factorization N a b).X₁ :=
  ⟨⟨TensorProduct.rid R N⟩, (inferInstance : Subsingleton (N ⊗[R] PUnit.{u + 1}))⟩

/-- For one pair it is `N --a--> N --b--> N`. -/
theorem factorization_one (a b : R) :
    ∃ (e₀ : (factorization N ![a] ![b]).X₀ ≃ₗ[R] N) (e₁ : (factorization N ![a] ![b]).X₁ ≃ₗ[R] N),
      (∀ x, e₁ ((factorization N ![a] ![b]).d₀ x) = a • e₀ x) ∧
        ∀ x, e₀ ((factorization N ![a] ![b]).d₁ x) = b • e₁ x := by
  refine ⟨TensorProduct.rid R N, TensorProduct.rid R N, fun (x : N ⊗[R] R) => ?_,
    fun (x : N ⊗[R] R) => ?_⟩
  · change TensorProduct.rid R N (LinearMap.lTensor N (a • .id) x) = a • TensorProduct.rid R N x
    simp
  · change TensorProduct.rid R N (LinearMap.lTensor N (b • .id) x) = b • TensorProduct.rid R N x
    simp

/-- Each further pair makes the total factorization out of the Koszul factorization of the pairs
before it: its tensor product with the factorization of the pair. -/
theorem factorization_succ (a b : Fin (m + 1) → R) :
    Nonempty (factorization N a b ≅ Published3.Factorization.koszulTensor (a (Fin.last m))
      (b (Fin.last m)) ((add_comm _ _).trans (Fin.sum_univ_castSucc fun i => a i * b i).symm)
      (factorization N (fun i => a i.castSucc) fun i => b i.castSucc)) :=
  nonempty_iso_koszulTensor N a b

/-- With coefficients in `R` it is the Koszul factorization. -/
theorem nonempty_factorization_iso (a b : Fin m → R) :
    Nonempty (factorization R a b ≅ Duplex.koszulFactorization m a b) := by
  let K := Duplex.koszulFactorization m a b
  refine ⟨⟨⟨(TensorProduct.lid R K.X₀).toLinearMap, (TensorProduct.lid R K.X₁).toLinearMap, ?_, ?_⟩,
    ⟨(TensorProduct.lid R K.X₀).symm.toLinearMap, (TensorProduct.lid R K.X₁).symm.toLinearMap,
      rfl, rfl⟩, ?_, ?_⟩⟩
  · exact TensorProduct.ext' fun r x => (map_smul K.d₀ r x).symm
  · exact TensorProduct.ext' fun r x => (map_smul K.d₁ r x).symm
  · exact Duplex.Hom.ext (TensorProduct.lid R K.X₀).symm_comp (TensorProduct.lid R K.X₁).symm_comp
  · exact Duplex.Hom.ext (TensorProduct.lid R K.X₀).comp_symm (TensorProduct.lid R K.X₁).comp_symm

/-- The graded Koszul factorization of the library, which is given by a matrix, has the same modules
and the same differential. -/
theorem exists_equiv_gradedKoszul {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℤ → σ}
    {δ : ℤ} (a b : Fin m → R) (k : Fin m → ℤ) (ha : ∀ i, a i ∈ 𝒜 (δ - k i))
    (hb : ∀ i, b i ∈ 𝒜 (k i + δ)) :
    ∃ e : ((GradedFactorization.koszul m a b k ha hb).ι → R) ≃ₗ[R]
        (factorization R a b).X₀ × (factorization R a b).X₁,
      (∀ i, ((GradedFactorization.koszul m a b k ha hb).parity i = 0 → (e (Pi.single i 1)).2 = 0) ∧
        ((GradedFactorization.koszul m a b k ha hb).parity i = 1 → (e (Pi.single i 1)).1 = 0)) ∧
      ∀ x, e ((GradedFactorization.koszul m a b k ha hb).d.mulVec x) =
        (factorization R a b).oddEnd (e x) :=
  exists_equiv_koszul a b k

end Published2.Koszul
