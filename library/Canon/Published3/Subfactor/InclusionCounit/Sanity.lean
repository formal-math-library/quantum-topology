/-
Tests for the counit of an inclusion of algebras.
-/
import Canon.Lemmas.Links3.Subfactor.DiagonalExpectation
import Canon.Published3.Subfactor.InclusionCounit
import Canon.Subfactor.ConditionalExpectation
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Published3.Subfactor.InclusionCounitSanity

open CategoryTheory MonoidalCategory MulOpposite TensorProduct _root_.Subfactor

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-! ### Diagonal matrices in matrices -/

/-- The counit of the diagonal matrices in the matrices of size two takes the diagonal part. -/
theorem counit_diagonal :
    ((regularBimod.equiv ℤ (diagonalSubalgebra ℤ)).symm
      ((inclusionCounit (diagonalExpectation ℤ) (diagonalExpectation_mul_mul ℤ)).hom
        (inclusionBimodule.equiv (diagonalSubalgebra ℤ) !![1, 2; 3, 4])) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, 4] := by
  change Matrix.diagonal (fun i => (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) i i) = _
  decide

/-! ### General properties -/

/-- If the map `E` fixes the elements of `N`, as a conditional expectation does, then the counit
after the unit of the algebra object is the identity. -/
theorem unit_counit {N : Subalgebra k M} (E : M →ₗ[k] N)
    (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b) (h : ∀ a : N, E a = a) :
    inclusionBimodule.unit N ≫ inclusionCounit E hE = 𝟙 (𝟙_ (BimodCatB k N)) := by
  refine ModuleCat.hom_ext (M := regularBimod k N) (N := regularBimod k N)
    (LinearMap.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective x
  exact congrArg (regularBimod.equiv k N) (h a)

/-- A conditional expectation of a von Neumann algebra `M` onto a von Neumann subalgebra `N` gives a
counit, which is a left inverse of the unit. -/
theorem exists_counit_of_isExpectation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h : IsExpectation N M E) :
    ∃ (F : M.toSubalgebra →ₗ[ℂ] Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (hF : ∀ (a b : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (m : M.toSubalgebra),
        F (a * m * b) = a * F m * b),
      (∀ m, ((F m : M.toSubalgebra) : H →L[ℂ] H) = E m) ∧
        inclusionBimodule.unit _ ≫ inclusionCounit F hF = 𝟙 _ := by
  obtain ⟨hNM, hN, hadd, hsmul, -, hmul, hfix⟩ := h
  refine ⟨⟨⟨fun m => ⟨⟨E m, hNM (hN m m.2)⟩, hN m m.2⟩, fun x y => ?_⟩, fun c x => ?_⟩,
    fun a b m => ?_, fun m => rfl, unit_counit _ _ fun a => ?_⟩
  · exact Subtype.ext (Subtype.ext (hadd x x.2 y y.2))
  · exact Subtype.ext (Subtype.ext (hsmul c x x.2))
  · exact Subtype.ext (Subtype.ext (hmul _ a.2 _ m.2 _ b.2))
  · exact Subtype.ext (Subtype.ext (hfix _ a.2))

/-- Every map of bimodules from `M` to `N` is the counit of one linear map. -/
theorem existsUnique_counit {N : Subalgebra k M} (f : inclusionBimodule N ⟶ 𝟙_ (BimodCatB k N)) :
    ∃! E : M →ₗ[k] N, ∃ hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b,
      inclusionCounit E hE = f := by
  let g : (inclusionBimodule N).toModuleCat ⟶ regularBimod k N := f
  let E : M →ₗ[k] N :=
    { toFun := fun m => (regularBimod.equiv k N).symm (g.hom (inclusionBimodule.equiv N m))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [← inclusionBimodule.base_smul_equiv, bimodTensor.base_smul_def, map_smul,
          ← bimodTensor.base_smul_def, regularBimod.equiv_symm_base_smul]
        rfl }
  have hEg (m : M) : regularBimod.equiv k N (E m) = g.hom (inclusionBimodule.equiv N m) :=
    (regularBimod.equiv k N).apply_symm_apply _
  have hE (a b : N) (m : M) : E (a * m * b) = a * E m * b := by
    refine (regularBimod.equiv k N).injective ?_
    have h := inclusionBimodule.smul_equiv N a (op b) m
    have h' := regularBimod.smul_equiv (k := k) a (op b) (E m)
    rw [unop_op] at h h'
    rw [hEg, ← h, map_smul, ← hEg, h']
  refine ⟨E, ⟨hE, ?_⟩, ?_⟩
  · refine ModuleCat.hom_ext (M := (inclusionBimodule N).toModuleCat) (N := regularBimod k N)
      (LinearMap.ext fun x => ?_)
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
    exact (inclusionCounit_apply E hE m).trans (hEg m)
  · rintro F ⟨hF, hFf⟩
    refine LinearMap.ext fun m => (regularBimod.equiv k N).injective ?_
    rw [hEg, ← inclusionCounit_apply F hF m, hFf]

end Published3.Subfactor.InclusionCounitSanity
