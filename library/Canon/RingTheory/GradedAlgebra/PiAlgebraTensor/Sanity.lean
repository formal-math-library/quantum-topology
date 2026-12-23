import Canon.Lemmas.GradedAlgebra.PiAlgebraExamples
import Canon.RingTheory.GradedAlgebra.GroupGraded.Widening.Agreement
import Canon.RingTheory.GradedAlgebra.PiAlgebra.Sanity
import Canon.RingTheory.GradedAlgebra.PiAlgebraTensor

/-!
# Tests for the tensor product of `π`-algebras

* The piece of degree `α` of `L ⊗ L'` is the tensor product `L_α ⊗ L'_α`: there is a linear
  equivalence under which `a ⊗ a'` is the element over `a ⊗ a'` of the tensor product of the
  algebras; every such `a ⊗ a'` lies in the piece of degree `α`.
* The product is that of the tensor product of the algebras: the elements over `a ⊗ a'` and
  `b ⊗ b'` have the product over `a * b ⊗ a' * b'`.
* Only elements of the same degree are paired: if `a ⊗ b`, for `a` and `b` of different
  degrees, lies in `L ⊗ L'`, then it is zero. In the tensor square of the group algebra `K[π]`
  the element `α ⊗ α` has the degree `α`, and `α ⊗ β` for `α ≠ β` is missing.
* A piece of `L ⊗ L'` is zero if the piece of the same degree of `L` or of `L'` is zero; so the
  tensor product with an algebra placed in degree `1` is placed in degree `1`.
* Values: the pieces of the tensor square of `K[π]` are free of rank one, and the pieces of
  `K[π] ⊗ L` are the pieces of `L`.
* The underlying algebra and the pieces are those of the tensor product of the crossed group
  algebras of the library.
-/

namespace PiAlgebraTensorSanity

open TensorProduct

section Laws

variable {π : Type*} [Group π] {K : Type*} [CommRing K]

/-- The linear equivalence of the piece of degree `α` of the tensor product of `A` and `B` with
the tensor product of the pieces of degree `α` of `A` and of `B`. -/
noncomputable def pieceEquiv (A B : PiAlgebra π K) (α : π) :
    (A.tensor B).piece α ≃ₗ[K] A.piece α ⊗[K] B.piece α :=
  Submodule.comapRangeMapSubtypeEquiv (f := (PiAlgebra.tensorSubalgebra A B).val.toLinearMap)
    Subtype.val_injective
    ((Submodule.exists_retraction_of_iSupIndep A.independent A.iSup_piece α).imp fun _ h => h.1)
    ((Submodule.exists_retraction_of_iSupIndep B.independent B.iSup_piece α).imp fun _ h => h.1)
    ((le_iSup (PiAlgebra.tensorPiece A B) α).trans (PiAlgebra.range_val_tensorSubalgebra A B).ge)

/-- Value. The piece of degree `α` of the tensor product of `A` and `B` is the tensor product
of the pieces of degree `α` of `A` and of `B`: a linear equivalence under which `a ⊗ a'` is the
element over `a ⊗ a'` of the tensor product of the underlying algebras. -/
theorem exists_piece_tensor_equiv (A B : PiAlgebra π K) (α : π) :
    ∃ e : (A.tensor B).piece α ≃ₗ[K] A.piece α ⊗[K] B.piece α,
      ∀ (a : A.piece α) (a' : B.piece α),
        PiAlgebra.tensorVal A B (e.symm (a ⊗ₜ a')).1 =
          (a : A.Carrier) ⊗ₜ[K] (a' : B.Carrier) :=
  ⟨pieceEquiv A B α, fun a a' =>
    Submodule.map_comapRangeMapSubtypeEquiv_symm_tmul
      (f := (PiAlgebra.tensorSubalgebra A B).val.toLinearMap) _ _ _ _ a a'⟩

/-- Property. For `a` and `a'` of the same degree `α` the element `a ⊗ a'` lies in the tensor
product of `A` and `B`, in the piece of degree `α`. -/
theorem exists_mem_piece_tensor (A B : PiAlgebra π K) {α : π} {a : A.Carrier}
    (ha : a ∈ A.piece α) {a' : B.Carrier} (ha' : a' ∈ B.piece α) :
    ∃ x : (A.tensor B).Carrier, x ∈ (A.tensor B).piece α ∧
      PiAlgebra.tensorVal A B x = a ⊗ₜ[K] a' := by
  have hmem : a ⊗ₜ[K] a' ∈ PiAlgebra.tensorPiece A B α := ⟨⟨a, ha⟩ ⊗ₜ ⟨a', ha'⟩, rfl⟩
  exact ⟨⟨a ⊗ₜ[K] a', Submodule.mem_iSup_of_mem α hmem⟩, hmem, rfl⟩

/-- Property. The product is taken factor by factor: the elements over `a ⊗ a'` and `b ⊗ b'`
have the product over `a * b ⊗ a' * b'`, and the unit is over `1 ⊗ 1`. -/
theorem val_mul_eq_tmul (A B : PiAlgebra π K) {x y : (A.tensor B).Carrier} {a b : A.Carrier}
    {a' b' : B.Carrier} (hx : PiAlgebra.tensorVal A B x = a ⊗ₜ[K] a')
    (hy : PiAlgebra.tensorVal A B y = b ⊗ₜ[K] b') :
    PiAlgebra.tensorVal A B (x * y) = (a * b) ⊗ₜ[K] (a' * b') ∧
      PiAlgebra.tensorVal A B (1 : (A.tensor B).Carrier) = 1 ⊗ₜ[K] 1 := by
  refine ⟨?_, rfl⟩
  rw [map_mul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul]

/-- Property. Only elements of the same degree are paired: if `a ⊗ b` lies in the tensor product
of `A` and `B` for `a` of degree `α` and `b` of another degree `β`, then `a ⊗ b = 0`. -/
theorem tmul_eq_zero_of_ne (A B : PiAlgebra π K) {α β : π} (h : α ≠ β) {a : A.Carrier}
    (ha : a ∈ A.piece α) {b : B.Carrier} (hb : b ∈ B.piece β) (x : (A.tensor B).Carrier)
    (hx : PiAlgebra.tensorVal A B x = a ⊗ₜ[K] b) : a ⊗ₜ[K] b = 0 := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_retraction_of_iSupIndep A.independent A.iSup_piece α
  obtain ⟨r', hr', hr0'⟩ :=
    Submodule.exists_retraction_of_iSupIndep B.independent B.iSup_piece β
  let q : A.Carrier ⊗[K] B.Carrier →ₗ[K] A.Carrier ⊗[K] B.Carrier :=
    TensorProduct.map ((A.piece α).subtype ∘ₗ r) ((B.piece β).subtype ∘ₗ r')
  have hfix : q (a ⊗ₜ[K] b) = a ⊗ₜ[K] b := by
    have e1 : r a = ⟨a, ha⟩ := LinearMap.congr_fun hr ⟨a, ha⟩
    have e2 : r' b = ⟨b, hb⟩ := LinearMap.congr_fun hr' ⟨b, hb⟩
    show ((A.piece α).subtype (r a)) ⊗ₜ[K] ((B.piece β).subtype (r' b)) = a ⊗ₜ[K] b
    rw [e1, e2]
    rfl
  have hkill : (⨆ γ, PiAlgebra.tensorPiece A B γ) ≤ LinearMap.ker q :=
    iSup_le fun γ => by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.comp_assoc, LinearMap.comp_assoc]
      by_cases hγ : γ = α
      · rw [hr0' γ (fun hγβ => h (hγ.symm.trans hγβ)), LinearMap.comp_zero,
          TensorProduct.map_zero_right, LinearMap.zero_apply]
      · rw [hr0 γ hγ, LinearMap.comp_zero, TensorProduct.map_zero_left, LinearMap.zero_apply]
  have hmem : a ⊗ₜ[K] b ∈ ⨆ γ, PiAlgebra.tensorPiece A B γ := hx ▸ x.2
  exact hfix.symm.trans (hkill hmem)

/-- Value. A piece of the tensor product is zero if the piece of the same degree of the second
factor is zero. -/
theorem piece_tensor_eq_bot_right (A B : PiAlgebra π K) {α : π} (h : B.piece α = ⊥) :
    (A.tensor B).piece α = ⊥ := by
  have hs : Subsingleton (B.piece α) := by
    rw [h]
    infer_instance
  have : Subsingleton ((A.tensor B).piece α) :=
    (pieceEquiv A B α).toEquiv.subsingleton
  exact Submodule.eq_bot_of_subsingleton

/-- Value. A piece of the tensor product is zero if the piece of the same degree of the first
factor is zero. -/
theorem piece_tensor_eq_bot_left (A B : PiAlgebra π K) {α : π} (h : A.piece α = ⊥) :
    (A.tensor B).piece α = ⊥ := by
  have hs : Subsingleton (A.piece α) := by
    rw [h]
    infer_instance
  have : Subsingleton ((A.tensor B).piece α) :=
    (pieceEquiv A B α).toEquiv.subsingleton
  exact Submodule.eq_bot_of_subsingleton

end Laws

section Examples

variable (π : Type*) [Group π] (K : Type*) [CommRing K]

/-- Example. In the tensor square of the group algebra `K[π]` the element `α ⊗ α` has the
degree `α`. -/
theorem exists_mem_piece_tensor_groupAlgebra (α : π) :
    ∃ x : ((PiAlgebra.groupAlgebra π K).tensor (PiAlgebra.groupAlgebra π K)).Carrier,
      x ∈ ((PiAlgebra.groupAlgebra π K).tensor (PiAlgebra.groupAlgebra π K)).piece α ∧
        PiAlgebra.tensorVal (PiAlgebra.groupAlgebra π K) (PiAlgebra.groupAlgebra π K) x =
          (MonoidAlgebra.single α 1 : MonoidAlgebra K π) ⊗ₜ[K]
            (MonoidAlgebra.single α 1 : MonoidAlgebra K π) :=
  exists_mem_piece_tensor (PiAlgebra.groupAlgebra π K) (PiAlgebra.groupAlgebra π K)
    ⟨1, rfl⟩ ⟨1, rfl⟩

/-- Counterexample. Over a non-zero ring the element `α ⊗ β` of `K[π] ⊗ K[π]`, for `α ≠ β`,
does not lie in the tensor square of the `π`-algebra `K[π]`: the tensor product of
`π`-algebras is smaller than the tensor product of the algebras. -/
theorem not_exists_tensorVal_eq_single_tmul_single [Nontrivial K] {α β : π} (h : α ≠ β) :
    ¬ ∃ x : ((PiAlgebra.groupAlgebra π K).tensor (PiAlgebra.groupAlgebra π K)).Carrier,
      PiAlgebra.tensorVal (PiAlgebra.groupAlgebra π K) (PiAlgebra.groupAlgebra π K) x =
        (MonoidAlgebra.single α 1 : MonoidAlgebra K π) ⊗ₜ[K]
          (MonoidAlgebra.single β 1 : MonoidAlgebra K π) := by
  rintro ⟨x, hx⟩
  have h0 : (MonoidAlgebra.single α 1 : MonoidAlgebra K π) ⊗ₜ[K]
      (MonoidAlgebra.single β 1 : MonoidAlgebra K π) = 0 :=
    tmul_eq_zero_of_ne (PiAlgebra.groupAlgebra π K) (PiAlgebra.groupAlgebra π K) h
      (a := MonoidAlgebra.single α 1) ⟨1, rfl⟩ (b := MonoidAlgebra.single β 1) ⟨1, rfl⟩ x hx
  let c : π → MonoidAlgebra K π →ₗ[K] K := fun γ =>
    Finsupp.lapply γ ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have h1 : (LinearMap.mul' K K ∘ₗ TensorProduct.map (c α) (c β))
      ((MonoidAlgebra.single α 1 : MonoidAlgebra K π) ⊗ₜ[K]
        (MonoidAlgebra.single β 1 : MonoidAlgebra K π)) = 0 := by
    rw [h0, map_zero]
  have h2 : (LinearMap.mul' K K ∘ₗ TensorProduct.map (c α) (c β))
      ((MonoidAlgebra.single α 1 : MonoidAlgebra K π) ⊗ₜ[K]
        (MonoidAlgebra.single β 1 : MonoidAlgebra K π)) = 1 := by
    simp [c]
  exact one_ne_zero (h2.symm.trans h1)

/-- Value. Over a non-zero ring the pieces of the tensor square of the group algebra `K[π]` are
free of rank one. -/
theorem finrank_piece_tensor_groupAlgebra [Nontrivial K] (α : π) :
    Module.finrank K
      (((PiAlgebra.groupAlgebra π K).tensor (PiAlgebra.groupAlgebra π K)).piece α) = 1 := by
  have e : ((PiAlgebra.groupAlgebra π K).tensor (PiAlgebra.groupAlgebra π K)).piece α ≃ₗ[K] K :=
    (pieceEquiv (PiAlgebra.groupAlgebra π K) (PiAlgebra.groupAlgebra π K)
      α).trans ((TensorProduct.congr (MonoidAlgebra.rangeLsingleEquiv K π α).symm
        (MonoidAlgebra.rangeLsingleEquiv K π α).symm).trans (TensorProduct.lid K K))
  exact e.finrank_eq.trans (Module.finrank_self K)

/-- Value. The pieces of the tensor product of the group algebra `K[π]` and a `π`-algebra `A`
are the pieces of `A`. -/
theorem nonempty_piece_groupAlgebra_tensor_equiv (A : PiAlgebra π K) (α : π) :
    Nonempty (((PiAlgebra.groupAlgebra π K).tensor A).piece α ≃ₗ[K] A.piece α) :=
  ⟨(pieceEquiv (PiAlgebra.groupAlgebra π K) A α).trans
    ((TensorProduct.congr (MonoidAlgebra.rangeLsingleEquiv K π α).symm
      (LinearEquiv.refl K (A.piece α))).trans (TensorProduct.lid K (A.piece α)))⟩

/-- Value. The tensor product with an algebra placed in degree `1` is placed in degree `1`. -/
theorem piece_tensor_concentrated_of_ne (A : PiAlgebra π K) (R : Type*) [Ring R] [Algebra K R]
    [Module.Finite K R] [Module.Projective K R] {α : π} (h : α ≠ 1) :
    (A.tensor (PiAlgebra.concentrated π K R)).piece α = ⊥ :=
  piece_tensor_eq_bot_right A _ (iSup_neg h)

end Examples

section Link

variable {π : Type*} [Group π] {K : Type*} [CommRing K]

/-- Link. The underlying algebra of the tensor product is the subalgebra
`GroupGrading.carrier` of the tensor product of the algebras on which the tensor product of
crossed group algebras is built. -/
theorem tensorSubalgebra_eq_carrier (A B : PiAlgebra π K) :
    PiAlgebra.tensorSubalgebra A B =
      GroupGrading.carrier (GroupGrading.tensorPiece A.piece B.piece) :=
  Subalgebra.toSubmodule_injective
    (GroupGradedAgreement.carrier_tensorPiece (PiAlgebraSanity.isGroupGradedAlgebra_piece A)
      (PiAlgebraSanity.isGroupGradedAlgebra_piece B)).symm

/-- Link. The pieces of the tensor product are the submodules `GroupGrading.tensorPiece` of the
tensor product of the algebras. -/
theorem map_tensorVal_piece (A B : PiAlgebra π K) (α : π) :
    ((A.tensor B).piece α).map (PiAlgebra.tensorVal A B).toLinearMap =
      GroupGrading.tensorPiece A.piece B.piece α := by
  refine (Submodule.map_comap_eq _ _).trans (inf_of_le_right ?_)
  exact (le_iSup (PiAlgebra.tensorPiece A B) α).trans
    (PiAlgebra.range_val_tensorSubalgebra A B).ge

end Link

end PiAlgebraTensorSanity
