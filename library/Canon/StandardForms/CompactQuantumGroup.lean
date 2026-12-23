import Canon.Lemmas.StandardForms.CompactQuantumGroup.Tensor.Associator

/-!
# Compact quantum groups

Woronowicz's compact quantum groups: a unital C*-algebra with a coassociative comultiplication
into the minimal tensor square that has the two cancellation properties.  No fundamental matrix
and no separability is asked.

## Main definitions

* `StandardForms.CompactQuantumGroup.mapLeft φ C`: the `*`-homomorphism `φ ⊗ id`.
* `StandardForms.CompactQuantumGroup.assoc A B C`: the isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)`.
* `StandardForms.CompactQuantumGroup.IsCompactQuantumGroup Δ`: the conditions.
-/

noncomputable section

open scoped TensorProduct
open CStarMinTensor

universe u

namespace StandardForms.CompactQuantumGroup

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The `*`-homomorphism `φ ⊗ id` of minimal tensor products. -/
def mapLeft (φ : A →⋆ₐ[ℂ] B) (C : Type u) [CStarAlgebra C] :
    CStarMinTensor A C →⋆ₐ[ℂ] CStarMinTensor B C :=
  (swap C B).comp ((mapRight C φ).comp (swap A C))

/-- The value `(φ ⊗ id) (a ⊗ c) = φ a ⊗ c`. -/
theorem mapLeft_tmul (φ : A →⋆ₐ[ℂ] B) {C : Type u} [CStarAlgebra C] (a : A) (c : C) :
    mapLeft φ C (tmul a c) = tmul (φ a) c := by
  rw [mapLeft, StarAlgHom.comp_apply, StarAlgHom.comp_apply, swap_tmul, mapRight_tmul, swap_tmul]

/-- `*`-homomorphisms out of a minimal tensor product that agree on elementary tensors are
equal. -/
theorem starAlgHom_ext_tmul {D : Type u} [CStarAlgebra D] {φ ψ : CStarMinTensor A B →⋆ₐ[ℂ] D}
    (h : ∀ a b, φ (tmul a b) = ψ (tmul a b)) : φ = ψ := by
  refine (CStarSeminorm.spatial A B).hom_ext fun x => ?_
  change φ (ofAlgTensor A B x) = ψ (ofAlgTensor A B x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add y z hy hz => simp only [map_add, hy, hz]

variable (A B) (C : Type u) [CStarAlgebra C]

/-- The map `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`. -/
def assocHom : CStarMinTensor (CStarMinTensor A B) C →⋆ₐ[ℂ]
    CStarMinTensor A (CStarMinTensor B C) :=
  (CStarSeminorm.spatial (CStarMinTensor A B) C).extend (algAssoc A B C) norm_algAssoc_le

/-- The map `a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c`. -/
def assocInvHom : CStarMinTensor A (CStarMinTensor B C) →⋆ₐ[ℂ]
    CStarMinTensor (CStarMinTensor A B) C :=
  (mapLeft (swap B A) C).comp <| (swap C (CStarMinTensor B A)).comp <|
    (assocHom C B A).comp <| (mapLeft (swap B C) A).comp (swap A (CStarMinTensor B C))

variable {A B C}

/-- The value of `assocHom` on an elementary tensor. -/
theorem assocHom_tmul (a : A) (b : B) (c : C) :
    assocHom A B C (tmul (tmul a b) c) = tmul a (tmul b c) :=
  ((CStarSeminorm.spatial (CStarMinTensor A B) C).extend_toCompletion _ norm_algAssoc_le
    (tmul a b ⊗ₜ c)).trans (algAssoc_tmul a b c)

/-- The value of `assocInvHom` on an elementary tensor. -/
theorem assocInvHom_tmul (a : A) (b : B) (c : C) :
    assocInvHom A B C (tmul a (tmul b c)) = tmul (tmul a b) c := by
  simp only [assocInvHom, StarAlgHom.comp_apply, swap_tmul, mapLeft_tmul, assocHom_tmul]

variable (A B C)

/-- The isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)` of minimal tensor products,
`(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`. -/
def assoc : CStarMinTensor (CStarMinTensor A B) C ≃⋆ₐ[ℂ]
    CStarMinTensor A (CStarMinTensor B C) :=
  .ofStarAlgHom (assocHom A B C) (assocInvHom A B C)
    (by
      refine starAlgHom_ext_tmul fun d c => ?_
      have h : ((assocInvHom A B C).comp (assocHom A B C)).comp (inl (CStarMinTensor A B) C) =
          inl (CStarMinTensor A B) C := starAlgHom_ext_tmul fun a b => by
        simp [inl_apply, assocHom_tmul, assocInvHom_tmul]
      have hd := DFunLike.congr_fun h d
      simp only [StarAlgHom.comp_apply] at hd
      have hc : (assocInvHom A B C) (assocHom A B C (inr (CStarMinTensor A B) C c)) =
          inr (CStarMinTensor A B) C c := by
        rw [inr_apply, ← tmul_one_one (A := A) (B := B), assocHom_tmul, assocInvHom_tmul]
      simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, ← inl_mul_inr, map_mul, hd, hc])
    (by
      refine starAlgHom_ext_tmul fun a e => ?_
      have h : ((assocHom A B C).comp (assocInvHom A B C)).comp (inr A (CStarMinTensor B C)) =
          inr A (CStarMinTensor B C) := starAlgHom_ext_tmul fun b c => by
        simp [inr_apply, assocHom_tmul, assocInvHom_tmul]
      have he := DFunLike.congr_fun h e
      simp only [StarAlgHom.comp_apply] at he
      have ha : (assocHom A B C) (assocInvHom A B C (inl A (CStarMinTensor B C) a)) =
          inl A (CStarMinTensor B C) a := by
        rw [inl_apply, ← tmul_one_one (A := B) (B := C), assocInvHom_tmul, assocHom_tmul]
      simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, ← inl_mul_inr, map_mul, ha, he])

variable {A B C}

/-- The value of the associativity isomorphism on an elementary tensor. -/
theorem assoc_tmul (a : A) (b : B) (c : C) :
    assoc A B C (tmul (tmul a b) c) = tmul a (tmul b c) := assocHom_tmul a b c

/-- `(A, Δ)` is a compact quantum group: `A` is not zero, `Δ` is coassociative,
`(id ⊗ Δ) Δ = (Δ ⊗ id) Δ` as maps into `A ⊗ A ⊗ A`, and the linear spans of the `Δ a (b ⊗ 1)` and
of the `Δ a (1 ⊗ b)` are dense in `A ⊗ A`.

See more: bdv-ergodic-coactions-with p.5
Convention: A ⊗ A ⊗ A is read as A ⊗ (A ⊗ A), (A ⊗ A) ⊗ A being identified with it by the associativity isomorphism; A is not zero, which the source's definition leaves unsaid; the zero algebra has no state, so a Haar state needs it. -/
structure IsCompactQuantumGroup (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : Prop where
  /-- The algebra is not zero. -/
  nontrivial : Nontrivial A
  /-- The comultiplication is coassociative. -/
  coassoc : ∀ a, assoc A A A (mapLeft Δ A (Δ a)) = mapRight A Δ (Δ a)
  /-- The span of the `Δ a (b ⊗ 1)` is dense. -/
  dense_left : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * tmul p.2 1) :
    Set (CStarMinTensor A A))
  /-- The span of the `Δ a (1 ⊗ b)` is dense. -/
  dense_right : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * tmul 1 p.2) :
    Set (CStarMinTensor A A))

end StandardForms.CompactQuantumGroup

end
