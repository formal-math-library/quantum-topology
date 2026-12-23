import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Relation

/-!
# The values allowed by a linking matrix

For a symmetric matrix on the components of a presenting link and of further tubes, the values
`(mᵢ, (T m)ᵢ)` on the tubes of the vectors `m` with `T m` zero on the presenting link form an
isotropic subspace. Against the meridian and the longitude plane its Maslov index is the signature
of the whole matrix minus that of the presenting block.

## Main definitions

* `Canon.linkingRelation`: the values.

## Main results

* `Canon.eq_linkingRelation_of_le`: a Lagrangian inside is all of it;
* `Canon.maslovIndex_linkingRelation`: the index is a difference of signatures.
-/

noncomputable section

open Matrix LinearMap QuadraticMap

namespace Canon

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The values on the tubes `ι` of the vectors that the matrix carries to vectors vanishing on
`κ`. -/
def linkingRelation (T : Matrix (κ ⊕ ι) (κ ⊕ ι) ℤ) : Submodule ℝ ((ι → ℝ) × (ι → ℝ)) :=
  (IntegralForm.polarSubspace T (Finset.univ.map Function.Embedding.inl)).map
    ((funLeft ℝ ℝ Sum.inr).prod ((funLeft ℝ ℝ Sum.inr).comp
      (Matrix.mulVecLin (T.map (Int.cast : ℤ → ℝ)))))

omit [DecidableEq κ] [DecidableEq ι] in
theorem mem_linkingRelation {T : Matrix (κ ⊕ ι) (κ ⊕ ι) ℤ} {v : (ι → ℝ) × (ι → ℝ)} :
    v ∈ linkingRelation T ↔ ∃ x : κ ⊕ ι → ℝ,
      (∀ a, (T.map (Int.cast : ℤ → ℝ) *ᵥ x) (.inl a) = 0) ∧ (fun i => x (.inr i)) = v.1 ∧
        (fun i => (T.map (Int.cast : ℤ → ℝ) *ᵥ x) (.inr i)) = v.2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun a => hx _ (by simp), rfl, rfl⟩
  · rintro ⟨x, hx, h₁, h₂⟩
    refine ⟨x, fun j hj => ?_, Prod.ext h₁ h₂⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
    exact hx a

omit [DecidableEq κ] [DecidableEq ι] in
/-- A vector vanishing on `κ` pairs with any other through `ι` alone. -/
theorem dotProduct_inr {y : κ ⊕ ι → ℝ} (hy : ∀ a, y (.inl a) = 0) (x : κ ⊕ ι → ℝ) :
    (fun i => x (.inr i)) ⬝ᵥ (fun i => y (.inr i)) = x ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_sum_type, hy]

omit [DecidableEq κ] [DecidableEq ι] in
/-- The values allowed by a symmetric matrix form an isotropic subspace. -/
theorem tubesForm_eq_zero_of_mem_linkingRelation {T : Matrix (κ ⊕ ι) (κ ⊕ ι) ℤ} (hT : T.IsSymm)
    {v w : (ι → ℝ) × (ι → ℝ)} (hv : v ∈ linkingRelation T) (hw : w ∈ linkingRelation T) :
    tubesForm ι v w = 0 := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := mem_linkingRelation.1 hv
  obtain ⟨y, hy, hy₁, hy₂⟩ := mem_linkingRelation.1 hw
  have hs : (T.map (Int.cast : ℤ → ℝ))ᵀ = T.map (Int.cast : ℤ → ℝ) := by
    rw [← Matrix.transpose_map, hT.eq]
  rw [tubesForm_apply, ← hx₁, ← hx₂, ← hy₁, ← hy₂, dotProduct_inr hy,
    dotProduct_comm (fun i => (T.map (Int.cast : ℤ → ℝ) *ᵥ x) (.inr i)), dotProduct_inr hx,
    dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm, sub_self]

omit [DecidableEq κ] [DecidableEq ι] in
/-- A Lagrangian among the values allowed by a symmetric matrix is all of them. -/
theorem eq_linkingRelation_of_le {T : Matrix (κ ⊕ ι) (κ ⊕ ι) ℤ} (hT : T.IsSymm)
    {R : Submodule ℝ ((ι → ℝ) × (ι → ℝ))} (hR : IsLagrangian (tubesForm ι) R)
    (hle : R ≤ linkingRelation T) : R = linkingRelation T := by
  refine le_antisymm hle fun v hv => ?_
  rw [← hR]
  exact fun w hw => tubesForm_eq_zero_of_mem_linkingRelation hT (hle hw) hv

/-- Against the meridian plane and the longitude plane the values allowed by a symmetric matrix
have as index the signature of the matrix minus that of its block on `κ`. -/
theorem maslovIndex_linkingRelation {T : Matrix (κ ⊕ ι) (κ ⊕ ι) ℤ} (hT : T.IsSymm) :
    maslovIndex (tubesForm ι) (ker (fst ℝ (ι → ℝ) (ι → ℝ))) (ker (snd ℝ (ι → ℝ) (ι → ℝ)))
        (linkingRelation T) =
      IntegralForm.signature T - IntegralForm.signature T.toBlocks₁₁ := by
  classical
  set s : Finset (κ ⊕ ι) := Finset.univ.map Function.Embedding.inl with hs
  set B := T.map (Int.cast : ℤ → ℝ) with hB
  let e : κ ≃ s := Equiv.ofBijective (fun a => ⟨.inl a, by simp [hs]⟩)
    ⟨fun a b h => Sum.inl_injective (congrArg Subtype.val h), fun ⟨j, hj⟩ => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
      exact ⟨a, rfl⟩⟩
  have hblock : IntegralForm.signature (T.submatrix (fun i : s => i.1) fun i => i.1) =
      IntegralForm.signature T.toBlocks₁₁ := by
    rw [← IntegralForm.signature_submatrix_equiv e]
    rfl
  let g : IntegralForm.polarSubspace T s →ₗ[ℝ]
      maslovSpace (ker (fst ℝ (ι → ℝ) (ι → ℝ))) (ker (snd ℝ (ι → ℝ) (ι → ℝ)))
        (linkingRelation T) :=
    { toFun := fun x => ⟨((0, fun i => (B *ᵥ x.1) (.inr i)), (fun i => x.1 (.inr i), 0)),
        ⟨rfl, rfl⟩, ⟨x.1, x.2, Prod.ext (zero_add _).symm (add_zero _).symm⟩⟩
      map_add' := fun x y => Subtype.ext (by ext <;> simp [mulVec_add])
      map_smul' := fun c x => Subtype.ext (by ext <;> simp [mulVec_smul]) }
  have hg : Function.Surjective g := by
    rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    obtain ⟨x, hx, h⟩ := hab
    refine ⟨⟨x, hx⟩, Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))⟩
    · exact (show a.1 = 0 from ha).symm
    · refine (congrArg Prod.snd h).trans ?_
      show a.2 + b.2 = a.2
      rw [show b.2 = 0 from hb, add_zero]
    · refine (congrArg Prod.fst h).trans ?_
      show a.1 + b.1 = b.1
      rw [show a.1 = 0 from ha, zero_add]
    · exact (show b.2 = 0 from hb).symm
  have hform : (maslovForm (tubesForm ι) (ker (fst ℝ (ι → ℝ) (ι → ℝ)))
      (ker (snd ℝ (ι → ℝ) (ι → ℝ))) (linkingRelation T)).comp g =
        (IntegralForm.realForm T).restrict (IntegralForm.polarSubspace T s) :=
    QuadraticMap.ext fun x => by
      show tubesForm ι (g x).1.2 (g x).1.1 = IntegralForm.realForm T x.1
      rw [IntegralForm.realForm_eq_dotProduct, ← dotProduct_inr
        (fun a => x.2 (.inl a) (by simp [hs])) x.1, tubesForm_apply]
      simp [g]
      rfl
  rw [IntegralForm.signature_eq_add_polar hT s, hblock, ← hform,
    QuadraticForm.sigPos_comp_of_surjective _ _ hg,
    QuadraticForm.sigNeg_comp_of_surjective _ _ hg, maslovIndex]
  ring

end Canon

end
