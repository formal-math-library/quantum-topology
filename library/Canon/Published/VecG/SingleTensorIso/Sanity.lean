/-
Tests for the tensor product of two simple objects of the category of graded vector spaces.
-/
import Canon.Published.VecG.SingleTensorIso
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# Tests for the tensor product of two lines of `Vec_G^ω`

* The scalar of the isomorphism is `1`; every morphism `δ_g ⊗ δ_h ⟶ δ_{gh}` is a unique multiple
  of it, and `δ_g ⊗ δ_h` is isomorphic to no other line.
* Scalars multiply: `a ⊗ b` becomes `a * b`.
* The associator of three lines becomes the scalar `ω g h m`, and the unit morphisms of `δ_g`
  become the scalars `(ω 1 1 g)⁻¹` and `ω g 1 1`, as in the source.
* `δ_g` and `δ_{g⁻¹}` are inverse to each other.
-/

namespace Published.VecG.SingleTensorIsoSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The isomorphism sends the basis vector to the basis vector, with the scalar `1`. -/
theorem singleTensorIso_hom_eq {g h m : G} (e : g * h = m) :
    (singleTensorIso (k := k) (ω := ω) e).hom =
      mono (Equiv.prodPUnit PUnit) (degPreserving_single e) fun _ => 1 :=
  mono_congr (he := degPreserving_single e) (fun _ => rfl) fun _ => Units.val_one

/-- The scalar of the isomorphism is `1`. -/
theorem mat_singleTensorIso_hom {g h m : G} (e : g * h = m) :
    mat (singleTensorIso (k := k) (ω := ω) e).hom (PUnit.unit, PUnit.unit) PUnit.unit = 1 := by
  rw [singleTensorIso_hom_eq, mat_mono_apply]
  exact if_pos rfl

/-- Composing with the isomorphism does not change the scalars. -/
theorem mat_comp_singleTensorIso_hom {g h m : G} (e : g * h = m) {X : VecG k ω}
    (f : X ⟶ single k ω g ⊗ single k ω h) (i : X.ι) :
    mat (f ≫ (singleTensorIso e).hom) i PUnit.unit = mat f i (PUnit.unit, PUnit.unit) := by
  rw [singleTensorIso_hom_eq, mat_comp_mono, mul_one]
  rfl

/-- Two morphisms from a tensor product of two lines to a line are equal when their scalars are. -/
theorem hom_ext_single {g h m : G} {f f' : single k ω g ⊗ single k ω h ⟶ single k ω m}
    (e : mat f (PUnit.unit, PUnit.unit) PUnit.unit = mat f' (PUnit.unit, PUnit.unit) PUnit.unit) :
    f = f' :=
  hom_ext fun _ _ => e

/-- Every morphism from `δ_g ⊗ δ_h` to `δ_m` is exactly one multiple of the isomorphism. -/
theorem existsUnique_eq_smul_singleTensorIso {g h m : G} (e : g * h = m)
    (f : single k ω g ⊗ single k ω h ⟶ single k ω m) :
    ∃! c : k, f = c • (singleTensorIso e).hom := by
  refine ⟨mat f (PUnit.unit, PUnit.unit) PUnit.unit, hom_ext_single ?_, fun c hc => ?_⟩
  · rw [mat_smul_apply, mat_singleTensorIso_hom, mul_one]
  · rw [hc, mat_smul_apply, mat_singleTensorIso_hom, mul_one]

/-- Over a ring other than the zero ring `δ_g ⊗ δ_h` is isomorphic to `δ_m` only for
`m = g * h`. -/
theorem nonempty_iso_single_iff [Nontrivial k] (g h m : G) :
    Nonempty (single k ω g ⊗ single k ω h ≅ single k ω m) ↔ g * h = m := by
  refine ⟨fun ⟨e⟩ => ?_, fun e => ⟨singleTensorIso e⟩⟩
  obtain ⟨i, hi⟩ := exists_deg_eq_of_iso e PUnit.unit
  exact hi

/-- The tensor product of the scalars `a` on `δ_g` and `b` on `δ_h` is the scalar `a * b` on
`δ_{gh}`. -/
theorem smul_tensor_smul_comp_singleTensorIso (g h : G) (a b : k) :
    ((a • 𝟙 (single k ω g)) ⊗ₘ (b • 𝟙 (single k ω h))) ≫ (singleTensorIso rfl).hom =
      (singleTensorIso rfl).hom ≫ ((a * b) • 𝟙 (single k ω (g * h))) := by
  refine hom_ext_single ?_
  rw [mat_comp_singleTensorIso_hom, singleTensorIso_hom_eq, mat_mono_comp, mat_tensorHom]
  simp

/-- On three lines the associator is the scalar `ω g h m`. -/
theorem associator_comp_singleTensorIso (g h m : G) :
    (α_ (single k ω g) (single k ω h) (single k ω m)).hom ≫
        single k ω g ◁ (singleTensorIso (rfl : h * m = h * m)).hom ≫ (singleTensorIso rfl).hom =
      (ω.1 g h m : k) • ((singleTensorIso (rfl : g * h = g * h)).hom ▷ single k ω m ≫
        (singleTensorIso (mul_assoc g h m)).hom) := by
  refine hom_ext fun p u => ?_
  rw [mat_associator_hom_comp, mat_smul_apply]
  rfl

/-- On the line `δ_g` the left unit morphism is the scalar `(ω 1 1 g)⁻¹`. -/
theorem leftUnitor_eq_smul_singleTensorIso (g : G) :
    (λ_ (single k ω g)).hom = (((ω.1 1 1 g)⁻¹ : kˣ) : k) • (singleTensorIso (one_mul g)).hom := by
  refine hom_ext_single ?_
  rw [mat_leftUnitor_hom, mat_smul_apply, mat_singleTensorIso_hom, mul_one]
  exact if_pos rfl

/-- On the line `δ_g` the right unit morphism is the scalar `ω g 1 1`. -/
theorem rightUnitor_eq_smul_singleTensorIso (g : G) :
    (ρ_ (single k ω g)).hom = (ω.1 g 1 1 : k) • (singleTensorIso (mul_one g)).hom := by
  refine hom_ext_single ?_
  rw [mat_rightUnitor_hom, mat_smul_apply, mat_singleTensorIso_hom, mul_one]
  exact if_pos rfl

/-- The lines `δ_g` and `δ_{g⁻¹}` are inverse to each other: both tensor products are isomorphic to
the unit object. -/
theorem nonempty_iso_unit (g : G) :
    Nonempty (single k ω g ⊗ single k ω g⁻¹ ≅ 𝟙_ (VecG k ω)) ∧
      Nonempty (single k ω g⁻¹ ⊗ single k ω g ≅ 𝟙_ (VecG k ω)) :=
  ⟨⟨singleTensorIso (mul_inv_cancel g)⟩, ⟨singleTensorIso (inv_mul_cancel g)⟩⟩

end Published.VecG.SingleTensorIsoSanity
