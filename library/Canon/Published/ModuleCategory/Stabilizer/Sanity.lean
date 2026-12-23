/-
Tests for the stabilizer of an object of a module category over twisted graded vector spaces.
-/
import Canon.Published.ModuleCategory.Stabilizer
import Canon.TensorCat.VecG.TwistedGroupAlgebra
import Mathlib

/-!
# Tests for stabilizers in module categories over `Vec_G^ω`

* Isomorphic objects have the same stabilizer, and `m ⊗ δ_g` has the conjugate stabilizer
  `g⁻¹ L g`.
* In `Vec_G^ω` itself the stabilizer of each line `δ_h` is trivial, and that of the sum of the lines
  `δ_a` over a finite subgroup `L` is `L`.
* In the module category `M(L, ψ)` of an admissible pair the stabilizer of the algebra `A(L, ψ)` is
  `L`.
-/

namespace Published.ModuleCategory

namespace StabilizerSanity

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat TensorCat.VecG

universe u v

section General

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {M : Type*} [Category* M]
  [MonoidalRightAction (VecG k ω) M]

/-- Property. Isomorphic objects have the same stabilizer. -/
theorem stabilizer_eq_of_iso {m n : M} (e : m ≅ n) : stabilizer ω m = stabilizer ω n := by
  ext g
  exact ⟨fun ⟨a⟩ => ⟨(asIso (e.hom ⊵ᵣ single k ω g)).symm ≪≫ a ≪≫ e⟩,
    fun ⟨a⟩ => ⟨asIso (e.hom ⊵ᵣ single k ω g) ≪≫ a ≪≫ e.symm⟩⟩

/-- One inclusion for the stabilizer of `m ⊗ δ_g`. -/
theorem conj_mem_stabilizer {m : M} {g h : G} (hh : h ∈ stabilizer ω m) :
    g⁻¹ * h * g ∈ stabilizer ω (m ⊙ᵣ single k ω g) := by
  obtain ⟨a⟩ := hh
  exact ⟨(αᵣ m _ _).symm ≪≫
    asIso (m ⊴ᵣ (Published.VecG.singleTensorIso (show g * (g⁻¹ * h * g) = h * g by group)).hom) ≪≫
    asIso (m ⊴ᵣ (Published.VecG.singleTensorIso (rfl : h * g = h * g)).inv) ≪≫ αᵣ m _ _ ≪≫
    asIso (a.hom ⊵ᵣ single k ω g)⟩

/-- Property. The stabilizer of `m ⊗ δ_g` is the conjugate `g⁻¹ L g` of the stabilizer `L` of
`m`. -/
theorem mem_stabilizer_action_iff {m : M} {g h : G} :
    h ∈ stabilizer ω (m ⊙ᵣ single k ω g) ↔ g * h * g⁻¹ ∈ stabilizer ω m := by
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have e : (m ⊙ᵣ single k ω g) ⊙ᵣ single k ω g⁻¹ ≅ m := (αᵣ m _ _).symm ≪≫
      asIso (m ⊴ᵣ (Published.VecG.singleTensorIso (mul_inv_cancel g)).hom) ≪≫ ρᵣ m
    rw [← stabilizer_eq_of_iso e]
    simpa using conj_mem_stabilizer (g := g⁻¹) hh
  · simpa [mul_assoc] using conj_mem_stabilizer (g := g) hh

/-- The degrees of isomorphic graded vector spaces agree. -/
theorem exists_deg_eq [Nontrivial k] {X Y : VecG k ω} (e : X ≅ Y) (i : X.ι) :
    ∃ j : Y.ι, X.deg i = Y.deg j := by
  by_contra! h
  have h1 : mat (e.hom ≫ e.inv) i i = 1 := by rw [e.hom_inv_id, mat_id, Matrix.one_apply_eq]
  rw [mat_comp_apply, Finset.sum_eq_zero fun j _ => by rw [mat_eq_zero _ (h j), zero_mul]] at h1
  exact zero_ne_one h1

/-- Example. In the module category `Vec_G^ω` the line `δ_h` has a trivial stabilizer. -/
theorem stabilizer_single [Nontrivial k] (h : G) : stabilizer ω (single k ω h) = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨a⟩
  obtain ⟨j, hj⟩ := exists_deg_eq a (PUnit.unit, PUnit.unit)
  exact mul_eq_left.1 hj

end General

section Modules

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {L : Subgroup G} [Finite L]

/-- The shift of `L` by an element of `L` preserves the degrees. -/
theorem degPreserving_shift (g : L) :
    Obj.DegPreserving (subgroupObj ω L ⊗ single k ω g) (subgroupObj ω L)
      ((Equiv.prodPUnit L).trans (Equiv.mulRight g)) :=
  fun _ => rfl

/-- Example. In the module category `Vec_G^ω` the sum of the lines `δ_a` for `a` in a finite
subgroup `L` has the stabilizer `L`. -/
theorem stabilizer_subgroupObj : stabilizer ω (subgroupObj ω L) = L := by
  ext g
  refine ⟨fun ⟨a⟩ => ?_, fun hg => ⟨monoIso _ (degPreserving_shift ⟨g, hg⟩) 1⟩⟩
  obtain ⟨(j : L), hj⟩ := exists_deg_eq a ((1 : L), PUnit.unit)
  change ((1 : L) : G) * g = j at hj
  rw [OneMemClass.coe_one, one_mul] at hj
  exact hj ▸ j.2

variable {ψ : L → L → kˣ} (hψ : IsTwistedCochain ω L ψ)

/-- The algebra `A(L, ψ)` as a left module over itself. -/
noncomputable def regularModule : TwistedModuleCat ω L ψ hψ :=
  { X := (twistedGroupAlgebra ω L ψ hψ).X, mod := ModObj.regular _ }

include hψ in
/-- Right multiplication by the basis vector of degree `g` in `L` is a map of left modules. -/
theorem isModHom_shift (g : L) :
    (α_ (subgroupObj ω L) (subgroupObj ω L) (single k ω g)).inv ≫
        twistedMul ω L ψ ▷ single k ω g ≫
          (monoIso _ (degPreserving_shift g) fun p : L × PUnit => ψ p.1 g).hom =
      subgroupObj ω L ◁ (monoIso _ (degPreserving_shift g) fun p : L × PUnit => ψ p.1 g).hom ≫
        twistedMul ω L ψ := by
  classical
  rw [Iso.inv_comp_eq]
  apply hom_ext
  rintro ⟨⟨(a : L), (b : L)⟩, ⟨⟩⟩ (d : L)
  let _ := Fintype.ofFinite L
  have h : mat (subgroupObj ω L ◁ (monoIso _ (degPreserving_shift (ω := ω) g)
      fun p : L × PUnit => ψ p.1 g).hom ≫ twistedMul ω L ψ) (a, b, PUnit.unit) d =
      if a * (b * g) = d then (ψ b g * ψ a (b * g) : k) else 0 := by
    rw [mat_comp_apply]
    refine (Fintype.sum_eq_single (α := L × L) (a, b * g) fun q hq => ?_).trans ?_
    · rw [mat_whiskerLeft, monoIso_hom, mat_mono_apply]
      by_cases h1 : a = q.1
      · rw [if_pos h1, if_neg, zero_mul]
        exact fun h2 => hq (Prod.ext h1.symm h2.symm)
      · rw [if_neg h1, zero_mul]
    · rw [mat_whiskerLeft, monoIso_hom, mat_mono_apply, mat_twistedMul, if_pos rfl]
      simp [show Equiv.prodPUnit L (b, PUnit.unit) = b from rfl]
  have h' : mat (twistedMul ω L ψ ▷ single k ω g ≫ (monoIso _ (degPreserving_shift (ω := ω) g)
      fun p : L × PUnit => ψ p.1 g).hom) ((a, b), PUnit.unit) d =
      if a * b * g = d then (ψ a b * ψ (a * b) g : k) else 0 := by
    rw [monoIso_hom, mat_comp_mono, mat_whiskerRight, mat_twistedMul, if_pos rfl]
    change (if a * b = d * g⁻¹ then (ψ a b : k) else 0) * ψ (d * g⁻¹) g = _
    by_cases h1 : a * b = d * g⁻¹
    · rw [if_pos h1, if_pos (eq_mul_inv_iff_mul_eq.1 h1), h1]
    · rw [if_neg h1, if_neg (mt eq_mul_inv_iff_mul_eq.2 h1), zero_mul]
  refine h'.trans ?_
  rw [mat_associator_hom_comp]
  erw [h]
  have h3 := congrArg Units.val (hψ a b g)
  simp only [Units.val_mul] at h3
  rw [h3, mul_assoc a b g]
  split_ifs <;> simp

/-- Example. In the module category `M(L, ψ)` of left modules over the algebra `A(L, ψ)` the
stabilizer of this algebra is `L`. -/
theorem stabilizer_regularModule : stabilizer ω (regularModule hψ) = L := by
  ext g
  refine ⟨fun ⟨a⟩ => ?_, fun hg => ?_⟩
  · obtain ⟨(j : L), hj⟩ :=
      exists_deg_eq ((CategoryTheory.Mod.forget _).mapIso a) ((1 : L), PUnit.unit)
    change ((1 : L) : G) * g = j at hj
    rw [OneMemClass.coe_one, one_mul] at hj
    exact hj ▸ j.2
  · let f : (regularModule hψ ⊙ᵣ single k ω g).X ≅ (regularModule hψ).X :=
      monoIso _ (degPreserving_shift ⟨g, hg⟩) fun p : L × PUnit => ψ p.1 ⟨g, hg⟩
    have hf : IsModHom (twistedGroupAlgebra ω L ψ hψ).X f.hom :=
      ⟨(Category.assoc _ _ _).trans (isModHom_shift hψ ⟨g, hg⟩)⟩
    exact ⟨⟨f.hom⟩, ⟨f.inv⟩, CategoryTheory.Mod.hom_ext _ _ f.hom_inv_id,
      CategoryTheory.Mod.hom_ext _ _ f.inv_hom_id⟩

end Modules

end StabilizerSanity

end Published.ModuleCategory
