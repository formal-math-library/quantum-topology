import Canon.TensorCat.AbelianCocycleCategory
import Canon.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests for the category of an abelian 3-cocycle

* The constraints on the objects `δ_g` are the scalars `ω` and `c`, and `δ_g ⊗ δ_h ≅ δ_{g h}`.
* The self-braidings of the objects `δ_g` form a quadratic form on `G`, finite or not.
* Over a field and for a finite group the category is fusion, and `g ↦ δ_g` identifies `G` with
  the group of simple objects.
* The semion: the generator braids with itself by `i`, so the braiding is not symmetric.
-/

namespace TensorCat

namespace AbelianCocycleCategorySanity

universe w x

open CategoryTheory MonoidalCategory groupCohomology AbelianCocycleCategory

section General

variable {k : Type w} [CommRing k] {G : Type x} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The braiding of `δ_g` and `δ_h` is the scalar `c g h`. -/
theorem mat_braiding_delta (g h : G) :
    VecG.mat (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)
      (β_ (delta ζ g) (delta ζ h)).hom (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
        (ζ.1.2 g h : k) :=
  rfl

/-- The associativity constraint of `δ_g`, `δ_h`, `δ_m` is the scalar `ω g h m`. -/
theorem mat_associator_delta (g h m : G) :
    VecG.mat (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)
      (α_ (delta ζ g) (delta ζ h) (delta ζ m)).hom ((PUnit.unit, PUnit.unit), PUnit.unit)
        (PUnit.unit, PUnit.unit, PUnit.unit) = (ζ.1.1 g h m : k) :=
  rfl

/-- `δ_g` is the line of degree `g` of the graded vector spaces. -/
theorem delta_eq (g : G) :
    delta ζ g = VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g :=
  rfl

/-- The unit object is `δ_1`. -/
theorem unit_eq : (𝟙_ (AbelianCocycleCategory k ζ)) = delta ζ 1 :=
  rfl

end General

section Field

variable {k : Type w} [Field k] {G : Type x} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- `δ_g ⊗ δ_h ≅ δ_{g h}`. -/
theorem nonempty_delta_tensor (g h : G) :
    Nonempty (delta ζ g ⊗ delta ζ h ≅ delta ζ (g * h)) :=
  VecG.nonempty_single_tensor_single_iso g h

/-- For a finite group, `g ↦ δ_g` identifies the group with the group of simple objects. -/
theorem isGroupOfSimples_delta [Finite G] : IsGroupOfSimples fun g : G => delta ζ g :=
  VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ)

/-- For a finite group the category is a fusion category. -/
theorem isFusion [Finite G] : IsFusion k (AbelianCocycleCategory k ζ) :=
  inferInstanceAs (IsFusion k (VecG k (mulAbelianCocycles₃.toCocycle ζ)))

/-- The braiding of `δ_g` with itself is the scalar `c g g`. -/
theorem braiding_delta_self (g : G) :
    (β_ (delta ζ g) (delta ζ g)).hom = (ζ.1.2 g g : k) • 𝟙 _ :=
  VecG.braiding_single_self ζ g

/-- The scalars by which the objects `δ_g` braid with themselves form a quadratic form on `G`:
they are the same at `g` and at `g⁻¹`, and the form they polarise to is multiplicative. -/
theorem exists_braiding_delta_self_quadratic :
    ∃ q : G → kˣ, (∀ g, (β_ (delta ζ g) (delta ζ g)).hom = (q g : k) • 𝟙 _) ∧
      (∀ g, q g⁻¹ = q g) ∧ ∀ a b d, q (a * b * d) / (q (a * b) * q d) =
        q (a * d) / (q a * q d) * (q (b * d) / (q b * q d)) :=
  ⟨fun g => ζ.1.2 g g, braiding_delta_self ζ, ζ.2.diag_quadratic.1, ζ.2.diag_quadratic.2⟩

end Field

/-- The semion braids the generator with itself by `i`, and its double braiding is not the
identity. -/
theorem semion :
    (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom =
        Complex.I • 𝟙 _ ∧
      (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom ≫
        (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom ≠ 𝟙 _ := by
  have h := braiding_delta_self VecG.semion VecG.genTwo
  rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at h
  refine ⟨h, fun h2 => ?_⟩
  rw [h, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at h2
  have := (isGroupOfSimples_delta VecG.semion).simple_tensor
    ((isGroupOfSimples_delta VecG.semion).simple VecG.genTwo)
    ((isGroupOfSimples_delta VecG.semion).simple VecG.genTwo)
  have h3 := smul_id_injective_of_simple (delta VecG.semion VecG.genTwo ⊗
    delta VecG.semion VecG.genTwo) (h2.trans (one_smul ℂ _).symm)
  simp [VecG.imagUnit] at h3
  norm_num at h3

end AbelianCocycleCategorySanity

end TensorCat
