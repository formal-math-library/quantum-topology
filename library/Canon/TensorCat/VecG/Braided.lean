/-
The braiding of graded vector spaces given by an abelian 3-cocycle.
-/
import Canon.TensorCat.VecG
import Canon.GroupCohomology.AbelianCocycle
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided category `Vec_G^(ω,c)`

For an abelian group `G`, a commutative ring `k` and an abelian 3-cocycle `(ω, c)` on `G` with
values in the units of `k`, the category `TensorCat.VecG k ω` of graded vector spaces with
associator `ω` is braided: the braiding `δ_g ⊗ δ_h ⟶ δ_h ⊗ δ_g` is the exchange of the two
factors multiplied by `c g h`.  The two hexagon axioms are the two hexagon equations of the
abelian 3-cocycle.

## Main definitions

* `groupCohomology.mulAbelianCocycles₃.toCocycle`: the 3-cocycle `ω` of `(ω, c)`.
* `TensorCat.VecG.braidedCategory ζ`: the braided structure on `VecG k ζ.toCocycle`, an
  instance.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The 3-cocycle of an abelian 3-cocycle `(ω, c)`: its first component `ω`, as an element of
the group of 3-cocycles. -/
def mulAbelianCocycles₃.toCocycle (ζ : mulAbelianCocycles₃ G A) : mulCocycles₃ G A :=
  ⟨ζ.1.1, ζ.2.1⟩

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]

section Scalars

variable {ω : mulCocycles₃ G kˣ}

theorem degPreserving_prodComm (X Y : VecG k ω) :
    Obj.DegPreserving (X ⊗ Y) (Y ⊗ X) (Equiv.prodComm X.ι Y.ι) :=
  fun _ => mul_comm _ _

/-- The exchange of the two tensor factors, multiplied on the basis vector `(i, j)` by the
scalar `c (deg i) (deg j)`. -/
def braidingIso (c : G → G → kˣ) (X Y : VecG k ω) : X ⊗ Y ≅ Y ⊗ X :=
  monoIso (Equiv.prodComm X.ι Y.ι) (degPreserving_prodComm X Y)
    (fun p : X.ι × Y.ι => c (X.deg p.1) (Y.deg p.2))

theorem braidingIso_hom (c : G → G → kˣ) (X Y : VecG k ω) :
    (braidingIso c X Y).hom = mono (Equiv.prodComm X.ι Y.ι) (degPreserving_prodComm X Y)
      (fun p : X.ι × Y.ι => (c (X.deg p.1) (Y.deg p.2) : k)) := rfl

theorem braidingIso_naturality (c : G → G → kˣ) {X₁ Y₁ X₂ Y₂ : VecG k ω} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (braidingIso c Y₁ Y₂).hom = (braidingIso c X₁ X₂).hom ≫ (g ⊗ₘ f) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨j', i'⟩
  rw [braidingIso_hom, braidingIso_hom, mat_comp_mono, mat_mono_comp]
  change mat f i i' * mat g j j' * (c (Y₁.deg i') (Y₂.deg j') : k) =
    (c (X₁.deg i) (X₂.deg j) : k) * (mat g j j' * mat f i i')
  by_cases h1 : X₁.deg i = Y₁.deg i'
  · by_cases h2 : X₂.deg j = Y₂.deg j'
    · rw [h1, h2]
      ring
    · simp [mat_eq_zero g h2]
  · simp [mat_eq_zero f h1]

theorem braidingIso_hexagon_forward {c : G → G → kˣ} (h : IsAbelianMulCocycle₃ ω.1 c)
    (X Y Z : VecG k ω) :
    (α_ X Y Z).hom ≫ (braidingIso c X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braidingIso c X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braidingIso c X Z).hom := by
  rw [braidingIso_hom c X (Y ⊗ Z), braidingIso_hom c X Y, braidingIso_hom c X Z,
    associator_hom_eq X Y Z, associator_hom_eq Y Z X, associator_hom_eq Y X Z,
    mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, y⟩, z⟩
  have h₁ := congrArg Units.val (h.2.1 (X.deg x) (Y.deg y) (Z.deg z))
  simp only [Units.val_mul] at h₁
  change (ω.1 (X.deg x) (Y.deg y) (Z.deg z) : k) *
      ((c (X.deg x) (Y.deg y * Z.deg z) : k) * (ω.1 (Y.deg y) (Z.deg z) (X.deg x) : k)) =
    (c (X.deg x) (Y.deg y) : k) *
      ((ω.1 (Y.deg y) (X.deg x) (Z.deg z) : k) * (c (X.deg x) (Z.deg z) : k))
  linear_combination h₁

theorem braidingIso_hexagon_reverse {c : G → G → kˣ} (h : IsAbelianMulCocycle₃ ω.1 c)
    (X Y Z : VecG k ω) :
    (α_ X Y Z).inv ≫ (braidingIso c (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braidingIso c Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidingIso c X Z).hom ▷ Y := by
  rw [braidingIso_hom c (X ⊗ Y) Z, braidingIso_hom c Y Z, braidingIso_hom c X Z,
    associator_inv_eq X Y Z, associator_inv_eq Z X Y, associator_inv_eq X Z Y,
    mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, y, z⟩
  have h₁ := congrArg Units.val (h.2.2 (X.deg x) (Y.deg y) (Z.deg z))
  simp only [Units.val_mul] at h₁
  change (((ω.1 (X.deg x) (Y.deg y) (Z.deg z))⁻¹ : kˣ) : k) *
      ((c (X.deg x * Y.deg y) (Z.deg z) : k) *
        (((ω.1 (Z.deg z) (X.deg x) (Y.deg y))⁻¹ : kˣ) : k)) =
    (c (Y.deg y) (Z.deg z) : k) *
      ((((ω.1 (X.deg x) (Z.deg z) (Y.deg y))⁻¹ : kˣ) : k) * (c (X.deg x) (Z.deg z) : k))
  linear_combination h₁

/-- The braided structure on `VecG k ω` with braiding scalars `c`, for a pair `(ω, c)` that is
an abelian 3-cocycle. -/
@[reducible]
def braidedOfScalars (c : G → G → kˣ) (h : IsAbelianMulCocycle₃ ω.1 c) :
    BraidedCategory (VecG k ω) where
  braiding := braidingIso c
  braiding_naturality_right X _ _ f := braidingIso_naturality c (𝟙 X) f
  braiding_naturality_left f Z := braidingIso_naturality c f (𝟙 Z)
  hexagon_forward := braidingIso_hexagon_forward h
  hexagon_reverse := braidingIso_hexagon_reverse h

end Scalars

/-- The braided category `C_{(ω,c)}` of an abelian 3-cocycle `(ω, c)` on an abelian group `G`.
Its monoidal category is `VecG k ω`, the finite-dimensional `G`-graded vector spaces with
associator `ω`; the braiding `X ⊗ Y ⟶ Y ⊗ X` sends a pair `(i, j)` of basis vectors, of degrees
`g` and `h`, to `c g h` times `(j, i)`.  For a bicharacter `β`, the pair `(1, β)` gives the
category `C_β` of Drinfeld–Gelaki–Nikshych–Ostrik, Appendix D.1, which is thereby generalised.
For a finite group and a field the underlying category is a fusion category.

Convention: graded vector spaces are taken in the matrix model `VecG`, given by homogeneous bases; the bicharacter is generalised to an abelian 3-cocycle, `G` may be infinite, and `k` may be any commutative ring.

See more: dgno-braided-fusion-i p.90
See more: dgno-braided-fusion-i p.91 -/
instance braidedCategory (ζ : mulAbelianCocycles₃ G kˣ) :
    BraidedCategory (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  braidedOfScalars ζ.1.2 ζ.2

end VecG

end TensorCat
