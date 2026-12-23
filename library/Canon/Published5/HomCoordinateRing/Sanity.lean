/-
Tests for the ring of functions on a representation variety.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Canon.CharacterStack.Points.Sanity
import Canon.Lemmas.Published5.HomCoordinateRing
import Canon.Published5.HomCoordinateRing
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for the ring of functions on a representation variety

* the points of the representation variety with values in an algebra `R` are the homomorphisms from
  `Γ` to the points of the group scheme with values in `R` (`existsUnique_algHom`), naturally in `R`
  (`corepresentableBy`);
* the coordinates at the unit and at a product are given by the group scheme (`coordinate_one`,
  `coordinate_mul`);
* for the free group on a set `ι` the representation variety is the power `G ^ ι`
  (`existsUnique_algHom_freeGroup`); on two generators, where the free group is the fundamental
  group of a torus without a disk, its ring of functions is `H ⊗ H` (`bijective_freeGroup`);
* for a commutative group `Γ` and the multiplicative group, the ring of functions is the group
  algebra of `Γ` (`bijective_groupAlgebraMap`); for the group with two elements over the field with
  two elements it has a nilpotent element (`not_isReduced`), so it is not a ring of functions on the
  set of homomorphisms to the points over a field.
-/

namespace Published5.HomCoordinateRing

noncomputable section

open AffineGroup CategoryTheory TensorProduct

universe u

section

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]

/-- For every homomorphism `ρ` from `Γ` to the points of the group scheme in `R` there is exactly
one algebra map from the ring of functions to `R` that sends every coordinate to its value at `ρ`.
-/
theorem existsUnique_algHom (ρ : Γ →* Points k H R) :
    ∃! f : HomCoordinateRing k H Γ →ₐ[k] R, ∀ γ h, f (coordinate γ h) = (ρ γ).hom h :=
  ⟨eval ρ, eval_coordinate ρ, fun _ hf => algHom_ext fun γ => Points.ext fun h =>
    (hf γ h).trans (eval_coordinate ρ γ h).symm⟩

/-- The coordinates at the unit of `Γ` are the values at the unit of the group scheme. -/
theorem coordinate_one (h : H) : coordinate (1 : Γ) h =
    algebraMap k (HomCoordinateRing k H Γ) (Coalgebra.counit (R := k) h) :=
  congrArg (fun g => Points.hom g h) (map_one (universal (k := k) (H := H) (Γ := Γ)))

/-- The coordinates at a product in `Γ` are those of the product in the group scheme: if the
comultiplication sends `h` to the sum of the `hᵢ ⊗ hᵢ'`, then the value of `h` at `ρ (γ * δ)` is the
sum of the products of the values of `hᵢ` at `ρ γ` and of `hᵢ'` at `ρ δ`. -/
theorem coordinate_mul (γ δ : Γ) (h : H) (s : Finset (H × H))
    (hs : Coalgebra.comul (R := k) h = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    (coordinate (γ * δ) h : HomCoordinateRing k H Γ) =
      ∑ i ∈ s, coordinate γ i.1 * coordinate δ i.2 := by
  have h₁ : coordinate (γ * δ) h = Algebra.TensorProduct.lmul' k (S := HomCoordinateRing k H Γ)
      (Algebra.TensorProduct.map (universal γ).hom (universal δ).hom
        (Coalgebra.comul (R := k) h)) :=
    congrArg (fun g => Points.hom g h) (map_mul (universal (k := k) (H := H)) γ δ)
  rw [h₁, hs]
  simp

variable (k H Γ) in
/-- The ring of functions corepresents the functor of the homomorphisms from `Γ` to the points of
the group scheme. -/
def corepresentableBy :
    (AlgebraicGeometry.Space.representations (k := .of k) Γ (points k H)).CorepresentableBy
      (CommAlgCat.of k (HomCoordinateRing k H Γ)) where
  homEquiv :=
    { toFun := fun f => (Points.map f.hom).comp universal
      invFun := fun ρ => CommAlgCat.ofHom (eval ρ)
      left_inv := fun _ => CommAlgCat.hom_ext (algHom_ext fun γ => map_eval_universal _ γ)
      right_inv := fun ρ => MonoidHom.ext fun γ => map_eval_universal ρ γ }
  homEquiv_comp _ _ := rfl

/-- The homomorphisms from the free group on a set `ι` to the group scheme `G` are the families of
points of `G` indexed by `ι`: the representation variety is the power `G ^ ι`.  The fundamental
group of a surface of genus `g` without `n > 0` points is free on `2 * g + n - 1` generators. -/
theorem existsUnique_algHom_freeGroup {ι : Type u} (g : ι → Points k H R) :
    ∃! f : HomCoordinateRing k H (FreeGroup ι) →ₐ[k] R,
      ∀ i h, f (coordinate (FreeGroup.of i) h) = (g i).hom h := by
  refine ⟨eval (FreeGroup.lift g), fun i h => ?_, fun f hf => algHom_ext fun γ => ?_⟩
  · rw [eval_coordinate, FreeGroup.lift_apply_of]
  · have h : (Points.map f).comp universal = FreeGroup.lift g := FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]
      exact Points.ext (hf i)
    rw [map_eval_universal, ← h]
    rfl

variable (k H) in
/-- The functions on `G × G` as functions on the homomorphisms from the free group on two
generators: the two factors are the coordinates at the two generators. -/
def freeGroupMap : H ⊗[k] H →ₐ[k] HomCoordinateRing k H (FreeGroup (ULift.{u} Bool)) :=
  Algebra.TensorProduct.lift (universal (FreeGroup.of ⟨false⟩)).hom
    (universal (FreeGroup.of ⟨true⟩)).hom fun _ _ => Commute.all _ _

/-- The representation variety of the free group on two generators, which is the fundamental group
of the torus without a disk, is `G × G`. -/
theorem bijective_freeGroup : Function.Bijective (freeGroupMap k H) := by
  let ρ : FreeGroup (ULift.{u} Bool) →* Points k H (H ⊗[k] H) := FreeGroup.lift fun i =>
    if i.down then Points.of Algebra.TensorProduct.includeRight
      else Points.of Algebra.TensorProduct.includeLeft
  have h₁ : (eval ρ).comp (freeGroupMap k H) = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun h => ?_) (AlgHom.ext fun h => ?_) <;>
    simp [freeGroupMap, ρ]
  have h₂ : (freeGroupMap k H).comp (eval ρ) = AlgHom.id k _ := by
    refine algHom_ext fun γ => ?_
    have : (Points.map ((freeGroupMap k H).comp (eval ρ))).comp universal =
        (Points.map (AlgHom.id k _)).comp (universal (k := k) (H := H)) := by
      refine FreeGroup.ext_hom _ _ fun i => Points.ext fun h => ?_
      change freeGroupMap k H (eval ρ (coordinate (FreeGroup.of i) h)) =
        coordinate (FreeGroup.of i) h
      rcases i with ⟨_ | _⟩ <;> simp [freeGroupMap, ρ]
    exact DFunLike.congr_fun this γ
  exact ⟨Function.LeftInverse.injective (g := eval ρ) (AlgHom.congr_fun h₁),
    Function.RightInverse.surjective (g := eval ρ) (AlgHom.congr_fun h₂)⟩

end

section

open MonoidAlgebra

variable (k : Type u) [CommRing k] (Γ : Type u) [CommGroup Γ]

/-- The map from the group algebra of a commutative group `Γ` to the functions on the homomorphisms
from `Γ` to the multiplicative group: an element `γ` goes to the function `ρ ↦ ρ γ`. -/
def groupAlgebraMap :
    MonoidAlgebra k Γ →ₐ[k] HomCoordinateRing k (MonoidAlgebra k (Multiplicative ℤ)) Γ :=
  MonoidAlgebra.lift k _ Γ ((Units.coeHom _).comp
    (Points.unitsEquiv.toMonoidHom.comp universal))

theorem groupAlgebraMap_single (γ : Γ) : groupAlgebraMap k Γ (single γ 1) =
    coordinate γ (single (Multiplicative.ofAdd 1) 1) := by
  rw [groupAlgebraMap, lift_single, one_smul]
  exact Points.unitsEquiv_apply (universal γ)

/-- The functions on the homomorphisms from a commutative group to the multiplicative group are its
group algebra. -/
theorem bijective_groupAlgebraMap : Function.Bijective (groupAlgebraMap k Γ) := by
  let ρ : Γ →* Points k (MonoidAlgebra k (Multiplicative ℤ)) (MonoidAlgebra k Γ) :=
    Points.unitsEquiv.symm.toMonoidHom.comp (of k Γ).toHomUnits
  have hρ : ∀ γ, (ρ γ).hom (single (Multiplicative.ofAdd 1) 1) = single γ 1 := fun γ => by
    rw [← Points.unitsEquiv_apply]
    simp [ρ]
  have h₁ : (eval ρ).comp (groupAlgebraMap k Γ) = AlgHom.id k _ := by
    refine MonoidAlgebra.algHom_ext (fun γ => ?_) (Subsingleton.elim _ _)
    change eval ρ (groupAlgebraMap k Γ (single γ 1)) = single γ 1
    rw [groupAlgebraMap_single, eval_coordinate, hρ]
  have h₂ : (groupAlgebraMap k Γ).comp (eval ρ) = AlgHom.id k _ := by
    refine algHom_ext fun γ => Points.unitsEquiv.injective (Units.ext ?_)
    rw [Points.unitsEquiv_apply, Points.unitsEquiv_apply]
    change groupAlgebraMap k Γ (eval ρ (coordinate γ _)) = coordinate γ _
    rw [eval_coordinate, hρ, groupAlgebraMap_single]
  exact ⟨Function.LeftInverse.injective (g := eval ρ) (AlgHom.congr_fun h₁),
    Function.RightInverse.surjective (g := eval ρ) (AlgHom.congr_fun h₂)⟩

/-- The homomorphisms from the group with two elements to the multiplicative group over the field
with two elements have a nilpotent function: the representation variety is not reduced, although
there is only one homomorphism with values in a field. -/
theorem not_isReduced : ¬ IsReduced (HomCoordinateRing (ZMod 2)
    (MonoidAlgebra (ZMod 2) (Multiplicative ℤ)) (Multiplicative (ZMod 2))) := by
  intro h
  let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let x : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) := single γ 1 - 1
  have h2 : (2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have hγ : (single γ 1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) ^ 2 = 1 := by
    rw [single_pow, one_pow, show γ ^ 2 = 1 by decide, one_def]
  have hx : x ^ 2 = 0 := by
    linear_combination hγ + (1 - single γ 1) * h2
  have h0 := h.eq_zero (groupAlgebraMap (ZMod 2) _ x) ⟨2, by rw [← map_pow, hx, map_zero]⟩
  rw [← map_zero (groupAlgebraMap (ZMod 2) (Multiplicative (ZMod 2)))] at h0
  have h1 := congrArg (fun f => f.coeff γ) ((bijective_groupAlgebraMap _ _).1 h0)
  simp [x, γ, one_def, coeff_single] at h1

end

end

end Published5.HomCoordinateRing
