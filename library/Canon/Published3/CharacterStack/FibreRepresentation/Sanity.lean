import Canon.Published3.CharacterStack.ClassifyingSheaf
import Canon.Published3.CharacterStack.FibreRepresentation
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Tests for the fibre representation

* The coaction on the fibre gives the restriction along every element of `G(R)`.
* The fibre of the sheaf associated with a representation is this representation.
* For a trivial group `Γ` the quotient is `BG`, and its sheaves are the representations of `G`.  For
  the group of integers the fibre representation does not determine the morphisms of sheaves.
-/

noncomputable section

namespace Published3.FibreRepresentationTests

open CategoryTheory AffineGroup MonoidalCategory TrivialPoints
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {Γ : Type w} [Group Γ]

/-- If the coaction takes `m` to `∑ vᵢ ⊗ hᵢ`, then the restriction of `m` along a point `g` of `G`
is `∑ g(hᵢ) • vᵢ`, where `vᵢ` is restricted along the algebra map alone. -/
theorem restriction_eq_sum (F : (representationPrestack (points k H) Γ).QCoh) (g : Points k H R)
    {ι : Type*} (s : Finset ι) (v : ι → At F (triv k H Γ k)) (h : ι → H) (m : At F (triv k H Γ k))
    (hm : ((fibreRepresentation Γ).obj F).coact m = ∑ i ∈ s, v i ⊗ₜ h i) :
    res F (arrow Γ (Algebra.ofId k R) g) m =
      ∑ i ∈ s, g.hom (h i) • res F (arrow Γ (Algebra.ofId k R) 1) (v i) := by
  have h1 : coact F m = ∑ i ∈ s, v i ⊗ₜ h i := hm
  rw [res_ofId, ComodulePoints.translate_apply, h1, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => frame_tmul F _ _

/-- The fibre of the sheaf associated with `V` is `V`. -/
theorem nonempty_iso (V : Comod.{u, u, u} k H) :
    Nonempty ((fibreRepresentation Γ).obj ((associatedSheaf Γ).obj V) ≅ V) :=
  ⟨Comod.isoOfLinearEquiv (fibreLid V)
    (ComodulePoints.coact_comp_of_translate (translate_fibreLid V _))⟩

/-- For a trivial group `Γ` the quotient is the classifying stack `BG`, and the quasi-coherent
sheaves on it are the representations of `G`. -/
theorem isEquivalence [Subsingleton Γ] : (fibreRepresentation (k := k) (H := H) Γ).IsEquivalence :=
  (classifyingSheafEquivalence Γ).isEquivalence_functor

/-- A character `χ` of `G`, on the points with values in `R`. -/
def character {χ : H} (hχ : IsGroupLikeElem k χ) (R : Type u) [CommRing R] [Algebra k R] :
    Points k H R →* R where
  toFun g := g.hom χ
  map_one' := by simp [hχ.counit_eq_one]
  map_mul' g h := by simp [Points.mul_hom, hχ.comul_eq_tmul_self]

theorem character_conj {χ : H} (hχ : IsGroupLikeElem k χ) (g h : Points k H R) :
    character hχ R (g * h * g⁻¹) = character hχ R h := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- Multiplication by the function `ρ ↦ χ(ρ(γ)) - 1`, for a character `χ` of `G`. -/
def mulCharacter {χ : H} (hχ : IsGroupLikeElem k χ) (γ : Γ)
    (F : (representationPrestack (points k H) Γ).QCoh) : F ⟶ F :=
  ⟨fun x : RepresentationPoint (points k H) Γ =>
    LinearMap.lsmul x.ring (At F x) (character hχ x.ring (x.rep γ) - 1), fun {x y} φ m => by
      have h1 : character hχ y.ring (y.rep γ) = φ.map.hom (character hχ x.ring (x.rep γ)) := by
        rw [← φ.conj γ]
        exact character_conj hχ _ _
      refine Eq.trans ?_ (res_smul F φ (character hχ x.ring (x.rep γ) - 1) m).symm
      rw [map_sub, map_one, ← h1]
      rfl⟩

/-- If `G` has a nontrivial character, the fibre at the trivial representation of the integers does
not determine the morphisms of sheaves. -/
theorem not_faithful {χ : H} (hχ : IsGroupLikeElem k χ) (h1 : χ ≠ 1) :
    ¬ (fibreRepresentation (k := k) (H := H) (Multiplicative ℤ)).Faithful := by
  intro h
  let F : (representationPrestack (points k H) (Multiplicative ℤ)).QCoh :=
    (associatedSheaf _).obj (𝟙_ _)
  have h2 : mulCharacter hχ (.ofAdd 1) F = mulCharacter hχ 1 F :=
    (fibreRepresentation (Multiplicative ℤ)).map_injective rfl
  -- the representation of the integers over `H` that takes `1` to the universal point of `G`
  let g : Points k H H := Points.of (AlgHom.id k H)
  let x : RepresentationPoint (points k H) (Multiplicative ℤ) :=
    ⟨CommAlgCat.of k H, zpowersHom (Points k H H) g⟩
  have h3 : (character hχ H (g ^ (1 : ℤ)) - 1) • ((1 : H) ⊗ₜ[k] (1 : k)) =
      (character hχ H (g ^ (0 : ℤ)) - 1) • ((1 : H) ⊗ₜ[k] (1 : k)) :=
    congrArg (fun α => α.1 x ((1 : H) ⊗ₜ[k] (1 : k))) h2
  have h4 := congrArg (TensorProduct.rid k H) h3
  rw [zpow_one, zpow_zero, map_one, sub_self, zero_smul, map_zero, TensorProduct.smul_tmul',
    TensorProduct.rid_tmul, one_smul, smul_eq_mul, mul_one] at h4
  exact h1 (sub_eq_zero.mp h4)

end Published3.FibreRepresentationTests

end
