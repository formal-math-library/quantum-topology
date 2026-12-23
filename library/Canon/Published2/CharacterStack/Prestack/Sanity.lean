/-
Tests for the quotient prestack of group homomorphisms under conjugation.
-/
import Canon.CharacterStack.Basic.Sanity
import Canon.Published2.CharacterStack.Prestack

/-!
# Tests for the quotient prestack of the space of homomorphisms

The prestack is fibred in groupoids over the affine schemes. For the infinite cyclic group `Γ` two
points are isomorphic exactly if they are conjugate elements of `G`, and for the trivial group every
point has the automorphism group `G`. The morphisms are those between the points of the quotient
stack that have trivial torsors.
-/

namespace Published2.CharacterStack.PrestackSanity

open CategoryTheory AffineGroup

universe u w

section Ring

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (Γ : Type w) [Group Γ]

variable {k H Γ} in
/-- The point of the prestack over `R` given by a homomorphism from `Γ` to `G(R)`. -/
def point {R : CommAlgCat.{u} k} (ρ : Γ →* Points k H R) : (quotientPrestack k H Γ).obj :=
  ⟨R, ρ⟩

/-- Property. A morphism over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_p {x y : (quotientPrestack k H Γ).obj} (φ : x ⟶ y)
    (h : IsIso ((quotientPrestack k H Γ).p.map φ)) : IsIso φ := by
  obtain ⟨⟨f, g⟩, hφ⟩ := φ
  change IsIso f at h
  have h1 : ∀ a : Points k H x.1, Points.map (inv f).hom (Points.map f.hom a) = a := fun a => by
    rw [← Points.map_comp, ← CommAlgCat.hom_comp, IsIso.hom_inv_id]
    exact Points.map_id a
  have h2 : ∀ a : Points k H y.1, Points.map f.hom (Points.map (inv f).hom a) = a := fun a => by
    rw [← Points.map_comp, ← CommAlgCat.hom_comp, IsIso.inv_hom_id]
    exact Points.map_id a
  refine ⟨⟨⟨(inv f, Points.map (inv f).hom g⁻¹), fun γ => ?_⟩, Subtype.ext (Prod.ext ?_ ?_),
    Subtype.ext (Prod.ext ?_ ?_)⟩⟩
  · rw [← hφ γ, ← h1 (x.2 γ)]
    simp [h1, mul_assoc]
  · exact IsIso.hom_inv_id f
  · show Points.map (inv f).hom g⁻¹ * Points.map (inv f).hom g = 1
    simp
  · exact IsIso.inv_hom_id f
  · show g * Points.map f.hom (Points.map (inv f).hom g⁻¹) = 1
    simp [h2]

/-- Property. Each point can be pushed forward along each algebra map. -/
theorem exists_hom (x : (quotientPrestack k H Γ).obj) {S : CommAlgCat.{u} k}
    (f : (quotientPrestack k H Γ).p.obj x ⟶ S) :
    ∃ (y : (quotientPrestack k H Γ).obj) (h : (quotientPrestack k H Γ).p.obj y = S) (φ : x ⟶ y),
      (quotientPrestack k H Γ).p.map φ ≫ eqToHom h = f :=
  ⟨point ((Points.map f.hom).comp x.2), rfl, ⟨(f, 1), fun γ => by
    rw [one_mul, inv_one, mul_one]; rfl⟩, Category.comp_id f⟩

/-- An element `g` of `G(R)` gives a morphism from `ρ` to `σ` over the identity exactly if it
conjugates `ρ` to `σ`. -/
private theorem exists_hom_iff {R : CommAlgCat.{u} k} (ρ σ : Γ →* Points k H R) (g : Points k H R) :
    (∃ φ : point ρ ⟶ point σ, φ.1 = (𝟙 R, g)) ↔ ∀ γ, g * ρ γ * g⁻¹ = σ γ := by
  have key : ∀ γ, Points.map (𝟙 R : R ⟶ R).hom (ρ γ) = ρ γ := fun γ => Points.map_id _
  constructor
  · rintro ⟨⟨p, hφ⟩, rfl : p = (𝟙 R, g)⟩ γ
    exact (congrArg (fun a => g * a * g⁻¹) (key γ)).symm.trans (hφ γ)
  · exact fun h => ⟨⟨(𝟙 R, g), fun γ => (congrArg (fun a => g * a * g⁻¹) (key γ)).trans (h γ)⟩, rfl⟩

/-- Value. For the infinite cyclic group a point over `R` is an element of `G(R)`, and two points
are isomorphic over `R` exactly if they are conjugate: the prestack is `G/G`. -/
theorem exists_hom_iff_isConj (R : CommAlgCat.{u} k) (a b : Points k H R) :
    (∃ φ : point (zpowersHom _ a) ⟶ point (zpowersHom _ b),
      (quotientPrestack k H (Multiplicative ℤ)).p.map φ = 𝟙 R) ↔ IsConj a b := by
  rw [isConj_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    let g : Points k H R := φ.1.2
    have h : g * a ^ (1 : ℤ) * g⁻¹ = b ^ (1 : ℤ) :=
      (exists_hom_iff k H (Multiplicative ℤ) _ _ g).1 ⟨φ, Prod.ext hφ rfl⟩ (Multiplicative.ofAdd 1)
    exact ⟨g, by rwa [zpow_one, zpow_one] at h⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨φ, hφ⟩ := (exists_hom_iff k H (Multiplicative ℤ) (zpowersHom _ a)
      (zpowersHom _ (g * a * g⁻¹)) g).2 fun γ => by simp [conj_zpow]
    exact ⟨φ, congrArg Prod.fst hφ⟩

/-- Value. For the trivial group the automorphisms of a point over the identity of `R` are the
elements of `G(R)`. -/
theorem nonempty_equiv_of_subsingleton [Subsingleton Γ] (x : (quotientPrestack k H Γ).obj) :
    Nonempty ({φ : x ⟶ x // (quotientPrestack k H Γ).p.map φ = 𝟙 _} ≃
      Points k H ((quotientPrestack k H Γ).p.obj x)) :=
  ⟨{ toFun := fun φ => φ.1.1.2
     invFun := fun g => ⟨⟨(𝟙 _, g), fun γ => by
       rw [Subsingleton.elim γ 1, map_one, map_one, mul_one, mul_inv_cancel]⟩, rfl⟩
     left_inv := fun φ => Subtype.ext (Subtype.ext (Prod.ext φ.2.symm rfl))
     right_inv := fun _ => rfl }⟩

end Ring

/-- Link. Two homomorphisms `ρ` and `σ` from `Γ` to `G(R)` give points of the quotient stack with
the trivial torsor. The morphisms from `ρ` to `σ` in the prestack that lie over the identity of `R`
are the translations of this torsor that are morphisms between the two points. -/
theorem exists_hom_iff_isHom (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (Γ : Type w) [Group Γ] (R : CommAlgCat.{u} k) (ρ σ : Γ →* Points k H R) (g : Points k H R) :
    (∃ φ : point ρ ⟶ point σ, φ.1 = (𝟙 R, g)) ↔
      CharacterStack.HomQuotientPoint.IsHom (AlgHom.id k R)
        (CharacterStack.HomQuotientPoint.ofRep ρ) (CharacterStack.HomQuotientPoint.ofRep σ)
        (Torsor.translate g⁻¹) := by
  rw [CharacterStack.HomQuotientPoint.isHom_translate_iff, exists_hom_iff]
  refine forall_congr' fun γ => ?_
  rw [inv_inv, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq.symm, mul_assoc, eq_comm]

end Published2.CharacterStack.PrestackSanity
