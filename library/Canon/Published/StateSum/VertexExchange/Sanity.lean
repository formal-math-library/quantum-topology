/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links.StateSum.VertexExchange
import Canon.Published.StateSum.VertexExchange
import Canon.TensorCat.TrianglePairing.Sanity
import Canon.TensorCat.TrianglePermutation.Sanity

/-!
# Tests for the exchange of two vertices of a labelled triangle

* The index: the odd permutations of three positions are the exchanges of two of them, and the
  index is the position that the exchange keeps.
* The exchange of the first and the last entry has the canonical pairing.  The pairings of the two
  other exchanges are traces: one strand of `f` is continued by `g`, and two others are joined
  (`exchangePairing_zero_apply`, `exchangePairing_two_apply`).
* Symmetry: `⟨f, g⟩_σ = ⟨g, f⟩_σ`, where the second `f` is read with the double duals of its labels.
* In a non-degenerate category all the pairings are non-degenerate.
* In the pointed category of an abelian group, whose morphisms are scalars, with the pivotal
  structure of a character `κ`, the three pairings of `f` and `g` are the products of their scalars,
  times `1`, `κ (deg b)` and `κ (deg c)⁻¹`.
-/

namespace Published.StateSum.VertexExchangeSanity

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w v u

section Index

/-- The odd permutations of three positions are the exchanges of two of them. -/
theorem sign_eq_neg_one_iff (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign σ = -1 ↔ ∃ i : Fin 3, σ = Equiv.swap (i + 1) (i + 2) := by
  revert σ
  decide

/-- The exchange that keeps position `i` moves a triple by the transposition of the two other
positions. -/
theorem exchangeTriple_eq {X : Type*} (i : Fin 3) (x : Fin 3 → X) :
    exchangeTriple i (x 0, x 1, x 2) =
      (x (Equiv.swap (i + 1) (i + 2) 0), x (Equiv.swap (i + 1) (i + 2) 1),
        x (Equiv.swap (i + 1) (i + 2) 2)) := by
  fin_cases i <;> rfl

end Index

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (k : Type w) [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The exchange of the first and the last entry has the canonical pairing. -/
theorem exchangePairing_one {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (g : ((bᘁ : C)ᘁ : C) ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    exchangePairing k 1 a b c f g = trianglePairing f ((pivotalIso b).hom ≫ g) :=
  rfl

/-- Symmetry of the pairing of the exchange that keeps the first entry: `⟨g, f⟩ = ⟨f, g⟩`, where the
first `f` is read as an element of `V(â̂, b̂̂, ĉ̂)` through the pivotal isomorphisms. -/
theorem exchangePairing_zero_comm {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (f' : (((bᘁ : C)ᘁ : C)ᘁ : C) ⟶ ((aᘁ : C)ᘁ : C) ⊗ ((cᘁ : C)ᘁ : C))
    (h : (pivotalIso (bᘁ : C)).hom ≫ f' = f ≫ ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom))
    (g : ((cᘁ : C)ᘁ : C) ⟶ (aᘁ : C) ⊗ (bᘁ : C)) :
    exchangePairing k 0 (aᘁ : C) (cᘁ : C) (bᘁ : C) g f' = exchangePairing k 0 a b c f g := by
  rw [exchangePairing_zero_apply, exchangePairing_zero_apply, h, leftTrace_comp_comm,
    Category.assoc, leftTrace_whiskerLeft_comp, Category.assoc]
  congr 2
  let _ := leftDualPairing (aᘁ : C)
  dsimp only [Pivotal.leftPartialTrace]
  rw [← leftDualPairing_evaluation (aᘁ : C)]
  calc
    _ = ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ⊗≫
          (η_ ((aᘁ : C)ᘁ : C) (aᘁ : C) ▷ ((aᘁ : C)ᘁ : C) ⊗≫
            ((aᘁ : C)ᘁ : C) ◁ ε_ ((aᘁ : C)ᘁ : C) (aᘁ : C)) ▷ ((cᘁ : C)ᘁ : C) ⊗≫
          ((aᘁ : C)ᘁ : C) ◁ g ⊗≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) ▷ (bᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (pivotalIso c).hom ⊗≫
          ((pivotalIso a).hom ▷ ((cᘁ : C)ᘁ : C) ≫ ((aᘁ : C)ᘁ : C) ◁ g) ⊗≫
          ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) ▷ (bᘁ : C) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'', tensorHom_def']
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- Symmetry of the pairing of the exchange that keeps the last entry, in a spherical category. -/
theorem exchangePairing_two_comm [IsSpherical C] {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (f' : (((bᘁ : C)ᘁ : C)ᘁ : C) ⟶ ((aᘁ : C)ᘁ : C) ⊗ ((cᘁ : C)ᘁ : C))
    (h : (pivotalIso (bᘁ : C)).hom ≫ f' = f ≫ ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom))
    (g : ((aᘁ : C)ᘁ : C) ⟶ (bᘁ : C) ⊗ (cᘁ : C)) :
    exchangePairing k 2 (bᘁ : C) (aᘁ : C) (cᘁ : C) g f' = exchangePairing k 2 a b c f g := by
  rw [exchangePairing_two_apply, exchangePairing_two_apply, h,
    IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
    rightTrace_comp_comm, Category.assoc, rightTrace_whiskerRight_comp, Category.assoc]
  congr 2
  dsimp only [Pivotal.rightPartialTrace]
  rw [leftDualPairing_evaluation]
  calc
    _ = ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ⊗≫
          ((aᘁ : C)ᘁ : C) ◁ (((cᘁ : C)ᘁ : C) ◁ η_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ⊗≫
            ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ▷ ((cᘁ : C)ᘁ : C)) ⊗≫ g ▷ ((cᘁ : C)ᘁ : C) ⊗≫
          (bᘁ : C) ◁ ((pivotalIso (cᘁ : C)).hom ▷ ((cᘁ : C)ᘁ : C) ≫
            ε_ ((cᘁ : C)ᘁ : C) (((cᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (pivotalIso a).hom ▷ c ⊗≫
          (((aᘁ : C)ᘁ : C) ◁ (pivotalIso c).hom ≫ g ▷ ((cᘁ : C)ᘁ : C)) ⊗≫
          (bᘁ : C) ◁ ((pivotalIso (cᘁ : C)).hom ▷ ((cᘁ : C)ᘁ : C) ≫
            ε_ ((cᘁ : C)ᘁ : C) (((cᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation'', tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ ((pivotalIso a).hom ≫ g) ▷ c ⊗≫
          (bᘁ : C) ◁ ((cᘁ : C) ◁ (pivotalIso c).hom ≫
            (pivotalIso (cᘁ : C)).hom ▷ ((cᘁ : C)ᘁ : C) ≫
              ε_ ((cᘁ : C)ᘁ : C) (((cᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whiskerLeft_pivotalIso_comp_evaluation]
      monoidal

/-- In a non-degenerate category an element of `V(a, b, c)` whose pairings vanish is zero. -/
theorem eq_zero_left (hC : IsNonDegenerate C) (i : Fin 3) {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (h : ∀ g, exchangePairing k i a b c f g = 0) : f = 0 := by
  refine TrianglePairingSanity.eq_zero_left hC f fun g => ?_
  have key : ∀ {x y z : C} (e : ((yᘁ : C) ⟶ x ⊗ z) ≃ₗ[k] (((bᘁ : C)ᘁ : C) ⟶ (cᘁ : C) ⊗ (aᘁ : C))),
      (∀ g, canonicalPairing k a b c f (e g) = 0) → trianglePairing f g = 0 := by
    intro x y z e he
    have h1 := he (e.symm ((pivotalIso b).inv ≫ g))
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : trianglePairing f ((pivotalIso b).hom ≫ (pivotalIso b).inv ≫ g) = 0 := h1
    rwa [Iso.hom_inv_id_assoc] at h2
  match i, h with
  | 0, h => exact key (triangleTheta k 1 (aᘁ : C) (cᘁ : C) (bᘁ : C)) h
  | 1, h => exact key (LinearEquiv.refl k _) h
  | 2, h => exact key (triangleTheta k 2 (bᘁ : C) (aᘁ : C) (cᘁ : C)) h

/-- In a non-degenerate category an element of `V(σ(â, b̂, ĉ))` whose pairings vanish is zero. -/
theorem eq_zero_right (hC : IsNonDegenerate C) (i : Fin 3) {a b c : C}
    (g : (((exchangeTriple i ((aᘁ : C), (bᘁ : C), (cᘁ : C))).2.1ᘁ : C) ⟶
        (exchangeTriple i ((aᘁ : C), (bᘁ : C), (cᘁ : C))).1 ⊗
          (exchangeTriple i ((aᘁ : C), (bᘁ : C), (cᘁ : C))).2.2))
    (h : ∀ f, exchangePairing k i a b c f g = 0) : g = 0 := by
  have key : ∀ {x y z : C}
      (e : ((yᘁ : C) ⟶ x ⊗ z) ≃ₗ[k] (((bᘁ : C)ᘁ : C) ⟶ (cᘁ : C) ⊗ (aᘁ : C)))
      (g : (yᘁ : C) ⟶ x ⊗ z), (∀ f, canonicalPairing k a b c f (e g) = 0) → g = 0 := by
    intro x y z e g he
    have h1 := TrianglePairingSanity.eq_zero_right hC ((pivotalIso b).hom ≫ e g) he
    have h2 : e g = 0 := by rw [← Iso.inv_hom_id_assoc (pivotalIso b) (e g), h1, Limits.comp_zero]
    simpa using h2
  match i, g, h with
  | 0, g, h => exact key (triangleTheta k 1 (aᘁ : C) (cᘁ : C) (bᘁ : C)) g h
  | 1, g, h => exact key (LinearEquiv.refl k _) g h
  | 2, g, h => exact key (triangleTheta k 2 (bᘁ : C) (aᘁ : C) (cᘁ : C)) g h

end Pairing

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- Value of the pairing for the exchange of the first and the last entry. -/
theorem scalar_exchangePairing_one {x y z : Pointed c} (f : (yᘁ : Pointed c) ⟶ x ⊗ z)
    (g : ((yᘁ : Pointed c)ᘁ : Pointed c) ⟶ (zᘁ : Pointed c) ⊗ (xᘁ : Pointed c)) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    Pointed.scalar (exchangePairing k 1 x y z f g) =
      κ y.deg * (Pointed.scalar f * Pointed.scalar g) := by
  intro _
  have h := TrianglePairingSanity.scalar_pointed c κ hκ f ((pivotalIso y).hom ≫ g)
  rw [Pointed.scalar_comp, Pointed.scalar_pivotalIso_hom] at h
  refine h.trans ?_
  ring

/-- Value of the pairing for the exchange that keeps the first entry. -/
theorem scalar_exchangePairing_zero {x y z : Pointed c} (f : (yᘁ : Pointed c) ⟶ x ⊗ z)
    (g : ((zᘁ : Pointed c)ᘁ : Pointed c) ⟶ (xᘁ : Pointed c) ⊗ (yᘁ : Pointed c)) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    Pointed.scalar (exchangePairing k 0 x y z f g) = Pointed.scalar f * Pointed.scalar g := by
  intro _
  have h := TrianglePermutationSanity.scalar_triangleTheta_one c κ hκ g
  have hy : (κ y.deg : k) * κ (yᘁ : Pointed c).deg = 1 := by
    have h0 : κ 0 = 1 := by simpa using hκ 0 0
    rw [← Units.val_mul, ← hκ, show y.deg + (yᘁ : Pointed c).deg = 0 from add_neg_cancel _, h0,
      Units.val_one]
  refine (scalar_exchangePairing_one c κ hκ f _).trans
    ((congrArg (fun r => (κ y.deg : k) * (Pointed.scalar f * r)) h).trans ?_)
  linear_combination Pointed.scalar f * Pointed.scalar g * hy

/-- Value of the pairing for the exchange that keeps the last entry. -/
theorem scalar_exchangePairing_two {x y z : Pointed c} (f : (yᘁ : Pointed c) ⟶ x ⊗ z)
    (g : ((xᘁ : Pointed c)ᘁ : Pointed c) ⟶ (yᘁ : Pointed c) ⊗ (zᘁ : Pointed c)) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    κ z.deg * Pointed.scalar (exchangePairing k 2 x y z f g) =
      Pointed.scalar f * Pointed.scalar g := by
  intro _
  have h := TrianglePermutationSanity.scalar_triangleTheta_two c κ hκ g
  have h0 : κ 0 = 1 := by simpa using hκ 0 0
  have hy : (κ y.deg : k) * κ (yᘁ : Pointed c).deg = 1 := by
    rw [← Units.val_mul, ← hκ, show y.deg + (yᘁ : Pointed c).deg = 0 from add_neg_cancel _, h0,
      Units.val_one]
  have hz : (κ z.deg : k) * κ (zᘁ : Pointed c).deg = 1 := by
    rw [← Units.val_mul, ← hκ, show z.deg + (zᘁ : Pointed c).deg = 0 from add_neg_cancel _, h0,
      Units.val_one]
  refine (congrArg (fun r => (κ z.deg : k) * r) ((scalar_exchangePairing_one c κ hκ f _).trans
    (congrArg (fun r => (κ y.deg : k) * (Pointed.scalar f * r)) h))).trans ?_
  linear_combination
    Pointed.scalar f * Pointed.scalar g * (κ y.deg * κ (yᘁ : Pointed c).deg * hz + hy)

/-- Example. For the group `ℤ`, the character `n ↦ 2 ^ n` and labels of degrees `1`, `-3`, `2` the
pairing of two morphisms with scalar `1`, for the exchange of the first and the last entry, is
`1 / 8`. -/
theorem scalar_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ∀ (a b c : Pointed (Pointed.trivialBicharacter ℚ ℤ))
      (f : (bᘁ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⟶ a ⊗ c)
      (g : ((bᘁ : Pointed (Pointed.trivialBicharacter ℚ ℤ))ᘁ :
          Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⟶
        (cᘁ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗
          (aᘁ : Pointed (Pointed.trivialBicharacter ℚ ℤ))),
      a.deg = 1 → b.deg = -3 → c.deg = 2 → Pointed.scalar f = 1 → Pointed.scalar g = 1 →
        Pointed.scalar (exchangePairing ℚ 1 a b c f g) = 1 / 8 := by
  intro _ a b c f g _ hb _ hf hg
  refine (scalar_exchangePairing_one _ Pointed.twoPowCharacter Pointed.twoPowCharacter_add f
    g).trans ?_
  rw [hb, hf, hg]
  norm_num [Pointed.twoPowCharacter]

end Pointed

end Published.StateSum.VertexExchangeSanity
