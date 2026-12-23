/-
Tests for the monoidal category of amplified endomorphisms.
-/
import Canon.Published2.Sector.Basic.Sanity
import Canon.Published2.Sector.Monoidal
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tests for the monoidal category of amplified endomorphisms

On the endomorphisms of an algebra the category is the one of the theory of sectors: isomorphic
endomorphisms differ by an inner automorphism, their product is the composite, and the product of
intertwiners has the known formula. With the amplifications the category has direct sums, and its
idempotents split.
-/

namespace Published2.AmplifiedEndMonoidalSanity

open AmplifiedEndSanity CategoryTheory MonoidalCategory Matrix

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- Value. Two endomorphisms `φ` and `ψ` of `A` are isomorphic exactly if `ψ(a) = u φ(a) u⁻¹` for an
invertible element `u` of `A`. -/
theorem nonempty_ofEndo_iso_iff (φ ψ : A →ₐ[k] A) :
    Nonempty (ofEndo φ ≅ ofEndo ψ) ↔ ∃ u : Aˣ, ∀ a, ψ a = u * φ a * ↑u⁻¹ := by
  constructor
  · rintro ⟨e⟩
    have h : e.inv.1 () () * e.hom.1 () () = 1 :=
      entry_injective ((entry_mul _ _).symm.trans
        ((congrArg Subtype.val e.hom_inv_id).trans (congrArg entry (map_one φ))))
    have h' : e.hom.1 () () * e.inv.1 () () = 1 :=
      entry_injective ((entry_mul _ _).symm.trans
        ((congrArg Subtype.val e.inv_hom_id).trans (congrArg entry (map_one ψ))))
    exact ⟨⟨e.hom.1 () (), e.inv.1 () (), h', h⟩, fun a => (Units.eq_mul_inv_iff_mul_eq _).2
      ((mem_intertwiners_ofEndo φ ψ (e.hom.1 () ())).1 e.hom.2 a).symm⟩
  · rintro ⟨u, hu⟩
    have h (a : A) : u * φ a = ψ a * u := by rw [hu, Units.inv_mul_cancel_right]
    have h' (a : A) : ↑u⁻¹ * ψ a = φ a * ↑u⁻¹ := by
      rw [hu, mul_assoc (u : A), Units.inv_mul_cancel_left]
    refine ⟨⟨⟨entry ↑u, (mem_intertwiners_ofEndo φ ψ _).2 h⟩,
      ⟨entry ↑u⁻¹, (mem_intertwiners_ofEndo ψ φ _).2 h'⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · refine (entry_mul _ _).trans (congrArg entry ?_)
      rw [u.inv_mul, map_one]
    · refine (entry_mul _ _).trans (congrArg entry ?_)
      rw [u.mul_inv, map_one]

/-- Value. The product of two endomorphisms `φ` and `ψ` of `A` is isomorphic to the composite
`ψ ∘ φ`. -/
theorem nonempty_tensorObj_ofEndo_iso (φ ψ : A →ₐ[k] A) :
    Nonempty (ofEndo φ ⊗ ofEndo ψ ≅ ofEndo (ψ.comp φ)) := by
  refine ⟨⟨⟨fun _ _ => 1, fun a => ?_, ?_⟩, ⟨fun _ _ => 1, fun a => ?_, ?_⟩, Subtype.ext ?_,
    Subtype.ext ?_⟩⟩
  · ext
    show ∑ _ : Unit × Unit, 1 * ψ (φ a) = ∑ _ : Unit, ψ (φ a) * 1
    simp
  · ext
    show ∑ _ : Unit, ψ (φ 1) * 1 = 1
    simp
  · ext
    show ∑ _ : Unit, 1 * ψ (φ a) = ∑ _ : Unit × Unit, ψ (φ a) * 1
    simp
  · ext
    show ∑ _ : Unit × Unit, ψ (φ 1) * 1 = 1
    simp
  · ext
    show ∑ _ : Unit, 1 * 1 = ψ (φ 1)
    simp
  · ext
    show ∑ _ : Unit × Unit, 1 * 1 = ψ (φ 1)
    simp

/-- Property. The first factor is applied first: the product of `ρ` and `σ` is zero at each element
of `A` at which `ρ` is zero. -/
theorem tensorObj_eq_zero {ρ σ : AmplifiedEnd k A} {a : A} (h : ρ a = 0) : (ρ ⊗ σ) a = 0 := by
  ext i j
  refine (congrArg (fun x => σ x i.2 j.2) (congrFun (congrFun h i.1) j.1)).trans ?_
  exact congrFun (congrFun (map_zero σ.toHom) _) _

/-- Value. The product is not commutative: on `ℤ × ℤ` the endomorphisms `(x, y) ↦ (y, x)` and
`(x, y) ↦ (x, x)` have products that are not isomorphic in the two orders. -/
theorem isEmpty_tensorObj_iso :
    IsEmpty (ofEndo swap ⊗ ofEndo ((AlgHom.fst ℤ ℤ ℤ).prod (AlgHom.fst ℤ ℤ ℤ)) ≅
      ofEndo ((AlgHom.fst ℤ ℤ ℤ).prod (AlgHom.fst ℤ ℤ ℤ)) ⊗ ofEndo swap) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := nonempty_tensorObj_ofEndo_iso swap ((AlgHom.fst ℤ ℤ ℤ).prod (AlgHom.fst ℤ ℤ ℤ))
  obtain ⟨g⟩ := nonempty_tensorObj_ofEndo_iso ((AlgHom.fst ℤ ℤ ℤ).prod (AlgHom.fst ℤ ℤ ℤ)) swap
  obtain ⟨u, hu⟩ := (nonempty_ofEndo_iso_iff _ _).1 ⟨f.symm ≪≫ e ≪≫ g⟩
  have h := hu (1, 0)
  rw [mul_right_comm, u.mul_inv, one_mul] at h
  exact one_ne_zero (congrArg Prod.fst h)

/-- Value. For intertwiners `t` from `φ` to `φ'` and `s` from `ψ` to `ψ'`, where all four are
endomorphisms of `A`, the product of `t` and `s` is `ψ'(t) s`, which is also `s ψ(t)`. -/
theorem tensorHom_ofEndo {φ φ' ψ ψ' : A →ₐ[k] A} (t : ofEndo φ ⟶ ofEndo φ')
    (s : ofEndo ψ ⟶ ofEndo ψ') (i : (ofEndo φ' ⊗ ofEndo ψ').index)
    (j : (ofEndo φ ⊗ ofEndo ψ).index) :
    (t ⊗ₘ s).1 i j = ψ' (t.1 () ()) * s.1 () () ∧ (t ⊗ₘ s).1 i j = s.1 () () * ψ (t.1 () ()) := by
  have h : (t ⊗ₘ s).1 i j = ψ' (t.1 () ()) * s.1 () () :=
    congrFun (congrFun (entry_mul (ψ' (t.1 () ())) (s.1 () ())) ()) ()
  exact ⟨h, h.trans ((mem_intertwiners_ofEndo ψ ψ' (s.1 () ())).1 s.2 (t.1 () ())).symm⟩

/-- Value. The matrix of the associativity isomorphism of `ρ`, `σ` and `τ` is `τ(σ(ρ(1)))`, up to
the names of its rows and columns. -/
theorem associator_hom_apply (ρ σ τ : AmplifiedEnd k A) (i i' : ρ.index) (j j' : σ.index)
    (l l' : τ.index) :
    (α_ ρ σ τ).hom.1 (i, j, l) ((i', j'), l') = τ (σ (ρ 1 i i') j j') l l' :=
  rfl

/-- Value. The matrix of the left unit isomorphism of `ρ` is `ρ(1)`, up to the names of its
columns. -/
theorem leftUnitor_hom_apply (ρ : AmplifiedEnd k A) (i j : ρ.index) :
    (λ_ ρ).hom.1 i ((), j) = ρ 1 i j :=
  rfl

/-- Value. The matrix of the right unit isomorphism of `ρ` is `ρ(1)`, up to the names of its
columns. -/
theorem rightUnitor_hom_apply (ρ : AmplifiedEnd k A) (i j : ρ.index) :
    (ρ_ ρ).hom.1 i (j, ()) = ρ 1 i j :=
  rfl

/-- Property. Every idempotent intertwiner splits. -/
theorem isIdempotentComplete : IsIdempotentComplete (AmplifiedEnd k A) := by
  refine ⟨fun ρ p hp => ?_⟩
  have h : p.1 * p.1 = p.1 := congrArg Subtype.val hp
  let σ : AmplifiedEnd k A :=
    { index := ρ.index
      toHom :=
      { toFun := fun a => p.1 * ρ a
        map_smul' := fun c a => by rw [map_smul, Matrix.mul_smul]; rfl
        map_zero' := by rw [map_zero, Matrix.mul_zero]
        map_add' := fun a b => by rw [map_add, Matrix.mul_add]
        map_mul' := fun a b => by
          rw [← mul_assoc, mul_assoc p.1 (ρ a) p.1, ← p.2.1, ← mul_assoc p.1 p.1, h, mul_assoc,
            ← map_mul] } }
  have hσ : σ 1 = p.1 := (p.2.1 1).trans p.2.2
  refine ⟨σ, ⟨p.1, fun a => ?_, p.2.2⟩, ⟨p.1, fun a => ?_, (congrArg (· * p.1) hσ).trans h⟩,
    Subtype.ext (h.trans hσ.symm), Subtype.ext h⟩
  · show p.1 * (p.1 * ρ a) = ρ a * p.1
    rw [← Matrix.mul_assoc, h, p.2.1]
  · show p.1 * ρ a = p.1 * ρ a * p.1
    rw [p.2.1, Matrix.mul_assoc, h]

/-- The direct sum of two amplified endomorphisms, with `ρ(a)` and `σ(a)` as the blocks of its value
at `a`. -/
abbrev sum (ρ σ : AmplifiedEnd k A) : AmplifiedEnd k A where
  index := ρ.index ⊕ σ.index
  toHom :=
    { toFun := fun a => fromBlocks (ρ a) 0 0 (σ a)
      map_smul' := fun c a => by
        rw [map_smul, map_smul, MonoidHom.id_apply, fromBlocks_smul, smul_zero, smul_zero]
      map_zero' := by rw [map_zero, map_zero, fromBlocks_zero]
      map_add' := fun a b => by rw [map_add, map_add, fromBlocks_add, add_zero, add_zero]
      map_mul' := fun a b => by
        rw [map_mul, map_mul, fromBlocks_multiply]
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] }

/-- Property. Two amplified endomorphisms have a direct sum in the category. -/
theorem hasBinaryBiproducts : Limits.HasBinaryBiproducts (AmplifiedEnd k A) := by
  have h (ρ : AmplifiedEnd k A) (a : A) : ρ a * ρ 1 = ρ a := by rw [← map_mul, mul_one]
  have h' (ρ : AmplifiedEnd k A) (a : A) : ρ 1 * ρ a = ρ a := by rw [← map_mul, one_mul]
  refine ⟨fun ρ σ => Limits.HasBinaryBiproduct.mk (Limits.BinaryBiproductData.mk
    { pt := sum ρ σ
      fst := ⟨fromCols (ρ 1) 0, fun a => (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_, ?_⟩
      snd := ⟨fromCols 0 (σ 1), fun a => (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_, ?_⟩
      inl := ⟨fromRows (ρ 1) 0, fun a => Eq.trans ?_ (fromBlocks_mul_fromRows _ _ _ _ _ _).symm,
        (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_⟩
      inr := ⟨fromRows 0 (σ 1), fun a => Eq.trans ?_ (fromBlocks_mul_fromRows _ _ _ _ _ _).symm,
        (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_⟩
      inl_fst := Subtype.ext ((fromCols_mul_fromRows _ _ _ _).trans ?_)
      inl_snd := Subtype.ext ((fromCols_mul_fromRows _ _ _ _).trans ?_)
      inr_fst := Subtype.ext ((fromCols_mul_fromRows _ _ _ _).trans ?_)
      inr_snd := Subtype.ext ((fromCols_mul_fromRows _ _ _ _).trans ?_) }
      (Limits.isBinaryBilimitOfTotal _ (Subtype.ext ?_)))⟩
  · rw [mul_fromCols]
    simp only [h, h', Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [mul_fromCols, h, Matrix.mul_zero]
  · rw [mul_fromCols]
    simp only [h, h', Matrix.mul_zero, Matrix.zero_mul, zero_add]
  · rw [mul_fromCols, h, Matrix.mul_zero]
  · rw [fromRows_mul]
    simp only [h, h', Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · simp only [h, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [fromRows_mul]
    simp only [h, h', Matrix.mul_zero, Matrix.zero_mul, zero_add]
  · simp only [h, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  · rw [h, Matrix.mul_zero, add_zero]
    rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rfl
  · rw [h, Matrix.mul_zero, zero_add]
    rfl
  · refine (congrArg₂ (· + ·) (fromRows_mul_fromCols _ _ _ _)
      (fromRows_mul_fromCols _ _ _ _)).trans ?_
    simp only [h, Matrix.zero_mul, Matrix.mul_zero]
    refine (fromBlocks_add _ _ _ _ _ _ _ _).trans ?_
    simp only [add_zero, zero_add]
    rfl

end Published2.AmplifiedEndMonoidalSanity
