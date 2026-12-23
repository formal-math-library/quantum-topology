/-
Tests for the representations of the Hecke algebras on tensor powers.
-/
import Canon.Hecke.BraidHom
import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Links3.KazhdanWenzl.Star
import Canon.Published3.KazhdanWenzl.Adjacent.Sanity
import Canon.Published3.KazhdanWenzl.HeckeRepresentation

/-!
# Tests for the representations of the Hecke algebras on tensor powers

The values on the generators and on the idempotent generators, the action of the braid group in a
braided category, the representation given by the antisymmetriser of a symmetric category, and the
`∗`-representation given by a projection in a `∗`-category.
-/

namespace Published3.KazhdanWenzl.HeckeRepresentationSanity

open CategoryTheory MonoidalCategory BraidRep

universe w v u

section

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

/-- A generator goes to the endomorphism `T` on two neighbouring factors. -/
theorem heckeRep_T {a b : k} (T : X ⊗ X ⟶ X ⊗ X) (hT : T ≫ T = a • T + b • 𝟙 (X ⊗ X))
    (hbraid : onFirst T X ≫ X ◁ T ≫ onFirst T X = X ◁ T ≫ onFirst T X ≫ X ◁ T) (n : ℕ)
    (i : Fin (n - 1)) : heckeRep T hT hbraid n (HeckeAlgebraB.T a b i) = adjacent T n i :=
  HeckeAlgebraB.lift_T a b _ _ _ _ i

/-- When the braiding of `X` with itself satisfies a quadratic relation, the action of the braid
group on the tensor powers of `X` is the representation of the Hecke algebra after the
homomorphism from the braid group to the Hecke algebra. -/
theorem heckeRep_braidHom [BraidedCategory C] {a b : k} [Invertible b]
    (hT : (β_ X X).hom ≫ (β_ X X).hom = a • (β_ X X).hom + b • 𝟙 (X ⊗ X))
    (hbraid : onFirst (β_ X X).hom X ≫ X ◁ (β_ X X).hom ≫ onFirst (β_ X X).hom X =
      X ◁ (β_ X X).hom ≫ onFirst (β_ X X).hom X ≫ X ◁ (β_ X X).hom) (n : ℕ)
    (w : Braid.BraidGroup n) :
    heckeRep (β_ X X).hom hT hbraid n (HeckeAlgebraB.braidHom a b n w) = (rep X n w).hom := by
  let F : Braid.BraidGroup n →* End (tensorPow X n) :=
    ((heckeRep (β_ X X).hom hT hbraid n : _ →ₐ[k] _) : _ →* _).comp (HeckeAlgebraB.braidHom a b n)
  let G : Braid.BraidGroup n →* End (tensorPow X n) :=
    { toFun := fun w => (rep X n w).hom
      map_one' := by simp; rfl
      map_mul' := fun v w => by simp; rfl }
  have h : F.toHomUnits = G.toHomUnits := Braid.BraidGroup.hom_ext fun i => Units.ext <| by
    have hσ : HeckeAlgebraB.braidHom a b n (Braid.BraidGroup.σ i) = HeckeAlgebraB.T a b i := by
      simp [HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, Braid.BraidGroup.lift_σ,
        HeckeAlgebraB.unitT]
    change heckeRep (β_ X X).hom hT hbraid n (HeckeAlgebraB.braidHom a b n
      (Braid.BraidGroup.σ i)) = (rep X n (Braid.BraidGroup.σ i)).hom
    rw [hσ, heckeRep_T]
    cases n with
    | zero => exact i.elim0
    | succ n => exact AdjacentSanity.braiding X n i
  exact congrArg Units.val (DFunLike.congr_fun h w)

end

section Idempotent

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

/-- The idempotent generator `(q - g_i) / (1 + q)` of the Hecke algebra goes to the idempotent
`a` on two neighbouring factors. -/
theorem idempotentRep_idem (q γ : k) (hγ : γ * (1 + q) ^ 2 = q) (a : X ⊗ X ⟶ X ⊗ X)
    (ha : a ≫ a = a) (hrel : BraidRelation γ a) (hq : 1 + q ≠ 0) (n : ℕ) (i : Fin (n - 1)) :
    idempotentRep q γ hγ a ha hrel n (HeckeAlgebraB.idem q i) = adjacent a n i := by
  rw [HeckeAlgebraB.idem, map_smul, map_sub, map_smul, map_one, idempotentRep, heckeRep_T,
    adjacent_generator, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a symmetric category the antisymmetriser `(1 - β) / 2` is an idempotent. -/
theorem antisymmetriser_comp_self [SymmetricCategory C] (h2 : (2 : k) ≠ 0) (X : C) :
    ((2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom)) ≫ ((2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom)) =
      (2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, SymmetricCategory.symmetry]
  match_scalars <;> field_simp <;> norm_num

/-- Parameters. For `q = 1` the constant `γ` is `1 / 4`. -/
theorem gamma_one (h2 : (2 : k) ≠ 0) : (4⁻¹ : k) * (1 + 1) ^ 2 = 1 := by
  have h4 : (1 + 1 : k) ^ 2 = 4 := by norm_num
  have h0 : (4 : k) ≠ 0 := by
    rw [← h4, one_add_one_eq_two]
    exact pow_ne_zero 2 h2
  rw [h4, inv_mul_cancel₀ h0]

/-- Example. In a symmetric category the antisymmetriser gives a representation at `q = 1`. The
generators exchange two neighbouring factors, so this is the action of the symmetric group on the
tensor power. -/
theorem idempotentRep_antisymmetriser [SymmetricCategory C] (h2 : (2 : k) ≠ 0) (n : ℕ)
    (i : Fin n) :
    idempotentRep 1 4⁻¹ (gamma_one h2) _ (antisymmetriser_comp_self h2 X)
      (AdjacentSanity.antisymmetriser h2 X) (n + 1) (HeckeAlgebraB.T (1 - 1) 1 i) =
        (rep X (n + 1) (Braid.BraidGroup.σ i)).hom := by
  have h : (1 : k) • 𝟙 (X ⊗ X) - (1 + 1 : k) • (2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom) =
      (β_ X X).hom := by
    rw [smul_smul, one_add_one_eq_two, mul_inv_cancel₀ h2, one_smul, one_smul, sub_sub_cancel]
  rw [idempotentRep, heckeRep_T, h]
  exact AdjacentSanity.braiding X n i

end Idempotent

open TensorCat in
/-- In a monoidal `∗`-category the representation given by a projection is a `∗`-representation: it
takes the star of the Hecke algebra, for which the idempotent generators are self-adjoint, to the
adjoint. -/
theorem idempotentRep_star {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsMonoidalStarCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] {X : C} {q γ : ℂ} (hγ : γ * (1 + q) ^ 2 = q) {a : X ⊗ X ⟶ X ⊗ X}
    (ha : a ≫ a = a) (hrel : BraidRelation γ a) (had : DaggerCategory.dagger a = a) {n : ℕ}
    {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n}
    (hs : HeckeAlgebraB.IsStarStructure q s) (x : HeckeAlgebraB ℂ (q - 1) q n) :
    idempotentRep q γ hγ a ha hrel n (s x) =
      DaggerCategory.dagger (idempotentRep q γ hγ a ha hrel n x : tensorPow X n ⟶ tensorPow X n) :=
  KazhdanWenzl.idempotentRep_star hγ ha hrel had hs x

end Published3.KazhdanWenzl.HeckeRepresentationSanity
