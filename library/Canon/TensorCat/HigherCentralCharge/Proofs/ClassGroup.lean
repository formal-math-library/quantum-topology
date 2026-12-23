/-
Proof that the Witt classes form an abelian group.
-/
import Canon.Lemmas.TensorCat.WittGroup.RelatedQuotient
import Canon.TensorCat.HigherCentralCharge.Statements

/-!
# Witt classes form an abelian group: proof

The non-degenerate braided fusion categories up to braided equivalence form a commutative monoid
under the Deligne product, in which the Drinfeld centres are a submonoid that cancels and contains
`C ⊠ C^rev`; the classes modulo this submonoid are the group, and its equality is the relation
`C ⊠ D^rev ≅ Z(A)`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace TensorCat

open NondegenerateBraidedFusionCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj

-- the statement reads `FGModuleCat k` with the linear structure over the commutative ring `k`
attribute [local instance 1100] ModuleCat.instLinear

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- A small non-degenerate braided fusion category as a member of
`NondegenerateBraidedFusionCat k`. -/
private abbrev bundle (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C) :
    NondegenerateBraidedFusionCat.{v, v} k :=
  ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hC, hC'⟩

/-- **Witt classes form an abelian group.**

Route: `C ⊠ C^rev ≅ Z(C)` is `DrinfeldCenter.isDeligneProduct_revTensor_of_hasTrivialMugerCenter`
and gives the inverses (Davydov–Müger–Nikshych–Ostrik, Lemma 5.3); that centres are closed under `⊠`
is `exists_fusion_center_isDeligneProduct`; that they cancel (Proposition 5.8 there) is
`BraidedClass.mem_centers_of_mul_mem`, by the modules over the Lagrangian algebra
(`exists_condensable_FPdim_sq_eq_of_center`) of the centre that is cancelled: a component of their
multifusion category is fusion (`CentralMod.exists_component`), and with the dimension of a centre
(`DrinfeldCenter.FPdimCat_eq_sq`) and Etingof–Ostrik, Proposition 2.19 (`essSurj_of_FPdimCat_le`),
its centre is the category sought.  Departures: Schauenburg's theorem on the centre of that
multifusion category is not used, since the functor into the centre of the component is full by the
trivial Müger centre (`full_of_hasTrivialMugerCenter`); associativity and uniqueness of Deligne
products are read from recognition by Frobenius–Perron dimensions
(`isDeligneProduct_of_FPdimCat_eq_mul`), not from the universal property of `⊠`. -/
theorem wittClasses_commGroup_proved (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C →
        ∃ (C₀ : Type (v + 1)) (_ : Category.{v} C₀) (_ : Preadditive C₀) (_ : Linear k C₀)
          (_ : MonoidalCategory C₀) (_ : BraidedCategory C₀),
          IsFusion k C₀ ∧ HasTrivialMugerCenter C₀ ∧ IsBraidedEquivalent k C C₀) ∧
    (∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C →
        IsWittRelated k C C ∧ @HasTrivialMugerCenter C _ _ (reverseBraidedCategory C) _) ∧
    (∀ (C D E : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [BraidedCategory D] [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [BraidedCategory E],
      IsFusion k C → IsFusion k D → IsFusion k E → HasTrivialMugerCenter C →
        HasTrivialMugerCenter D → HasTrivialMugerCenter E →
        (IsWittRelated k C D → IsWittRelated k D C) ∧
        (IsWittRelated k C D → IsWittRelated k D E → IsWittRelated k C E) ∧
        (IsBraidedEquivalent k C D → IsWittRelated k C D) ∧
        (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
          (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
          (_ : BraidedCategory P) (T : C × D ⥤ P) (_ : T.Monoidal),
          IsDeligneProduct k T ∧ IsProdBraided T) ∧
        ∀ (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
          [MonoidalPreadditive P] [MonoidalLinear k P] [BraidedCategory P] (T : C × D ⥤ P)
          [T.Monoidal],
          IsDeligneProduct k T → IsProdBraided T → IsFusion k P ∧ HasTrivialMugerCenter P) ∧
    (∀ (C C' D D' P Q : Type (v + 1))
      [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
      [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C'] [BraidedCategory C']
      [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
      [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [BraidedCategory D']
      [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [MonoidalPreadditive P]
      [MonoidalLinear k P] [BraidedCategory P]
      [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
      [MonoidalLinear k Q] [BraidedCategory Q]
      (T : C × D ⥤ P) [T.Monoidal] (T' : C' × D' ⥤ Q) [T'.Monoidal],
      IsWittRelated k C C' → IsWittRelated k D D' → IsDeligneProduct k T → IsProdBraided T →
        IsDeligneProduct k T' → IsProdBraided T' → IsWittRelated k P Q) ∧
    ∃ (W : Type (v + 2)) (_ : CommGroup W)
      (cls : ∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C]
        [MonoidalCategory C] [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C → W),
      (∀ w : W, ∃ (C : Type (v + 1)) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C) (hC : IsFusion k C)
        (hC' : HasTrivialMugerCenter C), cls C hC hC' = w) ∧
      (∀ (C D : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
        [BraidedCategory D] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C)
        (hD : IsFusion k D) (hD' : HasTrivialMugerCenter D),
        (cls C hC hC' = cls D hD hD' ↔ IsWittRelated k C D) ∧
        ∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
          [MonoidalPreadditive P] [MonoidalLinear k P] [BraidedCategory P] (T : C × D ⥤ P)
          [T.Monoidal] (hP : IsFusion k P) (hP' : HasTrivialMugerCenter P),
          IsDeligneProduct k T → IsProdBraided T → cls C hC hC' * cls D hD hD' = cls P hP hP') ∧
      (∃ (h : IsFusion k (FGModuleCat.{v} k)) (h' : HasTrivialMugerCenter (FGModuleCat.{v} k)),
        cls (FGModuleCat.{v} k) h h' = 1) ∧
      ∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C)
        (hR : @HasTrivialMugerCenter C _ _ (reverseBraidedCategory C) _),
        (cls C hC hC')⁻¹ = @cls C _ _ _ _ (reverseBraidedCategory C) hC hR := by
  have hrel := equivalence_isWittRelated (k := k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ _ _ _ _ hC hC'
    obtain ⟨C₀, h⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hC'
    exact ⟨C₀.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hasTrivialMugerCenter_obj C₀, h⟩
  · intro C _ _ _ _ _ hC hC'
    exact ⟨hrel.refl (bundle C hC hC'), RevBraided.hasTrivialMugerCenter_iff.2 hC'⟩
  · intro C D E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hD hE hC' hD' hE'
    refine ⟨fun h => hrel.symm (x := bundle C hC hC') (y := bundle D hD hD') h,
      fun h h' => hrel.trans (x := bundle C hC hC') (y := bundle D hD hD') (z := bundle E hE hE')
        h h',
      fun h => isWittRelated_of_isBraidedEquivalent (C := bundle C hC hC') (D := bundle D hD hD') h,
      ?_, fun P _ _ _ _ _ _ _ T _ hT hb => ?_⟩
    · obtain ⟨P, T, hTm, hT, hb⟩ := exists_isProduct (bundle C hC hC') (bundle D hD hD')
      exact ⟨P.Obj, inferInstance, inferInstance, inferInstance, inferInstance,
        monoidalPreadditive_obj P, monoidalLinear_obj P, inferInstance, T, hTm, hT, hb⟩
    · exact isFusion_and_hasTrivialMugerCenter_of_isDeligneProduct (C := bundle C hC hC')
        (D := bundle D hD hD') hT hb
  · intro C C' D D' P Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      T hTm T' hTm' hC hD hT hb hT' hb'
    obtain ⟨hC₁, hC₂, hC₃, hC₄, -⟩ := id hC
    obtain ⟨hD₁, hD₂, hD₃, hD₄, -⟩ := id hD
    obtain ⟨hP, hP'⟩ := isFusion_and_hasTrivialMugerCenter_of_isDeligneProduct
      (C := bundle C hC₁ hC₃) (D := bundle D hD₁ hD₃) hT hb
    obtain ⟨hQ, hQ'⟩ := isFusion_and_hasTrivialMugerCenter_of_isDeligneProduct
      (C := bundle C' hC₂ hC₄) (D := bundle D' hD₂ hD₄) hT' hb'
    exact IsProduct.isWittRelated (C := bundle C hC₁ hC₃) (C' := bundle C' hC₂ hC₄)
      (D := bundle D hD₁ hD₃) (D' := bundle D' hD₂ hD₄) (P := bundle P hP hP')
      (Q := bundle Q hQ hQ') ⟨T, hTm, hT, hb⟩ ⟨T', hTm', hT', hb'⟩ hC hD
  · refine ⟨WittClass k, inferInstance,
      fun C _ _ _ _ _ hC hC' => NondegenerateBraidedFusionCat.wittClass (bundle C hC hC'),
      fun w => ?_, fun C D _ _ _ _ _ _ _ _ _ _ hC hC' hD hD' =>
        ⟨wittClass_eq_iff_isWittRelated, fun P _ _ _ _ _ _ _ T hTm hP hP' hT hb =>
          (wittClass_eq_mul (C := bundle C hC hC') (D := bundle D hD hD') (P := bundle P hP hP')
            ⟨T, hTm, hT, hb⟩).symm⟩,
      ?_, fun C _ _ _ _ _ hC hC' _ => (wittClass_reverse (bundle C hC hC')).symm⟩
    · obtain ⟨C, rfl⟩ := wittClass_surjective w
      exact ⟨C.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, hasTrivialMugerCenter_obj C, rfl⟩
    · obtain ⟨V, hV, hV1⟩ := exists_isBraidedEquivalent_fgModuleCat k
      have h : IsFusion k (FGModuleCat.{v} k) := fgModuleCat_isFusion
      have h' : HasTrivialMugerCenter (FGModuleCat.{v} k) :=
        hV.hasTrivialMugerCenter_iff.1 (hasTrivialMugerCenter_obj V)
      refine ⟨h, h', ?_⟩
      change NondegenerateBraidedFusionCat.wittClass (bundle (FGModuleCat.{v} k) h h') = 1
      rw [← wittClass_eq_of_isBraidedEquivalent (C := V)
        (D := bundle (FGModuleCat.{v} k) h h') hV, NondegenerateBraidedFusionCat.wittClass,
        BraidedClass.mk_eq_one_of_FPdimCat_eq_one hV1, Con.coe_one]

end TensorCat
