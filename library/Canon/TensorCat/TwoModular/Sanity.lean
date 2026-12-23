import Canon.TensorCat.TwoModular
import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.Lemmas.TensorCat.CocompletionEpi
import Canon.Lemmas.TensorCat.CocompletionSeparation
import Canon.Lemmas.TensorCat.VecG.InvolutionTwoModular
import Canon.Lemmas.TensorCat.VecG.LineSubcategory
import Canon.Lemmas.TensorCat.VecG.TrivialTwist
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Tests for 2-modular categories

* Choices: the endomorphism `ν ⊗ 1` of the coend exists and is unique
  (`isTwoModular_iff_forall`, which also gives back `TensorCat.IsPairingCokernel`) and is
  an automorphism (`IsTwoModular.exists_iso`); being 2-modular does not depend on the
  projection to the quotient (`IsTwoModular.of_isPairingCokernel`); the pairing is unique
  (`IsTwoModular.pairing_eq`); the braiding that extends to the cocompletion is unique
  (`IsCocompletion.braiding_eq`).
* Properties: for the identity twist holds (`satisfiesTwoModularAxioms_refl_iff`).
* Examples in the setting of the source, complex graded vector spaces of `ℤ/2 × ℤ/2` and of
  `ℤ/2` inside all complex representations of the same group: the cocompletion
  (`isCocompletion_toricRep`, `isCocompletion_sVecRep`); the toric code, with annihilator zero
  (`isTwoModular_toric`); super vector spaces with the identity twist, where the quotient is
  the unit object and the annihilator is not zero (`isTwoModular_sVec_refl`).
* Non-examples: super vector spaces with the twist `-1` on the odd line, where fails
  (`not_isTwoModular_sVec_twist`); the toric code with the identity in place of a ribbon twist
  (`not_isTwoModular_toric_refl`); the toric code in itself, which is not cocomplete
  (`not_isCocompletion_id`, `not_isTwoModular_id_toric`); all rational vector spaces inside
  themselves, which are not finitely presentable (`not_isCocompletion_id_moduleCat`); the
  vector spaces inside the representations of `ℤ/2`, which they do not separate
  (`not_isCocompletion_unitRep`).
* The axioms for a coend outside the category, the lines inside graded vector spaces: for
  super vector spaces with the identity twist the quotient is a line although the coend is
  not (`satisfiesTwoModularAxioms_lines_sVec`); for the toric code fails
  (`not_satisfiesTwoModularAxioms_lines_toric`).
-/

namespace TensorCat

namespace TwoModularSanity

open CategoryTheory MonoidalCategory Limits

universe w v v₁ v₂ u₁ u₂

/-! ### General properties -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  {ι : C ⥤ D} [ι.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}

/-- The axioms say that `π` is the projection to the quotient by the annihilator of the pairing
of the coend, that the quotient comes from `C` and that every endomorphism compatible with
`ν_X ⊗ X∨` preserves every inclusion of the annihilator and descends to the quotient. -/
theorem satisfiesTwoModularAxioms_iff_forall :
    SatisfiesTwoModularAxioms ι θ F i ω π ↔
      IsPairingCokernel ι F i ω π ∧ ι.essImage f ∧
        ∀ N : F ⟶ F, (∀ L : C, i L ≫ N = ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ i L) →
          (∃ T : f ⟶ f, N ≫ π = π ≫ T) ∧
            ∀ ⦃K : D⦄ (incl : K ⟶ F), IsPairingAnnihilator ω incl →
              ∃ T' : K ⟶ K, incl ≫ N = T' ≫ incl := by
  constructor
  · rintro ⟨hω, hf, K, incl, hann, hc, N, hN, ⟨T', hT'⟩, hT⟩
    refine ⟨⟨hω, K, incl, hann, hc⟩, hf, fun N' hN' => ?_⟩
    rw [hω.1.hom_ext fun L => (hN' L).trans (hN L).symm]
    refine ⟨hT, fun K₀ incl₀ h₀ => ?_⟩
    obtain ⟨e, rfl⟩ := h₀.exists_iso hann
    exact ⟨e.hom ≫ T' ≫ e.inv, by
      rw [Category.assoc, hT', Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]⟩
  · rintro ⟨⟨hω, K, incl, hann, hc⟩, hf, h⟩
    obtain ⟨N, hN, -⟩ := hω.1.existsUnique_whiskerRight_app θ.hom
    exact ⟨hω, hf, K, incl, hann, hc, N, hN, (h N hN).2 incl hann, (h N hN).1⟩

/-- For the identity twist `ν ⊗ 1` is the identity of the coend and (M2) holds: what remains
is (M1) for the quotient by the annihilator. -/
theorem satisfiesTwoModularAxioms_refl_iff :
    SatisfiesTwoModularAxioms ι (Iso.refl (𝟭 C)) F i ω π ↔
      IsPairingCokernel ι F i ω π ∧ ι.essImage f := by
  constructor
  · rintro ⟨hω, hf, K, incl, hann, hc, -⟩
    exact ⟨⟨hω, K, incl, hann, hc⟩, hf⟩
  · rintro ⟨⟨hω, K, incl, hann, hc⟩, hf⟩
    exact ⟨hω, hf, K, incl, hann, hc, 𝟙 F, fun L => by simp, ⟨𝟙 K, by simp⟩, 𝟙 f, by simp⟩

end General

section TwoModular

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]
  {θ : 𝟭 C ≅ 𝟭 C} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
  {π : F ⟶ f}

/-- Choice. Being 2-modular is asked of one endomorphism `ν ⊗ 1` and one inclusion of the
annihilator; it holds of them all, as both are determined. -/
theorem isTwoModular_iff_forall :
    IsTwoModular k ι θ F i ω π ↔ IsNoetherianAbelianRibbon k θ ∧ IsCocompletion ι ∧
      IsPairingCokernel ι F i ω π ∧ ι.essImage f ∧
        ∀ N : F ⟶ F, (∀ L : C, i L ≫ N = ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ i L) →
          (∃ T : f ⟶ f, N ≫ π = π ≫ T) ∧
            ∀ ⦃K : D⦄ (incl : K ⟶ F), IsPairingAnnihilator ω incl →
              ∃ T' : K ⟶ K, incl ≫ N = T' ≫ incl :=
  and_congr Iff.rfl (and_congr Iff.rfl satisfiesTwoModularAxioms_iff_forall)

/-- Property. The endomorphism `ν ⊗ 1` of the coend of a 2-modular category is an
automorphism, and it descends to the quotient `f`. -/
theorem IsTwoModular.exists_iso (h : IsTwoModular k ι θ F i ω π) :
    ∃ N : F ≅ F, (∀ L : C, i L ≫ N.hom = ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ i L) ∧
      ∃ T : f ⟶ f, N.hom ≫ π = π ≫ T := by
  obtain ⟨hω, -, -, -, -, -, N, hN, -, hT⟩ := h.2.2
  obtain ⟨N', hN', -⟩ := hω.1.existsUnique_whiskerRight_app θ.inv
  have hmap : ∀ L : C, ι.map (θ.inv.app L ▷ (ᘁL : C)) ≫ ι.map (θ.hom.app L ▷ (ᘁL : C)) =
      𝟙 _ := fun L => by
    rw [← ι.map_comp, ← comp_whiskerRight, ← NatTrans.comp_app, Iso.inv_hom_id]
    simp
  have hmap' : ∀ L : C, ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ ι.map (θ.inv.app L ▷ (ᘁL : C)) =
      𝟙 _ := fun L => by
    rw [← ι.map_comp, ← comp_whiskerRight, ← NatTrans.comp_app, Iso.hom_inv_id]
    simp
  refine ⟨⟨N, N', hω.1.hom_ext fun L => ?_, hω.1.hom_ext fun L => ?_⟩, hN, hT⟩
  · rw [reassoc_of% hN L, hN' L, reassoc_of% hmap' L, Category.comp_id]
  · rw [reassoc_of% hN' L, hN L, reassoc_of% hmap L, Category.comp_id]

/-- Choice. Being 2-modular does not depend on which projection to the quotient by the
annihilator is taken. -/
theorem IsTwoModular.of_isPairingCokernel (h : IsTwoModular k ι θ F i ω π) {f' : D}
    {π' : F ⟶ f'} (h' : IsPairingCokernel ι F i ω π') : IsTwoModular k ι θ F i ω π' := by
  obtain ⟨hC, hι, hπ, hf, hN⟩ := isTwoModular_iff_forall.1 h
  obtain ⟨e, rfl⟩ := hπ.exists_iso h'
  refine isTwoModular_iff_forall.2 ⟨hC, hι, h', Functor.essImage.ofIso e hf,
    fun N hN' => ⟨?_, (hN N hN').2⟩⟩
  obtain ⟨T, hT⟩ := (hN N hN').1
  exact ⟨e.inv ≫ T ≫ e.hom, by rw [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hT]⟩

end TwoModular

section Cocompletion

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]

/-- Choice. The coend of a 2-modular category has one pairing only. -/
theorem IsTwoModular.pairing_eq {θ : 𝟭 C ≅ 𝟭 C} {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω ω' : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}
    (h : IsTwoModular k ι θ F i ω π) (h' : IsPairingOfCoend ι F i ω') : ω' = ω := by
  have : Small.{v} (Skeleton C) := h.1.2.2.2.2.2.2.2
  have := h.2.1.hasColimits
  exact h'.eq_of_preservesColimits h.2.1.preservesColimits_tensorLeft
    h.2.1.preservesColimits_tensorRight h.2.2.1

omit [RigidCategory C] [Preadditive C] in
/-- Choice. The braiding of the cocompletion that extends that of `C` is unique, so that
asking for one is harmless. -/
theorem IsCocompletion.braiding_eq [Small.{v} (Skeleton C)] (h : IsCocompletion ι)
    (B B' : BraidedCategory D)
    (hB : ∀ X Y : C, Functor.LaxMonoidal.μ ι X Y ≫ ι.map (β_ X Y).hom =
      (B.braiding (ι.obj X) (ι.obj Y)).hom ≫ Functor.LaxMonoidal.μ ι Y X)
    (hB' : ∀ X Y : C, Functor.LaxMonoidal.μ ι X Y ≫ ι.map (β_ X Y).hom =
      (B'.braiding (ι.obj X) (ι.obj Y)).hom ≫ Functor.LaxMonoidal.μ ι Y X) (M N : D) :
    B.braiding M N = B'.braiding M N := by
  have := h.hasColimits
  refine Iso.ext (eq_of_forall_tensor_comp h.preservesColimits_tensorLeft
    h.preservesColimits_tensorRight (IsCocompletion.hom_ext h) _ _ fun X Y p q => ?_)
  rw [@BraidedCategory.braiding_naturality _ _ _ B _ _ _ _ p q,
    @BraidedCategory.braiding_naturality _ _ _ B' _ _ _ _ p q,
    (cancel_mono (Functor.LaxMonoidal.μ ι Y X)).1 ((hB X Y).symm.trans (hB' X Y))]

end Cocompletion

/-! ### Graded vector spaces in their cocompletions -/

section GradedVectorSpaces

open VecG groupCohomology

/-- Example. The complex vector spaces graded by `ℤ/2 × ℤ/2` with the braiding of the toric
code have the complex representations of this group as their cocompletion. -/
theorem isCocompletion_toricRep : IsCocompletion toricRep :=
  ⟨inferInstance, inferInstance, preservesFiniteColimits_involutionRep _,
    inferInstance, isFinitelyPresentable_involutionRep _,
    exists_isColimit_involutionRep _,
    InvolutionDatum.preservesColimits_tensorLeft,
    InvolutionDatum.preservesColimits_tensorRight,
    exists_braiding_involutionRep _ _ (fun _ _ _ => rfl) (toricCocycle_eq_datum ℂ two_ne_zero)⟩

/-- Example. The complex super vector spaces have the complex representations of `ℤ/2` as
their cocompletion. -/
theorem isCocompletion_sVecRep : IsCocompletion sVecRep :=
  ⟨inferInstance, inferInstance, preservesFiniteColimits_involutionRep _,
    inferInstance, isFinitelyPresentable_involutionRep _,
    exists_isColimit_involutionRep _,
    InvolutionDatum.preservesColimits_tensorLeft,
    InvolutionDatum.preservesColimits_tensorRight,
    exists_braiding_involutionRep _ _ (fun _ _ _ => rfl) (sVecCocycle_eq_datum ℂ two_ne_zero)⟩

/-- Example (the toric code). The complex vector spaces graded by `ℤ/2 × ℤ/2` with the braiding
`(-1)^(a b')` and the twist `(-1)^(a b)` are 2-modular. The coend has the four basis vectors
`e_g`, its pairing `e_g ⊗ e_h ↦ (-1)^(g₁ h₂ + h₁ g₂)` has annihilator zero and the quotient is
the coend itself. -/
theorem isTwoModular_toric :
    IsTwoModular ℂ toricRep (twist (toricCocycle ℂ))
        (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
        (fun L => toricRep.map (coendι L)) (imagePairing toricRep)
        (toricRep.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))) ∧
      ∀ g h : Multiplicative (ZMod 2 × ZMod 2),
        mat (coendPairing (toricCocycle ℂ)) (g, h) PUnit.unit =
          ((zsign ℂ (g.toAdd.1 * h.toAdd.2 + h.toAdd.1 * g.toAdd.2) : ℂˣ) : ℂ) := by
  have hnd := eq_zero_of_sum_mul_pairingScalar_toricCocycle (k := ℂ) two_ne_zero
  refine ⟨⟨isNoetherianAbelianRibbon_of_isRibbon _ _ (isRibbon_twist _), isCocompletion_toricRep,
    ?_⟩, fun g h => by rw [mat_coendPairing, pairingScalar_toricCocycle]⟩
  obtain ⟨K, incl, hann, hc, hT'⟩ := exists_isPairingAnnihilator_map toricRep
    (fun _ _ a b h => hom_ext_involutionRep _ a b h) (isPairingCokernel_id _ hnd)
    (fun q hq => by rw [eq_zero_of_whiskerRight_comp_coendPairing _ hnd q hq, zero_comp])
  exact ⟨isPairingOfCoend_map _, ⟨_, ⟨Iso.refl _⟩⟩, K, incl, hann, hc,
    toricRep.map (coendTwist _),
    fun L => by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg toricRep.map (coendι_comp_coendTwist _ L),
    hT' _ (coendTwist _) (by simp), toricRep.map (coendTwist _), by simp⟩

/-- The quotient of the coend of super vector spaces, inside all representations, is the unit
object with the sum of the coordinates as projection. -/
theorem isPairingCokernel_sVecRep :
    IsPairingCokernel sVecRep
      (sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
      (fun L => sVecRep.map (coendι L)) (imagePairing sVecRep)
      (sVecRep.map (coendSum ℂ (sVecCocycle ℂ))) := by
  obtain ⟨K, incl, hann, hc, -⟩ := exists_isPairingAnnihilator_map sVecRep
    (fun _ _ a b h => hom_ext_involutionRep _ a b h)
    (isPairingCokernel_coendSum _ pairingScalar_sVecCocycle)
    (fun q hq => comp_coendSum_eq_zero pairingScalar_sVecCocycle q hq)
  exact ⟨isPairingOfCoend_map _, K, incl, hann, hc⟩

/-- Example (super vector spaces with the identity twist). The complex super vector spaces, a
symmetric category, are 2-modular for the identity twist. All the values of the pairing of
the coend are `1`, the quotient is the unit object and the projection is not an isomorphism:
the annihilator is not zero. -/
theorem isTwoModular_sVec_refl :
    IsTwoModular ℂ sVecRep
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
        (sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
        (fun L => sVecRep.map (coendι L)) (imagePairing sVecRep)
        (sVecRep.map (coendSum ℂ (sVecCocycle ℂ))) ∧
      (∀ g h : Multiplicative (ZMod 2),
        mat (coendPairing (sVecCocycle ℂ)) (g, h) PUnit.unit = 1) ∧
      ¬ IsIso (sVecRep.map (coendSum ℂ (sVecCocycle ℂ))) := by
  refine ⟨⟨isNoetherianAbelianRibbon_of_isRibbon _ _ (isRibbon_refl _ sVecCocycle_pairing),
    isCocompletion_sVecRep, satisfiesTwoModularAxioms_refl_iff.2
      ⟨isPairingCokernel_sVecRep, ⟨_, ⟨Iso.refl _⟩⟩⟩⟩,
    fun g h => by rw [mat_coendPairing, pairingScalar_sVecCocycle, Units.val_one],
    fun hiso => ?_⟩
  have : IsIso (coendSum ℂ (sVecCocycle ℂ)) := isIso_of_fully_faithful sVecRep _
  have h1 : coendBasis ℂ (sVecCocycle ℂ) (Multiplicative.ofAdd (1 : ZMod 2)) =
      coendBasis ℂ (sVecCocycle ℂ) 1 := by
    rw [← cancel_mono (coendSum ℂ (sVecCocycle ℂ))]
    exact hom_ext fun u v => by rw [mat_coendBasis_comp, mat_coendBasis_comp]; rfl
  have h2 := congrArg (fun x => mat x PUnit.unit (Multiplicative.ofAdd (1 : ZMod 2))) h1
  have e1 := mat_coendBasis (k := ℂ) (sVecCocycle ℂ) 1 PUnit.unit
    (Multiplicative.ofAdd (1 : ZMod 2))
  have e2 := mat_coendBasis (k := ℂ) (sVecCocycle ℂ) (Multiplicative.ofAdd (1 : ZMod 2)) PUnit.unit
    (Multiplicative.ofAdd (1 : ZMod 2))
  rw [if_neg (by decide)] at e1
  rw [if_pos rfl] at e2
  exact one_ne_zero ((e2.symm.trans h2).trans e1)

/-- Non-example ( fails). The complex super vector spaces with the twist `-1` on the odd
line, a noetherian abelian ribbon category with the same cocompletion and coend, are not
2-modular, whatever the projection: `ν ⊗ 1` carries `e_0 - e_1`, which the pairing kills, to
`e_0 + e_1`, which it does not. -/
theorem not_isTwoModular_sVec_twist {f : Rep.{0} ℂ (Multiplicative (ZMod 2))}
    (π : sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ⟶ f) :
    ¬ IsTwoModular ℂ sVecRep (twist (sVecCocycle ℂ))
      (sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
      (fun L => sVecRep.map (coendι L)) (imagePairing sVecRep) π := by
  intro h
  have h' := IsTwoModular.of_isPairingCokernel h isPairingCokernel_sVecRep
  obtain ⟨-, -, -, -, hN⟩ := isTwoModular_iff_forall.1 h'
  obtain ⟨⟨T, hT⟩, -⟩ := hN (sVecRep.map (coendTwist _)) fun L => by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg sVecRep.map (coendι_comp_coendTwist _ L)
  obtain ⟨T₀, rfl⟩ := sVecRep.map_surjective T
  rw [← Functor.map_comp, ← Functor.map_comp] at hT
  have h1 := braid_self_eq_of_coendTwist_comp (sVecCocycle ℂ) pairingScalar_sVecCocycle
    (isPairingCokernel_coendSum _ pairingScalar_sVecCocycle) (sVecRep.map_injective hT)
    (Multiplicative.ofAdd (1 : ZMod 2))
  rw [sVecCocycle_braid, sVecCocycle_braid] at h1
  simp only [toAdd_ofAdd, toAdd_one, mul_one, mul_zero, zsign_one, zsign_zero] at h1
  have h2 := congrArg (Units.val : ℂˣ → ℂ) h1
  norm_num at h2

/-- Non-example (the twist is not a ribbon structure). The toric code with the identity in the
place of its twist is not 2-modular, for no data: its double braidings are not all
identities. -/
theorem not_isTwoModular_toric_refl :
    ¬ IsTwoModular ℂ toricRep
      (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))))
      (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
      (fun L => toricRep.map (coendι L)) (imagePairing toricRep)
      (toricRep.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))) := by
  intro h
  have h1 := h.1.1.1 (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
    (Multiplicative.ofAdd (1, 0))) (single ℂ _ (Multiplicative.ofAdd (0, 1)))
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, tensorHom_id, id_whiskerRight,
    Category.comp_id, double_braiding_eq] at h1
  have h2 := (mono_refl_eq_id_iff _ _).1 h1.symm (PUnit.unit, PUnit.unit)
  rw [toricCocycle_braid, toricCocycle_braid] at h2
  change ((zsign ℂ ((1 : ZMod 2) * 1) * zsign ℂ ((0 : ZMod 2) * 0) : ℂˣ) : ℂ) = 1 at h2
  simp [zsign_one, zsign_zero] at h2
  norm_num at h2

/-- Non-example (not cocomplete). A category of graded vector spaces over a field is not its
own cocompletion: it has no countable sums. -/
theorem not_isCocompletion_id {k : Type} [Field k] {G : Type} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) [Abelian (VecG k (mulAbelianCocycles₃.toCocycle ζ))] :
    ¬ IsCocompletion (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  intro h
  have := h.hasColimits
  let X : ℕ → VecG k (mulAbelianCocycles₃.toCocycle ζ) := fun _ => 𝟙_ _
  let v : ℕ → ((∐ X).ι → k) := fun n => mat (Sigma.ι X n) PUnit.unit
  have hv : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s c hc m hm
    let φ : ∐ X ⟶ 𝟙_ _ := Sigma.desc fun n => if n = m then 𝟙 _ else 0
    have h1 : ∀ n, ∑ j, v n j * mat φ j PUnit.unit = if n = m then 1 else 0 := fun n => by
      rw [← mat_comp_apply, Sigma.ι_desc]
      split_ifs <;> simp [mat_id_apply]
    have h2 : ∑ j, (∑ n ∈ s, c n • v n) j * mat φ j PUnit.unit = c m := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, h1]
      simp [hm]
    rw [hc] at h2
    simpa using h2.symm
  have := hv.finite
  exact not_finite ℕ

/-- Non-example. The toric code with its coend taken in itself is not 2-modular. -/
theorem not_isTwoModular_id_toric
    [Abelian (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))] :
    ¬ IsTwoModular ℂ (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
      (twist (toricCocycle ℂ)) (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      coendι (coendPairing (toricCocycle ℂ))
      (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))) :=
  fun h => not_isCocompletion_id _ h.2.1

/-- Non-example (a separation failure). The complex vector spaces, as representations of `ℤ/2`
with trivial action, do not have all representations as their cocompletion: they do not see
the sign representation. -/
theorem not_isCocompletion_unitRep : ¬ IsCocompletion unitRep := by
  intro h
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let M := single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) g
  have h1 : 𝟙 (sVecRep.obj M) = 0 := IsCocompletion.hom_ext h _ _ fun X p => by
    obtain ⟨q, rfl⟩ := sVecRep.map_surjective p
    have hq : q = 0 := hom_ext fun a u =>
      mat_eq_zero q (show (1 : Multiplicative (ZMod 2)) ≠ g by decide)
    rw [hq, Functor.map_zero, zero_comp, zero_comp]
  have h2 : 𝟙 M = 0 := sVecRep.map_injective (by rw [CategoryTheory.Functor.map_id, h1,
    Functor.map_zero])
  have h3 := congrArg (fun f : M ⟶ M => mat f PUnit.unit PUnit.unit) h2
  exact one_ne_zero ((mat_id_apply_self M PUnit.unit).symm.trans h3)

/-- Non-example (objects that are not finitely presentable). The category of all rational
vector spaces is not the cocompletion of itself: the space with a countable basis is not
finitely presentable, as the colimit of its shifts `e_{n+1} ↦ e_n`, `e_0 ↦ 0` is zero while no
finite composite of shifts is. -/
theorem not_isCocompletion_id_moduleCat : ¬ IsCocompletion (𝟭 (ModuleCat.{0} ℚ)) := by
  intro h
  let M : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℕ →₀ ℚ)
  let S : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) := Finsupp.linearCombination ℚ fun n : ℕ =>
    if n = 0 then 0 else Finsupp.single (n - 1) (1 : ℚ)
  let J : ℕ ⥤ ModuleCat.{0} ℚ := Functor.ofSequence (X := fun _ => M) fun _ => ModuleCat.ofHom S
  let F : ∀ q n : ℕ, (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) := fun q n =>
    (J.map (homOfLE (Nat.le_add_right q n))).hom
  have hF : ∀ q n, F q n = S ^ n := by
    intro q n
    induction n with
    | zero =>
      change (J.map (𝟙 q)).hom = _
      rw [CategoryTheory.Functor.map_id, pow_zero]
      rfl
    | succ n ih =>
      change (J.map (homOfLE (Nat.le_add_right q n) ≫ homOfLE (Nat.le_succ (q + n)))).hom = _
      rw [Functor.map_comp, Functor.ofSequence_map_homOfLE_succ, pow_succ', ← ih]
      rfl
  have hS : ∀ n j, (S ^ n) (Finsupp.single (n + j) (1 : ℚ)) = Finsupp.single j 1 := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      have h1 : S (Finsupp.single (n + 1 + j) 1) = Finsupp.single (n + j) 1 := by
        simp [S, show n + 1 + j - 1 = n + j from by omega]
      rw [pow_succ, Module.End.mul_apply, h1, ih]
  have hS' : ∀ n i, i < n → (S ^ n) (Finsupp.single i (1 : ℚ)) = 0 := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [pow_succ, Module.End.mul_apply]
      rcases i with _ | i
      · simp [S]
      · have h1 : S (Finsupp.single (i + 1) 1) = Finsupp.single i 1 := by simp [S]
        rw [h1, ih i (by omega)]
  have hz : ∀ (c : Cocone J) (m : ℕ), c.ι.app m = 0 := fun c m => by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun i b => ?_)
    have hw := (c.w (homOfLE (Nat.le_add_right m (i + 1)))).symm
    rw [hw]
    change (c.ι.app (m + (i + 1))).hom (F m (i + 1) (Finsupp.single i b)) = 0
    rw [← Finsupp.smul_single_one, map_smul, hF, hS' _ _ (Nat.lt_succ_self i), smul_zero]
    exact map_zero _
  let c : Cocone J := ⟨ModuleCat.of ℚ PUnit, { app := fun _ => 0 }⟩
  have hc : IsColimit c :=
    { desc := fun s => 0
      fac := fun s m => by rw [hz s m]; exact comp_zero
      uniq := fun s f _ => by
        ext ⟨⟩
        exact map_zero f.hom }
  have : IsFinitelyPresentable.{0} M := h.isFinitelyPresentable M
  obtain ⟨n, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (i := 0) (j := 0)
    (X := M) (𝟙 M) 0 (by rw [hz c 0]; exact comp_zero.trans comp_zero.symm)
  have e := congrArg (fun f : M ⟶ J.obj n => f.hom (Finsupp.single n (1 : ℚ)))
    ((Category.id_comp _).symm.trans (huv.trans zero_comp))
  have hu : u = homOfLE (Nat.zero_le n) := Subsingleton.elim _ _
  subst hu
  have hpow : ∀ q (hq : 0 + n = q) (u : (0 : ℕ) ⟶ q),
      ((J.map u).hom (Finsupp.single n (1 : ℚ)) : ℕ →₀ ℚ) = (S ^ n) (Finsupp.single n 1) := by
    intro q hq u
    subst hq
    rw [show u = homOfLE (Nat.le_add_right 0 n) from Subsingleton.elim _ _, ← hF 0 n]
    rfl
  have h2 : (S ^ n) (Finsupp.single (n + 0) (1 : ℚ)) = 0 :=
    (hpow n (zero_add n) _).symm.trans e
  rw [hS n 0] at h2
  exact one_ne_zero (Finsupp.single_eq_zero.1 h2)

end GradedVectorSpaces

/-! ### The lines inside graded vector spaces -/

section Lines

open VecG groupCohomology

/-- Example ((M1) for a coend outside the category). For the lines of the complex super vector
spaces, the objects with at most one basis vector, and the identity twist, the axioms hold:
the coend is not isomorphic to a line and its quotient by the annihilator of the pairing is
the unit object, a line, with the sum of the coordinates as projection. -/
theorem satisfiesTwoModularAxioms_lines_sVec :
    SatisfiesTwoModularAxioms (lines ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).ι
        (Iso.refl (𝟭 (lines ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).FullSubcategory))
        (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) (fun L => coendι L.obj)
        (coendPairing (sVecCocycle ℂ)) (coendSum ℂ (sVecCocycle ℂ)) ∧
      ¬ (lines ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).ι.essImage
        (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
  ⟨satisfiesTwoModularAxioms_refl_iff.2 ⟨(isPairingCokernel_lines_iff _).2
      (isPairingCokernel_coendSum _ pairingScalar_sVecCocycle), essImage_lines_ι_unit⟩,
    not_essImage_lines_ι_coendObj⟩

/-- Non-example ( fails). For the lines of the toric code with the restriction of its twist
the axioms fail, whatever the projection: the pairing has annihilator zero, so that the
quotient is the coend, with four basis vectors, which is not isomorphic to a line. -/
theorem not_satisfiesTwoModularAxioms_lines_toric
    {f : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))}
    (π : coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) ⟶ f) :
    ¬ SatisfiesTwoModularAxioms (lines ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))).ι
      (linesAut (toricCocycle ℂ) (twist (toricCocycle ℂ)))
      (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) (fun L => coendι L.obj)
      (coendPairing (toricCocycle ℂ)) π := by
  intro h
  obtain ⟨hπ, hf, -⟩ := satisfiesTwoModularAxioms_iff_forall.1 h
  have hnd := eq_zero_of_sum_mul_pairingScalar_toricCocycle (k := ℂ) two_ne_zero
  obtain ⟨e, -⟩ := ((isPairingCokernel_lines_iff _).1 hπ).exists_iso
    (isPairingCokernel_id _ hnd)
  exact not_essImage_lines_ι_coendObj (Functor.essImage.ofIso e hf)

end Lines

end TwoModularSanity

end TensorCat
