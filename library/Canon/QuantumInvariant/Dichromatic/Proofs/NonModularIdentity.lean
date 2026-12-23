/-
The identity functor of a non-modular category does not give the Crane–Yetter invariant.
-/
import Canon.Bridge.Proofs.CraneYetter.NonModularPair
import Canon.Lemmas.TensorCat.PointedCyclicModular
import Canon.Lemmas.TensorCat.TwistPivotalDim
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.QuantumInvariant.Dichromatic.Proofs.Identity

/-!
# The identity functor of a non-modular category

For the trivially braided `ℤ/2`-graded vector spaces every coloured link has the value `1`, so
both colours of a link with dots give `2` to each component, and the transparent part of the
Kirby colour is all of it.  The dichromatic invariant of the identity functor is therefore `1`
for every manifold, while the Crane–Yetter invariant of `S¹ × S³` is `2`: the hypothesis of
`Dichromatic.isInvariant_id_iff_stateSum` that the category is modular cannot be dropped.

## Main results

* `Dichromatic.linkInvariant_id_gradedTwo`: every link has the value `1`.
* `Dichromatic.isInvariant_id_gradedTwo_iff`: the invariant of every manifold is `1`.
* `Dichromatic.exists_isInvariant_id_ne_stateSum`: the counterexample.
-/

noncomputable section

namespace Dichromatic

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.VecG ReshetikhinTuraev
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

/-- The trivially braided `ℤ/2`-graded complex vector spaces. -/
abbrev GradedTwo : Type 1 :=
  VecG ℂ (toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- The trivial twist of the graded spaces. -/
abbrev gradedTwist : 𝟭 GradedTwo ≅ 𝟭 GradedTwo :=
  twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)

/-- The simple class of a degree. -/
abbrev degreeClass : ZMod 2 ≃ SimpleClass GradedTwo :=
  Multiplicative.ofAdd.trans
    (simpleClassEquiv ℂ (toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))

theorem twist_app_gradedTwo (X : GradedTwo) : gradedTwist.hom.app X = 𝟙 X := by
  apply hom_ext
  intro i j
  rw [mat_twist_hom_app]
  exact (if_congr Iff.rfl rfl rfl).trans (mat_id_apply X i j).symm

theorem ribbonScalarDim_out_gradedTwo (a : SimpleClass GradedTwo) :
    ribbonScalarDim ℂ gradedTwist a.out = 1 := by
  obtain ⟨x, rfl⟩ := degreeClass.surjective a
  exact ribbonScalarDim_twist_out _ _

/-- Every coloured closed braid has the value `1`. -/
theorem endScalar_colouredTrace_gradedTwo [HasBiproduct fun a : SimpleClass GradedTwo => a.out]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (g : Component w → SimpleClass GradedTwo) :
    endScalar ℂ (braidClosureValue.colouredTrace gradedTwist
      (fun a : SimpleClass GradedTwo => a.out) w g) = 1 := by
  let V : ZMod 2 → GradedTwo := fun x => (degreeClass x).out
  have := IsLocallyFinite.hasFiniteBiproducts (k := ℂ) (C := GradedTwo)
  rw [colouredTrace_congr gradedTwist (fun a : SimpleClass GradedTwo => a.out) V w g
    (fun c => degreeClass.symm (g c)) fun c => by simp [V]]
  refine (endScalar_colouredTrace_of_cyclic (ξ := (1 : ℂ)) (isPremodular_twist _) (fun S hS => ?_)
    (fun x => SimpleClass.simple_out _) (fun S hS => ?_) (fun x y => ?_) (fun x => ?_)
    (one_pow _) (one_pow _) w _).trans (one_zpow _)
  · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
    rw [ribbonScalarDim, ← ribbonDim_eq_of_iso gradedTwist e]
    exact ribbonScalarDim_out_gradedTwo _
  · refine ⟨degreeClass.symm (SimpleClass.mk S), ?_, fun y ⟨e⟩ => ?_⟩
    · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
      exact ⟨e.symm ≪≫ eqToIso (by simp)⟩
    · rw [Equiv.eq_symm_apply, ← SimpleClass.mk_out (degreeClass y)]
      exact ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩)
  · obtain ⟨ex⟩ := nonempty_out_simpleClassEquiv_iso ℂ _ (Multiplicative.ofAdd x)
    obtain ⟨ey⟩ := nonempty_out_simpleClassEquiv_iso ℂ _ (Multiplicative.ofAdd y)
    obtain ⟨exy⟩ := nonempty_out_simpleClassEquiv_iso ℂ _ (Multiplicative.ofAdd (x + y))
    obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd y)
    exact ⟨(ex ⊗ᵢ ey) ≪≫ e ≪≫ exy.symm⟩
  · rw [one_pow]
    exact (endScalar_twist_out _ (Multiplicative.ofAdd x)).trans rfl

/-- The dimension of the category is `2`. -/
theorem premodularDim_gradedTwo : premodularDim ℂ gradedTwist = 2 := by
  rw [premodularDim_twist, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

/-- The transparent part of the Kirby colour is all of it. -/
theorem transparentDim_id_gradedTwo [PivotalCategoryB GradedTwo]
    (hdim : ∀ X : GradedTwo, PivotalCategoryB.scalarDim ℂ X = ribbonScalarDim ℂ gradedTwist X) :
    transparentDim ℂ gradedTwist (𝟭 GradedTwo) = 2 := by
  classical
  have : Finite (SimpleClass GradedTwo) := inferInstance
  have := Fintype.ofFinite (SimpleClass GradedTwo)
  have hsplit : ∀ (X : GradedTwo), Simple X → ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X := fun X _ f =>
    ((show IsSimpleObject ℂ X from
      IsLocallyFinite.bijective_algebraMap_end ℂ X).exists_smul_id_eq f).imp fun _ h => h.symm
  have h : ∀ a : SimpleClass GradedTwo,
      transparentPart ℂ (imageKirbyColour ℂ (𝟭 GradedTwo)) a *
        ribbonScalarDim ℂ gradedTwist a.out = 1 := fun a => by
    rw [transparentPart, if_pos ((VecG.mugerCenter_iff _).2 fun _ _ => one_mul 1), imageKirbyColour,
      finsum_eq_single _ a fun b hb => by
        rw [Functor.id_obj, SimpleClass.finrank_hom_out ℂ hsplit, if_neg (Ne.symm hb),
          Nat.cast_zero, mul_zero],
      Functor.id_obj, SimpleClass.finrank_hom_out ℂ hsplit, if_pos rfl, Nat.cast_one, mul_one, hdim,
      ribbonScalarDim_out_gradedTwo, mul_one]
  rw [transparentDim, finsum_congr h, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Fintype.card_congr degreeClass]
  simp

/-- The dimension of the Kirby colour is `2`. -/
theorem kirbyDim_gradedTwo [PivotalCategoryB GradedTwo]
    (hdim : ∀ X : GradedTwo, PivotalCategoryB.scalarDim ℂ X = ribbonScalarDim ℂ gradedTwist X) :
    kirbyDim ℂ GradedTwo = 2 := by
  rw [← premodularDim_gradedTwo, kirbyDim, premodularDim, if_pos (isPremodular_twist _),
    premodularDimAux]
  exact finsum_congr fun a => by rw [hdim]

/-- **Every link with dots has the value `1`.** -/
theorem linkInvariant_id_gradedTwo [PivotalCategoryB GradedTwo]
    (hdim : ∀ X : GradedTwo, PivotalCategoryB.scalarDim ℂ X = ribbonScalarDim ℂ gradedTwist X)
    [Fintype (SimpleClass GradedTwo)] [HasBiproduct (colour (C := GradedTwo) (𝟭 GradedTwo))]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    linkInvariant ℂ gradedTwist (𝟭 GradedTwo) w d = 1 := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts (k := ℂ) (C := GradedTwo)
  have hsum : braidClosureValue.kirbySum ℂ gradedTwist (fun a : SimpleClass GradedTwo => a.out) w =
      2 ^ Fintype.card (Component w) := by
    rw [braidClosureValue.kirbySum, Finset.sum_congr rfl fun g _ => by
      rw [endScalar_colouredTrace_gradedTwo w g, mul_one,
        Finset.prod_eq_one fun c _ => ribbonScalarDim_out_gradedTwo (g c)]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ← Fintype.card_congr degreeClass]
    simp
  rw [linkInvariant, kirbyEvaluation_id gradedTwist hdim w d, hsum, kirbyDim_gradedTwo hdim,
    premodularDim_gradedTwo, transparentDim_id_gradedTwo hdim,
    ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl d, ← sq, ← pow_mul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [← zpow_natCast (2 : ℂ) (2 * d.ncard), ← zpow_natCast, ← zpow_add₀ h2, ← zpow_sub₀ h2]
  convert zpow_zero (2 : ℂ) using 2
  push_cast
  ring

/-- The dichromatic invariant of the identity functor of the trivially braided graded spaces is
`1` on every closed connected oriented smooth four-manifold, and is nothing else. -/
theorem isInvariant_id_gradedTwo_iff (W : Type) [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] [CompactSpace W] [ConnectedSpace W]
    (o : Manifold.Orientation (𝓡 4) W) (z : ℂ) :
    letI : PivotalCategoryB GradedTwo := twistPivotal gradedTwist (isPremodular_twist _).2.1
    IsInvariant ℂ gradedTwist (𝟭 GradedTwo) W o z ↔ z = 1 := by
  have hC : IsPremodular ℂ gradedTwist := isPremodular_twist _
  let : PivotalCategoryB GradedTwo := twistPivotal gradedTwist hC.2.1
  have hdim : ∀ X : GradedTwo,
      PivotalCategoryB.scalarDim ℂ X = ribbonScalarDim ℂ gradedTwist X := fun X =>
    hC.2.scalarDim_twistPivotal ℂ X
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, -, -, -, n, w, m, L, e, d, he, hP, i₁, i₂, hb, rfl⟩
    obtain rfl := Subsingleton.elim i₁ i₂
    exact linkInvariant_id_gradedTwo hdim w _
  · rintro rfl
    classical
    have := hC.1
    have hS : ∀ X : GradedTwo, Simple X → IsSimpleObject ℂ X := fun X _ =>
      IsLocallyFinite.bijective_algebraMap_end ℂ X
    obtain ⟨m, L, d, hP⟩ := Kirby.exists_isDottedPresentation o
    obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
    have := IsLocallyFinite.hasFiniteBiproducts (k := ℂ) (C := GradedTwo)
    have : Finite (SimpleClass GradedTwo) := inferInstance
    have := Fintype.ofFinite (SimpleClass GradedTwo)
    exact ⟨{ hC.1, isSpherical_twistPivotal hC.2 with }, inferInstance, inferInstance,
      ⟨hC, isPivotalFunctor_id⟩, fun Y _ => twist_app_gradedTwo Y, hS, hS,
      kirbyDim_gradedTwo hdim ▸ two_ne_zero, premodularDim_gradedTwo ▸ two_ne_zero,
      transparentDim_id_gradedTwo hdim ▸ two_ne_zero, ModelWithCorners.Boundaryless.boundary_eq_empty,
      n, w, m, L, e, d, he, hP, this, this,
      inferInstance, (linkInvariant_id_gradedTwo hdim w _).symm⟩

/-- On a four-manifold of Euler characteristic zero on which every state sum of the trivially
braided graded spaces is `s`, their Crane–Yetter invariant is `s * 2` and nothing else. -/
theorem isCraneYetterInvariant_gradedTwo_iff {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    (o : Manifold.Orientation (𝓡 4) W) (hχ : AlgebraicTopology.eulerCharacteristic W = 0) {s : ℂ}
    (hs : ∀ (T : TriangulationB W) (t : ℂ), CraneYetter.IsStateSum ℂ gradedTwist W o T t → t = s)
    (z : ℂ) : HandleCalculus.IsCraneYetterInvariant ℂ gradedTwist W o z ↔ z = s * 2 := by
  constructor
  · rintro ⟨T, t, -, ht, rfl⟩
    rw [hs T t ht, hχ, premodularDim_gradedTwo, sub_zero, zpow_one]
  · rintro rfl
    obtain ⟨⟨T, hT⟩, hex⟩ := CraneYetter.Bridge.exists_isStateSum_vecGTrivial ℂ o
    obtain ⟨t, ht⟩ := hex T hT
    exact ⟨T, t, hT, ht, by rw [hs T t ht, hχ, premodularDim_gradedTwo, sub_zero, zpow_one]⟩

/-- **Without trivial Müger centre the identity functor does not give the Crane–Yetter
invariant.**  For a pre-modular category over `ℂ` and a closed connected oriented smooth
four-manifold the invariant of the identity functor is `1` and the Crane–Yetter invariant is
`2`, and neither has another value. -/
theorem exists_isInvariant_id_ne_stateSum :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ),
      letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
        (_ : CompactSpace W) (_ : ConnectedSpace W) (o : Manifold.Orientation (𝓡 4) W),
        (∀ z : ℂ, IsInvariant ℂ θ (𝟭 C) W o z ↔ z = 1) ∧
          ∀ z : ℂ, HandleCalculus.IsCraneYetterInvariant ℂ θ W o z ↔ z = 2 := by
  refine ⟨GradedTwo, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, gradedTwist, isPremodular_twist _, ?_⟩
  obtain ⟨W, _, _, _, _, _, _, _, o, -, hχ, hval⟩ :=
    CraneYetter.Bridge.exists_fourManifold_stateSum_eq_one ℂ
  refine ⟨W, _, inferInstance, inferInstance, _, inferInstance, inferInstance, inferInstance, o,
    fun z => isInvariant_id_gradedTwo_iff W o z, fun z => ?_⟩
  rw [isCraneYetterInvariant_gradedTwo_iff o hχ hval, one_mul]

end Dichromatic

end
