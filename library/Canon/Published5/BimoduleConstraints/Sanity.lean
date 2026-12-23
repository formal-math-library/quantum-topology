/-
Tests for the constraints of the composition of bimodule categories.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.Constraints
import Canon.Lemmas.BraidedDualizability.TwoCells.Pentagon
import Canon.Lemmas.BraidedDualizability.TwoCells.Triangle
import Canon.Lemmas.BraidedDualizability.TwoCells.Unitors
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.Links5.InducedClass
import Canon.Lemmas.Links5.TwistedPresentation
import Canon.PrTensor.InducedFunctor.Sanity
import Canon.Published5.BimoduleConstraints
import Canon.TensorCat.BimoduleAssociator.Sanity

/-!
# Tests for the constraints of the composition of bimodule categories

* `Published5.bimodAssociator_hom_eq_iff`, `Published5.bimodLeftUnitor_hom_eq_iff`,
  `Published5.bimodRightUnitor_hom_eq_iff`: each constraint is determined by its values on pure
  tensors.
* `Published5.bimodLeftUnitor_eq_refl_iff`, `Published5.bimodRightUnitor_eq_refl_iff`: the unit
  constraint is the identity for the presentations that the library calls unit constraints.
* `Published5.bimodAssociator_naturality`, `Published5.bimodLeftUnitor_naturality`,
  `Published5.bimodRightUnitor_naturality`: the constraints are natural.
* `Published5.bimodLeftUnitor_ofLeftAction`, `Published5.bimodRightUnitor_ofRightAction`,
  `Published5.bimodAssociator_ofLeftAction`, `Published5.bimodLeftUnitor_eq_bimodRightUnitor`:
  values.
* `Published5.toBimodClass_centeredAssociator`, `Published5.toBimodClass_centeredLeftUnitor`,
  `Published5.toBimodClass_centeredRightUnitor`: the constraints for centered bimodule categories
  are those for the underlying bimodule categories.
* `Published5.bimodAssociator_triangle`, `Published5.bimodAssociator_pentagon`,
  `Published5.BimodComposites.bicategory`, and the same for centered bimodule categories: the
  triangle, the pentagon and the bicategory with these constraints.
* `Published5.bimodAssociator_twistedLeft_ne`, `Published5.bimodLeftUnitor_twistedLeft_ne`,
  `Published5.bimodRightUnitor_twistedRight_ne`, and the same for centered bimodule categories: the
  constraints depend on the presentations of the composites.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor Published5Lemmas

open scoped MonoidalLeftAction MonoidalRightAction

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

open BraidedDualizability.TwoCells.Constraints (conj)

universe u

variable {k : Type u} [Field k]

section bimod

variable {A B C D : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C} {K K' : BimodCatB C D}
  {P P' : BimodCatB A C} {Q Q' : BimodCatB B D} {X X' Y Y' : BimodCatB A D} {Z Z' : BimodCatB A B}

/-- The associativity constraint is the class of a bimodule functor `a` exactly when `a` has
isomorphisms `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)` with the stated properties. -/
theorem bimodAssociator_hom_eq_iff (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) (a : X ⟶ Y) :
    (bimodAssociator cP cX cQ cY).hom = homMk a ↔
      TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor := by
  obtain ⟨a', ha', h⟩ := (Classical.choose_spec (existsUnique_bimodAssociator cP cX cQ cY)).1
  refine (Eq.congr_left h).trans (homMk_eq_iff.trans ⟨fun ⟨η⟩ => ?_, fun ha => ?_⟩)
  · exact ha'.of_iso ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩
  · exact nonempty_iso_of_isAssociator ha' ha

/-- The associativity constraint is natural in all three bimodule categories. -/
theorem bimodAssociator_naturality (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) (cP' : BimodCatB.Composite M' N' P')
    (cX' : BimodCatB.Composite P' K' X') (cQ' : BimodCatB.Composite N' K' Q')
    (cY' : BimodCatB.Composite M' Q' Y') (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatB A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (BimodCatB B C)) ⟶ ⟨N'⟩)
    (χ : (⟨K⟩ : HomotopyOneCategory (BimodCatB C D)) ⟶ ⟨K'⟩) :
    bimodInduced cX cX' (bimodInduced cP cP' φ ψ) χ ≫ (bimodAssociator cP' cX' cQ' cY').hom =
      (bimodAssociator cP cX cQ cY).hom ≫ bimodInduced cY cY' φ (bimodInduced cQ cQ' ψ χ) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨g, rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨h, rfl⟩ := Quotient.exists_rep χ
  obtain ⟨fg, h₁⟩ := BimodCatB.exists_isInducedFunctor cP cP' f g
  obtain ⟨fgh, h₂⟩ := BimodCatB.exists_isInducedFunctor cX cX' fg h
  obtain ⟨gh, h₃⟩ := BimodCatB.exists_isInducedFunctor cQ cQ' g h
  obtain ⟨fgh', h₄⟩ := BimodCatB.exists_isInducedFunctor cY cY' f gh
  obtain ⟨a, ha, e⟩ := (Classical.choose_spec (existsUnique_bimodAssociator cP cX cQ cY)).1
  obtain ⟨a', ha', e'⟩ := (Classical.choose_spec (existsUnique_bimodAssociator cP' cX' cQ' cY')).1
  have := Y'.isLocallyPresentable
  obtain ⟨η⟩ := BraidedDualizability.TwoCells.nonempty_iso_comp_of_isInducedFunctor
    cP.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct cX.bimoduleStructure.2
    cX'.bimoduleStructure.2 cY'.bimoduleStructure.2 P.leftAction_bilinear.1
    P.rightAction_bilinear.1 X.leftAction_bilinear.1 X.rightAction_bilinear.1
    Y'.leftAction_bilinear.1 Y'.rightAction_bilinear.1 ha ha' h₁ h₂ h₃ h₄
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (fgh ≫ a'))
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (a ≫ fgh'))
  have key : homMk (fgh ≫ a') = homMk (a ≫ fgh') :=
    homMk_eq_iff.2 ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩
  change bimodInduced cX cX' (bimodInduced cP cP' (homMk f) (homMk g)) (homMk h) ≫ _ =
    _ ≫ bimodInduced cY cY' (homMk f) (bimodInduced cQ cQ' (homMk g) (homMk h))
  rw [bimodInduced_homMk h₁, bimodInduced_homMk h₂, bimodInduced_homMk h₃, bimodInduced_homMk h₄]
  exact (congrArg (homMk fgh ≫ ·) e').trans (key.trans (congrArg (· ≫ homMk fgh') e).symm)

/-- If `Y` and `Y'` are both presented as `M ⊠ (N ⊠ K)`, the two associativity constraints differ by
the functor that the identities induce. -/
theorem bimodAssociator_hom_comp (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) (cY' : BimodCatB.Composite M Q Y') :
    (bimodAssociator cP cX cQ cY).hom ≫ bimodInduced cY cY' (𝟙 _) (𝟙 _) =
      (bimodAssociator cP cX cQ cY').hom := by
  have h := bimodAssociator_naturality cP cX cQ cY cP cX cQ cY' (𝟙 _) (𝟙 _) (𝟙 _)
  rw [bimodInduced_id, bimodInduced_id, bimodInduced_id, Category.id_comp] at h
  exact h.symm

/-- The left unit constraint is the class of a bimodule functor `f` exactly when `f` has
isomorphisms `f (a ⊠ m) ≅ a ⊙ₗ m` with the stated properties. -/
theorem bimodLeftUnitor_hom_eq_iff (c : BimodCatB.Composite (BimodCatB.regular A) M Z) (f : Z ⟶ M) :
    (bimodLeftUnitor c).hom = homMk f ↔ BimodCatB.IsInducedFunctor c
      (BimodCatB.Composite.ofLeftAction M) (𝟙 (BimodCatB.regular A)) (𝟙 M) f := by
  obtain ⟨f', hf', e⟩ := (Classical.choose_spec
    (existsUnique_bimodComparison c (BimodCatB.Composite.ofLeftAction M))).1
  exact (Eq.congr_left e).trans (eq_comm.trans (homMk_eq_iff.trans (hf'.iff_nonempty_iso f).symm))

/-- The right unit constraint is the class of a bimodule functor `f` exactly when `f` has
isomorphisms `f (m ⊠ b) ≅ m ⊙ᵣ b` with the stated properties. -/
theorem bimodRightUnitor_hom_eq_iff (c : BimodCatB.Composite M (BimodCatB.regular B) Z)
    (f : Z ⟶ M) : (bimodRightUnitor c).hom = homMk f ↔ BimodCatB.IsInducedFunctor c
      (BimodCatB.Composite.ofRightAction M) (𝟙 M) (𝟙 (BimodCatB.regular B)) f := by
  obtain ⟨f', hf', e⟩ := (Classical.choose_spec
    (existsUnique_bimodComparison c (BimodCatB.Composite.ofRightAction M))).1
  exact (Eq.congr_left e).trans (eq_comm.trans (homMk_eq_iff.trans (hf'.iff_nonempty_iso f).symm))

/-- The left unit constraint is induced by the identity functors. -/
theorem bimodLeftUnitor_hom (c : BimodCatB.Composite (BimodCatB.regular A) M Z) :
    (bimodLeftUnitor c).hom =
      bimodInduced c (BimodCatB.Composite.ofLeftAction M) (𝟙 _) (𝟙 _) := by
  obtain ⟨f, hf, e⟩ := (Classical.choose_spec
    (existsUnique_bimodComparison c (BimodCatB.Composite.ofLeftAction M))).1
  exact e.trans (bimodInduced_homMk hf).symm

/-- The right unit constraint is induced by the identity functors. -/
theorem bimodRightUnitor_hom (c : BimodCatB.Composite M (BimodCatB.regular B) Z) :
    (bimodRightUnitor c).hom =
      bimodInduced c (BimodCatB.Composite.ofRightAction M) (𝟙 _) (𝟙 _) := by
  obtain ⟨f, hf, e⟩ := (Classical.choose_spec
    (existsUnique_bimodComparison c (BimodCatB.Composite.ofRightAction M))).1
  exact e.trans (bimodInduced_homMk hf).symm

/-- The left unit constraint is natural. -/
theorem bimodLeftUnitor_naturality (c : BimodCatB.Composite (BimodCatB.regular A) M Z)
    (c' : BimodCatB.Composite (BimodCatB.regular A) M' Z')
    (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatB A B)) ⟶ ⟨M'⟩) :
    bimodInduced c c' (𝟙 _) φ ≫ (bimodLeftUnitor c').hom = (bimodLeftUnitor c).hom ≫ φ := by
  have h : bimodInduced (BimodCatB.Composite.ofLeftAction M) (BimodCatB.Composite.ofLeftAction M')
      (𝟙 _) φ = φ := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
    exact bimodInduced_homMk (BimodCatB.isInducedFunctor_ofLeftAction f)
  rw [bimodLeftUnitor_hom, bimodLeftUnitor_hom, ← bimodInduced_comp]
  nth_rewrite 2 [← h]
  rw [← bimodInduced_comp]
  simp only [Category.comp_id, Category.id_comp]

/-- The right unit constraint is natural. -/
theorem bimodRightUnitor_naturality (c : BimodCatB.Composite M (BimodCatB.regular B) Z)
    (c' : BimodCatB.Composite M' (BimodCatB.regular B) Z')
    (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatB A B)) ⟶ ⟨M'⟩) :
    bimodInduced c c' φ (𝟙 _) ≫ (bimodRightUnitor c').hom = (bimodRightUnitor c).hom ≫ φ := by
  have h : bimodInduced (BimodCatB.Composite.ofRightAction M)
      (BimodCatB.Composite.ofRightAction M') φ (𝟙 _) = φ := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
    exact bimodInduced_homMk (BimodCatB.isInducedFunctor_ofRightAction f)
  rw [bimodRightUnitor_hom, bimodRightUnitor_hom, ← bimodInduced_comp]
  nth_rewrite 2 [← h]
  rw [← bimodInduced_comp]
  simp only [Category.comp_id, Category.id_comp]

/-- The inverse of the left unit constraint is the functor that the identities induce from the
presentation by the left action. -/
theorem homMk_comp_bimodLeftUnitor {c : BimodCatB.Composite (BimodCatB.regular A) M Z} {f : M ⟶ Z}
    (h : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofLeftAction M) c
      (𝟙 (BimodCatB.regular A)) (𝟙 M) f) : homMk f ≫ (bimodLeftUnitor c).hom = 𝟙 _ := by
  rw [bimodLeftUnitor_hom, ← bimodInduced_homMk h]
  exact bimodInduced_id_comp _ _

/-- The inverse of the right unit constraint is the functor that the identities induce from the
presentation by the right action. -/
theorem homMk_comp_bimodRightUnitor {c : BimodCatB.Composite M (BimodCatB.regular B) Z} {f : M ⟶ Z}
    (h : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofRightAction M) c (𝟙 M)
      (𝟙 (BimodCatB.regular B)) f) : homMk f ≫ (bimodRightUnitor c).hom = 𝟙 _ := by
  rw [bimodRightUnitor_hom, ← bimodInduced_homMk h]
  exact bimodInduced_id_comp _ _

/-- The left unit constraint for a presentation of `M` itself as `A ⊠ M` is the identity exactly
when the presentation is the left unit constraint in the sense of
`BraidedDualizability.IsLeftUnitBimodComposite`: there are isomorphisms `a ⊠ m ≅ a ⊙ₗ m`. -/
theorem bimodLeftUnitor_eq_refl_iff (c : BimodCatB.Composite (BimodCatB.regular A) M M) :
    bimodLeftUnitor c = Iso.refl _ ↔ BraidedDualizability.IsLeftUnitBimodComposite c := by
  have hl := BraidedDualizability.isLeftUnitBimodComposite_ofLeftAction M
  refine (Iso.ext_iff.trans (bimodLeftUnitor_hom_eq_iff c (𝟙 M))).trans ⟨fun h => ?_, fun h =>
    BraidedDualizability.isInducedFunctor_of_isLeftUnit h hl (𝟙 M)⟩
  obtain ⟨ℓ, ℓ₁, ℓ₂, ℓb, ℓl, ℓr⟩ := BraidedDualizability.TwoCells.exists_iso_of_isLeftUnit hl h
  refine ⟨ℓ, fun {a a' m m'} f g => ?_, ℓb, fun a' a m => ?_, fun a m b => ?_⟩
  · refine (congrArg (_ ≫ ·) (ℓ₂ a' g)).trans ((Category.assoc _ _ _).symm.trans ?_)
    rw [MonoidalLeftAction.actionHom_def]
    exact (congrArg (· ≫ _) (ℓ₁ f m)).trans (Category.assoc _ _ _)
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans (ℓl a' a m)
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans (ℓr a m b)

/-- The right unit constraint for a presentation of `M` itself as `M ⊠ B` is the identity exactly
when the presentation is the right unit constraint in the sense of
`BraidedDualizability.IsRightUnitBimodComposite`: there are isomorphisms `m ⊠ b ≅ m ⊙ᵣ b`. -/
theorem bimodRightUnitor_eq_refl_iff (c : BimodCatB.Composite M (BimodCatB.regular B) M) :
    bimodRightUnitor c = Iso.refl _ ↔ BraidedDualizability.IsRightUnitBimodComposite c := by
  have hr := BraidedDualizability.isRightUnitBimodComposite_ofRightAction M
  refine (Iso.ext_iff.trans (bimodRightUnitor_hom_eq_iff c (𝟙 M))).trans ⟨fun h => ?_, fun h =>
    BraidedDualizability.isInducedFunctor_of_isRightUnit h hr (𝟙 M)⟩
  obtain ⟨ν, ν₁, ν₂, νb, νl, νr⟩ := BraidedDualizability.TwoCells.exists_iso_of_isRightUnit hr h
  refine ⟨ν, fun {m m' b b'} f g => ?_, νb, fun a m b => ?_, fun m b b' => ?_⟩
  · refine (congrArg (_ ≫ ·) (ν₂ m' g)).trans ((Category.assoc _ _ _).symm.trans ?_)
    rw [MonoidalRightAction.actionHom_def]
    exact (congrArg (· ≫ _) (ν₁ f b)).trans (Category.assoc _ _ _)
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans (νl a m b)
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans (νr m b b')

/-- When the left action itself presents `M` as `A ⊠ M`, the left unit constraint is the
identity. -/
theorem bimodLeftUnitor_ofLeftAction (M : BimodCatB A B) :
    bimodLeftUnitor (BimodCatB.Composite.ofLeftAction M) = Iso.refl _ :=
  Iso.ext ((bimodLeftUnitor_hom _).trans (bimodInduced_id _))

/-- When the right action itself presents `M` as `M ⊠ B`, the right unit constraint is the
identity. -/
theorem bimodRightUnitor_ofRightAction (M : BimodCatB A B) :
    bimodRightUnitor (BimodCatB.Composite.ofRightAction M) = Iso.refl _ :=
  Iso.ext ((bimodRightUnitor_hom _).trans (bimodInduced_id _))

/-- For the presentations by the left action of `A`, the associativity constraint
`(A ⊠ A) ⊠ M ≅ A ⊠ (A ⊠ M)` is the identity. -/
theorem bimodAssociator_ofLeftAction (M : BimodCatB A B) :
    bimodAssociator (BimodCatB.Composite.ofLeftAction (BimodCatB.regular A))
      (BimodCatB.Composite.ofLeftAction M) (BimodCatB.Composite.ofLeftAction M)
      (BimodCatB.Composite.ofLeftAction M) = Iso.refl _ :=
  Iso.ext ((bimodAssociator_hom_eq_iff _ _ _ _ (𝟙 M)).2 (TensorCat.isAssociator_ofLeftAction _ _))

/-- The two unit constraints of a composite of the regular bimodule category with itself agree. -/
theorem bimodLeftUnitor_eq_bimodRightUnitor {R : BimodCatB A A}
    (c : BimodCatB.Composite (BimodCatB.regular A) (BimodCatB.regular A) R) :
    bimodLeftUnitor c = bimodRightUnitor c := by
  have h : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofLeftAction (BimodCatB.regular A))
      (BimodCatB.Composite.ofRightAction (BimodCatB.regular A)) (𝟙 (BimodCatB.regular A))
      (𝟙 (BimodCatB.regular A)) (𝟙 (BimodCatB.regular A)) := by
    have h : ∀ a b d : A.carrier,
        ((α_ a b d).hom ≫ 𝟙 _ ≫ a ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ d ≫ (α_ a b d).hom) ∧
          ((α_ a b d).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d = 𝟙 _ ≫ a ◁ 𝟙 _ ≫ (α_ a b d).inv) := fun a b d => by
      constructor <;> simp
    exact ⟨fun _ _ => Iso.refl _,
      fun {_ _ _ _} f g => (Category.comp_id _).trans (Category.id_comp _).symm,
      fun a b d => (h a b d).1, fun a b d => (h a b d).1, fun a b d => (h a b d).2⟩
  have e := (bimodInduced_comp c _ _ (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)).trans
    (congrArg (bimodInduced c _ (𝟙 _) (𝟙 _) ≫ ·) (bimodInduced_homMk h))
  refine Iso.ext ((bimodLeftUnitor_hom c).trans (Eq.trans ?_ (bimodRightUnitor_hom c).symm))
  rw [Category.comp_id] at e
  exact (Category.comp_id _).symm.trans e.symm

/-- The triangle: the associativity constraint, followed by the left unit constraint on the second
factor, is the right unit constraint on the first factor. -/
theorem bimodAssociator_triangle {R : BimodCatB A B} {S : BimodCatB B C} {V W T : BimodCatB A C}
    (cR : BimodCatB.Composite M (BimodCatB.regular B) R) (cV : BimodCatB.Composite R N V)
    (cS : BimodCatB.Composite (BimodCatB.regular B) N S) (cW : BimodCatB.Composite M S W)
    (cT : BimodCatB.Composite M N T) :
    (bimodAssociator cR cV cS cW).hom ≫ bimodInduced cW cT (𝟙 _) (bimodLeftUnitor cS).hom =
      bimodInduced cV cT (bimodRightUnitor cR).hom (𝟙 _) := by
  obtain ⟨a, ha, e⟩ := (Classical.choose_spec (existsUnique_bimodAssociator cR cV cS cW)).1
  obtain ⟨l, hl, el⟩ := (Classical.choose_spec
    (existsUnique_bimodComparison cS (BimodCatB.Composite.ofLeftAction N))).1
  obtain ⟨r, hr, er⟩ := (Classical.choose_spec
    (existsUnique_bimodComparison cR (BimodCatB.Composite.ofRightAction M))).1
  obtain ⟨g, h₁⟩ := BimodCatB.exists_isInducedFunctor cV cT r (𝟙 N)
  obtain ⟨h, h₂⟩ := BimodCatB.exists_isInducedFunctor cW cT (𝟙 M) l
  have key : homMk (a ≫ h) = homMk g := homMk_eq_iff.2
    (BraidedDualizability.TwoCells.nonempty_iso_bimodAssociator_triangle cR cV cS cW cT ha
      (BraidedDualizability.isRightUnitBimodComposite_ofRightAction _)
      (BraidedDualizability.isLeftUnitBimodComposite_ofLeftAction _) hr hl h₁ h₂)
  have e₁ : bimodInduced cV cT (bimodRightUnitor cR).hom (𝟙 _) = homMk g :=
    (congrArg (bimodInduced cV cT · (𝟙 _)) er).trans (bimodInduced_homMk h₁)
  have e₂ : bimodInduced cW cT (𝟙 _) (bimodLeftUnitor cS).hom = homMk h :=
    (congrArg (bimodInduced cW cT (𝟙 _)) el).trans (bimodInduced_homMk h₂)
  rw [e₁, e₂]
  exact (congrArg (· ≫ homMk h) e).trans key

/-- The pentagon: the two ways of moving the brackets of four bimodule categories from the left to
the right agree. -/
theorem bimodAssociator_pentagon {E : TensCat k} {L : BimodCatB D E}
    {MN : BimodCatB A C} {MNK MNK' : BimodCatB A D} {NK : BimodCatB B D} {KL : BimodCatB C E}
    {NKL NKL' : BimodCatB B E} {U U' V W W' : BimodCatB A E} (cMN : BimodCatB.Composite M N MN)
    (cMNK : BimodCatB.Composite MN K MNK) (cW : BimodCatB.Composite MNK L W)
    (cNK : BimodCatB.Composite N K NK) (cMNK' : BimodCatB.Composite M NK MNK')
    (cW' : BimodCatB.Composite MNK' L W') (cNKL : BimodCatB.Composite NK L NKL)
    (cU : BimodCatB.Composite M NKL U) (cKL : BimodCatB.Composite K L KL)
    (cV : BimodCatB.Composite MN KL V) (cNKL' : BimodCatB.Composite N KL NKL')
    (cU' : BimodCatB.Composite M NKL' U') :
    bimodInduced cW cW' (bimodAssociator cMN cMNK cNK cMNK').hom (𝟙 _) ≫
        (bimodAssociator cMNK' cW' cNKL cU).hom ≫
          bimodInduced cU cU' (𝟙 _) (bimodAssociator cNK cNKL cKL cNKL').hom =
      (bimodAssociator cMNK cW cKL cV).hom ≫ (bimodAssociator cMN cV cNKL' cU').hom := by
  obtain ⟨a₁, ha₁, e₁⟩ := (Classical.choose_spec (existsUnique_bimodAssociator cMNK cW cKL cV)).1
  obtain ⟨a₂, ha₂, e₂⟩ :=
    (Classical.choose_spec (existsUnique_bimodAssociator cMN cV cNKL' cU')).1
  obtain ⟨a₃, ha₃, e₃⟩ :=
    (Classical.choose_spec (existsUnique_bimodAssociator cMN cMNK cNK cMNK')).1
  obtain ⟨b₂, hb₂, e₄⟩ :=
    (Classical.choose_spec (existsUnique_bimodAssociator cMNK' cW' cNKL cU)).1
  obtain ⟨a₄, ha₄, e₅⟩ :=
    (Classical.choose_spec (existsUnique_bimodAssociator cNK cNKL cKL cNKL')).1
  obtain ⟨b₁, hb₁⟩ := BimodCatB.exists_isInducedFunctor cW cW' a₃ (𝟙 L)
  obtain ⟨b₃, hb₃⟩ := BimodCatB.exists_isInducedFunctor cU cU' (𝟙 M) a₄
  have key : homMk (a₁ ≫ a₂) = homMk (b₁ ≫ b₂ ≫ b₃) := homMk_eq_iff.2
    (BraidedDualizability.TwoCells.nonempty_iso_bimodAssociator_pentagon cMN cMNK cW cNK cMNK' cW'
      cNKL cU cKL cV cNKL' cU' ha₁ ha₂ ha₃ hb₁ hb₂ ha₄ hb₃)
  have h₁ : bimodInduced cW cW' (bimodAssociator cMN cMNK cNK cMNK').hom (𝟙 _) = homMk b₁ :=
    (congrArg (bimodInduced cW cW' · (𝟙 _)) e₃).trans (bimodInduced_homMk hb₁)
  have h₃ : bimodInduced cU cU' (𝟙 _) (bimodAssociator cNK cNKL cKL cNKL').hom = homMk b₃ :=
    (congrArg (bimodInduced cU cU' (𝟙 _)) e₅).trans (bimodInduced_homMk hb₃)
  rw [h₁, h₃]
  exact (congrArg (fun t => homMk b₁ ≫ t ≫ homMk b₃) e₄).trans
    (key.symm.trans (congrArg₂ (· ≫ ·) e₁ e₂).symm)

end bimod

section centered

variable {A B : BrTensCat k} {C D E F : CentralAlg A B} {M M' : CenteredBimod C D}
  {N N' : CenteredBimod D E} {K K' : CenteredBimod E F} {P P' : CenteredBimod C E}
  {Q Q' : CenteredBimod D F} {X X' Y Y' : CenteredBimod C F} {Z Z' : CenteredBimod C D}

/-- The associativity constraint of centered bimodule categories is that of the underlying bimodule
categories. -/
theorem toBimodClass_centeredAssociator (cP : CenteredBimod.Composite M N P)
    (cX : CenteredBimod.Composite P K X) (cQ : CenteredBimod.Composite N K Q)
    (cY : CenteredBimod.Composite M Q Y) :
    toBimodClass (centeredAssociator cP cX cQ cY).hom =
      (bimodAssociator cP.toComposite cX.toComposite cQ.toComposite cY.toComposite).hom := by
  obtain ⟨a, ha, e⟩ := (Classical.choose_spec (existsUnique_centeredAssociator cP cX cQ cY)).1
  exact (congrArg toBimodClass e).trans ((bimodAssociator_hom_eq_iff _ _ _ _ a.toHom).2 ha).symm

/-- The left unit constraint of centered bimodule categories is that of the underlying bimodule
categories. -/
theorem toBimodClass_centeredLeftUnitor
    (c : CenteredBimod.Composite (CenteredBimod.regular C) M Z) :
    toBimodClass (centeredLeftUnitor c).hom = (bimodLeftUnitor c.toComposite).hom := by
  obtain ⟨f, hf, e⟩ := (Classical.choose_spec
    (existsUnique_centeredComparison c (CenteredBimod.Composite.ofLeftAction M))).1
  exact (congrArg toBimodClass e).trans
    ((bimodLeftUnitor_hom c.toComposite).trans (bimodInduced_homMk hf)).symm

/-- The right unit constraint of centered bimodule categories is that of the underlying bimodule
categories. -/
theorem toBimodClass_centeredRightUnitor
    (c : CenteredBimod.Composite M (CenteredBimod.regular D) Z) :
    toBimodClass (centeredRightUnitor c).hom = (bimodRightUnitor c.toComposite).hom := by
  obtain ⟨f, hf, e⟩ := (Classical.choose_spec
    (existsUnique_centeredComparison c (CenteredBimod.Composite.ofRightAction M))).1
  exact (congrArg toBimodClass e).trans
    ((bimodRightUnitor_hom c.toComposite).trans (bimodInduced_homMk hf)).symm

/-- The associativity constraint is the class of a centered bimodule functor `a` exactly when `a`
has isomorphisms `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)` with the stated properties. -/
theorem centeredAssociator_hom_eq_iff (cP : CenteredBimod.Composite M N P)
    (cX : CenteredBimod.Composite P K X) (cQ : CenteredBimod.Composite N K Q)
    (cY : CenteredBimod.Composite M Q Y) (a : X ⟶ Y) :
    (centeredAssociator cP cX cQ cY).hom = homMk a ↔
      TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
        cQ.toComposite.functor cY.toComposite.functor a.toHom.toBimoduleFunctor :=
  toBimodClass_injective.eq_iff.symm.trans
    ((Eq.congr_left (toBimodClass_centeredAssociator cP cX cQ cY)).trans
      (bimodAssociator_hom_eq_iff _ _ _ _ a.toHom))

/-- The associativity constraint is natural in all three centered bimodule categories. -/
theorem centeredAssociator_naturality (cP : CenteredBimod.Composite M N P)
    (cX : CenteredBimod.Composite P K X) (cQ : CenteredBimod.Composite N K Q)
    (cY : CenteredBimod.Composite M Q Y) (cP' : CenteredBimod.Composite M' N' P')
    (cX' : CenteredBimod.Composite P' K' X') (cQ' : CenteredBimod.Composite N' K' Q')
    (cY' : CenteredBimod.Composite M' Q' Y')
    (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (CenteredBimod D E)) ⟶ ⟨N'⟩)
    (χ : (⟨K⟩ : HomotopyOneCategory (CenteredBimod E F)) ⟶ ⟨K'⟩) :
    centeredInduced cX cX' (centeredInduced cP cP' φ ψ) χ ≫
        (centeredAssociator cP' cX' cQ' cY').hom =
      (centeredAssociator cP cX cQ cY).hom ≫
        centeredInduced cY cY' φ (centeredInduced cQ cQ' ψ χ) :=
  toBimodClass_injective (by
    simp only [toBimodClass_comp, toBimodClass_centeredInduced, toBimodClass_centeredAssociator]
    exact bimodAssociator_naturality _ _ _ _ _ _ _ _ _ _ _)

/-- The left unit constraint is natural. -/
theorem centeredLeftUnitor_naturality
    (c : CenteredBimod.Composite (CenteredBimod.regular C) M Z)
    (c' : CenteredBimod.Composite (CenteredBimod.regular C) M' Z')
    (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩) :
    centeredInduced c c' (𝟙 _) φ ≫ (centeredLeftUnitor c').hom =
      (centeredLeftUnitor c).hom ≫ φ :=
  toBimodClass_injective (by
    simp only [toBimodClass_comp, toBimodClass_centeredInduced, toBimodClass_centeredLeftUnitor]
    exact bimodLeftUnitor_naturality _ _ _)

/-- The right unit constraint is natural. -/
theorem centeredRightUnitor_naturality
    (c : CenteredBimod.Composite M (CenteredBimod.regular D) Z)
    (c' : CenteredBimod.Composite M' (CenteredBimod.regular D) Z')
    (φ : (⟨M⟩ : HomotopyOneCategory (CenteredBimod C D)) ⟶ ⟨M'⟩) :
    centeredInduced c c' φ (𝟙 _) ≫ (centeredRightUnitor c').hom =
      (centeredRightUnitor c).hom ≫ φ :=
  toBimodClass_injective (by
    simp only [toBimodClass_comp, toBimodClass_centeredInduced, toBimodClass_centeredRightUnitor]
    exact bimodRightUnitor_naturality _ _ _)

/-- The triangle: the associativity constraint, followed by the left unit constraint on the second
factor, is the right unit constraint on the first factor. -/
theorem centeredAssociator_triangle {R : CenteredBimod C D} {S : CenteredBimod D E}
    {V W T : CenteredBimod C E} (cR : CenteredBimod.Composite M (CenteredBimod.regular D) R)
    (cV : CenteredBimod.Composite R N V)
    (cS : CenteredBimod.Composite (CenteredBimod.regular D) N S)
    (cW : CenteredBimod.Composite M S W) (cT : CenteredBimod.Composite M N T) :
    (centeredAssociator cR cV cS cW).hom ≫
        centeredInduced cW cT (𝟙 _) (centeredLeftUnitor cS).hom =
      centeredInduced cV cT (centeredRightUnitor cR).hom (𝟙 _) :=
  toBimodClass_injective (by
    simp only [toBimodClass_comp, toBimodClass_centeredInduced, toBimodClass_centeredAssociator,
      toBimodClass_centeredLeftUnitor, toBimodClass_centeredRightUnitor]
    exact bimodAssociator_triangle _ _ _ _ _)

/-- The pentagon: the two ways of moving the brackets of four centered bimodule categories from the
left to the right agree. -/
theorem centeredAssociator_pentagon {G : CentralAlg A B} {L : CenteredBimod F G}
    {MN : CenteredBimod C E} {MNK MNK' : CenteredBimod C F} {NK : CenteredBimod D F}
    {KL : CenteredBimod E G} {NKL NKL' : CenteredBimod D G} {U U' V W W' : CenteredBimod C G}
    (cMN : CenteredBimod.Composite M N MN) (cMNK : CenteredBimod.Composite MN K MNK)
    (cW : CenteredBimod.Composite MNK L W) (cNK : CenteredBimod.Composite N K NK)
    (cMNK' : CenteredBimod.Composite M NK MNK') (cW' : CenteredBimod.Composite MNK' L W')
    (cNKL : CenteredBimod.Composite NK L NKL) (cU : CenteredBimod.Composite M NKL U)
    (cKL : CenteredBimod.Composite K L KL) (cV : CenteredBimod.Composite MN KL V)
    (cNKL' : CenteredBimod.Composite N KL NKL') (cU' : CenteredBimod.Composite M NKL' U') :
    centeredInduced cW cW' (centeredAssociator cMN cMNK cNK cMNK').hom (𝟙 _) ≫
        (centeredAssociator cMNK' cW' cNKL cU).hom ≫
          centeredInduced cU cU' (𝟙 _) (centeredAssociator cNK cNKL cKL cNKL').hom =
      (centeredAssociator cMNK cW cKL cV).hom ≫ (centeredAssociator cMN cV cNKL' cU').hom :=
  toBimodClass_injective (by
    simp only [toBimodClass_comp, toBimodClass_centeredInduced, toBimodClass_centeredAssociator]
    exact bimodAssociator_pentagon _ _ _ _ _ _ _ _ _ _ _ _)

end centered

section twisted

variable (k) {G : Type} [CommGroup G] {g : G}

/-- For the presentation of the representations of `G` as a composite with themselves whose left
lineators are twisted by `g`, the left unit constraint is the inverse of the identity functor with
left lineator twisted by `g`. -/
theorem bimodLeftUnitor_twistedLeft (g : G) :
    homMk (PrTensorLemmas.repVectTwistedIdHom k g).toHom ≫
      (bimodLeftUnitor (twistedLeft k g).toComposite).hom = 𝟙 _ :=
  homMk_comp_bimodLeftUnitor (isInducedFunctor_twistedLeft k g)

/-- The same for the right unit constraint and right lineators. -/
theorem bimodRightUnitor_twistedRight (g : G) :
    homMk (PrTensorLemmas.repVectTwistedIdHomRight k g).toHom ≫
      (bimodRightUnitor (twistedRight k g).toComposite).hom = 𝟙 _ :=
  homMk_comp_bimodRightUnitor (isInducedFunctor_twistedRight k g)

/-- If the last of the four presentations has left lineators twisted by `g`, the associativity
constraint is the identity functor with left lineator twisted by `g`. -/
theorem bimodAssociator_twistedLeft (g : G) :
    (bimodAssociator (repTensor k G).toComposite (repTensor k G).toComposite
      (repTensor k G).toComposite (twistedLeft k g).toComposite).hom =
        homMk (PrTensorLemmas.repVectTwistedIdHom k g).toHom := by
  refine (bimodAssociator_hom_comp _ _ _ (repTensor k G).toComposite _).symm.trans ?_
  refine (congrArg₂ (· ≫ ·) (congrArg (·.hom)
    (bimodAssociator_ofLeftAction (repRegular k G).toBimodCatB))
      (bimodInduced_homMk (isInducedFunctor_twistedLeft k g))).trans (Category.id_comp _)

/-- The left unit constraint depends on the presentation: for `g ≠ 1` the twisted and the untwisted
presentation have different left unit constraints. -/
theorem bimodLeftUnitor_twistedLeft_ne (hg : g ≠ 1) :
    bimodLeftUnitor (twistedLeft k g).toComposite ≠
      bimodLeftUnitor (repTensor k G).toComposite := by
  intro h
  have e := (congrArg (fun i => homMk (PrTensorLemmas.repVectTwistedIdHom k g).toHom ≫ i.hom)
    (h.trans (bimodLeftUnitor_ofLeftAction _))).symm.trans (bimodLeftUnitor_twistedLeft k g)
  exact (BimodCatB.isEmpty_iso_repVectTwistedIdHom hg).elim
    (homMk_eq_iff.1 ((Category.comp_id _).symm.trans e)).some

/-- The right unit constraint depends on the presentation. -/
theorem bimodRightUnitor_twistedRight_ne (hg : g ≠ 1) :
    bimodRightUnitor (twistedRight k g).toComposite ≠
      bimodRightUnitor (BimodCatB.Composite.ofRightAction (repRegular k G).toBimodCatB) := by
  intro h
  have e := (congrArg (fun i => homMk (PrTensorLemmas.repVectTwistedIdHomRight k g).toHom ≫ i.hom)
    (h.trans (bimodRightUnitor_ofRightAction _))).symm.trans (bimodRightUnitor_twistedRight k g)
  exact BimodCatB.not_isInducedFunctor_repVectTwistedIdHomRight hg
    ((BimodCatB.isInducedFunctor_id_iff (BimodCatB.Composite.ofLeftAction _) _).2
      (homMk_eq_iff.1 ((Category.comp_id _).symm.trans e)))

/-- The associativity constraint depends on the presentations. -/
theorem bimodAssociator_twistedLeft_ne (hg : g ≠ 1) :
    bimodAssociator (repTensor k G).toComposite (repTensor k G).toComposite
        (repTensor k G).toComposite (twistedLeft k g).toComposite ≠
      bimodAssociator (repTensor k G).toComposite (repTensor k G).toComposite
        (repTensor k G).toComposite (repTensor k G).toComposite := by
  intro h
  have e := (bimodAssociator_twistedLeft k g).symm.trans
    (congrArg (·.hom) (h.trans (bimodAssociator_ofLeftAction _)))
  exact (BimodCatB.isEmpty_iso_repVectTwistedIdHom hg).elim (homMk_eq_iff.1 e).some

/-- The associativity constraint for centered bimodule categories depends on the presentations. -/
theorem centeredAssociator_twistedLeft_ne (hg : g ≠ 1) :
    centeredAssociator (repTensor k G) (repTensor k G) (repTensor k G) (twistedLeft k g) ≠
      centeredAssociator (repTensor k G) (repTensor k G) (repTensor k G) (repTensor k G) := fun h =>
  bimodAssociator_twistedLeft_ne k hg (Iso.ext ((toBimodClass_centeredAssociator _ _ _ _).symm.trans
    ((congrArg (fun i => toBimodClass i.hom) h).trans (toBimodClass_centeredAssociator _ _ _ _))))

/-- The left unit constraint for centered bimodule categories depends on the presentation. -/
theorem centeredLeftUnitor_twistedLeft_ne (hg : g ≠ 1) :
    centeredLeftUnitor (twistedLeft k g) ≠ centeredLeftUnitor (repTensor k G) := fun h =>
  bimodLeftUnitor_twistedLeft_ne k hg (Iso.ext ((toBimodClass_centeredLeftUnitor _).symm.trans
    ((congrArg (fun i => toBimodClass i.hom) h).trans (toBimodClass_centeredLeftUnitor _))))

/-- The right unit constraint for centered bimodule categories depends on the presentation. -/
theorem centeredRightUnitor_twistedRight_ne (hg : g ≠ 1) :
    centeredRightUnitor (twistedRight k g) ≠
      centeredRightUnitor (CenteredBimod.Composite.ofRightAction (repRegular k G)) := fun h =>
  bimodRightUnitor_twistedRight_ne k hg (Iso.ext ((toBimodClass_centeredRightUnitor _).symm.trans
    ((congrArg (fun i => toBimodClass i.hom) h).trans (toBimodClass_centeredRightUnitor _))))

end twisted

section bicategory

/-- A choice of a composite for each pair of composable bimodule categories between tensor
categories. -/
structure BimodComposites (k : Type u) [Field k] where
  /-- The chosen composite of `M` and `N`. -/
  obj {A B C : TensCat k} : BimodCatB A B → BimodCatB B C → BimodCatB A C
  /-- It is a relative tensor product of `M` and `N`. -/
  composite {A B C : TensCat k} (M : BimodCatB A B) (N : BimodCatB B C) :
    BimodCatB.Composite M N (obj M N)

/-- For each choice of composites, tensor categories, bimodule categories and isomorphism classes of
bimodule functors are a bicategory whose constraints are those of this file. -/
@[implicit_reducible]
noncomputable def BimodComposites.bicategory (c : BimodComposites k) : Bicategory (TensCat k) where
  Hom A B := HomotopyOneCategory (BimodCatB A B)
  id A := ⟨BimodCatB.regular A⟩
  comp M N := ⟨c.obj M.as N.as⟩
  homCategory A B := StatementNotions.HomotopyOneCategory.category
  whiskerLeft M N N' ψ := bimodInduced (c.composite M.as N.as) (c.composite M.as N'.as) (𝟙 _) ψ
  whiskerRight {_ _ _ M M'} φ N :=
    bimodInduced (c.composite M.as N.as) (c.composite M'.as N.as) φ (𝟙 _)
  associator M N K := bimodAssociator (c.composite M.as N.as) (c.composite _ K.as)
    (c.composite N.as K.as) (c.composite M.as _)
  leftUnitor M := bimodLeftUnitor (c.composite _ M.as)
  rightUnitor M := bimodRightUnitor (c.composite M.as _)
  whiskerLeft_id _ _ := bimodInduced_id _
  whiskerLeft_comp M N N' N'' ψ ψ' := by
    rw [← bimodInduced_comp, Category.comp_id]
  id_whiskerLeft φ := conj _ _ (bimodLeftUnitor_naturality _ _ φ)
  comp_whiskerLeft M N K K' χ := conj _ _ (by
    rw [← bimodAssociator_naturality, bimodInduced_id])
  id_whiskerRight _ _ := bimodInduced_id _
  comp_whiskerRight {_ _ _ M M' M''} φ φ' N := by
    rw [← bimodInduced_comp, Category.comp_id]
  whiskerRight_id φ := conj _ _ (bimodRightUnitor_naturality _ _ φ)
  whiskerRight_comp φ N K := (Iso.eq_inv_comp _).2 (by
    rw [bimodAssociator_naturality, bimodInduced_id])
  whisker_assoc M N N' ψ K := conj _ _ (bimodAssociator_naturality _ _ _ _ _ _ _ _ (𝟙 _) ψ (𝟙 _))
  whisker_exchange φ ψ := by
    simp only [← bimodInduced_comp, Category.comp_id, Category.id_comp]
  pentagon M N K L := bimodAssociator_pentagon _ _ _ _ _ _ _ _ _ _ _ _
  triangle M N := bimodAssociator_triangle _ _ _ _ _

/-- A choice of a composite for each pair of composable centered bimodule categories between central
algebras over `A` and `B`. -/
structure CenteredComposites (A B : BrTensCat k) where
  /-- The chosen composite of `M` and `N`. -/
  obj {C D E : CentralAlg A B} : CenteredBimod C D → CenteredBimod D E → CenteredBimod C E
  /-- It is a relative tensor product of `M` and `N`. -/
  composite {C D E : CentralAlg A B} (M : CenteredBimod C D) (N : CenteredBimod D E) :
    CenteredBimod.Composite M N (obj M N)

/-- For each choice of composites, the central algebras over `A` and `B`, the centered bimodule
categories and the isomorphism classes of centered bimodule functors are a bicategory whose
constraints are those of this file. -/
@[implicit_reducible]
noncomputable def CenteredComposites.bicategory {A B : BrTensCat k} (c : CenteredComposites A B) :
    Bicategory (CentralAlg A B) where
  Hom C D := HomotopyOneCategory (CenteredBimod C D)
  id C := ⟨CenteredBimod.regular C⟩
  comp M N := ⟨c.obj M.as N.as⟩
  homCategory C D := StatementNotions.HomotopyOneCategory.category
  whiskerLeft M N N' ψ := centeredInduced (c.composite M.as N.as) (c.composite M.as N'.as) (𝟙 _) ψ
  whiskerRight {_ _ _ M M'} φ N :=
    centeredInduced (c.composite M.as N.as) (c.composite M'.as N.as) φ (𝟙 _)
  associator M N K := centeredAssociator (c.composite M.as N.as) (c.composite _ K.as)
    (c.composite N.as K.as) (c.composite M.as _)
  leftUnitor M := centeredLeftUnitor (c.composite _ M.as)
  rightUnitor M := centeredRightUnitor (c.composite M.as _)
  whiskerLeft_id _ _ := centeredInduced_id _
  whiskerLeft_comp M N N' N'' ψ ψ' := by
    rw [← centeredInduced_comp, Category.comp_id]
  id_whiskerLeft φ := conj _ _ (centeredLeftUnitor_naturality _ _ φ)
  comp_whiskerLeft M N K K' χ := conj _ _ (by
    rw [← centeredAssociator_naturality, centeredInduced_id])
  id_whiskerRight _ _ := centeredInduced_id _
  comp_whiskerRight {_ _ _ M M' M''} φ φ' N := by
    rw [← centeredInduced_comp, Category.comp_id]
  whiskerRight_id φ := conj _ _ (centeredRightUnitor_naturality _ _ φ)
  whiskerRight_comp φ N K := (Iso.eq_inv_comp _).2 (by
    rw [centeredAssociator_naturality, centeredInduced_id])
  whisker_assoc M N N' ψ K := conj _ _ (centeredAssociator_naturality _ _ _ _ _ _ _ _ (𝟙 _) ψ (𝟙 _))
  whisker_exchange φ ψ := by
    simp only [← centeredInduced_comp, Category.comp_id, Category.id_comp]
  pentagon M N K L := centeredAssociator_pentagon _ _ _ _ _ _ _ _ _ _ _ _
  triangle M N := centeredAssociator_triangle _ _ _ _ _

end bicategory

end Published5
