/-
Tests for the fourth k-invariant over the braided autoequivalences.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.BrauerPicard
import Canon.Lemmas.FurtherTheory.FourthInvariant.CyclicPhases
import Canon.Lemmas.FurtherTheory.FourthInvariant.LiftObstruction
import Canon.Lemmas.FurtherTheory.FourthInvariant.NonzeroClass
import Canon.Lemmas.FurtherTheory.FourthInvariant.PathFibration
import Canon.Lemmas.TensorCat.Picard.Nerve.RenameForget
import Canon.Lemmas.TensorCat.Picard.Nerve.ReversedBraiding
import Canon.TensorCat.Picard.FourthKInvariant.Witnesses.BrauerPicard
import Canon.TensorCat.Picard.LiftRealisation.Sanity

/-!
# Tests for `IsFourthKInvariant`

* The space: forgetting which flux sector a module category is, is a trivial Kan fibration from the
  nerve of the notion to that of the Picard 2-group for the reversed braiding, whose realisation is
  that of `picardSSet C hC`.  Its projection makes `BAut^br(C)` the 2-truncation: it is onto, lifts
  against the boundary of every simplex except in dimension four, and does not see the units that
  multiply associativity isomorphisms.
* The k-invariant: `BPic(C)` is the pullback of the path fibration over `K(k^×, 4)` along exactly one
  class.  A monoidal functor to `Aut^br(C)` lifts to `BPic(C)` exactly when the class pulls back to
  zero along it.
* The space `BBrPic(C)` of all invertible bimodule categories has exactly one k-invariant in the same
  sense, over any fusion category, and this class is its pullback along the inclusion of the module
  categories.  For the centre of a fusion category `D` the braided autoequivalences up to isomorphism
  are the invertible bimodule categories over `D` up to equivalence.
* Over a non-degenerate braided fusion category there are flux sectors of all braided
  autoequivalences with identifications of their products; any two choices are joined by
  equivalences carrying products to products, and they come from an isomorphism of the categorical
  groups `Aut^br(C)` and `Pic(C)`.  Identifications associate over every 3-simplex.  These choices
  are a section over the 3-skeleton, and the phases by which their pentagons fail compute the
  k-invariant.
* The pullback of the k-invariant along a symmetry is the fourth obstruction of the symmetry and
  decides the extensions; along the trivial one it is zero; over a degenerate category there is none.
* For the lines of `ℤ/3` and a lift of `(ℤ/3)²` it pulls back to the class of an explicit cocycle,
  not its own inverse.  For the lines of `ℤ/21` some class is not the k-invariant.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant.KInvariantSanity

open TensorCat CategoryTheory MonoidalCategory groupCohomology Simplicial Opposite

universe w t v₁ u₁

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

section Space

variable (hC : HasTrivialMugerCenter C.carrier)

/-- **The space is `BPic(C)`.**  Forgetting which flux sector a module category is, and exchanging the
factors of the products, is a trivial Kan fibration to the opposite of the nerve `picardSSet C hC`,
which has the same realisation. -/
theorem exists_trivialFibration :
    (∃ p : (sectorClass hC).sSet ⟶ (picardSSet C hC).op, SSet.modelCategoryQuillen.I.rlp p) ∧
      Nonempty (SSet.toTop.obj (picardSSet C hC).op ≅ SSet.toTop.obj (picardSSet C hC)) :=
  ⟨⟨BimodClass.forgetNames _ _ ≫ (picardSSetReversedIso hC).hom,
    MorphismProperty.comp_mem _ _ _ (BimodClass.rlp_forgetNames _ _)
      (MorphismProperty.of_isIso _ _)⟩, ⟨SSet.toTopOpIso.app _⟩⟩

/-- **`BAut^br(C)` is its 2-truncation**: the projection is a map of simplicial sets, is onto, and
lifts against the boundary of every simplex except in dimension four. -/
theorem exists_projection : ∃ p : (sectorClass hC).sSet ⟶
      SSet.uliftFunctor.{w + 2}.obj (classifyingSSet (BraidedAutGroupoid k C.carrier)),
    (∀ (n : ℕ) (x : (sectorClass hC).Simplex (Fin (n + 1))), p.app (op ⦋n⦌) x = ⟨projection x⟩) ∧
      (∀ n : ℕ, Function.Surjective (p.app (op ⦋n⦌))) ∧
        ∀ n ≠ 4, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet).Subcomplex).ι p :=
  ⟨projectionMap hC, fun _ _ => rfl, fun _ b => (surjective_projection b.down).imp
    fun _ h => congrArg ULift.up h, fun _ => hasLiftingProperty_projectionMap hC⟩

variable {hC} {ι : Type} [Preorder ι]

/-- It sends a flux sector of `F` to `F`, and a product of module categories that carries the
isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of the factors to those of the product, through an isomorphism of
the autoequivalences, to that isomorphism. -/
theorem projection_triangle (x : (sectorClass hC).Simplex ι) {i j l : ι} (p : i ≤ j) (q : j ≤ l)
    {e : (x.edge i j p).1 ⊗ (x.edge j l q).1 ⟶ (x.edge i l (p.trans q)).1}
    (he : (sectors hC).Carries (x.triangle p q) e) : (projection x).triangle p q = e :=
  (((sectors hC).existsUnique_carries (x.triangle p q)).choose_spec.2 e he).symm

/-- **The third homotopy group is `k^×`**: two 3-simplices with the same boundary differ by exactly
one unit, and the projection does not see it. -/
theorem existsUnique_scale {x y : (sectorClass hC).Simplex (Fin 4)} (h : ∀ i, x.face i = y.face i) :
    (∃! z, x.scale z = y) ∧ projection x = projection y := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  have h' := BimodClass.Simplex.existsUnique_scale h
  obtain ⟨z, rfl, -⟩ := id h'
  exact ⟨h', rfl⟩

end Space

section Choices

/-- **Flux sectors with identifications exist** over a non-degenerate braided fusion category, and
are unique up to equivalences that carry the identifications of their products to each other. -/
theorem exists_identifications_unique (hC : HasTrivialMugerCenter C.carrier) :
    (∃ S : AutSectors C, Nonempty S.Identifications) ∧
      ∀ {S S' : AutSectors C} (t : S.Identifications) (t' : S'.Identifications),
        ∃ Φ : ∀ F, (S.module F).revBimod ⟶ (S'.module F).revBimod,
          (∀ F, (Φ F).toFunctor.IsEquivalence) ∧
            ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''),
              (t.1 e).IsInduced (t'.1 e) (Φ F) (Φ F') (Φ F'') :=
  ⟨AutSectors.exists_identifications hC, fun t t' => t.exists_equivalence_isInduced t'⟩

/-- **The choices come from an isomorphism of the categorical groups** `Aut^br(C)` and `Pic(C)`: it
gives the sectors and the products that identify them, up to equivalence. -/
theorem exists_presentation {S : AutSectors C} (t : S.Identifications) :
    ∃ (p : AutSectors.PicardPresentation S.isNondegenerate.2)
      (Φ : ∀ F, (p.obj F).1.revBimod ⟶ (S.module F).revBimod),
      (∀ F, (Φ F).toFunctor.IsEquivalence) ∧
        ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''),
          (p.tensor F F').IsInduced (t.1 e) (Φ F) (Φ F') (p.map e ≫ Φ F'') :=
  t.exists_presentation

/-- **Identifications associate** over every 3-simplex of the nerve. -/
theorem nonempty_associators (S : AutSectors C) (t : S.Identifications) : Nonempty t.Associators :=
  t.nonempty_associators

end Choices

section KInvariant

/-- Outside the non-degenerate case no class is the k-invariant. -/
theorem not_isFourthKInvariant_of_degenerate (hC : ¬ HasTrivialMugerCenter C.carrier)
    (κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4) :
    ¬ IsFourthKInvariant C κ :=
  fun h => hC h.1

/-- **Any section over the 3-skeleton computes the k-invariant**: on each 4-simplex the pentagon of
its associativity isomorphisms fails by one phase, the phases are a cocycle, and the k-invariant is
its class. -/
theorem exists_cocycle_iff {S : AutSectors C} {t : S.Identifications} (a : t.Associators) :
    (∀ x, ∃! z, AutSectors.IsPhase a x z) ∧
      ∃ c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker,
        (∀ x, AutSectors.IsPhase a x (Additive.toMul (c.1 x))) ∧
          ∀ κ, IsFourthKInvariant C κ ↔ classifyingCohomology.mk c = κ := by
  obtain ⟨c, hc⟩ := AutSectors.exists_cocycle a
  exact ⟨AutSectors.existsUnique_phase a, c, hc,
    fun κ => ⟨fun h => (AutSectors.isFourthKInvariant hc).unique h,
      fun h => h ▸ AutSectors.isFourthKInvariant hc⟩⟩

variable (hC : HasTrivialMugerCenter C.carrier)

/-- **`BPic(C)` is the pullback of the path fibration** over `K(k^×, 4)`: a class is the k-invariant
exactly when there is a trivial Kan fibration over `BAut^br(C)`, the identity on `k^×`, from `BPic(C)`
to the pullback along a cocycle of that class. -/
theorem isFourthKInvariant_iff
    (κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4) :
    IsFourthKInvariant C κ ↔
      ∃ (c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker)
        (p : (sectorClass hC).sSet ⟶ pathPullback C c.1),
        classifyingCohomology.mk c = κ ∧
          p ≫ SSet.cocyclePullback.fst _ = projectionMap hC ∧
          (∀ (x : (sectorClass hC).Simplex (Fin 4)) (z : kˣ),
            (p.app (op ⦋3⦌) (x.scale z)).cochain (𝟙 _) =
              (p.app (op ⦋3⦌) x).cochain (𝟙 _) + Additive.ofMul z) ∧
          SSet.modelCategoryQuillen.I.rlp p :=
  isFourthKInvariant_iff_exists_rlp hC

/-- **It obstructs lifts to `BPic(C)`**: a monoidal functor to `Aut^br(C)` lifts exactly when the
k-invariant pulls back to zero along it. -/
theorem exists_lift_iff {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [IsCategoricalGroup K]
    {κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4}
    (hκ : IsFourthKInvariant C κ) (F : MonoidalFunctor K (BraidedAutGroupoid k C.carrier)) :
    (∃ l : ∀ {n : ℕ}, Simplex K (Fin (n + 1)) → (sectorClass hC).Simplex (Fin (n + 1)),
      (∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Simplex K (Fin (n + 1))),
        l (x.pullback f) = (l x).pullback _ f) ∧
      ∀ {n : ℕ} (x : Simplex K (Fin (n + 1))), projection (l x) = x.map F) ↔
    classifyingCohomology.map F (Additive kˣ) 4 κ = 0 :=
  hκ.exists_lift_iff hC F

include hC

/-- **The k-invariant is one class.** -/
theorem existsUnique_kInvariant : ∃! κ, IsFourthKInvariant C κ := by
  obtain ⟨κ, hκ⟩ := exists_isFourthKInvariant hC
  exact ⟨κ, hκ, fun κ' h => h.unique hκ⟩

/-- Its pullback is the fourth obstruction and decides whether a lift has an extension. -/
theorem pullback_obstructs {G : Type (max w t)} [Group G] [Finite G]
    {κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4}
    (hκ : IsFourthKInvariant C κ)
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) :
    IsFourthObstruction.{w, w, w + 1, t} L (kInvariantPullback.{w, w, w + 1, t} L κ) ∧
      (Nonempty (LiftedExtension L) ↔ kInvariantPullback.{w, w, w + 1, t} L κ = 0) := by
  obtain ⟨κ', hu, h⟩ := exists_kInvariant_obstructions (C := C) hC
  obtain rfl := (hu κ).1 hκ
  exact ⟨hκ.isFourthObstruction L, (h L).2⟩

/-- Along the trivial lift it pulls back to zero. -/
theorem pullback_trivial {G : Type (max w t)} [Group G]
    {κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4}
    (hκ : IsFourthKInvariant C κ) :
    kInvariantPullback.{w, w, w + 1, t} (LiftRealisationSanity.trivialLift k C G) κ = 0 :=
  (LiftRealisation.existsUnique_isFourthObstruction _ hC).unique
    (hκ.isFourthObstruction _)
    (LiftRealisationSanity.isFourthObstruction_trivial k C G ⟨inferInstance, hC⟩)

end KInvariant

section BrauerPicard

omit [CharZero k] in
/-- **The space `BBrPic(D)`** of all invertible bimodule categories over a fusion category `D` has
exactly one k-invariant in the sense of the definition, a class of the Brauer–Picard categorical
group. -/
theorem existsUnique_brauerPicard (D : FinTensorCat.{w, w, w + 1} k) [IsFusion k D.carrier] :
    ∃! κ : classifyingCohomology (BrauerPicardGroupoid D) (Additive kˣ) 4,
      IsBrauerPicardKInvariant κ :=
  existsUnique_isBrauerPicardKInvariant D

variable {S : AutSectors C} (t : S.Identifications)

/-- The Picard categorical group is included in the Brauer–Picard one by a faithful monoidal functor.
It sends a braided autoequivalence to its module category, as a bimodule category, and an isomorphism
`F ∘ F' ≅ F''` to the class of the product of the module categories. -/
theorem sectorFunctor_spec : (sectorFunctor t).Faithful ∧
    (∀ F, (sectorFunctor t).obj F = bimodObject (sectorBimod S F)) ∧
      ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''),
        Functor.LaxMonoidal.μ (sectorFunctor t).toFunctor F F' ≫ (sectorFunctor t).map e =
          productClass (M := sectorBimod S F) (N := sectorBimod S F') (L := sectorBimod S F'')
            (t.1 e) :=
  ⟨inferInstance, fun _ => rfl, μ_sectorFunctor t⟩

/-- **The k-invariant of `BPic(C)` is the pullback of that of `BBrPic(C)`** along this inclusion. -/
theorem isFourthKInvariant_iff_pullback
    {κ : classifyingCohomology (BrauerPicardGroupoid C) (Additive kˣ) 4}
    (hκ : IsBrauerPicardKInvariant κ)
    (κ' : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4) :
    IsFourthKInvariant C κ' ↔
      classifyingCohomology.map (sectorFunctor t) (Additive kˣ) 4 κ = κ' :=
  ⟨fun h => (hκ.isFourthKInvariant_map t).unique h, fun h => h ▸ hκ.isFourthKInvariant_map t⟩

/-- **The centre of a fusion category `D`** has a k-invariant, a class over a categorical group whose
objects up to isomorphism are the invertible bimodule categories over `D` up to equivalence. -/
theorem existsUnique_centre (D : FinTensorCat.{w, w, w + 1} k) [IsFusion k D.carrier] :
    (∃! κ, IsFourthKInvariant (centreCat D) κ) ∧
      Nonempty (Skeleton (BrauerPicardGroupoid D) ≃*
        Skeleton (BraidedAutGroupoid k (centreCat D).carrier)) :=
  ⟨existsUnique_kInvariant (hasTrivialMugerCenter_centreCat D),
    let ⟨e, _⟩ := CentreAutoequivalence.exists_mulEquiv_braidedAut (brauerPicardPresentation D)
    ⟨e⟩⟩

end BrauerPicard

section Inversion

open InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **A value**: the group `(ℤ/3)²` has a lift, twisted by lines of degrees `z(g, h)`, along which
the k-invariant is the class of `ζ^(-z(g, h) z(l, n))`.  It is not its own inverse, and the lift has
no extension. -/
theorem exists_pullback_ne_neg :
    ∃ κ, IsFourthKInvariant lines κ ∧
      (∀ z : cocycles (trivialUnitsModule.{0, 0} ℂ CyclicLines.Plane) 4,
        unitsOfCocycle₄ z = CyclicLines.phase →
          kInvariantPullback.{0, 0, 1, 0} CyclicLines.lineCocycle.lift κ = π _ 4 z) ∧
      kInvariantPullback.{0, 0, 1, 0} CyclicLines.lineCocycle.lift κ ≠
        -kInvariantPullback.{0, 0, 1, 0} CyclicLines.lineCocycle.lift κ ∧
      IsEmpty (LiftedExtension (C := lines) CyclicLines.lineCocycle.lift) := by
  obtain ⟨κ, hκ⟩ := exists_isFourthKInvariant lines_hasTrivialMugerCenter
  have h : ∀ z : cocycles (trivialUnitsModule.{0, 0} ℂ CyclicLines.Plane) 4,
      unitsOfCocycle₄ z = CyclicLines.phase →
        kInvariantPullback.{0, 0, 1, 0} CyclicLines.lineCocycle.lift κ = π _ 4 z := fun z hz =>
    (LiftRealisation.existsUnique_isFourthObstruction _ lines_hasTrivialMugerCenter).unique
      (hκ.isFourthObstruction _) (CyclicLines.isFourthObstruction_lift hz)
  obtain ⟨z, hz⟩ := CyclicLines.exists_unitsOfCocycle₄_eq_phase
  have h' := CyclicLines.π_ne_neg hz
  rw [← h z hz] at h'
  refine ⟨κ, hκ, h, h', not_nonempty_iff.1 fun hE => h' ?_⟩
  rw [(pullback_obstructs lines_hasTrivialMugerCenter hκ _).2.1 hE, neg_zero]

end Inversion

section Signs

attribute [local instance] SignLines.linesBraided SignLines.lines_isFusion
  SignLines.lines_isSemisimple

/-- **A class that is not the k-invariant.** -/
theorem exists_not_isFourthKInvariant :
    ∃ κ κ', IsFourthKInvariant SignLines.lines κ ∧ ¬ IsFourthKInvariant SignLines.lines κ' := by
  obtain ⟨δ, L, hδ⟩ := SignLines.exists_kInvariantPullback_ne_zero
  obtain ⟨κ, hκ⟩ := exists_isFourthKInvariant SignLines.lines_hasTrivialMugerCenter
  refine ⟨κ, κ + δ, hκ, fun h => hδ ?_⟩
  have e := congrArg (kInvariantPullback.{0, 0, 1, 1} L)
    (h.unique hκ)
  rwa [map_add, add_eq_left] at e

end Signs

end FurtherTheory.FourthInvariant.KInvariantSanity

end
