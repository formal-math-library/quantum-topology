import Canon.HigherCat.KMonoidal
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.TangleGeneral.Free.Proofs.Freeness.Constructions

/-!
# Weak equivalences descend to retracting subdiagrams

A map of Kan complexes is a weak homotopy equivalence exactly when the projection of its homotopy
fibre product with the identity lifts against the boundary inclusions.  For constructions with
countable support such lifting problems descend to a subdiagram onto which countable diagrams
retract.  So that subdiagram inherits Kan levels, weak equivalences, the Segal conditions and
contractible levels.

## Main results

* `TangleGeneral.Freeness.isWeakEquivalence_iff_hasLiftingProperty_boundary`
* `TangleGeneral.Freeness.IsCountablySupportedSpace.isWeakEquivalence_app`: the transfer.
* `TangleGeneral.Freeness.RetractsCountable.kanComplex`,
  `TangleGeneral.Freeness.RetractsCountable.isNFoldSegal`,
  `TangleGeneral.Freeness.RetractsCountable.isWeakEquivalence_toUnit`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Freeness

/-- A map of Kan complexes is a weak homotopy equivalence exactly when the projection of the
homotopy fibre product of the identity and the map lifts against all boundary inclusions. -/
theorem isWeakEquivalence_iff_hasLiftingProperty_boundary {A B : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] (f : A ⟶ B) :
    IsWeakEquivalence f ↔
      ∀ l, HasLiftingProperty (∂Δ[l] : (Δ[l] : SSet.{u}).Subcomplex).ι
        (hoPullback.fst (𝟙 B) f) := by
  have := fibration_hoPullback_fst (𝟙 B) f
  have e : f = hoPullback.lift (f := 𝟙 B) (g := f) (show f ≫ 𝟙 B = 𝟙 A ≫ f by simp) ≫
      hoPullback.fst (𝟙 B) f := by rw [hoPullback.lift_fst]
  have hl : IsWeakEquivalence
      (hoPullback.lift (f := 𝟙 B) (g := f) (show f ≫ 𝟙 B = 𝟙 A ≫ f by simp)) :=
    isWeakEquivalence_hoPullback_lift_id_left f
  refine ⟨fun h l ↦ rlp_monomorphisms_of_isWeakEquivalence ?_ _ (inferInstanceAs (Mono _)),
    fun h ↦ ?_⟩
  · exact hl.of_comp_left (e ▸ h)
  · rw [e]
    refine hl.comp (CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦ ?_)
    have := SSet.rlp_monomorphisms.{u} ▸
      (show SSet.modelCategoryQuillen.I.rlp (hoPullback.fst (𝟙 B) f) from by
        rintro _ _ _ ⟨l⟩; exact h l)
    exact this i ‹_›

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N} {S : SubDiagram X}
  {F G : NUpleSimplicialSpace.{u} N ⥤ SSet.{u}}

/-- **Kan complexes descend**: a value with countable support which is a Kan complex at the space
is one at a retracting subdiagram. -/
theorem IsCountablySupportedSpace.kanComplex_obj (hF : IsCountablySupportedSpace F)
    (hS : RetractsCountable S) (h : SSet.KanComplex (F.obj X)) :
    SSet.KanComplex (F.obj S.diagram) := by
  refine (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2 fun A B i hi ↦ ?_)
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨j⟩⟩ := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  let η : F ⋙ coyoneda.obj (op Δ[m + 1]) ⟶
      F ⋙ coyoneda.obj (op (Λ[m + 1, j] : SSet.{u})) :=
    Functor.whiskerLeft F (coyoneda.map (Λ[m + 1, j].ι).op)
  obtain ⟨s, hs⟩ := IsCountablySupported.mem_range_app
    (hF.hom _ fun l ↦ have := countable_stdSimplex_obj.{u} ⦋m + 1⦌ l; inferInstance)
    (hF.hom _ (countable_stdSimplex_obj _)) η hS t
    (by
      obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (t ≫ F.map S.incl)
      exact ⟨σ, hσ.symm⟩)
  exact ⟨⟨{ l := s, fac_left := hs, fac_right := Limits.terminal.hom_ext _ _ }⟩⟩

/-- **Weak equivalences descend**: a natural map of constructions with countable support which is
a weak equivalence of Kan complexes at the space is one at a retracting subdiagram. -/
theorem IsCountablySupportedSpace.isWeakEquivalence_app (hF : IsCountablySupportedSpace F)
    (hG : IsCountablySupportedSpace G) (η : F ⟶ G) (hS : RetractsCountable S)
    (hFX : SSet.KanComplex (F.obj X)) (hGX : SSet.KanComplex (G.obj X))
    (h : IsWeakEquivalence (η.app X)) : IsWeakEquivalence (η.app S.diagram) := by
  have := hF.kanComplex_obj hS hFX
  have := hG.kanComplex_obj hS hGX
  rw [isWeakEquivalence_iff_hasLiftingProperty_boundary] at h ⊢
  refine fun l ↦ ⟨fun {σ τ} sq ↦ ?_⟩
  -- solutions map to problems, the pairs of a boundary and a simplex of the target
  let P := hoPullbackFunctor (𝟙 G) η
  let π : P ⟶ G := hoPullbackFunctor.fst (𝟙 G) η
  let test : P ⋙ coyoneda.obj (op Δ[l]) ⟶ FunctorToTypes.prod
      (P ⋙ coyoneda.obj (op (∂Δ[l] : SSet.{u}))) (G ⋙ coyoneda.obj (op Δ[l])) :=
    FunctorToTypes.prod.lift (Functor.whiskerLeft P (coyoneda.map (∂Δ[l].ι).op))
      (Functor.whiskerRight π (coyoneda.obj (op Δ[l])))
  have hP : IsCountablySupportedSpace P := .hoPullback _ _ hG hF hG
  obtain ⟨s, hs⟩ := IsCountablySupported.mem_range_app
    (.prod (hP.hom _ fun m ↦ have := countable_stdSimplex_obj.{u} ⦋l⦌ m; inferInstance)
      (hG.hom _ (countable_stdSimplex_obj ⦋l⦌)))
    (hP.hom _ (countable_stdSimplex_obj ⦋l⦌)) test hS (σ, τ)
    (by
      have : HasLiftingProperty (∂Δ[l] : (Δ[l] : SSet.{u}).Subcomplex).ι (π.app X) := h l
      have sq' : CommSq (σ ≫ P.map S.incl) ∂Δ[l].ι (π.app X) (τ ≫ G.map S.incl) :=
        ⟨(Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (π.naturality S.incl)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map S.incl) sq.w).trans
            (Category.assoc _ _ _))))⟩
      exact ⟨sq'.lift, Prod.ext sq'.fac_left sq'.fac_right⟩)
  exact ⟨⟨{ l := s, fac_left := congrArg Prod.fst hs, fac_right := congrArg Prod.snd hs }⟩⟩

namespace RetractsCountable

/-- A retracting subdiagram of a space with Kan levels has Kan levels. -/
theorem kanComplex (hS : RetractsCountable S) (hX : ∀ K, SSet.KanComplex (X.obj K))
    (K : (Fin N → SimplexCategory)ᵒᵖ) : SSet.KanComplex (S.diagram.obj K) :=
  (isCountablySupportedSpace_evaluation K).kanComplex_obj hS (hX K)

/-- A structure map which is a weak equivalence is one on a retracting subdiagram. -/
theorem isWeakEquivalence_map (hS : RetractsCountable S) (hX : ∀ K, SSet.KanComplex (X.obj K))
    {K K' : (Fin N → SimplexCategory)ᵒᵖ} (f : K ⟶ K') (h : IsWeakEquivalence (X.map f)) :
    IsWeakEquivalence (S.diagram.map f) :=
  (isCountablySupportedSpace_evaluation K).isWeakEquivalence_app
    (isCountablySupportedSpace_evaluation K') ((CategoryTheory.evaluation _ SSet.{u}).map f) hS
    (hX K) (hX K') h

/-- A homotopy pullback square of structure maps is one on a retracting subdiagram. -/
theorem isHomotopyPullback_map (hS : RetractsCountable S) (hX : ∀ K, SSet.KanComplex (X.obj K))
    {K A B C : (Fin N → SimplexCategory)ᵒᵖ} {a : K ⟶ A} {b : K ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (w : a ≫ f = b ≫ g) (h : IsHomotopyPullback (X.map a) (X.map b) (X.map f) (X.map g)) :
    IsHomotopyPullback (S.diagram.map a) (S.diagram.map b) (S.diagram.map f)
      (S.diagram.map g) := by
  have := hX A; have := hX B; have := hX C
  have := hS.kanComplex hX A
  have := hS.kanComplex hX B
  have := hS.kanComplex hX C
  let ev := CategoryTheory.evaluation (Fin N → SimplexCategory)ᵒᵖ SSet.{u}
  have w' : ev.map a ≫ ev.map f = ev.map b ≫ ev.map g := by
    rw [← Functor.map_comp, w, Functor.map_comp]
  let η : ev.obj K ⟶ hoPullbackFunctor (ev.map f) (ev.map g) := hoPullbackFunctor.lift w'
  have hη : IsWeakEquivalence (η.app X) := h.isWeakEquivalence_lift
  have hK : SSet.KanComplex ((hoPullbackFunctor (ev.map f) (ev.map g)).obj X) :=
    kanComplex_hoPullback (X.map f) (X.map g)
  exact .of_isWeakEquivalence_lift
    (show S.diagram.map a ≫ S.diagram.map f = S.diagram.map b ≫ S.diagram.map g from
      congr_app w' S.diagram)
    ((isCountablySupportedSpace_evaluation K).isWeakEquivalence_app
      (.hoPullback (ev.map f) (ev.map g) (isCountablySupportedSpace_evaluation A)
        (isCountablySupportedSpace_evaluation B) (isCountablySupportedSpace_evaluation C))
      η hS (hX K) hK hη)

/-- **A retracting subdiagram of an n-fold Segal space with Kan levels is one.** -/
theorem isNFoldSegal (hS : RetractsCountable S) (hX : ∀ K, SSet.KanComplex (X.obj K))
    (h : IsNFoldSegal X) : IsNFoldSegal S.diagram := by
  refine ⟨fun i k ↦ ⟨fun _ ↦ hS.kanComplex hX _, fun m n ↦ ?_⟩, fun i k l ↦
    hS.isWeakEquivalence_map hX _ (h.2 i k l)⟩
  refine hS.isHomotopyPullback_map hX ?_ ((h.1 i k).2 m n)
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  congr 2
  ext x
  fin_cases x
  simp [SimplexCategory.subinterval]
  exact (Nat.zero_add m).symm

/-- A weakly contractible level is weakly contractible on a retracting subdiagram. -/
theorem isWeakEquivalence_toUnit (hS : RetractsCountable S) (hX : ∀ K, SSet.KanComplex (X.obj K))
    (K : (Fin N → SimplexCategory)ᵒᵖ) (h : IsWeakEquivalence (toUnit (X.obj K))) :
    IsWeakEquivalence (toUnit (S.diagram.obj K)) :=
  (isCountablySupportedSpace_evaluation K).isWeakEquivalence_app (.const _)
    { app := fun Z ↦ toUnit (Z.obj K), naturality := fun _ _ _ ↦ toUnit_unique _ _ }
    hS (hX K) kanComplex_tensorUnit h

end RetractsCountable

end TangleGeneral.Freeness
