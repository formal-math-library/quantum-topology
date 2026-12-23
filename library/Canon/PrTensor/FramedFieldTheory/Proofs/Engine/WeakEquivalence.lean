/-
Kan complexes and weak equivalences in pure subdiagrams.
-/
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Supported

/-!
# Kan complexes and weak equivalences in pure subdiagrams

A map of Kan complexes is a weak equivalence exactly when its path fibration lifts against the
boundaries of the simplices. So in a pure subdiagram the values of supported functors are Kan
complexes, and their natural maps weak equivalences, whenever they are so in the whole diagram.

## Main results

* `BraidedDualizability.FFTEngine.kanComplex_sub`
* `BraidedDualizability.FFTEngine.isWeakEquivalence_sub`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory
  Limits HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace BraidedDualizability.FFTEngine

/-- A map of Kan complexes is a weak equivalence exactly when the spheres in its path fibration
whose image in the base is filled are filled compatibly. -/
theorem isWeakEquivalence_iff_boundary {X Y : SSet.{v}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) : IsWeakEquivalence f ↔
      ∀ (m : ℕ) (s : (∂Δ[m] : SSet.{v}) ⟶ hoPullback f (𝟙 Y)) (t : Δ[m] ⟶ Y),
        s ≫ hoPullback.snd f (𝟙 Y) = (∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι ≫ t →
        ∃ l, (∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι ≫ l = s ∧
          l ≫ hoPullback.snd f (𝟙 Y) = t := by
  have := fibration_hoPullback_snd f (𝟙 Y)
  have := kanComplex_hoPullback f (𝟙 Y)
  let e := hoPullback.lift (W := X) (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Y) (by simp)
  have he : IsWeakEquivalence e :=
    (isWeakEquivalence_hoPullback_fst_of_isIso f (𝟙 Y)).of_comp_right
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id X)
  have hef : e ≫ hoPullback.snd f (𝟙 Y) = f := hoPullback.lift_snd _
  constructor
  · intro hf m s t w
    have := hasLiftingProperty_of_fibration_of_isWeakEquivalence
      (he.of_comp_left (g := hoPullback.snd f (𝟙 Y)) (hef.symm ▸ hf))
      (∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι
    exact ⟨(CommSq.mk w).lift, (CommSq.mk w).fac_left, (CommSq.mk w).fac_right⟩
  · intro h
    have ht : (MorphismProperty.monomorphisms SSet.{v}).rlp (hoPullback.snd f (𝟙 Y)) := by
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨m⟩
      refine ⟨fun {a b} sq => ?_⟩
      obtain ⟨l, hl, hl'⟩ := h m a b sq.w
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := hl' }⟩⟩
    rw [← hef]
    exact he.comp (isWeakEquivalence_of_rlp_monomorphisms ht)

theorem countable_boundary_obj (m : ℕ) (j : SimplexCategoryᵒᵖ) :
    Countable ((∂Δ[m] : SSet.{v}).obj j) :=
  have := countable_stdSimplex_obj.{v} ⦋m⦌ j
  Subtype.countable

theorem countable_horn_obj {m : ℕ} (i : Fin (m + 1)) (j : SimplexCategoryᵒᵖ) :
    Countable ((Λ[m, i] : SSet.{v}).obj j) :=
  have := countable_stdSimplex_obj.{v} ⦋m⦌ j
  Subtype.countable

variable {n : ℕ}

/-- The product of two set-valued functors of diagrams. -/
def pairs (F G : Diagram.{v} n ⥤ Type v) : Diagram.{v} n ⥤ Type v where
  obj X := F.obj X × G.obj X
  map α := ↾fun p => (F.map α p.1, G.map α p.2)
  map_id X := ConcreteCategory.hom_ext _ _ fun p => by simp
  map_comp α β := ConcreteCategory.hom_ext _ _ fun p => by simp

/-- The projection of a product to its first factor. -/
def pairsFst (F G : Diagram.{v} n ⥤ Type v) : pairs F G ⟶ F where
  app X := ↾fun p : F.obj X × G.obj X => p.1
  naturality _ _ _ := rfl

/-- The projection of a product to its second factor. -/
def pairsSnd (F G : Diagram.{v} n ⥤ Type v) : pairs F G ⟶ G where
  app X := ↾fun p : F.obj X × G.obj X => p.2
  naturality _ _ _ := rfl

/-- The product of two supported functors is supported. -/
theorem IsSupported.pairs {F G : Diagram.{v} n ⥤ Type v} (hF : IsSupported F)
    (hG : IsSupported G) : IsSupported (pairs F G) := by
  refine IsSupported.of_components (ι := Bool)
    (Ψ := fun i => match i with
      | false => F
      | true => G)
    (fun i => match i with
      | false => hF
      | true => hG)
    (fun i => match i with
      | false => pairsFst F G
      | true => pairsSnd F G)
    (fun X a b h => Prod.ext (h false) (h true)) ?_
  intro X Y α _ a ha
  obtain ⟨x, hx⟩ := ha false
  obtain ⟨y, hy⟩ := ha true
  exact ⟨(x, y), Prod.ext hx hy⟩

variable {X : Diagram.{v} n} {B : Set (El X)} (hB : IsPureSet B)
  {Φ Ψ : Diagram.{v} n ⥤ SSet.{v}}

include hB in
/-- The values of a supported functor at a pure subdiagram are Kan complexes when they are at
the whole diagram. -/
theorem kanComplex_sub (hΦ : IsSupportedSpace Φ) [SSet.KanComplex (Φ.obj X)] :
    SSet.KanComplex (Φ.obj (sub B hB.isClosedSet)) := by
  rw [SSet.KanComplex.iff]
  intro m i g hg
  let τ : homsFrom Δ[m + 1] Φ ⟶ homsFrom (Λ[m + 1, i] : SSet.{v}) Φ :=
    Functor.whiskerLeft Φ (coyoneda.map (Λ[m + 1, i] : (Δ[m + 1] : SSet.{v}).Subcomplex).ι.op)
  obtain ⟨l, hl⟩ := (hΦ _ (countable_stdSimplex_obj _)).exists_lift
    (hΦ _ (countable_horn_obj i)) τ hB hg.desc (by
      obtain ⟨φ, hφ⟩ :=
        SSet.KanComplex.hornFilling (hg.desc ≫ Φ.map (subι B hB.isClosedSet))
      exact ⟨φ, hφ.symm⟩)
  refine ⟨l, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc]
  exact (congrArg (SSet.horn.ι i j hj ≫ ·) hl).trans (SSet.horn.IsCompatible.ι_desc _ _ _)

include hB in
/-- A natural map of supported functors that is a weak equivalence of Kan complexes at the whole
diagram is one at a pure subdiagram. -/
theorem isWeakEquivalence_sub (hΦ : IsSupportedSpace Φ) (hΨ : IsSupportedSpace Ψ) (τ : Φ ⟶ Ψ)
    [SSet.KanComplex (Φ.obj X)] [SSet.KanComplex (Ψ.obj X)]
    (h : IsWeakEquivalence (τ.app X)) :
    IsWeakEquivalence (τ.app (sub B hB.isClosedSet)) := by
  have := kanComplex_sub hB hΦ
  have := kanComplex_sub hB hΨ
  rw [isWeakEquivalence_iff_boundary] at h ⊢
  intro m s t w
  let P := hoPullbackFunctor τ (𝟙 Ψ)
  have hP : IsSupportedSpace P := hΦ.hoPullback hΨ hΨ τ (𝟙 Ψ)
  let p : P ⟶ Ψ :=
    { app := fun Y => hoPullback.snd (τ.app Y) ((𝟙 Ψ : Ψ ⟶ Ψ).app Y)
      naturality := fun _ _ α => hoPullback.map_snd _ _ _ (τ.naturality α).symm
        ((𝟙 Ψ : Ψ ⟶ Ψ).naturality α).symm }
  let ρ : homsFrom Δ[m] P ⟶ pairs (homsFrom (∂Δ[m] : SSet.{v}) P) (homsFrom Δ[m] Ψ) :=
    { app := fun Y => ↾fun l : Δ[m] ⟶ P.obj Y =>
        ((∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι ≫ l, l ≫ p.app Y)
      naturality := fun Y Y' α => by
        ext l
        refine Prod.ext ?_ ?_
        · exact (Category.assoc _ _ _).symm
        · exact (Category.assoc _ (P.map α) (p.app Y')).trans ((congrArg (_ ≫ ·)
            (p.naturality α)).trans (Category.assoc _ (p.app Y) (Ψ.map α)).symm) }
  obtain ⟨l, hl⟩ := (hP _ (countable_stdSimplex_obj _)).exists_lift
    ((hP _ (countable_boundary_obj m)).pairs (hΨ _ (countable_stdSimplex_obj _))) ρ hB (s, t)
    (by
      obtain ⟨l, hl, hl'⟩ := h m (s ≫ P.map (subι B hB.isClosedSet))
        (t ≫ Ψ.map (subι B hB.isClosedSet)) (by
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (s ≫ ·) (p.naturality (subι B hB.isClosedSet))).trans ?_
          exact (Category.assoc _ _ _).symm.trans ((congrArg
            (· ≫ Ψ.map (subι B hB.isClosedSet)) w).trans (Category.assoc _ _ _)))
      exact ⟨l, Prod.ext hl hl'⟩)
  exact ⟨l, congrArg Prod.fst hl, congrArg Prod.snd hl⟩

end BraidedDualizability.FFTEngine
