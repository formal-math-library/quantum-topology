/-
Adjointable lifts of cells of symmetric monoidal complete 4-fold Segal spaces.
-/
import Canon.Lemmas.CobordismProgram.SphereGamma.SegalWedge
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopLifts

/-!
# Adjointable lifts and products

In a symmetric monoidal complete 4-fold Segal space a cell of the level at `⟨m⟩` has an
adjointable lift as soon as its images under the Segal morphisms have. So this holds of its image
under every map to `⟨1⟩`, products included.

## Main results

* `BraidedDualizability.FramedPart.hasAdjointLiftAt_of_segal`: the property at `⟨m⟩`.
* `BraidedDualizability.FramedPart.hasAdjointLiftAt_gamma`: images under all maps to `⟨1⟩`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismProgram.SphereGamma (tailProj tailProj_segalMorphism)
open BraidedDualizability.Reading

namespace BraidedDualizability.FramedPart

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}

/-- The head and the tail of `⟨m + 1⟩` are a pair span. -/
theorem isPairSpan_head_tail (hA : IsSymmetricMonoidalComplete A) (m : ℕ) :
    IsPairSpan (A.map (SegalGamma.segalMorphism (m + 1) 0)) (A.map (tailProj m)) := by
  refine ⟨hA.1.1 _, hA.2 _, hA.2 _, fun K => ?_⟩
  have : ∀ l : SegalGamma, SSet.KanComplex ((A.obj l).obj K) := fun l => (hA.2 l).2.1 _
  let L : Fin (m + 1) → SSet.{u} := fun _ => (A.obj (1 : ℕ)).obj K
  let L' : Fin m → SSet.{u} := fun _ => (A.obj (1 : ℕ)).obj K
  have := kanComplex_pi L'
  have : IsIso (lift (Pi.π L 0) (Pi.lift fun i : Fin m => Pi.π L i.succ)) :=
    ⟨Pi.lift fun i => Fin.cases (fst _ _) (fun i => snd _ _ ≫ Pi.π L' i) i,
      Pi.hom_ext _ _ fun i => by induction i using Fin.cases <;> simp [L, L'],
      CartesianMonoidalCategory.hom_ext _ _ (by simp [L])
        (Pi.hom_ext _ _ fun i => by simp [L, L'])⟩
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_tensorHom_of_kanComplex
    (α := 𝟙 ((A.obj (1 : ℕ)).obj K))
    (β := Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K)
    (isWeakEquivalence_id _) (hA.1.2 m K)) ?_
  have e : lift ((A.map (SegalGamma.segalMorphism (m + 1) 0)).app K) ((A.map (tailProj m)).app K) ≫
      (𝟙 _ ⊗ₘ Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) =
    (Pi.lift fun β : Fin (m + 1) => (A.map (SegalGamma.segalMorphism (m + 1) β)).app K) ≫
      lift (Pi.π L 0) (Pi.lift fun i : Fin m => Pi.π L i.succ) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [L]) (Pi.hom_ext _ _ fun i => ?_)
    simp [L, ← NatTrans.comp_app, ← Functor.map_comp, tailProj_segalMorphism]
  exact (show IsWeakEquivalence (lift ((A.map (SegalGamma.segalMorphism (m + 1) 0)).app K)
      ((A.map (tailProj m)).app K) ≫
    (𝟙 _ ⊗ₘ Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K)) from
      e ▸ (hA.1.2 (m + 1) K).comp (isWeakEquivalence_of_isIso _) :)

/-- Every cell at `⟨0⟩` has an adjointable lift. -/
theorem hasAdjointLift_zero (hA : IsSymmetricMonoidalComplete A)
    (z : ((A.obj (0 : ℕ)).obj (op threeShape)) _⦋0⦌) : HasAdjointLift (A.obj (0 : ℕ)) z := by
  have sub : ∀ a b : SSet.π₀ ((A.obj (0 : ℕ)).obj (op threeShape)), a = b := fun a b => by
    refine (hA.1.2 0 (op threeShape)).bijective_mapπ₀.1 ?_
    obtain ⟨p, hp⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀
      (Pi.lift fun β : Fin 0 => (A.map (SegalGamma.segalMorphism 0 β)).app (op threeShape)) a)
    obtain ⟨q, hq⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀
      (Pi.lift fun β : Fin 0 => (A.map (SegalGamma.segalMorphism 0 β)).app (op threeShape)) b)
    rw [← hp, ← hq]
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective
      (Pi.hom_ext _ _ fun i => i.elim0))
  let s : zeroIndex 4 ⟶ threeShape := fun i => SimplexCategory.const ⦋0⦌ (threeShape i) 0
  let o := ((A.obj (0 : ℕ)).map s.op).app (op ⦋0⦌) z
  have h := hasAdjointLiftAt_of_flat (hA.2 (0 : ℕ)) (σ := threeShape) (toZero threeShape)
    (Or.inl rfl) o rfl
  exact h.congr (sub _ _)

/-- **The property at `⟨m⟩` is tested by the Segal morphisms.** -/
theorem hasAdjointLift_of_segal (hA : IsSymmetricMonoidalComplete A) :
    ∀ (m : ℕ) (z : ((A.obj m).obj (op threeShape)) _⦋0⦌),
      (∀ β, HasAdjointLift (A.obj (1 : ℕ))
        (((A.map (SegalGamma.segalMorphism m β)).app (op threeShape)).app (op ⦋0⦌) z)) →
      HasAdjointLift (A.obj m) z := by
  intro m
  induction m with
  | zero => exact fun z _ => hasAdjointLift_zero hA z
  | succ m ih =>
    intro z h
    refine hasAdjointLift_third (hA.2 _) (isPairSpan_head_tail hA m) (𝟙 _) z (h 0)
      (ih _ fun β => ?_)
    have e := congrArg (fun f => ((A.map f).app (op threeShape)).app (op ⦋0⦌) z)
      (tailProj_segalMorphism m β)
    rw [Functor.map_comp] at e
    exact Eq.mpr (congrArg (HasAdjointLift (A.obj (1 : ℕ))) e) (h β.succ)

/-- The property at `⟨m⟩`, at any index. -/
theorem hasAdjointLiftAt_of_segal (hA : IsSymmetricMonoidalComplete A) {m : ℕ}
    {σ : Fin 4 → SimplexCategory} {z : ((A.obj m).obj (op σ)) _⦋0⦌}
    (h : ∀ β, HasAdjointLiftAt (A.obj (1 : ℕ)) σ
      (((A.map (SegalGamma.segalMorphism m β)).app (op σ)).app (op ⦋0⦌) z)) :
    HasAdjointLiftAt (A.obj m) σ z := by
  intro e
  subst e
  refine hasAdjointLift_of_segal hA m _ fun β => ?_
  have := h β rfl
  rwa [eqToHom_refl, op_id, CategoryTheory.Functor.map_id] at this ⊢

/-- **Products keep the property**: images under all maps to `⟨1⟩`. -/
theorem hasAdjointLiftAt_gamma (hA : IsSymmetricMonoidalComplete A) {m : ℕ}
    {σ : Fin 4 → SimplexCategory} {z : ((A.obj m).obj (op σ)) _⦋0⦌}
    (h : ∀ β, HasAdjointLiftAt (A.obj (1 : ℕ)) σ
      (((A.map (SegalGamma.segalMorphism m β)).app (op σ)).app (op ⦋0⦌) z))
    {m' : SegalGamma} (g : (show SegalGamma from m) ⟶ m') :
    HasAdjointLiftAt (A.obj m') σ (((A.map g).app (op σ)).app (op ⦋0⦌) z) :=
  (hasAdjointLiftAt_of_segal hA h).map (A.map g)

end BraidedDualizability.FramedPart
