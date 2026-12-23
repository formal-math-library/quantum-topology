/-
The change of objects of a symmetric monoidal n-fold Segal space.
-/
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects

/-!
# Change of objects and symmetric monoidal structures

The change of objects of a symmetric monoidal n-fold Segal space along a natural map from a
special `Γ`-space of Kan complexes is symmetric monoidal: powers and homotopy fibre products
commute with products.

## Main results

* `BraidedDualizability.FramedPart.isSymmetricMonoidal_repointed`.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat Limits

namespace BraidedDualizability.FramedPart

/-- A map into a product that is a weak equivalence of Kan complexes gives one of powers by
vertices. -/
theorem isWeakEquivalence_pi_lift_power {ι : Type} (a : SimplexCategoryᵒᵖ) {X : SSet.{u}}
    {Y : ι → SSet.{u}} [SSet.KanComplex X] [∀ i, SSet.KanComplex (Y i)] {f : ∀ i, X ⟶ Y i}
    (hf : IsWeakEquivalence (Pi.lift f)) :
    IsWeakEquivalence (Pi.lift fun i => (vertexPower.obj a).map (f i)) := by
  have := kanComplex_pi Y
  let c := Pi.lift fun i => (vertexPower.obj a).map (Pi.π Y i)
  have : IsIso c := by
    refine ⟨vertexPower.lift a fun v => Limits.Pi.map fun i => vertexPower.π a (Y i) v,
      vertexPower.hom_ext fun v => Limits.Pi.hom_ext _ _ fun i => ?_,
      Limits.Pi.hom_ext _ _ fun i => vertexPower.hom_ext fun v => ?_⟩
    · simp [c, vertexPower.lift_π, vertexPower.map_π]
    · simp only [c, Category.assoc, Category.id_comp, Pi.lift_π,
        vertexPower.map_π]
      rw [← Category.assoc, vertexPower.lift_π, Limits.Pi.map_π]
  have e : Pi.lift (fun i => (vertexPower.obj a).map (f i)) =
      (vertexPower.obj a).map (Pi.lift f) ≫ c :=
    Limits.Pi.hom_ext _ _ fun i => by simp [c, ← Functor.map_comp]
  rw [e]
  exact (hf.vertexPower_map a).comp (isWeakEquivalence_of_isIso c)

/-- The uncurried structure maps of the diagram. -/
theorem uncurry_map_index {J : Type w} [Category.{v} J] {n : ℕ}
    (F : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)) {j j' : J} (h : j ⟶ j')
    (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.obj (Functor.uncurry.obj F)).map
        (Prod.mkHom (Prod.mkHom h (𝟙 a)) (𝟙 k)) = ((F.map h).app a).app k := by
  show ((F.map h).app a ≫ (F.obj j').map (𝟙 a)).app k ≫ ((F.obj j').obj a).map (𝟙 k) =
    ((F.map h).app a).app k
  simp

variable {n : ℕ}

section Products

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace n}

/-- When maps out of `j` identify the levels of `A` and the new objects with products, they
identify those of the change of objects with products. -/
theorem isWeakEquivalence_pi_lift_repointed_map {ι : Type} {j : J} {tgt : ι → J}
    (f : ∀ i, j ⟶ tgt i) (kA : ∀ j K, SSet.KanComplex ((A.obj j).obj K))
    (kQ : ∀ j, SSet.KanComplex (Q.obj j))
    (hA : ∀ K, IsWeakEquivalence (Pi.lift fun i => (A.map (f i)).app K))
    (hQ : IsWeakEquivalence (Pi.lift fun i => Q.map (f i)))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i => ((repointed A g).map (f i)).app K) := by
  let a : SimplexCategoryᵒᵖ := op (K.unop 0)
  let k : (Fin n → SimplexCategory)ᵒᵖ := op fun i => K.unop i.succ
  let φ := fun i => Prod.mkHom (Prod.mkHom (f i) (𝟙 a)) (𝟙 k)
  have hseg : ∀ b, IsWeakEquivalence (Pi.lift fun i =>
      (((A ⋙ splitFirst n).map (f i)).app b).app k) :=
    fun b => hA (op ((consFunctor n).obj (b.unop, k.unop)))
  have kS : ∀ (j : J) b, SSet.KanComplex ((((splitFirst n).obj (A.obj j)).obj b).obj k) :=
    fun j b => kA j (op ((consFunctor n).obj (b.unop, k.unop)))
  have hα : IsWeakEquivalence (Pi.lift fun i =>
      (Functor.uncurry.obj (Functor.uncurry.obj (A ⋙ splitFirst n))).map (φ i)) := by
    simp only [φ, uncurry_map_index]
    exact hseg a
  have hγ : IsWeakEquivalence (Pi.lift fun i => (Functor.uncurry.obj (Functor.uncurry.obj
      ((zeroRow A) ⋙ vertexPowers n))).map (φ i)) := by
    simp only [φ, uncurry_map_index]
    exact @isWeakEquivalence_pi_lift_power _ a _ _ (kS _ _) (fun _ => kS _ _) _ (hseg _)
  have hβ : IsWeakEquivalence (Pi.lift fun i => (Functor.uncurry.obj (Functor.uncurry.obj
      ((Q ⋙ Functor.const _) ⋙ vertexPowers n))).map (φ i)) := by
    simp only [φ, uncurry_map_index]
    exact @isWeakEquivalence_pi_lift_power _ a _ _ (kQ _) (fun _ => kQ _) _ hQ
  exact @isWeakEquivalence_pi_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun i => ((vertexLegs A).naturality (φ i)).symm)
    (fun i => ((markLegs A g).naturality (φ i)).symm)
    (kS _ _) (@kanComplex_vertexPower a _ (kQ _)) (@kanComplex_vertexPower a _ (kS _ _))
    (fun _ => kS _ _) (fun _ => @kanComplex_vertexPower a _ (kQ _))
    (fun _ => @kanComplex_vertexPower a _ (kS _ _)) hα hβ hγ

end Products

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : SegalGamma ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace n}

/-- The change of objects of a symmetric monoidal n-fold Segal space along a natural map from a
special `Γ`-space of Kan complexes is symmetric monoidal. -/
theorem isSymmetricMonoidal_repointed (hA : IsSymmetricMonoidal A)
    (kQ : ∀ m, SSet.KanComplex (Q.obj m))
    (hQ : ∀ m : ℕ, IsWeakEquivalence
      (Pi.lift fun β : Fin m => Q.map (SegalGamma.segalMorphism m β))) :
    IsSymmetricMonoidal (repointed A g) :=
  ⟨fun m => have := kQ m; isNFoldSegal_repointed (hA.1 m), fun m K =>
    isWeakEquivalence_pi_lift_repointed_map (SegalGamma.segalMorphism m)
      (fun m K => (hA.1 m).1.kanComplex_obj 0 K.unop) kQ (hA.2 m) (hQ m) K⟩

end BraidedDualizability.FramedPart
