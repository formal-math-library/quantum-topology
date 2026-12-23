import Canon.AlgebraicTopology.SimplicialSpace.Rezk.MappingSpace
import Canon.Export.Higher.ReedyFibrant
import Canon.Lemmas.AlgebraicTopology.MatchingObjectLow
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.Links3.SegalSpace.NerveSpace
import Canon.Published2.HigherCat.ArrowEnds

/-!
# Tests for the arrows between the images of objects

* The ends of an arrow are its faces `d₁` and `d₀`, and the arrows from `x` to `y` are the homotopy
  fibre of `endpoints` over `(x, y)`.
* In the discrete nerve of a category the ends of an arrow are its source and its target.  In a
  Reedy fibrant Segal space the map to the ends is a Kan fibration.
* The comparison map sends an arrow to its image, its source and its target.
* For the discrete nerves of small categories the comparison map of a functor is a weak equivalence
  exactly when the functor is fully faithful.
* The comparison map of a map that is an isomorphism on objects is a weak equivalence exactly when
  the map is one on arrows.
-/

namespace Published2.ArrowEnds.Sanity

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace ComposableArrows

variable {n : ℕ}

/-- The source of an arrow is its face `d₁` and the target its face `d₀`. -/
theorem endpoints_eq_faces (X : NUpleSimplicialSpace.{u} (n + 1)) :
    endpoints X = lift (X.curry.δ 1) (X.curry.δ 0) := by
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  rw [endpoints, h₀, h₁]
  rfl

/-- The arrows from `x` to `y` are the homotopy fibre of `endpoints` over `(x, y)`. -/
theorem homSpace_eq (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    X.homSpace x y = hoPullbackFunctor (endpoints X) (lift (X.objPoint x) (X.objPoint y)) :=
  rfl

/-- An identity arrow has its object for source and target. -/
theorem σ_comp_endpoints (X : NUpleSimplicialSpace.{u} (n + 1)) :
    X.curry.σ 0 ≫ endpoints X = lift (𝟙 _) (𝟙 _) := by
  rw [endpoints_eq_faces, comp_lift]
  congr 1
  · exact X.curry.δ_comp_σ_succ (i := 0)
  · exact X.curry.δ_comp_σ_self (i := 0)

open Published3 in
/-- In the discrete nerve of a category an arrow `f : x ⟶ y` has the source `x` and the target
`y`. -/
theorem endpoints_mk₁ {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y) :
    (((endpoints (nerveSpace (0 : Fin 1) C) ≫ fst _ _).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (mk₁ f) = nerveSpace.obj (n := 1) (i := 0) x) ∧
      ((endpoints (nerveSpace (0 : Fin 1) C) ≫ snd _ _).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (mk₁ f) = nerveSpace.obj (n := 1) (i := 0) y := by
  constructor
  · rw [endpoints, lift_fst]
    exact ext₀ rfl
  · rw [endpoints, lift_snd]
    exact ext₀ rfl

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- In a Reedy fibrant simplicial space the map to the source and the target is a Kan fibration. -/
theorem fibration_endpoints {X : NUpleSimplicialSpace.{u} (n + 1)}
    (k : (Fin n → SimplexCategory)ᵒᵖ) (h : Export.IsReedyFibrant (X.curry.flip.obj k)) :
    Fibration ((endpoints X).app k) := by
  obtain ⟨_, _, h⟩ := h _ (boundary_ι_mem_I.{0} 1)
  have h₁ := (SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff
    (X.curry.flip.obj k) _ _).1 h
  have h₂ : SSet.modelCategoryQuillen.J.rlp
      (SimplicialObject.matchingMap 1 (X.curry.flip.obj k)) := h₁
  have e : SimplicialObject.matchingMap 1 (X.curry.flip.obj k) ≫
      (SimplicialObject.matchingObjectOneIso (X.curry.flip.obj k)).hom = (endpoints X).app k := by
    rw [endpoints_eq_faces]
    exact SimplicialObject.matchingMap_one_comp_matchingObjectOneIso_hom _
  rw [SSet.modelCategoryQuillen.fibration_iff, ← e]
  exact MorphismProperty.RespectsIso.postcomp _ _ _ h₂

section

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) (k : (Fin n → SimplexCategory)ᵒᵖ)

/-- The comparison map sends an arrow to its image. -/
theorem toBetweenImages_fst :
    (toBetweenImages φ).app k ≫ hoPullback.fst _ _ = ((curryMap φ).app (op ⦋1⦌)).app k :=
  hoPullback.lift_fst (congrArg (fun t => t.app k) (curryMap_comp_endpoints φ))

/-- The comparison map keeps the source and the target of an arrow. -/
theorem toBetweenImages_snd :
    (toBetweenImages φ).app k ≫ hoPullback.snd _ _ = (endpoints X).app k :=
  hoPullback.lift_snd (congrArg (fun t => t.app k) (curryMap_comp_endpoints φ))

/-- If `φ` is an isomorphism on objects, its comparison map is a weak equivalence exactly when `φ`
is one on arrows. -/
theorem isWeakEquivalence_iff_of_isIso [IsIso ((curryMap φ).app (op ⦋0⦌))] :
    IsWeakEquivalence ((toBetweenImages φ).app k) ↔
      IsWeakEquivalence (((curryMap φ).app (op ⦋1⦌)).app k) := by
  have h := isWeakEquivalence_hoPullback_fst_of_isIso ((endpoints Y).app k)
    (((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)).app k)
  rw [← toBetweenImages_fst]
  exact ⟨fun h' => h'.comp h, fun h' => .of_comp_right h h'⟩

end

/-! ### Discrete nerves -/

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- An arrow is determined by the string of length one that it forms. -/
theorem mk₁_injective {x y : C} {u v : x ⟶ y} (h : mk₁ u = mk₁ v) : u = v :=
  (Arrow.mk_inj _ _).1 (arrowEquiv.symm.injective h)

/-- For the discrete nerves of small categories, the comparison map of a functor is a weak
equivalence exactly when the functor is fully faithful. -/
theorem isWeakEquivalence_toBetweenImages_iff (F : C ⥤ D) (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toBetweenImages (ofSimplicial.map (discreteNerve.map F.toCatHom))).app k) ↔
      F.Full ∧ F.Faithful := by
  let φ := ofSimplicial.map (discreteNerve.map F.toCatHom)
  let a : ComposableArrows C 1 → ComposableArrows D 1 := (nerveMap F).app (op ⦋1⦌)
  let b : ComposableArrows C 1 → ComposableArrows C 0 × ComposableArrows C 0 := fun x =>
    ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op x,
      (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op x)
  let f : ComposableArrows D 1 → ComposableArrows D 0 × ComposableArrows D 0 := fun y =>
    ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op y,
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op y)
  let g : ComposableArrows C 0 × ComposableArrows C 0 →
      ComposableArrows D 0 × ComposableArrows D 0 := fun z =>
    ((nerveMap F).app (op ⦋0⦌) z.1, (nerveMap F).app (op ⦋0⦌) z.2)
  have e : IsWeakEquivalence ((toBetweenImages φ).app k) ↔
      ∃ w : discrete.map (↾a) ≫ discrete.map (↾f) = discrete.map (↾b) ≫ discrete.map (↾g),
        IsWeakEquivalence (hoPullback.lift w) :=
    ⟨fun h => ⟨congrArg (fun t => t.app k) (curryMap_comp_endpoints φ), h⟩, fun ⟨_, h⟩ => h⟩
  rw [e, exists_isWeakEquivalence_hoPullback_lift_discrete_iff_existsUnique]
  have hb {x y : C} (u : x ⟶ y) : b (mk₁ u) = (mk₀ x, mk₀ y) := Prod.ext (ext₀ rfl) (ext₀ rfl)
  have hf {x y : D} (u : x ⟶ y) : f (mk₁ u) = (mk₀ x, mk₀ y) := Prod.ext (ext₀ rfl) (ext₀ rfl)
  have hg (x y : C) : g (mk₀ x, mk₀ y) = (mk₀ (F.obj x), mk₀ (F.obj y)) :=
    Prod.ext (ext₀ rfl) (ext₀ rfl)
  have ha {x y : C} (u : x ⟶ y) : a (mk₁ u) = mk₁ (F.map u) := ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  constructor
  · rintro ⟨-, h⟩
    refine ⟨⟨fun {x y} u => ?_⟩, ⟨fun {x y} u v huv => ?_⟩⟩
    · obtain ⟨s, ⟨hs, hs'⟩, -⟩ := h (mk₁ u) (mk₀ x, mk₀ y) ((hf u).trans (hg x y).symm)
      obtain ⟨x', y', v, rfl⟩ := mk₁_surjective s
      rw [hb] at hs'
      obtain rfl : x' = x := congrArg (fun z => z.1.obj 0) hs'
      obtain rfl : y' = y := congrArg (fun z => z.2.obj 0) hs'
      exact ⟨v, mk₁_injective ((ha v).symm.trans hs)⟩
    · exact mk₁_injective ((h (mk₁ (F.map u)) (mk₀ x, mk₀ y) ((hf _).trans (hg x y).symm)).unique
        ⟨ha u, hb u⟩ ⟨(ha v).trans (congrArg mk₁ huv.symm), hb v⟩)
  · rintro ⟨_, _⟩
    refine ⟨fun s => ?_, fun s z h => ?_⟩
    · obtain ⟨x, y, u, rfl⟩ := mk₁_surjective s
      rw [ha, hf, hb, hg]
    · obtain ⟨x', y', u, rfl⟩ := mk₁_surjective s
      obtain ⟨x, hx⟩ := mk₀_surjective z.1
      obtain ⟨y, hy⟩ := mk₀_surjective z.2
      obtain rfl : z = (mk₀ x, mk₀ y) := Prod.ext hx hy
      rw [hf, hg] at h
      obtain rfl : x' = F.obj x := congrArg (fun z => z.1.obj 0) h
      obtain rfl : y' = F.obj y := congrArg (fun z => z.2.obj 0) h
      obtain ⟨v, rfl⟩ := F.map_surjective u
      refine ⟨mk₁ v, ⟨ha v, hb v⟩, fun s hs => ?_⟩
      obtain ⟨x'', y'', v', rfl⟩ := mk₁_surjective s
      rw [hb] at hs
      obtain rfl : x'' = x := congrArg (fun z => z.1.obj 0) hs.2
      obtain rfl : y'' = y := congrArg (fun z => z.2.obj 0) hs.2
      rw [F.map_injective (mk₁_injective ((ha v').symm.trans hs.1))]

end Published2.ArrowEnds.Sanity
