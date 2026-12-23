import Canon.AlgebraicTopology.Quasicategory.Comma.Sanity
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.FurtherNotions.MathlibLinks.CommaCategoryNerve
import Canon.Published2.InfinityCat.CommaObject

/-!
# Tests for the comma cone and the maps into a comma object

* `ι₀_cone`, `ι₁_cone`: the ends of the cone are the images of the two projections.
* `lift_source`, `lift_target`, `whiskerRight_lift_cone`, `hom_ext`: the universal property. A map
  into `p ↓ q` is the same as two maps and a homotopy between their images in `B`.
* `source_ne_target`, `exists_cone_eq_id`: in the arrows of `Δ[1]` the two projections differ, and
  the cone carries the identity of `Δ[1]`.
* `exists_nerve_iso`: for two functors, the projections and the cone are those of Mathlib's comma
  category.
* `map_source`, `map_target`, `whiskerRight_map_cone`, `map_id`, `map_comp`: the maps between
  comma objects.
-/

namespace Published2.CommaObject.Sanity

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed SimplicialCategory Simplicial SSet Opposite

noncomputable section

variable {E F B T : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- The cone is the cylinder that the library gives to the identity of the comma object. -/
theorem commaCylinder_id : commaCylinder (𝟙 (comma p q)) = cone p q :=
  congrArg (fun a : comma p q ⟶ (ihom Δ[1]).obj B => (β_ (comma p q) Δ[1]).hom ≫ uncurry a)
    (Category.id_comp (comma.toArrow p q))

/-- The cone starts at the image of the first projection. -/
theorem ι₀_cone : ι₀ ≫ cone p q = source p q ≫ p := by
  rw [← commaCylinder_id, ι₀_commaCylinder, Category.id_comp, source, Category.assoc]

/-- The cone ends at the image of the second projection. -/
theorem ι₁_cone : ι₁ ≫ cone p q = target p q ≫ q := by
  rw [← commaCylinder_id, ι₁_commaCylinder, Category.id_comp, target, Category.assoc]

variable {p q}

/-- The arrows of a map into `p ↓ q`, read off from the cone. -/
theorem uncurry_comp_toArrow (g : T ⟶ comma p q) :
    uncurry (g ≫ comma.toArrow p q) = (β_ _ _).hom ≫ g ▷ Δ[1] ≫ cone p q := by
  rw [cone, BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]
  exact uncurry_natural_left _ _

/-- A map into `p ↓ q` is determined by its two projections and its homotopy. -/
theorem hom_ext {g g' : T ⟶ comma p q} (h₁ : g ≫ source p q = g' ≫ source p q)
    (h₂ : g ≫ target p q = g' ≫ target p q)
    (h : g ▷ Δ[1] ≫ cone p q = g' ▷ Δ[1] ≫ cone p q) : g = g' := by
  refine pullback.hom_ext (uncurry_injective ((uncurry_comp_toArrow g).trans
    ((congrArg _ h).trans (uncurry_comp_toArrow g').symm)))
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)

section Universal

variable (e : T ⟶ E) (f : T ⟶ F) (α : T ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ α = e ≫ p) (h₁ : ι₁ ≫ α = f ≫ q)

private theorem lift_toProd :
    lift e f α h₀ h₁ ≫ comma.toProd p q = CartesianMonoidalCategory.lift e f :=
  pullback.lift_snd _ _ _

/-- The map given by `e`, `f` and a homotopy lies over `e`. -/
theorem lift_source : lift e f α h₀ h₁ ≫ source p q = e := by
  rw [source, reassoc_of% lift_toProd, lift_fst]

/-- The map given by `e`, `f` and a homotopy lies over `f`. -/
theorem lift_target : lift e f α h₀ h₁ ≫ target p q = f := by
  rw [target, reassoc_of% lift_toProd, lift_snd]

/-- The map given by `e`, `f` and a homotopy carries the cone to this homotopy. -/
theorem whiskerRight_lift_cone : lift e f α h₀ h₁ ▷ Δ[1] ≫ cone p q = α :=
  (cancel_epi (β_ (Δ[1] : SSet.{u}) T).hom).1 <|
    (uncurry_comp_toArrow (lift e f α h₀ h₁)).symm.trans
      ((congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _))

end Universal

/-- In the arrows of `Δ[1]` the two projections differ: the identity of `Δ[1]` is an arrow from
the vertex `0` to the vertex `1`. -/
theorem source_ne_target :
    source (𝟙 (Δ[1] : SSet.{0})) (𝟙 _) ≠ target (𝟙 (Δ[1] : SSet.{0})) (𝟙 _) := by
  obtain ⟨x, -, -, hx⟩ := CommaSanity.comma_toProd_id_exists_ne
  exact fun h => hx (congrArg (fun φ => φ.app (op ⦋0⦌) x) h)

/-- The cone carries the identity of `Δ[1]` as one of the arrows of `Δ[1]`. -/
theorem exists_cone_eq_id :
    ∃ x : (comma (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)) _⦋0⦌,
      CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ cone (𝟙 (Δ[1] : SSet.{0})) (𝟙 _) = 𝟙 _ := by
  refine ⟨(lift (const (stdSimplex.obj₀Equiv.symm 0)) (const (stdSimplex.obj₀Equiv.symm 1))
    (snd Δ[0] _) (by simp) (by simp)).app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  rw [← const_comp, ← lift_whiskerRight, Category.assoc, whiskerRight_lift_cone, lift_snd]

/-- For two functors `G : A ⥤ C` and `H : A' ⥤ C` the comma object of the nerves is the nerve of
the comma category: the two projections are the nerves of its projections, and the cone is that of
its natural transformation. -/
theorem exists_nerve_iso {A A' C : Type (max u v)} [Category.{v} A] [Category.{v} A']
    [Category.{v} C] (G : A ⥤ C) (H : A' ⥤ C) :
    ∃ i : nerve (Comma G H) ≅ comma (nerveMap G) (nerveMap H),
      i.hom ≫ source _ _ = nerveMap (Comma.fst G H) ∧
        i.hom ≫ target _ _ = nerveMap (Comma.snd G H) ∧
          i.hom ▷ Δ[1] ≫ cone _ _ = InfinityCat.nerveHomotopy (Comma.natTrans G H) := by
  obtain ⟨i, h, h'⟩ := FurtherNotions.exists_nerve_comma_iso G H
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [source, reassoc_of% h, lift_fst]
  · rw [target, reassoc_of% h, lift_snd]
  · exact (cancel_epi (β_ (Δ[1] : SSet.{max u v}) _).hom).1 <|
      (uncurry_comp_toArrow i.hom).symm.trans ((congrArg uncurry h').trans (uncurry_curry _))

section Map

variable {E' F' B' E'' F'' B'' : SSet.{u}} {p' : E' ⟶ B'} {q' : F' ⟶ B'} {p'' : E'' ⟶ B''}
  {q'' : F'' ⟶ B''} (e : E ⟶ E') (f : F ⟶ F') (b : B ⟶ B') (he : e ≫ p' = p ≫ b)
  (hf : f ≫ q' = q ≫ b)

private theorem map_toProd :
    map e f b he hf ≫ comma.toProd p' q' = comma.toProd p q ≫ (e ⊗ₘ f) :=
  pullback.lift_snd _ _ _

/-- The map between comma objects lies over `e`. -/
@[reassoc]
theorem map_source : map e f b he hf ≫ source p' q' = source p q ≫ e := by
  simp [source, reassoc_of% map_toProd]

/-- The map between comma objects lies over `f`. -/
@[reassoc]
theorem map_target : map e f b he hf ≫ target p' q' = target p q ≫ f := by
  simp [target, reassoc_of% map_toProd]

/-- The map between comma objects applies `b` to the arrows. -/
@[reassoc]
theorem whiskerRight_map_cone : map e f b he hf ▷ Δ[1] ≫ cone p' q' = cone p q ≫ b := by
  refine (cancel_epi (β_ (Δ[1] : SSet.{u}) _).hom).1 <|
    (uncurry_comp_toArrow (map e f b he hf)).symm.trans ?_
  refine (congrArg uncurry (pullback.lift_fst _ _ _)).trans ?_
  refine (uncurry_natural_right (comma.toArrow p q) b).trans ?_
  simp [cone]

/-- The identity of a diagram gives the identity. -/
theorem map_id : map (p := p) (q := q) (𝟙 E) (𝟙 F) (𝟙 B) (by simp) (by simp) = 𝟙 _ :=
  hom_ext (by simp [map_source]) (by simp [map_target]) (by simp [whiskerRight_map_cone])

/-- A composite of maps of diagrams gives the composite. -/
theorem map_comp (e' : E' ⟶ E'') (f' : F' ⟶ F'') (b' : B' ⟶ B'') (he' : e' ≫ p'' = p' ≫ b')
    (hf' : f' ≫ q'' = q' ≫ b') :
    map (p := p) (q := q) (e ≫ e') (f ≫ f') (b ≫ b') (by rw [Category.assoc, he', reassoc_of% he])
        (by rw [Category.assoc, hf', reassoc_of% hf]) =
      map e f b he hf ≫ map e' f' b' he' hf' := by
  refine hom_ext ?_ ?_ ?_
  · rw [map_source, Category.assoc, map_source, map_source_assoc]
  · rw [map_target, Category.assoc, map_target, map_target_assoc]
  · rw [whiskerRight_map_cone, comp_whiskerRight, Category.assoc, whiskerRight_map_cone,
      whiskerRight_map_cone_assoc]

end Map

end

end Published2.CommaObject.Sanity
