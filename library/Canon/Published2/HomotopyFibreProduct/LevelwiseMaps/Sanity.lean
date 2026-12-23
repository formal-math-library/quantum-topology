/-
Tests for `Canon.Published2.HomotopyFibreProduct.LevelwiseMaps`.
-/
import Canon.Published2.HomotopyFibreProduct.LevelwiseMaps
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Tests for the maps of levelwise homotopy fibre products

* A map into the levelwise homotopy fibre product is the same thing as two maps of diagrams and a
  natural family of paths between their images: the two projections recover the two maps.
* The induced maps commute with the projections and compose; they are levelwise weak homotopy
  equivalences when the map of cospans consists of such maps of diagrams of Kan complexes.
-/

namespace Published2.LevelwiseMapsSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory HomotopyFibreProduct

variable {J : Type*} [Category J] {W X Y Z X' Y' Z' X'' Y'' Z'' : J ⥤ SSet.{u}}

/-- A map from a diagram `W` into the levelwise homotopy fibre product is given by maps `a` to `X`
and `b` to `Y` and a natural family of paths from `f (a w)` to `g (b w)`. -/
theorem existsUnique_hom_levelwise (f : X ⟶ Z) (g : Y ⟶ Z) (a : W ⟶ X) (b : W ⟶ Y)
    (p : ∀ j, W.obj j ⟶ pathSpace (Z.obj j))
    (hp : ∀ {j j' : J} (φ : j ⟶ j'), W.map φ ≫ p j' = p j ≫ (ihom Δ[1]).map (Z.map φ))
    (h₀ : ∀ j, a.app j ≫ f.app j = p j ≫ pathSpace.ev (Z.obj j) 0)
    (h₁ : ∀ j, b.app j ≫ g.app j = p j ≫ pathSpace.ev (Z.obj j) 1) :
    ∃! φ : W ⟶ levelwise f g, φ ≫ levelwise.fst f g = a ∧ φ ≫ levelwise.snd f g = b ∧
      ∀ j, φ.app j ≫ hoPullback.path (f.app j) (g.app j) = p j := by
  refine ⟨{ app := fun j => hoPullback.mk (a.app j) (b.app j) (p j) (h₀ j) (h₁ j)
            naturality := fun j j' φ => ?_ }, ⟨?_, ?_, fun j => ?_⟩, ?_⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp [levelwise, hoPullbackFunctor, hp]
  · ext j : 2
    exact hoPullback.mk_fst _ _ _ (h₀ j) (h₁ j)
  · ext j : 2
    exact hoPullback.mk_snd _ _ _ (h₀ j) (h₁ j)
  · exact hoPullback.mk_path _ _ _ (h₀ j) (h₁ j)
  · rintro ψ ⟨rfl, rfl, h⟩
    ext j : 2
    exact hoPullback.hom_ext (hoPullback.mk_fst _ _ _ (h₀ j) (h₁ j)).symm
      (hoPullback.mk_snd _ _ _ (h₀ j) (h₁ j)).symm
      ((h j).trans (hoPullback.mk_path _ _ _ (h₀ j) (h₁ j)).symm)

/-- The two projections at an index are those of the homotopy fibre product of the two maps. -/
theorem levelwise_fst_app_snd_app (f : X ⟶ Z) (g : Y ⟶ Z) (j : J) :
    (levelwise.fst f g).app j = hoPullback.fst (f.app j) (g.app j) ∧
      (levelwise.snd f g).app j = hoPullback.snd (f.app j) (g.app j) :=
  ⟨rfl, rfl⟩

/-- The induced map commutes with the two projections and applies the map of the bases to the
paths. -/
theorem map_comp_proj {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (a : X ⟶ X')
    (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') :
    levelwise.map a b c hf hg ≫ levelwise.fst f' g' = levelwise.fst f g ≫ a ∧
      levelwise.map a b c hf hg ≫ levelwise.snd f' g' = levelwise.snd f g ≫ b ∧
      ∀ j, (levelwise.map a b c hf hg).app j ≫ hoPullback.path (f'.app j) (g'.app j) =
        hoPullback.path (f.app j) (g.app j) ≫ (ihom Δ[1]).map (c.app j) := by
  have hf' j : f.app j ≫ c.app j = a.app j ≫ f'.app j := congrArg (·.app j) hf
  have hg' j : g.app j ≫ c.app j = b.app j ≫ g'.app j := congrArg (·.app j) hg
  refine ⟨?_, ?_, fun j => hoPullback.map_path _ _ _ (hf' j) (hg' j)⟩ <;> ext j : 2
  · exact hoPullback.map_fst _ _ _ (hf' j) (hg' j)
  · exact hoPullback.map_snd _ _ _ (hf' j) (hg' j)

/-- The induced maps of two maps of cospans compose. -/
theorem map_comp_map {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''}
    {g'' : Y'' ⟶ Z''} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : f ≫ c = a ≫ f')
    (hg : g ≫ c = b ≫ g') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'')
    (hf' : f' ≫ c' = a' ≫ f'') (hg' : g' ≫ c' = b' ≫ g'') :
    levelwise.map a b c hf hg ≫ levelwise.map a' b' c' hf' hg' =
      levelwise.map (a ≫ a') (b ≫ b') (c ≫ c') (by rw [reassoc_of% hf, hf', Category.assoc])
        (by rw [reassoc_of% hg, hg', Category.assoc]) := by
  ext j : 2
  exact hoPullback.map_comp (a.app j) (b.app j) (c.app j) (congrArg (·.app j) hf)
    (congrArg (·.app j) hg) (a'.app j) (b'.app j) (c'.app j) (congrArg (·.app j) hf')
    (congrArg (·.app j) hg')

/-- A map of cospans that consists of levelwise weak homotopy equivalences of diagrams of Kan
complexes induces a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_map {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (a : X ⟶ X')
    (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (kan : ∀ j, ∀ K ∈ ({X.obj j, Y.obj j, Z.obj j, X'.obj j, Y'.obj j, Z'.obj j} : Set SSet.{u}),
      SSet.KanComplex K)
    (ha : ∀ j, IsWeakEquivalence (a.app j)) (hb : ∀ j, IsWeakEquivalence (b.app j))
    (hc : ∀ j, IsWeakEquivalence (c.app j)) (j : J) :
    IsWeakEquivalence ((levelwise.map a b c hf hg).app j) := by
  have := kan j (X.obj j) (by simp)
  have := kan j (Y.obj j) (by simp)
  have := kan j (Z.obj j) (by simp)
  have := kan j (X'.obj j) (by simp)
  have := kan j (Y'.obj j) (by simp)
  have := kan j (Z'.obj j) (by simp)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (ha j) (hb j) (hc j)
    (congrArg (·.app j) hf) (congrArg (·.app j) hg)

end Published2.LevelwiseMapsSanity
