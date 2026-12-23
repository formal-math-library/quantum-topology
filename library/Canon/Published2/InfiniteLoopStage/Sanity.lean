/-
Tests for `Canon.Published2.InfiniteLoopStage`: the stages of an infinite loop space.
-/
import Canon.Published2.InfiniteLoopStage
import Canon.Lemmas.Links2.InfiniteLoopStage

/-!
# Tests for the stages of an infinite loop space

* The composite structure maps are the identity, the suspension of loops and their composites.
* The canonical maps are compatible with them and natural, together they reach the whole infinite
  loop space, and two loops have the same image exactly if they agree at a later stage.
* In a spectrum of real lines a loop keeps its value at the centre of the cube, so that the points
  of its first space have different images.
-/

namespace Published2.InfiniteLoopStage.Sanity

open CategoryTheory Limits CobordismProgram Opposite
open scoped Simplicial

variable (E : SequentialSpectrum.{0})

/-- The composite structure map of a stage to itself is the identity. -/
theorem stageMap_refl (n : ℕ) : stageMap E (le_refl n) = 𝟙 _ :=
  (Functor.ofSequence (loopStageSucc E)).map_id n

/-- Composite structure maps compose. -/
theorem stageMap_trans {p q n : ℕ} (h : p ≤ q) (h' : q ≤ n) :
    stageMap E h ≫ stageMap E h' = stageMap E (h.trans h') :=
  ((Functor.ofSequence (loopStageSucc E)).map_comp _ _).symm

/-- The map to the next stage sends a loop `γ` to `(t₀, …, tₙ) ↦ σ (t₀, γ (t₁, …, tₙ))`. -/
theorem stageMap_succ_apply (n : ℕ) (γ : loopStage E n) (t : Fin (n + 1) → unitInterval) :
    (stageMap E n.le_succ γ).1 t = E.structMap n (t 0, γ.1 (Fin.tail t)) := by
  rw [stageMap, Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- The canonical maps are compatible with the structure maps. -/
theorem map_stageMap_comp_toInfiniteLoop {p n : ℕ} (h : p ≤ n) :
    TopCat.toSSet.map (stageMap E h) ≫ toInfiniteLoop E n = toInfiniteLoop E p :=
  (congrArg (· ≫ toInfiniteLoop E n)
    (map_ofSequence_map TopCat.toSSet (loopStageSucc E) p n h).symm).trans
      (colimit.w (loopSystem E) (homOfLE h))

/-- The canonical maps are natural in the spectrum. -/
theorem toInfiniteLoop_naturality {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (n : ℕ) :
    toInfiniteLoop E n ≫ infiniteLoop.map f =
      TopCat.toSSet.map (loopStageMap f n) ≫ toInfiniteLoop E' n :=
  ι_colimMap _ n

/-- Every simplex of the infinite loop space comes from a stage. -/
theorem exists_toInfiniteLoop_eq {k : SimplexCategoryᵒᵖ} (z : (infiniteLoop.obj E).obj k) :
    ∃ (n : ℕ) (x : (TopCat.toSSet.obj (loopStage E n)).obj k),
      (toInfiniteLoop E n).app k x = z :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (loopSystem E))) z

/-- Two simplices of stages have the same image exactly if they agree at a later stage. -/
theorem toInfiniteLoop_eq_iff {k : SimplexCategoryᵒᵖ} {p q : ℕ}
    (x : (TopCat.toSSet.obj (loopStage E p)).obj k)
    (y : (TopCat.toSSet.obj (loopStage E q)).obj k) :
    (toInfiniteLoop E p).app k x = (toInfiniteLoop E q).app k y ↔
      ∃ (n : ℕ) (h : p ≤ n) (h' : q ≤ n), (TopCat.toSSet.map (stageMap E h)).app k x =
        (TopCat.toSSet.map (stageMap E h')).app k y := by
  have key {i j : ℕ} (h : i ≤ j) (z : (TopCat.toSSet.obj (loopStage E i)).obj k) :
      ((loopSystem E).map (homOfLE h)).app k z = (TopCat.toSSet.map (stageMap E h)).app k z :=
    congrArg (fun f : TopCat.toSSet.obj (loopStage E i) ⟶ TopCat.toSSet.obj (loopStage E j) =>
      f.app k z) (map_ofSequence_map TopCat.toSSet (loopStageSucc E) i j h)
  refine (Types.FilteredColimit.isColimit_eq_iff (loopSystem E ⋙ (evaluation _ _).obj k)
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (loopSystem E)))
    (xi := x) (xj := y)).trans ⟨?_, ?_⟩
  · rintro ⟨n, f, g, h⟩
    exact ⟨n, leOfHom f, leOfHom g, (key _ x).symm.trans (h.trans (key _ y))⟩
  · rintro ⟨n, h, h', e⟩
    exact ⟨n, homOfLE h, homOfLE h', (key h x).trans (e.trans (key h' y).symm)⟩

/-- In the spectrum `line`, whose spaces are real lines, the canonical map of the first space to the
infinite loop space is injective. -/
theorem injective_toInfiniteLoop_line (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((toInfiniteLoop line 0).app k) := by
  intro x y h
  obtain ⟨n, h₁, h₂, e⟩ := (toInfiniteLoop_eq_iff line x y).1 h
  apply (TopCat.toSSetObjEquiv (loopStage line 0) k).injective
  ext u t
  have e' := congrArg (fun f => (f u).1 (centre n))
    (congrArg (TopCat.toSSetObjEquiv (loopStage line n) k) e)
  rw [Subsingleton.elim t (centre 0)]
  exact (ofSequence_map_line_centre h₁ _).symm.trans (e'.trans (ofSequence_map_line_centre h₂ _))

end Published2.InfiniteLoopStage.Sanity
