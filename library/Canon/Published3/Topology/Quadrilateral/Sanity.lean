import Canon.Lemmas.Links2.PlanePolygon.EdgePath
import Canon.Published3.Topology.Quadrilateral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Affine

/-!
# Tests of topological quadrilaterals

* Four paths are the sides of a quadrilateral exactly when they are injective, each meets the next
  one in the common corner only, and opposite ones are disjoint.
* The straight quadrilaterals are the simple polygons with four vertices; the unit square is one.
* No corner is used twice.
-/

namespace Published3

open Set unitInterval

variable {X : Type*} [TopologicalSpace X] {p : Fin 4 → X} {s : ∀ i, Path (p i) (p (i + 1))}

/-- Property. Four paths from corner to corner are the sides of a quadrilateral exactly when each is
injective, two that follow each other have only their common corner in common, and opposite ones are
disjoint. -/
theorem isQuadrilateral_iff : IsQuadrilateral s ↔ (∀ i, Function.Injective (s i)) ∧
    (∀ i, range (s i) ∩ range (s (i + 1)) = {p (i + 1)}) ∧
      ∀ i, Disjoint (range (s i)) (range (s (i + 2))) := by
  have h4 : ∀ i : Fin 4, i + 1 ≠ i ∧ i + 1 + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 + 1 ≠ i ∧ i + 1 ≠ i + 2 := by
    decide
  have h0 : ∀ i : Fin 4, (i, (0 : I)) ∈ {x : Fin 4 × I | x.2 < 1} :=
    fun _ => (one_pos : (0 : I) < 1)
  constructor
  · intro h
    have key : ∀ {i j : Fin 4} {a b : I}, s i a = s j b → (i = j ∧ a = b) ∨
        (i + 1 = j ∧ a = 1) ∨ (j + 1 = i ∧ b = 1) := by
      intro i j a b hab
      rcases (le_one' : a ≤ 1).lt_or_eq with ha | rfl <;>
        rcases (le_one' : b ≤ 1).lt_or_eq with hb | rfl
      · exact Or.inl (Prod.ext_iff.1 (@h (i, a) ha (j, b) hb hab))
      · rw [(s j).target, ← (s (j + 1)).source] at hab
        exact Or.inr (Or.inr ⟨(Prod.ext_iff.1 (@h (i, a) ha (j + 1, 0) (h0 _) hab)).1.symm, rfl⟩)
      · rw [(s i).target, ← (s (i + 1)).source] at hab
        exact Or.inr (Or.inl ⟨(Prod.ext_iff.1 (@h (i + 1, 0) (h0 _) (j, b) hb hab)).1, rfl⟩)
      · rw [(s i).target, (s j).target, ← (s (i + 1)).source, ← (s (j + 1)).source] at hab
        exact Or.inl ⟨add_right_cancel
          (Prod.ext_iff.1 (@h (i + 1, 0) (h0 _) (j + 1, 0) (h0 _) hab)).1, rfl⟩
    refine ⟨fun i a b hab => ?_, fun i => ?_, fun i => disjoint_left.2 ?_⟩
    · rcases key hab with h1 | h1 | h1
      exacts [h1.2, absurd h1.1 (h4 i).1, absurd h1.1 (h4 i).1]
    · refine Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨⟨1, (s i).target⟩, ⟨0, (s (i + 1)).source⟩⟩)
      rintro x ⟨⟨a, rfl⟩, b, hab⟩
      rcases key hab.symm with h1 | h1 | h1
      · exact absurd h1.1.symm (h4 i).1
      · rw [h1.2, (s i).target]
        rfl
      · exact absurd h1.1 (h4 i).2.1
    · rintro x ⟨a, rfl⟩ ⟨b, hab⟩
      rcases key hab.symm with h1 | h1 | h1
      exacts [(h4 i).2.2.1 h1.1.symm, (h4 i).2.2.2.2 h1.1, (h4 i).2.2.2.1 h1.1]
  · rintro ⟨hinj, hnext, hopp⟩
    have key : ∀ {i : Fin 4} {a b : I}, a < 1 → s i a ≠ s (i + 1) b := fun {i a b} ha hab => by
      have h1 : s i a ∈ ({p (i + 1)} : Set X) := hnext i ▸ ⟨⟨a, rfl⟩, b, hab.symm⟩
      exact ha.ne (hinj i (h1.trans (s i).target.symm))
    rintro ⟨i, a⟩ ha ⟨j, b⟩ hb hab
    have h5 : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by decide
    rcases h5 i j with rfl | rfl | rfl | rfl
    · exact congrArg (Prod.mk j) (hinj j hab)
    · exact (key ha hab).elim
    · exact (disjoint_left.1 (hopp i) ⟨a, rfl⟩ ⟨b, hab.symm⟩).elim
    · exact (key hb hab.symm).elim

/-- Property. If the sides are straight, they are the sides of a quadrilateral exactly when their
ends are the vertices of a simple polygon. -/
theorem isQuadrilateral_iff_isSimple {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {p : Polygon E 4} {s : ∀ i, Path (p i) (p (i + 1))}
    (hs : ∀ i (t : I), s i t = AffineMap.lineMap (p i) (p (i + 1)) (t : ℝ)) :
    IsQuadrilateral s ↔ Published2.Polygon.IsSimple p := by
  have h1 : ∀ i (t : I), s i t = p.edgePath ℝ i t := fun i t => by
    rw [hs, Polygon.edgePath, finRotate_apply]
  rw [Published2.Polygon.isSimple_iff_injOn_edgePath]
  constructor
  · refine fun h => ⟨by norm_num, ?_⟩
    rintro ⟨i, a⟩ ⟨-, ha⟩ ⟨j, b⟩ ⟨-, hb⟩ hab
    have h2 := Prod.ext_iff.1 (@h (i, ⟨a, ha.1, ha.2.le⟩) ha.2 (j, ⟨b, hb.1, hb.2.le⟩) hb.2
      ((h1 i ⟨a, _⟩).trans (hab.trans (h1 j ⟨b, _⟩).symm)))
    exact Prod.ext h2.1 (congrArg Subtype.val h2.2)
  · rintro ⟨-, h⟩ ⟨i, a⟩ ha ⟨j, b⟩ hb hab
    have h2 := Prod.ext_iff.1 (@h (i, a) ⟨mem_univ _, a.2.1, ha⟩ (j, b) ⟨mem_univ _, b.2.1, hb⟩
      ((h1 _ _).symm.trans (hab.trans (h1 _ _))))
    exact Prod.ext h2.1 (Subtype.ext h2.2)

/-- Example. The sides of the unit square are the sides of a quadrilateral. -/
theorem exists_isQuadrilateral_square :
    ∃ s : ∀ i : Fin 4, Path (![0, 1, 1 + Complex.I, Complex.I] i)
      (![0, 1, 1 + Complex.I, Complex.I] (i + 1)), IsQuadrilateral s := by
  let p : Polygon ℂ 4 := ⟨![0, 1, 1 + Complex.I, Complex.I]⟩
  refine ⟨fun i => ⟨⟨fun t => AffineMap.lineMap (p i) (p (i + 1)) (t : ℝ),
      AffineMap.lineMap_continuous.comp continuous_subtype_val⟩,
    by simp [p], by simp [p]⟩, (isQuadrilateral_iff_isSimple (p := p) fun _ _ => rfl).2
      (Published2.Polygon.isSimple_iff_injOn_edgePath.2 ⟨by norm_num, ?_⟩)⟩
  rintro ⟨i, a⟩ ⟨-, ha0, ha1⟩ ⟨j, b⟩ ⟨-, hb0, hb1⟩ hab
  simp only [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module] at hab
  fin_cases i <;> fin_cases j <;> simp [p, Complex.ext_iff] at hab ha0 ha1 hb0 hb1 ⊢ <;>
    first | exact hab | linarith [hab.1, hab.2]

/-- Non-example. The corners of a quadrilateral are different points. -/
theorem IsQuadrilateral.corner_injective (h : IsQuadrilateral s) : Function.Injective p :=
  fun i j hij => (Prod.ext_iff.1 (@h (i, 0) (one_pos : (0 : I) < 1) (j, 0) (one_pos : (0 : I) < 1)
    ((s i).source.trans (hij.trans (s j).source.symm)))).1

end Published3
