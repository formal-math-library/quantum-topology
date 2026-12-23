/-
Tests for the ends of the spaces of holomorphic rectangles that the hat theory counts.
-/
import Canon.Lemmas.Published5.LineEnds
import Canon.Lemmas.Published5.SlitLines
import Canon.Published5.HatRectangleEnds
import Canon.Published5.RectangleEnds.Sanity

/-!
# Tests for `Published5.IsHatRectangleEnd`

Four lines through the origin of the plane are the curves, and there is one class of rectangles.

* Example: for lines in the order of their angles and basepoints off them, the hat theory counts the
  two ends of a half-line of constant rectangles, one for each of the two broken rectangles.
* Non-examples: it counts no end when a basepoint is the origin, and none for lines in the reversed
  order, where the class has index minus one.

For the unit circle and three lines through its centre the rectangles of a class run over a sector.

* Example: with basepoints off the curves the hat theory counts the two ends of this space exactly
  when no basepoint is in the sector.
-/

noncomputable section

open scoped Manifold Real
open HeegaardFloer FloerAnalysis TriangleModel

namespace Published5

namespace HatRectangleEndsSanity

open ConcurrentLines

variable {θ : Fin 4 → ℝ} {k : ℕ} {p : Fin k → ℂ}

/-- Example. For lines in the order of their angles and basepoints off them there are two broken
rectangles, and each of them is the model of one of the two ends of a line of rectangles. -/
theorem exists_isHatRectangleEnd_lines (hθ : StrictMono θ) (hπ : θ 3 < θ 0 + π)
    (hp : ∀ i j, p i ∉ line (θ j)) :
    ∃ (b : Bool → BrokenRectangle 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) (fun i => torus (lines θ i))
        (pt 0) (pt 0) (pt 0) (pt 0))
      (γ : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) (lineClass θ))),
      Function.Bijective b ∧ (∀ i, IsHatRectangleEnd p (b i) γ ↔ i = true) ∧
        ∀ i, IsHatRectangleEnd p (b i) (γ ∘ Neg.neg) ↔ i = false := by
  obtain ⟨b, b', γ, h, h', hc⟩ := exists_isRectangleEnd_lineClass
    fun _ _ hij => (angle_of_strictMono hθ hπ hij).2
  have h1 := isWFreeRectangle_lineClass hp
  have h2 := (isRectangleIndex_lineClass.1 hθ hπ).2 rfl
  have h3 := RectangleEndsSanity.not_isRectangleEnd_neg h
  have h4 : ¬IsRectangleEnd b' γ := fun h => RectangleEndsSanity.not_isRectangleEnd_neg h h'
  have hne : b ≠ b' := fun e => h4 (e ▸ h)
  refine ⟨fun i => cond i b b', γ, ⟨fun i j hij => ?_, fun c => ?_⟩, fun i => ?_, fun i => ?_⟩
  · cases i <;> cases j
    exacts [rfl, (hne hij.symm).elim, (hne hij).elim, rfl]
  · obtain rfl | rfl := hc c
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  · cases i
    exacts [⟨fun h => (h4 h.2.2).elim, nofun⟩, ⟨fun _ => rfl, fun _ => ⟨h1, h2, h⟩⟩]
  · cases i
    exacts [⟨fun _ => rfl, fun _ => ⟨h1, h2, h'⟩⟩, ⟨fun h => (h3 h.2.2).elim, nofun⟩]

/-- Example. The curves are the unit circle and the lines through its centre at the angles `-π / 3`,
`0` and `π / 3`.  The rectangles in one class form a line, and none of them is constant.  For
basepoints off the curves the hat theory counts the two ends exactly when no basepoint is in the
open sector between the outer lines, over which the rectangles run. -/
theorem exists_isHatRectangleEnd_sector :
    ∃ (b : Bool → BrokenRectangle 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun i => torus (SlitSector.curves i)) (pt (Complex.exp ((-(π / 3) : ℝ) * Complex.I)))
        (pt 0) (pt 0) (pt (Complex.exp ((π / 3 : ℝ) * Complex.I))))
      (γ : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) SlitSector.sectorClass)),
      (∀ t, (Set.range (γ t).1.2).Nontrivial) ∧
        ∀ {k : ℕ} {p : Fin k → ℂ}, (∀ i j, p i ∉ SlitSector.curves j 0) →
          (IsHatRectangleEnd p (b true) γ ↔ ∀ i, min 1 (2 * (p i).re) ≤ ‖p i‖) ∧
          (IsHatRectangleEnd p (b false) (γ ∘ Neg.neg) ↔ ∀ i, min 1 (2 * (p i).re) ≤ ‖p i‖) := by
  obtain ⟨b, b', γ, h, h'⟩ := SlitSector.exists_isRectangleEnd_sectorClass
  refine ⟨fun i => cond i b b', γ, fun t => ?_, fun hp => ?_⟩
  · obtain ⟨h0, h1⟩ := SlitSector.rectangleModuli_sectorClass.subset (γ t).2
    refine Set.not_subsingleton_iff.1 fun hs => SlitSector.slit_ne_const h0
      (SlitSector.slit (γ t).1.1 0) (ContinuousMap.ext fun z => ?_)
    have := hs ⟨z, rfl⟩ ⟨0, rfl⟩
    rw [h1, symDisk_apply, symDisk_apply] at this
    exact congrFun (TorusModel.mk_injective this) 0
  · have h0 := SlitSector.isRectangleIndex_sectorClass
    rw [← SlitSector.isWFreeRectangle_sectorClass_iff hp]
    exact ⟨⟨fun h => h.1, fun h1 => ⟨h1, h0, h⟩⟩, fun h => h.1, fun h1 => ⟨h1, h0, h'⟩⟩

variable {P : Fin 4 → Fin 4 → EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1)}
  {K : Fin 4 → Fin 4 → Fin 4 → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1)}
  {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1)}
  {x y v w : SymmetricProductSpace ℂ 1}
  {φ : RectangleClass (torus (lines θ 0)) (torus (lines θ 1)) (torus (lines θ 2))
    (torus (lines θ 3)) x y v w}
  {b : BrokenRectangle 𝓘(ℝ, Fin 1 → ℂ) P K J (fun i => torus (lines θ i)) x y v w}
  {γ : ℝ → ↥(rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) J φ)}

/-- Non-example. With a basepoint at the common point of the lines no end is counted. -/
theorem not_isHatRectangleEnd_of_eq_zero (hθ : StrictMono θ) (hπ : θ 3 < θ 0 + π) {i : Fin k}
    (hp : p i = 0) : ¬IsHatRectangleEnd p b γ := fun h =>
  (forall_rectangleClass_iff (fun _ _ hij => (angle_of_strictMono hθ hπ hij).2)
    (Q := fun _ _ _ _ φ => ¬IsWFreeRectangle p φ)).2 (fun h => absurd ((h i 0).2 rfl)
      (not_isRectangleMultiplicity_of_vertex (P := fun _ => 0) (k := 0) hp.symm _)) _ _ _ _ φ h.1

/-- Non-example. For lines in the reversed order no end is counted. -/
theorem not_isHatRectangleEnd_of_strictAnti (hθ : StrictAnti θ) (hπ : θ 0 < θ 3 + π) :
    ¬IsHatRectangleEnd p b γ := fun h =>
  (forall_rectangleClass_iff (fun _ _ hij => (angle_of_strictAnti hθ hπ hij).2)
    (Q := fun _ _ _ _ φ => ¬IsRectangleIndex (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) φ 1)).2
      (fun h => absurd ((isRectangleIndex_lineClass.2 hθ hπ).1 h) (by decide)) _ _ _ _ φ h.2.1

end HatRectangleEndsSanity

end Published5

end
