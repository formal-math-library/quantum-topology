import Canon.Lemmas.Links3.PolyhedralGluing.LensSpace
import Canon.Lemmas.Links3.PolyhedralGluing.Parallelity
import Canon.Published3.PolyhedralGluing.Parallelity

/-!
# Tests for the regions between parallel discs
-/

namespace Published3.PolyhedralGluing.Surface

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} {S : G.Surface}

/-- Property. Either all gaps of a region lie at a region between parallel discs, or none of them.
-/
theorem isParallel_iff_of_isStep {x y : Place S.count} (h : S.IsStep x y) :
    S.IsParallel x ↔ S.IsParallel y :=
  ⟨fun hx => hx.of_isStep h, fun hy => hy.of_isStep h.symm⟩

/-- Property. No gap at a vertex lies at a region between parallel discs. -/
theorem not_isParallel_of_val_eq_zero {x : Place S.count} (hx : x.2.1 = 0) : ¬ S.IsParallel x :=
  fun h => h.ne.1 hx

/-- In the example the gaps between parallel spheres are those with the numbers `1`, `2`, `6`, `7`
on a side. -/
def IsLensGap (x : Place lensSpheres.count) : Prop :=
  x.2.1 = 1 ∨ x.2.1 = 2 ∨ x.2.1 = 6 ∨ x.2.1 = 7

instance : DecidablePred IsLensGap := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- In the example exactly the gaps between parallel spheres are ends of strips. -/
theorem exists_isStrip_lensSpheres_iff (x : Place lensSpheres.count) :
    (∃ z, lensSpheres.IsStrip x z) ↔ IsLensGap x := by
  have key : ∀ x : Place lensSpheres.count, (∃ p : Crossing lensSpheres.count, x = p.place ∧
      ∃ q : Crossing lensSpheres.count, (lens 3 1).nextPlace lensSpheres.count x = q.place ∧
        lensSpheres.arc p ≠ q ∧ (lens 3 1).nextPlace lensSpheres.count (lensSpheres.arc q).place =
          (lensSpheres.arc p).place) ↔ IsLensGap x := by
    decide +kernel
  refine Iff.trans ⟨?_, ?_⟩ (key x)
  · rintro ⟨_, p, q, h1, h2, h3, rfl, h4⟩
    exact ⟨p, h2, q, h3, h1, h4⟩
  · rintro ⟨p, h2, q, h3, h1, h4⟩
    exact ⟨_, p, q, h1, h2, h3, rfl, h4⟩

/-- Value. Three spheres around the vertex of the lens space `L(3, 1)` and a small sphere around the
middle of the edge: exactly the gaps between the three spheres lie at regions between parallel
discs. Neither the gaps between different spheres nor the gap in the small sphere do. -/
theorem isParallel_lensSpheres_iff (x : Place lensSpheres.count) :
    lensSpheres.IsParallel x ↔ x.2.1 = 1 ∨ x.2.1 = 2 ∨ x.2.1 = 6 ∨ x.2.1 = 7 := by
  refine ⟨fun h => (exists_isStrip_lensSpheres_iff x).1 (h x .refl), fun h y hy => ?_⟩
  rw [exists_isStrip_lensSpheres_iff]
  induction hy with
  | refl => exact h
  | tail _ hs ih =>
    obtain rfl | hs := hs
    · have key : ∀ z : Place lensSpheres.count, IsLensGap z →
          IsLensGap (reverseGap (lens 3 1).flip lensSpheres.count_flip z) := by decide
      exact key _ ih
    · exact (exists_isStrip_lensSpheres_iff _).1 ⟨_, hs.symm⟩

end Published3.PolyhedralGluing.Surface
