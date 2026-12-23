import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StrandRealisation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralNet

/-!
# Closure traces of the trihedral and tetrahedral networks

In the Temperley–Lieb category at loop value `-[2]` the closed networks of vertices have the
trihedral and the tetrahedral coefficient as closure traces.

## Main results

* `Canon.RobertsDouble.closureTrace_vertexUp_comp_vertexDown`
* `Canon.RobertsDouble.closureTrace_tetrahedralNet`,
  `Canon.RobertsDouble.closureTrace_tetrahedralNet_reflect`
-/

open CategoryTheory

namespace Canon.RobertsDouble

open TL

variable {K : Type*} [Field K] {q : Kˣ} {δ : K} (hδ : δ = -qInt q 2) {r : ℕ}
  (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (hr : 2 ≤ r) {a b c d e f : ℕ}
include hδ hq hr

/-- The closure trace of a vertex on its mirror image is the trihedral coefficient. -/
theorem closureTrace_vertexUp_comp_vertexDown {x y z : ℕ} (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) (h : IsAdmissibleTriple r a b c) :
    closureTrace (vertexUp δ x y z ha hb hc ≫ vertexDown δ x y z ha hb hc) =
      thetaCoefficient q a b c := by
  obtain ⟨S, hθ, -⟩ := exists_strandShift_closureTrace q hδ
  refine smul_left_injective K (one_ne_zero (α := Module.End K ((ℕ → Bool) → K))) ?_
  simp only
  rw [hθ x y z a b c ha hb hc, ← S.thetaClosure_eq_thetaCoefficient hδ hq hr h,
    S.mergeOf_eq q ha hb hc, S.forkOf_eq q ha hb hc]

/-- The closure trace of the tetrahedral network is the tetrahedral coefficient. -/
theorem closureTrace_tetrahedralNet {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ : ℕ}
    (h₁a : x₁ + y₁ = d) (h₁b : y₁ + z₁ = b) (h₁c : x₁ + z₁ = f)
    (h₂a : x₂ + y₂ = c) (h₂b : y₂ + z₂ = a) (h₂c : x₂ + z₂ = b)
    (h₃a : x₃ + y₃ = d) (h₃b : y₃ + z₃ = c) (h₃c : x₃ + z₃ = e)
    (h₄a : x₄ + y₄ = e) (h₄b : y₄ + z₄ = a) (h₄c : x₄ + z₄ = f)
    (h : IsAdmissibleSextuple r a b c d e f) :
    closureTrace (vertexUp δ x₁ y₁ z₁ h₁a h₁b h₁c ≫
        tensorHom δ (𝟙 (TLCat.of δ d)) (vertexUp δ x₂ y₂ z₂ h₂a h₂b h₂c) ≫
          eqToHom (of_congr (add_assoc d c a).symm) ≫
            tensorHom δ (vertexDown δ x₃ y₃ z₃ h₃a h₃b h₃c) (𝟙 (TLCat.of δ a)) ≫
              vertexDown δ x₄ y₄ z₄ h₄a h₄b h₄c) =
      tetrahedralCoefficient q a b c d e f := by
  obtain ⟨S, -, hN⟩ := exists_strandShift_closureTrace q hδ
  refine smul_left_injective K (one_ne_zero (α := Module.End K ((ℕ → Bool) → K))) ?_
  simp only
  rw [hN x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ a b c d e f,
    ← S.tetrahedronClosure_eq_tetrahedralCoefficient hδ hq hr h, S.mergeOf_eq q h₄a h₄b h₄c,
    S.mergeOf_eq q h₃a h₃b h₃c, S.forkOf_eq q h₂a h₂b h₂c, S.forkOf_eq q h₁a h₁b h₁c]
  simp only [mul_assoc]

/-- The closure trace of the mirror image of the tetrahedral network is the tetrahedral
coefficient. -/
theorem closureTrace_tetrahedralNet_reflect {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ : ℕ}
    (h₁a : x₁ + y₁ = d) (h₁b : y₁ + z₁ = b) (h₁c : x₁ + z₁ = f)
    (h₂a : x₂ + y₂ = c) (h₂b : y₂ + z₂ = a) (h₂c : x₂ + z₂ = b)
    (h₃a : x₃ + y₃ = d) (h₃b : y₃ + z₃ = c) (h₃c : x₃ + z₃ = e)
    (h₄a : x₄ + y₄ = e) (h₄b : y₄ + z₄ = a) (h₄c : x₄ + z₄ = f)
    (h : IsAdmissibleSextuple r a b c d e f) :
    closureTrace (vertexUp δ x₄ y₄ z₄ h₄a h₄b h₄c ≫
        tensorHom δ (vertexUp δ x₃ y₃ z₃ h₃a h₃b h₃c) (𝟙 (TLCat.of δ a)) ≫
          eqToHom (of_congr (add_assoc d c a)) ≫
            tensorHom δ (𝟙 (TLCat.of δ d)) (vertexDown δ x₂ y₂ z₂ h₂a h₂b h₂c) ≫
              vertexDown δ x₁ y₁ z₁ h₁a h₁b h₁c) =
      tetrahedralCoefficient q a b c d e f := by
  obtain rfl : δ = PlanarMatching.loopValue (strandCupForm q) (strandCapForm q) :=
    hδ.trans (loopValue_strandCupForm q).symm
  have hp := isSnakePair_strandCupForm q
  refine smul_left_injective K (one_ne_zero (α := Module.End K ((ℕ → Bool) → K))) ?_
  simp only
  rw [← hp.strandShift.tetrahedronClosure_reflect_eq_tetrahedralCoefficient hδ hq hr h,
    hp.strandShift.mergeOf_eq q h₁a h₁b h₁c, hp.strandShift.mergeOf_eq q h₂a h₂b h₂c,
    hp.strandShift.forkOf_eq q h₃a h₃b h₃c, hp.strandShift.forkOf_eq q h₄a h₄b h₄c,
    ← arcCap_mul_strandMap_mul_arcCup hp]
  simp only [strandMap_comp hp, strandMap_eqToHom, strandMap_tensorHom hp, strandMap_id,
    strandMap_vertexUp q hp (loopValue_strandCupForm q),
    strandMap_vertexDown q hp (loopValue_strandCupForm q), one_mul, map_one, mul_one, mul_assoc]

end Canon.RobertsDouble
