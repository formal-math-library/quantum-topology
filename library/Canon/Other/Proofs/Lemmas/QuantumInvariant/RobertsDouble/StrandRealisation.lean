import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StrandVertex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Vertex

/-!
# Closed networks of vertices as products of strands

The operators of the vertices of the Temperley–Lieb category are forks and merges, so the closure
traces of the trihedral and tetrahedral networks are the closures of products of forks and merges
in an algebra with a shift at loop value `-[2]`.

## Main results

* `Canon.TL.strandMap_vertexUp`, `Canon.TL.strandMap_vertexDown`
* `Canon.RobertsDouble.exists_strandShift_closureTrace`
-/

noncomputable section

open CategoryTheory

namespace Canon

open PlanarMatching TL

variable {K : Type*} [Field K] (q : Kˣ) {L : Type*} [Fintype L] [DecidableEq L]
  {c₀ d₀ : L → L → K} (hp : IsSnakePair c₀ d₀) (hδ : loopValue c₀ d₀ = -qInt q 2) {a b c : ℕ}

namespace TL

/-- The matching of a vertex goes to shifted nested cups. -/
theorem strandMap_vertexMatching (x y z : ℕ) (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) :
    strandMap c₀ d₀ (diagram (loopValue c₀ d₀) (vertexMatching x y z ha hb hc)) =
      hp.strandShift.sh x (hp.strandShift.arcCup y) := by
  rw [vertexMatching, diagram_cast, strandMap_comp hp, strandMap_comp hp, strandMap_eqToHom,
    strandMap_eqToHom, ← tensorHom_diagram, ← tensorHom_diagram, diagram_id, diagram_id,
    strandMap_tensorHom hp, strandMap_tensorHom hp, strandMap_id, strandMap_id,
    strandMap_nestedCup hp]
  simp

/-- The matching of a vertex upside down goes to shifted nested caps. -/
theorem strandMap_vertexMatching_reflect (x y z : ℕ) (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) :
    strandMap c₀ d₀ (diagram (loopValue c₀ d₀) (vertexMatching x y z ha hb hc).reflect) =
      hp.strandShift.sh x (hp.strandShift.arcCap y) := by
  rw [vertexMatching, reflect_cast, reflect_tensor, reflect_tensor, reflect_id, reflect_id,
    ← nestedCap, diagram_cast, strandMap_comp hp, strandMap_comp hp, strandMap_eqToHom,
    strandMap_eqToHom, ← tensorHom_diagram, ← tensorHom_diagram, diagram_id, diagram_id,
    strandMap_tensorHom hp, strandMap_tensorHom hp, strandMap_id, strandMap_id,
    strandMap_nestedCap hp]
  simp

include hδ

/-- A vertex opening upwards goes to a fork. -/
theorem strandMap_vertexUp (x y z : ℕ) (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    strandMap c₀ d₀ (vertexUp (loopValue c₀ d₀) x y z ha hb hc) =
      hp.strandShift.fork q x y z := by
  rw [vertexUp, strandMap_comp hp, strandMap_comp hp, strandMap_tensorHom hp,
    strandMap_vertexMatching hp, strandMap_jonesWenzl q hp hδ, strandMap_jonesWenzl q hp hδ,
    strandMap_jonesWenzl q hp hδ, StrandShift.fork, ha, hb, hc]

/-- A vertex opening downwards goes to a merge. -/
theorem strandMap_vertexDown (x y z : ℕ) (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    strandMap c₀ d₀ (vertexDown (loopValue c₀ d₀) x y z ha hb hc) =
      hp.strandShift.merge q x y z := by
  rw [vertexDown, strandMap_comp hp, strandMap_comp hp, strandMap_tensorHom hp,
    strandMap_vertexMatching_reflect hp, strandMap_jonesWenzl q hp hδ,
    strandMap_jonesWenzl q hp hδ, strandMap_jonesWenzl q hp hδ, StrandShift.merge, ha, hb, hc]

end TL

namespace RobertsDouble

/-- The form of a cup at loop value `-q - q⁻¹`. -/
def strandCupForm : Bool → Bool → K
  | false, true => 1
  | true, false => -((q⁻¹ : Kˣ) : K)
  | _, _ => 0

/-- The form of a cap at loop value `-q - q⁻¹`. -/
def strandCapForm : Bool → Bool → K
  | false, true => -(q : K)
  | true, false => 1
  | _, _ => 0

/-- The forms of cups and caps straighten each other. -/
theorem isSnakePair_strandCupForm : IsSnakePair (strandCupForm q) (strandCapForm q) := by
  constructor <;> intro x y <;> cases x <;> cases y <;> simp [strandCupForm, strandCapForm]

/-- The loop value of the forms of cups and caps is `-[2]`. -/
theorem loopValue_strandCupForm : loopValue (strandCupForm q) (strandCapForm q) = -qInt q 2 := by
  simp [loopValue, strandCupForm, strandCapForm, qInt, qNat, Finset.sum_range_succ]

/-- In some algebra with a shift at loop value `-[2]`, closure traces of the trihedral and of the
tetrahedral network of vertices are closures of products of forks and merges. -/
theorem exists_strandShift_closureTrace {δ : K} (hδ : δ = -qInt q 2) :
    ∃ S : StrandShift δ (Module.End K ((ℕ → Bool) → K)),
      (∀ (x y z a b c : ℕ) (ha : x + y = a) (hb : y + z = b) (hc : x + z = c),
        closureTrace (vertexUp δ x y z ha hb hc ≫ vertexDown δ x y z ha hb hc) •
            (1 : Module.End K ((ℕ → Bool) → K)) =
          S.arcCap c * (S.merge q x y z * S.fork q x y z) * S.arcCup c) ∧
      ∀ (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ a b c d e f : ℕ)
        (h₁a : x₁ + y₁ = d) (h₁b : y₁ + z₁ = b) (h₁c : x₁ + z₁ = f)
        (h₂a : x₂ + y₂ = c) (h₂b : y₂ + z₂ = a) (h₂c : x₂ + z₂ = b)
        (h₃a : x₃ + y₃ = d) (h₃b : y₃ + z₃ = c) (h₃c : x₃ + z₃ = e)
        (h₄a : x₄ + y₄ = e) (h₄b : y₄ + z₄ = a) (h₄c : x₄ + z₄ = f),
        closureTrace (vertexUp δ x₁ y₁ z₁ h₁a h₁b h₁c ≫
            tensorHom δ (𝟙 (TLCat.of δ d)) (vertexUp δ x₂ y₂ z₂ h₂a h₂b h₂c) ≫
              eqToHom (of_congr (add_assoc d c a).symm) ≫
                tensorHom δ (vertexDown δ x₃ y₃ z₃ h₃a h₃b h₃c) (𝟙 (TLCat.of δ a)) ≫
                  vertexDown δ x₄ y₄ z₄ h₄a h₄b h₄c) • (1 : Module.End K ((ℕ → Bool) → K)) =
          S.arcCap f * (S.merge q x₄ y₄ z₄ * S.merge q x₃ y₃ z₃ * S.sh d (S.fork q x₂ y₂ z₂) *
            S.fork q x₁ y₁ z₁) * S.arcCup f := by
  obtain rfl : δ = loopValue (strandCupForm q) (strandCapForm q) := hδ.trans
    (loopValue_strandCupForm q).symm
  refine ⟨(isSnakePair_strandCupForm q).strandShift, fun x y z a b c ha hb hc => ?_,
    fun x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ a b c d e f h₁a h₁b h₁c h₂a h₂b h₂c h₃a h₃b h₃c
      h₄a h₄b h₄c => ?_⟩ <;>
    rw [← arcCap_mul_strandMap_mul_arcCup (isSnakePair_strandCupForm q)]
  · rw [strandMap_comp (isSnakePair_strandCupForm q),
      strandMap_vertexUp q _ (loopValue_strandCupForm q),
      strandMap_vertexDown q _ (loopValue_strandCupForm q)]
  · simp only [strandMap_comp (isSnakePair_strandCupForm q), strandMap_eqToHom,
      strandMap_tensorHom (isSnakePair_strandCupForm q), strandMap_id,
      strandMap_vertexUp q (isSnakePair_strandCupForm q) (loopValue_strandCupForm q),
      strandMap_vertexDown q (isSnakePair_strandCupForm q) (loopValue_strandCupForm q),
      one_mul, map_one,
      mul_one, mul_assoc]

end RobertsDouble

end Canon

end
