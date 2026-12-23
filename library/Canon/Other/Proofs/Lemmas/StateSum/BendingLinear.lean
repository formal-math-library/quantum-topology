import Canon.Other.Proofs.Lemmas.StateSum.Bending
import Canon.Other.Proofs.Lemmas.StateSum.Resolution
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron

/-!
# Bending as a map of state spaces

Bending is linear and invertible, it carries a basis with its trace-dual basis to a basis with its
trace-dual basis, and the two reversals of all three legs also agree on dual states.
-/

open CategoryTheory MonoidalCategory

namespace Canon.StateSum

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] {a a' b c c' : C}

/-- Bending dual states up on the right, as a linear equivalence. -/
@[simps -isSimp apply]
def bendR'Equiv (φ : a' ≅ aᘁ) : (c ⊗ a ⟶ b) ≃ₗ[k] (c ⟶ b ⊗ a') where
  toFun := bendR' φ
  invFun g := g ▷ a ≫ (α_ b a' a).hom ≫ b ◁ capL φ ≫ (ρ_ b).hom
  map_add' f g := by simp [bendR', MonoidalPreadditive.add_whiskerRight]
  map_smul' r f := by simp [bendR']
  left_inv := bendR'_leftInverse φ
  right_inv := bendR'_rightInverse φ

/-- Bending dual states up on the left, as a linear equivalence. -/
@[simps -isSimp apply]
def bendL'Equiv (φ : c' ≅ cᘁ) : (c ⊗ a ⟶ b) ≃ₗ[k] (a ⟶ c' ⊗ b) where
  toFun := bendL' φ
  invFun g := c ◁ g ≫ (α_ c c' b).inv ≫ capR φ ▷ b ≫ (λ_ b).hom
  map_add' f g := by simp [bendL', MonoidalPreadditive.whiskerLeft_add]
  map_smul' r f := by simp [bendL']
  left_inv := bendL'_leftInverse φ
  right_inv := bendL'_rightInverse φ

variable [hC : IsFiniteSemisimpleSpherical k C] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Bending up a dual basis on the right gives a basis whose dual is the basis bent down. -/
theorem traceDual_map_bendR'Equiv (φ : a' ≅ aᘁ) (B : Module.Basis κ k (b ⟶ c ⊗ a)) (i : κ) :
    traceDual ((traceDual B).map (bendR'Equiv k φ)) i = bendR φ (B i) := by
  refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
  rw [show (if l = i then (1 : k) else 0) = if i = l then 1 else 0 by simp only [eq_comm],
    ← pairing_pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _) B i l]
  refine congrArg (endScalar k) ?_
  simp [bendR'Equiv_apply, catTrace_bendR'_comp_bendR]

/-- Bending up a dual basis on the left gives a basis whose dual is the basis bent down. -/
theorem traceDual_map_bendL'Equiv (φ : c' ≅ cᘁ) (B : Module.Basis κ k (b ⟶ c ⊗ a)) (i : κ) :
    traceDual ((traceDual B).map (bendL'Equiv k φ)) i = bendL φ (B i) := by
  have hs : IsSpherical C := inferInstance
  refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
  rw [show (if l = i then (1 : k) else 0) = if i = l then 1 else 0 by simp only [eq_comm],
    ← pairing_pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _) B i l]
  refine congrArg (endScalar k) ?_
  simp [bendL'Equiv_apply, catTrace_bendL'_comp_bendL]

include k hC in
/-- The two reversals of all three legs agree on dual states. -/
theorem bendR'_bendL_bendR' {p q r p' q' r' : C} (φp : p' ≅ pᘁ) (φq : q' ≅ qᘁ) (φr : r' ≅ rᘁ)
    (g : q ⊗ p ⟶ r) :
    bendR' φq (bendL φr (bendR' φp g)) = bendL' φp (bendR φr (bendL' φq g)) := by
  have hs : IsSpherical C := inferInstance
  refine homTracePairing_flip_injective k (p' ⊗ q') r' ?_
  refine LinearMap.ext fun z => ?_
  obtain ⟨w₁, rfl⟩ : ∃ w, bendR φq w = z := ⟨_, bendR_rightInverse φq z⟩
  obtain ⟨w₂, rfl⟩ : ∃ w, bendL' φr w = w₁ := ⟨_, bendL'_rightInverse φr w₁⟩
  obtain ⟨f, rfl⟩ : ∃ f, bendR φp f = w₂ := ⟨_, bendR_rightInverse φp w₂⟩
  refine congrArg (endScalar k) ?_
  calc catTrace (bendR φq (bendL' φr (bendR φp f)) ≫ bendR' φq (bendL φr (bendR' φp g)))
      = catTrace (bendR φp f ≫ bendR' φp g) := by
        rw [catTrace_comp_comm, catTrace_bendR'_comp_bendR, catTrace_bendL'_comp_bendL,
          catTrace_comp_comm]
    _ = catTrace (f ≫ g) := by rw [catTrace_comp_comm, catTrace_bendR'_comp_bendR]
    _ = catTrace (bendL φq f ≫ bendL' φq g) := by
        rw [catTrace_comp_comm (bendL φq f), catTrace_bendL'_comp_bendL]
    _ = _ := by
        rw [bendR_bendL'_bendR, ← bendL_bendR'_bendL, catTrace_comp_comm (bendL φp _),
          catTrace_bendL'_comp_bendL, catTrace_bendR'_comp_bendR, catTrace_comp_comm]

end Canon.StateSum
