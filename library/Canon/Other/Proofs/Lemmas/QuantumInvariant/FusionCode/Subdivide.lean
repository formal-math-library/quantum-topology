import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.AssembledFills
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Bend

/-!
# An edge subdivided by a turn

A turn put on an edge as a vertex with two ends does not change what a collection of blocks
contracts to, and such a turn inserted in a block may stand apart from it. So an edge may be
pushed across a corner of a block.

## Main results

* `Canon.StringNet.Block.Evaluates.subdivide`: an edge may carry a turn;
* `Canon.StringNet.Block.fills_apply_turn`: a turn inserted in a block may stand apart.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe w' v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

/-- The turn between an end and the opposite of an end for the same object. -/
def turnVector {a a' : TangleEnd κ} (h : endObject F a' = endObject F a) :
    𝟙_ C ⟶ endsObject F [a, a'.flip] :=
  flipCup F a'.flip ≫ eqToHom (congrArg (· ⊗ endsObject F [a'.flip])
    ((congrArg (endObject F) (TangleEnd.flip_flip a')).trans h))

omit [PivotalCategory C] in
/-- Identities on a line of one end only see its object. -/
theorem padLeft_singleton_congr {x y : TangleEnd κ} (h : endObject F x = endObject F y)
    {s t : List (TangleEnd κ)} (f : endsObject F s ⟶ endsObject F t) :
    HEq (padLeft F [x] f) (padLeft F [y] f) := by
  simp only [padLeft, endsObject, List.cons_append, List.nil_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  rw [h]

/-- An edge carrying a turn contracts in one step to the edge. -/
theorem Step.subdivide {a a' : TangleEnd κ} (h : endObject F a' = endObject F a)
    (w : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (a :: w)) (R : List (Block F)) :
    Step (⟨[a, a'.flip], turnVector h⟩ :: ⟨a' :: w, ψ ≫ eqToHom
      (congrArg (· ⊗ endsObject F w) h.symm)⟩ :: R) (⟨a :: w, ψ⟩ :: R) := by
  let b : TangleEnd κ := a'.flip
  let φ₁ : 𝟙_ C ⟶ endsObject F ([a] ++ ([b] ++ [])) := turnVector h
  let ψ' : 𝟙_ C ⟶ endsObject F (b.flip :: w) := ψ ≫ eqToHom
    (congrArg (· ⊗ endsObject F w)
      (h.symm.trans (congrArg (endObject F) (TangleEnd.flip_flip a').symm)))
  have hb : (⟨a' :: w, ψ ≫ eqToHom (congrArg (· ⊗ endsObject F w) h.symm)⟩ : Block F) =
      ⟨b.flip :: w, ψ'⟩ :=
    ext' (by simp [b]) ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
  rw [hb]
  have ho : endObject F b.flip = endObject F a :=
    (congrArg (endObject F) (TangleEnd.flip_flip a')).trans h
  have hv : (⟨a :: w, ψ⟩ : Block F) = apply [a] [] φ₁ (bend b w ψ') := by
    refine ext' (by simp [apply]) ?_
    refine HEq.trans ((comp_eqToHom_heq ..).symm.trans (heq_of_eq (eq_flipCup_comp_bend b ψ'))) ?_
    refine heq_comp rfl (congrArg (· ⊗ endsObject F [b]) ho) (by simp [endsObject, ho]) ?_ ?_
    · exact (comp_eqToHom_heq ..).symm
    · exact (padLeft_singleton_congr ho _).trans (padEnds_nil_right F [a] _).symm
  rw [hv]
  exact .join [a] b w φ₁ ψ' R

/-- An edge carrying a turn contracts to the edge. -/
theorem Evaluates.subdivide {a a' : TangleEnd κ} (h : endObject F a' = endObject F a)
    {w : List (TangleEnd κ)} {ψ : 𝟙_ C ⟶ endsObject F (a :: w)} {R : List (Block F)}
    {z : End (𝟙_ C)} (hS : Evaluates (⟨a :: w, ψ⟩ :: R) z) :
    Evaluates (⟨[a, a'.flip], turnVector h⟩ :: ⟨a' :: w, ψ ≫ eqToHom
      (congrArg (· ⊗ endsObject F w) h.symm)⟩ :: R) z :=
  .step (Step.subdivide h w ψ R) hS

/-- A turn inserted in a block may stand apart from it. -/
theorem fills_apply_turn (k : Type w') [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
    (l r : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (l ++ r)) {t : List (TangleEnd κ)}
    (τ : 𝟙_ C ⟶ endsObject F t) :
    Fills [⟨t, τ⟩, ⟨l ++ r, φ⟩] (apply l r (s := []) φ τ) := by
  have h : Assembles (l ++ r) [(⟨l ++ r, φ⟩ : Block F)] φ :=
    ((Assembles.nil (F := F)).insert [] [] (l ++ r) φ).of_heq (by simp)
      ((heq_of_eq (Category.id_comp _)).trans (padEnds_nil_nil (s := []) φ))
  exact (h.insert l r t τ).fills k

end Canon.StringNet.Block
