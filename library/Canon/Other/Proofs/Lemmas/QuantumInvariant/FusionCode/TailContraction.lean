import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.AssembledFills
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PairingValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.NestedPairing

/-!
# Blocks side by side and blocks closed along a tail

Two blocks may stand for the block of their vectors side by side, and a block and a block on the
reverse of its tail may stand for the block that is left when the tail is closed.

## Main results

* `Canon.StringNet.Block.fills_sideBySide`: two blocks fill their juxtaposition;
* `Canon.StringNet.Block.fills_contractTail`: two blocks fill their contraction along a tail.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

open TuraevViro

universe w' v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

omit [PivotalCategory C] in
/-- The juxtaposition of two vectors is assembled from their blocks. -/
theorem assembles_sideBySide {l m : List (TangleEnd κ)} (φ : 𝟙_ C ⟶ endsObject F l)
    (ψ : 𝟙_ C ⟶ endsObject F m) :
    Assembles (l ++ m) [(⟨m, ψ⟩ : Block F), ⟨l, φ⟩] (sideBySide F φ ψ) := by
  have h : Assembles l [(⟨l, φ⟩ : Block F)] φ :=
    ((Assembles.nil (F := F)).insert [] [] l φ).of_heq (by simp)
      ((heq_of_eq (Category.id_comp _)).trans (padEnds_nil_nil (s := []) φ))
  refine ((h.of_heq (ℓ' := l ++ []) (v' := φ ≫ eqToHom (congrArg (endsObject F)
    (List.append_nil l).symm)) (List.append_nil l).symm (comp_eqToHom_heq ..).symm).insert
      l [] m ψ).of_heq (by simp) ?_
  simp only [sideBySide, Category.assoc]
  exact heq_comp rfl rfl (by simp) HEq.rfl (heq_comp rfl rfl (by simp) HEq.rfl
    (comp_eqToHom_heq ..).symm)

variable (k : Type w') [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

include k

/-- Two blocks fill their juxtaposition. -/
theorem fills_sideBySide {l m : List (TangleEnd κ)} (φ : 𝟙_ C ⟶ endsObject F l)
    (ψ : 𝟙_ C ⟶ endsObject F m) :
    Fills [(⟨m, ψ⟩ : Block F), ⟨l, φ⟩] ⟨l ++ m, sideBySide F φ ψ⟩ :=
  (assembles_sideBySide φ ψ).fills k

/-- A block and a block on the reverse of its tail fill the contraction along the tail. -/
theorem fills_contractTail {l m : List (TangleEnd κ)} (φ : 𝟙_ C ⟶ endsObject F (l ++ m))
    (e : 𝟙_ C ⟶ endsObject F (reverseEnds m)) :
    Fills [(⟨reverseEnds m, e⟩ : Block F), ⟨l ++ m, φ⟩] ⟨l, contractTail F φ e⟩ := by
  have h₀ : Drawn (l ++ m) [(⟨l ++ m, φ⟩ : Block F)] φ :=
    ((Drawn.nil (F := F)).insert [] [] (l ++ m) φ).of_heq (by simp)
      ((heq_of_eq (Category.id_comp _)).trans (padEnds_nil_nil (s := []) φ))
  have h₁ := (h₀.of_heq (ℓ' := (l ++ m) ++ []) (v' := φ ≫ eqToHom (congrArg (endsObject F)
    (List.append_nil _).symm)) (List.append_nil _).symm (comp_eqToHom_heq ..).symm).insert
      (l ++ m) [] (reverseEnds m) e
  have h₂ : Drawn l [(⟨reverseEnds m, e⟩ : Block F), ⟨l ++ m, φ⟩] (contractTail F φ e) := by
    refine (Drawn.nested m l [] (h₁.of_heq (ℓ' := l ++ ((m ++ reverseEnds m) ++ [])) (by simp)
      (comp_eqToHom_heq _ (congrArg (endsObject F) (by simp : (l ++ m) ++ (reverseEnds m ++ []) =
        l ++ ((m ++ reverseEnds m) ++ [])))).symm)).of_heq (by simp) ?_
    simp only [contractTail, closeAgainst, Category.assoc]
    refine heq_comp rfl rfl (by simp) HEq.rfl ?_
    refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
    refine HEq.trans ?_ (comp_eqToHom_heq ..).symm
    refine HEq.trans ?_ (SlicedNet.padEnds_congr rfl rfl (by simp) rfl
      (eqToHom_comp_heq ..)).symm
    refine HEq.trans ?_ (heq_of_eq (padEnds_comp F (u := []) l [] _ _)).symm
    refine heq_comp (by simp) (by simp) rfl ?_ ?_
    · exact ((padEnds_padEnds F m [] l [] (s := []) e).trans
        (SlicedNet.padEnds_congr rfl rfl rfl rfl HEq.rfl)).symm
    · exact (eqToHom_comp_heq ..).trans (SlicedNet.padEnds_congr rfl rfl (by simp) rfl
        (eqToHom_comp_heq ..)).symm
  obtain ⟨R, hred, hA⟩ := h₂.exists_assembles k
  intro A z hz
  exact .similar (.of_perm List.perm_append_comm) (hred A z
    (.similar (.of_perm List.perm_append_comm) (hA.fills k A z hz)))

end Canon.StringNet.Block
