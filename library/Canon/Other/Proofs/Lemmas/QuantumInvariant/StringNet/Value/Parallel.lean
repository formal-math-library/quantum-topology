import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Commute

/-!
# Two edges at a turn between two blocks

When the corner between two edges of one block is also a corner of another block at their other
ends, joining along either edge and closing the other gives similar collections.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

open SlicedNet (padEnds_congr)

namespace Block

/-- Bending from the other side is bending the rotated block. -/
theorem bend_rotateBlock_last : ∀ (d : TangleEnd κ) {m : List (TangleEnd κ)}
    (ψ : 𝟙_ C ⟶ endsObject F (m ++ [d])),
    bend d.flip m (rotateBlock (endObject F) m [d] ψ ≫ eqToHom (congrArg (endsObject F)
      (by simp : [d] ++ m = d.flip.flip :: m))) = bendLast d m ψ
  | (e, true), m, ψ => by
    have h := eq_of_heq (bendLast_rotateBlock (F := F) (e, false) (w := m)
      (rotateBlock (endObject F) m [(e, true)] ψ))
    exact (congrArg (bend (e, false) m) (Category.comp_id _)).trans (h.symm.trans
      (congrArg (bendLast (e, true) m) (rotateBlock_rotateBlock (endObject F) m [(e, true)] ψ)))
  | (e, false), m, ψ => by
    have h := eq_of_heq (bendLast_rotateBlock (F := F) (e, true) (w := m)
      (rotateBlock (endObject F) m [(e, false)] ψ))
    exact (congrArg (bend (e, true) m) (Category.comp_id _)).trans (h.symm.trans
      (congrArg (bendLast (e, false) m) (rotateBlock_rotateBlock (endObject F) m [(e, false)] ψ)))

/-- Moves along two neighbouring edges between two blocks that close after each other commute. -/
theorem Move.commutes_of_turn {f d : TangleEnd κ} {S P Q R : List (Block F)} {B₁ B₂ : Block F}
    (hn : (darts S).Nodup) {u w : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (u ++ ([f] ++ [d.flip])))
    (ψ : 𝟙_ C ⟶ endsObject F (f.flip :: (w ++ [d]))) (hS : S.Perm (B₁ :: B₂ :: R))
    (h₁ : IsRotation B₁ ⟨_, φ⟩) (h₂ : IsRotation B₂ ⟨_, ψ⟩) (hP : Move d.flip S P)
    (hQ : Move f S Q) : Commutes P Q := by
  let φ' : 𝟙_ C ⟶ endsObject F ((u ++ [f]) ++ ([d.flip] ++ [])) :=
    φ ≫ eqToHom (congrArg (endsObject F) (by simp))
  let ψ' : 𝟙_ C ⟶ endsObject F (d.flip.flip :: (f.flip :: w)) :=
    rotateBlock (endObject F) (f.flip :: w) [d] ψ ≫
      eqToHom (congrArg (endsObject F) (by simp))
  have h₁' : IsRotation B₁ ⟨_, φ'⟩ := by
    convert h₁ using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  have h₂' : IsRotation B₂ ⟨_, ψ'⟩ := by
    convert h₂.trans (IsRotation.rotate (F := F) (f.flip :: w) [d] ψ) using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  have hP' := hP.unique hn ((Action.join (f.flip :: w) ψ' h₂').move hS h₁')
  have hQ' := hQ.unique hn ((Action.join (w ++ [d]) ψ h₂).move hS h₁)
  refine Commutes.similar ?_ hP'.symm hQ'.symm
  let χ : 𝟙_ C ⟶ endsObject F (u ++ ([f, f.flip] ++ w)) :=
    (Block.apply (u ++ [f]) [] φ' (bend d.flip (f.flip :: w) ψ')).vector ≫
      eqToHom (congrArg (endsObject F)
        (by simp : (u ++ [f]) ++ (f.flip :: w ++ []) = u ++ ([f, f.flip] ++ w)))
  let χ' : 𝟙_ C ⟶ endsObject F ((u ++ w) ++ ([d, d.flip] ++ [])) :=
    (Block.apply u [d.flip] φ (bend f (w ++ [d]) ψ)).vector ≫
      eqToHom (congrArg (endsObject F)
        (by simp : u ++ ((w ++ [d]) ++ [d.flip]) = (u ++ w) ++ ([d, d.flip] ++ [])))
  refine ⟨f, d, _, _, Action.close.move (.refl _) (l := u) (r := w) (φ := χ) ?_,
    Action.close.move (.refl _) (l := u ++ w) (r := []) (φ := χ') ?_, ?_⟩
  · convert IsRotation.refl (F := F) _ using 1
    exact ext' (by simp [Block.apply]) (comp_eqToHom_heq ..)
  · convert IsRotation.refl (F := F) _ using 1
    exact ext' (by simp [Block.apply]) (comp_eqToHom_heq ..)
  · refine Similar.of_isRotation ?_ R
    convert IsRotation.refl (F := F) _ using 1
    refine ext' (by simp [Block.apply]) ?_
    have h := congrArg (fun g => padEnds F u [] g) (bend_capEnd_comm (F := F) f d w ψ)
    simp only [padEnds_comp] at h
    simp only [Block.apply, χ, χ', φ', ψ', Category.assoc, bend_rotateBlock_last]
    refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp) HEq.rfl ?_
    refine HEq.trans ?_ ((heq_of_eq h).trans ?_)
    · refine endsComp_heq F (by simp) (by simp) (by simp)
        ((padEnds_padEnds F [] [d.flip] u [] _).trans
          (padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl)).symm ?_
      erw [padEnds_eqToHom F u [] (by simp)]
      exact (eqToHom_comp_heq ..).trans (((padEnds_padEnds F w [] u [] _).trans
        (padEnds_congr rfl rfl rfl rfl HEq.rfl)).symm.trans (eqToHom_comp_heq ..).symm)
    · erw [padEnds_eqToHom F u [] (by simp), padEnds_eqToHom F u [] (by simp),
        padEnds_eqToHom F u [] (by simp)]
      refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
      refine endsComp_heq F (by simp) (by simp) (by simp)
        ((padEnds_padEnds F [f] [] u [] _).trans
          (padEnds_congr rfl rfl rfl rfl HEq.rfl)) ?_
      refine (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans ?_)
      exact ((padEnds_padEnds F [] w u [] _).trans
        (padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl)).trans (eqToHom_comp_heq ..).symm

end Block

end Canon.StringNet
