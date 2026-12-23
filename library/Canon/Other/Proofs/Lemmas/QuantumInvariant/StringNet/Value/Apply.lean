import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Bend
import Mathlib.Data.List.Rotate

/-!
# Morphisms applied inside blocks

A block whose word has no repetition has one vector for each linear reading of its word, so
applying a morphism to a segment does not depend on where the word is cut, and morphisms applied
to two separate segments commute.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

open SlicedNet (padEnds_congr padEnds_interchange)

namespace Block

/-- Rotated blocks have cyclically equal words. -/
theorem IsRotation.isRotated {B B' : Block F} (h : IsRotation B B') :
    B.word.IsRotated B'.word := by
  obtain ⟨l, m, φ⟩ := h
  exact List.isRotated_append

/-- Rotated blocks have the same half-edges. -/
theorem IsRotation.mem_iff {B B' : Block F} (h : IsRotation B B') {a : TangleEnd κ} :
    a ∈ B.word ↔ a ∈ B'.word :=
  h.isRotated.mem_iff

/-- A word without repetition that is read from the same place has one vector. -/
theorem IsRotation.eq_of_head_eq {B B' : Block F} (h : IsRotation B B') (hn : B.word.Nodup)
    (hw : B.word.head? = B'.word.head?) : B = B' := by
  obtain ⟨l, m, φ⟩ := h
  rcases l with _ | ⟨x, l⟩
  · refine ext' (List.append_nil m).symm ?_
    simp only
    rw [rotateBlock_nil_left]
    exact (comp_eqToHom_heq ..).symm
  rcases m with _ | ⟨y, m⟩
  · refine ext' (List.append_nil _) ?_
    simp only
    rw [rotateBlock_nil_right]
    exact (comp_eqToHom_heq ..).symm
  obtain rfl : x = y := by simpa using hw
  exact absurd rfl ((List.nodup_append.1 hn).2.2 x List.mem_cons_self x List.mem_cons_self)

/-- Applying to a segment commutes with bringing it to the front. -/
theorem apply_front (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))) (g : endsObject F s ⟶ endsObject F t) :
    IsRotation (apply l r φ g) (apply [] (r ++ l)
      (rotateBlock (endObject F) l (s ++ r) φ ≫ eqToHom (congrArg (endsObject F)
        (by simp : (s ++ r) ++ l = [] ++ (s ++ (r ++ l))))) g) := by
  have h := IsRotation.rotate (F := F) l (t ++ r) (φ ≫ padEnds F l r g)
  refine Eq.mp (congrArg (IsRotation (Block.apply l r φ g)) ?_) h
  refine ext' (by simp [Block.apply]) ?_
  simp only [Block.apply]
  rw [padEnds_nil_left, Category.assoc]
  erw [rotateBlock_comp_padLeft F l φ (padRight F g r)]
  refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp) HEq.rfl ?_
  refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
  exact endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _)
    (padRight_append F g r l)

/-- Applying a morphism to a segment does not depend on where the word is cut. -/
theorem IsRotation.apply {l r l' r' s t : List (TangleEnd κ)}
    {φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))} {φ' : 𝟙_ C ⟶ endsObject F (l' ++ (s ++ r'))}
    (h : IsRotation ⟨_, φ⟩ ⟨_, φ'⟩) (hn : (l ++ (s ++ r)).Nodup) (hs : s ≠ [])
    (g : endsObject F s ⟶ endsObject F t) :
    IsRotation (Block.apply l r φ g) (Block.apply l' r' φ' g) := by
  have front (l r : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))) :
      IsRotation (⟨_, φ⟩ : Block F) ⟨[] ++ (s ++ (r ++ l)),
        rotateBlock (endObject F) l (s ++ r) φ ≫ eqToHom (congrArg (endsObject F)
          (by simp : (s ++ r) ++ l = [] ++ (s ++ (r ++ l))))⟩ := by
    convert IsRotation.rotate (F := F) l (s ++ r) φ using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  refine (apply_front l r φ g).trans (.trans ?_ (apply_front l' r' φ' g).symm)
  have h' := (front l r φ).symm.trans (h.trans (front l' r' φ'))
  have hn' : (s ++ (r ++ l)).Nodup := by
    rw [← List.append_assoc]; exact List.nodup_append_comm.1 hn
  obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  have he := h'.eq_of_head_eq hn' rfl
  simp only [Block.apply]
  have hw : r ++ l = r' ++ l' := by simpa using congrArg Block.word he
  convert IsRotation.refl (F := F) _ using 1
  refine ext' (congrArg (fun y => [] ++ (t ++ y)) hw.symm) ?_
  injection he with _ hv
  exact endsComp_heq F (s := []) (s' := []) rfl
    (congrArg (fun y => [] ++ (x :: s ++ y)) hw.symm) (congrArg (fun y => [] ++ (t ++ y)) hw.symm)
    hv.symm
    (padEnds_congr rfl hw.symm rfl rfl HEq.rfl)

omit [PivotalCategory C] in
/-- Morphisms applied to two separate segments commute. -/
theorem apply_comm {l m r s t s' t' : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ (m ++ (s' ++ r)))))
    (g : endsObject F s ⟶ endsObject F t) (h : endsObject F s' ⟶ endsObject F t') :
    Block.apply (l ++ (t ++ m)) r ((Block.apply l (m ++ (s' ++ r)) φ g).vector ≫
        eqToHom (congrArg (endsObject F)
          (by simp : l ++ (t ++ (m ++ (s' ++ r))) = (l ++ (t ++ m)) ++ (s' ++ r)))) h =
      Block.apply l (m ++ (t' ++ r)) ((Block.apply (l ++ (s ++ m)) r
        (φ ≫ eqToHom (congrArg (endsObject F)
          (by simp : l ++ (s ++ (m ++ (s' ++ r))) = (l ++ (s ++ m)) ++ (s' ++ r)))) h).vector ≫
        eqToHom (congrArg (endsObject F)
          (by simp : (l ++ (s ++ m)) ++ (t' ++ r) = l ++ (s ++ (m ++ (t' ++ r)))))) g := by
  have hi := padEnds_interchange (F := F) l m r g h
  refine ext' (by simp [Block.apply]) ?_
  simp only [Block.apply, Category.assoc]
  refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp) HEq.rfl ?_
  refine (heq_of_eq hi).trans ?_
  simp only [← Category.assoc]
  exact comp_eqToHom_heq ..

end Block

end Canon.StringNet
