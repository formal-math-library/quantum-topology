import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Block

/-!
# Rotation of blocks

Rotation of a block commutes with morphisms applied to a segment of its word, and the blocks with
one cyclic word and vector form an equivalence class.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} (F : κ → C)

/-- Rotation carries a morphism in the rotated part to the same morphism at its new place. -/
theorem rotateBlock_comp_padRight (m : List (TangleEnd κ)) {l l' : List (TangleEnd κ)}
    (f : 𝟙_ C ⟶ endsObject F (l ++ m)) (g : endsObject F l ⟶ endsObject F l') :
    rotateBlock (endObject F) l' m (f ≫ padRight F g m) =
      rotateBlock (endObject F) l m f ≫ padLeft F m g := by
  simp only [rotateBlock, padRight, padLeft, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc f, rotateHom_comp_whiskerRight, Category.assoc]

/-- Rotation carries a morphism in the part that stays to the same morphism at its new place. -/
theorem rotateBlock_comp_padLeft (l : List (TangleEnd κ)) {m m' : List (TangleEnd κ)}
    (f : 𝟙_ C ⟶ endsObject F (l ++ m)) (g : endsObject F m ⟶ endsObject F m') :
    rotateBlock (endObject F) l m' (f ≫ padLeft F l g) =
      rotateBlock (endObject F) l m f ≫ padRight F g l := by
  simp only [rotateBlock, padRight, padLeft, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc f, rotateHom_comp_whiskerLeft, Category.assoc]

/-- Rotating nothing changes nothing. -/
theorem rotateBlock_nil_left (m : List (TangleEnd κ)) (f : 𝟙_ C ⟶ endsObject F ([] ++ m)) :
    rotateBlock (endObject F) [] m f =
      f ≫ eqToHom (congrArg (endsObject F) (List.append_nil m).symm) := by
  have h := rotateBlock_rotateBlock (endObject F) m []
    (f ≫ eqToHom (congrArg (endsObject F) (List.append_nil m).symm))
  rw [rotateBlock_nil_right, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h
  exact h

/-- Rotation respects equalities of words. -/
theorem rotateBlock_congr {l l' m m' : List (TangleEnd κ)} (hl : l = l') (hm : m = m')
    {f : 𝟙_ C ⟶ endsObject F (l ++ m)} {f' : 𝟙_ C ⟶ endsObject F (l' ++ m')} (h : HEq f f') :
    HEq (rotateBlock (endObject F) l m f) (rotateBlock (endObject F) l' m' f') := by
  subst hl; subst hm; rw [eq_of_heq h]

namespace Block

variable {F}

/-- Every block is a rotation of itself. -/
theorem IsRotation.refl (B : Block F) : IsRotation B B := by
  obtain ⟨w, φ⟩ := B
  have h := IsRotation.rotate (F := F) [] w φ
  have e : (⟨w ++ [], rotateBlock (endObject F) [] w φ⟩ : Block F) = ⟨w, φ⟩ := by
    refine ext' (List.append_nil w) ?_
    simp only
    rw [rotateBlock_nil_left]
    exact comp_eqToHom_heq ..
  rwa [e] at h

/-- Rotation can be undone. -/
theorem IsRotation.symm {B B' : Block F} (h : IsRotation B B') : IsRotation B' B := by
  obtain ⟨l, m, φ⟩ := h
  have h := IsRotation.rotate (F := F) m l (rotateBlock (endObject F) l m φ)
  rwa [rotateBlock_rotateBlock] at h

/-- A rotation of a rotation is a rotation. -/
theorem IsRotation.trans {B B' B'' : Block F} (h : IsRotation B B') (h' : IsRotation B' B'') :
    IsRotation B B'' := by
  obtain ⟨l, m, φ⟩ := h
  generalize hB : (⟨m ++ l, rotateBlock (endObject F) l m φ⟩ : Block F) = X at h'
  obtain ⟨p, q, ψ⟩ := h'
  have hw : m ++ l = p ++ q := congrArg Block.word hB
  rcases List.append_eq_append_iff.1 hw with ⟨l₁, rfl, rfl⟩ | ⟨m₂, rfl, rfl⟩
  · -- the second cut lies in the part rotated first
    have h := IsRotation.rotate (F := F) l₁ (q ++ m)
      (φ ≫ eqToHom (congrArg (endsObject F) (List.append_assoc l₁ q m)))
    convert h using 1
    · exact ext' (List.append_assoc _ _ _) (comp_eqToHom_heq ..).symm
    · refine ext' (List.append_assoc _ _ _).symm ?_
      simp only
      injection hB with _ hψ
      refine (rotateBlock_congr F rfl rfl (hψ.symm.trans ((heq_of_eq
        (rotateBlock_append (endObject F) l₁ q m φ)).trans (comp_eqToHom_heq ..)))).trans ?_
      rw [rotateBlock_rotateBlock]
      exact comp_eqToHom_heq ..
  · -- the second cut lies in the part that stayed
    have h := IsRotation.rotate (F := F) (l ++ p) m₂
      (φ ≫ eqToHom (congrArg (endsObject F) (List.append_assoc l p m₂).symm))
    convert h using 1
    · exact ext' (List.append_assoc _ _ _).symm (comp_eqToHom_heq ..).symm
    · refine ext' (List.append_assoc _ _ _) ?_
      simp only
      injection hB with _ hψ
      refine HEq.symm ((heq_of_eq (rotateBlock_append (endObject F) l p m₂ _)).trans
        ((comp_eqToHom_heq ..).trans (rotateBlock_congr F rfl rfl ?_)))
      refine ((comp_eqToHom_heq ..).trans (rotateBlock_congr F rfl rfl ?_)).trans hψ
      simp

/-- Similarity is reflexive. -/
theorem Similar.refl (S : List (Block F)) : Similar S S :=
  ⟨S, List.forall₂_same.2 fun B _ => .refl B, .refl _⟩

/-- Similarity is transitive. -/
theorem Similar.trans {S T U : List (Block F)} (h : Similar S T) (h' : Similar T U) :
    Similar S U := by
  obtain ⟨T', hT, hp⟩ := h
  obtain ⟨U', hU, hp'⟩ := h'
  obtain ⟨V, hV, hVU⟩ := List.perm_comp_forall₂ hp hU
  refine ⟨V, ?_, hVU.trans hp'⟩
  clear hU hp' hp hVU
  induction hT generalizing V with
  | nil => exact hV
  | cons a b ih =>
    cases hV with
    | cons c d => exact .cons (a.trans c) (ih _ d)

/-- Similarity is symmetric. -/
theorem Similar.symm {S T : List (Block F)} (h : Similar S T) : Similar T S := by
  obtain ⟨T', hT, hp⟩ := h
  obtain ⟨V, hV, hVS⟩ := List.perm_comp_forall₂ hp.symm (hT.flip.imp fun _ _ => IsRotation.symm)
  exact ⟨V, hV, hVS⟩

/-- A block in front does not disturb similarity. -/
theorem Similar.cons (B : Block F) {S T : List (Block F)} (h : Similar S T) :
    Similar (B :: S) (B :: T) := by
  obtain ⟨U, hU, hp⟩ := h
  exact ⟨B :: U, .cons (.refl B) hU, hp.cons B⟩

/-- Collections similar piece by piece are similar. -/
theorem Similar.append {S S' T T' : List (Block F)} (h : Similar S T) (h' : Similar S' T') :
    Similar (S ++ S') (T ++ T') := by
  obtain ⟨U, hU, hp⟩ := h
  obtain ⟨U', hU', hp'⟩ := h'
  exact ⟨U ++ U', List.rel_append hU hU', hp.append hp'⟩

/-- A change of order is a similarity. -/
theorem Similar.of_perm {S T : List (Block F)} (h : S.Perm T) : Similar S T :=
  ⟨S, List.forall₂_same.2 fun B _ => .refl B, h⟩

/-- A rotation of the first block is a similarity. -/
theorem Similar.of_isRotation {B B' : Block F} (h : IsRotation B B') (S : List (Block F)) :
    Similar (B :: S) (B' :: S) :=
  ⟨B' :: S, .cons h (List.forall₂_same.2 fun B _ => .refl B), .refl _⟩

end Block

end Canon.StringNet
