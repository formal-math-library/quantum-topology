import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Relabel

/-!
# Renaming the half-edges of blocks

A map of edge names that keeps the colours carries blocks to blocks, and it carries contractions
to contractions, injective or not, so it preserves values.

## Main definitions

* `Canon.StringNet.Block.rename`: a block with renamed edges.

## Main results

* `Canon.StringNet.Block.Evaluates.rename`, `Canon.StringNet.Block.Evaluates.relabel`: values are
  preserved by renaming.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {κ' : Type w'} (F : κ' → C) (g : κ → κ')

/-- A half-edge with its edge renamed. -/
abbrev renameEnd (a : TangleEnd κ) : TangleEnd κ' := (g a.1, a.2)

/-- A word with its edges renamed. -/
abbrev renameEnds (w : List (TangleEnd κ)) : List (TangleEnd κ') := w.map (renameEnd g)

/-- Renaming edges with their colours keeps the objects of the half-edges. -/
theorem endObject_renameEnd {F : κ' → C} {G : κ → C} {g : κ → κ'} (hg : ∀ i, F (g i) = G i)
    (a : TangleEnd κ) : endObject F (renameEnd g a) = endObject G a :=
  congrArg (fun Z => signedObject (Z, a.2)) (hg a.1)

/-- The product of a renamed word is the product of the word in the composed colours. -/
theorem endsObject_renameEnds (w : List (TangleEnd κ)) :
    endsObject F (renameEnds g w) = endsObject (F ∘ g) w :=
  endsObject_relabel (endObject_renameEnd fun _ => rfl) w

namespace Block

/-- A block with its edges renamed. -/
def rename (B : Block (F ∘ g)) : Block F :=
  B.relabel (endObject_renameEnd fun _ => rfl)

variable {F g}

/-- A renamed block in terms of a word and vector. -/
theorem rename_eq_mk (B : Block (F ∘ g)) {w' : List (TangleEnd κ')}
    (hw : renameEnds g B.word = w') {φ' : 𝟙_ C ⟶ endsObject F w'} (hφ : HEq φ' B.vector) :
    B.rename F g = ⟨w', φ'⟩ := by
  subst hw
  exact ext' rfl ((comp_eqToHom_heq ..).trans hφ.symm)

/-- Renaming commutes with morphisms applied to segments. -/
theorem rename_apply (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    {φ : 𝟙_ C ⟶ endsObject (F ∘ g) (l ++ (s ++ r))}
    {φ' : 𝟙_ C ⟶ endsObject F (renameEnds g l ++ (renameEnds g s ++ renameEnds g r))}
    {f : endsObject (F ∘ g) s ⟶ endsObject (F ∘ g) t}
    {f' : endsObject F (renameEnds g s) ⟶ endsObject F (renameEnds g t)}
    (hφ : HEq φ' φ) (hf : HEq f' f) :
    (apply l r φ f).rename F g = apply (renameEnds g l) (renameEnds g r) φ' f' := by
  refine rename_eq_mk _ (by simp [apply]) (heq_comp rfl ?_ ?_ hφ
      (padEnds_relabel (endObject_renameEnd fun _ => rfl) l r hf))
  · rw [← List.map_append, ← List.map_append]; exact endsObject_renameEnds F g _
  · rw [← List.map_append, ← List.map_append]; exact endsObject_renameEnds F g _

variable [PivotalCategory C]

/-- Turns in renamed words. -/
theorem capEnd_rename : ∀ a : TangleEnd κ, HEq (capEnd F (renameEnd g a)) (capEnd (F ∘ g) a)
  | (_, true) => HEq.rfl
  | (_, false) => HEq.rfl

/-- Bending in renamed words. -/
theorem bend_rename (a : TangleEnd κ) (w : List (TangleEnd κ))
    {ψ : 𝟙_ C ⟶ endsObject (F ∘ g) (a.flip :: w)}
    {ψ' : 𝟙_ C ⟶ endsObject F ((renameEnd g a).flip :: renameEnds g w)} (h : HEq ψ' ψ) :
    HEq (bend (renameEnd g a) (renameEnds g w) ψ') (bend a w ψ) := by
  have ho (x : List (TangleEnd κ)) (x' : List (TangleEnd κ')) (e : renameEnds g x = x') :
      endsObject F x' = endsObject (F ∘ g) x := e ▸ endsObject_renameEnds F g x
  have hp := padEnds_relabel (g := renameEnd g) (F' := F) (endObject_renameEnd fun _ => rfl) [a] []
      (s := []) (t := a.flip :: w) h
  have hc := padEnds_relabel (g := renameEnd g) (F' := F) (endObject_renameEnd fun _ => rfl) [] w
      (s := [a, a.flip]) (t := [])
    (capEnd_rename (F := F) a)
  simp only [bend]
  refine heq_comp (ho [a] _ (by simp)) (ho ([a] ++ (a.flip :: w ++ [])) _
      (by simp [TangleEnd.flip]))
    (ho w _ rfl) hp ?_
  refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
  exact hc

/-- Renaming half-edges without changing their objects respects rotation. -/
theorem IsRotation.relabel {G : κ → C} {f : TangleEnd κ → TangleEnd κ'}
    (hf : ∀ a, endObject F (f a) = endObject G a) {B B' : Block G} (h : IsRotation B B') :
    IsRotation (B.relabel hf) (B'.relabel hf) := by
  obtain ⟨l, m, φ⟩ := h
  have ho := endsObject_relabel hf
  have hlm : endsObject F (l.map f ++ m.map f) = endsObject G (l ++ m) := by
    rw [← List.map_append]; exact ho _
  have hml : endsObject F (m.map f ++ l.map f) = endsObject G (m ++ l) := by
    rw [← List.map_append]; exact ho _
  have rot {V W V' W' : C} (hV : V = V') (hW : W = W') {f : 𝟙_ C ⟶ V ⊗ W}
      {f' : 𝟙_ C ⟶ V' ⊗ W'} (e : HEq f f') : HEq (rotateHom f) (rotateHom f') := by
    subst hV; subst hW; rw [eq_of_heq e]
  let φ' : 𝟙_ C ⟶ endsObject F (l.map f ++ m.map f) := φ ≫ eqToHom hlm.symm
  have h₁ : (⟨l ++ m, φ⟩ : Block G).relabel hf = ⟨_, φ'⟩ :=
    ext' List.map_append ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
  have h₂ : (⟨m ++ l, rotateBlock (endObject G) l m φ⟩ : Block G).relabel hf =
      ⟨_, rotateBlock (endObject F) (l.map f) (m.map f) φ'⟩ := by
    refine ext' List.map_append ((comp_eqToHom_heq ..).trans (HEq.symm ?_))
    refine heq_comp rfl (congrArg₂ _ (ho m) (ho l)) hml (rot (ho l) (ho m) ?_)
      (tensorListAppendIso_inv_relabel hf m l)
    exact heq_comp rfl hlm (congrArg₂ _ (ho l) (ho m)) (comp_eqToHom_heq ..)
      (tensorListAppendIso_relabel hf l m)
  rw [h₁, h₂]
  exact .rotate _ _ _

/-- Renaming respects rotation. -/
theorem IsRotation.rename {B B' : Block (F ∘ g)} (h : IsRotation B B') :
    IsRotation (B.rename F g) (B'.rename F g) :=
  h.relabel (F := F) (endObject_renameEnd (g := g) fun _ => rfl)

/-- Renaming respects similarity. -/
theorem Similar.rename {S T : List (Block (F ∘ g))} (h : Similar S T) :
    Similar (S.map (Block.rename F g)) (T.map (Block.rename F g)) := by
  obtain ⟨U, hU, hp⟩ := h
  refine ⟨U.map (Block.rename F g), ?_, hp.map _⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hU.imp fun _ _ => IsRotation.rename

/-- Renaming carries a contraction to a contraction. -/
theorem Step.rename {S T : List (Block (F ∘ g))} (h : Step S T) :
    Step (S.map (Block.rename F g)) (T.map (Block.rename F g)) := by
  cases h with
  | close u a φ S =>
    let u' := renameEnds g u
    let a' := renameEnd g a
    have hw : renameEnds g (u ++ ([a, a.flip] ++ [])) = u' ++ ([a', a'.flip] ++ []) := by
      simp [u', a', TangleEnd.flip]
    let φ' : 𝟙_ C ⟶ endsObject F (u' ++ ([a', a'.flip] ++ [])) :=
      φ ≫ eqToHom ((endsObject_renameEnds F g _).symm.trans (congrArg _ hw))
    have e : (apply u [] (s := [a, a.flip]) (t := []) φ (capEnd (F ∘ g) a)).rename F g =
        apply u' [] (s := [a', a'.flip]) (t := []) φ' (capEnd F a') :=
      rename_apply u [] (s := [a, a.flip]) (t := []) (comp_eqToHom_heq ..) (capEnd_rename a)
    rw [List.map_cons, List.map_cons, rename_eq_mk ⟨_, φ⟩ hw (φ' := φ') (comp_eqToHom_heq ..)]
    erw [e]
    exact .close _ _ _ _
  | join u a w φ ψ S =>
    let u' := renameEnds g u
    let a' := renameEnd g a
    let w' := renameEnds g w
    have hw : renameEnds g (u ++ ([a] ++ [])) = u' ++ ([a'] ++ []) := by simp [u', a']
    have hv : renameEnds g (a.flip :: w) = a'.flip :: w' := by simp [w', a', TangleEnd.flip]
    let φ' : 𝟙_ C ⟶ endsObject F (u' ++ ([a'] ++ [])) :=
      φ ≫ eqToHom ((endsObject_renameEnds F g _).symm.trans (congrArg _ hw))
    let ψ' : 𝟙_ C ⟶ endsObject F (a'.flip :: w') :=
      ψ ≫ eqToHom ((endsObject_renameEnds F g _).symm.trans (congrArg _ hv))
    have e : (apply u [] φ (bend a w ψ)).rename F g = apply u' [] φ' (bend a' w' ψ') :=
      rename_apply u [] (s := [a]) (t := w) (comp_eqToHom_heq ..)
        (bend_rename a w (comp_eqToHom_heq ..))
    rw [List.map_cons, List.map_cons, List.map_cons,
      rename_eq_mk ⟨_, φ⟩ hw (φ' := φ') (comp_eqToHom_heq ..),
      rename_eq_mk ⟨_, ψ⟩ hv (φ' := ψ') (comp_eqToHom_heq ..)]
    erw [e]
    exact .join _ _ _ _ _ _

/-- Renaming preserves values, also when it identifies edges. -/
theorem Evaluates.rename {S : List (Block (F ∘ g))} {z : End (𝟙_ C)} (h : Evaluates S z) :
    Evaluates (S.map (Block.rename F g)) z := by
  induction h with
  | scalar zs =>
    have e : (zs.map fun z => (⟨[], z⟩ : Block (F ∘ g))).map (Block.rename F g) =
        zs.map fun z => ⟨[], z⟩ := by
      induction zs with
      | nil => rfl
      | cons z zs ih => exact congrArg₂ List.cons (rename_eq_mk _ rfl HEq.rfl) ih
    erw [e]
    exact .scalar zs
  | step hs _ ih => exact .step hs.rename ih
  | similar hs _ ih => exact .similar hs.rename ih

/-- Renaming that keeps the colours preserves values. -/
theorem Evaluates.relabel {G : κ → C} (hg : ∀ i, F (g i) = G i) {S : List (Block G)}
    {z : End (𝟙_ C)} (h : Evaluates S z) :
    Evaluates (S.map (Block.relabel (endObject_renameEnd hg))) z := by
  obtain rfl : F ∘ g = G := funext hg
  exact h.rename

end Block

end Canon.StringNet
