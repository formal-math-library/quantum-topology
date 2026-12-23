import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.CapAdjoint
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Subdivide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Closing

/-!
# Turns inserted in blocks, by colours

A turn only depends on the colours of its ends. A block of one turn contracts to the dimension of
its colour, an edge may carry a turn wherever it is in a collection, and a turn inserted in a
block may stand apart from it.

## Main results

* `Canon.StringNet.Block.evaluates_turn`: the value of a loop;
* `Canon.StringNet.Block.Evaluates.subdivide_relabel`: a turn anywhere on an edge;
* `Canon.StringNet.Block.fills_insert_turn`: a turn inserted in a block may stand apart.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe w v u t

open TuraevViro (reverseEnds)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type t} {F : κ → C}

/-- Padding only sees the colours of the ends. -/
theorem padEnds_colour {l r s t : List (TangleEnd κ)} {l' r' s' t' : List (TangleEnd C)}
    (hl : renameEnds F l = l') (hr : renameEnds F r = r') (hs : renameEnds F s = s')
    (ht : renameEnds F t = t') {f' : endsObject id s' ⟶ endsObject id t'}
    {f : endsObject F s ⟶ endsObject F t} (h : HEq f' f) :
    HEq (padEnds id l' r' f') (padEnds F l r f) := by
  subst hl hr hs ht
  exact padEnds_relabel (g := renameEnd F) (F' := id) (F := F) (fun _ => rfl) l r h

/-- A word stands for the product of its colours. -/
theorem endsObject_colour {l : List (TangleEnd κ)} {l' : List (TangleEnd C)}
    (hl : renameEnds F l = l') : endsObject F l = endsObject id l' :=
  hl ▸ (endsObject_renameEnds id F l).symm

variable [PivotalCategory C]

/-- A turn only sees the colour of its ends. -/
theorem cupEnd_colour : ∀ a : TangleEnd κ, HEq (cupEnd id (renameEnd F a)) (cupEnd F a)
  | (_, true) => HEq.rfl
  | (_, false) => HEq.rfl

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- A turn born and closed at once is the dimension of its colour. -/
theorem cupEnd_comp_capEnd (a : TangleEnd κ) :
    cupEnd F a ≫ capEnd F a = qdim k (F a.1) • 𝟙 (𝟙_ C) := by
  have ht : ∀ e, cupEnd F (e, true) ≫ capEnd F (e, true) = qdim k (F e) • 𝟙 (𝟙_ C) := fun e => by
    rw [qdim, endScalar_smul_id]
    simp only [cupEnd, capEnd, SlicedNet.birthMap, SlicedNet.deathMap, catDim, leftQuantumTrace,
      pivotalEvaluation]
    refine (Category.assoc _ _ _).trans (congrArg (η_ (F e) (F e)ᘁ ≫ ·) ?_)
    exact ((MonoidalCategory.whiskerLeftIso (F e) (ρ_ ((F e)ᘁ : C))).inv_hom_id_assoc _)
  obtain ⟨e, _ | _⟩ := a
  · refine Eq.trans ?_ (ht e)
    refine Eq.trans ?_ (Block.capEnd_rotateBlock (F := F) (e, true) (cupEnd F (e, true))).symm
    refine congrArg (· ≫ capEnd F (e, false)) ?_
    rw [← Block.rotateBlock_flipCup (F := F) (e, true)]
    erw [rotateBlock_rotateBlock, Category.comp_id]
    exact (Category.comp_id _).symm
  · exact ht e

/-- Inserting a turn and closing it multiplies by the dimension. -/
theorem padEnds_cupEnd_comp_capEnd (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    padEnds F l r (s := []) (cupEnd F a) ≫ padEnds F l r (t := []) (capEnd F a) =
      qdim k (F a.1) • 𝟙 (endsObject F (l ++ ([] ++ r))) := by
  refine (padEnds_comp F l r (s := []) (u := []) (cupEnd F a) (capEnd F a)).symm.trans ?_
  refine Eq.trans (congrArg (padEnds F l r (s := []) (t := [])) (cupEnd_comp_capEnd k a)) ?_
  exact (Category.id_comp _).symm.trans (Block.comp_padEnds_smul_id l r _ (𝟙 _))

/-- The pairing of states only sees the colours of the ends. -/
theorem statePairing_colour {l : List (TangleEnd κ)} {l' : List (TangleEnd C)}
    (hl : renameEnds F l = l') {φ : 𝟙_ C ⟶ endsObject F l}
    {ψ : 𝟙_ C ⟶ endsObject F (reverseEnds l)} {φ' : 𝟙_ C ⟶ endsObject id l'}
    {ψ' : 𝟙_ C ⟶ endsObject id (reverseEnds l')} (hφ : HEq φ' φ) (hψ : HEq ψ' ψ) :
    TuraevViro.statePairing id k l' φ' ψ' = TuraevViro.statePairing F k l φ ψ := by
  subst hl
  exact TuraevViro.statePairing_renameEnds id F k l hφ hψ

namespace Block

/-- The block of a loop contracts to its dimension. -/
theorem evaluates_turn (a : TangleEnd κ) :
    Evaluates [(⟨[a, a.flip], cupEnd F a⟩ : Block F)] (qdim k (F a.1) • 𝟙 (𝟙_ C)) := by
  have h := Evaluates.scalar (F := F) [(qdim k (F a.1) • 𝟙 (𝟙_ C) : End (𝟙_ C))]
  erw [List.prod_singleton] at h
  refine Evaluates.step (Step.close (F := F) [] a (cupEnd F a) []) ?_
  have e : apply (F := F) [] [] (t := []) (cupEnd F a) (capEnd F a) =
      ⟨[], qdim k (F a.1) • 𝟙 (𝟙_ C)⟩ := by
    refine ext' rfl ?_
    refine HEq.trans ?_ (heq_of_eq (cupEnd_comp_capEnd k a))
    exact heq_comp rfl rfl rfl HEq.rfl (padEnds_nil_nil (t := []) (capEnd F a))
  exact e ▸ h

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] in
/-- A turn between ends with opposite colours rotates to the reversed turn. -/
theorem isRotation_turn_of_colour {u v : TangleEnd κ} (h : renameEnd F v = (renameEnd F u).flip)
    {τ : 𝟙_ C ⟶ endsObject F [u, v]} {τ' : 𝟙_ C ⟶ endsObject F [v, u]}
    (hτ : HEq τ (cupEnd id (renameEnd F u))) (hτ' : HEq τ' (cupEnd id (renameEnd F v))) :
    IsRotation (⟨[u, v], τ⟩ : Block F) ⟨[v, u], τ'⟩ := by
  obtain ⟨e, β⟩ := u
  obtain ⟨e', β'⟩ := v
  simp only [renameEnd, TangleEnd.flip, Prod.mk.injEq] at h
  obtain ⟨he, rfl⟩ := h
  let G : Unit → C := fun _ => F e
  let f : TangleEnd Unit → TangleEnd κ := fun x => if x.2 = β then (e, β) else (e', !β)
  have hf : ∀ x, endObject F (f x) = endObject G x := by
    rintro ⟨⟨⟩, b⟩
    cases b <;> cases β <;> simp [f, G, endObject, signedObject, he]
    all_goals exact congrArg (fun X : C => (Xᘁ : C)) he
  have h₀ : IsRotation (⟨[((), β), ((), !β)], cupEnd G ((), β)⟩ : Block G)
      ⟨[((), !β), ((), β)], flipCup G ((), β)⟩ := by
    have h₁ := IsRotation.rotate (F := G) [TangleEnd.flip ((), β)] [((), β)] (flipCup G ((), β))
    rw [rotateBlock_flipCup] at h₁
    exact h₁.symm
  convert h₀.relabel hf using 1
  · refine ext' (by cases β <;> simp [relabel, f]) ?_
    refine hτ.trans (HEq.trans ?_ (comp_eqToHom_heq ..).symm)
    exact cupEnd_colour (F := G) ((), β)
  · refine ext' (by cases β <;> simp [relabel, f]) ?_
    refine hτ'.trans (HEq.trans ?_ ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)).symm)
    refine HEq.trans ?_ (cupEnd_colour (F := G) ((), !β))
    have : ∀ {X Y : C}, X = Y → HEq (cupEnd id (X, !β)) (cupEnd id (Y, !β)) := by
      rintro _ _ rfl; rfl
    exact this he

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] in
/-- An edge may carry a turn wherever its end is in the collection. -/
theorem Evaluates.subdivide_relabel {a a' : TangleEnd κ} (h : renameEnd F a' = renameEnd F a)
    {f : TangleEnd κ → TangleEnd κ} (hf : ∀ x, endObject F (f x) = endObject F x)
    (ha : f a = a') (hne : ∀ x, x ≠ a → f x = x) {S : List (Block F)} {z : End (𝟙_ C)}
    (hn : (darts S).Nodup) (hm : a ∈ darts S) (hS : Evaluates S z)
    {τ : 𝟙_ C ⟶ endsObject F [a, a'.flip]} (hτ : HEq τ (cupEnd id (renameEnd F a))) :
    Evaluates (⟨[a, a'.flip], τ⟩ :: S.map (Block.relabel hf)) z := by
  have h' : endObject F a' = endObject F a := congrArg (endObject (id : C → C)) h
  obtain ⟨B, hB, haB⟩ := List.mem_flatMap.1 hm
  obtain ⟨S₁, S₂, rfl⟩ := List.append_of_mem hB
  obtain ⟨w, ψ, hr⟩ := exists_isRotation_cons haB
  have hnB := (nodup_of_perm hn List.perm_middle).1
  have hwn := (hr.isRotated.perm.nodup_iff.1 hnB)
  have haR : (S₁ ++ S₂).map (Block.relabel hf) = S₁ ++ S₂ := by
    refine (List.map_congr_left fun X hX => ?_).trans (List.map_id _)
    have hd := ((List.perm_middle (l₁ := S₁) (l₂ := S₂) (a := B)).flatMap_right
      Block.word).nodup_iff.1 hn
    rw [List.flatMap_cons, List.nodup_append] at hd
    refine ext' ?_ (comp_eqToHom_heq ..)
    exact (List.map_congr_left fun x hx => hne x fun e =>
      hd.2.2 a haB x (List.mem_flatMap.2 ⟨X, hX, hx⟩) e.symm).trans (List.map_id _)
  have hhead : Block.relabel hf ⟨a :: w, ψ⟩ = ⟨a' :: w, ψ ≫ eqToHom
      (congrArg (· ⊗ endsObject F w) h'.symm)⟩ := by
    refine ext' ?_ ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
    refine congrArg₂ List.cons ha ((List.map_congr_left fun x hx => hne x ?_).trans (List.map_id _))
    exact fun e => (List.nodup_cons.1 hwn).1 (e ▸ hx)
  have hsim : Similar (S₁ ++ B :: S₂) (⟨a :: w, ψ⟩ :: (S₁ ++ S₂)) :=
    (Similar.of_perm List.perm_middle).trans (Similar.of_isRotation hr _)
  have key := Evaluates.subdivide h' (.similar hsim.symm hS)
  have hturn : (⟨[a, a'.flip], τ⟩ : Block F) = ⟨[a, a'.flip], turnVector h'⟩ := by
    refine ext' rfl (hτ.trans ?_)
    refine HEq.trans ?_ (comp_eqToHom_heq ..).symm
    refine HEq.trans ?_ (comp_eqToHom_heq ..).symm
    have : ∀ {x y : TangleEnd κ}, x = y → HEq (cupEnd F x) (cupEnd F y) := by rintro _ _ rfl; rfl
    refine HEq.trans ?_ (this (TangleEnd.flip_flip a').symm)
    rw [← h]
    exact cupEnd_colour a'
  refine .similar (Similar.cons _ ((Similar.of_perm (List.perm_middle.map _)).trans
    (Similar.of_isRotation (hr.relabel hf) _))) ?_
  rw [hturn, hhead, haR]
  exact key

include k in
/-- A turn inserted in a block at its colours may stand apart from it. -/
theorem fills_insert_turn {l r : List (TangleEnd κ)} {u v : TangleEnd κ}
    {l' r' : List (TangleEnd C)} (hl : renameEnds F l = l') (hr : renameEnds F r = r')
    (hv : renameEnd F v = (renameEnd F u).flip) (φ : 𝟙_ C ⟶ endsObject F (l ++ r))
    (τ : 𝟙_ C ⟶ endsObject F [u, v]) (hτ : HEq τ (cupEnd id (renameEnd F u)))
    (χ : 𝟙_ C ⟶ endsObject F (l ++ ([u, v] ++ r)))
    (hχ : HEq χ ((φ ≫ eqToHom (endsObject_colour (l' := l' ++ ([] ++ r'))
        (by simp [← hl, ← hr]))) ≫
      padEnds id l' r' (s := []) (cupEnd id (renameEnd F u)))) :
    Fills [⟨[u, v], τ⟩, ⟨l ++ r, φ⟩] ⟨_, χ⟩ := by
  have e : (⟨l ++ ([u, v] ++ r), χ⟩ : Block F) = apply l r (s := []) φ τ := by
    refine ext' rfl (hχ.trans (heq_comp rfl ?_ ?_ (comp_eqToHom_heq ..)
      (padEnds_colour (s := []) (t := [u, v]) (t' := [renameEnd F u, (renameEnd F u).flip])
          hl hr rfl
        (congrArg (fun x => [renameEnd F u, x]) hv) hτ.symm)))
    · exact (endsObject_colour (by simp [← hl, ← hr])).symm
    · exact (endsObject_colour (by
        rw [← hl, ← hr, ← hv]; simp)).symm
  rw [e]
  exact fills_apply_turn k l r φ τ

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] in
/-- Vectors that agree once two opposite neighbours are closed close to one block. -/
theorem exists_closes {l r : List (TangleEnd κ)} {u : TangleEnd κ} {v : List (TangleEnd κ)}
    (hv : v = l ++ ([u, u.flip] ++ r)) {X : C} (hX : X = endsObject F (l ++ ([] ++ r)))
    {cl : endsObject F v ⟶ X} (hcl : HEq cl (padEnds id (renameEnds F l) (renameEnds F r)
      (t := []) (capEnd id (renameEnd F u))))
    {φ φ' : 𝟙_ C ⟶ endsObject F v} (hφ : φ ≫ cl = φ' ≫ cl) :
    ∃ B', Closes u (⟨v, φ⟩ : Block F) B' ∧ Closes u (⟨v, φ'⟩ : Block F) B' := by
  subst hv hX
  have e : cl = padEnds F l r (t := []) (capEnd F u) := eq_of_heq (hcl.trans
    (padEnds_colour (s := [u, u.flip]) (t := []) rfl rfl rfl rfl
        (capEnd_rename (F := id) (g := F) u)))
  refine ⟨apply l r (t := []) φ (capEnd F u), ⟨l, r, φ, .refl _, .refl _⟩,
    ⟨l, r, φ', .refl _, ?_⟩⟩
  rw [e] at hφ
  rw [show apply l r (t := []) φ (capEnd F u) = apply l r (t := []) φ' (capEnd F u) from
    ext' rfl (heq_of_eq hφ)]
  exact .refl _

end Block

end Canon.StringNet
