import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.BigonSegments
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TurnInsertion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Congr

/-!
# The turns at a bigon

The colours of the half-segments at a crossing are those of its circle. The two new half-segments
on each side of the lower circle of a bigon carry a turn: a loop on one side, and on the other
either a loop, when the upper circle has no further crossing, or a turn on the segment that is cut.

## Main results

* `Canon.CrossingCode.BigonData.evaluates_turns`: the blocks of the smaller code with the two turns.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

universe w v u

open StringNet (renameEnd renameEnds Block cupEnd)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colour of a half-segment at a crossing is that of the crossing. -/
theorem renameEnd_sideEnd {F : Fin n → C} (hF : ∀ x, F (c.nextUpper x) = F x) (left : Bool)
    (p : Fin n) : renameEnd F (c.sideEnd left p) = (F p, left == c.isPositive p) :=
  Prod.ext (colour_sideEnd hF left p).1 (colour_sideEnd hF left p).2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The half-segments of one crossing have opposite colours. -/
theorem renameEnd_sideEnd_true {F : Fin n → C} (hF : ∀ x, F (c.nextUpper x) = F x) (p : Fin n) :
    renameEnd F (c.sideEnd true p) = (renameEnd F (c.sideEnd false p)).flip := by
  rw [renameEnd_sideEnd hF, renameEnd_sideEnd hF]
  cases c.isPositive p <;> rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours of the left side are those of the reversed right side. -/
theorem renameEnds_sideWord_true {F : Fin n → C} (hF : ∀ x, F (c.nextUpper x) = F x) (j : Fin g') :
    renameEnds F (c.sideWord j true) =
      TuraevViro.reverseEnds (renameEnds F (c.sideWord j false)) := by
  rw [TuraevViro.reverseEnds_eq, sideWord, sideWord, cond_true, cond_false, renameEnds, renameEnds,
    List.map_map, List.map_map, List.map_map, ← List.map_reverse]
  exact List.map_congr_left fun p _ => renameEnd_sideEnd_true hF p

namespace BigonData

variable {F₁ : Fin n₁ → C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Colours that are constant along the circles of the larger code are so for the smaller. -/
theorem colour_nextUpper (d : BigonData c c₁) (h : c.IsSimple)
    (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) (r : Fin n) :
    (F₁ ∘ d.old) (c.nextUpper r) = (F₁ ∘ d.old) r := by
  rcases d.nextUpper_old h r with e | ⟨e, e'⟩
  · exact (congrArg F₁ e).symm.trans (hF₁ _)
  · simp only [Function.comp]
    rw [← e', hF₁, ← d.nextUpper_fst h, hF₁, ← e, hF₁]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The new crossings have one colour. -/
theorem colour_snd (d : BigonData c c₁) (h : c.IsSimple)
    (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) : F₁ d.snd = F₁ d.fst := by
  rw [← d.nextUpper_fst h, hF₁]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The renaming of the ends keeps colours. -/
theorem renameEnd_endMap (d : BigonData c c₁) (h : c.IsSimple)
    (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) :
    ∀ x : TangleEnd (Fin n), renameEnd F₁ (d.endMap x) = renameEnd (F₁ ∘ d.old) x
  | (r, true) => rfl
  | (r, false) => by
    refine Prod.ext ?_ rfl
    show F₁ (c₁.nextUpper.symm (d.old (c.nextUpper r))) = F₁ (d.old r)
    rw [← hF₁ (c₁.nextUpper.symm _), Equiv.apply_symm_apply]
    exact d.colour_nextUpper h hF₁ r

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The renaming of the ends keeps objects. -/
theorem endObject_endMap [MonoidalCategory C] [RightRigidCategory C] (d : BigonData c c₁)
    (h : c.IsSimple) (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) (x : TangleEnd (Fin n)) :
    endObject F₁ (d.endMap x) = endObject (F₁ ∘ d.old) x :=
  congrArg (endObject (id : C → C)) (d.renameEnd_endMap h hF₁ x)

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The blocks of the smaller code with the two turns of the bigon. -/
theorem evaluates_turns (d : BigonData c c₁) (h : c.IsSimple)
    (hF₁ : ∀ x, F₁ (c₁.nextUpper x) = F₁ x) {p q : Fin n₁}
    (hpq : p = d.fst ∧ q = d.snd ∨ p = d.snd ∧ q = d.fst)
    (τR : 𝟙_ C ⟶ endsObject F₁ [c₁.sideEnd false p, c₁.sideEnd false q])
    (hR : HEq τR (cupEnd id (renameEnd F₁ (c₁.sideEnd false p))))
    (τL : 𝟙_ C ⟶ endsObject F₁ [c₁.sideEnd true q, c₁.sideEnd true p])
    (hL : HEq τL (cupEnd id (renameEnd F₁ (c₁.sideEnd true q))))
    {S : List (Block (F₁ ∘ d.old))} (hn : (Block.darts S).Nodup)
    (hm : ∀ a, a ∈ Block.darts S) {z : End (𝟙_ C)} (hS : Block.Evaluates S z) :
    Block.Evaluates (⟨_, τR⟩ :: ⟨_, τL⟩ :: S.map (Block.relabel (d.endObject_endMap h hF₁)))
      ((qdim k (F₁ d.fst) * if c.upper d.up = [] then qdim k (F₁ d.fst) else 1) • z) := by
  set hE := d.endObject_endMap h hF₁
  set σ := c₁.isPositive d.fst with hσ
  have hpred : c₁.nextUpper.symm d.snd = d.fst := by
    rw [← d.nextUpper_fst h, Equiv.symm_apply_apply]
  have hs₁ : c₁.sideEnd σ d.fst = (d.fst, true) := by simp [sideEnd, σ]
  have hs₂ : c₁.sideEnd σ d.snd = (d.fst, false) := by
    rw [sideEnd, d.isPositive_snd, hpred]; cases hσ' : c₁.isPositive d.fst <;> simp [σ, hσ']
  have ho₁ : c₁.sideEnd (!σ) d.fst = (c₁.nextUpper.symm d.fst, false) := by
    rw [sideEnd]; cases hσ' : c₁.isPositive d.fst <;> simp [σ, hσ']
  have ho₂ : c₁.sideEnd (!σ) d.snd = (d.snd, true) := by
    rw [sideEnd, d.isPositive_snd]; cases hσ' : c₁.isPositive d.fst <;> simp [σ, hσ']
  have hcomb : ∀ {B : Block F₁} {T : List (Block F₁)} {e₁ e₂ : k},
      Block.Evaluates [B] (e₁ • 𝟙 (𝟙_ C)) → Block.Evaluates T (e₂ • z) →
      Block.Evaluates (B :: T) ((e₁ * e₂) • z) := fun {B T e₁ e₂} h₁ h₂ => by
    have this := h₁.append h₂
    refine (congrArg (Block.Evaluates _) ?_).mp this
    show (e₂ • z) ≫ (e₁ • 𝟙 (𝟙_ C)) = (e₁ * e₂) • z
    rw [Linear.comp_smul, Category.comp_id, smul_smul]
  have hloop : ∀ {u v : TangleEnd (Fin n₁)} (τ : 𝟙_ C ⟶ endsObject F₁ [u, v]),
      v = u.flip → F₁ u.1 = F₁ d.fst → HEq τ (cupEnd id (renameEnd F₁ u)) →
      Block.Evaluates [(⟨[u, v], τ⟩ : Block F₁)] (qdim k (F₁ d.fst) • 𝟙 (𝟙_ C)) := by
    rintro u _ τ rfl hu hτ
    rw [eq_of_heq (hτ.trans (StringNet.cupEnd_colour u)), ← hu]
    exact Block.evaluates_turn k u
  have hσside : ∀ {u v : TangleEnd (Fin n₁)} (τ : 𝟙_ C ⟶ endsObject F₁ [u, v]),
      (u = c₁.sideEnd σ d.fst ∧ v = c₁.sideEnd σ d.snd ∨
        u = c₁.sideEnd σ d.snd ∧ v = c₁.sideEnd σ d.fst) → HEq τ (cupEnd id (renameEnd F₁ u)) →
      Block.Evaluates [(⟨[u, v], τ⟩ : Block F₁)] (qdim k (F₁ d.fst) • 𝟙 (𝟙_ C)) := by
    intro u v τ huv hτ
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hloop τ (by rw [hs₁, hs₂]; rfl) (by rw [hs₁]) hτ
    · exact hloop τ (by rw [hs₁, hs₂]; rfl) (by rw [hs₂]) hτ
  have hcol : renameEnd F₁ (c₁.sideEnd (!σ) d.snd) =
      (renameEnd F₁ (c₁.sideEnd (!σ) d.fst)).flip := by
    rw [renameEnd_sideEnd hF₁, renameEnd_sideEnd hF₁, d.colour_snd h hF₁, d.isPositive_snd]
    cases σ <;> cases c₁.isPositive d.fst <;> rfl
  have hcut : ∀ τ : 𝟙_ C ⟶ endsObject F₁ [c₁.sideEnd (!σ) d.fst, c₁.sideEnd (!σ) d.snd],
      HEq τ (cupEnd id (renameEnd F₁ (c₁.sideEnd (!σ) d.fst))) →
      Block.Evaluates (⟨_, τ⟩ :: S.map (Block.relabel hE))
        ((if c.upper d.up = [] then qdim k (F₁ d.fst) else 1) • z) := by
    have hren : Block.Evaluates (S.map (Block.rename F₁ d.old)) z := hS.rename
    by_cases hnil : c.upper d.up = []
    · intro τ hτ
      have hp : c₁.nextUpper.symm d.fst = d.snd := by
        rw [← d.nextUpper_snd h hnil, Equiv.symm_apply_apply]
      have hsame : S.map (Block.relabel hE) = S.map (Block.rename F₁ d.old) :=
        List.map_congr_left fun X _ => Block.ext'
          (List.map_congr_left fun a _ => d.endMap_eq_of_upper_eq_nil h hnil a)
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
      rw [if_pos hnil, hsame, ← mul_one (qdim k (F₁ d.fst))]
      refine hcomb (hloop τ ?_ ?_ hτ) ((one_smul k z).symm ▸ hren)
      · rw [ho₁, ho₂, hp]; rfl
      · rw [ho₁, hp]; exact d.colour_snd h hF₁
    · obtain ⟨r, hr, hcutEnd, hkeep⟩ := d.exists_split_segment h hnil
      have hp : c₁.nextUpper.symm d.fst = d.old r := by
        rw [← hr, Equiv.symm_apply_apply]
      have e₁ : c₁.sideEnd (!σ) d.fst = (d.old r, false) := by rw [ho₁, hp]
      have e₂ : c₁.sideEnd (!σ) d.snd = TangleEnd.flip (d.snd, false) := ho₂
      rw [e₁, e₂]
      intro τ hτ
      have hc : renameEnd F₁ (d.snd, false) = renameEnd F₁ (d.old r, false) := by
        refine Prod.ext ?_ rfl
        show F₁ d.snd = F₁ (d.old r)
        rw [d.colour_snd h hF₁, ← hr, hF₁]
      let f : TangleEnd (Fin n₁) → TangleEnd (Fin n₁) :=
        Function.update id (d.old r, false) (d.snd, false)
      have hf : ∀ x, endObject F₁ (f x) = endObject F₁ x := fun x => by
        rcases eq_or_ne x (d.old r, false) with rfl | hx
        · simp only [f, Function.update_self]
          exact congrArg (endObject (id : C → C)) hc
        · simp [f, Function.update_of_ne hx]
      have hinj : Function.Injective fun a : TangleEnd (Fin n) => (d.old a.1, a.2) :=
        fun a b e => by
          simp only [Prod.mk.injEq] at e
          exact Prod.ext (d.old_injective e.1) e.2
      have hd : Block.darts (S.map (Block.rename F₁ d.old)) =
          (Block.darts S).map fun a => (d.old a.1, a.2) := by
        simp [Block.darts, List.flatMap_map, List.map_flatMap, Block.rename, Block.relabel]
      have key := Block.Evaluates.subdivide_relabel hc hf (Function.update_self ..)
        (fun x hx => Function.update_of_ne hx ..) (hd ▸ hn.map hinj)
        (hd ▸ List.mem_map_of_mem (hm (r, false))) hren hτ
      rw [if_neg hnil, one_smul]
      convert key using 2
      rw [List.map_map]
      refine List.map_congr_left fun X _ => Block.ext' ?_ ?_
      · show X.word.map d.endMap = (X.word.map (renameEnd d.old)).map f
        rw [List.map_map]
        refine List.map_congr_left fun a _ => ?_
        rcases eq_or_ne a (r, false) with rfl | ha
        · simpa [f] using hcutEnd
        · rw [hkeep a ha]
          show (d.old a.1, a.2) = f (d.old a.1, a.2)
          exact (Function.update_of_ne (fun e => ha (hinj e)) (d.snd, false) id).symm
      · exact (comp_eqToHom_heq ..).trans
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)).symm
  have hoside : ∀ {u v : TangleEnd (Fin n₁)} (τ : 𝟙_ C ⟶ endsObject F₁ [u, v]),
      (u = c₁.sideEnd (!σ) d.fst ∧ v = c₁.sideEnd (!σ) d.snd ∨
        u = c₁.sideEnd (!σ) d.snd ∧ v = c₁.sideEnd (!σ) d.fst) →
      HEq τ (cupEnd id (renameEnd F₁ u)) →
      Block.Evaluates (⟨[u, v], τ⟩ :: S.map (Block.relabel hE))
        ((if c.upper d.up = [] then qdim k (F₁ d.fst) else 1) • z) := by
    intro u v τ huv hτ
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcut τ hτ
    · have ho : endsObject id [renameEnd F₁ (c₁.sideEnd (!σ) d.fst),
          (renameEnd F₁ (c₁.sideEnd (!σ) d.fst)).flip] =
          endsObject F₁ [c₁.sideEnd (!σ) d.fst, c₁.sideEnd (!σ) d.snd] :=
        (StringNet.endsObject_colour (by rw [← hcol]; rfl)).symm
      refine .similar (Block.Similar.of_isRotation (Block.isRotation_turn_of_colour ?_ hτ
        (τ' := cupEnd id (renameEnd F₁ (c₁.sideEnd (!σ) d.fst)) ≫ eqToHom ho)
        (comp_eqToHom_heq ..)) _) (hcut _ (comp_eqToHom_heq ..))
      rw [hcol, TangleEnd.flip_flip]
  have hor : ∀ left, (c₁.sideEnd left p = c₁.sideEnd left d.fst ∧
        c₁.sideEnd left q = c₁.sideEnd left d.snd ∨
      c₁.sideEnd left p = c₁.sideEnd left d.snd ∧ c₁.sideEnd left q = c₁.sideEnd left d.fst) :=
    fun left => by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hor' : ∀ left, (c₁.sideEnd left q = c₁.sideEnd left d.fst ∧
        c₁.sideEnd left p = c₁.sideEnd left d.snd ∨
      c₁.sideEnd left q = c₁.sideEnd left d.snd ∧ c₁.sideEnd left p = c₁.sideEnd left d.fst) :=
    fun left => (hor left).symm.imp And.symm And.symm
  have hσ' : σ = true ∨ σ = false := by cases σ <;> simp
  rcases hσ' with e | e
  · refine .similar (Block.Similar.of_perm (List.Perm.swap ..)) (hcomb ?_ ?_)
    · exact hσside τL (e ▸ hor' true) hL
    · exact hoside τR (by rw [e]; exact hor false) hR
  · refine hcomb ?_ ?_
    · exact hσside τR (e ▸ hor false) hR
    · exact hoside τL (by rw [e]; exact hor' true) hL

end BigonData

end Canon.CrossingCode
