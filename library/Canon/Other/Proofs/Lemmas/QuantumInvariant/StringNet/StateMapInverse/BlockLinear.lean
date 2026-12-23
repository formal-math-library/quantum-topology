import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Rotation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Multilinear

/-!
# The value of a collection is linear in each vector

Whether a collection of blocks contracts to a scalar depends on the words alone, and a way of
contracting it gives a scalar that is linear in the vector of each block.

## Main results

* `Canon.StringNet.Block.Evaluates.exists_linear`: a linear map gives a value for each vector.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe w' v u w

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

/-- Bending is linear in the vector bent through. -/
theorem bend_linear_comb (a : TangleEnd κ) (w : List (TangleEnd κ)) (c d : k)
    (ψ ψ' : 𝟙_ C ⟶ endsObject F (a.flip :: w)) :
    bend a w (c • ψ + d • ψ') = c • bend a w ψ + d • bend a w ψ' := by
  simp only [bend]
  erw [TuraevViro.padEnds_linear_comb, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp]

/-- Rotation is linear. -/
theorem rotateBlock_linear_comb (l m : List (TangleEnd κ)) (c d : k)
    (φ φ' : 𝟙_ C ⟶ endsObject F (l ++ m)) :
    rotateBlock (endObject F) l m (c • φ + d • φ') =
      c • rotateBlock (endObject F) l m φ + d • rotateBlock (endObject F) l m φ' := by
  simp [rotateBlock, rotateHom, Preadditive.add_comp, Preadditive.comp_add,
    MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategory C] in
private theorem forall₂_append_cons {α β : Type*} {R : α → β → Prop} :
    ∀ {L : List α} {a : α} {M : List α} {U : List β}, List.Forall₂ R (L ++ a :: M) U →
      ∃ L' b M', U = L' ++ b :: M' ∧ List.Forall₂ R L L' ∧ R a b ∧ List.Forall₂ R M M'
  | [], _, _, _, .cons h hs => ⟨[], _, _, rfl, .nil, h, hs⟩
  | _ :: L, _, _, _, .cons h hs =>
    let ⟨L', b, M', e, h₁, h₂, h₃⟩ := forall₂_append_cons hs
    ⟨_ :: L', b, M', congrArg _ e, .cons h h₁, h₂, h₃⟩

/-- The contraction of a collection gives, for every vector on one of its blocks, a value that
depends linearly on that vector. -/
theorem Evaluates.exists_linear {S : List (Block F)} {z : End (𝟙_ C)} (h : Evaluates S z) :
    ∀ (L M : List (Block F)) (w : List (TangleEnd κ)) (χ₀ : 𝟙_ C ⟶ endsObject F w),
      S = L ++ ⟨w, χ₀⟩ :: M →
      ∃ v : (𝟙_ C ⟶ endsObject F w) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C),
        ∀ χ, Evaluates (L ++ ⟨w, χ⟩ :: M) (v χ) := by
  induction h with
  | scalar zs =>
    intro L M w χ₀ e
    obtain ⟨zl, zr, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 e
    obtain ⟨z₀, zm, rfl, hz, rfl⟩ := List.map_eq_cons_iff.1 hr
    injection hz with hw _
    subst hw
    let pl : List (End (𝟙_ C)) := zl
    let pr : List (End (𝟙_ C)) := zm
    refine ⟨(Linear.rightComp k (𝟙_ C) pl.prod).comp (Linear.leftComp k (𝟙_ C) pr.prod),
      fun χ => ?_⟩
    let x : End (𝟙_ C) := χ
    have hs := Evaluates.scalar (F := F) (pl ++ x :: pr)
    erw [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at hs
    exact hs
  | @step S T z hs _ ih =>
    intro L M w χ₀ e
    cases hs with
    | close u a φ S' =>
      cases L with
      | nil =>
        obtain ⟨hw, rfl⟩ := List.cons.inj e
        injection hw with hw _
        subst hw
        obtain ⟨v, hv⟩ := ih [] S' _ _ rfl
        exact ⟨v.comp (Linear.rightComp k (𝟙_ C) (padEnds F u [] (s := [a, a.flip]) (t := [])
          (capEnd F a))), fun χ => .step (.close u a χ S') (hv _)⟩
      | cons B L =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        obtain ⟨v, hv⟩ := ih (_ :: L) M w χ₀ rfl
        exact ⟨v, fun χ => .step (.close u a φ _) (hv χ)⟩
    | join u a x φ ψ S' =>
      cases L with
      | nil =>
        obtain ⟨hw, rfl⟩ := List.cons.inj e
        injection hw with hw _
        subst hw
        obtain ⟨v, hv⟩ := ih [] S' _ _ rfl
        exact ⟨v.comp (Linear.rightComp k (𝟙_ C) (padEnds F u [] (bend a x ψ))),
          fun χ => .step (.join u a x χ ψ S') (hv _)⟩
      | cons B L =>
        cases L with
        | nil =>
          obtain ⟨rfl, e'⟩ := List.cons.inj e
          obtain ⟨hw, rfl⟩ := List.cons.inj e'
          injection hw with hw _
          subst hw
          obtain ⟨v, hv⟩ := ih [] S' _ _ rfl
          refine ⟨{ toFun := fun χ => v (φ ≫ padEnds F u [] (bend a x χ))
                    map_add' := fun χ χ' => ?_
                    map_smul' := fun c χ => ?_ }, fun χ => .step (.join u a x φ χ S') (hv _)⟩
          · have := bend_linear_comb (k := k) a x 1 1 χ χ'
            simp only [one_smul] at this
            rw [this]
            have := TuraevViro.padEnds_linear_comb (k := k) F u [] 1 1 (bend a x χ) (bend a x χ')
            simp only [one_smul] at this
            erw [this, Preadditive.comp_add, map_add]
          · have := bend_linear_comb (k := k) a x c 0 χ χ
            simp only [zero_smul, add_zero] at this
            rw [this]
            have := TuraevViro.padEnds_linear_comb (k := k) F u [] c 0 (bend a x χ) (bend a x χ)
            simp only [zero_smul, add_zero] at this
            erw [this, Linear.comp_smul, map_smul]
            rfl
        | cons B' L =>
          obtain ⟨rfl, e'⟩ := List.cons.inj e
          obtain ⟨rfl, rfl⟩ := List.cons.inj e'
          obtain ⟨v, hv⟩ := ih (_ :: L) M w χ₀ rfl
          exact ⟨v, fun χ => .step (.join u a x φ ψ _) (hv χ)⟩
  | @similar S T z hs _ ih =>
    intro L M w χ₀ e
    subst e
    obtain ⟨U, hU, hp⟩ := hs
    obtain ⟨L', B, M', rfl, hL, hB, hM⟩ := forall₂_append_cons hU
    obtain ⟨T₁, T₂, rfl⟩ := List.append_of_mem (hp.subset
        (List.mem_append_right _ List.mem_cons_self))
    have hp' : (L' ++ M').Perm (T₁ ++ T₂) := (List.perm_cons B).1
      ((List.perm_middle.symm.trans hp).trans List.perm_middle)
    have hpermB : ∀ X : Block F, (L' ++ X :: M').Perm (T₁ ++ X :: T₂) := fun X =>
      (List.perm_middle.trans (hp'.cons X)).trans List.perm_middle.symm
    generalize hW : (⟨w, χ₀⟩ : Block F) = W at hB
    obtain ⟨l, m, φ⟩ := hB
    injection hW with hw _
    subst hw
    obtain ⟨v, hv⟩ := ih T₁ T₂ _ _ rfl
    refine ⟨{ toFun := fun χ => v (rotateBlock (endObject F) l m χ)
              map_add' := fun χ χ' => ?_
              map_smul' := fun c χ => ?_ }, fun χ =>
      .similar ⟨_, List.rel_append hL (.cons (.rotate l m χ) hM), hpermB _⟩ (hv _)⟩
    · have := rotateBlock_linear_comb (k := k) l m 1 1 χ χ'
      simp only [one_smul] at this
      erw [this, map_add]
    · have := rotateBlock_linear_comb (k := k) l m c 0 χ χ
      simp only [zero_smul, add_zero] at this
      erw [this, map_smul]
      rfl

end Canon.StringNet.Block
