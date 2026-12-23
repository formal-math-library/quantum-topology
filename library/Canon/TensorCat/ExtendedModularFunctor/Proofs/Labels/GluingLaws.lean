/-
The laws of the gluing isomorphisms for all labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Gluing

/-!
# Laws of gluing for all labels

The gluing isomorphisms are natural in the labels, commute with glued morphisms, do not depend
on the order of the two circles and may be iterated in either order.

## Main results

* `BordismPresentation.ModularFunctor.LabelCore.glueExt_natural`,
  `BordismPresentation.ModularFunctor.LabelCore.glueExt_map`,
  `BordismPresentation.ModularFunctor.LabelCore.glueExt_swap`,
  `BordismPresentation.ModularFunctor.LabelCore.glueExt_comm`.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor.LabelCore

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (core : LabelCore θ r)

attribute [local instance] indexFintype

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)

/-- The component of an included summand at its class. -/
theorem glueExt_glueSummand_self (l : T.index → C) (p : SimpleClass C)
    (F : core.ExtSpace S (G.labels p.out (p.out)ᘁ l)) :
    core.glueExt G l (core.glueSummand G l p F) p = F := by
  classical
  simp [glueExt_glueSummand, DirectSum.lof_eq_of]

/-- The component of an included summand at another class. -/
theorem glueExt_glueSummand_ne (l : T.index → C) {p q : SimpleClass C} (h : p ≠ q)
    (F : core.ExtSpace S (G.labels p.out (p.out)ᘁ l)) :
    core.glueExt G l (core.glueSummand G l p F) q = 0 := by
  classical
  simp [glueExt_glueSummand, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm]

/-- Gluing is natural in the labels. -/
theorem glueExt_natural {l l' : T.index → C} (η : l ⟶ l') (x : core.ExtSpace T l)
    (i : SimpleClass C) :
    core.glueExt G l' (Labels.Ext.map η x) i =
      Labels.Ext.map (G.labelsMap i.out (i.out)ᘁ η) (core.glueExt G l x i) := by
  induction x using core.glueExt_induction G l with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | h p F =>
    rw [glueSummand, Labels.Ext.map_ofSummand]
    rcases eq_or_ne p i with rfl | h
    · exact (core.glueExt_glueSummand_self G l' p _).trans
        (congrArg _ (core.glueExt_glueSummand_self G l p F).symm)
    · exact (core.glueExt_glueSummand_ne G l' h _).trans
        ((congrArg _ (core.glueExt_glueSummand_ne G l h F)).trans (map_zero _)).symm

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The labels of the surface to be glued follow a morphism glued from another. -/
theorem labels_comp_perm {S' T' : ParametrizedSurface} {a' b' : S'.index}
    (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T') (ha : f.perm a = a')
    (hb : f.perm b = b') (hk : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j)) (X Y : C)
    (l : T'.index → C) :
    G.labels X Y (fun j => l (g.perm j)) = fun j => G'.labels X Y l (f.perm j) := funext fun j => by
  rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · rw [Labels.labels_keep, hk, Labels.labels_keep]
  · rw [Labels.labels_fst, ha, Labels.labels_fst]
  · rw [Labels.labels_snd, hb, Labels.labels_snd]

/-- A morphism glued from another one acts summand by summand. -/
theorem glueExt_map {S' T' : ParametrizedSurface} {a' b' : S'.index}
    (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg)
    (h3 : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (ha : f.perm a = a') (hb : f.perm b = b') (hk : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hw : g.weight = f.weight) (l : T'.index → C) (i : SimpleClass C)
    (hl : G.labels i.out (i.out)ᘁ (fun j => l (g.perm j)) =
      fun j => G'.labels i.out (i.out)ᘁ l (f.perm j))
    (x : core.ExtSpace T fun j => l (g.perm j)) :
    core.glueExt G' l (core.mapExt g l x) i =
      core.mapExt f _ (Labels.Ext.map (eqToHom hl :) (core.glueExt G _ x i)) := by
  induction x using core.glueExt_induction G _ with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | h p F =>
    rw [core.mapExt_glueSummand G G' f g hf hg h1 h2 h3 ha hb hk hw l p
      (labels_comp_perm G G' f g ha hb hk _ _ l) F]
    rcases eq_or_ne p i with rfl | h
    · rw [glueExt_glueSummand_self, glueExt_glueSummand_self]
    · rw [glueExt_glueSummand_ne _ _ _ h, glueExt_glueSummand_ne _ _ _ h]
      simp

/-- The order of the glued circles does not matter. -/
theorem glueExt_swap (G' : Gluing S b a T) (hx : ∀ x ∈ S.body, G'.toFun x = G.toFun x)
    (hkeep : G'.keep = G.keep) (l : T.index → C) (i j : SimpleClass C)
    (s : (i.out)ᘁ ≅ j.out) (t : i.out ≅ (j.out)ᘁ)
    (hst : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ)
    (η : G.labels i.out (i.out)ᘁ l ⟶ G'.labels j.out (j.out)ᘁ l)
    (ha : G.labels i.out (i.out)ᘁ l a = i.out) (ha' : (j.out)ᘁ = G'.labels j.out (j.out)ᘁ l a)
    (hb : G.labels i.out (i.out)ᘁ l b = (i.out)ᘁ) (hb' : j.out = G'.labels j.out (j.out)ᘁ l b)
    (hk : ∀ k, G.labels i.out (i.out)ᘁ l (G.keep k) = G'.labels j.out (j.out)ᘁ l (G.keep k))
    (hηa : η a = eqToHom ha ≫ t.hom ≫ eqToHom ha')
    (hηb : η b = eqToHom hb ≫ s.hom ≫ eqToHom hb')
    (hηk : ∀ k, η (G.keep k) = eqToHom (hk k)) (x : core.ExtSpace T l) :
    core.glueExt G' l x j = Labels.Ext.map η (core.glueExt G l x i) := by
  induction x using core.glueExt_induction G l with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | h p F =>
    rcases eq_or_ne p i with rfl | h
    · rw [glueExt_glueSummand_self,
        ← core.glueSummand_swap G G' hx hkeep l p j s t hst η ha ha' hb hb' hk hηa hηb hηk F,
        glueExt_glueSummand_self]
    · obtain ⟨tp, htp⟩ := Labels.exists_swap_iso θ (dualOutIso p)
      have hfst := Labels.labels_fst G p.out (p.out)ᘁ l
      have hsnd := Labels.labels_snd G p.out (p.out)ᘁ l
      have hfst' := Labels.labels_snd G' (SimpleClass.dual ℂ p).out
        ((SimpleClass.dual ℂ p).out)ᘁ l
      have hsnd' := Labels.labels_fst G' (SimpleClass.dual ℂ p).out
        ((SimpleClass.dual ℂ p).out)ᘁ l
      have hk' : ∀ k, G.labels p.out (p.out)ᘁ l (G.keep k) = G'.labels (SimpleClass.dual ℂ p).out
          ((SimpleClass.dual ℂ p).out)ᘁ l (G.keep k) := fun k => by
        rw [Labels.labels_keep]
        conv_rhs => rw [← congrFun hkeep k, Labels.labels_keep]
      obtain ⟨ηp, hpa, hpb, hpk⟩ := exists_family G
        (X := G.labels p.out (p.out)ᘁ l) (Y := G'.labels (SimpleClass.dual ℂ p).out
          ((SimpleClass.dual ℂ p).out)ᘁ l)
        (eqToHom hfst ≫ tp.hom ≫ eqToHom hfst'.symm)
        (eqToHom hsnd ≫ (dualOutIso p).hom ≫ eqToHom hsnd'.symm) fun k => eqToHom (hk' k)
      have hne : SimpleClass.dual ℂ p ≠ j := fun e => h (SimpleClass.eq_of_nonempty_out_iso
        ⟨tp ≪≫ eqToIso (congrArg (fun q : SimpleClass C => ((q.out)ᘁ : C)) e) ≪≫ t.symm⟩)
      rw [glueExt_glueSummand_ne _ _ _ h, map_zero,
        ← core.glueSummand_swap G G' hx hkeep l p _ (dualOutIso p) tp htp ηp hfst hfst'.symm hsnd
          hsnd'.symm hk' hpa hpb hpk F, glueExt_glueSummand_ne _ _ _ hne]

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The labels under two gluings at disjoint pairs of circles. -/
theorem labels_comm {S₁ S₂ T : ParametrizedSurface} {c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (X Y X' Y' : C) (l : T.index → C) :
    G₁.labels X Y (G₁₂.labels X' Y' l) = G₂.labels X' Y' (G₂₁.labels X Y l) := funext fun s => by
  rcases Labels.keep_cases G₁ s with ⟨k', rfl⟩ | rfl | rfl
  · rcases Labels.keep_cases G₁₂ k' with ⟨k, rfl⟩ | rfl | rfl
    · rw [Labels.labels_keep, Labels.labels_keep, hk, Labels.labels_keep, Labels.labels_keep]
    · rw [Labels.labels_keep, Labels.labels_fst, hc, Labels.labels_fst]
    · rw [Labels.labels_keep, Labels.labels_snd, hd, Labels.labels_snd]
  · conv_rhs => rw [← ha]
    rw [Labels.labels_fst, Labels.labels_keep, Labels.labels_fst]
  · conv_rhs => rw [← hb]
    rw [Labels.labels_snd, Labels.labels_keep, Labels.labels_snd]

/-- Two gluings at disjoint pairs of circles may be made in either order. -/
theorem glueExt_comm {S₁ S₂ T : ParametrizedSurface} {c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hx : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j : SimpleClass C)
    (hl : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l))
    (x : core.ExtSpace T l) :
    Labels.Ext.map (eqToHom hl :) (core.glueExt G₁ _ (core.glueExt G₁₂ l x j) i) =
      core.glueExt G₂ _ (core.glueExt G₂₁ l x i) j := by
  induction x using core.glueExt_induction G₁₂ l with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | h q y =>
    induction y using core.glueExt_induction G₁ _ with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
    | h p F =>
      rw [core.glueSummand_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx l p q
        (labels_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk _ _ _ _ l)]
      conv_lhs => rw [← core.glueSummand_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx l p q
        (labels_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk _ _ _ _ l)]
      rcases eq_or_ne q j with rfl | hq
      · rcases eq_or_ne p i with rfl | hp
        · rw [glueExt_glueSummand_self, glueExt_glueSummand_self, glueExt_glueSummand_self,
            glueExt_glueSummand_self]
        · rw [glueExt_glueSummand_self, glueExt_glueSummand_ne _ _ _ hp,
            glueExt_glueSummand_ne _ _ _ hp]
          simp
      · rw [glueExt_glueSummand_ne _ _ _ hq]
        rcases eq_or_ne p i with rfl | hp
        · rw [glueExt_glueSummand_self, glueExt_glueSummand_ne _ _ _ hq]
          simp
        · rw [glueExt_glueSummand_ne _ _ _ hp]
          simp

end BordismPresentation.ModularFunctor.LabelCore

end
