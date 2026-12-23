/-
The gluing isomorphisms for all labels and their laws.
-/
import Canon.Lemmas.TensorCat.FusionRules
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.CoreLemmas
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Reindex
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Swap

/-!
# Gluing for all labels

A modular functor on simple labels glues for all labels: the summand of a class `p` is included
by the gluing map of the pairing which the chosen identification of `p.outᘁ` with the
representative of the dual class gives.

## Main definitions

* `BordismPresentation.ModularFunctor.LabelCore.mapExt`,
  `BordismPresentation.ModularFunctor.LabelCore.glueExt`: morphisms and gluings for all labels.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [RightRigidCategory C]

/-- An identification of the dual of a representative with the representative of the dual
class. -/
def dualOutIso (p : SimpleClass C) : (p.out)ᘁ ≅ (SimpleClass.dual ℂ p).out :=
  (SimpleClass.nonempty_dual_out_iso ℂ p ((p.out)ᘁ : C)).some.symm

/-- The pairing of the representatives of a class and of its dual class. -/
def pairing (p : SimpleClass C) : (SimpleClass.dual ℂ p).out ⊗ p.out ⟶ 𝟙_ C :=
  (dualOutIso p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ

/-- It is the evaluation under the identification. -/
theorem whiskerRight_pairing (p : SimpleClass C) :
    (dualOutIso p).hom ▷ p.out ≫ pairing p = ε_ p.out (p.out)ᘁ := by
  simp [pairing]

/-- It is not zero. -/
theorem pairing_ne_zero (p : SimpleClass C) : pairing p ≠ 0 := fun h => by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have h0 : ε_ p.out (p.out)ᘁ = 0 := by rw [← whiskerRight_pairing, h, Limits.comp_zero]
  have hz := ExactPairing.evaluation_coevaluation (X := p.out) (Y := (p.out)ᘁ)
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at hz
  have h2 := congrArg (fun f => (λ_ p.out).inv ≫ f ≫ (ρ_ p.out).hom) hz
  exact SimpleClass.id_out_ne_zero p (by simpa using h2.symm)

omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [RightRigidCategory C] [Preadditive C] in
omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [RightRigidCategory C] [Preadditive C] in
/-- Components of a family at equal indices. -/
theorem family_congr {ι : Type} {X Y : ι → C} (η : ∀ i, X i ⟶ Y i) {i j : ι} (h : i = j) :
    η i = eqToHom (congrArg X h) ≫ η j ≫ eqToHom (congrArg Y h).symm := by
  subst h
  simp

omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [RightRigidCategory C] [Preadditive C] in
/-- A family with given components at the two glued circles and at the others. -/
theorem exists_family {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    {X Y : S.index → C} (u : X a ⟶ Y a) (v : X b ⟶ Y b)
    (w : ∀ k, X (G.keep k) ⟶ Y (G.keep k)) :
    ∃ η : X ⟶ Y, η a = u ∧ η b = v ∧ ∀ k, η (G.keep k) = w k := by
  classical
  refine ⟨fun j => if ha : a = j then ha ▸ u else if hb : b = j then hb ▸ v else
    have h := (((Labels.keep_cases G j).resolve_right (not_or.2 ⟨ha, hb⟩)))
    h.choose_spec ▸ w h.choose, ?_, ?_, fun k => ?_⟩
  · simp
  · simp [G.ne]
  · simp only [dif_neg (Labels.keep_ne_fst G k).symm, dif_neg (Labels.keep_ne_snd G k).symm]
    generalize_proofs h1 h2
    have key : ∀ k' (h : G.keep k' = G.keep k),
        (h ▸ w k' : X (G.keep k) ⟶ Y (G.keep k)) = w k := fun k' h => by
      obtain rfl := G.injective_keep h
      rfl
    exact key _ h2

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}

namespace LabelCore

variable (core : LabelCore θ r)

/-- The finitely many circles of a surface, as a finite type. -/
@[reducible]
def indexFintype (S : ParametrizedSurface) : Fintype S.index :=
  Fintype.ofFinite _

attribute [local instance] indexFintype

/-- The extended space of a surface. -/
abbrev ExtSpace (S : ParametrizedSurface) (l : S.index → C) : Type (max u v) :=
  Labels.Ext (core.space S) l

/-- The action of a morphism for all labels. -/
def mapExt {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C) :
    core.ExtSpace S (fun i => l (f.perm i)) ≃ₗ[ℂ] core.ExtSpace T l :=
  Labels.Ext.reindex f.perm (fun lab => core.map f lab) l

/-- The values of the action. -/
theorem mapExt_apply {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C)
    (F : core.ExtSpace S fun i => l (f.perm i)) (lab : T.index → SimpleClass C)
    (φ : ∀ k, l k ⟶ (lab k).out) :
    core.mapExt f l F lab φ = core.map f lab (F _ fun i => φ (f.perm i)) :=
  rfl

section Gluing

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)

/-- The inclusion of the summand of a class. -/
def glueSummand (p : SimpleClass C) :
    core.ExtSpace S (G.labels p.out (p.out)ᘁ l) →ₗ[ℂ] core.ExtSpace T l :=
  Labels.Ext.ofSummand G l (SimpleClass.dual ℂ) dualOutIso
    (fun lab p => core.glue G lab p _ (pairing p)) p

/-- The values of the inclusion. -/
theorem glueSummand_apply (p : SimpleClass C) (F : core.ExtSpace S (G.labels p.out (p.out)ᘁ l))
    (lab : T.index → SimpleClass C) (φ : ∀ k, l k ⟶ (lab k).out) :
    core.glueSummand G l p F lab φ = core.glue G lab p _ (pairing p)
      (F _ (Labels.Ext.glueFamily G l p _ (dualOutIso p).hom lab φ)) :=
  rfl

/-- The gluing isomorphism for all labels. -/
def glueExt : core.ExtSpace T l ≃ₗ[ℂ]
    ⨁ p : SimpleClass C, core.ExtSpace S (G.labels p.out (p.out)ᘁ l) :=
  Labels.Ext.glueEquiv G l (SimpleClass.dual ℂ) dualOutIso
    (fun lab p => core.glue G lab p _ (pairing p))
    fun lab => core.glue_bijective G lab _ pairing pairing_ne_zero

open Classical in
/-- Its inverse on a summand. -/
theorem glueExt_symm_lof (p : SimpleClass C)
    (F : core.ExtSpace S (G.labels p.out (p.out)ᘁ l)) :
    (core.glueExt G l).symm (DirectSum.lof ℂ _ _ p F) = core.glueSummand G l p F :=
  Labels.Ext.glueEquiv_symm_lof G l _ _ _ _ p F

open Classical in
/-- The inclusion is read off by the isomorphism. -/
theorem glueExt_glueSummand (p : SimpleClass C)
    (F : core.ExtSpace S (G.labels p.out (p.out)ᘁ l)) :
    core.glueExt G l (core.glueSummand G l p F) = DirectSum.lof ℂ _ _ p F := by
  rw [← glueExt_symm_lof, LinearEquiv.apply_symm_apply]

open Classical in
/-- Linear statements on glued surfaces need only be checked on the summands. -/
theorem glueExt_induction {motive : core.ExtSpace T l → Prop} (h0 : motive 0)
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (h : ∀ p F, motive (core.glueSummand G l p F)) (x : core.ExtSpace T l) : motive x := by
  obtain ⟨y, rfl⟩ := (core.glueExt G l).symm.surjective x
  induction y using DirectSum.induction_on with
  | zero => simpa using h0
  | of p F => simpa only [← DirectSum.lof_eq_of ℂ, glueExt_symm_lof] using h p F
  | add y z hy hz => simpa using hadd _ _ hy hz

omit [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] [MonoidalCategory C] in
/-- Morphisms of labels map the summands to the summands. -/
theorem eqToHom_map {ι : Type} {V : (ι → SimpleClass C) → FGModuleCat.{0} ℂ} {l l' : ι → C}
    (h : l = l') (F : Labels.Ext V l) (lab : ι → SimpleClass C)
    (φ : ∀ i, l' i ⟶ (lab i).out) :
    Labels.Ext.map (eqToHom h : l ⟶ l') F lab φ =
      F lab fun i => eqToHom (congrFun h i) ≫ φ i := by
  subst h
  rfl

end Gluing

/-- A morphism glued from another one maps summand to summand. -/
theorem mapExt_glueSummand {S T S' T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
    (G : Gluing S a b T) (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg)
    (h3 : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (ha : f.perm a = a') (hb : f.perm b = b') (hk : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hw : g.weight = f.weight) (l : T'.index → C) (p : SimpleClass C)
    (hl : G.labels p.out (p.out)ᘁ (fun j => l (g.perm j)) =
      fun j => G'.labels p.out (p.out)ᘁ l (f.perm j))
    (F : core.ExtSpace S (G.labels p.out (p.out)ᘁ fun j => l (g.perm j))) :
    core.mapExt g l (core.glueSummand G _ p F) =
      core.glueSummand G' l p (core.mapExt f _ (Labels.Ext.map (eqToHom hl :) F)) := by
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  have hL : glueLab G p (SimpleClass.dual ℂ p) (fun j => lab (g.perm j)) =
      fun j => glueLab G' p (SimpleClass.dual ℂ p) lab (f.perm j) := funext fun j => by
    rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
    · rw [Labels.glueLab_keep, hk, Labels.glueLab_keep]
    · rw [Labels.glueLab_fst, ha, Labels.glueLab_fst]
    · rw [Labels.glueLab_snd, hb, Labels.glueLab_snd]
  rw [mapExt_apply, glueSummand_apply,
    core.glue_map G G' f g hf hg h1 h2 h3 ha hb hk hw lab p _ _ hL, glueSummand_apply,
    mapExt_apply, eqToHom_map]
  refine congrArg (fun y => core.glue G' lab p _ (pairing p) (core.map f _ y)) ?_
  refine Labels.Ext.eval_congr F hL fun j => ?_
  rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · rw [family_congr (Labels.Ext.glueFamily G' l p _ (dualOutIso p).hom lab φ) (hk k),
      Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_keep]
    simp
  · rw [family_congr (Labels.Ext.glueFamily G' l p _ (dualOutIso p).hom lab φ) ha,
      Labels.Ext.glueFamily_fst, Labels.Ext.glueFamily_fst]
    simp
  · rw [family_congr (Labels.Ext.glueFamily G' l p _ (dualOutIso p).hom lab φ) hb,
      Labels.Ext.glueFamily_snd, Labels.Ext.glueFamily_snd]
    simp

/-- The two orders of gluing at disjoint pairs of circles include the summands alike. -/
theorem glueSummand_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index}
    {c₁ d₁ : S₁.index} {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T)
    (G₂ : Gluing S c d S₂) (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c)
    (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a) (hb : G₂.keep b₂ = b)
    (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hx : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j : SimpleClass C)
    (hl : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l))
    (F : core.ExtSpace S (G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l))) :
    core.glueSummand G₁₂ l j (core.glueSummand G₁ _ i F) =
      core.glueSummand G₂₁ l i (core.glueSummand G₂ _ j (Labels.Ext.map (eqToHom hl :) F)) := by
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  have hL : glueLab G₁ i (SimpleClass.dual ℂ i) (glueLab G₁₂ j (SimpleClass.dual ℂ j) lab) =
      glueLab G₂ j (SimpleClass.dual ℂ j) (glueLab G₂₁ i (SimpleClass.dual ℂ i) lab) :=
    funext fun s => by
      rcases Labels.keep_cases G₁ s with ⟨k', rfl⟩ | rfl | rfl
      · rcases Labels.keep_cases G₁₂ k' with ⟨k, rfl⟩ | rfl | rfl
        · rw [Labels.glueLab_keep, Labels.glueLab_keep, hk, Labels.glueLab_keep,
            Labels.glueLab_keep]
        · rw [Labels.glueLab_keep, Labels.glueLab_fst, hc, Labels.glueLab_fst]
        · rw [Labels.glueLab_keep, Labels.glueLab_snd, hd, Labels.glueLab_snd]
      · conv_rhs => rw [← ha]
        rw [Labels.glueLab_fst, Labels.glueLab_keep, Labels.glueLab_fst]
      · conv_rhs => rw [← hb]
        rw [Labels.glueLab_snd, Labels.glueLab_keep, Labels.glueLab_snd]
  rw [glueSummand_apply, glueSummand_apply,
    core.glue_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx lab i _ j _ _ _ hL, glueSummand_apply,
    glueSummand_apply, eqToHom_map]
  refine congrArg (fun y => core.glue G₂₁ lab i _ (pairing i)
    (core.glue G₂ _ j _ (pairing j) y)) ?_
  refine Labels.Ext.eval_congr F hL fun s => ?_
  rcases Labels.keep_cases G₁ s with ⟨k', rfl⟩ | rfl | rfl
  · rcases Labels.keep_cases G₁₂ k' with ⟨k, rfl⟩ | rfl | rfl
    · rw [family_congr (Labels.Ext.glueFamily G₂ _ j _ (dualOutIso j).hom _ _) (hk k),
        Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_keep,
        Labels.Ext.glueFamily_keep]
      simp
    · rw [family_congr (Labels.Ext.glueFamily G₂ _ j _ (dualOutIso j).hom _ _) hc,
        Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_fst, Labels.Ext.glueFamily_fst]
      simp
    · rw [family_congr (Labels.Ext.glueFamily G₂ _ j _ (dualOutIso j).hom _ _) hd,
        Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_snd, Labels.Ext.glueFamily_snd]
      simp
  · rw [family_congr (Labels.Ext.glueFamily G₂ _ j _ (dualOutIso j).hom _ _) ha.symm,
      Labels.Ext.glueFamily_fst, Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_fst]
    simp
  · rw [family_congr (Labels.Ext.glueFamily G₂ _ j _ (dualOutIso j).hom _ _) hb.symm,
      Labels.Ext.glueFamily_snd, Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_snd]
    simp

/-- With the circles in the other order the summand of `i` is that of the class of its dual. -/
theorem glueSummand_swap {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (G' : Gluing S b a T) (hx : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (hkeep : G'.keep = G.keep)
    (l : T.index → C) (i j : SimpleClass C) (s : (i.out)ᘁ ≅ j.out) (t : i.out ≅ (j.out)ᘁ)
    (hst : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ)
    (η : G.labels i.out (i.out)ᘁ l ⟶ G'.labels j.out (j.out)ᘁ l)
    (ha : G.labels i.out (i.out)ᘁ l a = i.out) (ha' : (j.out)ᘁ = G'.labels j.out (j.out)ᘁ l a)
    (hb : G.labels i.out (i.out)ᘁ l b = (i.out)ᘁ) (hb' : j.out = G'.labels j.out (j.out)ᘁ l b)
    (hk : ∀ k, G.labels i.out (i.out)ᘁ l (G.keep k) = G'.labels j.out (j.out)ᘁ l (G.keep k))
    (hηa : η a = eqToHom ha ≫ t.hom ≫ eqToHom ha')
    (hηb : η b = eqToHom hb ≫ s.hom ≫ eqToHom hb')
    (hηk : ∀ k, η (G.keep k) = eqToHom (hk k))
    (F : core.ExtSpace S (G.labels i.out (i.out)ᘁ l)) :
    core.glueSummand G' l j (Labels.Ext.map η F) = core.glueSummand G l i F := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain rfl : SimpleClass.dual ℂ i = j :=
    SimpleClass.eq_of_nonempty_out_iso ⟨(dualOutIso i).symm ≪≫ s⟩
  have hi : SimpleClass.dual ℂ (SimpleClass.dual ℂ i) = i :=
    SimpleClass.eq_of_nonempty_out_iso ⟨(dualOutIso _).symm ≪≫ t.symm⟩
  let dq : ((SimpleClass.dual ℂ i).out)ᘁ ≅ i.out :=
    dualOutIso _ ≪≫ eqToIso (congrArg SimpleClass.out hi)
  obtain ⟨α, hα⟩ := Labels.exists_eq_smul_id i (t.hom ≫ dq.hom)
  obtain ⟨β, hβ⟩ := Labels.exists_eq_smul_id _ ((dualOutIso i).inv ≫ s.hom)
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  classical
  set x := F _ (Labels.Ext.glueFamily G l i _ (dualOutIso i).hom lab φ) with hxdef
  have hL : glueLab G i (SimpleClass.dual ℂ i) lab = glueLab G' (SimpleClass.dual ℂ i)
      (SimpleClass.dual ℂ (SimpleClass.dual ℂ i)) lab := funext fun k => by
    rcases Labels.keep_cases G k with ⟨k, rfl⟩ | rfl | rfl
    · rw [Labels.glueLab_keep]
      conv_rhs => rw [← congrFun hkeep k, Labels.glueLab_keep]
    · rw [Labels.glueLab_fst, Labels.glueLab_snd, hi]
    · rw [Labels.glueLab_snd, Labels.glueLab_fst]
  have hm : Labels.Ext.map η F _ (Labels.Ext.glueFamily G' l (SimpleClass.dual ℂ i) _
      (dualOutIso _).hom lab φ) = (β * α) • congrLab (core.space S) hL x := by
    let m : ∀ k, G.labels i.out (i.out)ᘁ l k ⟶ (glueLab G' (SimpleClass.dual ℂ i)
        (SimpleClass.dual ℂ (SimpleClass.dual ℂ i)) lab k).out := fun k =>
      Labels.Ext.glueFamily G l i _ (dualOutIso i).hom lab φ k ≫
        eqToHom (congrArg SimpleClass.out (congrFun hL k))
    rw [Labels.Ext.map_apply, Labels.Ext.eval_congr F hL (φ' := m) fun _ => rfl]
    have hz : (fun k => η k ≫ Labels.Ext.glueFamily G' l (SimpleClass.dual ℂ i) _
        (dualOutIso _).hom lab φ k) =
        fun k => ((if k = b then β else 1) * if k = a then α else 1) • m k := funext fun k => by
      rcases Labels.keep_cases G k with ⟨k, rfl⟩ | rfl | rfl
      · rw [hηk, family_congr (Labels.Ext.glueFamily G' l _ _ (dualOutIso _).hom lab φ)
          (congrFun hkeep k).symm, Labels.Ext.glueFamily_keep]
        simp [m, Labels.Ext.glueFamily_keep, Labels.keep_ne_fst G k, Labels.keep_ne_snd G k]
      · rw [hηa, Labels.Ext.glueFamily_snd]
        simp only [m, Labels.Ext.glueFamily_fst, if_neg G.ne, if_pos, one_mul]
        have h := congrArg (fun f => eqToHom (Labels.labels_fst G i.out (i.out)ᘁ l) ≫ f ≫
          eqToHom (congrArg SimpleClass.out ((Labels.glueLab_snd G' (SimpleClass.dual ℂ i)
            (SimpleClass.dual ℂ (SimpleClass.dual ℂ i)) lab).trans hi).symm)) hα
        simpa [dq] using h
      · rw [hηb, Labels.Ext.glueFamily_fst]
        simp only [m, Labels.Ext.glueFamily_snd, if_neg G.ne.symm, if_pos, mul_one]
        have h := congrArg (fun f => eqToHom (Labels.labels_snd G i.out (i.out)ᘁ l) ≫
          (dualOutIso i).hom ≫ f ≫ eqToHom (congrArg SimpleClass.out
            (Labels.glueLab_fst G' (SimpleClass.dual ℂ i)
              (SimpleClass.dual ℂ (SimpleClass.dual ℂ i)) lab).symm)) hβ
        simpa using h
    rw [hz, MultilinearMap.map_smul_univ, Finset.prod_mul_distrib]
    simp
  rw [glueSummand_apply, glueSummand_apply, hm, map_smul]
  have hc : ((eqToHom (congrArg SimpleClass.out hi) ⊗ₘ
      eqToHom (rfl : (SimpleClass.dual ℂ i).out = _)) ≫
        (dq.inv ▷ (SimpleClass.dual ℂ i).out ≫
          ε_ (SimpleClass.dual ℂ i).out ((SimpleClass.dual ℂ i).out)ᘁ)) =
      pairing (SimpleClass.dual ℂ i) := by
    simp [dq, pairing]
  have hL' : glueLab G i (SimpleClass.dual ℂ i) lab = glueLab G' (SimpleClass.dual ℂ i) i lab :=
    hL.trans (by rw [hi])
  have h1 := core.glue_congr G' rfl rfl hi (pairing (SimpleClass.dual ℂ i)) _ hc
    (hL.symm.trans hL') (congrLab (core.space S) hL x)
  rw [congrLab_trans, congrLab_refl, LinearEquiv.refl_apply] at h1
  rw [← h1, core.glue_swap G G' hx hkeep lab i (SimpleClass.dual ℂ i) _ hL']
  rw [← LinearMap.smul_apply, ← core.glue_smul,
    Labels.swap_coupon θ (dualOutIso i) dq s t hst hα hβ]
  rfl

end LabelCore

end BordismPresentation.ModularFunctor

end
