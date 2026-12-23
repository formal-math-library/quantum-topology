/-
The fusion and S-moves for all labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.GluingLaws
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.SphereMoves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.UnionLaws

/-!
# The fusion and S-moves for all labels

Gluing two standard spheres composes morphisms by the evaluation of the glued class, and the
S-move on a torus with a hole has between the summands the linked strands, for all labels.

## Main results

* `BordismPresentation.ModularFunctor.LabelCore.fusionExt`,
  `BordismPresentation.ModularFunctor.LabelCore.sMoveExt`.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

section Word

variable {C : Type u} [Category.{v} C]

/-- A morphism between identifications is the same arrow. -/
theorem arrow_mk_conj {X X' Y Y' : C} (p : X = X') (f : X' ⟶ Y') (q : Y' = Y) :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q
  simp

/-- An identification is the arrow of an identity. -/
theorem arrow_mk_eqToHom {X Y Z : C} (p : X = Y) (q : X = Z) :
    Arrow.mk (eqToHom p) = Arrow.mk (𝟙 Z) := by
  subst p q
  rfl

/-- A morphism after an identification is the same arrow. -/
theorem arrow_mk_left {X X' Y : C} (p : X = X') (f : X' ⟶ Y) :
    Arrow.mk (eqToHom p ≫ f) = Arrow.mk f := by
  subst p
  simp

/-- A conjugated morphism after an identification. -/
theorem conj_left {X X' Y Y' : C} (p : X = X') (q : X' = X) (f : X ⟶ Y) (r : Y = Y') :
    eqToHom p ≫ eqToHom q ≫ f ≫ eqToHom r = f ≫ eqToHom r := by
  subst p
  simp

variable [MonoidalCategory C]

/-- The product of three letters. -/
theorem tensorWordMap_three {f g : Fin 3 → C} (η : ∀ k, f k ⟶ g k) {V X Y V' X' Y' : C}
    (a : V ⟶ V') (x : X ⟶ X') (y : Y ⟶ Y') (h0 : Arrow.mk (η 0) = Arrow.mk a)
    (h1 : Arrow.mk (η 1) = Arrow.mk x) (h2 : Arrow.mk (η 2) = Arrow.mk y)
    (hs : [V, X, Y] = List.ofFn f) (ht : [V', X', Y'] = List.ofFn g) :
    eqToHom (congrArg tensorWord hs) ≫ tensorWordMap η =
      (a ⊗ₘ x ⊗ₘ y ⊗ₘ 𝟙 (𝟙_ C)) ≫ eqToHom (congrArg tensorWord ht) := by
  have hL : (List.ofFn fun k => Arrow.mk (η k)) =
      [] ++ [Arrow.mk a, Arrow.mk x, Arrow.mk y] := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.nil_append, ← h0, ← h1, ← h2]
    rfl
  obtain ⟨hs', ht', he⟩ := Labels.exists_tensorWordMap_split η hL
  rw [he]
  exact conj_left (congrArg tensorWord hs) (congrArg tensorWord hs') _ _

omit [MonoidalCategory C] in
/-- A square inside a composite. -/
theorem assoc_square {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ Z : C} {A : X₁ ⟶ X₂} {B : X₂ ⟶ X₃} {L : X₃ ⟶ X₄}
    {D : X₄ ⟶ X₅} {L' : X₁ ⟶ Y₁} {A' : Y₁ ⟶ X₅} (h : A ≫ B ≫ L ≫ D = L' ≫ A') (u : X₀ ⟶ X₁)
    (e : X₅ ⟶ Z) : (u ≫ A) ≫ B ≫ L ≫ D ≫ e = u ≫ L' ≫ A' ≫ e := by
  rw [Category.assoc, ← reassoc_of% h]

variable [BraidedCategory C] [RightRigidCategory C]

/-- The S-move morphism under a morphism of the first letter. -/
theorem loopWord_natural (θ : 𝟭 C ≅ 𝟭 C) {V V' X Y X' Y' : C} (a : V ⟶ V') (dX : (Xᘁ : C) ≅ X')
    (dY : (Yᘁ : C) ≅ Y') :
    (a ⊗ₘ 𝟙 X ⊗ₘ dX.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ V' ◁ X ◁ dX.inv ▷ 𝟙_ C ≫ loopWord θ V' X Y ≫
        V' ◁ Y ◁ dY.hom ▷ 𝟙_ C =
      loopWord θ V X Y ≫ (a ⊗ₘ 𝟙 Y ⊗ₘ dY.hom ⊗ₘ 𝟙 (𝟙_ C)) := by
  unfold loopWord
  show (a ⊗ₘ 𝟙 X ⊗ₘ dX.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ V' ◁ X ◁ dX.inv ▷ 𝟙_ C ≫
      V' ◁ (X ◁ (ρ_ Xᘁ).hom ≫ loopMap θ X Y ≫ Y ◁ (ρ_ Yᘁ).inv) ≫ V' ◁ Y ◁ dY.hom ▷ 𝟙_ C =
    V ◁ (X ◁ (ρ_ Xᘁ).hom ≫ loopMap θ X Y ≫ Y ◁ (ρ_ Yᘁ).inv) ≫
      (a ⊗ₘ 𝟙 Y ⊗ₘ dY.hom ⊗ₘ 𝟙 (𝟙_ C))
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, tensorHom_comp_tensorHom_assoc]
  simp

end Word

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}

namespace LabelCore

variable (core : LabelCore θ r)

attribute [local instance] indexFintype

/-- The fusion move for all labels. -/
theorem fusionExt {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (h1 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (h2 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (h3 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (h4 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i : SimpleClass C) (A B : List C)
    (hl : U.labels lS lS' = G.labels i.out (i.out)ᘁ l)
    (hS : A ++ [(i.out)ᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [(i.out)ᘁ])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    core.sphereExt Q l (core.glueSummand G l i (Labels.Ext.map (eqToHom hl :)
        ((core.unionExt U lS lS').symm
          ((core.sphereExt P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
            (core.sphereExt P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS')))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractWord A i.out B ≫
        eqToHom (congrArg tensorWord hT) := by
  rw [← LinearEquiv.eq_symm_apply, ← contractPair_eval A i.out B]
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  obtain ⟨a, b, hab⟩ := exists_eq_unionLab U (glueLab G i (SimpleClass.dual ℂ i) lab)
  let ψ : ∀ s, U.labels lS lS' s ⟶ (unionLab U a b s).out := fun s =>
    (eqToHom (congrFun hl s) ≫ Labels.Ext.glueFamily G l i _ (dualOutIso i).hom lab φ s) ≫
      eqToHom (congrArg SimpleClass.out (congrFun hab s))
  rw [glueSummand_apply, eqToHom_map,
    ← Labels.Ext.eval_congr _ hab.symm (φ := ψ) fun s => by simp [ψ],
    unionExt_symm_apply, sphereExt_symm_apply, sphereExt_symm_apply, sphereExt_symm_apply,
    LinearEquiv.eq_symm_apply]
  let η : ∀ k, lS (P.order k) ⟶ (a (P.order k)).out := fun k =>
    eqToHom (labels_inl U lS lS' (P.order k)).symm ≫ ψ (U.indexEquiv.symm (.inl (P.order k))) ≫
      eqToHom (congrArg SimpleClass.out (unionLab_inl U a b (P.order k)))
  let ξ : ∀ k, lS' (P'.order k) ⟶ (b (P'.order k)).out := fun k =>
    eqToHom (labels_inr U lS lS' (P'.order k)).symm ≫ ψ (U.indexEquiv.symm (.inr (P'.order k))) ≫
      eqToHom (congrArg SimpleClass.out (unionLab_inr U a b (P'.order k)))
  have hη : ∀ k, Arrow.mk (φ (Q.order (Fin.castAdd m k))) = Arrow.mk (η k.castSucc) := fun k => by
    simp only [η, ψ, arrow_mk_conj]
    rw [family_congr (Labels.Ext.glueFamily G l i _ (dualOutIso i).hom lab φ)
      ((U.indexEquiv.eq_symm_apply.2 (h3 k)).symm), Labels.Ext.glueFamily_keep]
    simp [Category.assoc]
  have hξ : ∀ k, Arrow.mk (φ (Q.order (Fin.natAdd n k))) = Arrow.mk (ξ k.succ) := fun k => by
    simp only [ξ, ψ, arrow_mk_conj]
    rw [family_congr (Labels.Ext.glueFamily G l i _ (dualOutIso i).hom lab φ)
      ((U.indexEquiv.eq_symm_apply.2 (h4 k)).symm), Labels.Ext.glueFamily_keep]
    simp [Category.assoc]
  have hy : Arrow.mk (η (Fin.last n)) = Arrow.mk (dualOutIso i).hom := by
    simp only [η, ψ, Labels.Ext.glueFamily_snd]
    simp [Category.assoc]
  have hx : Arrow.mk (ξ 0) = Arrow.mk (𝟙 i.out) := by
    simp only [ξ, ψ, Labels.Ext.glueFamily_fst]
    simp
    exact arrow_mk_eqToHom _
      ((labels_inr U lS lS' _).symm.trans ((congrFun hl _).trans (Labels.labels_fst G _ _ l)))
  obtain ⟨A', B', hgS, hgS', hgT, u', v', hu, hv, hnat⟩ :=
    Labels.exists_contractPair_natural η ξ (fun k => φ (Q.order k)) hη hξ (dualOutIso i).hom
      (𝟙 i.out) hy hx (ε_ i.out (i.out)ᘁ) (pairing i)
      (by rw [tensorHom_id, whiskerRight_pairing]) hS hS' hT u v
  rw [hnat, hu, hv]
  exact core.fusion P P' U G Q h1 h2 h3 h4 lab a b i _ (pairing i) A' B' hab.symm hgS hgS' hgT u' v'

/-- The S-move for all labels, between one summand and another. -/
theorem sMoveExt {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (h1 : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (h2 : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (h3 : f.IsRepresentedBy ((ta.trans tb).trans ta)) (h4 : f.weight = 0)
    (l : T.index → C) (V : C) (i j : SimpleClass C)
    (hs : [V, i.out, (i.out)ᘁ] = List.ofFn fun k =>
      G.labels i.out (i.out)ᘁ (fun c => l (f.perm c)) (P.order k))
    (ht : [V, j.out, (j.out)ᘁ] = List.ofFn fun k => G.labels j.out (j.out)ᘁ l (P.order k))
    (u : 𝟙_ C ⟶ tensorWord [V, i.out, (i.out)ᘁ]) :
    core.sphereExt P _ (core.glueExt G l (core.mapExt f l (core.glueSummand G _ i
        ((core.sphereExt P _).symm (u ≫ eqToHom (congrArg tensorWord hs))))) j) =
      (ribbonScalarDim ℂ θ j.out / r) •
        (u ≫ loopWord θ V i.out j.out ≫ eqToHom (congrArg tensorWord ht)) := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have h01 : P.order 0 ≠ P.order 1 := P.order.injective.ne (by decide)
  have h02 : P.order 0 ≠ P.order 2 := P.order.injective.ne (by decide)
  obtain ⟨k₀, hk₀⟩ : ∃ k, G.keep k = P.order 0 :=
    (Labels.keep_cases G (P.order 0)).resolve_right (not_or.2 ⟨h01.symm, h02.symm⟩)
  have hk : ∀ k, k = k₀ := fun k => G.injective_keep <| by
    obtain ⟨c, hc⟩ := P.order.surjective (G.keep k)
    have hc1 : c ≠ 1 := fun e => Labels.keep_ne_fst G k (by rw [← hc, e])
    have hc2 : c ≠ 2 := fun e => Labels.keep_ne_snd G k (by rw [← hc, e])
    obtain rfl : c = 0 := by omega
    rw [← hc, hk₀]
  have hperm : f.perm k₀ = k₀ := hk _
  have hV : l k₀ = V := by
    have h := congrArg (fun L => L.head?) ht
    simp only [List.ofFn_succ, List.head?_cons, Option.some.injEq] at h
    rw [h, ← hk₀, Labels.labels_keep]
  have ht' : ∀ q : SimpleClass C,
      [V, q.out, (q.out)ᘁ] = List.ofFn fun k => G.labels q.out (q.out)ᘁ l (P.order k) := fun q => by
    simp only [List.ofFn_succ, List.ofFn_zero, ← hV]
    refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩
    · rw [← hk₀, Labels.labels_keep]
    · exact (Labels.labels_fst G _ _ l).symm
    · exact (Labels.labels_snd G _ _ l).symm
  suffices key : core.mapExt f l (core.glueSummand G _ i
      ((core.sphereExt P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
      ∑ q : SimpleClass C, core.glueSummand G l q ((core.sphereExt P _).symm
        ((ribbonScalarDim ℂ θ q.out / r) •
          (u ≫ loopWord θ V i.out q.out ≫ eqToHom (congrArg tensorWord (ht' q))))) by
    classical
    rw [key, map_sum]
    refine (congrArg (core.sphereExt P _)
      (map_sum (DirectSum.component ℂ (SimpleClass C)
        (fun q => core.ExtSpace S (G.labels q.out (q.out)ᘁ l)) j) _ Finset.univ)).trans ?_
    rw [Finset.sum_eq_single j]
    rotate_left
    · exact fun q _ hq => core.glueExt_glueSummand_ne G l hq _
    · simp
    show core.sphereExt P _ (core.glueExt G l (core.glueSummand G l j _) j) = _
    rw [glueExt_glueSummand_self, LinearEquiv.apply_symm_apply]
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  let a : V ⟶ (lab k₀).out := eqToHom hV.symm ≫ φ k₀
  let W : ∀ (q : SimpleClass C) (L : T.index → C) (la : T.index → SimpleClass C)
      (ψ : ∀ k, L k ⟶ (la k).out), tensorWord (List.ofFn fun k => G.labels q.out (q.out)ᘁ L
        (P.order k)) ⟶ tensorWord (List.ofFn fun k =>
          (glueLab G q (SimpleClass.dual ℂ q) la (P.order k)).out) := fun q L la ψ =>
    tensorWordMap fun k => Labels.Ext.glueFamily G L q _ (dualOutIso q).hom la ψ (P.order k)
  have hlist : ∀ (q : SimpleClass C) (la : T.index → SimpleClass C), la k₀ = lab k₀ →
      [(lab k₀).out, q.out, (SimpleClass.dual ℂ q).out] = List.ofFn fun k =>
        (glueLab G q (SimpleClass.dual ℂ q) la (P.order k)).out := fun q la hla => by
    simp only [List.ofFn_succ, List.ofFn_zero, ← hla]
    refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩
    · rw [← hk₀, Labels.glueLab_keep]
    · exact congrArg SimpleClass.out (Labels.glueLab_fst G _ _ la).symm
    · exact congrArg SimpleClass.out (Labels.glueLab_snd G _ _ la).symm
  have hW : ∀ (q : SimpleClass C) (L : T.index → C) (la : T.index → SimpleClass C)
      (ψ : ∀ k, L k ⟶ (la k).out) (hla : la k₀ = lab k₀),
      Arrow.mk (ψ k₀) = Arrow.mk a →
      ∀ h : [V, q.out, (q.out)ᘁ] = List.ofFn fun k => G.labels q.out (q.out)ᘁ L (P.order k),
      eqToHom (congrArg tensorWord h) ≫ W q L la ψ =
        (a ⊗ₘ 𝟙 q.out ⊗ₘ (dualOutIso q).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫
          eqToHom (congrArg tensorWord (hlist q la hla)) := by
    intro q L la ψ hla hψ h
    refine tensorWordMap_three _ a (𝟙 _) _ ?_ ?_ ?_ h (hlist q la hla)
    · rw [family_congr (Labels.Ext.glueFamily G L q _ (dualOutIso q).hom la ψ) hk₀.symm,
        Labels.Ext.glueFamily_keep, ← hψ]
      simp [Category.assoc]
    · rw [Labels.Ext.glueFamily_fst, eqToHom_trans]
      exact arrow_mk_eqToHom _ (Labels.labels_fst G _ _ L)
    · rw [Labels.Ext.glueFamily_snd, arrow_mk_conj]
  have hla : lab (f.perm k₀) = lab k₀ := congrArg lab hperm
  rw [mapExt_apply, glueSummand_apply, sphereExt_symm_apply, Category.assoc,
    hW i _ (fun c => lab (f.perm c)) (fun c => φ (f.perm c)) hla
      ((congrArg (fun k => Arrow.mk (φ k)) hperm).trans (arrow_mk_left _ _).symm) hs]
  refine (congrArg (fun w => core.map f lab (core.glue G _ i _ (pairing i)
    ((core.sphereIso P _).symm w))) (Category.assoc u _ _).symm).trans ?_
  refine (core.sMove P G ta tb h1 h2 f h3 h4 (SimpleClass.dual ℂ) dualOutIso lab (lab k₀) i
    (hlist i _ hla) (fun q => hlist q lab rfl) _).trans ?_
  simp only [Finset.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [glueSummand_apply, sphereExt_symm_apply, Linear.smul_comp]
  refine congrArg (fun w => core.glue G lab q _ (pairing q) ((core.sphereIso P _).symm
    ((ribbonScalarDim ℂ θ q.out / r) • w))) ?_
  rw [Category.assoc, Category.assoc, hW q l lab φ rfl ?_ (ht' q)]
  · exact assoc_square (loopWord_natural θ a (dualOutIso i) (dualOutIso q)) u _
  · exact (arrow_mk_left _ _).symm

end LabelCore

end BordismPresentation.ModularFunctor

end
