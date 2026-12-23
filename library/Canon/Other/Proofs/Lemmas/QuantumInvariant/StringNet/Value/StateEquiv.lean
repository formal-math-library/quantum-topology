import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.BlockLinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Relabel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Transport

/-!
# States of a word and of a rotation of its image

Isomorphisms of the ends followed by a rotation identify the states of a word with those of any
rotation of its image. The identification depends on the objects of the ends alone.

## Main definitions

* `Canon.StringNet.EndsIso.stateEquiv`: the identification.

## Main results

* `Canon.StringNet.EndsIso.stateEquiv_heq`: it depends on the objects alone.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w' w₁ w₂ t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Rebracketing depends on the factors alone. -/
theorem tensorListAppendIso_heq {α : Type w} {β : Type w'} {f : α → C} {f' : β → C}
    {l m : List α} {l' m' : List β} (hl : l.map f = l'.map f') (hm : m.map f = m'.map f') :
    HEq (tensorListAppendIso f l m).hom (tensorListAppendIso f' l' m').hom ∧
      HEq (tensorListAppendIso f l m).inv (tensorListAppendIso f' l' m').inv := by
  have key : ∀ {L L' M M' : List C}, L = L' → M = M' →
      HEq (tensorListAppendIso id L M).hom (tensorListAppendIso id L' M').hom ∧
      HEq (tensorListAppendIso id L M).inv (tensorListAppendIso id L' M').inv := by
    rintro _ _ _ _ rfl rfl; exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨h₁, h₂⟩ := key hl hm
  exact ⟨(tensorListAppendIso_relabel (f' := id) (fun _ => rfl) l m).symm.trans
      (h₁.trans (tensorListAppendIso_relabel (f' := id) (fun _ => rfl) l' m')),
    (tensorListAppendIso_inv_relabel (f' := id) (fun _ => rfl) l m).symm.trans
      (h₂.trans (tensorListAppendIso_inv_relabel (f' := id) (fun _ => rfl) l' m'))⟩

variable [RightRigidCategory C] [PivotalCategory C]

/-- Rotation depends on the factors alone. -/
theorem rotateBlock_heq {α : Type w} {β : Type w'} {f : α → C} {f' : β → C}
    {l m : List α} {l' m' : List β} (hl : l.map f = l'.map f') (hm : m.map f = m'.map f')
    {φ : 𝟙_ C ⟶ tensorList f (l ++ m)} {φ' : 𝟙_ C ⟶ tensorList f' (l' ++ m')} (h : HEq φ φ') :
    HEq (rotateBlock f l m φ) (rotateBlock f' l' m' φ') := by
  have hlm : tensorList f (l ++ m) = tensorList f' (l' ++ m') :=
    tensorList_congr (by simp [hl, hm])
  have hml : tensorList f (m ++ l) = tensorList f' (m' ++ l') :=
    tensorList_congr (by simp [hl, hm])
  have rot {V W V' W' : C} (hV : V = V') (hW : W = W') {x : 𝟙_ C ⟶ V ⊗ W}
      {x' : 𝟙_ C ⟶ V' ⊗ W'} (e : HEq x x') : HEq (rotateHom x) (rotateHom x') := by
    subst hV; subst hW; rw [eq_of_heq e]
  have hl' : tensorList f l = tensorList f' l' := tensorList_congr hl
  have hm' : tensorList f m = tensorList f' m' := tensorList_congr hm
  exact heq_comp rfl (congrArg₂ _ hm' hl') hml
    (rot hl' hm' (heq_comp rfl hlm (congrArg₂ _ hl' hm') h (tensorListAppendIso_heq hl hm).1))
    (tensorListAppendIso_heq hm hl).2

namespace StringNet

variable {κ : Type w} {κ' : Type w'} {F : κ → C} {F' : κ' → C} (e : EndsIso F F')

namespace EndsIso

/-- Isomorphisms of words depend on the objects and the isomorphisms of their ends alone. -/
theorem hom_heq {μ : Type w₁} {μ' : Type w₂} {G : μ → C} {G' : μ' → C} (e₁ : EndsIso G G')
    {α : Type t} (x : α → TangleEnd κ) (y : α → TangleEnd μ) : ∀ (L : List α),
    (∀ p ∈ L, endObject F (x p) = endObject G (y p)) →
    (∀ p ∈ L, endObject F' (e.map (x p)) = endObject G' (e₁.map (y p))) →
    (∀ p ∈ L, HEq (e.iso (x p)).hom (e₁.iso (y p)).hom) →
    ∀ {l' : List (TangleEnd κ')} {m' : List (TangleEnd μ')} (hl : (L.map x).map e.map = l')
      (hm : (L.map y).map e₁.map = m'), HEq (e.hom (L.map x) hl) (e₁.hom (L.map y) hm) := by
  intro L hs ht hθ l' m' hl hm
  subst hl hm
  simp only [hom, eqToHom_refl, Category.comp_id]
  induction L with
  | nil => exact HEq.rfl
  | cons p L ih =>
    have key : ∀ {A A' B B' P P' Q Q' : C} (_ : A = A') (_ : B = B') (_ : P = P') (_ : Q = Q')
        {a : A ⟶ B} {a' : A' ⟶ B'} {b : P ⟶ Q} {b' : P' ⟶ Q'}, HEq a a' → HEq b b' →
        HEq (a ⊗ₘ b) (a' ⊗ₘ b') := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _ _ _ ha hb
      rw [eq_of_heq ha, eq_of_heq hb]
    refine key (hs p List.mem_cons_self) (ht p List.mem_cons_self) (tensorList_congr ?_)
      (tensorList_congr ?_) (hθ p List.mem_cons_self)
      (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
        (fun q hq => ht q (List.mem_cons_of_mem _ hq))
        fun q hq => hθ q (List.mem_cons_of_mem _ hq))
    · simp only [List.map_map]
      exact List.map_congr_left fun q hq => hs q (List.mem_cons_of_mem _ hq)
    · simp only [List.map_map]
      exact List.map_congr_left fun q hq => ht q (List.mem_cons_of_mem _ hq)

/-- The isomorphism of a half of an edge depends on the objects and that of the edge alone. -/
theorem halfIso_heq {μ : Type w₁} {μ' : Type w₂} {G : μ → C} {G' : μ' → C} {p : κ} {p₁ : μ}
    {q : κ'} {q₁ : μ'} (hp : F p = G p₁) (hq : F' q = G' q₁) {f f₁ : Bool}
    (hf : f = f₁) (b : Bool) {θ : F p ≅ endObject F' (q, !f)}
    {θ₁ : G p₁ ≅ endObject G' (q₁, !f₁)} (h : HEq θ.hom θ₁.hom) :
    HEq (halfIso p q f b θ).hom (halfIso p₁ q₁ f₁ b θ₁).hom := by
  subst hf
  have dual : ∀ {X X₁ Y Y₁ : C} (_ : X = X₁) (_ : Y = Y₁) (i : X ≅ Y) (i₁ : X₁ ≅ Y₁),
      HEq i.hom i₁.hom → HEq (rightDualMapIso i.symm).hom (rightDualMapIso i₁.symm).hom := by
    rintro _ _ _ _ rfl rfl i i₁ hi
    rw [Iso.ext (eq_of_heq hi)]
  have piv : ∀ {X X₁ : C}, X = X₁ →
      HEq (PivotalCategory.pivotalIso X).inv (PivotalCategory.pivotalIso X₁).inv := by
    rintro _ _ rfl; rfl
  cases f <;> cases b
  · exact dual hp hq θ θ₁ h
  · exact h
  · exact heq_comp (congrArg (fun Z : C => (Zᘁ : C)) hp) (congrArg (fun Z : C => ((Zᘁ)ᘁ : C)) hq) hq
      (dual hp (congrArg (fun Z : C => (Zᘁ : C)) hq) θ θ₁ h) (piv hq)
  · exact h

variable [Preadditive C] (k : Type t) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The states of a word as those of a rotation of its image. -/
def stateEquiv (w : List (TangleEnd κ)) {l m w' : List (TangleEnd κ')}
    (hw : w.map e.map = l ++ m) (hw' : m ++ l = w') :
    (𝟙_ C ⟶ endsObject F w) ≃ₗ[k] (𝟙_ C ⟶ endsObject F' w') where
  toFun χ := rotateBlock (endObject F') l m (χ ≫ e.hom w hw) ≫
    eqToHom (congrArg (endsObject F') hw')
  map_add' χ χ' := by
    subst hw'
    have := Block.rotateBlock_linear_comb (k := k) l m 1 1 (χ ≫ e.hom w hw) (χ' ≫ e.hom w hw)
    simp only [one_smul] at this
    simp only [Preadditive.add_comp, eqToHom_refl, Category.comp_id]
    exact this
  map_smul' a χ := by
    subst hw'
    have := Block.rotateBlock_linear_comb (k := k) l m a 0 (χ ≫ e.hom w hw) (χ ≫ e.hom w hw)
    simp only [zero_smul, add_zero] at this
    simp only [Linear.smul_comp, eqToHom_refl, Category.comp_id, RingHom.id_apply]
    exact this
  invFun χ := rotateBlock (endObject F') m l (χ ≫ eqToHom (congrArg (endsObject F') hw'.symm)) ≫
    eqToHom (congrArg (endsObject F') hw.symm) ≫ (tensorListTransportIso e.map e.iso w).inv
  left_inv χ := by
    subst hw'
    simp [rotateBlock_rotateBlock, hom]
  right_inv χ := by
    subst hw'
    simp [rotateBlock_rotateBlock, hom]

/-- The state is that of the carried block, rotated. -/
theorem isRotation_stateEquiv (w : List (TangleEnd κ)) {l m w' : List (TangleEnd κ')}
    (hw : w.map e.map = l ++ m) (hw' : m ++ l = w') (χ : 𝟙_ C ⟶ endsObject F w) :
    Block.IsRotation (Block.transport e ⟨w, χ⟩) ⟨w', e.stateEquiv k w hw hw' χ⟩ := by
  subst hw'
  rw [Block.transport_mk e hw]
  have : e.stateEquiv k w hw rfl χ = rotateBlock (endObject F') l m (χ ≫ e.hom w hw) := by
    simp [stateEquiv]
  rw [this]
  exact .rotate _ _ _

/-- The identification depends on the objects and the isomorphisms of the ends alone. -/
theorem stateEquiv_heq {μ : Type w₁} {μ' : Type w₂} {G : μ → C} {G' : μ' → C}
    (e₁ : EndsIso G G') {α : Type*} (x : α → TangleEnd κ) (y : α → TangleEnd μ)
    (A B : List α) (hs : ∀ p ∈ A ++ B, endObject F (x p) = endObject G (y p))
    (ht : ∀ p ∈ A ++ B, endObject F' (e.map (x p)) = endObject G' (e₁.map (y p)))
    (hθ : ∀ p ∈ A ++ B, HEq (e.iso (x p)).hom (e₁.iso (y p)).hom)
    {w : List (TangleEnd κ)} {v : List (TangleEnd μ)}
    {w' : List (TangleEnd κ')} {v' : List (TangleEnd μ')}
    (hxw : (A ++ B).map x = w) (hyv : (A ++ B).map y = v)
    (hw : w.map e.map = (A.map x).map e.map ++ (B.map x).map e.map)
    (hw' : (B.map x).map e.map ++ (A.map x).map e.map = w')
    (hv : v.map e₁.map = (A.map y).map e₁.map ++ (B.map y).map e₁.map)
    (hv' : (B.map y).map e₁.map ++ (A.map y).map e₁.map = v')
    {χ : 𝟙_ C ⟶ endsObject F w} {χ' : 𝟙_ C ⟶ endsObject G v} (h : HEq χ χ') :
    HEq (e.stateEquiv k w hw hw' χ) (e₁.stateEquiv k v hv hv' χ') := by
  subst hxw hyv hw' hv'
  have hA : ((A.map x).map e.map).map (endObject F') =
      ((A.map y).map e₁.map).map (endObject G') := by
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => ht q (List.mem_append_left _ hq)
  have hB : ((B.map x).map e.map).map (endObject F') =
      ((B.map y).map e₁.map).map (endObject G') := by
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => ht q (List.mem_append_right _ hq)
  have ho : endsObject F ((A ++ B).map x) = endsObject G ((A ++ B).map y) :=
    tensorList_congr (by simp only [List.map_map]; exact List.map_congr_left hs)
  simp only [stateEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, eqToHom_refl,
    Category.comp_id]
  refine rotateBlock_heq hA hB (heq_comp rfl ho (tensorList_congr ?_) h
    (e.hom_heq e₁ x y _ hs ht hθ _ _))
  rw [List.map_append, List.map_append, hA, hB]

end EndsIso

end StringNet

end Canon
