import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Rotation

/-!
# Blocks carried along isomorphisms of the ends

A map of half-edges that respects opposites, with isomorphisms of their objects under which the
turns correspond, carries blocks to blocks and contractions to contractions: the scalar stays.
This covers renaming, reversal of edges and isomorphic colours.

## Main definitions

* `Canon.StringNet.EndsIso`: such a map with its isomorphisms;
* `Canon.StringNet.Block.transport`: the block carried along it.

## Main results

* `Canon.StringNet.Block.Evaluates.transport`: carrying keeps values.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {β : Type w'}
  {f : α → C} {f' : β → C} (g : α → β)

/-- Isomorphisms of the factors along a map of their names give one of the products. -/
def tensorListTransportIso (θ : ∀ a, f a ≅ f' (g a)) :
    ∀ l, tensorList f l ≅ tensorList f' (l.map g)
  | [] => Iso.refl _
  | a :: l => tensorIso (θ a) (tensorListTransportIso θ l)

/-- The isomorphisms of products commute with rebracketing. -/
theorem tensorListTransportIso_append (θ : ∀ a, f a ≅ f' (g a)) :
    ∀ l m, (tensorListTransportIso g θ (l ++ m)).hom ≫
        eqToHom (congrArg (tensorList f') List.map_append) ≫
          (tensorListAppendIso f' (l.map g) (m.map g)).hom =
      (tensorListAppendIso f l m).hom ≫
        ((tensorListTransportIso g θ l).hom ⊗ₘ (tensorListTransportIso g θ m).hom)
  | [], m => by
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    exact (leftUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (id_tensorHom (𝟙_ C) _).symm)
  | a :: l, m => by
    have key : ∀ {A B B' : C} (e : B = B') (h : A ⊗ B = A ⊗ B'),
        eqToHom h = 𝟙 A ⊗ₘ eqToHom e := by
      rintro A B _ rfl h; simp
    refine Eq.trans ?_ (associator_inv_square
      (p := (tensorListTransportIso g θ (l ++ m)).hom ≫ eqToHom (congrArg (tensorList f')
        List.map_append))
      (h := (Category.assoc _ _ _).trans (tensorListTransportIso_append θ l m)))
    erw [key (congrArg (tensorList f') (List.map_append (f := g) (l₁ := l) (l₂ := m)))]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (· ⊗ₘ _) (Category.comp_id _))))

/-- Lists with the same factors have the same product. -/
theorem tensorList_congr {α : Type w} {β : Type w'} {f : α → C} {f' : β → C} :
    ∀ {l : List α} {l' : List β}, l.map f = l'.map f' → tensorList f l = tensorList f' l'
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, h =>
    congrArg₂ (· ⊗ ·) (List.cons.inj h).1 (tensorList_congr (List.cons.inj h).2)

namespace StringNet

variable [RightRigidCategory C] [PivotalCategory C] {κ : Type w} {κ' : Type w'}

/-- A map of half-edges respecting opposites, with isomorphisms of their objects under which the
turns correspond. -/
structure EndsIso (F : κ → C) (F' : κ' → C) where
  /-- The half-edge for which one stands. -/
  map : TangleEnd κ → TangleEnd κ'
  map_flip : ∀ a, map a.flip = (map a).flip
  /-- The isomorphism of the objects. -/
  iso : ∀ a, endObject F a ≅ endObject F' (map a)
  cap : ∀ a, (tensorListTransportIso map iso [a, a.flip]).hom ≫
    eqToHom (congrArg (endsObject F')
      (by simp [map_flip] : [a, a.flip].map map = [map a, (map a).flip])) ≫
      capEnd F' (map a) = capEnd F a

namespace EndsIso

variable {F : κ → C} {F' : κ' → C} (e : EndsIso F F')

/-- The morphism between the objects of a word and of its image. -/
def hom (l : List (TangleEnd κ)) {l' : List (TangleEnd κ')} (h : l.map e.map = l') :
    endsObject F l ⟶ endsObject F' l' :=
  (tensorListTransportIso e.map e.iso l).hom ≫ eqToHom (congrArg (endsObject F') h)

/-- The morphism of the empty word. -/
theorem hom_nil : e.hom [] (l' := []) rfl = 𝟙 (𝟙_ C) := by
  simp [hom, tensorListTransportIso]
  exact Category.id_comp _

/-- The turn of a pair and of its image. -/
theorem hom_cap (a : TangleEnd κ)
    (h : [a, a.flip].map e.map = [e.map a, (e.map a).flip]) :
    e.hom [a, a.flip] h ≫ capEnd F' (e.map a) = capEnd F a :=
  (Category.assoc _ _ _).trans (e.cap a)

/-- The morphism of a concatenation. -/
theorem hom_append {l m : List (TangleEnd κ)} {l' m' : List (TangleEnd κ')}
    (hl : l.map e.map = l') (hm : m.map e.map = m') (h : (l ++ m).map e.map = l' ++ m') :
    e.hom (l ++ m) h ≫ (tensorListAppendIso (endObject F') l' m').hom =
      (tensorListAppendIso (endObject F) l m).hom ≫ (e.hom l hl ⊗ₘ e.hom m hm) := by
  subst hl hm
  simp only [hom, eqToHom_refl, Category.comp_id]
  exact (Category.assoc _ _ _).trans (tensorListTransportIso_append e.map e.iso l m)

/-- Padded morphisms that correspond still correspond. -/
theorem padEnds_natural {l r s t : List (TangleEnd κ)} {l' r' s' t' : List (TangleEnd κ')}
    (hl : l.map e.map = l') (hr : r.map e.map = r') (hs : s.map e.map = s')
    (ht : t.map e.map = t') {f : endsObject F s ⟶ endsObject F t}
    {f' : endsObject F' s' ⟶ endsObject F' t'} (h : f ≫ e.hom t ht = e.hom s hs ≫ f')
    (hsr : (l ++ (s ++ r)).map e.map = l' ++ (s' ++ r'))
    (htr : (l ++ (t ++ r)).map e.map = l' ++ (t' ++ r')) :
    padEnds F l r f ≫ e.hom _ htr = e.hom _ hsr ≫ padEnds F' l' r' f' :=
  conjugate_whiskerLeft (e.hom_append hl (by simp [hs, hr]) hsr)
    (e.hom_append hl (by simp [ht, hr]) htr)
    (conjugate_whiskerRight (e.hom_append hs hr (by simp [hs, hr]))
      (e.hom_append ht hr (by simp [ht, hr])) h)

/-- Bending through corresponding vectors. -/
theorem bend_natural (a : TangleEnd κ) {w : List (TangleEnd κ)} {w' : List (TangleEnd κ')}
    (hw : w.map e.map = w') (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w))
    (h : (a.flip :: w).map e.map = (e.map a).flip :: w') :
    Block.bend a w ψ ≫ e.hom w hw =
      e.hom [a] (l' := [e.map a]) rfl ≫ Block.bend (e.map a) w' (ψ ≫ e.hom _ h) := by
  have h₁ := e.padEnds_natural (l := [a]) (r := []) (s := []) (t := a.flip :: w)
    (l' := [e.map a]) (r' := []) (s' := []) rfl rfl rfl h (f := ψ) (f' := ψ ≫ e.hom _ h)
    (by erw [e.hom_nil]; exact (Category.id_comp _).symm) rfl (by simp [e.map_flip, hw])
  have h₂ := e.padEnds_natural (l := []) (r := w) (s := [a, a.flip]) (t := [])
    (l' := []) (s' := [e.map a, (e.map a).flip]) (t' := []) rfl hw (by simp [e.map_flip]) rfl
    (f := capEnd F a) (f' := capEnd F' (e.map a))
    (by erw [e.hom_nil, Category.comp_id]; exact (e.hom_cap a _).symm)
    (by simp [e.map_flip, hw]) (by simp [hw])
  have cast : ∀ {m n : List (TangleEnd κ)} {m' n' : List (TangleEnd κ')} (hmn : m = n)
      (hmn' : m' = n') (hm : m.map e.map = m') (hn : n.map e.map = n'),
      eqToHom (congrArg (endsObject F) hmn) ≫ e.hom n hn =
        e.hom m hm ≫ eqToHom (congrArg (endsObject F') hmn') := by
    rintro m _ m' _ rfl rfl hm hn
    simp
  simp only [Block.bend, Category.assoc]
  erw [h₂, reassoc_of% cast (m := [a] ++ (a.flip :: w ++ []))
    (n := [] ++ ([a, a.flip] ++ w)) (m' := [e.map a] ++ ((e.map a).flip :: w' ++ []))
    (n' := [] ++ ([e.map a, (e.map a).flip] ++ w')) (by simp) (by simp)
    (by simp [e.map_flip, hw]) (by simp [e.map_flip, hw]), reassoc_of% h₁]
  rfl

end EndsIso

namespace EndsIso

variable {F : κ → C} {F' : κ' → C}

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The turns correspond when the pairs of objects do. -/
private theorem cap_pair {A A' B B' : C} {α : A ⟶ A'} {β : B ⟶ B'} {c : A ⊗ B ⟶ 𝟙_ C}
    {c' : A' ⊗ B' ⟶ 𝟙_ C} (h : (α ⊗ₘ β) ≫ c' = c) :
    (α ⊗ₘ β ⊗ₘ 𝟙 (𝟙_ C)) ≫ A' ◁ (ρ_ B').hom ≫ c' = A ◁ (ρ_ B).hom ≫ c :=
  (cap_square h).symm.trans (Category.comp_id _)

/-- The pivotal evaluation is natural in isomorphisms. -/
private theorem pivotalEvaluation_natural {X Y : C} (e : X ≅ Y) :
    (e.hom ⊗ₘ (rightDualMapIso e.symm).hom) ≫ pivotalEvaluation Y = pivotalEvaluation X := by
  simp only [pivotalEvaluation, ← tensorHom_id]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, PivotalCategory.pivotalIso_naturality,
    ← rightDualMapIso_evaluation (rightDualMapIso e.symm), tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
  rfl

/-- The pivotal evaluation of a dual. -/
private theorem pivotalEvaluation_rightDual (Z : C) :
    pivotalEvaluation Zᘁ = Zᘁ ◁ (PivotalCategory.pivotalIso Z).inv ≫ ε_ Z Zᘁ := by
  rw [pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation]

/-- The isomorphism of the objects of a half of an edge from that of the edge. -/
def halfIso (p : κ) (q : κ') : ∀ (f b : Bool), (F p ≅ endObject F' (q, !f)) →
    (endObject F (p, b) ≅ endObject F' (q, b ^^ f))
  | false, true, θ => θ
  | false, false, θ => rightDualMapIso θ.symm
  | true, true, θ => θ
  | true, false, θ => rightDualMapIso θ.symm ≪≫ (PivotalCategory.pivotalIso (F' q)).symm

/-- The turns of a renamed or reversed edge correspond. -/
private theorem cap_halfIso (p : κ) (q : κ') : ∀ (f b : Bool)
    (t : F p ≅ endObject F' (q, !f))
    (h : endsObject F' [(q, b ^^ f), (q, (!b) ^^ f)] =
      endsObject F' [(q, b ^^ f), TangleEnd.flip (q, b ^^ f)]),
    ((halfIso p q f b t).hom ⊗ₘ (halfIso p q f (!b) t).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ eqToHom h ≫
      capEnd F' (q, b ^^ f) = capEnd F (p, b)
  | false, false, t, _ => (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (cap_pair (rightDualMapIso_evaluation t))
  | false, true, t, _ => (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (cap_pair (pivotalEvaluation_natural t))
  | true, false, t, _ => (congrArg (_ ≫ ·) (Category.id_comp _)).trans (cap_pair (by
      rw [pivotalEvaluation]
      simp only [halfIso, ← tensorHom_id]
      erw [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.comp_id]
      exact rightDualMapIso_evaluation t))
  | true, true, t, _ => (congrArg (_ ≫ ·) (Category.id_comp _)).trans (cap_pair (by
      refine Eq.trans ?_ (pivotalEvaluation_natural t)
      simp only [halfIso]
      erw [pivotalEvaluation_rightDual]
      rw [← id_tensorHom]
      erw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
      rfl))

/-- Edges renamed, some of them reversed, with isomorphisms of their objects. -/
def ofEdges (g : κ → κ') (reversed : κ → Bool)
    (θ : ∀ p, F p ≅ endObject F' (g p, !reversed p)) : EndsIso F F' where
  map a := (g a.1, a.2 ^^ reversed a.1)
  map_flip a := by simp [TangleEnd.flip]
  iso a := halfIso a.1 (g a.1) (reversed a.1) a.2 (θ a.1)
  cap a := cap_halfIso a.1 (g a.1) (reversed a.1) a.2 (θ a.1) _

end EndsIso

namespace Block

variable {F : κ → C} {F' : κ' → C} (e : EndsIso F F')

/-- A block carried along isomorphisms of the ends. -/
def transport (B : Block F) : Block F' :=
  ⟨B.word.map e.map, B.vector ≫ e.hom B.word rfl⟩

/-- A carried block with a given image of its word. -/
theorem transport_mk {w : List (TangleEnd κ)} {w' : List (TangleEnd κ')}
    (h : w.map e.map = w') (φ : 𝟙_ C ⟶ endsObject F w) :
    transport e ⟨w, φ⟩ = ⟨w', φ ≫ e.hom w h⟩ := by
  subst h; rfl

/-- Carrying respects rotation. -/
theorem IsRotation.transport {B B' : Block F} (h : IsRotation B B') :
    IsRotation (B.transport e) (B'.transport e) := by
  obtain ⟨l, m, φ⟩ := h
  rw [transport_mk e (List.map_append (f := e.map)) φ,
    transport_mk e (List.map_append (f := e.map))]
  suffices rotateBlock (endObject F) l m φ ≫ e.hom (m ++ l) (List.map_append (f := e.map)) =
      rotateBlock (endObject F') (l.map e.map) (m.map e.map)
        (φ ≫ e.hom (l ++ m) (List.map_append (f := e.map))) by
    erw [this]; exact .rotate _ _ _
  have hcast : (tensorListAppendIso (endObject F) m l).inv ≫
      e.hom (m ++ l) (List.map_append (f := e.map)) =
      (e.hom m rfl ⊗ₘ e.hom l rfl) ≫
        (tensorListAppendIso (endObject F') (m.map e.map) (l.map e.map)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e.hom_append rfl rfl _
  simp only [rotateBlock, Category.assoc]
  erw [hcast, e.hom_append rfl rfl]
  have key : ∀ {V V' W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (p : V ⟶ V') (q : W ⟶ W'),
      rotateHom (f ≫ (p ⊗ₘ q)) = rotateHom f ≫ (q ⊗ₘ p) := fun f p q => by
    rw [tensorHom_def, ← Category.assoc, rotateHom_comp_whiskerLeft, rotateHom_comp_whiskerRight,
      Category.assoc, tensorHom_def']
  rw [← Category.assoc φ, key, Category.assoc]

/-- Carrying respects similarity. -/
theorem Similar.transport {S T : List (Block F)} (h : Similar S T) :
    Similar (S.map (Block.transport e)) (T.map (Block.transport e)) := by
  obtain ⟨U, hU, hp⟩ := h
  refine ⟨U.map (Block.transport e), ?_, hp.map _⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hU.imp fun _ _ => IsRotation.transport e

/-- Carrying respects contractions. -/
theorem Step.transport {S T : List (Block F)} (h : Step S T) :
    Step (S.map (Block.transport e)) (T.map (Block.transport e)) := by
  cases h with
  | close u a φ S =>
    have hw : (u ++ ([a, a.flip] ++ [])).map e.map =
        u.map e.map ++ ([e.map a, (e.map a).flip] ++ []) := by simp [e.map_flip]
    have hv : (u ++ ([] ++ [])).map e.map = u.map e.map ++ ([] ++ []) := by simp
    have hs : [a, a.flip].map e.map = [e.map a, (e.map a).flip] := by simp [e.map_flip]
    have hnat := e.padEnds_natural (l' := u.map e.map) (r' := []) (t := []) (t' := [])
      rfl rfl hs rfl (f := capEnd F a) (f' := capEnd F' (e.map a))
      (by erw [e.hom_nil, Category.comp_id]; exact (e.hom_cap a hs).symm) hw hv
    have hv' : (φ ≫ padEnds F u [] (t := []) (capEnd F a)) ≫ e.hom _ hv = (φ ≫ e.hom _ hw) ≫
        padEnds F' (u.map e.map) [] (t := []) (capEnd F' (e.map a)) :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hnat).trans (Category.assoc _ _ _).symm)
    simp only [List.map_cons, apply]
    rw [transport_mk e hw, transport_mk e hv]
    erw [hv']
    exact Step.close (F := F') _ _ _ _
  | join u a w φ ψ S =>
    have hw : (u ++ ([a] ++ [])).map e.map = u.map e.map ++ ([e.map a] ++ []) := by simp
    have hψ : (a.flip :: w).map e.map = (e.map a).flip :: w.map e.map := by simp [e.map_flip]
    have hv : (u ++ (w ++ [])).map e.map = u.map e.map ++ (w.map e.map ++ []) := by simp
    have hnat := e.padEnds_natural (l' := u.map e.map) (r' := []) (s' := [e.map a])
      rfl rfl rfl rfl (e.bend_natural a rfl ψ hψ) hw hv
    have hv' : (φ ≫ padEnds F u [] (bend a w ψ)) ≫ e.hom _ hv = (φ ≫ e.hom _ hw) ≫
        padEnds F' (u.map e.map) [] (bend (e.map a) (w.map e.map) (ψ ≫ e.hom _ hψ)) :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hnat).trans (Category.assoc _ _ _).symm)
    simp only [List.map_cons, apply]
    rw [transport_mk e hw, transport_mk e hψ, transport_mk e hv]
    erw [hv']
    exact Step.join (F := F') _ _ _ _ _ _

/-- Carrying keeps values. -/
theorem Evaluates.transport {S : List (Block F)} {z : End (𝟙_ C)} (h : Evaluates S z) :
    Evaluates (S.map (Block.transport e)) z := by
  induction h with
  | scalar zs =>
    have : (zs.map fun z => (⟨[], z⟩ : Block F)).map (Block.transport e) =
        zs.map fun z => ⟨[], z⟩ := by
      induction zs with
      | nil => rfl
      | cons z zs ih =>
        exact congrArg₂ List.cons
          (ext' rfl (heq_of_eq ((congrArg (z ≫ ·) e.hom_nil).trans (Category.comp_id z)))) ih
    erw [this]
    exact .scalar zs
  | step hs _ ih => exact .step (hs.transport e) ih
  | similar hs _ ih => exact .similar (hs.transport e) ih

end Block

end StringNet

end Canon
