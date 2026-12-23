import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.QuantumInvariant.StringNet.SlicedNet
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Slicing moves and the value of a sliced picture

Two events beside one another may exchange their heights, a zigzag may be straightened, and the
value is linear in the colour of a vertex, which is the value of the picture of that vertex alone.
Each move is stated for the morphisms of two slices and
for pictures with the two slices at the bottom; below them the same slices may follow, since the
value of a picture is computed from the value of the picture above its last slice.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pivotal zigzag on the left: a turn born to the right of a strand and closed with it by
the pivotal evaluation is a straight strand. -/
theorem pivotalCoevaluation_pivotalEvaluation [PivotalCategory C] (W : C) :
    (ρ_ W).inv ≫ W ◁ pivotalCoevaluation W ≫ (α_ W Wᘁ W).inv ≫ pivotalEvaluation W ▷ W ≫
      (λ_ W).hom = 𝟙 W := by
  set p := PivotalCategory.pivotalIso W
  calc
    _ = 𝟙 _ ⊗≫ W ◁ η_ Wᘁ (Wᘁ)ᘁ ⊗≫ (p.hom ▷ ((Wᘁ : C) ⊗ (Wᘁ)ᘁ) ≫
          ((Wᘁ)ᘁ : C) ◁ (Wᘁ ◁ p.inv)) ⊗≫ ε_ Wᘁ (Wᘁ)ᘁ ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      simp only [pivotalCoevaluation, pivotalEvaluation, p]
      monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ η_ Wᘁ (Wᘁ)ᘁ ≫ p.hom ▷ ((Wᘁ : C) ⊗ (Wᘁ)ᘁ)) ⊗≫
          (((Wᘁ)ᘁ ⊗ Wᘁ : C) ◁ p.inv ≫ ε_ Wᘁ (Wᘁ)ᘁ ▷ W) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ p.hom ⊗≫ (((Wᘁ)ᘁ : C) ◁ η_ Wᘁ (Wᘁ)ᘁ ⊗≫ ε_ Wᘁ (Wᘁ)ᘁ ▷ ((Wᘁ)ᘁ : C)) ⊗≫
          p.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
      monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']
      calc
        _ = 𝟙 _ ⊗≫ (p.hom ≫ p.inv) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The pivotal zigzag on the right: a turn born to the left of a strand going up and closed with
it by the pivotal evaluation is a straight strand. -/
theorem pivotalCoevaluation_pivotalEvaluation' [PivotalCategory C] (W : C) :
    (λ_ Wᘁ).inv ≫ pivotalCoevaluation W ▷ Wᘁ ≫ (α_ Wᘁ W Wᘁ).hom ≫ Wᘁ ◁ pivotalEvaluation W ≫
      (ρ_ Wᘁ).hom = 𝟙 (Wᘁ : C) := by
  set p := PivotalCategory.pivotalIso W
  calc
    _ = 𝟙 _ ⊗≫ η_ Wᘁ (Wᘁ)ᘁ ▷ Wᘁ ⊗≫ Wᘁ ◁ ((p.inv ≫ p.hom) ▷ Wᘁ) ⊗≫ Wᘁ ◁ ε_ Wᘁ (Wᘁ)ᘁ ⊗≫
          𝟙 _ := by
      simp only [pivotalCoevaluation, pivotalEvaluation, p]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ Wᘁ (Wᘁ)ᘁ ▷ Wᘁ ⊗≫ Wᘁ ◁ ε_ Wᘁ (Wᘁ)ᘁ) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

namespace SlicedNet

section Lines

variable {κ : Type*} {F : κ → C} {l l' r r' m s s' t t' : List (TangleEnd κ)}

/-- Padding respects equalities of lines. -/
theorem padEnds_congr (hl : l = l') (hr : r = r') (hs : s = s') (ht : t = t')
    {f : endsObject F s ⟶ endsObject F t} {f' : endsObject F s' ⟶ endsObject F t'}
    (h : HEq f f') : HEq (padEnds F l r f) (padEnds F l' r' f') := by
  subst hl; subst hr; subst hs; subst ht; rw [eq_of_heq h]

/-- Two events beside one another may exchange their heights. -/
theorem padEnds_interchange (l m r : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t)
    (g : endsObject F s' ⟶ endsObject F t') :
    padEnds F l (m ++ (s' ++ r)) f ≫ eqToHom (congrArg (endsObject F) (by simp)) ≫
        padEnds F (l ++ (t ++ m)) r g =
      eqToHom (congrArg (endsObject F) (by simp)) ≫ padEnds F (l ++ (s ++ m)) r g ≫
        eqToHom (congrArg (endsObject F) (by simp)) ≫ padEnds F l (m ++ (t' ++ r)) f ≫
          eqToHom (congrArg (endsObject F) (by simp)) := by
  set k := padLeft F m g with hk
  have key : padRight F f (m ++ s') ≫ padLeft F t k =
      padLeft F s k ≫ padRight F f (m ++ t') := by
    simp only [padLeft, padRight, Category.assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  have hf (x : List (TangleEnd κ)) :
      HEq (padEnds F l r (padRight F f (m ++ x))) (padEnds F l (m ++ (x ++ r)) f) :=
    (padEnds_congr rfl rfl rfl rfl (heq_of_eq (padEnds_nil_left F (m ++ x) f).symm)).trans
      ((padEnds_padEnds F [] (m ++ x) l r f).trans
        (padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl))
  have hg (x : List (TangleEnd κ)) :
      HEq (padEnds F l r (padLeft F x k)) (padEnds F (l ++ (x ++ m)) r g) :=
    (padEnds_congr (f' := padEnds F (x ++ m) [] g) rfl rfl (by simp) (by simp)
      (((padEnds_nil_right F (x ++ m) g).trans
        (endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (padLeft_append F x m g))).symm)).trans
      ((padEnds_padEnds F (x ++ m) [] l r g).trans
        (padEnds_congr rfl (by simp) rfl rfl HEq.rfl))
  have h := congrArg (fun a => padEnds F l r a) key
  simp only [padEnds_comp] at h
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq h).trans ?_))
  · exact endsComp_heq F (by simp) (by simp) (by simp) (hf s').symm
      ((eqToHom_comp_heq ..).trans (hg t).symm)
  · refine HEq.symm ((eqToHom_comp_heq ..).trans ?_)
    exact endsComp_heq F (by simp) (by simp) (by simp) (hg s).symm
      ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans (hf t').symm))

/-- Equal lines: the identity is the morphism of the equality. -/
theorem id_heq_eqToHom (hs : s = l) (ht : s = t) (h : endsObject F l = endsObject F t) :
    HEq (𝟙 (endsObject F s)) (eqToHom h) := by
  subst hs; subst ht; rfl

/-- A zigzag to the right of an end, padded by identities. -/
theorem padEnds_zigzag_left {a b : TangleEnd κ} (l r : List (TangleEnd κ))
    (f : 𝟙_ C ⟶ endsObject F [b, a]) (g : endsObject F [a, b] ⟶ 𝟙_ C)
    (h : padEnds F [a] [] (s := []) (t := [b, a]) f ≫ padEnds F [] [a] (s := [a, b]) (t := []) g =
      𝟙 (endsObject F [a])) :
    eqToHom (congrArg (endsObject F) (by simp)) ≫
      padEnds F (l ++ [a]) r (s := []) (t := [b, a]) f ≫
      eqToHom (congrArg (endsObject F) (by simp)) ≫
      padEnds F l ([a] ++ r) (s := [a, b]) (t := []) g =
    eqToHom (congrArg (endsObject F)
      (by simp : l ++ ([a] ++ r) = l ++ ([] ++ ([a] ++ r)))) := by
  let F' : endsObject F [a] ⟶ endsObject F [a, b, a] := padEnds F [a] [] (s := []) (t := [b, a]) f
  let G : endsObject F [a, b, a] ⟶ endsObject F [a] := padEnds F [] [a] (s := [a, b]) (t := []) g
  have h' : padEnds F l r F' ≫ padEnds F l r G = 𝟙 (endsObject F (l ++ ([a] ++ r))) :=
    (padEnds_comp F l r F' G).symm.trans ((congrArg (padEnds F l r (s := [a]) (t := [a])) h).trans
      (by simp [padEnds]; exact Iso.hom_inv_id _))
  refine eq_of_heq ((eqToHom_comp_heq ..).trans (HEq.trans ?_
    ((heq_of_eq h').trans (id_heq_eqToHom rfl (by simp) _))))
  refine (endsComp_heq F ?_ ?_ ?_
    ((padEnds_padEnds F (s := []) (t := [b, a]) [a] [] l r f).trans
      (padEnds_congr rfl (List.nil_append r) rfl rfl HEq.rfl))
    (((padEnds_padEnds F (s := [a, b]) (t := []) [] [a] l r g).trans
      (padEnds_congr (List.append_nil l) rfl rfl rfl HEq.rfl)).trans
        (eqToHom_comp_heq ..).symm)).symm <;> simp

/-- A zigzag to the left of an end, padded by identities. -/
theorem padEnds_zigzag_right {a b : TangleEnd κ} (l r : List (TangleEnd κ))
    (f : 𝟙_ C ⟶ endsObject F [a, b]) (g : endsObject F [b, a] ⟶ 𝟙_ C)
    (h : padEnds F [] [a] (s := []) (t := [a, b]) f ≫ padEnds F [a] [] (s := [b, a]) (t := []) g =
      𝟙 (endsObject F [a])) :
    eqToHom (congrArg (endsObject F) (by simp)) ≫
      padEnds F l ([a] ++ r) (s := []) (t := [a, b]) f ≫
      eqToHom (congrArg (endsObject F) (by simp)) ≫
      padEnds F (l ++ [a]) r (s := [b, a]) (t := []) g =
    eqToHom (congrArg (endsObject F)
      (by simp : l ++ ([a] ++ r) = l ++ [a] ++ ([] ++ r))) := by
  let F' : endsObject F [a] ⟶ endsObject F [a, b, a] := padEnds F [] [a] (s := []) (t := [a, b]) f
  let G : endsObject F [a, b, a] ⟶ endsObject F [a] := padEnds F [a] [] (s := [b, a]) (t := []) g
  have h' : padEnds F l r F' ≫ padEnds F l r G = 𝟙 (endsObject F (l ++ ([a] ++ r))) :=
    (padEnds_comp F l r F' G).symm.trans ((congrArg (padEnds F l r (s := [a]) (t := [a])) h).trans
      (by simp [padEnds]; exact Iso.hom_inv_id _))
  refine eq_of_heq ((eqToHom_comp_heq ..).trans (HEq.trans ?_
    ((heq_of_eq h').trans (id_heq_eqToHom rfl (by simp) _))))
  refine (endsComp_heq F ?_ ?_ ?_
    ((padEnds_padEnds F (s := []) (t := [a, b]) [] [a] l r f).trans
      (padEnds_congr (List.append_nil l) rfl rfl rfl HEq.rfl))
    (((padEnds_padEnds F (s := [b, a]) (t := []) [a] [] l r g).trans
      (padEnds_congr rfl (List.nil_append r) rfl rfl HEq.rfl)).trans
        (eqToHom_comp_heq ..).symm)).symm <;> simp

end Lines

variable {l l' r r' m s s' t t' : List (TangleEnd C)}

variable [PivotalCategory C]

/-- A downward end with a turn born to its right and closed with it is straight. -/
theorem zigzag_left_true (X : C) :
    padEnds id [(X, true)] [] (s := []) (t := [(X, false), (X, true)]) (birthMap (X, false)) ≫
      padEnds id [] [(X, true)] (s := [(X, true), (X, false)]) (t := []) (deathMap (X, true)) =
    𝟙 (endsObject id [(X, true)]) := by
  simp only [padEnds, birthMap, deathMap, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [TangleEnd.flip, endObject]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ pivotalCoevaluation X ≫ (α_ X Xᘁ X).inv ≫
          pivotalEvaluation X ▷ X ≫ (λ_ X).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [pivotalCoevaluation_pivotalEvaluation]; monoidal

/-- An upward end with a turn born to its right and closed with it is straight. -/
theorem zigzag_left_false (X : C) :
    padEnds id [(X, false)] [] (s := []) (t := [(X, true), (X, false)]) (birthMap (X, true)) ≫
      padEnds id [] [(X, false)] (s := [(X, false), (X, true)]) (t := []) (deathMap (X, false)) =
    𝟙 (endsObject id [(X, false)]) := by
  simp only [padEnds, birthMap, deathMap, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [TangleEnd.flip, endObject]
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X Xᘁ ⊗≫ ε_ X Xᘁ ▷ (Xᘁ : C)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- A downward end with a turn born to its left and closed with it is straight. -/
theorem zigzag_right_true (X : C) :
    padEnds id [] [(X, true)] (s := []) (t := [(X, true), (X, false)]) (birthMap (X, true)) ≫
      padEnds id [(X, true)] [] (s := [(X, false), (X, true)]) (t := []) (deathMap (X, false)) =
    𝟙 (endsObject id [(X, true)]) := by
  simp only [padEnds, birthMap, deathMap, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [TangleEnd.flip, endObject]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X Xᘁ ▷ X ⊗≫ X ◁ ε_ X Xᘁ) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- An upward end with a turn born to its left and closed with it is straight. -/
theorem zigzag_right_false (X : C) :
    padEnds id [] [(X, false)] (s := []) (t := [(X, false), (X, true)]) (birthMap (X, false)) ≫
      padEnds id [(X, false)] [] (s := [(X, true), (X, false)]) (t := []) (deathMap (X, true)) =
    𝟙 (endsObject id [(X, false)]) := by
  simp only [padEnds, birthMap, deathMap, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [TangleEnd.flip, endObject]
  calc
    _ = 𝟙 _ ⊗≫ ((λ_ (Xᘁ : C)).inv ≫ pivotalCoevaluation X ▷ (Xᘁ : C) ≫
          (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ pivotalEvaluation X ≫
            (ρ_ (Xᘁ : C)).hom) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [pivotalCoevaluation_pivotalEvaluation']; monoidal

/-- A picture with its bottom line renamed by an equality. -/
def copy {L L' : List (TangleEnd C)} (N : SlicedNet C L) (h : L = L') : SlicedNet C L' :=
  h ▸ N

omit [PivotalCategory C] in
/-- The vertices of a renamed picture. -/
@[simp]
theorem vertices_copy {L L' : List (TangleEnd C)} (N : SlicedNet C L) (h : L = L') :
    (N.copy h).vertices = N.vertices := by
  subst h; rfl

omit [PivotalCategory C] in
/-- The edge pieces of a renamed picture. -/
@[simp]
theorem segments_copy {L L' : List (TangleEnd C)} (N : SlicedNet C L) (h : L = L') :
    (N.copy h).segments = N.segments := by
  subst h; rfl

/-- The value of a renamed picture. -/
@[simp]
theorem value_copy {L L' : List (TangleEnd C)} (N : SlicedNet C L) (h : L = L') :
    (N.copy h).value = N.value ≫ eqToHom (congrArg (endsObject id) h) := by
  subst h; simp [copy]

/-- Straightening a left zigzag at the bottom of a picture keeps the value. -/
theorem value_zigzag_left (l r : List (TangleEnd C)) (a : TangleEnd C)
    (N : SlicedNet C (l ++ ([a] ++ r))) :
    (death l ([a] ++ r) a ((birth (l ++ [a]) r (N.copy (by simp)) a.flip).copy (by simp))).value =
      N.value ≫ eqToHom (congrArg (endsObject id) (by simp)) := by
  simp only [value, value_copy, Category.assoc]
  obtain ⟨X, _ | _⟩ := a
  · exact congrArg (N.value ≫ ·)
      (padEnds_zigzag_left l r _ _ (zigzag_left_false X))
  · exact congrArg (N.value ≫ ·)
      (padEnds_zigzag_left l r _ _ (zigzag_left_true X))

/-- Straightening a right zigzag at the bottom of a picture keeps the value. -/
theorem value_zigzag_right (l r : List (TangleEnd C)) (a : TangleEnd C)
    (N : SlicedNet C (l ++ ([a] ++ r))) :
    (death (l ++ [a]) r a.flip ((birth l ([a] ++ r) N a).copy (by simp))).value =
      N.value ≫ eqToHom (congrArg (endsObject id) (by simp)) := by
  simp only [value, value_copy, Category.assoc]
  obtain ⟨X, _ | _⟩ := a
  · exact congrArg (N.value ≫ ·) ((Category.id_comp _).symm.trans
      (padEnds_zigzag_right l r _ _ (zigzag_right_false X)))
  · exact congrArg (N.value ≫ ·) ((Category.id_comp _).symm.trans
      (padEnds_zigzag_right l r _ _ (zigzag_right_true X)))

/-- Two vertices beside one another at the bottom of a picture may exchange their heights. -/
theorem value_vertex_interchange (l m r e e' : List (TangleEnd C))
    (φ : 𝟙_ C ⟶ endsObject id e) (φ' : 𝟙_ C ⟶ endsObject id e')
    (N : SlicedNet C (l ++ (m ++ r))) :
    (vertex (l ++ (e ++ m)) r ((vertex l (m ++ r) N e φ).copy (by simp)) e' φ').value =
      (vertex l (m ++ (e' ++ r))
        ((vertex (l ++ m) r (N.copy (by simp)) e' φ').copy (by simp)) e φ).value ≫
        eqToHom (congrArg (endsObject id) (by simp)) := by
  have h := congrArg (N.value ≫ ·)
    (padEnds_interchange (s := []) (t := e) (s' := []) (t' := e') l m r φ φ')
  simpa [value, Category.assoc] using h

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

omit [PivotalCategory C] in
/-- Padding is additive. -/
theorem padEnds_add (l r : List (TangleEnd C)) (f g : endsObject id s ⟶ endsObject id t) :
    padEnds id l r (f + g) = padEnds id l r f + padEnds id l r g := by
  simp [padEnds, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.comp_add, Preadditive.add_comp]

/-- The value is additive in the colour of a vertex. -/
theorem value_vertex_add (l r : List (TangleEnd C)) (N : SlicedNet C (l ++ r))
    (e : List (TangleEnd C)) (φ ψ : 𝟙_ C ⟶ endsObject id e) :
    (vertex l r N e (φ + ψ)).value = (vertex l r N e φ).value + (vertex l r N e ψ).value := by
  show N.value ≫ padEnds id l r (s := []) (t := e) _ = _
  exact (congrArg (N.value ≫ ·) (padEnds_add (s := []) (t := e) l r φ ψ)).trans
    (Preadditive.comp_add _ _ _ _ _ _)

/-- The value commutes with scalars in the colour of a vertex. -/
theorem value_vertex_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (c : k)
    (l r : List (TangleEnd C)) (N : SlicedNet C (l ++ r)) (e : List (TangleEnd C))
    (φ : 𝟙_ C ⟶ endsObject id e) :
    (vertex l r N e (c • φ)).value = c • (vertex l r N e φ).value := by
  simp [value, padEnds, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]

end Linear

omit [RightRigidCategory C] [PivotalCategory C] in
/-- A right unitor beside another object. -/
theorem whisker_unitor_eqToHom (A : C) {X X' : C} (h : X = X') :
    (α_ A X (𝟙_ C)).hom ≫ A ◁ ((ρ_ X).hom ≫ eqToHom h) =
      (ρ_ (A ⊗ X)).hom ≫ eqToHom (congrArg (A ⊗ ·) h) := by
  subst h
  simp

/-- Rebracketing at an empty line on the right is the unitor. -/
theorem appendIso_nil_right : ∀ t : List (TangleEnd C),
    (tensorListAppendIso (endObject id) t []).inv =
      (ρ_ (endsObject id t)).hom ≫ eqToHom (congrArg (endsObject id) t.append_nil.symm)
  | [] => by simp [unitors_equal]
  | a :: t => by
    show _ ≫ (endObject id a ◁ (tensorListAppendIso (endObject id) t []).inv) = _
    rw [appendIso_nil_right t]
    exact whisker_unitor_eqToHom _ _

/-- The picture of one vertex has the colour of the vertex as value. -/
theorem value_singleVertex (L : List (TangleEnd C)) (φ : 𝟙_ C ⟶ endsObject id L) :
    ((vertex [] [] .empty L φ).copy (L.append_nil : [] ++ (L ++ []) = L)).value = φ := by
  rw [value_copy]
  show (𝟙 (𝟙_ C) ≫ padEnds id [] [] (s := []) (t := L) φ) ≫ _ = φ
  simp only [padEnds, tensorListAppendIso_nil, Iso.symm_hom, Iso.symm_inv, appendIso_nil_right]
  simp [unitors_equal, unitors_inv_equal, endsObject]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] in
/-- The segment of an end, parametrised from above. -/
theorem endSegment_path (p q : ℂ) (a : TangleEnd C) (t : ℝ) :
    (endSegment p q a).path t =
      (1 - cond a.2 t (1 - t) : ℝ) * p + (cond a.2 t (1 - t) : ℝ) * q := by
  obtain ⟨X, _ | _⟩ := a <;> simp [endSegment, Segment.path]
  ring

end SlicedNet

end Canon.StringNet
