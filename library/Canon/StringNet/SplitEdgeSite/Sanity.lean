import Canon.CombinatorialMap.Basic.Sanity
import Canon.CombinatorialMap.SquareTorus.Sanity
import Canon.Lemmas.FurtherTheory.SplitEdgeSite.Honeycomb
import Canon.Lemmas.FurtherTheory.SplitEdgeSite.Words
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.StringNet.SplitEdge
import Canon.Lemmas.StringNet.VecGWeights
import Canon.Lemmas.StringNet.VecGWord
import Canon.StringNet.SplitEdgeSite
import Canon.YangLee.Category

/-!
# Tests for the sites of the Levin–Wen model with split links

* A half-edge has one basis state for every simple object, a vertex one for every labelling of
  the half-edges at it and every vector of a basis of its morphism space.
* The configurations in which the halves of every link agree are exactly those that the
  configurations with one site on every link show, each once.
* Without defects and multiplicities, as for graded vector spaces, configurations are the
  labellings of the links that obey the branching rules. For graded vector spaces a vertex of
  the theta graph has a basis state for three labels exactly when their product, in the cyclic
  order and with the labels of incoming strands inverted, is trivial.
* The first half-edges, the orientations of the links and the representatives of the simple
  objects do not matter: other choices give, vertex by vertex and for whole configurations, the
  same basis states with the labels of reversed links dualised, and the same nets.
* The sites at the vertices span the spaces `Hom(1, (⊕ X)^{⊗ n})` of Qiu–Wang.
* On the honeycomb lattice of the torus the toric code has two states on a link and four at a
  vertex, labels fitting exactly when their sum is even, and `2 ^ (L ^ 2 + 1)` nets. For the
  Fibonacci category a trivalent vertex has five states and a four-valent one thirteen, two of
  them with all four labels `τ`.
-/

namespace StringNet

namespace SplitEdgeSiteSanity

universe v u t

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open scoped Classical

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {split : Bool}

/-- A link site, of a link or of a half-edge, has one basis state for every simple object. -/
theorem card_linkSite (l : Bool.rec (motive := fun _ => Type t) E D split) :
    Nat.card (SplitEdgeSite C Γ o first split (Sum.inl l)) = rank C :=
  Nat.card_congr Equiv.ulift

/-- A vertex has a basis state for every labelling of the half-edges at it and every vector of a
basis of the morphism space of the labels: its space is the sum of these spaces. -/
theorem card_vertexSite [Fintype (SimpleClass C)] (v : V) :
    Nat.card (SplitEdgeSite C Γ o first split (Sum.inr v)) =
      ∑ x : {h : D // Γ.vert h = v} → SimpleClass C,
        Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) := by
  change Nat.card (Σ x : {h : D // Γ.vert h = v} → SimpleClass C,
    Fin (Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x))) = _
  simp [Nat.card_eq_fintype_card]

/-- The basis states at a vertex with given labels of the half-edges are as many as the morphism
space of the labels has dimensions. -/
theorem card_vertexSite_fibre (v : V) (x : {h : D // Γ.vert h = v} → SimpleClass C) :
    Nat.card {c : SplitEdgeSite C Γ o first split (Sum.inr v) // c.1 = x} =
      Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) :=
  (Nat.card_congr (Equiv.sigmaSubtype x)).trans (Nat.card_fin _)

/-- The halves of all links agree exactly when the labels of the half-edges are those of a
labelling of the links. -/
theorem linkAgrees_iff_exists_edgeLabel (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    (∀ e, LinkAgrees c e) ↔ ∃ l : E → SimpleClass C, ∀ h, halfLabel c h = l (Γ.edge h) := by
  constructor
  · refine fun hc => ⟨linkLabel c, fun h => ?_⟩
    rcases (Γ.edge_eq_iff h _).1 (Function.surjInv_eq Γ.edge_surjective (Γ.edge h)).symm with
      h' | h'
    · exact (congrArg (halfLabel c) h').symm
    · exact ((congrArg (halfLabel c) h').trans (hc _ h rfl)).symm
  · rintro ⟨l, hl⟩ e h -
    rw [hl, hl]
    exact congrArg l (Γ.edge_flip_eq h)

/-- The configurations in which the halves of every link agree are the configurations of the
model with one site on every link, with the same sites at the vertices. -/
theorem nonempty_linkAgrees_equiv :
    Nonempty ({c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // ∀ e, LinkAgrees c e} ≃
      (E → SimpleClass C) × ∀ v, SplitEdgeSite C Γ o first true (Sum.inr v)) := by
  refine ⟨{
    toFun := fun c => (linkLabel c.1, fun v => c.1 (Sum.inr v))
    invFun := fun p => ⟨fun s => match s with
      | Sum.inl h => ULift.up (p.1 (Γ.edge h))
      | Sum.inr v => p.2 v, fun e h _ => congrArg p.1 (Γ.edge_flip_eq h)⟩
    left_inv := fun c => ?_
    right_inv := fun p => Prod.ext (funext fun e => congrArg p.1
      (Function.surjInv_eq Γ.edge_surjective e)) rfl }⟩
  refine Subtype.ext (funext fun s => ?_)
  rcases s with h | v
  · obtain ⟨l, hl⟩ := (linkAgrees_iff_exists_edgeLabel c.1).1 c.2
    refine congrArg ULift.up ?_
    change halfLabel c.1 _ = halfLabel c.1 h
    rw [hl, hl, Function.surjInv_eq Γ.edge_surjective]
  · rfl

/-- The halves of all links agree exactly when the configuration is the one that a configuration
with one site on every link shows, and then of only one. -/
theorem linkAgrees_iff_existsUnique_halfConfig (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    (∀ e, LinkAgrees c e) ↔
      ∃! c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s, halfConfig false c' = c := by
  refine (linkAgrees_iff_exists_edgeLabel c).trans ⟨?_, ?_⟩
  · rintro ⟨l, hl⟩
    refine ⟨fun s => match s with
      | Sum.inl e => ULift.up (l e)
      | Sum.inr v => c (Sum.inr v), funext fun s => ?_, fun c' hc' => funext fun s => ?_⟩
    · rcases s with h | v
      · exact congrArg ULift.up (hl h).symm
      · rfl
    · rcases s with e | v
      · obtain ⟨h, rfl⟩ := Γ.edge_surjective e
        refine congrArg ULift.up ?_
        rw [← hl, ← hc']
        rfl
      · exact congrFun hc' (Sum.inr v)
  · rintro ⟨c', rfl, -⟩
    exact ⟨fun e => (c' (Sum.inl e)).down, fun h => rfl⟩

/-- The labels of the links of a configuration without defects obey the branching rule at every
vertex. -/
theorem finrank_ne_zero_of_isNet {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} (hc : IsNet c)
    (v : V) :
    Module.finrank ℂ
      (𝟙_ C ⟶ vertexWord C Γ o first v fun h => linkLabel c (Γ.edge h.1)) ≠ 0 := by
  rw [← hc.fst_eq v]
  exact (c (Sum.inr v)).2.pos.ne'

/-- When all branching numbers are `0` or `1`, a labelling of the links by simple objects that
obeys the branching rule at every vertex is that of exactly one configuration without defects:
the split links and the vertices then add nothing to the labels of the links. -/
theorem existsUnique_isNet_linkLabel
    (h1 : ∀ v x, Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) ≤ 1)
    (l : E → SimpleClass C)
    (hl : ∀ v, Module.finrank ℂ
      (𝟙_ C ⟶ vertexWord C Γ o first v fun h => l (Γ.edge h.1)) ≠ 0) :
    ∃! c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s, IsNet c ∧ linkLabel c = l := by
  let p : NetIndex C Γ o first := ⟨l, fun v => ⟨0, by
    rw [← vertexWord_edge (first := first) l v]
    exact Nat.pos_of_ne_zero (hl v)⟩⟩
  refine ⟨configOfIndex p, ⟨isNet_configOfIndex p, linkLabel_configOfIndex p⟩, ?_⟩
  rintro c ⟨hc, rfl⟩
  funext s
  rcases s with h | v
  · exact congrArg ULift.up (hc.halfLabel_eq h)
  · refine Sigma.ext (hc.fst_eq v) ((Fin.heq_ext_iff (by rw [hc.fst_eq v]; rfl)).2 ?_)
    change ((c (Sum.inr v)).2 : ℕ) = 0
    have := (c (Sum.inr v)).2.isLt
    have := h1 v (c (Sum.inr v)).1
    omega

end General

section Graded

variable {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- The half-edge leaving vertex `0` of the theta graph first in every edge, with each strand
directed away from that vertex. -/
def awayOrientation : Orientation thetaSphere.dual :=
  ⟨![false, false, false, true, true, true], by decide⟩

/-- The opposite orientation of the links of the theta graph. -/
def towardsOrientation : Orientation thetaSphere.dual :=
  ⟨![true, true, true, false, false, false], by decide⟩

/-- First half-edges at the two vertices of the theta graph. -/
def thetaFirst : {a : Fin 2 → Fin 6 // ∀ v, thetaSphere.vert (a v) = v} :=
  ⟨![0, 3], by decide⟩

/-- The walk around vertex `0` of the theta graph, read in the dual decomposition, meets the
half-edges `0, 1, 2` in the order of the rotation. -/
theorem walk_theta_dual_zero : walk thetaSphere.dual 3 = [3, 4, 5] := by
  rw [walk_eq_iterate (n := 3) thetaSphere.dual (by norm_num) (by decide) (by decide)]
  decide

/-- With the strands leaving vertex `0`, three labels have a basis state there exactly when
their product in the order of the rotation is trivial. -/
theorem card_vertexSite_away [DecidableEq G] [Finite G]
    (x : {h : Fin 6 // thetaSphere.vert h = 0} → SimpleClass (VecG ℂ ω)) :
    Nat.card {c : SplitEdgeSite (VecG ℂ ω) thetaSphere awayOrientation thetaFirst true
        (Sum.inr 0) // c.1 = x} =
      if VecG.classDeg ℂ ω (x ⟨0, by decide⟩) *
        (VecG.classDeg ℂ ω (x ⟨1, by decide⟩) * VecG.classDeg ℂ ω (x ⟨2, by decide⟩)) = 1
      then 1 else 0 := by
  rw [card_vertexSite_fibre]
  unfold vertexWord
  rw [VecG.finrank_unit_hom_listObj _ (fun d => if h : thetaSphere.vert (thetaSphere.flip d) = 0
    then (if awayOrientation.1 d = true then VecG.classDeg ℂ ω (x ⟨thetaSphere.flip d, h⟩)
      else (VecG.classDeg ℂ ω (x ⟨thetaSphere.flip d, h⟩))⁻¹) else 1) (fun d => ?_)]
  · rw [show thetaSphere.flip (thetaFirst.1 0) = 3 from rfl]
    simp only [walk_theta_dual_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  · split_ifs with h h'
    · exact h' ▸ VecG.nonempty_signed_out_iso_single (awayOrientation.1 d) _
    · exact (Bool.eq_false_iff.2 h') ▸
        VecG.nonempty_signed_out_iso_single (awayOrientation.1 d) _
    · exact ⟨(VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)).some⟩

/-- With the strands directed towards vertex `0`, the labels are inverted. -/
theorem card_vertexSite_towards [DecidableEq G] [Finite G]
    (x : {h : Fin 6 // thetaSphere.vert h = 0} → SimpleClass (VecG ℂ ω)) :
    Nat.card {c : SplitEdgeSite (VecG ℂ ω) thetaSphere towardsOrientation thetaFirst true
        (Sum.inr 0) // c.1 = x} =
      if (VecG.classDeg ℂ ω (x ⟨0, by decide⟩))⁻¹ *
        ((VecG.classDeg ℂ ω (x ⟨1, by decide⟩))⁻¹ *
          (VecG.classDeg ℂ ω (x ⟨2, by decide⟩))⁻¹) = 1
      then 1 else 0 := by
  rw [card_vertexSite_fibre]
  unfold vertexWord
  rw [VecG.finrank_unit_hom_listObj _ (fun d => if h : thetaSphere.vert (thetaSphere.flip d) = 0
    then (if towardsOrientation.1 d = true then VecG.classDeg ℂ ω (x ⟨thetaSphere.flip d, h⟩)
      else (VecG.classDeg ℂ ω (x ⟨thetaSphere.flip d, h⟩))⁻¹) else 1) (fun d => ?_)]
  · rw [show thetaSphere.flip (thetaFirst.1 0) = 3 from rfl]
    simp only [walk_theta_dual_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  · split_ifs with h h'
    · exact h' ▸ VecG.nonempty_signed_out_iso_single (towardsOrientation.1 d) _
    · exact (Bool.eq_false_iff.2 h') ▸
        VecG.nonempty_signed_out_iso_single (towardsOrientation.1 d) _
    · exact ⟨(VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)).some⟩

/-- The category of graded vector spaces is without multiplicities at every vertex of every
graph, as the branching rules of the source are. -/
theorem finrank_vertexWord_le_one {D V E F : Type} [Fintype D] (Γ : CombinatorialMapB D V E F)
    (o : Orientation Γ.dual) (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) (v : V)
    (x : {h : D // Γ.vert h = v} → SimpleClass (VecG ℂ ω)) :
    Module.finrank ℂ (𝟙_ (VecG ℂ ω) ⟶ vertexWord (VecG ℂ ω) Γ o first v x) ≤ 1 := by
  unfold vertexWord
  rw [VecG.finrank_unit_hom_listObj _ (fun d => if h : Γ.vert (Γ.flip d) = v
    then (if o.1 d = true then VecG.classDeg ℂ ω (x ⟨Γ.flip d, h⟩)
      else (VecG.classDeg ℂ ω (x ⟨Γ.flip d, h⟩))⁻¹) else 1) (fun d => ?_)]
  · split_ifs <;> simp
  · split_ifs with h h'
    · exact h' ▸ VecG.nonempty_signed_out_iso_single (o.1 d) _
    · exact (Bool.eq_false_iff.2 h') ▸ VecG.nonempty_signed_out_iso_single (o.1 d) _
    · exact ⟨(VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)).some⟩

/-- For graded vector spaces, on every graph, a labelling of the links that obeys the branching
rules is one configuration without defects. -/
theorem existsUnique_isNet_linkLabel_vecG [Finite G] {D V E F : Type} [Fintype D]
    {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
    {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} (l : E → SimpleClass (VecG ℂ ω))
    (hl : ∀ v, Module.finrank ℂ (𝟙_ (VecG ℂ ω) ⟶
      vertexWord (VecG ℂ ω) Γ o first v fun h => l (Γ.edge h.1)) ≠ 0) :
    ∃! c : ∀ s : D ⊕ V, SplitEdgeSite (VecG ℂ ω) Γ o first true s, IsNet c ∧ linkLabel c = l :=
  existsUnique_isNet_linkLabel (finrank_vertexWord_le_one Γ o first) l hl

end Graded

section Choices

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D]
  {Γ : CombinatorialMapB D V E F} {o o' : Orientation Γ.dual}
  {first first' : {a : V → D // ∀ v, Γ.vert (a v) = v}} {split : Bool}

/-- The walk around the cell of a vertex starts at a side of the cell. -/
theorem dual_face_flip_first (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) (v : V) :
    Γ.dual.face (Γ.flip (first.1 v)) = v :=
  (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)

/-- The number of basis states at a vertex for given labels does not depend on the half-edge
from which the vertex is read. -/
theorem finrank_vertexWord_first_eq (v : V) (x : {h : D // Γ.vert h = v} → SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) =
      Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first' v x) := by
  refine FurtherTheory.finrank_unit_hom_listObj_walk ℂ Γ.dual _ (fun d => ?_)
    ((dual_face_flip_first first v).trans (dual_face_flip_first first' v).symm)
  split_ifs
  · exact FurtherTheory.simple_signed_out ℂ _ _
  · exact IsFusion.simple_unit ℂ C

/-- Reversing links and replacing the labels of their halves by the dual labels does not change
the number of basis states at a vertex, read from any of its half-edges. -/
theorem finrank_vertexWord_orientation_eq (v : V)
    (x : {h : D // Γ.vert h = v} → SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) =
      Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o' first' v
        fun h => if o.1 h.1 = o'.1 h.1 then x h else SimpleClass.dual ℂ (x h)) := by
  rw [finrank_vertexWord_first_eq (first' := first')]
  unfold vertexWord
  refine FurtherTheory.finrank_hom_listObj_congr ℂ _ _ fun d _ => ?_
  split_ifs with h
  · obtain ⟨e⟩ := FurtherTheory.nonempty_signed_out_iso ℂ (o.1 d) (o'.1 d) (x ⟨Γ.flip d, h⟩)
    have hd : o.1 (Γ.flip d) = o'.1 (Γ.flip d) ↔ o.1 d = o'.1 d := by
      rw [show o.1 (Γ.flip d) = !o.1 d from o.2 d, show o'.1 (Γ.flip d) = !o'.1 d from o'.2 d]
      cases o.1 d <;> cases o'.1 d <;> simp
    refine ⟨e ≪≫ eqToIso (congrArg (fun a : SimpleClass C => signed (o'.1 d) a.out) ?_)⟩
    exact if_congr hd.symm rfl rfl
  · exact ⟨Iso.refl _⟩

omit [IsFusion ℂ C] in
/-- Other objects in the classes of the labels give the same number of basis states. -/
theorem finrank_vertexWord_representatives (rep : SimpleClass C → C)
    (hrep : ∀ a, Nonempty (rep a ≅ a.out)) (v : V)
    (x : {h : D // Γ.vert h = v} → SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ Autonomous.listObj
        (fun d => if h : Γ.vert (Γ.flip d) = v then signed (o.1 d) (rep (x ⟨Γ.flip d, h⟩))
          else 𝟙_ C) (walk Γ.dual (Γ.flip (first.1 v)))) =
      Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x) := by
  refine FurtherTheory.finrank_hom_listObj_congr ℂ _ _ fun d _ => ?_
  split_ifs with h
  · exact (hrep _).map fun e => signedIso _ e
  · exact ⟨Iso.refl _⟩

/-- The sites at a vertex for two choices of orientations and of first half-edges correspond,
with the labels of reversed links dualised. -/
theorem exists_vertexSite_equiv (v : V) :
    ∃ e : SplitEdgeSite C Γ o first split (Sum.inr v) ≃
        SplitEdgeSite C Γ o' first' split (Sum.inr v),
      ∀ c h, (e c).1 h = if o.1 h.1 = o'.1 h.1 then c.1 h else SimpleClass.dual ℂ (c.1 h) := by
  let turn : ({h : D // Γ.vert h = v} → SimpleClass C) ≃
      ({h : D // Γ.vert h = v} → SimpleClass C) :=
    Function.Involutive.toPerm
      (fun x h => if o.1 h.1 = o'.1 h.1 then x h else SimpleClass.dual ℂ (x h))
      (fun x => funext fun h => by dsimp only; split_ifs <;> simp [SimpleClass.dual_dual])
  exact ⟨Equiv.sigmaCongr turn fun x => finCongr (finrank_vertexWord_orientation_eq v x),
    fun c h => rfl⟩

/-- The configurations for two choices of orientations and of first half-edges correspond, with
the labels of reversed links dualised, and the configurations without defects among them. -/
theorem exists_config_equiv :
    ∃ e : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) ≃
        ∀ s : D ⊕ V, SplitEdgeSite C Γ o' first' true s,
      (∀ c h, halfLabel (e c) h =
        if o.1 h = o'.1 h then halfLabel c h else SimpleClass.dual ℂ (halfLabel c h)) ∧
      ∀ c, IsNet (e c) ↔ IsNet c := by
  have hinv : ∀ h : D, Function.Involutive fun a : SimpleClass C =>
      if o.1 h = o'.1 h then a else SimpleClass.dual ℂ a := fun h a => by
    split_ifs <;> simp [SimpleClass.dual_dual]
  choose ev hev using fun v =>
    exists_vertexSite_equiv (C := C) (o := o) (o' := o') (first := first) (first' := first')
      (split := true) v
  let es : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s ≃ SplitEdgeSite C Γ o' first' true s
    | Sum.inl h => Equiv.ulift.trans (((hinv h).toPerm _).trans Equiv.ulift.symm)
    | Sum.inr v => ev v
  refine ⟨Equiv.piCongrRight es, fun c h => rfl, fun c => and_congr ?_ ?_⟩
  · refine forall_congr' fun e => forall_congr' fun h => imp_congr_right fun _ => ?_
    have ho : o.1 (Γ.flip h) = o'.1 (Γ.flip h) ↔ o.1 h = o'.1 h := by
      rw [show o.1 (Γ.flip h) = !o.1 h from o.2 h, show o'.1 (Γ.flip h) = !o'.1 h from o'.2 h]
      cases o.1 h <;> cases o'.1 h <;> simp
    change (if o.1 (Γ.flip h) = o'.1 (Γ.flip h) then halfLabel c (Γ.flip h)
        else SimpleClass.dual ℂ (halfLabel c (Γ.flip h))) =
      (if o.1 h = o'.1 h then halfLabel c h else SimpleClass.dual ℂ (halfLabel c h)) ↔ _
    rw [if_congr ho rfl rfl]
    exact (hinv h).injective.eq_iff
  · refine forall_congr' fun v => forall_congr' fun h => ?_
    change (ev v (c (Sum.inr v))).1 h = (if o.1 h.1 = o'.1 h.1 then halfLabel c h.1
      else SimpleClass.dual ℂ (halfLabel c h.1)) ↔ _
    rw [hev v (c (Sum.inr v)) h]
    exact (hinv h.1).injective.eq_iff

/-- The sum over the labellings of the half-edges at a vertex is a sum over tuples of classes. -/
theorem card_vertexSite_eq_sum_tuples [Fintype (SimpleClass C)] (v : V) :
    Nat.card (SplitEdgeSite C Γ o first split (Sum.inr v)) =
      ∑ y : Fin (Nat.card {h : D // Γ.vert h = v}) → SimpleClass C,
        Module.finrank ℂ (𝟙_ C ⟶ Autonomous.listObj (fun i => (y i).out) (List.finRange _)) := by
  rw [card_vertexSite]
  have hmem : ∀ d, d ∈ walk Γ.dual (Γ.flip (first.1 v)) ↔ Γ.vert (Γ.flip d) = v := fun d =>
    mem_walk_base_iff Γ.dual (dual_face_flip_first first) v d
  set L := walk Γ.dual (Γ.flip (first.1 v))
  let e : Fin L.length ≃ {h : D // Γ.vert h = v} :=
    Equiv.ofBijective (fun j => ⟨Γ.flip (L.get j), (hmem _).1 (List.get_mem L j)⟩)
      ⟨fun i j h => List.nodup_iff_injective_get.1 (nodup_walk Γ.dual _)
          (Γ.flip.injective (congrArg Subtype.val h)),
        fun ⟨h, hh⟩ => by
          obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((hmem (Γ.flip h)).2 (by rw [Γ.flip_flip]; exact hh))
          exact ⟨j, Subtype.ext (by simp only [hj, Γ.flip_flip])⟩⟩
  have hn : Nat.card {h : D // Γ.vert h = v} = L.length := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hn]
  convert FurtherTheory.sum_finrank_hom_signed ℂ (𝟙_ C) L e (fun j => o.1 (L.get j))
    (fun x d => if h : Γ.vert (Γ.flip d) = v then signed (o.1 d) (x ⟨Γ.flip d, h⟩).out else 𝟙_ C)
    (fun x j => ?_) using 1
  · exact Finset.sum_congr (by ext; simp) fun x _ => rfl
  rw [dif_pos ((hmem _).1 (List.get_mem L j))]
  exact ⟨Iso.refl _⟩

/-- The site at a vertex with `n` half-edges has as many states as `Hom(1, U ⊗ ⋯ ⊗ U)` has
dimensions, `n` factors, for `U` the sum of the simple objects: the factor of Qiu–Wang. -/
theorem card_vertexSite_eq_finrank_tensorPower {U : C}
    (hU : ∀ m : SimpleClass C, Module.finrank ℂ (m.out ⟶ U) = 1) (v : V) :
    Nat.card (SplitEdgeSite C Γ o first split (Sum.inr v)) =
      Module.finrank ℂ (𝟙_ C ⟶ Autonomous.listObj (fun _ => U)
        (List.finRange (Nat.card {h : D // Γ.vert h = v}))) := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let := Fintype.ofFinite (SimpleClass C)
  rw [card_vertexSite_eq_sum_tuples, FurtherTheory.finrank_hom_tensorPower_eq_sum ℂ hU]

omit [RightRigidCategory C] in
/-- An object with every simple object once exists. -/
theorem exists_simpleSum :
    ∃ U : C, ∀ m : SimpleClass C, Module.finrank ℂ (m.out ⟶ U) = 1 := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let := Fintype.ofFinite (SimpleClass C)
  exact FurtherTheory.exists_finrank_hom_out_eq_one ℂ

/-- Without split links the states are those of the Hilbert space of Qiu–Wang: one of `rank C`
labels on every link, times the factors of the vertices. With split links the factor of a link
occurs twice. -/
theorem card_config [Fintype V] [Fintype E] {U : C}
    (hU : ∀ m : SimpleClass C, Module.finrank ℂ (m.out ⟶ U) = 1) :
    Nat.card (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) =
        rank C ^ Fintype.card E * ∏ v : V, Module.finrank ℂ (𝟙_ C ⟶
          Autonomous.listObj (fun _ => U) (List.finRange (Nat.card {h : D // Γ.vert h = v}))) ∧
      Nat.card (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) =
        rank C ^ (2 * Fintype.card E) * ∏ v : V, Module.finrank ℂ (𝟙_ C ⟶
          Autonomous.listObj (fun _ => U) (List.finRange (Nat.card {h : D // Γ.vert h = v}))) := by
  have hD : Fintype.card D = 2 * Fintype.card E := by
    rw [← Nat.card_eq_fintype_card, card_darts_eq_sum Γ.edge]
    simp only [Γ.card_darts_of_edge]
    simp [mul_comm]
  rw [Nat.card_pi, Nat.card_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [card_vertexSite_eq_finrank_tensorPower hU]
  have hl : ∀ (b : Bool) (l : Bool.rec (motive := fun _ => Type t) E D b),
      Nat.card (SplitEdgeSite C Γ o first b (Sum.inl l)) = rank C := fun b l => card_linkSite l
  exact ⟨congrArg (· * _) (Finset.prod_eq_pow_card (fun e _ => hl false e)),
    hD ▸ congrArg (· * _) (Finset.prod_eq_pow_card (fun h _ => hl true h))⟩

end Choices

section Lattice

variable {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

omit [Finite G] in
/-- Tuples of group elements with trivial product are given by all entries but the first. -/
theorem card_prod_eq_one (n : ℕ) :
    Nat.card {x : Fin (n + 1) → G // ((List.finRange (n + 1)).map x).prod = 1} =
      Nat.card G ^ n := by
  rw [← Nat.card_fin n, ← Nat.card_fun, Nat.card_fin n]
  refine Nat.card_congr
    { toFun := fun x i => x.1 i.succ
      invFun := fun y => ⟨Fin.cons ((List.finRange n).map y).prod⁻¹ y, by
        simp [List.finRange_succ, List.map_map, Function.comp_def]⟩
      left_inv := fun x => Subtype.ext (funext fun i => ?_)
      right_inv := fun y => funext fun i => by simp }
  obtain ⟨x, hx⟩ := x
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map] at hx
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [Function.comp_def] using (eq_inv_of_mul_eq_one_left hx).symm
  · simp

/-- For graded vector spaces a vertex with `n` half-edges has `|G| ^ (n - 1)` states. -/
theorem card_vertexSite_vecG {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F}
    {o : Orientation Γ.dual} {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {split : Bool}
    (v : V) (n : ℕ) (hn : Nat.card {h : D // Γ.vert h = v} = n + 1) :
    Nat.card (SplitEdgeSite (VecG ℂ ω) Γ o first split (Sum.inr v)) = Nat.card G ^ n := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (SimpleClass (VecG ℂ ω))
  rw [card_vertexSite_eq_sum_tuples, hn, ← card_prod_eq_one (G := G) n]
  simp only [VecG.finrank_unit_hom_listObj_out]
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.arrowCongr (Equiv.refl _)
    (VecG.simpleClassEquiv ℂ ω).symm).subtypeEquiv fun y => Iff.rfl)

/-- For an abelian group the labels at a vertex have a state exactly when the product of the
degrees, inverted at the halves of incoming strands, is trivial. -/
theorem finrank_vertexWord_comm {G : Type} [CommGroup G] [DecidableEq G]
    {ω : groupCohomology.mulCocycles₃ G ℂˣ}
    {D V E F : Type} [Fintype D] [DecidableEq V] (Γ : CombinatorialMapB D V E F)
    (o : Orientation Γ.dual) (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) (v : V)
    (x : {h : D // Γ.vert h = v} → SimpleClass (VecG ℂ ω)) :
    Module.finrank ℂ (𝟙_ (VecG ℂ ω) ⟶ vertexWord (VecG ℂ ω) Γ o first v x) =
      if (∏ h : {h : D // Γ.vert h = v}, if o.1 (Γ.flip h.1) = true
        then VecG.classDeg ℂ ω (x h) else (VecG.classDeg ℂ ω (x h))⁻¹) = 1 then 1 else 0 := by
  unfold vertexWord
  rw [VecG.finrank_unit_hom_listObj _ (fun d => if h : Γ.vert (Γ.flip d) = v
    then (if o.1 d = true then VecG.classDeg ℂ ω (x ⟨Γ.flip d, h⟩)
      else (VecG.classDeg ℂ ω (x ⟨Γ.flip d, h⟩))⁻¹) else 1) (fun d => ?_)]
  · rw [← List.prod_toFinset _ (nodup_walk Γ.dual _)]
    refine if_congr (Eq.congr_left ?_) rfl rfl
    refine Finset.prod_bij' (fun d hd => ⟨Γ.flip d,
        (mem_walk_base_iff Γ.dual (dual_face_flip_first first) v d).1 (List.mem_toFinset.1 hd)⟩)
      (fun h _ => Γ.flip h.1) (fun _ _ => Finset.mem_univ _)
      (fun h _ => List.mem_toFinset.2 ((mem_walk_base_iff Γ.dual (dual_face_flip_first first) v _).2
        ((congrArg Γ.vert (Γ.flip_flip h.1)).trans h.2)))
      (fun d _ => Γ.flip_flip d) (fun h _ => Subtype.ext (Γ.flip_flip h.1)) fun d hd => ?_
    rw [dif_pos (show Γ.vert (Γ.flip d) = v from
      (mem_walk_base_iff Γ.dual (dual_face_flip_first first) v d).1 (List.mem_toFinset.1 hd))]
    simp only [Γ.flip_flip]
  · split_ifs with h h'
    · exact h' ▸ VecG.nonempty_signed_out_iso_single (o.1 d) _
    · exact (Bool.eq_false_iff.2 h') ▸ VecG.nonempty_signed_out_iso_single (o.1 d) _
    · exact ⟨(VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)).some⟩

/-- The category of the toric code: graded vector spaces of the group of two elements. -/
abbrev ToricCodeCat : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)

/-- The branching rule of the toric code: labels fit at a vertex exactly when their sum is even,
whatever the orientations of the links. -/
theorem finrank_vertexWord_toricCode {D V E F : Type} [Fintype D] [DecidableEq V]
    (Γ : CombinatorialMapB D V E F)
    (o : Orientation Γ.dual) (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) (v : V)
    (x : {h : D // Γ.vert h = v} → SimpleClass ToricCodeCat) :
    Module.finrank ℂ (𝟙_ ToricCodeCat ⟶ vertexWord ToricCodeCat Γ o first v x) =
      if (∑ h : {h : D // Γ.vert h = v}, Multiplicative.toAdd (VecG.classDeg ℂ 1 (x h))) = 0
      then 1 else 0 := by
  rw [finrank_vertexWord_comm]
  refine if_congr ?_ rfl rfl
  have hinv : ∀ g : Multiplicative (ZMod 2), g⁻¹ = g := by decide
  simp only [hinv, ite_self]
  rw [← toAdd_prod, ← toAdd_one]
  exact Multiplicative.toAdd.injective.eq_iff.symm

variable (L : ℕ) [NeZero L]

/-- The links of the honeycomb lattice, directed away from the vertices of the first kind. -/
def honeycombOrientation : Orientation (FurtherTheory.honeycomb L).dual :=
  ⟨fun d => d.2.2, by rintro ⟨p, i, b⟩; rfl⟩

/-- The half-edges along the first link at every vertex of the honeycomb lattice. -/
def honeycombFirst : {a : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Fin 3 × Bool //
    ∀ v, (FurtherTheory.honeycomb L).vert (a v) = v} :=
  ⟨fun v => FurtherTheory.honeycombStar L v.1 v.2 0, by
    rintro ⟨q, b⟩
    cases b <;> simp [FurtherTheory.honeycomb, FurtherTheory.honeycombStar, ofTables]⟩

/-- The honeycomb lattice of the model is a lattice on the torus with three half-edges at each
vertex. -/
theorem honeycomb_trivalent :
    (FurtherTheory.honeycomb L).HasGenus 1 ∧
      ∀ v, Nat.card {h // (FurtherTheory.honeycomb L).vert h = v} = 3 := by
  refine ⟨FurtherTheory.honeycomb_hasGenus L, fun ⟨q, b⟩ => ?_⟩
  let e : Fin 3 → {h // (FurtherTheory.honeycomb L).vert h = (q, b)} := fun i =>
    ⟨FurtherTheory.honeycombStar L q b i, by
      cases b <;> simp [FurtherTheory.honeycomb, FurtherTheory.honeycombStar, ofTables]⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j h => (Prod.ext_iff.1 (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).2).1, ?_⟩
    rintro ⟨⟨p, i, b'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine ⟨i, Subtype.ext ?_⟩
    cases b' <;> simp [e, FurtherTheory.honeycombStar, FurtherTheory.honeycomb, ofTables]
  rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The toric code on the honeycomb lattice: two states on every link or half of a link, four at
every vertex, and so the whole configurations. -/
theorem card_sites_toricCode_honeycomb (o : Orientation (FurtherTheory.honeycomb L).dual) (first) :
    (∀ e, Nat.card (SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L) o first false
        (Sum.inl e)) = 2) ∧
      (∀ h, Nat.card (SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L) o first true
        (Sum.inl h)) = 2) ∧
      (∀ v, Nat.card (SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L) o first true
        (Sum.inr v)) = 4) ∧
      Nat.card (∀ s, SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L) o first true s) =
        2 ^ (6 * L ^ 2) * 4 ^ (2 * L ^ 2) := by
  have hr : rank ToricCodeCat = 2 := by simp [VecG.rank_eq]
  have hv : ∀ v, Nat.card (SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L) o first true
      (Sum.inr v)) = 4 := fun v => by
    rw [card_vertexSite_vecG v 2 ((honeycomb_trivalent L).2 v)]
    simp
  have hl : ∀ (b : Bool) l, Nat.card (SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L)
      o first b (Sum.inl l)) = 2 := fun b l =>
    (card_linkSite (C := ToricCodeCat) (Γ := FurtherTheory.honeycomb L) (o := o) (first := first)
      (split := b) l).trans hr
  refine ⟨hl false, hl true, hv, ?_⟩
  rw [Nat.card_pi, Fintype.prod_sum_type]
  simp only [hl true, hv, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, Fintype.card_bool, Fintype.card_fin]
  congr 1 <;> ring_nf

/-- On the honeycomb lattice the configurations without defects are the flows: `|G| ^ (L² + 1)`
of them for an abelian group, as for closed string nets on the torus. -/
theorem card_nets_honeycomb {G : Type} [CommGroup G] [Finite G]
    {ω : groupCohomology.mulCocycles₃ G ℂˣ}
    (o : Orientation (FurtherTheory.honeycomb L).dual) (first) :
    Nat.card {c : ∀ s, SplitEdgeSite (VecG ℂ ω) (FurtherTheory.honeycomb L) o first true s //
      IsNet c} = Nat.card G ^ (L ^ 2 + 1) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (SimpleClass (VecG ℂ ω))
  let s : (ZMod L × ZMod L) × Fin 3 × Bool → Bool :=
    fun h => o.1 ((FurtherTheory.honeycomb L).flip h)
  have hs : ∀ d, s ((FurtherTheory.honeycomb L).flip d) = !s d := fun d =>
    o.2 ((FurtherTheory.honeycomb L).flip d)
  have h := FurtherTheory.card_flows_mul (G := G) (s := s) hs
    ⟨(FurtherTheory.honeycomb_hasGenus L).1, (FurtherTheory.honeycomb_hasGenus L).2.1⟩
  have key : Nat.card
      {c : ∀ t, SplitEdgeSite (VecG ℂ ω) (FurtherTheory.honeycomb L) o first true t //
      IsNet c} = Nat.card {x : (ZMod L × ZMod L) × Fin 3 → G //
        ∀ v, FurtherTheory.outflow (FurtherTheory.honeycomb L) s x v = 1} := by
    rw [← Nat.card_congr (netEquiv (VecG ℂ ω) (FurtherTheory.honeycomb L) o first), Nat.card_sigma]
    simp only [Nat.card_pi, Nat.card_fin]
    refine (Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun v _ => congrArg
      (fun W : VecG ℂ ω => Module.finrank ℂ (𝟙_ (VecG ℂ ω) ⟶ W))
      (vertexWord_edge l v).symm).trans ?_
    simp only [finrank_vertexWord_comm, Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies, Finset.sum_boole, Nat.cast_id]
    rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    refine Fintype.card_congr ((Equiv.arrowCongr (Equiv.refl _)
      (VecG.simpleClassEquiv ℂ ω).symm).subtypeEquiv fun l => ?_)
    rfl
  rw [← key] at h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin] at h
  refine Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos (L * L * 2)) (h.trans ?_)
  rw [← pow_add]
  congr 1
  ring

/-- The toric code has `2 ^ (L² + 1)` closed string configurations on the honeycomb lattice. -/
theorem card_nets_toricCode_honeycomb :
    Nat.card {c : ∀ s, SplitEdgeSite ToricCodeCat (FurtherTheory.honeycomb L)
      (honeycombOrientation L) (honeycombFirst L) true s // IsNet c} = 2 ^ (L ^ 2 + 1) := by
  rw [card_nets_honeycomb]
  simp

end Lattice

section Fibonacci

open YangLee in
/-- The Fibonacci category. -/
abbrev FibonacciCat : Type 1 :=
  (FibonacciConjugate (RingHom.id ℂ)).Obj

open YangLee in
/-- The two objects `1`, `τ` realise the Fibonacci rules. -/
theorem realises_fibonacci :
    RealisesFusionRules ℂ FusionRules.fibonacci (FibonacciConjugate.label (RingHom.id ℂ)) :=
  FSymbol.Fibonacci.Fib.hasFusionRules (conjugateParameters (RingHom.id ℂ))

/-- The class of `1` for the label `0` and of `τ` for the label `1`. -/
noncomputable def fibonacciClass : Fin 2 ≃ SimpleClass FibonacciCat :=
  realises_fibonacci.simpleClassEquiv

/-- A sum over the Fibonacci classes. -/
theorem sum_fibonacciClass [Fintype (SimpleClass FibonacciCat)]
    (f : SimpleClass FibonacciCat → ℕ) :
    ∑ a, f a = f (fibonacciClass 0) + f (fibonacciClass 1) := by
  rw [← fibonacciClass.sum_comp, Fin.sum_univ_two]

/-- The multiplicities of the Fibonacci rules between the representatives. -/
theorem finrank_fibonacciClass (i j l : Fin 2) :
    Module.finrank ℂ ((fibonacciClass l).out ⟶
      (fibonacciClass i).out ⊗ (fibonacciClass j).out) = FusionRules.fibonacci i j l := by
  have h := fun a : Fin 2 =>
    @SimpleClass.nonempty_out_mk_iso _ _ _ (YangLee.FibonacciConjugate.label (RingHom.id ℂ) a)
      (realises_fibonacci.simple a)
  obtain ⟨ei⟩ := h i
  obtain ⟨ej⟩ := h j
  obtain ⟨el⟩ := h l
  rw [← realises_fibonacci.fusionCoeff_eq]
  exact (Linear.homCongr ℂ el (ei ⊗ᵢ ej)).finrank_eq

/-- The morphisms between the representatives. -/
theorem finrank_fibonacciClass_hom (i j : Fin 2) :
    Module.finrank ℂ ((fibonacciClass i).out ⟶ (fibonacciClass j).out) =
      if i = j then 1 else 0 := by
  classical
  rw [SimpleClass.finrank_hom_out ℂ (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ
    (C := FibonacciCat))]
  exact if_congr fibonacciClass.injective.eq_iff rfl rfl

/-- The class of the label `0` is that of the unit object. -/
theorem nonempty_fibonacciClass_zero_iso :
    Nonempty ((fibonacciClass 0).out ≅ 𝟙_ FibonacciCat) := by
  obtain ⟨e⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _
    (YangLee.FibonacciConjugate.label (RingHom.id ℂ) 0) (realises_fibonacci.simple 0)
  obtain ⟨u⟩ := realises_fibonacci.unit_iso
  exact ⟨e ≪≫ u⟩

/-- The morphisms between a representative and the unit object, in either direction. -/
theorem finrank_fibonacciClass_unit (i : Fin 2) :
    Module.finrank ℂ ((fibonacciClass i).out ⟶ 𝟙_ FibonacciCat) = (if i = 0 then 1 else 0) ∧
      Module.finrank ℂ (𝟙_ FibonacciCat ⟶ (fibonacciClass i).out) =
        (if i = 0 then 1 else 0) := by
  obtain ⟨e⟩ := nonempty_fibonacciClass_zero_iso
  refine ⟨?_, ?_⟩
  · rw [← finrank_fibonacciClass_hom]
    exact (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq
  · rw [show (if i = 0 then 1 else 0) = if 0 = i then 1 else 0 from if_congr eq_comm rfl rfl,
      ← finrank_fibonacciClass_hom]
    exact (Linear.homCongr ℂ e.symm (Iso.refl _)).finrank_eq

/-- Products with one more factor, by the Fibonacci rules. -/
theorem finrank_fibonacci_cons (j i : Fin 2) (W : FibonacciCat) :
    Module.finrank ℂ ((fibonacciClass j).out ⟶ (fibonacciClass i).out ⊗ W) =
      FusionRules.fibonacci i 0 j * Module.finrank ℂ ((fibonacciClass 0).out ⟶ W) +
        FusionRules.fibonacci i 1 j * Module.finrank ℂ ((fibonacciClass 1).out ⟶ W) := by
  have := Fintype.ofEquiv _ fibonacciClass
  rw [FurtherTheory.finrank_hom_tensor_eq_sum, sum_fibonacciClass, finrank_fibonacciClass,
    finrank_fibonacciClass]

/-- The numbers of tuples counted with the Fibonacci multiplicities: the powers of `1 + τ` are
`(1, 1)`, `(2, 3)`, `(5, 8)`, `(13, 21)`. -/
theorem sum_fibonacci_words [Fintype (SimpleClass FibonacciCat)] :
    ∑ y : Fin 3 → SimpleClass FibonacciCat, Module.finrank ℂ
        (𝟙_ FibonacciCat ⟶ Autonomous.listObj (fun i => (y i).out) (List.finRange 3)) = 5 ∧
      ∑ y : Fin 4 → SimpleClass FibonacciCat, Module.finrank ℂ
        (𝟙_ FibonacciCat ⟶ Autonomous.listObj (fun i => (y i).out) (List.finRange 4)) = 13 := by
  obtain ⟨e⟩ := nonempty_fibonacciClass_zero_iso
  have h1 : ∀ W : FibonacciCat, Module.finrank ℂ (𝟙_ FibonacciCat ⟶ W) =
      Module.finrank ℂ ((fibonacciClass 0).out ⟶ W) := fun W =>
    (Linear.homCongr ℂ e.symm (Iso.refl W)).finrank_eq
  have h0 : ∀ (j : Fin 2) (y : Fin 0 → SimpleClass FibonacciCat),
      Module.finrank ℂ ((fibonacciClass j).out ⟶
        Autonomous.listObj (fun i => (y i).out) (List.finRange 0)) = if j = 0 then 1 else 0 :=
    fun j _ => (finrank_fibonacciClass_unit j).1
  simp [h1, h0, FurtherTheory.sum_finrank_hom_word_succ, sum_fibonacciClass,
    finrank_fibonacciClass, FusionRules.fibonacci]

/-- For the Fibonacci category a trivalent vertex has five states and a four-valent vertex
thirteen, in every lattice. -/
theorem card_vertexSite_fibonacci {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F}
    {o : Orientation Γ.dual} {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {split : Bool}
    (v : V) :
    (Nat.card {h : D // Γ.vert h = v} = 3 →
        Nat.card (SplitEdgeSite FibonacciCat Γ o first split (Sum.inr v)) = 5) ∧
      (Nat.card {h : D // Γ.vert h = v} = 4 →
        Nat.card (SplitEdgeSite FibonacciCat Γ o first split (Sum.inr v)) = 13) := by
  have := Fintype.ofEquiv _ fibonacciClass
  refine ⟨fun hn => ?_, fun hn => ?_⟩ <;> rw [card_vertexSite_eq_sum_tuples, hn]
  · exact sum_fibonacci_words.1
  · exact sum_fibonacci_words.2

/-- The walk around the cell of a vertex has a side for every half-edge at the vertex. -/
theorem length_walk_first {D V E F : Type} [Fintype D] (Γ : CombinatorialMapB D V E F)
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) (v : V) :
    (walk Γ.dual (Γ.flip (first.1 v))).length = Nat.card {h : D // Γ.vert h = v} := by
  have hmem := fun d => mem_walk_base_iff Γ.dual (dual_face_flip_first first) v d
  set L := walk Γ.dual (Γ.flip (first.1 v))
  let e : Fin L.length ≃ {h : D // Γ.vert h = v} :=
    Equiv.ofBijective (fun j => ⟨Γ.flip (L.get j), (hmem _).1 (List.get_mem L j)⟩)
      ⟨fun i j h => List.nodup_iff_injective_get.1 (nodup_walk Γ.dual _)
          (Γ.flip.injective (congrArg Subtype.val h)),
        fun ⟨h, hh⟩ => by
          obtain ⟨j, hj⟩ := List.mem_iff_get.1
            ((hmem (Γ.flip h)).2 ((congrArg Γ.vert (Γ.flip_flip h)).trans hh))
          exact ⟨j, Subtype.ext (by simp only [hj, Γ.flip_flip])⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Four labels `τ` at a four-valent vertex have two states, whatever the orientations:
multiplicities above one are kept. -/
theorem finrank_vertexWord_four_tau {D V E F : Type} [Fintype D]
    {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
    {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} (v : V)
    (hn : Nat.card {h : D // Γ.vert h = v} = 4) :
    Module.finrank ℂ (𝟙_ FibonacciCat ⟶
      vertexWord FibonacciCat Γ o first v fun _ => fibonacciClass 1) = 2 := by
  have := Fintype.ofEquiv _ fibonacciClass
  have hmem : ∀ d, d ∈ walk Γ.dual (Γ.flip (first.1 v)) → Γ.vert (Γ.flip d) = v := fun d hd =>
    (mem_walk_base_iff Γ.dual (dual_face_flip_first first) v d).1 hd
  have hdual : SimpleClass.dual ℂ (fibonacciClass 1) = fibonacciClass 1 := by
    obtain ⟨i, hi⟩ := fibonacciClass.surjective (SimpleClass.dual ℂ (fibonacciClass 1))
    match i with
    | 1 => exact hi.symm
    | 0 =>
      obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ (fibonacciClass 1)
      rw [← hi] at p
      obtain ⟨e⟩ := nonempty_fibonacciClass_zero_iso
      have h := finrank_unit_hom_tensor_dual ℂ (fibonacciClass 1).out (fibonacciClass 0).out
      rw [(Linear.homCongr ℂ e.symm (Iso.refl ((fibonacciClass 1).out ⊗
        (fibonacciClass 0).out))).finrank_eq, finrank_fibonacciClass] at h
      exact absurd h (by decide)
  refine (FurtherTheory.finrank_hom_listObj_congr ℂ _ _ (g := fun _ => (fibonacciClass 1).out)
    fun d hd => ?_).trans ?_
  · rw [dif_pos (hmem d hd)]
    have h := FurtherTheory.nonempty_signed_out_iso ℂ (o.1 d) true (fibonacciClass 1)
    rwa [show (if o.1 d = true then fibonacciClass 1 else SimpleClass.dual ℂ (fibonacciClass 1)) =
      fibonacciClass 1 by split_ifs <;> simp [hdual]] at h
  obtain ⟨e⟩ := nonempty_fibonacciClass_zero_iso
  rw [FurtherTheory.finrank_hom_listObj_const ℂ _ _ _ ((length_walk_first Γ first v).trans hn),
    (Linear.homCongr ℂ e.symm (Iso.refl _)).finrank_eq]
  change Module.finrank ℂ ((fibonacciClass 0).out ⟶ (fibonacciClass 1).out ⊗
    (fibonacciClass 1).out ⊗ (fibonacciClass 1).out ⊗ (fibonacciClass 1).out ⊗
      𝟙_ FibonacciCat) = 2
  simp [finrank_fibonacci_cons, (finrank_fibonacciClass_unit _).1, FusionRules.fibonacci]

/-- The links of the square lattice, directed to the east and to the north. -/
def squareOrientation (L : ℕ) [NeZero L] : Orientation (squareTorus L).dual :=
  ⟨fun d => decide (d.2.2 < 2), by rintro ⟨x, y, k⟩; fin_cases k <;> rfl⟩

/-- The half-edges to the east at every vertex of the square lattice. -/
def squareFirst (L : ℕ) [NeZero L] :
    {a : ZMod L × ZMod L → ZMod L × ZMod L × Fin 4 // ∀ v, (squareTorus L).vert (a v) = v} :=
  ⟨fun v => (v.1, v.2, 0), fun _ => rfl⟩

/-- The Fibonacci model on the square lattice of the torus: thirteen states at each vertex, two
of them with all four labels `τ`. -/
theorem fibonacci_squareTorus (L : ℕ) [NeZero L] (v : ZMod L × ZMod L) :
    Nat.card (SplitEdgeSite FibonacciCat (squareTorus L) (squareOrientation L) (squareFirst L)
        true (Sum.inr v)) = 13 ∧
      Module.finrank ℂ (𝟙_ FibonacciCat ⟶ vertexWord FibonacciCat (squareTorus L)
        (squareOrientation L) (squareFirst L) v fun _ => fibonacciClass 1) = 2 :=
  ⟨(card_vertexSite_fibonacci v).2 (SquareTorusTest.card_darts_at_vertex L v),
    finrank_vertexWord_four_tau v (SquareTorusTest.card_darts_at_vertex L v)⟩

open YangLee in
/-- On the square lattice two nets with the label `τ` on every link differ at any given vertex:
there the labels do not determine the state. -/
theorem exists_two_nets_all_tau (L : ℕ) [NeZero L] (v : ZMod L × ZMod L) :
    ∃ c c' : ∀ s, SplitEdgeSite FibonacciCat (squareTorus L) (squareOrientation L) (squareFirst L)
        true s,
      IsNet c ∧ IsNet c' ∧
      (∀ e, linkLabel c e = @SimpleClass.mk FibonacciCat _ _
        (FibonacciConjugate.label (RingHom.id ℂ) 1)
        (FibonacciConjugate.simple_label (RingHom.id ℂ) 1)) ∧
      (∀ e, linkLabel c' e = linkLabel c e) ∧ c (Sum.inr v) ≠ c' (Sum.inr v) := by
  have h2 : ∀ w, Module.finrank ℂ (𝟙_ FibonacciCat ⟶ vertexWord FibonacciCat (squareTorus L)
      (squareOrientation L) (squareFirst L) w fun _ => fibonacciClass 1) = 2 := fun w =>
    (fibonacci_squareTorus L w).2
  let mkConfig : Fin 2 → ∀ s : (ZMod L × ZMod L × Fin 4) ⊕ (ZMod L × ZMod L),
      SplitEdgeSite FibonacciCat (squareTorus L) (squareOrientation L) (squareFirst L) true s :=
    fun i s => match s with
      | Sum.inl _ => ULift.up (fibonacciClass 1)
      | Sum.inr w => ⟨fun _ => fibonacciClass 1, (finCongr (h2 w).symm) i⟩
  have hnet : ∀ i, IsNet (mkConfig i) := fun i => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨mkConfig 0, mkConfig 1, hnet 0, hnet 1, fun e => rfl, fun e => rfl, fun h => ?_⟩
  exact absurd ((finCongr (h2 v).symm).injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) (by decide)

end Fibonacci

section CyclicOrder

/-- The symmetric group on three letters, whose product depends on the order. -/
abbrev S3 : Type :=
  Equiv.Perm (Fin 3)

/-- The cyclic order matters: for the theta graph with strands leaving vertex `0` the labels
`(1 2)`, `(2 3)`, `((1 2) (2 3))⁻¹` have one state in this order and none with the first two
exchanged. -/
theorem card_vertexSite_order :
    Nat.card {c : SplitEdgeSite (VecG ℂ (1 : groupCohomology.mulCocycles₃ S3 ℂˣ)) thetaSphere
        awayOrientation thetaFirst true (Sum.inr 0) //
      c.1 = fun h => VecG.simpleClassEquiv ℂ 1
        (![Equiv.swap 0 1, Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹,
          1, 1, 1] h.1 : S3)} = 1 ∧
      Nat.card {c : SplitEdgeSite (VecG ℂ (1 : groupCohomology.mulCocycles₃ S3 ℂˣ)) thetaSphere
          awayOrientation thetaFirst true (Sum.inr 0) //
        c.1 = fun h => VecG.simpleClassEquiv ℂ 1
          (![Equiv.swap 1 2, Equiv.swap 0 1, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹,
            1, 1, 1] h.1 : S3)} = 0 := by
  refine ⟨(card_vertexSite_away _).trans (if_pos ?_), (card_vertexSite_away _).trans (if_neg ?_)⟩
    <;> simp only [VecG.classDeg_simpleClassEquiv] <;> decide

end CyclicOrder

end SplitEdgeSiteSanity

end StringNet
