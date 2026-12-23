import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ArcsComp
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Zigzags are arcs

A zigzag of two bordisms of arcs in which the coevaluation joins its two points is made of arcs.
On objects with one point it is then diffeomorphic to the identity.

## Main results

* `MooreBordism.isArcs_zigzagFst`, `MooreBordism.isArcs_zigzagSnd`.
* `MooreBordism.exists_diffeo_id_of_isArcs`.
-/

open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon

open SymmetricMonoidalBicategoryData SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Z a b : BordismPoints ε}

namespace MooreBordism

/-- Two points of a bordism lie in one component. -/
def Joins (M : MooreBordism X Y) (p q : ℝ × BordismAmbient) : Prop :=
  q ∈ connectedComponentIn M.toSubmanifold.carrier p

theorem Joins.left_mem {M : MooreBordism X Y} {p q : ℝ × BordismAmbient} (h : M.Joins p q) :
    p ∈ M.toSubmanifold.carrier := connectedComponentIn_nonempty_iff.1 ⟨q, h⟩

theorem Joins.symm {M : MooreBordism X Y} {p q : ℝ × BordismAmbient} (h : M.Joins p q) :
    M.Joins q p :=
  show p ∈ connectedComponentIn M.toSubmanifold.carrier q from
    connectedComponentIn_eq h ▸ mem_connectedComponentIn h.left_mem

theorem Joins.trans {M : MooreBordism X Y} {p q r : ℝ × BordismAmbient} (h : M.Joins p q)
    (h' : M.Joins q r) : M.Joins p r :=
  show r ∈ connectedComponentIn M.toSubmanifold.carrier p from (connectedComponentIn_eq h).symm ▸ h'

/-- Points joined in the first bordism at times up to its length are joined in a composite. -/
theorem Joins.comp_left {A : MooreBordism X Y} {p q : ℝ × BordismAmbient} (h : A.Joins p q)
    (hp : p.1 ≤ A.length) (hq : q.1 ≤ A.length) (B : MooreBordism Y Z) : (A.comp B).Joins p q := by
  have := mem_component_comp_left (B := B) h.left_mem h
  rwa [min_eq_left hp, min_eq_left hq] at this

/-- Points joined in the second bordism at positive times are joined in a composite. -/
theorem Joins.comp_right {B : MooreBordism Y Z} {p q : ℝ × BordismAmbient} (h : B.Joins p q)
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) (A : MooreBordism X Y) :
    (A.comp B).Joins (p.1 + A.length, p.2) (q.1 + A.length, q.2) := by
  have := mem_component_comp_right (A := A) h.left_mem h
  rwa [max_eq_left hp, max_eq_left hq] at this

/-- The arcs over a bijection join a point to its image. -/
theorem joins_arcs (e : X.DiffeoRep X') {u : BordismAmbient} (hu : u ∈ X.toSubmanifold.carrier) :
    (arcs e).Joins (0, u) ((arcs e).length, e.toFun u) := by
  have hsub : (univ : Set ℝ) ×ˢ {u} ⊆ X.toSubmanifold.cylinder.carrier :=
    fun r hr ↦ ⟨trivial, hr.2.symm ▸ hu⟩
  refine ((isPreconnected_univ.prod isPreconnected_singleton).image (arcsMap e.toFun)
    (e.isSignedMap_arcsMap.2.1.continuousOn.mono hsub)).subset_connectedComponentIn
      ⟨(0, u), ⟨trivial, rfl⟩, ?_⟩ ((image_mono hsub).trans e.carrier_arcsCurve.symm.subset)
      ⟨(1, u), ⟨trivial, rfl⟩, ?_⟩
  · exact Prod.ext rfl (arcsPosition_of_le _ (by norm_num) u)
  · exact Prod.ext rfl (arcsPosition_of_ge _ (by norm_num) u)

/-- The identity joins the points over one position. -/
theorem joins_id {x : BordismAmbient} (hx : x ∈ X.toSubmanifold.carrier) (s t : ℝ) :
    (MooreBordism.id X).Joins (s, x) (t, x) :=
  ((isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn
    (show ((s, x) : ℝ × BordismAmbient) ∈ (univ : Set ℝ) ×ˢ {x} from ⟨trivial, rfl⟩)
    (show (univ : Set ℝ) ×ˢ {x} ⊆ X.toSubmanifold.cylinder.carrier from
      fun _ hr ↦ ⟨trivial, hr.2.symm ▸ hx⟩)) ⟨trivial, rfl⟩

/-- The identity is made of arcs. -/
theorem isArcs_id (X : BordismPoints ε) : (MooreBordism.id X).IsArcs :=
  isArcs_iff_reaches.2 fun p hp ↦ ⟨(0, p.2), joins_id hp.2 p.1 0, fun h ↦ lt_irrefl _ h.1⟩

/-- A composite with the arcs over a bijection on the right is made of arcs. -/
theorem IsArcs.comp_arcs {A : MooreBordism X Y} (hA : A.IsArcs) (e : Y.DiffeoRep Z) :
    (A.comp (arcs e)).IsArcs :=
  hA.comp (isArcs_arcs e) fun y hy ↦ ⟨((arcs e).length + A.length, e.toFun y),
    by simpa [Joins] using (joins_arcs e hy).comp_right le_rfl (arcs e).length_nonneg A,
    fun h ↦ h.2.not_ge (le_of_eq (add_comm _ _))⟩

/-- A composite with the arcs over a bijection on the left is made of arcs. -/
theorem IsArcs.arcs_comp {B : MooreBordism Y Z} (hB : B.IsArcs) (e : X.DiffeoRep Y) :
    ((arcs e).comp B).IsArcs :=
  (isArcs_arcs e).comp hB fun y hy ↦ by
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ X.toSubmanifold.carrier, e.toFun u = y :=
      ⟨e.invFun y, e.isSignedMap_invFun.1 hy, e.right_inv hy⟩
    exact ⟨(0, u), ((joins_arcs e hu).comp_left (arcs e).length_nonneg le_rfl B).symm,
      fun h ↦ lt_irrefl _ h.1⟩

/-- A bordism out of the empty object joins each target point to another one. -/
theorem exists_joins_ne (M : MooreBordism BordismPoints.empty Y)
    {y : BordismAmbient} (hy : y ∈ Y.toSubmanifold.carrier) :
    ∃ y' ∈ Y.toSubmanifold.carrier, y' ≠ y ∧ M.Joins (M.length, y) (M.length, y') := by
  obtain ⟨z, hz⟩ := M.exists_linked (z := .inr y) hy
  obtain ⟨δ, hδ, h₁, -⟩ := hz.symm
  have hend : M.IsEnd z := (h₁.isEnd hδ).2.1
  rcases z with x | y'
  · exact False.elim hend
  · exact ⟨y', hend, fun h ↦ hz.ne (h ▸ rfl), mem_component_of_linked hz⟩

/-- A disjoint union joins what the first summand joins, up to its length. -/
theorem Joins.disjUnion_left {M : MooreBordism X Y} {p q : ℝ × BordismAmbient} (h : M.Joins p q)
    (N : MooreBordism X' Z) :
    (M.disjUnion N).Joins (p.1, pointTags.left.toFun p.2) (q.1, pointTags.left.toFun q.2) :=
  mem_component_disjUnion_left (N := N) h.left_mem h

/-- A disjoint union joins what the second summand joins. -/
theorem Joins.disjUnion_right {N : MooreBordism X' Z} {p q : ℝ × BordismAmbient} (h : N.Joins p q)
    (M : MooreBordism X Y) :
    (M.disjUnion N).Joins (p.1, pointTags.right.toFun p.2) (q.1, pointTags.right.toFun q.2) :=
  mem_component_disjUnion_right (M := M) h.left_mem h

variable (e : MooreBordism (a.disjUnion b) BordismPoints.empty)
  (c : MooreBordism BordismPoints.empty (b.disjUnion a))

/-- A zigzag on the first object is made of arcs. -/
theorem isArcs_zigzagFst (he : e.IsArcs) (hc : c.IsArcs)
    (hb : b.toSubmanifold.carrier.Subsingleton) :
    IsArcs (zigzagFst (a := a) (b := b) e c) := by
  set A := (arcs (BordismPoints.DiffeoRep.rightUnitor a).symm).comp
    ((MooreBordism.id a).disjUnion c)
  set L := (e.disjUnion (MooreBordism.id a)).comp (arcs (BordismPoints.DiffeoRep.leftUnitor a))
  set B := (arcs (BordismPoints.DiffeoRep.associator a b a).symm).comp L
  show ((arcs _).comp (((MooreBordism.id a).disjUnion c).comp B)).IsArcs
  rw [← MooreBordism.comp_assoc]
  refine IsArcs.comp (((isArcs_id a).disjUnion hc).arcs_comp _)
    ((he.disjUnion (isArcs_id a)).comp_arcs _ |>.arcs_comp _) fun y hy ↦ ?_
  have hA : ((MooreBordism.id a).disjUnion c).length = c.length := max_eq_right c.length_nonneg
  have hlen : (A.comp B).length = A.length + B.length := rfl
  have key : ∀ z ∈ a.toSubmanifold.carrier,
      (A.comp B).Joins (A.length, pointTags.right.toFun (pointTags.right.toFun z))
        ((A.comp B).length, z) := by
    intro z hz
    have h₁ := joins_arcs (BordismPoints.DiffeoRep.associator a b a).symm
      (u := pointTags.right.toFun (pointTags.right.toFun z)) (Or.inr ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩)
    have h₂ := ((joins_id hz 0 (e.disjUnion (MooreBordism.id a)).length).disjUnion_right e
      ).comp_left (e.disjUnion (MooreBordism.id a)).length_nonneg le_rfl
        (arcs (BordismPoints.DiffeoRep.leftUnitor a))
    have h₃ := (joins_arcs (BordismPoints.DiffeoRep.leftUnitor a) (u := pointTags.right.toFun z)
      (Or.inr ⟨z, hz, rfl⟩)).comp_right le_rfl (MooreBordism.length_nonneg _)
        (e.disjUnion (MooreBordism.id a))
    simp only [zero_add, BordismPoints.DiffeoRep.leftUnitor_toFun, Tagging.desc_right, id] at h₃
    have h₄ := (h₂.trans h₃).comp_right le_rfl (add_nonneg (MooreBordism.length_nonneg _)
      (e.disjUnion (MooreBordism.id a)).length_nonneg)
        (arcs (BordismPoints.DiffeoRep.associator a b a).symm)
    have h₅ := h₁.comp_left (MooreBordism.length_nonneg _) le_rfl L
    simp only [zero_add, BordismPoints.DiffeoRep.symm_toFun,
      BordismPoints.DiffeoRep.associator_invFun, Tagging.assocInvMap, Tagging.desc_right] at h₄ h₅
    have h₆ := (h₅.trans h₄).comp_right le_rfl
      (add_nonneg (add_nonneg (MooreBordism.length_nonneg _)
        (e.disjUnion (MooreBordism.id a)).length_nonneg) (MooreBordism.length_nonneg _)) A
    simp only [zero_add] at h₆
    convert h₆ using 2
    rw [hlen]
    show A.length +
      ((arcs _).length + ((e.disjUnion (MooreBordism.id a)).length + (arcs _).length)) = _
    ring
  rcases hy with ⟨x, hx, rfl⟩ | ⟨u, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩
  · refine ⟨(0, x), Joins.symm ?_, fun h ↦ lt_irrefl _ h.1⟩
    have h₁ := (joins_arcs (BordismPoints.DiffeoRep.rightUnitor a).symm hx).comp_left
      (MooreBordism.length_nonneg _) le_rfl ((MooreBordism.id a).disjUnion c)
    have h₂ := ((joins_id hx 0 c.length).disjUnion_left c).comp_right le_rfl c.length_nonneg
      (arcs (BordismPoints.DiffeoRep.rightUnitor a).symm)
    simp only [zero_add, BordismPoints.DiffeoRep.symm_toFun,
      BordismPoints.DiffeoRep.rightUnitor_invFun] at h₁ h₂
    have h₃ := h₁.trans h₂
    rw [add_comm c.length, ← hA] at h₃
    exact h₃.comp_left A.length_nonneg le_rfl B
  · obtain ⟨y', hy', hne, hj⟩ := c.exists_joins_ne (y := pointTags.left.toFun w)
      (Or.inl ⟨w, hw, rfl⟩)
    rcases hy' with ⟨w', hw', rfl⟩ | ⟨z, hz, rfl⟩
    · exact absurd (congrArg pointTags.left.toFun (hb hw' hw)) hne
    · refine ⟨_, Joins.trans ?_ (key z hz), fun h ↦ h.2.ne rfl⟩
      have h₂ := (hj.disjUnion_right (MooreBordism.id a)).comp_right c.length_nonneg c.length_nonneg
        (arcs (BordismPoints.DiffeoRep.rightUnitor a).symm)
      rw [add_comm c.length, ← hA] at h₂
      exact h₂.comp_left le_rfl le_rfl B
  · exact ⟨_, key w hw, fun h ↦ h.2.ne rfl⟩

/-- A zigzag on the second object is made of arcs. -/
theorem isArcs_zigzagSnd (he : e.IsArcs) (hc : c.IsArcs)
    (ha : a.toSubmanifold.carrier.Subsingleton) :
    IsArcs (zigzagSnd (a := a) (b := b) e c) := by
  set A := (arcs (BordismPoints.DiffeoRep.leftUnitor b).symm).comp (c.disjUnion (MooreBordism.id b))
  set L := ((MooreBordism.id b).disjUnion e).comp (arcs (BordismPoints.DiffeoRep.rightUnitor b))
  set B := (arcs (BordismPoints.DiffeoRep.associator b a b)).comp L
  show ((arcs _).comp ((c.disjUnion (MooreBordism.id b)).comp B)).IsArcs
  rw [← MooreBordism.comp_assoc]
  refine IsArcs.comp ((hc.disjUnion (isArcs_id b)).arcs_comp _)
    (((isArcs_id b).disjUnion he).comp_arcs _ |>.arcs_comp _) fun y hy ↦ ?_
  have hA : (c.disjUnion (MooreBordism.id b)).length = c.length := max_eq_left c.length_nonneg
  have hlen : (A.comp B).length = A.length + B.length := rfl
  have key : ∀ z ∈ b.toSubmanifold.carrier,
      (A.comp B).Joins (A.length, pointTags.left.toFun (pointTags.left.toFun z))
        ((A.comp B).length, z) := by
    intro z hz
    have h₁ := joins_arcs (BordismPoints.DiffeoRep.associator b a b)
      (u := pointTags.left.toFun (pointTags.left.toFun z)) (Or.inl ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩)
    have h₂ := ((joins_id hz 0 ((MooreBordism.id b).disjUnion e).length).disjUnion_left e
      ).comp_left ((MooreBordism.id b).disjUnion e).length_nonneg le_rfl
        (arcs (BordismPoints.DiffeoRep.rightUnitor b))
    have h₃ := (joins_arcs (BordismPoints.DiffeoRep.rightUnitor b) (u := pointTags.left.toFun z)
      (Or.inl ⟨z, hz, rfl⟩)).comp_right le_rfl (MooreBordism.length_nonneg _)
        ((MooreBordism.id b).disjUnion e)
    simp only [zero_add, BordismPoints.DiffeoRep.rightUnitor_toFun, Tagging.desc_left, id] at h₃
    have h₄ := (h₂.trans h₃).comp_right le_rfl (add_nonneg (MooreBordism.length_nonneg _)
      ((MooreBordism.id b).disjUnion e).length_nonneg)
        (arcs (BordismPoints.DiffeoRep.associator b a b))
    have h₅ := h₁.comp_left (MooreBordism.length_nonneg _) le_rfl L
    simp only [zero_add, BordismPoints.DiffeoRep.associator_toFun,
      Tagging.assocMap, Tagging.desc_left] at h₄ h₅
    have h₆ := (h₅.trans h₄).comp_right le_rfl
      (add_nonneg (add_nonneg (MooreBordism.length_nonneg _)
        ((MooreBordism.id b).disjUnion e).length_nonneg) (MooreBordism.length_nonneg _)) A
    simp only [zero_add] at h₆
    convert h₆ using 2
    rw [hlen]
    show A.length +
      ((arcs _).length + (((MooreBordism.id b).disjUnion e).length + (arcs _).length)) = _
    ring
  rcases hy with ⟨u, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨_, key w hw, fun h ↦ h.2.ne rfl⟩
  · obtain ⟨y', hy', hne, hj⟩ := c.exists_joins_ne (y := pointTags.right.toFun w)
      (Or.inr ⟨w, hw, rfl⟩)
    rcases hy' with ⟨z, hz, rfl⟩ | ⟨w', hw', rfl⟩
    · refine ⟨_, Joins.trans ?_ (key z hz), fun h ↦ h.2.ne rfl⟩
      have h₂ := (hj.disjUnion_left (MooreBordism.id b)).comp_right c.length_nonneg c.length_nonneg
        (arcs (BordismPoints.DiffeoRep.leftUnitor b).symm)
      rw [add_comm c.length, ← hA] at h₂
      exact h₂.comp_left le_rfl le_rfl B
    · exact absurd (congrArg pointTags.right.toFun (ha hw' hw)) hne
  · refine ⟨(0, x), Joins.symm ?_, fun h ↦ lt_irrefl _ h.1⟩
    have h₁ := (joins_arcs (BordismPoints.DiffeoRep.leftUnitor b).symm hx).comp_left
      (MooreBordism.length_nonneg _) le_rfl (c.disjUnion (MooreBordism.id b))
    have h₂ := ((joins_id hx 0 c.length).disjUnion_right c).comp_right le_rfl c.length_nonneg
      (arcs (BordismPoints.DiffeoRep.leftUnitor b).symm)
    simp only [zero_add, BordismPoints.DiffeoRep.symm_toFun,
      BordismPoints.DiffeoRep.leftUnitor_invFun] at h₁ h₂
    have h₃ := h₁.trans h₂
    rw [add_comm c.length, ← hA] at h₃
    exact h₃.comp_left A.length_nonneg le_rfl B

/-- Bordisms of arcs from a point to itself are diffeomorphic to the identity. -/
theorem exists_diffeo_id_of_isArcs (hX : X.toSubmanifold.carrier.Subsingleton)
    {M : MooreBordism X X} (hM : M.IsArcs) :
    ∃ φ : M.Diffeo (MooreBordism.id X), ∃ R,
      ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2 := by
  have : IsEmpty M.circles := isEmpty_coe_sort.2 (isArcs_iff_circles_eq_empty.1 hM)
  have : IsEmpty (MooreBordism.id X).circles :=
    isEmpty_coe_sort.2 (isArcs_iff_circles_eq_empty.1 (isArcs_id X))
  refine exists_diffeo_of_shape (fun z z' h ↦ ?_) (Equiv.equivOfIsEmpty _ _) fun C ↦ isEmptyElim C
  obtain ⟨δ, hδ, h₁, -⟩ := h.symm
  have hz' : (MooreBordism.id X).IsEnd z' := (h₁.isEnd hδ).2.1
  obtain ⟨δ', hδ', h₁', -⟩ := id h
  have hz : (MooreBordism.id X).IsEnd z := (h₁'.isEnd hδ').2.1
  obtain ⟨w, hw⟩ := (MooreBordism.id X).exists_linked hz
  obtain ⟨δ'', hδ'', h₁'', -⟩ := hw.symm
  have hw' : (MooreBordism.id X).IsEnd w := (h₁''.isEnd hδ'').2.1
  suffices w = z' from this ▸ hw
  have h1 := h.ne
  have h2 := hw.ne
  rcases z with x | x <;> rcases z' with x' | x' <;> rcases w with x'' | x''
  all_goals
    first
    | exact absurd (congrArg Sum.inl (hX hz hz')) h1
    | exact absurd (congrArg Sum.inr (hX hz hz')) h1
    | exact absurd (congrArg Sum.inl (hX hz hw')) h2
    | exact absurd (congrArg Sum.inr (hX hz hw')) h2
    | exact congrArg Sum.inl (hX hw' hz')
    | exact congrArg Sum.inr (hX hw' hz')

end MooreBordism

end Canon
