/-
An accepted certificate is a marking of the double.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.Covering.TransportConj
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Correct
import Canon.Surface.ConjugacyProblem.Proofs.Double.Factor

/-!
# The marking of a certificate

Transported to the base along chosen paths, a walk of steps is a loop of the double.  When a
certificate is accepted, the surface group of its genus is the fundamental group of the double,
and the words of the certificate for a closed walk give its class.

* `sidePoint`, `baseTransport`, `walkClass`: the points of vertices, the transport to the base and
  the classes of walks.
* `map_stepTransport`: a gauge on the steps is a gauge on all paths.
* `prod_gauge_walk`: gauged values telescope along a walk.
* `exists_marking`: the marking of an accepted certificate.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 PLEncoding Canon Set
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open NormalSurfaces.EdgeGroup (starVertex)
open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

theorem foldl_stepFrom_none : ∀ t : List EdgeStep, t.foldl (stepFrom c) none = none
  | [] => rfl
  | _ :: t => foldl_stepFrom_none t

/-- Gauged values telescope along a walk. -/
theorem prod_gauge_walk {H : Type*} [Group H] (f : EdgeStep → H) (q : SideLabel → H) :
    ∀ (l : List EdgeStep) (u v : SideLabel), walkEnd c u l = some v →
      (l.map fun g => q (labelVertex c g.1 g.2.1) * f g * (q (labelVertex c g.1 g.2.2))⁻¹).prod =
        q u * (l.map f).prod * (q v)⁻¹ := by
  intro l
  induction l with
  | nil =>
    rintro u v ⟨⟩
    simp
  | cons g t ih =>
    intro u v h
    simp only [walkEnd, List.foldl_cons, stepFrom, Option.bind_some] at h
    by_cases hg : (inCommonFace c g.2.1 g.2.2 && decide (labelVertex c g.1 g.2.1 = u)) = true
    · rw [hg, cond_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      rw [List.map_cons, List.prod_cons, ih _ _ h, List.map_cons, List.prod_cons, hg.2]
      group
    · rw [Bool.not_eq_true] at hg
      rw [hg, cond_false, foldl_stepFrom_none] at h
      exact absurd h (by simp)

/-- The steps of a walk are steps of the complex. -/
theorem inCommonFace_of_walk {u v : SideLabel} {l : List EdgeStep}
    (h : walkEnd c u l = some v) : ∀ g ∈ l, inCommonFace c g.2.1 g.2.2 = true := by
  induction l generalizing u with
  | nil => simp
  | cons g t ih =>
    simp only [walkEnd, List.foldl_cons, stepFrom, Option.bind_some] at h
    by_cases hg : (inCommonFace c g.2.1 g.2.2 && decide (labelVertex c g.1 g.2.1 = u)) = true
    · rw [hg, cond_true] at h
      simp only [Bool.and_eq_true] at hg
      intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      exacts [hg.1, ih h g' hg']
    · rw [Bool.not_eq_true] at hg
      rw [hg, cond_false, foldl_stepFrom_none] at h
      exact absurd h (by simp)

/-- The endomorphism of the steps that moves each step along a gauge. -/
def gaugeHom (c : ℕ × List (List ℕ)) (q : SideLabel → StepGroup c) :
    StepGroup c →* StepGroup c :=
  stepLift (fun g => q (labelVertex c g.1 g.2.1) * stepVal c g * (q (labelVertex c g.1 g.2.2))⁻¹)
    (fun m hm k a ha b hb d hd => by
      rw [← stepVal_triangle hm k ha hb hd]
      group)
    fun a b hf hs => by
      have hv : ∀ x, isShared c x x = true → labelVertex c true x = labelVertex c false x :=
        fun x hx => by simp [labelVertex, hx]
      obtain ⟨p, hp⟩ | h' := Classical.em (∃ p ∈ rimPairs c,
        (a = p.1 ∨ a = p.2) ∧ (b = p.1 ∨ b = p.2))
      · rw [hv a (isShared_iff.2 (.inr ⟨p, hp.1, hp.2.1, hp.2.1⟩)),
          hv b (isShared_iff.2 (.inr ⟨p, hp.1, hp.2.2, hp.2.2⟩)), stepVal_shared hf hs true false]
      · have h0 := (isShared_iff.1 hs).resolve_right h'
        rw [hv a (isShared_iff.2 (.inl h0)), hv b (isShared_iff.2 (.inl h0)),
          stepVal_shared hf hs true false]

theorem gaugeHom_stepVal (q : SideLabel → StepGroup c) {g : EdgeStep}
    (hg : inCommonFace c g.2.1 g.2.2 = true) : gaugeHom c q (stepVal c g) =
      q (labelVertex c g.1 g.2.1) * stepVal c g * (q (labelVertex c g.1 g.2.2))⁻¹ :=
  stepLift_stepVal _ _ _ hg

section Points

variable [Nonempty (ListedDouble c)]

/-- The point of a vertex. -/
noncomputable def sidePoint (c : ℕ × List (List ℕ)) [Nonempty (ListedDouble c)] (u : SideLabel) :
    ListedDouble c :=
  open Classical in
  if h : labelPoint c.1 u.2 ∈ tetrahedraSpace c then sideEmb c u.1 ⟨_, h⟩ else Classical.arbitrary _

omit [Nonempty (ListedDouble c)] in
theorem labelPoint_mem_space {a : ℕ} (ha : inCommonFace c a a = true) :
    labelPoint c.1 a ∈ tetrahedraSpace c := by
  obtain ⟨ha, -, m, hm, ham, -⟩ := inCommonFace_iff.1 ha
  exact mem_tetrahedraSpace.2 ⟨m, hm, mem_faceSet.1 (labelPoint_mem ha ham)⟩

omit [Nonempty (ListedDouble c)] in
theorem inCommonFace_self {a b : ℕ} (h : inCommonFace c a b = true) :
    inCommonFace c a a = true ∧ inCommonFace c b b = true := by
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 h
  exact ⟨inCommonFace_iff.2 ⟨ha, ha, m, hm, ham, ham⟩, inCommonFace_iff.2 ⟨hb, hb, m, hm, hbm, hbm⟩⟩

omit [Nonempty (ListedDouble c)] in
/-- All steps are the steps along simplices. -/
theorem mem_allSteps {g : EdgeStep} :
    g ∈ allSteps c ↔ inCommonFace c g.2.1 g.2.2 = true := by
  obtain ⟨k, a, b⟩ := g
  simp only [allSteps, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨fun ⟨_, _, _, _, _, ⟨_, hf⟩, e⟩ => by cases e; exact hf, fun hg => ?_⟩
  obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 hg
  exact ⟨k, by simp, a, Nat.lt_succ_of_le ha, b, ⟨Nat.lt_succ_of_le hb, hg⟩, rfl⟩

/-- The corner on a side is the point of its vertex. -/
theorem sideEmb_labelPoint (k : Bool) {a : ℕ} (ha : inCommonFace c a a = true)
    (x : tetrahedraSpace c) (hx : (x : Fin (c.1 + 1) → ℝ) = labelPoint c.1 a) :
    sideEmb c k x = sidePoint c (labelVertex c k a) := by
  have hmem := labelPoint_mem_space ha
  obtain rfl : x = ⟨_, hmem⟩ := Subtype.ext hx
  rw [sidePoint, dif_pos (show labelPoint c.1 (labelVertex c k a).2 ∈ _ from hmem)]
  refine sideEmb_eq_iff.2 ⟨rfl, ?_⟩
  cases hs : isShared c a a
  · exact .inl (by simp [labelVertex, hs])
  · obtain ⟨hle, -⟩ := inCommonFace_iff.1 ha
    exact .inr (mem_iUnion₂.2 ⟨_, mem_sharedFamily_of_isShared hle hle ha hs,
      labelPoint_mem_closedFace (i := ⟨a, Nat.lt_succ_of_le hle⟩) (by simp)⟩)

omit [Nonempty (ListedDouble c)] in
/-- The label of a corner is itself, and no segment is left to it. -/
theorem pointLabel_sideEmb (k : Bool) {a : ℕ} (ha : inCommonFace c a a = true)
    (x : tetrahedraSpace c) (hx : (x : Fin (c.1 + 1) → ℝ) = labelPoint c.1 a) :
    pointLabel (sideEmb c k x) = a ∧
      foldCoord _ _ (sideEmb c k x).1 = labelPoint c.1 a := by
  classical
  obtain ⟨hle, -, m, hm, ham, -⟩ := inCommonFace_iff.1 ha
  let i : Fin (c.1 + 1) := ⟨a, Nat.lt_succ_of_le hle⟩
  obtain ⟨v, hv, hvk⟩ := exists_vertex k (c := c) (s := {i})
    ⟨Finset.singleton_nonempty i, m, hm, fun y hy => by
      obtain rfl := Finset.mem_singleton.1 hy
      exact ham⟩
  have hfold : foldCoord (listedFamily c) (sharedFamily c) (Pi.single v 1) =
      labelPoint c.1 a := by
    rw [foldCoord, Finset.sum_eq_single v (fun y _ hy => by simp [hy]) (by simp), Pi.single_eq_same,
      one_smul, hv]
    funext y
    simp [simplexBarycentre, labelPoint, Fin.ext_iff, i]
  have e := sideEmb_combination k x (Pi.single v 1) (mem_iUnion₂.2 ⟨{v},
    (doubleComplex _ _).singleton_mem v, single_mem_closedFace (Finset.mem_singleton_self v)⟩)
    (fun w hw => by
      have : w = v := by_contra fun h => hw (by simp [h])
      exact this ▸ hvk) (hx.trans hfold.symm)
  refine ⟨?_, by rw [e]; exact hfold⟩
  rw [pointLabel, show sideEmb c k x = AbstractSimplicialComplex.vertex _ v from
    e.trans (Subtype.ext (AbstractSimplicialComplex.coe_vertex _ v).symm),
    EdgeGroup.starVertex_vertex]
  simp [vertexLabel, hv, i]

/-- The vertex of a point of the double: the label of its star on its side. -/
noncomputable def pointVertex (w : ListedDouble c) : SideLabel :=
  labelVertex c (pointSide w) (pointLabel w)

omit [Nonempty (ListedDouble c)] in
/-- The vertex of a point may be read on every side that has the point. -/
theorem pointVertex_eq {w : ListedDouble c} {k : Bool} (hw : w ∈ doubleSide _ _ k) :
    pointVertex w = labelVertex c k (pointLabel w) := by
  set v := starVertex (doubleComplex (listedFamily c) (sharedFamily c)) w
  have hpos : w.1 v ≠ 0 := ne_of_gt (EdgeGroup.mem_openStar_starVertex _ w)
  obtain ⟨i, hi, e⟩ := vertexLabel_mem v
  cases hsh : isShared c (pointLabel w) (pointLabel w)
  · have hnot : v.1.2 ∉ (sharedFamily c).faces := fun hc => by
      have := isShared_of_mem hc hi hi
      rw [e] at this
      rw [pointLabel] at hsh
      simp [v, this] at hsh
    have hside : w ∈ doubleSide _ _ (pointSide w) := by
      unfold pointSide
      split_ifs with h
      exacts [h, (mem_doubleSide_or w).resolve_left h]
    rw [pointVertex,
      (hside v hpos).resolve_left hnot |>.symm.trans ((hw v hpos).resolve_left hnot)]
  · simp [pointVertex, labelVertex, hsh]

omit [Nonempty (ListedDouble c)] in
/-- Homomorphisms that differ by a gauge on the steps differ by it on every path. -/
theorem map_stepTransport {H : Type*} [Group H] (E σ : StepGroup c →* H) (q : SideLabel → H)
    (hE : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true → E (stepVal c g) =
      q (labelVertex c g.1 g.2.1) * σ (stepVal c g) * (q (labelVertex c g.1 g.2.2))⁻¹)
    {x y : ListedDouble c} (γ : Path x y) : E ((stepTransport c).toFun γ) =
      q (pointVertex x) * σ ((stepTransport c).toFun γ) * (q (pointVertex y))⁻¹ := by
  have := eq_of_forall_face _ ((stepTransport c).map E)
    (((stepTransport c).map σ).gauge fun x => (q (pointVertex x))⁻¹)
    (fun s hs {x y} δ hδ => ?_) γ
  · rw [PathTransport.gauge_toFun, inv_inv] at this
    exact this
  obtain ⟨k, hk, m, hm, hsm⟩ := exists_side hs
  rw [PathTransport.gauge_toFun, inv_inv]
  show E _ = _ * σ _ * _
  rw [stepTransport_of_mem_closedFace hs δ hδ hm hk hsm]
  have hv : ∀ w : ListedDouble c, (w : ListedVertex c → ℝ) ∈ closedFace s →
      pointLabel w ∈ faceLabels c m ∧ pointVertex w = labelVertex c k (pointLabel w) :=
      fun w hw => by
    have hpos : w.1 (starVertex (doubleComplex (listedFamily c) (sharedFamily c)) w) ≠ 0 :=
      ne_of_gt (EdgeGroup.mem_openStar_starVertex _ w)
    obtain ⟨i, hi, e⟩ := vertexLabel_mem
      (starVertex (doubleComplex (listedFamily c) (sharedFamily c)) w)
    exact ⟨(e.symm ▸ hsm _ (mem_of_mem_closedFace_of_ne_zero hw hpos) i hi :),
      pointVertex_eq fun v hv => hk v (mem_of_mem_closedFace_of_ne_zero hw hv)⟩
  obtain ⟨hx, hx'⟩ := hv x (δ.source ▸ hδ 0)
  obtain ⟨hy, hy'⟩ := hv y (δ.target ▸ hδ 1)
  rw [hE _ (inCommonFace_iff.2 ⟨(mem_faceLabels.1 hx).1, (mem_faceLabels.1 hy).1, m, hm,
    (mem_faceLabels.1 hx).2, (mem_faceLabels.1 hy).2⟩), hx', hy']

/-- The base point of the double. -/
noncomputable def basePoint (c : ℕ × List (List ℕ)) [Nonempty (ListedDouble c)] : ListedDouble c :=
  sidePoint c (baseVertex c)

theorem inCommonFace_baseLabel : inCommonFace c (baseLabel c) (baseLabel c) = true := by
  obtain ⟨y⟩ := ‹Nonempty (ListedDouble c)›
  obtain ⟨k, x, rfl⟩ := sideEmb_surjective y
  obtain ⟨m, hm, hx, h0⟩ := mem_tetrahedraSpace.1 x.2
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
  have hne : c.2.flatMap (faceLabels c) ≠ [] := List.ne_nil_of_mem (List.mem_flatMap.2 ⟨m, hm,
    mem_faceLabels.2 ⟨Nat.lt_succ_iff.1 i.2, by_contra fun h => hi (h0 i h)⟩⟩)
  have hmem : baseLabel c ∈ c.2.flatMap (faceLabels c) := by
    rw [baseLabel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (List.length_pos_iff.2 hne), Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨m', hm', ha⟩ := List.mem_flatMap.1 hmem
  obtain ⟨ha, ham⟩ := mem_faceLabels.1 ha
  exact inCommonFace_iff.2 ⟨ha, ha, m', hm', ham, ham⟩

theorem pointLabel_basePoint :
    pointLabel (basePoint c) = baseLabel c ∧
      foldCoord _ _ (basePoint c).1 = labelPoint c.1 (baseLabel c) := by
  have hb := inCommonFace_baseLabel (c := c)
  rw [basePoint, baseVertex,
    ← sideEmb_labelPoint false hb ⟨_, labelPoint_mem_space hb⟩ rfl]
  exact pointLabel_sideEmb false hb _ rfl

theorem pointVertex_basePoint : pointVertex (basePoint c) = baseVertex c := by
  have hb := inCommonFace_baseLabel (c := c)
  have hmem : basePoint c ∈ doubleSide _ _ false := by
    rw [basePoint, baseVertex, ← sideEmb_labelPoint false hb ⟨_, labelPoint_mem_space hb⟩ rfl]
    exact doubleEmb_mem false _
  rw [pointVertex_eq hmem, (pointLabel_basePoint (c := c)).1, baseVertex]

theorem labelSegVal_basePoint {G : Type*} [Group G] (τ : PathTransport (ListedDouble c) G) :
    labelSegVal τ (basePoint c) = 1 := by
  obtain ⟨h1, h2⟩ := pointLabel_basePoint (c := c)
  obtain ⟨hle, -, m, hm, ham, -⟩ := inCommonFace_iff.1 (inCommonFace_baseLabel (c := c))
  rw [labelSegVal, h1, h2]
  exact segVal_self (convex_faceSet c.1 m) (faceSet_subset hm (List.Subset.refl m))
    (labelPoint_mem hle ham)

end Points

section Marking

variable [PathConnectedSpace (ListedDouble c)]

/-- A path from the base, constant at the base. -/
noncomputable def pathFromBase (x : ListedDouble c) : Path (basePoint c) x :=
  open Classical in
  if h : x = basePoint c then (Path.refl _).cast rfl h else PathConnectedSpace.somePath _ x

theorem pathFromBase_self : pathFromBase (basePoint c) = Path.refl (basePoint c) := by
  rw [pathFromBase, dif_pos rfl]
  rfl

/-- The class of a path closed up at the base. -/
noncomputable def baseTransport (c : ℕ × List (List ℕ)) [PathConnectedSpace (ListedDouble c)] :
    PathTransport (ListedDouble c) (FundamentalGroup.Concat (ListedDouble c) (basePoint c)) where
  toFun {x y} γ :=
    FundamentalGroup.Concat.mk ((pathFromBase x).trans (γ.trans (pathFromBase y).symm))
  map_trans {x y z} γ γ' := by
    rw [FundamentalGroup.Concat.mk_mul_mk]
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    congr 2
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  map_homotopic h := by
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr h]

/-- The class of a product of steps. -/
noncomputable def stepClass (c : ℕ × List (List ℕ)) [PathConnectedSpace (ListedDouble c)] :
    StepGroup c →* FundamentalGroup.Concat (ListedDouble c) (basePoint c) :=
  edgeLift (baseTransport c)

/-- The class of a walk. -/
noncomputable def walkClass (c : ℕ × List (List ℕ)) [PathConnectedSpace (ListedDouble c)]
    (l : List EdgeStep) : FundamentalGroup.Concat (ListedDouble c) (basePoint c) :=
  stepClass c (l.map (stepVal c)).prod

/-- A loop at the base is transported to its class. -/
theorem baseTransport_loop (γ : Path (basePoint c) (basePoint c)) :
    (baseTransport c).toFun γ = FundamentalGroup.Concat.mk γ := by
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  simp only [pathFromBase_self, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

/-- The chosen paths are transported to one. -/
theorem baseTransport_pathFromBase (x : ListedDouble c) :
    (baseTransport c).toFun (pathFromBase x) = 1 := by
  show FundamentalGroup.Concat.mk _ = 1
  rw [FundamentalGroup.Concat.one_eq_mk_refl]
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  simp only [pathFromBase_self, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]

/-- A loop at the base is the class of its steps. -/
theorem stepClass_stepTransport (γ : Path (basePoint c) (basePoint c)) :
    stepClass c ((stepTransport c).toFun γ) = FundamentalGroup.Concat.mk γ := by
  have h := toFun_eq_edgeLift (baseTransport c) γ
  rw [labelSegVal_basePoint, one_mul, inv_one, mul_one] at h
  rw [stepClass, ← h, baseTransport_loop]

/-- The transport of the chosen path to a vertex. -/
noncomputable def vertexPathVal (u : SideLabel) : StepGroup c :=
  (stepTransport c).toFun (pathFromBase (sidePoint c u))

/-- The steps of a loop class, on a step. -/
theorem loopHom_edgeVal {g : EdgeStep} (hg : inCommonFace c g.2.1 g.2.2 = true) :
    (stepTransport c).loopHom (basePoint c) (edgeVal (baseTransport c) g) =
      vertexPathVal (labelVertex c g.1 g.2.1) * stepVal c g *
        (vertexPathVal (labelVertex c g.1 g.2.2))⁻¹ := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hg
  obtain ⟨hA, hB⟩ := inCommonFace_self hg
  have hK := convex_faceSet c.1 m
  have hX := faceSet_subset hm (List.Subset.refl m)
  obtain ⟨γ, hγ⟩ := exists_isStraight (X := tetrahedraSpace c)
    ⟨_, labelPoint_mem_space hA⟩ ⟨_, labelPoint_mem_space hB⟩
    ((hK.segment_subset (labelPoint_mem ha ham) (labelPoint_mem hb hbm)).trans hX)
  have h1 : edgeVal (baseTransport c) (k, a, b) =
      (baseTransport c).toFun (γ.map (sideEmb c k).continuous) :=
    segVal_eq ((baseTransport c).comap (sideEmb c k)) hγ
  rw [h1, ← segVal_stepTransport k hg, segVal_eq ((stepTransport c).comap (sideEmb c k)) hγ]
  refine (PathTransport.loopHom_apply _ _).trans ?_
  rw [PathTransport.map_trans, PathTransport.map_trans, PathTransport.toFun_symm, ← mul_assoc]
  refine congrArg₂ (fun s t => s * _ * t⁻¹) ?_ ?_
  · rw [vertexPathVal, ← sideEmb_labelPoint k hA ⟨_, labelPoint_mem_space hA⟩ rfl]
  · rw [vertexPathVal, ← sideEmb_labelPoint k hB ⟨_, labelPoint_mem_space hB⟩ rfl]

/-- The class of a walk, read in steps, is the walk between the chosen paths. -/
theorem loopHom_walkClass {u v : SideLabel} {l : List EdgeStep} (h : walkEnd c u l = some v) :
    (stepTransport c).loopHom (basePoint c) (walkClass c l) =
      vertexPathVal u * (l.map (stepVal c)).prod * (vertexPathVal v)⁻¹ := by
  rw [walkClass, map_list_prod, map_list_prod, List.map_map, List.map_map,
    ← prod_gauge_walk (stepVal c) vertexPathVal l u v h]
  refine congrArg List.prod (List.map_congr_left fun g hg => ?_)
  have hf := inCommonFace_of_walk h g hg
  exact (congrArg _ (edgeLift_stepVal _ hf)).trans (loopHom_edgeVal hf)

/-- The chosen path to the base vertex counts nothing. -/
theorem vertexPathVal_baseVertex : vertexPathVal (c := c) (baseVertex c) = 1 := by
  rw [vertexPathVal, ← basePoint, pathFromBase_self, PathTransport.map_refl]

/-- Every transport has on the loop of a closed walk at the base the product of its values on the
steps. -/
theorem toFun_eq_prod_edgeVal {H : Type*} [Group H] (τ : PathTransport (ListedDouble c) H)
    {l : List EdgeStep} (hl : walkEnd c (baseVertex c) l = some (baseVertex c))
    {γ : Path (basePoint c) (basePoint c)} (hγ : walkClass c l = FundamentalGroup.Concat.mk γ) :
    τ.toFun γ = (l.map (edgeVal τ)).prod := by
  have hval : (stepTransport c).toFun γ = (l.map (stepVal c)).prod := by
    rw [← PathTransport.loopHom_apply]
    refine (congrArg _ hγ.symm).trans ?_
    rw [loopHom_walkClass hl, vertexPathVal_baseVertex, one_mul, inv_one, mul_one]
  rw [toFun_eq_edgeLift τ γ, labelSegVal_basePoint, one_mul, inv_one, mul_one, hval,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun g hg =>
    edgeLift_stepVal τ (inCommonFace_of_walk hl g hg))

variable {A : ℕ → GenWord → Bool} {z : DoubleCert}

/-- The value of the walk to a vertex. -/
def treeVal (c : ℕ × List (List ℕ)) (z : DoubleCert) (u : SideLabel) : StepGroup c :=
  ((treeWalk z u).map (stepVal c)).prod

/-- Substituted words have the values of the images. -/
theorem lift_wordVal (R : List GenWord) (h : List GenWord) (w : GenWord) :
    FreeGroup.lift (fun k => wordVal R (h.getD k [])) (FreeGroup.mk w) =
      wordVal R (substWord h w) := by
  induction w with
  | nil => simp [substWord, wordVal, ← FreeGroup.one_eq_mk]
  | cons p t ih =>
    rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, ih]
    obtain ⟨k, _ | _⟩ := p <;>
      simp [FreeGroup.lift_mk, substWord, wordVal, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]

/-- Images in which the surface relator is trivial give a homomorphism of the surface group. -/
theorem exists_hom_of_substWord (G : ℕ) (R h : List GenWord)
    (hrel : wordVal R (substWord h (surfaceRelator G)) = 1) :
    ∃ Φ : SurfaceGroup G →* wordGroup R, ∀ u : GenWord, (∀ p ∈ u, p.1 < 2 * G) →
      Φ (surfaceVal G u) = wordVal R (substWord h u) := by
  let F : wordGroup [surfaceRelator G] →* wordGroup R :=
    PresentedGroup.toGroup (f := fun k => wordVal R (h.getD k [])) fun r hr => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
      obtain rfl := List.mem_singleton.1 hw
      rw [lift_wordVal, hrel]
  refine ⟨F.comp (toWordGroup G), fun u hu => ?_⟩
  obtain ⟨w, rfl⟩ := exists_genWord_eq hu
  rw [surfaceVal_genWord, MonoidHom.comp_apply, toWordGroup_mk, ← lift_wordVal]
  rfl

omit [PathConnectedSpace (ListedDouble c)] in
/-- The word of the images of a walk is read by a homomorphism from the steps. -/
theorem surfaceVal_stepsImage {G : ℕ} (Ψ : StepGroup c →* SurfaceGroup G)
    (h : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true →
      Ψ (stepVal c g) = surfaceVal G (stepImage c z g))
    {l : List EdgeStep} (hl : ∀ g ∈ l, inCommonFace c g.2.1 g.2.2 = true) :
    Ψ (l.map (stepVal c)).prod = surfaceVal G (stepsImage c z l) := by
  induction l with
  | nil => simp [stepsImage]
  | cons g t ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih fun g hg => hl g (List.mem_cons_of_mem _ hg),
      h g (hl g List.mem_cons_self), stepsImage, stepsImage, List.flatMap_cons, surfaceVal_append]

/-- **An accepted certificate is a marking of the double**: the words of a closed walk give the
class of the walk, carried to the base by the walk of the certificate to its start. -/
theorem exists_marking (hA : IsWordTest A) (h : checksMarking A c z = true) :
    ∃ e : SurfaceGroup z.1.1 ≃* FundamentalGroup.Concat (ListedDouble c) (basePoint c),
      ∀ (l : List EdgeStep) (u : SideLabel), walkEnd c u l = some u →
        e (surfaceVal z.1.1 (stepsImage c z l)) =
          walkClass c (treeWalk z u) * walkClass c l * (walkClass c (treeWalk z u))⁻¹ := by
  classical
  simp only [checksMarking, checksWalks, respectsSteps, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', sameVal_iff hA] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hbase, htree⟩, hlen⟩, hgens⟩, ⟨hletters, htri⟩, hshared⟩, hmark⟩, hrel⟩, hdef⟩ := h
  set G := z.1.1
  have hstep : ∀ {g : EdgeStep}, inCommonFace c g.2.1 g.2.2 = true → g ∈ allSteps c :=
    mem_allSteps.2
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_substWord G (stepRelators c) (markingWords z)
    (eq_one_of_showsTrivial hrel)
  let Ψ : StepGroup c →* SurfaceGroup G := stepLift (fun g => surfaceVal G (stepImage c z g))
    (fun m hm k a ha b hb d hd => by
      have := htri m hm k (by cases k <;> simp) a ha b hb d hd
      rwa [surfaceVal_append] at this)
    fun a b hf hs => ((hshared (true, a, b) (hstep hf)).resolve_left (by simp [hs]))
  let E : StepGroup c →* StepGroup c := gaugeHom c (treeVal c z)
  have hΦΨ : ∀ x, Φ (Ψ x) = E x := by
    suffices Φ.comp Ψ = E from DFunLike.congr_fun this
    refine comp_stepLift _ _ _ Φ _ _ _ fun g hg => ?_
    rw [hΦ _ fun p hp => of_decide_eq_true (by simpa using hletters _ (hstep hg) p hp)]
    have hd := eq_one_of_showsTrivial (hdef _ (hstep hg))
    simp only [stepDefect, wordVal, ← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk, map_inv,
      mul_inv_eq_one] at hd
    refine hd.trans ?_
    show wordVal _ (stepsWord _) * (wordVal _ (stepsWord _))⁻¹ = _
    simp only [wordVal_stepsWord, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, treeVal]
  have hEτ : ∀ γ : Path (basePoint c) (basePoint c),
      E ((stepTransport c).toFun γ) = (stepTransport c).toFun γ := fun γ => by
    have := map_stepTransport E (MonoidHom.id _) (treeVal c z)
      (fun g hg => gaugeHom_stepVal _ hg) γ
    rw [pointVertex_basePoint, treeVal, hbase, List.map_nil, List.prod_nil, one_mul, inv_one,
      mul_one] at this
    exact this
  let inv : FundamentalGroup.Concat (ListedDouble c) (basePoint c) →* SurfaceGroup G :=
    Ψ.comp ((stepTransport c).loopHom (basePoint c))
  have hright : ∀ x, stepClass c (Φ (inv x)) = x := fun x => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective x.unop
    obtain rfl : x = FundamentalGroup.Concat.mk γ := MulOpposite.unop_injective hγ.symm
    show stepClass c (Φ (Ψ ((stepTransport c).toFun γ))) = _
    rw [hΦΨ, hEτ, stepClass_stepTransport]
  have hgen : ∀ k < 2 * G, walkEnd c (baseVertex c) (z.1.2.1.getD k []) = some (baseVertex c) ∧
      Φ (surfaceVal G [(k, true)]) = ((z.1.2.1.getD k []).map (stepVal c)).prod := fun k hk => by
    have hk' : k < z.1.2.1.length := hlen ▸ hk
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact hgens _ (List.getElem_mem hk')
    · rw [hΦ _ (by simp [hk]), ← wordVal_stepsWord]
      simp [substWord, markingWords, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk']
  have hΨ : ∀ l : List EdgeStep, (∀ g ∈ l, inCommonFace c g.2.1 g.2.2 = true) →
      Ψ (l.map (stepVal c)).prod = surfaceVal G (stepsImage c z l) := fun l hl =>
    surfaceVal_stepsImage Ψ (fun g hg => stepLift_stepVal _ _ _ hg) hl
  have hleft : inv.comp ((stepClass c).comp Φ) = MonoidHom.id (SurfaceGroup G) := by
    refine PresentedGroup.ext fun x => ?_
    obtain ⟨hw, hv⟩ := hgen _ (letterIndex_lt x)
    show Ψ ((stepTransport c).loopHom _ (stepClass c (Φ (PresentedGroup.of x)))) =
      PresentedGroup.of x
    rw [← surfaceVal_single, hv, ← walkClass, loopHom_walkClass hw, vertexPathVal_baseVertex,
      one_mul, inv_one, mul_one, hΨ _ (inCommonFace_of_walk hw)]
    exact hmark _ (letterIndex_lt x)
  refine ⟨MonoidHom.toMulEquiv ((stepClass c).comp Φ) inv hleft (MonoidHom.ext hright),
    fun l u hl => ?_⟩
  show stepClass c (Φ (surfaceVal G (stepsImage c z l))) = _
  rw [← hΨ l (inCommonFace_of_walk hl), hΦΨ]
  have hE : E (l.map (stepVal c)).prod =
      treeVal c z u * (l.map (stepVal c)).prod * (treeVal c z u)⁻¹ := by
    rw [map_list_prod, List.map_map, ← prod_gauge_walk (stepVal c) (treeVal c z) l u u hl]
    exact congrArg List.prod (List.map_congr_left fun g hg =>
      gaugeHom_stepVal _ (inCommonFace_of_walk hl g hg))
  rw [hE, map_mul, map_mul, map_inv]
  rfl

end Marking

end NormalSurfaces.Conjugacy
