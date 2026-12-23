/-
Every transport of the double of a listed complex factors through the steps.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Double.Transport

/-!
# Transports of the double through the steps

The transport into the steps sends a straight edge on a side to its step, and every transport is
that one followed by a homomorphism, up to the straight segments from the points to their labels.

* `segVal_stepTransport`: the straight edge on a side goes to its step.
* `edgeVal`, `edgeLift`: the values of a transport on the edges, as a homomorphism on the steps.
* `toFun_eq_edgeLift`: a transport is its homomorphism after the transport into the steps.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 PLEncoding Canon Set
open NormalSurfaces.EdgeGroup (starVertex)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)} {G : Type*} [Group G]

/-- The value of a transport depends only on the points of the path. -/
theorem toFun_congr {X : Type*} [TopologicalSpace X] (τ : PathTransport X G) {x y x' y' : X}
    {γ : Path x y} {δ : Path x' y'} (h : ∀ t, γ t = δ t) : τ.toFun γ = τ.toFun δ := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  rw [Path.ext (funext h)]

theorem closedFace_subset_tetrahedraSpace {s : Finset (Fin (c.1 + 1))}
    (hs : s ∈ (listedFamily c).faces) : closedFace s ⊆ tetrahedraSpace c :=
  faceSpace_listed c ▸ fun _ hx => mem_iUnion₂.2 ⟨s, hs, hx⟩

theorem labelPoint_mem_closedFace {s : Finset (Fin (c.1 + 1))} {i : Fin (c.1 + 1)} (hi : i ∈ s) :
    labelPoint c.1 i ∈ closedFace s := by
  refine ⟨(labelPoint_mem (m := [(i : ℕ)]) (Nat.lt_succ_iff.1 i.2) (by simp)).1, fun j hj => ?_⟩
  exact if_neg fun e : (j : ℕ) = i => hj (Fin.ext e ▸ hi)

/-- The straight path between two points of a face, on either side, has one value when the face
is shared. -/
theorem segVal_side_shared (τ : PathTransport (ListedDouble c) G) {s : Finset (Fin (c.1 + 1))}
    (hs : s ∈ (sharedFamily c).faces) {a b : Fin (c.1 + 1) → ℝ} (ha : a ∈ closedFace s)
    (hb : b ∈ closedFace s) (k l : Bool) :
    segVal (τ.comap (sideEmb c k)) a b = segVal (τ.comap (sideEmb c l)) a b := by
  have hK := convex_closedFace s
  have hX := closedFace_subset_tetrahedraSpace hs.1
  obtain ⟨γ, hγ⟩ := exists_isStraight (X := tetrahedraSpace c) ⟨a, hX ha⟩ ⟨b, hX hb⟩
    ((hK.segment_subset ha hb).trans hX)
  refine (segVal_eq _ hγ).trans (Eq.trans ?_ (segVal_eq _ hγ).symm)
  exact toFun_congr τ fun t => sideEmb_eq_iff.2 ⟨rfl, .inr (mem_iUnion₂.2 ⟨s, hs, hγ t ▸
    hK ha hb (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩)⟩

/-- The labels of a listed simplex as a face. -/
noncomputable def faceOfList (c : ℕ × List (List ℕ)) (m : List ℕ) : Finset (Fin (c.1 + 1)) :=
  Finset.univ.filter fun i => (i : ℕ) ∈ faceLabels c m

theorem faceOfList_mem {m : List ℕ} (hm : m ∈ c.2) {a : ℕ} (ha : a ∈ faceLabels c m) :
    faceOfList c m ∈ (listedFamily c).faces :=
  ⟨⟨⟨a, Nat.lt_succ_of_le (mem_faceLabels.1 ha).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩,
    m, hm, fun _ hx => (mem_faceLabels.1 (Finset.mem_filter.1 hx).2).2⟩

theorem labelPoint_mem_faceOfList {m : List ℕ} {a : ℕ} (ha : a ∈ faceLabels c m) :
    labelPoint c.1 a ∈ closedFace (faceOfList c m) :=
  labelPoint_mem_closedFace (i := ⟨a, Nat.lt_succ_of_le (mem_faceLabels.1 ha).1⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)

/-- The value of a transport on the edge of a step. -/
noncomputable def edgeVal (τ : PathTransport (ListedDouble c) G) (g : EdgeStep) : G :=
  segVal (τ.comap (sideEmb c g.1)) (labelPoint c.1 g.2.1) (labelPoint c.1 g.2.2)

theorem edgeVal_triangle (τ : PathTransport (ListedDouble c) G) : ∀ m ∈ c.2, ∀ k : Bool,
    ∀ a ∈ faceLabels c m, ∀ b ∈ faceLabels c m, ∀ d ∈ faceLabels c m,
      edgeVal τ (k, a, b) * edgeVal τ (k, b, d) = edgeVal τ (k, a, d) :=
  fun _ hm _ _ ha _ hb _ hd => segVal_mul (convex_closedFace _)
    (closedFace_subset_tetrahedraSpace (faceOfList_mem hm ha))
    (labelPoint_mem_faceOfList ha) (labelPoint_mem_faceOfList hb) (labelPoint_mem_faceOfList hd)

theorem edgeVal_shared (τ : PathTransport (ListedDouble c) G) (a b : ℕ)
    (hf : inCommonFace c a b = true) (h : isShared c a b = true) :
    edgeVal τ (true, a, b) = edgeVal τ (false, a, b) := by
  obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 hf
  exact segVal_side_shared τ (mem_sharedFamily_of_isShared ha hb hf h)
    (labelPoint_mem_closedFace (i := ⟨a, Nat.lt_succ_of_le ha⟩) (by simp))
    (labelPoint_mem_closedFace (i := ⟨b, Nat.lt_succ_of_le hb⟩) (by simp)) true false

/-- The homomorphism of a transport on the steps. -/
noncomputable def edgeLift (τ : PathTransport (ListedDouble c) G) : StepGroup c →* G :=
  stepLift (edgeVal τ) (edgeVal_triangle τ) (edgeVal_shared τ)

theorem edgeLift_stepVal (τ : PathTransport (ListedDouble c) G) {g : EdgeStep}
    (hg : inCommonFace c g.2.1 g.2.2 = true) : edgeLift τ (stepVal c g) = edgeVal τ g :=
  stepLift_stepVal _ _ _ hg

theorem foldCoord_mem_faceOfList {s : Finset (ListedVertex c)} {m : List ℕ}
    (hsm : ∀ v ∈ s, ∀ x ∈ v.1.2, (x : ℕ) ∈ faceLabels c m) {y : ListedVertex c → ℝ}
    (hy : y ∈ closedFace s) : foldCoord _ _ y ∈ closedFace (faceOfList c m) := by
  refine ⟨(convex_stdSimplex ℝ _).sum_mem (fun v _ => hy.1.1 v) hy.1.2 fun v _ =>
    (simplexBarycentre_mem_stdSimplex ((listedFamily c).isRelLowerSet_faces v.2.1).1).1,
    fun i hi => ?_⟩
  rw [foldCoord, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : v ∈ s
  · have : i ∉ v.1.2 := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hsm v hv i h⟩)
    simp [simplexBarycentre, this]
  · simp [hy.2 v hv]

/-- **The straight segment between two vertices of a chain on a side goes to their step.** -/
theorem segVal_stepTransport_pair {u v : ListedVertex c} {s : Finset (ListedVertex c)}
    (hs : s ∈ (doubleComplex (listedFamily c) (sharedFamily c)).faces) (hu : u ∈ s) (hv : v ∈ s)
    {k : Bool} {m : List ℕ} (hm : m ∈ c.2) (hk : ∀ v ∈ s, OnSide _ _ k v)
    (hsm : ∀ v ∈ s, ∀ x ∈ v.1.2, (x : ℕ) ∈ faceLabels c m) :
    segVal ((stepTransport c).comap (sideEmb c k)) (simplexBarycentre u.1.2)
        (simplexBarycentre v.1.2) = stepVal c (k, vertexLabel u, vertexLabel v) := by
  classical
  have hbary : ∀ w, foldCoord (listedFamily c) (sharedFamily c) (Pi.single w 1) =
      simplexBarycentre w.1.2 := fun w => by
    rw [foldCoord, Finset.sum_eq_single w (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have hmem : ∀ w ∈ s, (Pi.single w 1 : ListedVertex c → ℝ) ∈ closedFace s := fun w hw =>
    single_mem_closedFace hw
  have hX := closedFace_subset_tetrahedraSpace (faceOfList_mem hm
    (hsm u hu _ (Finset.min'_mem u.1.2 ((listedFamily c).isRelLowerSet_faces u.2.1).1)))
  have hb : ∀ w ∈ s, simplexBarycentre w.1.2 ∈ closedFace (faceOfList c m) := fun w hw =>
    hbary w ▸ foldCoord_mem_faceOfList hsm (hmem w hw)
  obtain ⟨γ, hγ⟩ := exists_isStraight (X := tetrahedraSpace c) ⟨_, hX (hb u hu)⟩
    ⟨_, hX (hb v hv)⟩ (((convex_closedFace _).segment_subset (hb u hu) (hb v hv)).trans hX)
  have hline : ∀ t : unitInterval, (1 - (t : ℝ)) • (Pi.single u 1 : ListedVertex c → ℝ) +
      (t : ℝ) • Pi.single v 1 ∈ closedFace s := fun t =>
    convex_closedFace s (hmem u hu) (hmem v hv) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  have himg : ∀ t : unitInterval, (sideEmb c k (γ t) : ListedVertex c → ℝ) =
      (1 - (t : ℝ)) • Pi.single u 1 + (t : ℝ) • Pi.single v 1 := fun t => by
    refine congrArg Subtype.val (sideEmb_combination k (γ t) _
      (mem_iUnion₂.2 ⟨s, hs, hline t⟩) (fun w hw => hk w ?_) ?_)
    · exact mem_of_mem_closedFace_of_ne_zero (hline t) hw
    · refine (hγ t).trans ?_
      simp only [foldCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [← foldCoord, ← foldCoord, hbary, hbary]
  refine (segVal_eq _ hγ).trans
    ((stepTransport_of_mem_closedFace hs (γ.map (sideEmb c k).continuous)
    (fun t => himg t ▸ hline t) hm hk hsm).trans ?_)
  have hvert : ∀ (z : ListedDouble c) w, (z : ListedVertex c → ℝ) = Pi.single w 1 →
      pointLabel z = vertexLabel w := fun z w e => by
    rw [pointLabel, show z = AbstractSimplicialComplex.vertex _ w from
      Subtype.ext (e.trans (AbstractSimplicialComplex.coe_vertex _ w).symm),
      EdgeGroup.starVertex_vertex]
  rw [hvert _ u (by simpa using himg 0), hvert _ v (by simpa using himg 1)]

theorem exists_vertex (k : Bool) {s : Finset (Fin (c.1 + 1))} (hs : s ∈ (listedFamily c).faces) :
    ∃ v : ListedVertex c, v.1.2 = s ∧ OnSide _ _ k v := by
  by_cases h : s ∈ (sharedFamily c).faces
  · exact ⟨⟨(false, s), hs, fun _ => rfl⟩, rfl, .inl h⟩
  · exact ⟨⟨(k, s), hs, fun h' => absurd h' h⟩, rfl, .inr rfl⟩

/-- **The straight edge on a side goes to its step.** -/
theorem segVal_stepTransport (k : Bool) {a b : ℕ} (hf : inCommonFace c a b = true) :
    segVal ((stepTransport c).comap (sideEmb c k)) (labelPoint c.1 a) (labelPoint c.1 b) =
      stepVal c (k, a, b) := by
  classical
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hf
  let i : Fin (c.1 + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
  let j : Fin (c.1 + 1) := ⟨b, Nat.lt_succ_of_le hb⟩
  have hlm : ∀ {x}, x ∈ ({i, j} : Finset _) → (x : ℕ) ∈ m := fun {x} hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [ham, hbm]
  have hlist : ∀ {s}, s.Nonempty → s ⊆ ({i, j} : Finset _) → s ∈ (listedFamily c).faces :=
    fun hne hsub => ⟨hne, m, hm, fun x hx => hlm (hsub hx)⟩
  have hboth := hlist (Finset.insert_nonempty i {j}) subset_rfl
  obtain ⟨w, hw, hwk⟩ := exists_vertex k hboth
  have half : ∀ x ∈ ({i, j} : Finset _), ∃ u : ListedVertex c, u.1.2 = {x} ∧ OnSide _ _ k u ∧
      ({u, w} : Finset (ListedVertex c)) ∈ (doubleComplex _ _).faces ∧
      (∀ v ∈ ({u, w} : Finset _), OnSide _ _ k v) ∧
      ∀ v ∈ ({u, w} : Finset (ListedVertex c)), ∀ y ∈ v.1.2, (y : ℕ) ∈ faceLabels c m := by
    intro x hx
    obtain ⟨u, hu, huk⟩ := exists_vertex k (hlist (Finset.singleton_nonempty x)
      (Finset.singleton_subset_iff.2 hx))
    have hsub : u.1.2 ⊆ w.1.2 := by rw [hu, hw]; exact Finset.singleton_subset_iff.2 hx
    refine ⟨u, hu, huk, ⟨Finset.insert_nonempty _ _, fun p hp q hq => ?_⟩, fun v hv => ?_,
      fun v hv y hy => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      have hside : ∀ p, p = u ∨ p = w → OnSide _ _ k p := by rintro p (rfl | rfl) <;> assumption
      refine ⟨?_, ?_⟩
      · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        exacts [.inl subset_rfl, .inl hsub, .inr hsub, .inl subset_rfl]
      · rcases hside p hp with h | h
        · exact .inl h
        rcases hside q hq with h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr (h.trans h'.symm))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine mem_faceLabels.2 ⟨Nat.lt_succ_iff.1 y.2, hlm ?_⟩
      rcases hv with rfl | rfl
      exacts [hw ▸ hsub hy, hw ▸ hy]
  obtain ⟨u, hu, -, hus, huk, hum⟩ := half i (by simp)
  obtain ⟨v, hv, -, hvs, hvk, hvm⟩ := half j (by simp)
  have hA := segVal_stepTransport_pair hus (Finset.mem_insert_self u _) (by simp) hm huk hum
    (v := w)
  have hB := segVal_stepTransport_pair hvs (u := w) (v := v) (by simp) (Finset.mem_insert_self v _)
    hm hvk hvm
  have hlu : vertexLabel u = a := by simp [vertexLabel, hu, i]
  have hlv : vertexLabel v = b := by simp [vertexLabel, hv, j]
  have hsingle : ∀ x : Fin (c.1 + 1), simplexBarycentre {x} = labelPoint c.1 x := fun x => by
    funext y
    simp [simplexBarycentre, labelPoint, Fin.ext_iff]
  rw [hlu, hu, hsingle] at hA
  rw [hlv, hv, hsingle] at hB
  have hwl : vertexLabel w ∈ faceLabels c m := by
    obtain ⟨x, hx, e⟩ := vertexLabel_mem w
    exact e ▸ mem_faceLabels.2 ⟨Nat.lt_succ_iff.1 x.2, hlm (hw ▸ hx)⟩
  rw [← segVal_mul (convex_closedFace _) (closedFace_subset_tetrahedraSpace hboth)
    (labelPoint_mem_closedFace (i := i) (by simp)) (b := simplexBarycentre w.1.2)
    (by rw [hw]; exact simplexBarycentre_mem_stdSimplex (Finset.insert_nonempty i {j}))
    (labelPoint_mem_closedFace (i := j) (by simp))]
  exact (congrArg₂ (· * ·) hA hB).trans
    (stepVal_triangle hm k (mem_faceLabels.2 ⟨ha, ham⟩) hwl (mem_faceLabels.2 ⟨hb, hbm⟩))

/-- The side of a point. -/
noncomputable def pointSide (x : ListedDouble c) : Bool :=
  open Classical in if x ∈ doubleSide _ _ false then false else true

/-- The value of the segment from a point to its label. -/
noncomputable def labelSegVal (τ : PathTransport (ListedDouble c) G) (x : ListedDouble c) : G :=
  segVal (τ.comap (sideEmb c (pointSide x))) (foldCoord _ _ x.1) (labelPoint c.1 (pointLabel x))

theorem labelSegVal_eq (τ : PathTransport (ListedDouble c) G) {x : ListedDouble c} {k : Bool}
    (hx : x ∈ doubleSide _ _ k) :
    labelSegVal τ x =
      segVal (τ.comap (sideEmb c k)) (foldCoord _ _ x.1) (labelPoint c.1 (pointLabel x)) := by
  classical
  by_cases hk : pointSide x = k
  · rw [labelSegVal, hk]
  have hall : ∀ v, x.1 v ≠ 0 → v.1.2 ∈ (sharedFamily c).faces := fun v hv => by
    have hside : x ∈ doubleSide _ _ (pointSide x) := by
      unfold pointSide
      split_ifs with h
      exacts [h, (mem_doubleSide_or x).resolve_left h]
    rcases hx v hv with h | h
    · exact h
    rcases hside v hv with h' | h'
    · exact h'
    · exact absurd (h'.symm.trans h) hk
  obtain ⟨t, -, ht, htA⟩ := foldCoord_mem x
  set v := starVertex (doubleComplex (listedFamily c) (sharedFamily c)) x
  obtain ⟨i, hi, hiv⟩ := vertexLabel_mem v
  have hv : 0 < x.1 v := EdgeGroup.mem_openStar_starVertex _ x
  have hit : i ∈ t := by
    by_contra h
    have h0 := ht.2 i h
    simp only [foldCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg
      (nonneg_of_mem_doubleSpace x w)
      (by simp only [simplexBarycentre]; split_ifs <;> positivity)).1 h0 v (Finset.mem_univ v)
    simp [simplexBarycentre, hi, hv.ne', Finset.card_ne_zero_of_mem hi] at h1
  have hlab : labelPoint c.1 (pointLabel x) ∈ closedFace t := by
    rw [pointLabel, ← hiv]
    exact labelPoint_mem_closedFace hit
  exact segVal_side_shared τ (htA hall) ht hlab _ _

/-- **Every transport factors through the steps.** -/
theorem toFun_eq_edgeLift (τ : PathTransport (ListedDouble c) G) {x y : ListedDouble c}
    (γ : Path x y) :
    τ.toFun γ =
      labelSegVal τ x * edgeLift τ ((stepTransport c).toFun γ) * (labelSegVal τ y)⁻¹ := by
  classical
  rw [eq_of_forall_face _ τ
    (((stepTransport c).map (edgeLift τ)).gauge fun z => (labelSegVal τ z)⁻¹)
    (fun s hs {x y} γ hγ => ?_) γ, PathTransport.gauge_toFun, inv_inv]
  · rfl
  obtain ⟨k, hk, m, hm, hsm⟩ := exists_side hs
  rw [PathTransport.gauge_toFun, inv_inv]
  show _ = _ * edgeLift τ ((stepTransport c).toFun γ) * _
  rw [stepTransport_of_mem_closedFace hs γ hγ hm hk hsm]
  have hside : ∀ z : ListedDouble c, (z : ListedVertex c → ℝ) ∈ closedFace s →
      z ∈ doubleSide _ _ k := fun z hz v hv => hk v (mem_of_mem_closedFace_of_ne_zero hz hv)
  have hlab : ∀ z : ListedDouble c, (z : ListedVertex c → ℝ) ∈ closedFace s →
      pointLabel z ∈ faceLabels c m := fun z hz => by
    obtain ⟨i, hi, e⟩ := vertexLabel_mem (starVertex
      (doubleComplex (listedFamily c) (sharedFamily c)) z)
    exact (e.symm ▸ hsm _ (mem_of_mem_closedFace_of_ne_zero hz
      (ne_of_gt (EdgeGroup.mem_openStar_starVertex _ z))) i hi :)
  have hx : (x : ListedVertex c → ℝ) ∈ closedFace s := γ.source ▸ hγ 0
  have hy : (y : ListedVertex c → ℝ) ∈ closedFace s := γ.target ▸ hγ 1
  have hlx := hlab x hx
  have hly := hlab y hy
  rw [edgeLift_stepVal τ (inCommonFace_iff.2 ⟨(mem_faceLabels.1 hlx).1, (mem_faceLabels.1 hly).1,
    m, hm, (mem_faceLabels.1 hlx).2, (mem_faceLabels.1 hly).2⟩),
    labelSegVal_eq τ (hside x hx), labelSegVal_eq τ (hside y hy)]
  have hK := convex_closedFace (faceOfList c m)
  have hX := closedFace_subset_tetrahedraSpace (faceOfList_mem hm hlx)
  have hfx := foldCoord_mem_faceOfList hsm hx
  have hfy := foldCoord_mem_faceOfList hsm hy
  have hLx := labelPoint_mem_faceOfList hlx
  have hLy := labelPoint_mem_faceOfList hly
  rw [edgeVal, segVal_mul hK hX hfx hLx hLy, eq_mul_inv_iff_mul_eq]
  refine (?_ : τ.toFun γ * _ = _)
  have hγ' : τ.toFun γ =
      segVal (τ.comap (sideEmb c k)) (foldCoord _ _ x.1) (foldCoord _ _ y.1) := by
    obtain ⟨δ, hδ⟩ := exists_isStraight (X := tetrahedraSpace c) ⟨_, hX hfx⟩ ⟨_, hX hfy⟩
      ((hK.segment_subset hfx hfy).trans hX)
    let γ' : Path (⟨_, hX hfx⟩ : tetrahedraSpace c) ⟨_, hX hfy⟩ :=
      { toFun := fun t => ⟨foldCoord _ _ (γ t).1, hX (foldCoord_mem_faceOfList hsm (hγ t))⟩
        continuous_toFun :=
          (continuous_foldCoord.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _
        source' := by simp
        target' := by simp }
    refine Eq.trans ?_ (segVal_eq (τ.comap (sideEmb c k)) hδ).symm
    rw [← (τ.comap (sideEmb c k)).map_homotopic (homotopic_of_convex hK hX
      (γ := γ') (δ := δ) (fun t => foldCoord_mem_faceOfList hsm (hγ t))
      fun t => hδ t ▸ hK hfx hfy (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))]
    exact toFun_congr τ fun t => (sideEmb_combination k (γ' t) _ (γ t).2
      (fun v hv => hk v (mem_of_mem_closedFace_of_ne_zero (hγ t) hv)) rfl).symm
  rw [hγ', segVal_mul hK hX hfx hfy hLy]

end NormalSurfaces.Conjugacy
