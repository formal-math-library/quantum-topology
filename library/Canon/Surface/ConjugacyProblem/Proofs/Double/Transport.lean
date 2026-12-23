/-
The group of steps carries the transport of the double of a listed complex.
-/
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic
import Canon.Surface.ConjugacyProblem.Proofs.Double.Listed

/-!
# The steps of the double

The group of steps of a listed complex has a transport on the double that sends the edge from one
label to another on a side to its step.

* `stepVal`, `stepLift`, `comp_stepLift`: the steps and homomorphisms out of their group.
* `eq_of_forall_face`: transports that agree in every closed face are equal.
* `stepTransport`, `segVal_stepTransport`: the transport into the steps.
* `stepTransport_of_mem_closedFace`: its value on a path in a closed face.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 PLEncoding Canon Set
open NormalSurfaces.EdgeGroup (edgeTransport edgeCocycle starVertex Presentation)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- The group of steps. -/
abbrev StepGroup (c : ℕ × List (List ℕ)) : Type := wordGroup (stepRelators c)

/-- The element of a step. -/
def stepVal (c : ℕ × List (List ℕ)) (g : EdgeStep) : StepGroup c :=
  PresentedGroup.of (stepCode g)

theorem wordVal_stepsWord (l : List EdgeStep) :
    wordVal (stepRelators c) (stepsWord l) = (l.map (stepVal c)).prod := by
  induction l with
  | nil => simp [stepsWord, wordVal, ← FreeGroup.one_eq_mk]
  | cons g t ih =>
    rw [List.map_cons, List.prod_cons, ← ih, wordVal, wordVal, stepsWord, List.map_cons]
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
    rfl

/-- The step with a given letter. -/
def stepOf (n : ℕ) : EdgeStep := (n.unpair.1 == 1, n.unpair.2.unpair)

@[simp]
theorem stepOf_stepCode (g : EdgeStep) : stepOf (stepCode g) = g := by
  obtain ⟨k, a, b⟩ := g
  cases k <;> simp [stepOf, stepCode]

theorem stepVal_triangle {m : List ℕ} (hm : m ∈ c.2) (k : Bool) {a b d : ℕ}
    (ha : a ∈ faceLabels c m) (hb : b ∈ faceLabels c m) (hd : d ∈ faceLabels c m) :
    stepVal c (k, a, b) * stepVal c (k, b, d) = stepVal c (k, a, d) := by
  have hr : [(stepCode (k, a, b), true), (stepCode (k, b, d), true),
      (stepCode (k, a, d), false)] ∈ stepRelators c := by
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, ?_⟩)
    have hin : ∀ k, [(stepCode (k, a, b), true), (stepCode (k, b, d), true),
        (stepCode (k, a, d), false)] ∈ faceRelators c k m := fun k =>
      List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨d, hd, rfl⟩⟩⟩
    cases k
    · exact List.mem_append_left _ (hin _)
    · exact List.mem_append_right _ (hin _)
  have h := PresentedGroup.one_of_mem (rels := relatorSet (stepRelators c))
    (List.mem_map.2 ⟨_, hr, rfl⟩)
  rw [← mul_inv_eq_one, mul_assoc]
  exact h

theorem stepVal_shared {a b : ℕ} (hf : inCommonFace c a b = true) (h : isShared c a b = true)
    (k l : Bool) : stepVal c (k, a, b) = stepVal c (l, a, b) := by
  have hr : [(stepCode (true, a, b), true), (stepCode (false, a, b), false)] ∈ stepRelators c := by
    obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 hf
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨b, List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [hf, h]⟩, rfl⟩⟩)
  have e : stepVal c (true, a, b) = stepVal c (false, a, b) := mul_inv_eq_one.1
    (PresentedGroup.one_of_mem (rels := relatorSet (stepRelators c)) (List.mem_map.2 ⟨_, hr, rfl⟩))
  cases k <;> cases l <;> simp [e]

section Lift

variable {H : Type*} [Group H] (f : EdgeStep → H)

/-- The values for a homomorphism out of the steps, one off the steps. -/
def stepFun (c : ℕ × List (List ℕ)) (f : EdgeStep → H) (n : ℕ) : H :=
  bif inCommonFace c (stepOf n).2.1 (stepOf n).2.2 && decide (stepCode (stepOf n) = n) then
    f (stepOf n) else 1

theorem stepFun_stepCode {g : EdgeStep} (hg : inCommonFace c g.2.1 g.2.2 = true) :
    stepFun c f (stepCode g) = f g := by
  simp [stepFun, hg]

variable
  (htri : ∀ m ∈ c.2, ∀ k : Bool, ∀ a ∈ faceLabels c m, ∀ b ∈ faceLabels c m,
    ∀ d ∈ faceLabels c m, f (k, a, b) * f (k, b, d) = f (k, a, d))
  (hshared : ∀ a b, inCommonFace c a b = true → isShared c a b = true →
    f (true, a, b) = f (false, a, b))

include htri hshared in
theorem lift_stepFun : ∀ r ∈ relatorSet (stepRelators c),
    FreeGroup.lift (stepFun c f) r = 1 := by
  rintro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨m, hm, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨k, hw⟩ : ∃ k, w ∈ faceRelators c k m := by
      rcases List.mem_append.1 hw with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨b, hb, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
    have hf : ∀ {x y}, x ∈ faceLabels c m → y ∈ faceLabels c m → inCommonFace c x y = true :=
      fun hx hy => inCommonFace_iff.2 ⟨(mem_faceLabels.1 hx).1, (mem_faceLabels.1 hy).1, m, hm,
        (mem_faceLabels.1 hx).2, (mem_faceLabels.1 hy).2⟩
    simp only [FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      cond_true, cond_false, mul_one]
    rw [stepFun_stepCode f (g := (k, a, b)) (hf ha hb), stepFun_stepCode f (g := (k, b, d))
      (hf hb hd), stepFun_stepCode f (g := (k, a, d)) (hf ha hd), ← mul_assoc,
      htri m hm k a ha b hb d hd, mul_inv_cancel]
  · obtain ⟨a, -, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
    simp only [List.mem_filter, Bool.and_eq_true] at hb
    simp only [FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      cond_true, cond_false, mul_one]
    rw [stepFun_stepCode f (g := (true, a, b)) hb.2.1, stepFun_stepCode f (g := (false, a, b))
      hb.2.1, hshared a b hb.2.1 hb.2.2, mul_inv_cancel]

/-- A homomorphism out of the steps. -/
def stepLift : StepGroup c →* H :=
  PresentedGroup.toGroup (lift_stepFun f htri hshared)

theorem stepLift_stepVal {g : EdgeStep} (hg : inCommonFace c g.2.1 g.2.2 = true) :
    stepLift f htri hshared (stepVal c g) = f g :=
  (PresentedGroup.toGroup.of _).trans (stepFun_stepCode f hg)

theorem comp_stepLift {K : Type*} [Group K] (Φ : H →* K) (f' : EdgeStep → K)
    (htri' : ∀ m ∈ c.2, ∀ k : Bool, ∀ a ∈ faceLabels c m, ∀ b ∈ faceLabels c m,
      ∀ d ∈ faceLabels c m, f' (k, a, b) * f' (k, b, d) = f' (k, a, d))
    (hshared' : ∀ a b, inCommonFace c a b = true → isShared c a b = true →
      f' (true, a, b) = f' (false, a, b))
    (h : ∀ g : EdgeStep, inCommonFace c g.2.1 g.2.2 = true → Φ (f g) = f' g) :
    Φ.comp (stepLift f htri hshared) = stepLift f' htri' hshared' := by
  refine PresentedGroup.ext fun n => ?_
  simp only [MonoidHom.comp_apply, stepLift, PresentedGroup.toGroup.of, stepFun]
  cases hb : (inCommonFace c (stepOf n).2.1 (stepOf n).2.2 && decide (stepCode (stepOf n) = n))
  · simp
  · exact h _ (Bool.and_eq_true_iff.1 hb).1

end Lift

/-- Transports that agree on the paths in each closed face are equal. -/
theorem eq_of_forall_face {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) {G : Type*}
    [Group G] (τ τ' : PathTransport K.stdRealization G)
    (h : ∀ s ∈ K.faces, ∀ {x y : K.stdRealization} (γ : Path x y),
      (∀ t, (γ t : ι → ℝ) ∈ closedFace s) → τ.toFun γ = τ'.toFun γ)
    {x y : K.stdRealization} (γ : Path x y) : τ.toFun γ = τ'.toFun γ := by
  classical
  refine τ.eq_of_forall_nhds τ' (fun z => ?_) γ
  obtain ⟨j, hj⟩ := K.exists_mem_openStar z
  refine ⟨_, (K.isOpen_openStar j).mem_nhds hj, fun a b δ hδ => ?_⟩
  have hline : ∀ (w : K.stdRealization) (hw : w ∈ K.openStarB j),
      τ.toFun (K.linePath w (K.vertex j) (K.lineMap_vertex_mem_realization hw)) =
        τ'.toFun (K.linePath w (K.vertex j) (K.lineMap_vertex_mem_realization hw)) := by
    intro w hw
    obtain ⟨s, hs, hws, hjs⟩ := K.exists_face_of_mem_openStar hw
    refine h s hs _ fun t => ?_
    rw [K.linePath_apply]
    exact convex_closedFace s hws hjs (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have ha : a ∈ K.openStarB j := δ.source ▸ hδ 0
  have hb : b ∈ K.openStarB j := δ.target ▸ hδ 1
  have t₁ := K.map_mul_linePath_vertex τ δ hδ (K.lineMap_vertex_mem_realization ha)
    (K.lineMap_vertex_mem_realization hb)
  have t₂ := K.map_mul_linePath_vertex τ' δ hδ (K.lineMap_vertex_mem_realization ha)
    (K.lineMap_vertex_mem_realization hb)
  rw [hline a ha, hline b hb, ← t₂] at t₁
  exact mul_right_cancel t₁

/-- The label of a vertex of the double: the least of its face. -/
def vertexLabel (v : ListedVertex c) : ℕ :=
  (v.1.2.min' ((listedFamily c).isRelLowerSet_faces v.2.1).1 : Fin (c.1 + 1))

/-- The side of the larger of two vertices of a chain. -/
noncomputable def pairSide (u v : ListedVertex c) : Bool :=
  open Classical in if u.1.2 ∈ (sharedFamily c).faces then v.1.1 else u.1.1

theorem vertexLabel_mem (v : ListedVertex c) :
    ∃ i ∈ v.1.2, (i : ℕ) = vertexLabel v :=
  ⟨_, Finset.min'_mem _ _, rfl⟩

/-- In a face of the double all vertices lie on one side and all labels in one simplex. -/
theorem exists_side {s : Finset (ListedVertex c)}
    (hs : s ∈ (doubleComplex (listedFamily c) (sharedFamily c)).faces) :
    ∃ k : Bool, (∀ v ∈ s, OnSide _ _ k v) ∧
      ∃ m ∈ c.2, ∀ v ∈ s, ∀ x ∈ v.1.2, (x : ℕ) ∈ faceLabels c m := by
  classical
  obtain ⟨t, ht, hmax⟩ := exists_forall_subset_of_chain (F := fun v : ListedVertex c => v.1.2) hs.1
    fun u hu v hv => (hs.2 u hu v hv).1
  obtain ⟨-, m, hm, htm⟩ := t.2.1
  refine ⟨t.1.1, fun v hv => ?_, m, hm, fun v hv x hx =>
    mem_faceLabels.2 ⟨Nat.lt_succ_iff.1 x.2, htm x (hmax v hv hx)⟩⟩
  rcases (hs.2 v hv t ht).2 with h | h | h
  · exact .inl h
  · exact .inl ((sharedFamily c).isRelLowerSet_faces h |>.2 (hmax v hv)
      ((listedFamily c).isRelLowerSet_faces v.2.1).1)
  · exact .inr h

/-- On one side the step between two labels does not depend on how the side is read. -/
theorem stepVal_pairSide {u v : ListedVertex c} {k : Bool} {m : List ℕ} (hm : m ∈ c.2)
    (hu : OnSide _ _ k u) (hv : OnSide _ _ k v)
    (huv : u.1.2 ⊆ v.1.2 ∨ v.1.2 ⊆ u.1.2)
    (hum : vertexLabel u ∈ faceLabels c m) (hvm : vertexLabel v ∈ faceLabels c m) :
    stepVal c (pairSide u v, vertexLabel u, vertexLabel v) =
      stepVal c (k, vertexLabel u, vertexLabel v) := by
  classical
  have hf : inCommonFace c (vertexLabel u) (vertexLabel v) = true :=
    inCommonFace_iff.2 ⟨(mem_faceLabels.1 hum).1, (mem_faceLabels.1 hvm).1, m, hm,
      (mem_faceLabels.1 hum).2, (mem_faceLabels.1 hvm).2⟩
  unfold pairSide
  split_ifs with h
  · by_cases h' : v.1.2 ∈ (sharedFamily c).faces
    · obtain ⟨i, hi, hiu⟩ := vertexLabel_mem u
      obtain ⟨j, hj, hjv⟩ := vertexLabel_mem v
      refine stepVal_shared hf ?_ _ _
      rw [← hiu, ← hjv]
      rcases huv with h'' | h''
      exacts [isShared_of_mem h' (h'' hi) hj, isShared_of_mem h hi (h'' hj)]
    · rw [hv.resolve_left h']
  · rw [hu.resolve_left h]

/-- The value of a pair of vertices in the steps. -/
noncomputable def pairVal (u v : ListedVertex c) : StepGroup c :=
  open Classical in
  if {u, v} ∈ (doubleComplex (listedFamily c) (sharedFamily c)).faces then
    stepVal c (pairSide u v, vertexLabel u, vertexLabel v)
  else 1

theorem pairVal_eq {s : Finset (ListedVertex c)}
    (hs : s ∈ (doubleComplex (listedFamily c) (sharedFamily c)).faces) {u v : ListedVertex c}
    (hu : u ∈ s) (hv : v ∈ s) {k : Bool} {m : List ℕ} (hm : m ∈ c.2)
    (hk : ∀ v ∈ s, OnSide _ _ k v) (hsm : ∀ v ∈ s, ∀ x ∈ v.1.2, (x : ℕ) ∈ faceLabels c m) :
    pairVal u v = stepVal c (k, vertexLabel u, vertexLabel v) := by
  classical
  have hlab : ∀ {w}, w ∈ s → vertexLabel w ∈ faceLabels c m := fun {w} hw => by
    obtain ⟨i, hi, e⟩ := vertexLabel_mem w
    exact e ▸ hsm w hw i hi
  rw [pairVal, if_pos (((doubleComplex _ _).isRelLowerSet_faces hs).2
    (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _))]
  exact stepVal_pairSide hm (hk u hu) (hk v hv) (hs.2 u hu v hv).1 (hlab hu) (hlab hv)

theorem lift_pairVal : ∀ r ∈ EdgeGroup.edgeRels (doubleComplex (listedFamily c) (sharedFamily c)),
    FreeGroup.lift (fun p => pairVal p.1 p.2) r = 1 := by
  classical
  rintro _ (⟨u, v, rfl, hno⟩ | ⟨u, v, w, rfl, s, hs, hu, hv, hw⟩)
  · rw [FreeGroup.lift_apply_of, pairVal,
      if_neg fun h => hno ⟨_, h, by simp, by simp⟩]
  · obtain ⟨k, hk, m, hm, hsm⟩ := exists_side hs
    have hlab : ∀ {x}, x ∈ s → vertexLabel x ∈ faceLabels c m := fun {x} hx => by
      obtain ⟨i, hi, e⟩ := vertexLabel_mem x
      exact e ▸ hsm x hx i hi
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [pairVal_eq hs hu hv hm hk hsm, pairVal_eq hs hv hw hm hk hsm,
      pairVal_eq hs hu hw hm hk hsm, stepVal_triangle hm k (hlab hu) (hlab hv) (hlab hw),
      mul_inv_cancel]

/-- The edge group of the double onto the steps. -/
noncomputable def toSteps :
    Presentation (doubleComplex (listedFamily c) (sharedFamily c)) →* StepGroup c :=
  PresentedGroup.toGroup lift_pairVal

/-- The transport of the double into the steps. -/
noncomputable def stepTransport (c : ℕ × List (List ℕ)) :
    PathTransport (ListedDouble c) (StepGroup c) :=
  (edgeTransport _).map toSteps

/-- The label of a point of the double. -/
noncomputable def pointLabel (y : ListedDouble c) : ℕ :=
  vertexLabel (starVertex (doubleComplex (listedFamily c) (sharedFamily c)) y)

/-- A path in a closed face goes to the step between the labels of its ends. -/
theorem stepTransport_of_mem_closedFace {s : Finset (ListedVertex c)}
    (hs : s ∈ (doubleComplex (listedFamily c) (sharedFamily c)).faces) {x y : ListedDouble c}
    (γ : Path x y) (hγ : ∀ t, (γ t : ListedVertex c → ℝ) ∈ closedFace s) {k : Bool} {m : List ℕ}
    (hm : m ∈ c.2) (hk : ∀ v ∈ s, OnSide _ _ k v)
    (hsm : ∀ v ∈ s, ∀ x ∈ v.1.2, (x : ℕ) ∈ faceLabels c m) :
    (stepTransport c).toFun γ = stepVal c (k, pointLabel x, pointLabel y) := by
  have hstar : ∀ z : ListedDouble c, (z : ListedVertex c → ℝ) ∈ closedFace s →
      starVertex (doubleComplex (listedFamily c) (sharedFamily c)) z ∈ s := fun z hz =>
    mem_of_mem_closedFace_of_ne_zero hz (ne_of_gt (EdgeGroup.mem_openStar_starVertex _ z))
  show toSteps ((edgeTransport _).toFun γ) = _
  rw [EdgeGroup.edgeTransport_of_mem_closedFace _ hs γ hγ]
  exact (PresentedGroup.toGroup.of _).trans (pairVal_eq hs (hstar x (γ.source ▸ hγ 0))
    (hstar y (γ.target ▸ hγ 1)) hm hk hsm)

end NormalSurfaces.Conjugacy
