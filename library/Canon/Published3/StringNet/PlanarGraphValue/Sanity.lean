import Canon.BordismPresentation.StringNet.Witnesses.TriangleValue
import Canon.Lemmas.Links3.StringNet.PlanarCircle
import Canon.Lemmas.Links3.StringNet.PlanarGraphValue
import Canon.Published3.StringNet.PlanarGraphValue
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the values of coloured planar graphs

* A vertex that only has legs has its colour as value, and two such vertices that are joined by an
  edge have the composition of their colours as value.  The legs are the half-edges without another
  half.
* An isolated vertex has its colour as the only value.
* A circle has as value the dimension of its colour, with one vertex on it or with two.
* In a spherical category a circle with one vertex of any colour has only one value.
* The value of a circle that is drawn in the plane is its value by straight cuts.
* The value of a theta graph is the pairing of the colours of its vertices.
* The value of a disjoint union is the product of the values.
* A graph with one vertex and two loops that cross at it, which is drawn on the torus, has no value.
-/

namespace Published3.PlanarGraph.Sanity

open CategoryTheory MonoidalCategory BordismPresentation.StringNet Autonomous

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {κ : Type w} {F : κ → C}

/-- The evaluation of a colour after its coevaluation is the right trace of the identity. -/
theorem turnOn_removeLine (X : C) :
    turnOn (X, true) ≫ removeLine [] [] (m := [(X, true), (X, false)]) (turnOff (X, true)) =
      PivotalCategoryB.rightTrace (𝟙 X) := by
  simp only [removeLine, turnOn, turnOff]
  dsimp only [lineObj, List.cons_append, List.nil_append, listObj, _root_.StringNet.signed, appIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [_root_.StringNet.signed]
  simp only [PivotalCategoryB.rightTrace, Category.id_comp, Category.assoc]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  calc _ = η_ X Xᘁ ⊗≫
      ((PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by monoidal
    _ = _ := by monoidal

/-- The circle of the edge `e`, with one vertex coloured by the coevaluation, has as value the right
trace of the identity of its colour. -/
theorem hasValue_circle (e : κ) :
    HasValue [(⟨[(e, true), (e, false)], turnOn (F e, true)⟩ : Vertex F)]
      ⟨[], PivotalCategoryB.rightTrace (𝟙 (F e))⟩ := by
  have h1 := HasValue.isolated (F := F) (PivotalCategoryB.rightTrace (𝟙 (F e))) .empty
  rw [Category.comp_id] at h1
  refine HasValue.loop (F := F) [] (e, true) [] (turnOn (F e, true)) ?_
  have h2 : Vertex.eraseLoop (F := F) [] (e, true) [] (turnOn (F e, true)) =
      ⟨[], PivotalCategoryB.rightTrace (𝟙 (F e))⟩ := by
    rw [← turnOn_removeLine]
    simp [Vertex.eraseLoop]
    rfl
  rwa [h2]

/-- In a spherical category a circle with one vertex has only one value, the evaluation of the
colour of the vertex. -/
theorem hasValue_circle_unique [IsSpherical C] (e : κ)
    (c : 𝟙_ C ⟶ lineObj ([(e, true), (e, false)].map (outgoing F))) (z : 𝟙_ C ⟶ 𝟙_ C) :
    HasValue [(⟨_, c⟩ : Vertex F)] ⟨[], z⟩ ↔ z = c ≫ turnOff (F e, true) :=
  hasValue_circle_iff (e, true) c z

/-- The circle that is drawn as a triangle in the plane has the same value by contractions and by
straight cuts. -/
theorem hasValue_triangle [IsSpherical C] (X : C) {z : 𝟙_ C ⟶ 𝟙_ C}
    (h : HasValue [(⟨(Triangle.data X).halfEdges (0 : Fin 1),
      (Triangle.data X).vertexColour (0 : Fin 1)⟩ : Vertex (Triangle.data X).colour)] ⟨[], z⟩) :
    BordismPresentation.StringNet.HasValue (Triangle.data X) id unitSquare [] z := by
  have h1 := (hasValue_circle_iff (F := fun _ : Fin 1 => X) (0, true) (turnOn (X, true)) z).1 h
  have h2 := (hasValue_circle_iff (F := fun _ : Fin 1 => X) (0, true) (turnOn (X, true)) _).1
    (hasValue_circle (F := fun _ : Fin 1 => X) 0)
  rw [h1, ← h2]
  exact Triangle.hasValue_square X

/-- A circle of the colour `X` with two vertices, both coloured by the coevaluation, has the same
value. -/
theorem hasValue_circle_two (X : C) :
    HasValue (F := fun _ : Bool => X) [⟨[(true, true), (false, false)], turnOn (X, true)⟩,
      ⟨[(false, true), (true, false)], turnOn (X, true)⟩]
        ⟨[], PivotalCategoryB.rightTrace (𝟙 X)⟩ := by
  refine HasValue.join (F := fun _ : Bool => X) [(true, true)] (false, false) [(true, false)]
    (turnOn (X, true)) (turnOn (X, true)) ?_
  have h : Vertex.join (F := fun _ : Bool => X) [(true, true)] (false, false) [(true, false)]
      (turnOn (X, true)) (turnOn (X, true)) =
        ⟨[(true, true), (true, false)], turnOn (X, true)⟩ := by
    simp only [Vertex.join]
    congr 1
    refine Eq.trans ?_ (glueLines_zigzag X)
    simp
    rfl
  rw [h]
  exact hasValue_circle (F := fun _ : Bool => X) true

/-- The value of a theta graph is the pairing of the colours of its two vertices. -/
theorem hasValue_theta (F : Fin 3 → C)
    (c : 𝟙_ C ⟶ lineObj ([(0, true), (1, true), (2, true)].map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj ([(2, false), (1, false), (0, false)].map (outgoing F))) :
    HasValue [(⟨_, c⟩ : Vertex F), ⟨_, d⟩]
      ⟨[], glueLines [] [(F 0, true), (F 1, true), (F 2, true)] [] c d⟩ := by
  refine HasValue.glue [(0, true), (1, true)] (2, true) [] [] c d ?_
  have h := HasValue.isolated (F := F)
    (glueLines [] [(F 0, true), (F 1, true), (F 2, true)] [] c d) .empty
  rw [Category.comp_id] at h
  convert h using 2
  simp only [castLine, eqToHom_refl, Category.comp_id]
  exact congrArg (fun x => (⟨[], glueLines [] [(F 0, true), (F 1, true), (F 2, true)] [] c x⟩ :
    Vertex F)) (Category.comp_id d)

/-- The value of a disjoint union is the product of the values. -/
theorem hasValue_append {S T : List (Vertex F)} {z w : 𝟙_ C ⟶ 𝟙_ C} (hS : HasValue S ⟨[], z⟩)
    (hT : HasValue T ⟨[], w⟩) : HasValue (S ++ T) ⟨[], z ≫ w⟩ :=
  hS.append hT

/-- An isolated vertex has its colour as the only value. -/
theorem hasValue_isolated_iff (c z : 𝟙_ C ⟶ 𝟙_ C) :
    HasValue [(⟨[], c⟩ : Vertex F)] ⟨[], z⟩ ↔ z = c := by
  let P (S : List (Vertex F)) (z : 𝟙_ C ⟶ 𝟙_ C) : Prop :=
    (S = [] → z = 𝟙 _) ∧ ∀ c, S = [⟨[], c⟩] → z = c
  have h {S : List (Vertex F)} {z : 𝟙_ C ⟶ 𝟙_ C} (hS : HasValue S ⟨[], z⟩) : P S z := by
    refine HasValue.induction_closed (P := P) (by simp [P]) (fun d _ ih => ?_) (fun h _ ih => ?_)
      (by simp [P]) (by simp [P]) (by simp [P]) hS
    · refine ⟨by simp, fun c hc => ?_⟩
      obtain ⟨h1, rfl⟩ := List.cons_eq_cons.1 hc
      rw [ih.1 rfl, Category.comp_id]
      simpa using h1
    · refine ⟨fun hT => ih.1 ?_, fun c hT => ih.2 c ?_⟩
      · subst hT; exact List.perm_nil.1 h
      · subst hT; exact List.perm_singleton.1 h
  refine ⟨fun h1 => (h h1).2 c rfl, ?_⟩
  rintro rfl
  simpa using HasValue.isolated (F := F) z .empty

/-- The circle of two edges has a value when the two words begin at opposite ends. -/
theorem exists_hasValue_circle (F : Bool → C)
    (c : 𝟙_ C ⟶ lineObj ([(true, true), (false, false)].map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj ([(true, false), (false, true)].map (outgoing F))) :
    ∃ z, HasValue [(⟨_, c⟩ : Vertex F), ⟨_, d⟩] ⟨[], z⟩ := by
  refine ⟨_, .rotate (true, true) [(false, false)] c (.join [(false, false)] (true, true)
    [(false, true)] _ d (.loop [] (false, false) [] _ (.isolated _ .empty)))⟩

/-- No two neighbours of the word of two crossing loops belong to one edge. -/
theorem not_isRotated_torus (e f : κ) (hef : e ≠ f) (U : List (κ × Bool)) (a : κ × Bool)
    (W : List (κ × Bool)) :
    ¬ (U ++ a :: otherHalf a :: W).IsRotated [(e, true), (f, true), (e, false), (f, false)] := by
  intro h
  obtain ⟨n, hn, h⟩ := List.isRotated_iff_mod.1 h.symm
  have h4 : U.length + (W.length + 2) = 4 := by simpa using congrArg List.length h.symm
  obtain ⟨x, b⟩ := a
  replace hn : n ≤ 4 := hn
  interval_cases n <;> rcases U with _ | ⟨u, _ | ⟨u', _ | ⟨u'', U⟩⟩⟩ <;>
    simp [List.rotate] at h h4 <;> simp_all <;> omega

/-- A vertex with two loops that cross at it, as on the torus, has no value. -/
theorem not_hasValue_torus (e f : κ) (hef : e ≠ f)
    (c : 𝟙_ C ⟶ lineObj ([(e, true), (f, true), (e, false), (f, false)].map (outgoing F)))
    (w : Vertex F) : ¬ HasValue [(⟨_, c⟩ : Vertex F)] w := by
  have h : ∀ {S : List (Vertex F)} {w : Vertex F}, HasValue S w → ∀ v : Vertex F, S = [v] →
      ¬ v.1.IsRotated [(e, true), (f, true), (e, false), (f, false)] := by
    intro S w h
    induction h with
    | empty => simp
    | insert U V W c d hV _ ih =>
      rintro v hv h
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hv
      refine hV (e, true) (h.mem_iff.2 (by simp)) ?_
      exact List.mem_append_right U (List.mem_append_left W (h.mem_iff.2 (by simp)))
    | perm h _ ih =>
      rintro v rfl
      exact ih v (List.perm_singleton.1 h)
    | rotate a L c _ ih =>
      rintro v hv h
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hv
      exact ih _ rfl ((List.isRotated_concat a L).trans h)
    | join U a W c d _ ih => simp
    | loop U a W c _ ih =>
      rintro v hv
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hv
      exact not_isRotated_torus e f hef U a W
  exact fun h1 => h h1 _ rfl (List.IsRotated.refl _)

/-! ### Graphs with legs -/

/-- A single vertex that only has legs has its colour as value: this is condition (2) of Theorem
2.3. -/
theorem hasValue_vertex (v : Vertex F) (hv : ∀ a ∈ v.1, otherHalf a ∉ v.1) : HasValue [v] v := by
  obtain ⟨V, d⟩ := v
  have h := HasValue.insert (F := F) [] V [] (𝟙 (𝟙_ C)) d (by simpa using hv) .empty
  have e : Vertex.insert (F := F) [] V [] (𝟙 (𝟙_ C)) d = ⟨V, d⟩ := by
    refine Eq.trans ?_ (vertex_cast (F := F) (List.append_nil V).symm d)
    refine congrArg (fun x => (⟨V ++ [], x⟩ : Vertex F)) ?_
    change 𝟙 _ ≫ 𝟙 _ ≫ insertLine [] [] d ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    conv_rhs => rw [← insertLine_nil d]
    rw [Category.assoc, eqToHom_trans]
  exact e ▸ h

/-- Two vertices with legs that are joined by an edge have as value the composition of their colours
along this edge. -/
theorem hasValue_edge (U : List (κ × Bool)) (a : κ × Bool) (W : List (κ × Bool))
    (c : 𝟙_ C ⟶ lineObj ((U ++ [a]).map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj ((otherHalf a :: W).map (outgoing F)))
    (h : ∀ b ∈ U ++ W, otherHalf b ∉ U ++ W) :
    HasValue [(⟨_, c⟩ : Vertex F), ⟨_, d⟩] (Vertex.join U a W c d) :=
  .join U a W c d (hasValue_vertex _ h)

/-- A vertex with one leg can stand between the two legs of another one. -/
theorem exists_hasValue_between (F : Fin 3 → C)
    (c : 𝟙_ C ⟶ lineObj ([(0, true), (2, true)].map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj ([(1, true)].map (outgoing F))) :
    ∃ z, HasValue [(⟨_, d⟩ : Vertex F), ⟨_, c⟩] ⟨[(0, true), (1, true), (2, true)], z⟩ :=
  ⟨_, .insert [(0, true)] [(1, true)] [(2, true)] c d (by decide)
    (hasValue_vertex ⟨[(0, true), (2, true)], c⟩ (by simp [otherHalf]))⟩

/-- The legs of a graph are half-edges without other halves. -/
theorem otherHalf_notMem {S : List (Vertex F)} {v : Vertex F} (h : HasValue S v) :
    ∀ a ∈ v.1, otherHalf a ∉ v.1 := by
  induction h with
  | empty => simp
  | insert U V W c d hV _ ih =>
    intro a ha h
    replace ha : a ∈ U ++ (V ++ W) := ha
    replace h : otherHalf a ∈ U ++ (V ++ W) := h
    by_cases h1 : a ∈ V
    · exact hV a h1 h
    by_cases h2 : otherHalf a ∈ V
    · have h3 := hV _ h2
      rw [show otherHalf (otherHalf a) = a by simp [otherHalf]] at h3
      exact h3 ha
    · refine ih a ?_ ?_ <;> simp_all only [List.mem_append, false_or]
  | perm _ _ ih => exact ih
  | rotate a L c _ ih => exact ih
  | join U a W c d _ ih => exact ih
  | loop U a W c _ ih => exact ih

/-- All half-edges that are not legs belong to edges. -/
theorem exists_perm_legs {S : List (Vertex F)} {v : Vertex F} (h : HasValue S v) :
    ∃ E : List (κ × Bool), (S.flatMap Sigma.fst).Perm (v.1 ++ (E ++ E.map otherHalf)) := by
  classical
  induction h with
  | empty => exact ⟨[], by simp⟩
  | insert U V W c d _ _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E, List.perm_iff_count.2 fun x => ?_⟩
    have := hE.count_eq x
    simp [Vertex.insert, List.count_append] at this ⊢
    omega
  | perm h _ ih =>
    obtain ⟨E, hE⟩ := ih
    exact ⟨E, (h.flatMap_right _).symm.trans hE⟩
  | rotate a L c _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E, .trans (List.Perm.append_right _ ?_) hE⟩
    exact (List.perm_append_singleton a L).symm
  | join U a W c d _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨a :: E, List.perm_iff_count.2 fun x => ?_⟩
    have := hE.count_eq x
    simp [Vertex.join, List.count_append, List.count_cons] at this ⊢
    omega
  | loop U a W c _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨a :: E, List.perm_iff_count.2 fun x => ?_⟩
    have := hE.count_eq x
    simp [Vertex.eraseLoop, List.count_append, List.count_cons] at this ⊢
    omega

end Published3.PlanarGraph.Sanity
