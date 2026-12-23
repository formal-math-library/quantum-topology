/-
Tests for `Surface.IdealTriangulation.Gluing` and `Surface.IdealTriangulation.SelfGluing`.
-/
import Canon.QuantumTrace.Gluing
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.EdgeForm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for gluings of ideal triangulations

## Gluing two surfaces

Properties of a gluing of two triangulated surfaces along a boundary edge of each: the counts of
faces and edges, the fate of the boundary edges, the additivity of the edge form, and the
topology of the two inclusions (continuous, injective, jointly a quotient map, meeting exactly
along the glued edge, where they identify the two sides with opposite directions), the
comparison with `Surface.IdealTriangulation.SelfGluing` (gluing two surfaces is gluing their
disjoint union to itself along an edge of each), the existence of the glued surface for any
boundary edge of each surface and its uniqueness up to homeomorphism.  Examples: the square cut
by a diagonal is two triangles glued along a side, and also two disjoint triangles glued to
themselves; the pentagon is a square glued to a triangle.  Non-examples: a triangle, two
disjoint triangles and two triangles with two common sides are not two triangles glued along
one side.

## Gluing a surface to itself

Properties of a gluing of a triangulated surface to itself along two distinct boundary edges:
the counts of faces and edges, the fate of the boundary edges, the invariance of the edge form,
and the topology of the quotient map (continuous, surjective, a quotient map, identifying
exactly the points of the two glued edges that correspond with opposite directions), the
existence of the glued surface for any two distinct boundary edges and its uniqueness up to
homeomorphism.  Examples: a triangle with two sides glued to each other, and the once-punctured
torus obtained from the square by gluing its opposite sides in two steps.  Non-examples: the
identity of a triangle, and a map that forgets a face.
-/

namespace Surface.IdealTriangulation.GluingSanity

open Topology

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-! ### Faces and edges -/

/-- The two glued edges become the same edge of the glued triangulation. -/
theorem edgeMap₁_edge₁ (G : Gluing T₁ T₂ T) : G.edgeMap₁ G.edge₁ = G.edgeMap₂ G.edge₂ :=
  (G.edgeMap_eq_iff _ _).2 ⟨rfl, rfl⟩

/-- Different faces of the first surface stay different. -/
theorem faceMap₁_injective (G : Gluing T₁ T₂ T) : Function.Injective G.faceMap₁ :=
  fun a b h => Sum.inl_injective (G.faceMap_bijective.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) h)

/-- Different faces of the second surface stay different. -/
theorem faceMap₂_injective (G : Gluing T₁ T₂ T) : Function.Injective G.faceMap₂ :=
  fun a b h => Sum.inr_injective (G.faceMap_bijective.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) h)

/-- A face of the first surface and a face of the second one are different faces of the glued
surface. -/
theorem faceMap₁_ne_faceMap₂ (G : Gluing T₁ T₂ T) (f₁ : F₁) (f₂ : F₂) :
    G.faceMap₁ f₁ ≠ G.faceMap₂ f₂ :=
  fun h => Sum.inl_ne_inr (G.faceMap_bijective.1 (a₁ := Sum.inl f₁) (a₂ := Sum.inr f₂) h)

/-- Every face of the glued surface comes from one of the two surfaces. -/
theorem exists_faceMap (G : Gluing T₁ T₂ T) (f : F) :
    (∃ f₁, G.faceMap₁ f₁ = f) ∨ ∃ f₂, G.faceMap₂ f₂ = f := by
  obtain ⟨x | x, hx⟩ := G.faceMap_bijective.2 f
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, hx⟩

/-- Every edge of the glued surface comes from one of the two surfaces. -/
theorem exists_edgeMap (G : Gluing T₁ T₂ T) (e : E) :
    (∃ a, G.edgeMap₁ a = e) ∨ ∃ b, G.edgeMap₂ b = e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
  · exact Or.inl ⟨_, (G.side_faceMap₁ f₁ k).symm⟩
  · exact Or.inr ⟨_, (G.side_faceMap₂ f₂ k).symm⟩

/-- The glued surface has as many faces as the two surfaces together. -/
theorem card_face (G : Gluing T₁ T₂ T) : Nat.card F = Nat.card F₁ + Nat.card F₂ := by
  have := T₁.finite_faces
  have := T₂.finite_faces
  rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective _ G.faceMap_bijective)]

/-- A triangulation has finitely many edges. -/
theorem finite_edge {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
    (T : IdealTriangulation S F E) : Finite E := by
  have := T.finite_faces
  exact Finite.of_surjective (fun p : F × Fin 3 => T.side p.1 p.2) fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨(f, k), h⟩

/-- The glued surface has one edge less than the two surfaces together: the two glued edges have
become one. -/
theorem card_edge (G : Gluing T₁ T₂ T) : Nat.card E + 1 = Nat.card E₁ + Nat.card E₂ := by
  classical
  have := finite_edge T₁
  have := finite_edge T₂
  have hg : Function.Bijective
      (Sum.elim G.edgeMap₁ fun b : {b : E₂ // b ≠ G.edge₂} => G.edgeMap₂ b) := by
    constructor
    · rintro (a | b) (a' | b') h
      · exact congrArg _ (G.edgeMap₁_injective h)
      · exact absurd ((G.edgeMap_eq_iff _ _).1 h).2 b'.2
      · exact absurd ((G.edgeMap_eq_iff _ _).1 h.symm).2 b.2
      · exact congrArg _ (Subtype.ext (G.edgeMap₂_injective h))
    · intro e
      rcases exists_edgeMap G e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
      · by_cases hb : b = G.edge₂
        · exact ⟨Sum.inl G.edge₁, by rw [hb]; exact edgeMap₁_edge₁ G⟩
        · exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hg), Nat.card_sum, add_assoc,
    ← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe G.edge₂)]

/-- The glued edge is an interior edge of the glued triangulation. -/
theorem not_isBoundaryEdge_glued (G : Gluing T₁ T₂ T) :
    ¬ T.IsBoundaryEdge (G.edgeMap₁ G.edge₁) := by
  intro h
  obtain ⟨⟨f₁, k₁⟩, h₁⟩ := G.isBoundaryEdge₁.exists
  obtain ⟨⟨f₂, k₂⟩, h₂⟩ := G.isBoundaryEdge₂.exists
  have e₁ : T.side (G.faceMap₁ f₁) k₁ = G.edgeMap₁ G.edge₁ := by
    rw [G.side_faceMap₁]; exact congrArg _ h₁
  have e₂ : T.side (G.faceMap₂ f₂) k₂ = G.edgeMap₁ G.edge₁ := by
    rw [G.side_faceMap₂, edgeMap₁_edge₁]; exact congrArg _ h₂
  have := h.unique (y₁ := (G.faceMap₁ f₁, k₁)) (y₂ := (G.faceMap₂ f₂, k₂)) e₁ e₂
  exact faceMap₁_ne_faceMap₂ G f₁ f₂ (congrArg Prod.fst this)

/-- An edge of the first surface is a boundary edge of the glued surface exactly when it is a
boundary edge of the first surface other than the glued one. -/
theorem isBoundaryEdge_edgeMap₁_iff (G : Gluing T₁ T₂ T) (a : E₁) :
    T.IsBoundaryEdge (G.edgeMap₁ a) ↔ T₁.IsBoundaryEdge a ∧ a ≠ G.edge₁ := by
  constructor
  · intro h
    refine ⟨?_, fun ha => not_isBoundaryEdge_glued G (ha ▸ h)⟩
    obtain ⟨f, k, hfk⟩ := T₁.side_surjective a
    refine ⟨(f, k), hfk, fun q hq => ?_⟩
    have e₁ : T.side (G.faceMap₁ f) k = G.edgeMap₁ a := by
      rw [G.side_faceMap₁]; exact congrArg _ hfk
    have e₂ : T.side (G.faceMap₁ q.1) q.2 = G.edgeMap₁ a := by
      rw [G.side_faceMap₁]; exact congrArg _ hq
    have := h.unique (y₁ := (G.faceMap₁ q.1, q.2)) (y₂ := (G.faceMap₁ f, k)) e₂ e₁
    exact Prod.ext (faceMap₁_injective G (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · rintro ⟨⟨p, hp, hu⟩, ha⟩
    refine ⟨(G.faceMap₁ p.1, p.2), ?_, ?_⟩
    · change T.side (G.faceMap₁ p.1) p.2 = G.edgeMap₁ a
      rw [G.side_faceMap₁]; exact congrArg _ hp
    · rintro ⟨g, l⟩ hq
      change T.side g l = G.edgeMap₁ a at hq
      rcases exists_faceMap G g with ⟨g₁, rfl⟩ | ⟨g₂, rfl⟩
      · rw [G.side_faceMap₁] at hq
        have := hu (g₁, l) (G.edgeMap₁_injective hq)
        rw [← this]
      · rw [G.side_faceMap₂] at hq
        exact absurd ((G.edgeMap_eq_iff _ _).1 hq.symm).1 ha

/-- An edge of the second surface is a boundary edge of the glued surface exactly when it is a
boundary edge of the second surface other than the glued one. -/
theorem isBoundaryEdge_edgeMap₂_iff (G : Gluing T₁ T₂ T) (b : E₂) :
    T.IsBoundaryEdge (G.edgeMap₂ b) ↔ T₂.IsBoundaryEdge b ∧ b ≠ G.edge₂ := by
  constructor
  · intro h
    refine ⟨?_, fun hb => not_isBoundaryEdge_glued G (by rw [edgeMap₁_edge₁, ← hb]; exact h)⟩
    obtain ⟨f, k, hfk⟩ := T₂.side_surjective b
    refine ⟨(f, k), hfk, fun q hq => ?_⟩
    have e₁ : T.side (G.faceMap₂ f) k = G.edgeMap₂ b := by
      rw [G.side_faceMap₂]; exact congrArg _ hfk
    have e₂ : T.side (G.faceMap₂ q.1) q.2 = G.edgeMap₂ b := by
      rw [G.side_faceMap₂]; exact congrArg _ hq
    have := h.unique (y₁ := (G.faceMap₂ q.1, q.2)) (y₂ := (G.faceMap₂ f, k)) e₂ e₁
    exact Prod.ext (faceMap₂_injective G (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · rintro ⟨⟨p, hp, hu⟩, hb⟩
    refine ⟨(G.faceMap₂ p.1, p.2), ?_, ?_⟩
    · change T.side (G.faceMap₂ p.1) p.2 = G.edgeMap₂ b
      rw [G.side_faceMap₂]; exact congrArg _ hp
    · rintro ⟨g, l⟩ hq
      change T.side g l = G.edgeMap₂ b at hq
      rcases exists_faceMap G g with ⟨g₁, rfl⟩ | ⟨g₂, rfl⟩
      · rw [G.side_faceMap₁] at hq
        exact absurd ((G.edgeMap_eq_iff _ _).1 hq).2 hb
      · rw [G.side_faceMap₂] at hq
        have := hu (g₂, l) (G.edgeMap₂_injective hq)
        rw [← this]

/-- The edge form of the glued triangulation is the sum of the edge forms of the two pieces,
the weights being pulled back along the maps of edges.  This is what makes the map of
Chekhov–Fock algebras `Z ^ k ↦ Z ^ (k ∘ edgeMap₁) ⊗ Z ^ (k ∘ edgeMap₂)` multiplicative. -/
theorem edgeForm_eq [Fintype F₁] [Fintype F₂] [Fintype F] (G : Gluing T₁ T₂ T) (a b : E → ℤ) :
    edgeForm T.side a b = edgeForm T₁.side (a ∘ G.edgeMap₁) (b ∘ G.edgeMap₁) +
      edgeForm T₂.side (a ∘ G.edgeMap₂) (b ∘ G.edgeMap₂) := by
  rw [← edgeForm_equiv T.side (Equiv.ofBijective _ G.faceMap_bijective) a b, edgeForm_sum]
  have h₁ : (fun (f : F₁) (k : Fin 3) =>
      T.side (Equiv.ofBijective _ G.faceMap_bijective (Sum.inl f)) k) =
      fun f k => G.edgeMap₁ (T₁.side f k) := by
    funext f k; exact G.side_faceMap₁ f k
  have h₂ : (fun (f : F₂) (k : Fin 3) =>
      T.side (Equiv.ofBijective _ G.faceMap_bijective (Sum.inr f)) k) =
      fun f k => G.edgeMap₂ (T₂.side f k) := by
    funext f k; exact G.side_faceMap₂ f k
  rw [h₁, h₂, edgeForm_comp, edgeForm_comp]

/-! ### The two inclusions -/

/-- The first inclusion is continuous. -/
theorem continuous_map₁ (G : Gluing T₁ T₂ T) : Continuous G.map₁ := by
  have hq : IsQuotientMap fun p : (_ : F₁) × idealTriangle => T₁.faceMap p.1 p.2 :=
    T₁.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  refine hq.continuous_iff.2 (continuous_sigma fun f => ?_)
  exact (T.continuous_faceMap (G.faceMap₁ f)).congr fun x => (G.map₁_faceMap f x).symm

/-- The second inclusion is continuous. -/
theorem continuous_map₂ (G : Gluing T₁ T₂ T) : Continuous G.map₂ := by
  have hq : IsQuotientMap fun p : (_ : F₂) × idealTriangle => T₂.faceMap p.1 p.2 :=
    T₂.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  refine hq.continuous_iff.2 (continuous_sigma fun f => ?_)
  exact (T.continuous_faceMap (G.faceMap₂ f)).congr fun x => (G.map₂_faceMap f x).symm

/-- The first inclusion is injective: no two points of the first surface are identified. -/
theorem map₁_injective (G : Gluing T₁ T₂ T) : Function.Injective G.map₁ := by
  intro x y h
  obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
  obtain ⟨g, b, rfl⟩ := T₁.exists_faceMap_eq y
  rw [G.map₁_faceMap, G.map₁_faceMap, faceMap_eq_faceMap_iff] at h
  rw [faceMap_eq_faceMap_iff]
  rcases h with ⟨hf, hx⟩ | ⟨k, l, hne, hs, rest⟩
  · exact Or.inl ⟨faceMap₁_injective G hf, hx⟩
  · refine Or.inr ⟨k, l, fun e => hne ?_, ?_, rest⟩
    · exact Prod.ext (congrArg G.faceMap₁ (Prod.mk.inj e).1) (Prod.mk.inj e).2
    · exact G.edgeMap₁_injective (by rw [← G.side_faceMap₁, ← G.side_faceMap₁]; exact hs)

/-- The second inclusion is injective: no two points of the second surface are identified. -/
theorem map₂_injective (G : Gluing T₁ T₂ T) : Function.Injective G.map₂ := by
  intro x y h
  obtain ⟨f, a, rfl⟩ := T₂.exists_faceMap_eq x
  obtain ⟨g, b, rfl⟩ := T₂.exists_faceMap_eq y
  rw [G.map₂_faceMap, G.map₂_faceMap, faceMap_eq_faceMap_iff] at h
  rw [faceMap_eq_faceMap_iff]
  rcases h with ⟨hf, hx⟩ | ⟨k, l, hne, hs, rest⟩
  · exact Or.inl ⟨faceMap₂_injective G hf, hx⟩
  · refine Or.inr ⟨k, l, fun e => hne ?_, ?_, rest⟩
    · exact Prod.ext (congrArg G.faceMap₂ (Prod.mk.inj e).1) (Prod.mk.inj e).2
    · exact G.edgeMap₂_injective (by rw [← G.side_faceMap₂, ← G.side_faceMap₂]; exact hs)

/-- The two surfaces cover the glued surface. -/
theorem range_map₁_union_range_map₂ (G : Gluing T₁ T₂ T) :
    Set.range G.map₁ ∪ Set.range G.map₂ = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ?_
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
  · exact Or.inl ⟨T₁.faceMap f₁ x, G.map₁_faceMap f₁ x⟩
  · exact Or.inr ⟨T₂.faceMap f₂ x, G.map₂_faceMap f₂ x⟩

/-- A point of the first surface and a point of the second one become the same point of the
glued surface exactly when they lie on the two glued edges and correspond under the affine
bijection of these two sides that reverses their directions. -/
theorem map₁_eq_map₂_iff (G : Gluing T₁ T₂ T) (x : S₁) (y : S₂) :
    G.map₁ x = G.map₂ y ↔ ∃ (f : F₁) (k : Fin 3) (g : F₂) (l : Fin 3) (a b : idealTriangle),
      T₁.side f k = G.edge₁ ∧ T₂.side g l = G.edge₂ ∧ T₁.faceMap f a = x ∧ T₂.faceMap g b = y ∧
      (a : Fin 3 → ℝ) (k + 2) = 0 ∧ (b : Fin 3 → ℝ) (l + 2) = 0 ∧
      (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) ∧ (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k := by
  constructor
  · intro h
    obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
    obtain ⟨g, b, rfl⟩ := T₂.exists_faceMap_eq y
    rw [G.map₁_faceMap, G.map₂_faceMap, faceMap_eq_faceMap_iff] at h
    rcases h with ⟨hf, -⟩ | ⟨k, l, -, hs, ha, hb, h1, h2⟩
    · exact absurd hf (faceMap₁_ne_faceMap₂ G f g)
    · have hs' : G.edgeMap₁ (T₁.side f k) = G.edgeMap₂ (T₂.side g l) := by
        rw [← G.side_faceMap₁, ← G.side_faceMap₂]; exact hs
      obtain ⟨e₁, e₂⟩ := (G.edgeMap_eq_iff _ _).1 hs'
      exact ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩
  · rintro ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩
    rw [G.map₁_faceMap, G.map₂_faceMap, faceMap_eq_faceMap_iff]
    refine Or.inr ⟨k, l, fun e => faceMap₁_ne_faceMap₂ G f g (Prod.mk.inj e).1, ?_, ha, hb, h1, h2⟩
    change T.side (G.faceMap₁ f) k = T.side (G.faceMap₂ g) l
    rw [G.side_faceMap₁, G.side_faceMap₂, e₁, e₂, edgeMap₁_edge₁]

/-- The point of the side `l` of the ideal triangle that is glued to a given point of the
side `k`, the two sides being identified with opposite directions. -/
theorem exists_glued_point (x : idealTriangle) (k l : Fin 3)
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ∃ y : idealTriangle, (y : Fin 3 → ℝ) (l + 2) = 0 ∧
      (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) ∧ (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k := by
  obtain ⟨h0, h1⟩ := idealTriangle_pos_of_side x.2 hx
  have hs := idealTriangle_sum x.2 k
  rw [hx, add_zero] at hs
  have hmem : (fun i : Fin 3 => if i = l then (x : Fin 3 → ℝ) (k + 1)
      else if i = l + 1 then (x : Fin 3 → ℝ) k else 0) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> linarith
    · fin_cases l <;> simp <;> linarith
    · split_ifs <;> linarith
  refine ⟨⟨_, hmem⟩, ?_, ?_, ?_⟩
  · fin_cases l <;> simp
  · simp
  · fin_cases l <;> simp

/-- The two surfaces meet exactly along the glued edge. -/
theorem range_map₁_inter_range_map₂ (G : Gluing T₁ T₂ T) :
    Set.range G.map₁ ∩ Set.range G.map₂ = T.edgeSet (G.edgeMap₁ G.edge₁) := by
  ext s
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨f, k, g, l, a, b, e₁, -, rfl, -, ha, -⟩ := (map₁_eq_map₂_iff G x y).1 hy.symm
    rw [G.map₁_faceMap, ← e₁, ← G.side_faceMap₁]
    exact T.faceMap_mem_edgeSet ha
  · rintro ⟨f, k, x, hs, hx, rfl⟩
    rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
    · rw [G.side_faceMap₁] at hs
      have e₁ := G.edgeMap₁_injective hs
      obtain ⟨g, l, e₂⟩ := T₂.side_surjective G.edge₂
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      have h := (map₁_eq_map₂_iff G (T₁.faceMap f₁ x) (T₂.faceMap g y)).2
        ⟨f₁, k, g, l, x, y, e₁, e₂, rfl, rfl, hx, hy, h1, h2⟩
      rw [← G.map₁_faceMap]
      exact ⟨⟨_, rfl⟩, _, h.symm⟩
    · rw [G.side_faceMap₂] at hs
      have e₂ := ((G.edgeMap_eq_iff _ _).1 hs.symm).2
      obtain ⟨g, l, e₁⟩ := T₁.side_surjective G.edge₁
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      have h := (map₁_eq_map₂_iff G (T₁.faceMap g y) (T₂.faceMap f₂ x)).2
        ⟨g, l, f₂, k, y, x, e₁, e₂, rfl, rfl, hy, hx, h2.symm, h1.symm⟩
      rw [← G.map₂_faceMap]
      exact ⟨⟨_, h⟩, _, rfl⟩

/-- The first inclusion carries every edge of the first surface onto the corresponding edge of
the glued surface. -/
theorem image_edgeSet₁ (G : Gluing T₁ T₂ T) (a : E₁) :
    G.map₁ '' T₁.edgeSet a = T.edgeSet (G.edgeMap₁ a) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    rw [G.map₁_faceMap, ← G.side_faceMap₁]
    exact T.faceMap_mem_edgeSet hx
  · intro hs
    by_cases ha : a = G.edge₁
    · subst ha
      have hs' : s ∈ Set.range G.map₁ ∩ Set.range G.map₂ := by
        rw [range_map₁_inter_range_map₂]; exact hs
      obtain ⟨⟨x, rfl⟩, y, hy⟩ := hs'
      obtain ⟨f, k, g, l, a, b, e₁, -, rfl, -, ha, -⟩ := (map₁_eq_map₂_iff G x y).1 hy.symm
      exact ⟨_, ⟨f, k, a, e₁, ha, rfl⟩, rfl⟩
    · obtain ⟨f, k, x, hside, hx, rfl⟩ := hs
      rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · rw [G.side_faceMap₁] at hside
        exact ⟨_, ⟨f₁, k, x, G.edgeMap₁_injective hside, hx, rfl⟩, G.map₁_faceMap f₁ x⟩
      · rw [G.side_faceMap₂] at hside
        exact absurd ((G.edgeMap_eq_iff _ _).1 hside.symm).1 ha

/-- The second inclusion carries every edge of the second surface onto the corresponding edge
of the glued surface. -/
theorem image_edgeSet₂ (G : Gluing T₁ T₂ T) (b : E₂) :
    G.map₂ '' T₂.edgeSet b = T.edgeSet (G.edgeMap₂ b) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    rw [G.map₂_faceMap, ← G.side_faceMap₂]
    exact T.faceMap_mem_edgeSet hx
  · intro hs
    by_cases hb : b = G.edge₂
    · subst hb
      have hs' : s ∈ Set.range G.map₁ ∩ Set.range G.map₂ := by
        rw [range_map₁_inter_range_map₂, edgeMap₁_edge₁]; exact hs
      obtain ⟨⟨x, hx⟩, y, rfl⟩ := hs'
      obtain ⟨f, k, g, l, a, b, -, e₂, -, rfl, -, hb, -⟩ := (map₁_eq_map₂_iff G x y).1 hx
      exact ⟨_, ⟨g, l, b, e₂, hb, rfl⟩, rfl⟩
    · obtain ⟨f, k, x, hside, hx, rfl⟩ := hs
      rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · rw [G.side_faceMap₁] at hside
        exact absurd ((G.edgeMap_eq_iff _ _).1 hside).2 hb
      · rw [G.side_faceMap₂] at hside
        exact ⟨_, ⟨f₂, k, x, G.edgeMap₂_injective hside, hx, rfl⟩, G.map₂_faceMap f₂ x⟩

/-- The glued surface carries the quotient topology of the disjoint union of the two surfaces:
it is obtained from them by identifying the points of the two glued edges. -/
theorem isQuotientMap_sumElim (G : Gluing T₁ T₂ T) :
    IsQuotientMap (Sum.elim G.map₁ G.map₂) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_, fun s => ?_⟩
  · have e₁ : ∀ f, {x : idealTriangle |
        T₁.faceMap f x ∈ Sum.inl ⁻¹' (Sum.elim G.map₁ G.map₂ ⁻¹' s)} =
        {x | T.faceMap (G.faceMap₁ f) x ∈ s} := fun f => by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Sum.elim_inl, G.map₁_faceMap]
    have e₂ : ∀ f, {x : idealTriangle |
        T₂.faceMap f x ∈ Sum.inr ⁻¹' (Sum.elim G.map₁ G.map₂ ⁻¹' s)} =
        {x | T.faceMap (G.faceMap₂ f) x ∈ s} := fun f => by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Sum.elim_inr, G.map₂_faceMap]
    rw [isOpen_sum_iff, isOpen_iff_faceMap T, isOpen_iff_faceMap T₁, isOpen_iff_faceMap T₂]
    simp only [e₁, e₂]
    constructor
    · rintro ⟨h₁, h₂⟩ f
      rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · exact h₁ f₁
      · exact h₂ f₂
    · intro h
      exact ⟨fun f => h _, fun f => h _⟩
  · have hs : s ∈ Set.range G.map₁ ∪ Set.range G.map₂ := by
      rw [range_map₁_union_range_map₂]; trivial
    rcases hs with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩

/-- The first inclusion is determined by the map of faces. -/
theorem map₁_eq_of_faceMap₁_eq (G G' : Gluing T₁ T₂ T) (h : G.faceMap₁ = G'.faceMap₁) :
    G.map₁ = G'.map₁ := by
  funext s
  obtain ⟨f, x, rfl⟩ := T₁.exists_faceMap_eq s
  rw [G.map₁_faceMap, G'.map₁_faceMap, h]

/-- The second inclusion is determined by the map of faces. -/
theorem map₂_eq_of_faceMap₂_eq (G G' : Gluing T₁ T₂ T) (h : G.faceMap₂ = G'.faceMap₂) :
    G.map₂ = G'.map₂ := by
  funext s
  obtain ⟨f, x, rfl⟩ := T₂.exists_faceMap_eq s
  rw [G.map₂_faceMap, G'.map₂_faceMap, h]

/-- The map of the edges of the first surface is determined by the map of faces. -/
theorem edgeMap₁_eq_of_faceMap₁_eq (G G' : Gluing T₁ T₂ T) (h : G.faceMap₁ = G'.faceMap₁) :
    G.edgeMap₁ = G'.edgeMap₁ := by
  funext e
  obtain ⟨f, k, rfl⟩ := T₁.side_surjective e
  rw [← G.side_faceMap₁, ← G'.side_faceMap₁, h]

/-- The gluing is unique: two triangulated surfaces obtained by gluing the same two triangulated
surfaces along the same boundary edges are homeomorphic, by a homeomorphism that commutes with
the inclusions of the two pieces. -/
theorem exists_homeomorph_of_edge_eq {S' : Type u} [TopologicalSpace S'] {F' : Type v}
    {E' : Type w} {T' : IdealTriangulation S' F' E'} (G : Gluing T₁ T₂ T) (G' : Gluing T₁ T₂ T')
    (h₁ : G'.edge₁ = G.edge₁) (h₂ : G'.edge₂ = G.edge₂) :
    ∃ φ : S ≃ₜ S', (∀ x, φ (G.map₁ x) = G'.map₁ x) ∧ ∀ y, φ (G.map₂ y) = G'.map₂ y := by
  have key : ∀ (x : S₁) (y : S₂), G.map₁ x = G.map₂ y ↔ G'.map₁ x = G'.map₂ y := fun x y => by
    rw [map₁_eq_map₂_iff, map₁_eq_map₂_iff, h₁, h₂]
  have hp := isQuotientMap_sumElim G
  have hq := isQuotientMap_sumElim G'
  let p : C(S₁ ⊕ S₂, S) := ⟨Sum.elim G.map₁ G.map₂, hp.continuous⟩
  let q : C(S₁ ⊕ S₂, S') := ⟨Sum.elim G'.map₁ G'.map₂, hq.continuous⟩
  have h : ∀ a b, p a = p b ↔ q a = q b := fun a b => by
    rcases a with x | y <;> rcases b with x' | y'
    · exact (map₁_injective G).eq_iff.trans (map₁_injective G').eq_iff.symm
    · exact key x y'
    · exact eq_comm.trans ((key x' y).trans eq_comm)
    · exact (map₂_injective G).eq_iff.trans (map₂_injective G').eq_iff.symm
  have hpq : Function.FactorsThrough q p := fun a b e => (h a b).1 e
  have hqp : Function.FactorsThrough p q := fun a b e => (h a b).2 e
  have hφ : ∀ a, IsQuotientMap.lift (f := p) hp q hpq (p a) = q a := fun a =>
    congrArg (fun g : C(S₁ ⊕ S₂, S') => g a) (IsQuotientMap.lift_comp (f := p) hp q hpq)
  have hψ : ∀ a, IsQuotientMap.lift (f := q) hq p hqp (q a) = p a := fun a =>
    congrArg (fun g : C(S₁ ⊕ S₂, S) => g a) (IsQuotientMap.lift_comp (f := q) hq p hqp)
  refine ⟨⟨⟨IsQuotientMap.lift (f := p) hp q hpq, IsQuotientMap.lift (f := q) hq p hqp,
    fun s => ?_, fun s => ?_⟩, map_continuous _, map_continuous _⟩,
    fun x => hφ (Sum.inl x), fun y => hφ (Sum.inr y)⟩
  · obtain ⟨a, rfl⟩ := hp.surjective s
    exact (congrArg _ (hφ a)).trans (hψ a)
  · obtain ⟨a, rfl⟩ := hq.surjective s
    exact (congrArg _ (hψ a)).trans (hφ a)

/-! ### Gluing two surfaces and gluing one surface to itself -/

/-- The disjoint union of two triangulated surfaces is triangulated by the faces of both: every
face keeps the labels of its sides and its characteristic map. -/
theorem sum_side_faceMap (T₁ : IdealTriangulation S₁ F₁ E₁) (T₂ : IdealTriangulation S₂ F₂ E₂)
    (f₁ : F₁) (f₂ : F₂) (k : Fin 3) (x : idealTriangle) :
    (T₁.sum T₂).side (Sum.inl f₁) k = Sum.inl (T₁.side f₁ k) ∧
      (T₁.sum T₂).side (Sum.inr f₂) k = Sum.inr (T₂.side f₂ k) ∧
      (T₁.sum T₂).faceMap (Sum.inl f₁) x = Sum.inl (T₁.faceMap f₁ x) ∧
      (T₁.sum T₂).faceMap (Sum.inr f₂) x = Sum.inr (T₂.faceMap f₂ x) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Gluing two surfaces is gluing their disjoint union to itself: a gluing of `(S₁, T₁)` and
`(S₂, T₂)` is a self-gluing of the disjoint union, triangulated by the faces of both, along the
same two edges and with the same maps. -/
theorem exists_selfGluing_sum (G : Gluing T₁ T₂ T) :
    ∃ G' : SelfGluing (T₁.sum T₂) T, G'.edge₁ = Sum.inl G.edge₁ ∧ G'.edge₂ = Sum.inr G.edge₂ ∧
      G'.faceMap = Sum.elim G.faceMap₁ G.faceMap₂ ∧ G'.edgeMap = Sum.elim G.edgeMap₁ G.edgeMap₂ ∧
      G'.map = Sum.elim G.map₁ G.map₂ := by
  refine ⟨{
    edge₁ := Sum.inl G.edge₁
    edge₂ := Sum.inr G.edge₂
    faceMap := Sum.elim G.faceMap₁ G.faceMap₂
    edgeMap := Sum.elim G.edgeMap₁ G.edgeMap₂
    map := Sum.elim G.map₁ G.map₂
    edge_ne := Sum.inl_ne_inr
    faceMap_bijective := G.faceMap_bijective
    side_faceMap := ?_
    edgeMap_eq_iff := ?_
    isBoundaryEdge₁ := (sum_isBoundaryEdge_inl T₁ T₂).2 G.isBoundaryEdge₁
    isBoundaryEdge₂ := (sum_isBoundaryEdge_inr T₁ T₂).2 G.isBoundaryEdge₂
    map_faceMap := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (f | f) k
    · exact G.side_faceMap₁ f k
    · exact G.side_faceMap₂ f k
  · rintro (a | a) (b | b)
    · simp [G.edgeMap₁_injective.eq_iff]
    · simp [G.edgeMap_eq_iff]
    · rw [Sum.elim_inr, Sum.elim_inl, eq_comm, G.edgeMap_eq_iff]
      simp [and_comm]
    · simp [G.edgeMap₂_injective.eq_iff]
  · rintro (f | f) x
    · exact G.map₁_faceMap f x
    · exact G.map₂_faceMap f x

/-- Conversely, a self-gluing of the disjoint union of two triangulated surfaces along an edge
of the first and an edge of the second is a gluing of the two surfaces, along the same edges and
with the same maps. -/
theorem exists_of_selfGluing_sum (G' : SelfGluing (T₁.sum T₂) T) {e₁ : E₁} {e₂ : E₂}
    (h₁ : G'.edge₁ = Sum.inl e₁) (h₂ : G'.edge₂ = Sum.inr e₂) :
    ∃ G : Gluing T₁ T₂ T, G.edge₁ = e₁ ∧ G.edge₂ = e₂ ∧
      G.faceMap₁ = G'.faceMap ∘ Sum.inl ∧ G.faceMap₂ = G'.faceMap ∘ Sum.inr ∧
      G.edgeMap₁ = G'.edgeMap ∘ Sum.inl ∧ G.edgeMap₂ = G'.edgeMap ∘ Sum.inr ∧
      G.map₁ = G'.map ∘ Sum.inl ∧ G.map₂ = G'.map ∘ Sum.inr := by
  refine ⟨{
    edge₁ := e₁
    edge₂ := e₂
    faceMap₁ := G'.faceMap ∘ Sum.inl
    faceMap₂ := G'.faceMap ∘ Sum.inr
    edgeMap₁ := G'.edgeMap ∘ Sum.inl
    edgeMap₂ := G'.edgeMap ∘ Sum.inr
    map₁ := G'.map ∘ Sum.inl
    map₂ := G'.map ∘ Sum.inr
    faceMap_bijective := ?_
    side_faceMap₁ := fun f k => G'.side_faceMap (Sum.inl f) k
    side_faceMap₂ := fun f k => G'.side_faceMap (Sum.inr f) k
    edgeMap₁_injective := ?_
    edgeMap₂_injective := ?_
    edgeMap_eq_iff := ?_
    isBoundaryEdge₁ := (sum_isBoundaryEdge_inl T₁ T₂).1 (h₁ ▸ G'.isBoundaryEdge₁)
    isBoundaryEdge₂ := (sum_isBoundaryEdge_inr T₁ T₂).1 (h₂ ▸ G'.isBoundaryEdge₂)
    map₁_faceMap := fun f x => G'.map_faceMap (Sum.inl f) x
    map₂_faceMap := fun f x => G'.map_faceMap (Sum.inr f) x }, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  · have h : Sum.elim (G'.faceMap ∘ Sum.inl) (G'.faceMap ∘ Sum.inr) = G'.faceMap := by
      funext f
      rcases f with f | f <;> rfl
    rw [h]
    exact G'.faceMap_bijective
  · intro a b h
    have := (G'.edgeMap_eq_iff (Sum.inl a) (Sum.inl b)).1 h
    simpa [h₁, h₂] using this
  · intro a b h
    have := (G'.edgeMap_eq_iff (Sum.inr a) (Sum.inr b)).1 h
    simpa [h₁, h₂] using this
  · intro a b
    simp [G'.edgeMap_eq_iff, h₁, h₂]

/-! ### Existence -/

/-- The gluing exists: two triangulated surfaces can be glued along any boundary edge of the
first and any boundary edge of the second, and the two triangulations fit together to an ideal
triangulation of the glued surface, whose faces are the faces of both.  It is obtained by gluing
the two edges of the disjoint union to each other; by `exists_homeomorph_of_edge_eq` it is
unique up to homeomorphism. -/
theorem exists_gluing {S₁ S₂ F₁ F₂ : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {E₁ E₂ : Type w} (T₁ : IdealTriangulation S₁ F₁ E₁) (T₂ : IdealTriangulation S₂ F₂ E₂)
    {e₁ : E₁} {e₂ : E₂} (h₁ : T₁.IsBoundaryEdge e₁) (h₂ : T₂.IsBoundaryEdge e₂) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (E : Type w)
      (T : IdealTriangulation S (F₁ ⊕ F₂) E) (G : Gluing T₁ T₂ T),
      G.edge₁ = e₁ ∧ G.edge₂ = e₂ := by
  have hne : (Sum.inl e₁ : E₁ ⊕ E₂) ≠ Sum.inr e₂ := Sum.inl_ne_inr
  have b₁ := (sum_isBoundaryEdge_inl T₁ T₂).2 h₁
  have b₂ := (sum_isBoundaryEdge_inr T₁ T₂).2 h₂
  let G' : SelfGluing (T₁.sum T₂) ((T₁.sum T₂).glued hne b₁ b₂) :=
    { edge₁ := Sum.inl e₁
      edge₂ := Sum.inr e₂
      faceMap := id
      edgeMap := glueEdge hne
      map := (T₁.sum T₂).gluedMap hne
      edge_ne := hne
      faceMap_bijective := Function.bijective_id
      side_faceMap := fun _ _ => rfl
      edgeMap_eq_iff := glueEdge_eq_iff hne
      isBoundaryEdge₁ := b₁
      isBoundaryEdge₂ := b₂
      map_faceMap := (T₁.sum T₂).gluedMap_faceMap hne b₁ b₂ }
  obtain ⟨G, hG₁, hG₂, -⟩ := exists_of_selfGluing_sum G' rfl rfl
  exact ⟨_, inferInstance, _, _, G, hG₁, hG₂⟩

/-! ### Examples -/

/-- The labelling of a single triangle: the side `k` lies on the edge `k`. -/
def triangleSide : Fin 1 → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def triangle : IdealTriangulation (IdealRealization triangleSide) (Fin 1) (Fin 3) :=
  ofSide triangleSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the square cut by a diagonal: the diagonal is the edge `0`, one triangle
has the sides `0, 1, 2` and the other one the sides `0, 3, 4`.  Around the square the sides
follow each other in the order `1, 2, 3, 4`, so `1, 3` and `2, 4` are the pairs of opposite
sides. -/
def squareSide : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 3, 4]]

/-- The ideal square, triangulated by a diagonal. -/
def square : IdealTriangulation (IdealRealization squareSide) (Fin 2) (Fin 5) :=
  ofSide squareSide (by decide) (by unfold SideLeTwo; decide)

/-- The square cut by a diagonal is two triangles glued along a side of each. -/
def squareGluing : Gluing triangle triangle square where
  edge₁ := 0
  edge₂ := 0
  faceMap₁ := fun _ => 0
  faceMap₂ := fun _ => 1
  edgeMap₁ := ![0, 1, 2]
  edgeMap₂ := ![0, 3, 4]
  map₁ := IdealRealization.map (fun _ => 0) (by decide) ![0, 1, 2] (by decide)
  map₂ := IdealRealization.map (fun _ => 1) (by decide) ![0, 3, 4] (by decide)
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap₁ := by decide
  side_faceMap₂ := by decide
  edgeMap₁_injective := by decide
  edgeMap₂_injective := by decide
  edgeMap_eq_iff := by decide
  map₁_faceMap := fun _ _ => rfl
  map₂_faceMap := fun _ _ => rfl

/-- The boundary edges of the square are its four sides; the diagonal is interior. -/
theorem square_isBoundaryEdge_iff (e : Fin 5) : square.IsBoundaryEdge e ↔ e ≠ 0 := by
  unfold IsBoundaryEdge ExistsUnique
  revert e
  decide

/-- However two triangles are glued into the square, the glued edge is the diagonal. -/
theorem edgeMap₁_edge₁_square (G : Gluing triangle triangle square) :
    G.edgeMap₁ G.edge₁ = 0 := by
  have h := not_isBoundaryEdge_glued G
  rw [square_isBoundaryEdge_iff] at h
  exact not_not.1 h

/-- The labelling of the pentagon cut by two diagonals: the triangles have the sides `0, 1, 2`,
`0, 3, 4` and `3, 5, 6`. -/
def pentagonSide : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 2], ![0, 3, 4], ![3, 5, 6]]

/-- The ideal pentagon, triangulated by two diagonals. -/
def pentagon : IdealTriangulation (IdealRealization pentagonSide) (Fin 3) (Fin 7) :=
  ofSide pentagonSide (by decide) (by unfold SideLeTwo; decide)

/-- The pentagon is the square glued to a triangle along a side of each. -/
def pentagonGluing : Gluing square triangle pentagon where
  edge₁ := 3
  edge₂ := 0
  faceMap₁ := ![0, 1]
  faceMap₂ := fun _ => 2
  edgeMap₁ := ![0, 1, 2, 3, 4]
  edgeMap₂ := ![3, 5, 6]
  map₁ := IdealRealization.map ![0, 1] (by decide) ![0, 1, 2, 3, 4] (by decide)
  map₂ := IdealRealization.map (fun _ => 2) (by decide) ![3, 5, 6] (by decide)
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap₁ := by decide
  side_faceMap₂ := by decide
  edgeMap₁_injective := by decide
  edgeMap₂_injective := by decide
  edgeMap_eq_iff := by decide
  map₁_faceMap := fun _ _ => rfl
  map₂_faceMap := fun _ _ => rfl

/-- A single triangle is not two triangles glued together. -/
theorem isEmpty_gluing_triangle : IsEmpty (Gluing triangle triangle triangle) :=
  ⟨fun G => by
    have h := card_face G
    simp at h⟩

/-- The labelling of two disjoint triangles. -/
def twoTrianglesSide : Fin 2 → Fin 3 → Fin 6 := ![![0, 1, 2], ![3, 4, 5]]

/-- Two disjoint ideal triangles. -/
def twoTriangles : IdealTriangulation (IdealRealization twoTrianglesSide) (Fin 2) (Fin 6) :=
  ofSide twoTrianglesSide (by decide) (by unfold SideLeTwo; decide)

/-- Two disjoint triangles are not two triangles glued along a side: no edge is shared. -/
theorem isEmpty_gluing_twoTriangles : IsEmpty (Gluing triangle triangle twoTriangles) :=
  ⟨fun G => by
    have h := card_edge G
    simp at h⟩

/-- The two disjoint triangles become the square when a side of the first is glued to a side of
the second: the self-gluing of the disjoint union that corresponds to `squareGluing`. -/
def twoTrianglesSelfGluing : SelfGluing twoTriangles square where
  edge₁ := 0
  edge₂ := 3
  faceMap := id
  edgeMap := ![0, 1, 2, 0, 3, 4]
  map := IdealRealization.map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide)
  edge_ne := by decide
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap := by decide
  edgeMap_eq_iff := by decide
  map_faceMap := fun _ _ => rfl

/-- On each of the two triangles, the self-gluing of the disjoint triangles into the square
relabels the edges as the gluing of the two triangles does. -/
theorem twoTrianglesSelfGluing_edgeMap :
    twoTrianglesSelfGluing.edgeMap ∘ ![0, 1, 2] = squareGluing.edgeMap₁ ∧
      twoTrianglesSelfGluing.edgeMap ∘ ![3, 4, 5] = squareGluing.edgeMap₂ := by
  constructor <;> funext k <;> fin_cases k <;> rfl

/-- The labelling of two triangles with two common sides. -/
def bigonSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![1, 0, 3]]

/-- Two ideal triangles glued along two sides of each. -/
def bigon : IdealTriangulation (IdealRealization bigonSide) (Fin 2) (Fin 4) :=
  ofSide bigonSide (by decide) (by unfold SideLeTwo; decide)

/-- Two triangles with two common sides are not two triangles glued along one side. -/
theorem isEmpty_gluing_bigon : IsEmpty (Gluing triangle triangle bigon) :=
  ⟨fun G => by
    have h := card_edge G
    simp at h⟩

end Surface.IdealTriangulation.GluingSanity

namespace Surface.IdealTriangulation.SelfGluingSanity

open Topology

open GluingSanity (finite_edge exists_glued_point triangleSide triangle squareSide square)

universe u v w

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S]
  {F₁ F : Type v} {E₁ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}

/-! ### Faces and edges -/

/-- The two glued edges become the same edge of the glued triangulation. -/
theorem edgeMap_edge₁ (G : SelfGluing T₁ T) : G.edgeMap G.edge₁ = G.edgeMap G.edge₂ :=
  (G.edgeMap_eq_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Every edge of the glued surface comes from an edge of the surface. -/
theorem edgeMap_surjective (G : SelfGluing T₁ T) : Function.Surjective G.edgeMap := by
  intro e
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
  exact ⟨_, (G.side_faceMap f₁ k).symm⟩

/-- The glued surface has as many faces as the surface. -/
theorem card_face (G : SelfGluing T₁ T) : Nat.card F = Nat.card F₁ :=
  (Nat.card_congr (Equiv.ofBijective _ G.faceMap_bijective)).symm

/-- The glued surface has one edge less than the surface: the two glued edges have become
one. -/
theorem card_edge (G : SelfGluing T₁ T) : Nat.card E + 1 = Nat.card E₁ := by
  classical
  have := finite_edge T₁
  have hg : Function.Bijective fun a : {a : E₁ // a ≠ G.edge₂} => G.edgeMap a := by
    constructor
    · intro a b h
      rcases (G.edgeMap_eq_iff _ _).1 h with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact Subtype.ext h
      · exact absurd h b.2
      · exact absurd h a.2
    · intro e
      obtain ⟨a, rfl⟩ := edgeMap_surjective G e
      by_cases ha : a = G.edge₂
      · exact ⟨⟨G.edge₁, G.edge_ne⟩, by rw [ha]; exact edgeMap_edge₁ G⟩
      · exact ⟨⟨a, ha⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hg), ← Finite.card_option,
    Nat.card_congr (Equiv.optionSubtypeNe G.edge₂)]

/-- The glued edge is an interior edge of the glued triangulation. -/
theorem not_isBoundaryEdge_glued (G : SelfGluing T₁ T) :
    ¬ T.IsBoundaryEdge (G.edgeMap G.edge₁) := by
  intro h
  obtain ⟨⟨f₁, k₁⟩, h₁⟩ := G.isBoundaryEdge₁.exists
  obtain ⟨⟨f₂, k₂⟩, h₂⟩ := G.isBoundaryEdge₂.exists
  have e₁ : T.side (G.faceMap f₁) k₁ = G.edgeMap G.edge₁ := by
    rw [G.side_faceMap]; exact congrArg _ h₁
  have e₂ : T.side (G.faceMap f₂) k₂ = G.edgeMap G.edge₁ := by
    rw [G.side_faceMap, edgeMap_edge₁]; exact congrArg _ h₂
  have := h.unique (y₁ := (G.faceMap f₁, k₁)) (y₂ := (G.faceMap f₂, k₂)) e₁ e₂
  have hf : f₁ = f₂ := G.faceMap_bijective.1 (Prod.mk.inj this).1
  have hk : k₁ = k₂ := (Prod.mk.inj this).2
  subst hf hk
  exact G.edge_ne (h₁.symm.trans h₂)

/-- An edge of the surface is a boundary edge of the glued surface exactly when it is a boundary
edge other than the two glued ones. -/
theorem isBoundaryEdge_edgeMap_iff (G : SelfGluing T₁ T) (a : E₁) :
    T.IsBoundaryEdge (G.edgeMap a) ↔ T₁.IsBoundaryEdge a ∧ a ≠ G.edge₁ ∧ a ≠ G.edge₂ := by
  constructor
  · intro h
    refine ⟨?_, fun ha => not_isBoundaryEdge_glued G (ha ▸ h),
      fun ha => not_isBoundaryEdge_glued G (by rw [edgeMap_edge₁, ← ha]; exact h)⟩
    obtain ⟨f, k, hfk⟩ := T₁.side_surjective a
    refine ⟨(f, k), hfk, fun q hq => ?_⟩
    have e₁ : T.side (G.faceMap f) k = G.edgeMap a := by
      rw [G.side_faceMap]; exact congrArg _ hfk
    have e₂ : T.side (G.faceMap q.1) q.2 = G.edgeMap a := by
      rw [G.side_faceMap]; exact congrArg _ hq
    have := h.unique (y₁ := (G.faceMap q.1, q.2)) (y₂ := (G.faceMap f, k)) e₂ e₁
    exact Prod.ext (G.faceMap_bijective.1 (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · rintro ⟨⟨p, hp, hu⟩, ha₁, ha₂⟩
    refine ⟨(G.faceMap p.1, p.2), ?_, ?_⟩
    · change T.side (G.faceMap p.1) p.2 = G.edgeMap a
      rw [G.side_faceMap]; exact congrArg _ hp
    · rintro ⟨g, l⟩ hq
      change T.side g l = G.edgeMap a at hq
      obtain ⟨g₁, rfl⟩ := G.faceMap_bijective.2 g
      rw [G.side_faceMap] at hq
      rcases (G.edgeMap_eq_iff _ _).1 hq with h | ⟨-, h⟩ | ⟨-, h⟩
      · have := hu (g₁, l) h
        rw [← this]
      · exact absurd h ha₂
      · exact absurd h ha₁

/-- The edge form of the glued triangulation is the edge form of the surface, the weights being
pulled back along the map of edges.  This is what makes the map of Chekhov–Fock algebras
`Z ^ k ↦ Z ^ (k ∘ edgeMap)` multiplicative. -/
theorem edgeForm_eq [Fintype F₁] [Fintype F] (G : SelfGluing T₁ T) (a b : E → ℤ) :
    edgeForm T.side a b = edgeForm T₁.side (a ∘ G.edgeMap) (b ∘ G.edgeMap) := by
  rw [← edgeForm_equiv T.side (Equiv.ofBijective _ G.faceMap_bijective) a b]
  have h : (fun (f : F₁) (k : Fin 3) =>
      T.side (Equiv.ofBijective _ G.faceMap_bijective f) k) =
      fun f k => G.edgeMap (T₁.side f k) := by
    funext f k; exact G.side_faceMap f k
  rw [h, edgeForm_comp]

/-! ### The quotient map -/

/-- The quotient map is continuous. -/
theorem continuous_map (G : SelfGluing T₁ T) : Continuous G.map := by
  have hq : IsQuotientMap fun p : (_ : F₁) × idealTriangle => T₁.faceMap p.1 p.2 :=
    T₁.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  refine hq.continuous_iff.2 (continuous_sigma fun f => ?_)
  exact (T.continuous_faceMap (G.faceMap f)).congr fun x => (G.map_faceMap f x).symm

/-- The quotient map is onto. -/
theorem map_surjective (G : SelfGluing T₁ T) : Function.Surjective G.map := by
  intro s
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
  exact ⟨T₁.faceMap f₁ x, G.map_faceMap f₁ x⟩

/-- Two points of the surface become the same point of the glued surface exactly when they are
equal, or lie on the two glued edges and correspond under the affine bijection of these two
sides that reverses their directions. -/
theorem map_eq_map_iff (G : SelfGluing T₁ T) (x y : S₁) :
    G.map x = G.map y ↔ x = y ∨
      (∃ (f : F₁) (k : Fin 3) (g : F₁) (l : Fin 3) (a b : idealTriangle),
        T₁.side f k = G.edge₁ ∧ T₁.side g l = G.edge₂ ∧ T₁.faceMap f a = x ∧
        T₁.faceMap g b = y ∧ (a : Fin 3 → ℝ) (k + 2) = 0 ∧ (b : Fin 3 → ℝ) (l + 2) = 0 ∧
        (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) ∧
        (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k) ∨
      ∃ (f : F₁) (k : Fin 3) (g : F₁) (l : Fin 3) (a b : idealTriangle),
        T₁.side f k = G.edge₁ ∧ T₁.side g l = G.edge₂ ∧ T₁.faceMap f a = y ∧
        T₁.faceMap g b = x ∧ (a : Fin 3 → ℝ) (k + 2) = 0 ∧ (b : Fin 3 → ℝ) (l + 2) = 0 ∧
        (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) ∧
        (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k := by
  have key : ∀ (f : F₁) (k : Fin 3) (g : F₁) (l : Fin 3) (a b : idealTriangle),
      T₁.side f k = G.edge₁ → T₁.side g l = G.edge₂ → (a : Fin 3 → ℝ) (k + 2) = 0 →
      (b : Fin 3 → ℝ) (l + 2) = 0 → (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) →
      (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k →
      G.map (T₁.faceMap f a) = G.map (T₁.faceMap g b) := by
    intro f k g l a b e₁ e₂ ha hb h1 h2
    rw [G.map_faceMap, G.map_faceMap, faceMap_eq_faceMap_iff]
    refine Or.inr ⟨k, l, fun e => ?_, ?_, ha, hb, h1, h2⟩
    · have hf : f = g := G.faceMap_bijective.1 (Prod.mk.inj e).1
      have hk : k = l := (Prod.mk.inj e).2
      subst hf hk
      exact G.edge_ne (e₁.symm.trans e₂)
    · change T.side (G.faceMap f) k = T.side (G.faceMap g) l
      rw [G.side_faceMap, G.side_faceMap, e₁, e₂, edgeMap_edge₁]
  constructor
  · intro h
    obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
    obtain ⟨g, b, rfl⟩ := T₁.exists_faceMap_eq y
    rw [G.map_faceMap, G.map_faceMap, faceMap_eq_faceMap_iff] at h
    rcases h with ⟨hf, hx⟩ | ⟨k, l, hne, hs, ha, hb, h1, h2⟩
    · left
      rw [G.faceMap_bijective.1 hf, hx]
    · have hs' : G.edgeMap (T₁.side f k) = G.edgeMap (T₁.side g l) := by
        rw [← G.side_faceMap, ← G.side_faceMap]; exact hs
      rcases (G.edgeMap_eq_iff _ _).1 hs' with h | ⟨e₁, e₂⟩ | ⟨e₂, e₁⟩
      · left
        rw [faceMap_eq_faceMap_iff]
        refine Or.inr ⟨k, l, fun e => hne ?_, h, ha, hb, h1, h2⟩
        exact Prod.ext (congrArg G.faceMap (Prod.mk.inj e).1) (Prod.mk.inj e).2
      · exact Or.inr (Or.inl ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨g, l, f, k, b, a, e₁, e₂, rfl, rfl, hb, ha, h2.symm, h1.symm⟩)
  · rintro (rfl | ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩ |
      ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩)
    · rfl
    · exact key f k g l a b e₁ e₂ ha hb h1 h2
    · exact (key f k g l a b e₁ e₂ ha hb h1 h2).symm

/-- The glued surface carries the quotient topology of the surface: it is obtained from it by
identifying the points of the two glued edges. -/
theorem isQuotientMap_map (G : SelfGluing T₁ T) : IsQuotientMap G.map := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_, map_surjective G⟩
  have e : ∀ f, {x : idealTriangle | T₁.faceMap f x ∈ G.map ⁻¹' s} =
      {x | T.faceMap (G.faceMap f) x ∈ s} := fun f => by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, G.map_faceMap]
  rw [isOpen_iff_faceMap T, isOpen_iff_faceMap T₁]
  simp only [e]
  constructor
  · intro h f
    obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
    exact h f₁
  · intro h f
    exact h _

/-- The quotient map is determined by the map of faces. -/
theorem map_eq_of_faceMap_eq (G G' : SelfGluing T₁ T) (h : G.faceMap = G'.faceMap) :
    G.map = G'.map := by
  funext s
  obtain ⟨f, x, rfl⟩ := T₁.exists_faceMap_eq s
  rw [G.map_faceMap, G'.map_faceMap, h]

/-- The map of edges is determined by the map of faces. -/
theorem edgeMap_eq_of_faceMap_eq (G G' : SelfGluing T₁ T) (h : G.faceMap = G'.faceMap) :
    G.edgeMap = G'.edgeMap := by
  funext e
  obtain ⟨f, k, rfl⟩ := T₁.side_surjective e
  rw [← G.side_faceMap, ← G'.side_faceMap, h]

/-- The self-gluing is unique: two triangulated surfaces obtained by gluing the same two boundary
edges of a triangulated surface are homeomorphic, by a homeomorphism that commutes with the two
quotient maps. -/
theorem exists_homeomorph_of_edge_eq {S' : Type u} [TopologicalSpace S'] {F' : Type v}
    {E' : Type w} {T' : IdealTriangulation S' F' E'} (G : SelfGluing T₁ T) (G' : SelfGluing T₁ T')
    (h₁ : G'.edge₁ = G.edge₁) (h₂ : G'.edge₂ = G.edge₂) :
    ∃ φ : S ≃ₜ S', ∀ x, φ (G.map x) = G'.map x := by
  have hp := isQuotientMap_map G
  have hq := isQuotientMap_map G'
  let p : C(S₁, S) := ⟨G.map, hp.continuous⟩
  let q : C(S₁, S') := ⟨G'.map, hq.continuous⟩
  have h : ∀ a b, p a = p b ↔ q a = q b := fun a b => by
    change G.map a = G.map b ↔ G'.map a = G'.map b
    rw [map_eq_map_iff, map_eq_map_iff, h₁, h₂]
  have hpq : Function.FactorsThrough q p := fun a b e => (h a b).1 e
  have hqp : Function.FactorsThrough p q := fun a b e => (h a b).2 e
  have hφ : ∀ a, IsQuotientMap.lift (f := p) hp q hpq (p a) = q a := fun a =>
    congrArg (fun g : C(S₁, S') => g a) (IsQuotientMap.lift_comp (f := p) hp q hpq)
  have hψ : ∀ a, IsQuotientMap.lift (f := q) hq p hqp (q a) = p a := fun a =>
    congrArg (fun g : C(S₁, S) => g a) (IsQuotientMap.lift_comp (f := q) hq p hqp)
  refine ⟨⟨⟨IsQuotientMap.lift (f := p) hp q hpq, IsQuotientMap.lift (f := q) hq p hqp,
    fun s => ?_, fun s => ?_⟩, map_continuous _, map_continuous _⟩, hφ⟩
  · obtain ⟨a, rfl⟩ := hp.surjective s
    exact (congrArg _ (hφ a)).trans (hψ a)
  · obtain ⟨a, rfl⟩ := hq.surjective s
    exact (congrArg _ (hψ a)).trans (hφ a)

/-- The quotient map carries every edge of the surface onto the corresponding edge of the glued
surface; the two glued edges have the same image. -/
theorem image_edgeSet (G : SelfGluing T₁ T) (a : E₁) :
    G.map '' T₁.edgeSet a = T.edgeSet (G.edgeMap a) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    rw [G.map_faceMap, ← G.side_faceMap]
    exact T.faceMap_mem_edgeSet hx
  · rintro ⟨f, k, x, hside, hx, rfl⟩
    obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
    rw [G.side_faceMap] at hside
    rcases (G.edgeMap_eq_iff _ _).1 hside with h | ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · exact ⟨_, ⟨f₁, k, x, h, hx, rfl⟩, G.map_faceMap f₁ x⟩
    · obtain ⟨g, l, e₂⟩ := T₁.side_surjective G.edge₂
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      refine ⟨_, ⟨g, l, y, e₂, hy, rfl⟩, ?_⟩
      rw [← G.map_faceMap]
      exact (map_eq_map_iff G _ _).2
        (Or.inr (Or.inr ⟨f₁, k, g, l, x, y, e₁, e₂, rfl, rfl, hx, hy, h1, h2⟩))
    · obtain ⟨g, l, e₁⟩ := T₁.side_surjective G.edge₁
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      refine ⟨_, ⟨g, l, y, e₁, hy, rfl⟩, ?_⟩
      rw [← G.map_faceMap]
      exact (map_eq_map_iff G _ _).2
        (Or.inr (Or.inl ⟨g, l, f₁, k, y, x, e₁, e₂, rfl, rfl, hy, hx, h2.symm, h1.symm⟩))

/-! ### Existence -/

/-- Any two distinct boundary edges of a triangulated surface can be glued to each other: there
is a triangulated surface, with the same faces, that is a self-gluing of the given one along
these two edges.  By `exists_homeomorph_of_edge_eq` it is unique up to homeomorphism. -/
theorem exists_selfGluing {S₁ F₁ : Type u} [TopologicalSpace S₁] {E₁ : Type w}
    (T₁ : IdealTriangulation S₁ F₁ E₁) {e₁ e₂ : E₁} (hne : e₁ ≠ e₂)
    (h₁ : T₁.IsBoundaryEdge e₁) (h₂ : T₁.IsBoundaryEdge e₂) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (E : Type w) (T : IdealTriangulation S F₁ E)
      (G : SelfGluing T₁ T), G.edge₁ = e₁ ∧ G.edge₂ = e₂ :=
  ⟨_, inferInstance, _, T₁.glued hne h₁ h₂,
    { edge₁ := e₁
      edge₂ := e₂
      faceMap := id
      edgeMap := glueEdge hne
      map := T₁.gluedMap hne
      edge_ne := hne
      faceMap_bijective := Function.bijective_id
      side_faceMap := fun _ _ => rfl
      edgeMap_eq_iff := glueEdge_eq_iff hne
      isBoundaryEdge₁ := h₁
      isBoundaryEdge₂ := h₂
      map_faceMap := T₁.gluedMap_faceMap hne h₁ h₂ }, rfl, rfl⟩

/-! ### Examples -/

/-- The labelling of a triangle with its sides `0` and `1` glued to each other. -/
def monogonSide : Fin 1 → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- The ideal triangle with two sides glued to each other: a disc with one puncture inside and
one puncture on its boundary. -/
def monogon : IdealTriangulation (IdealRealization monogonSide) (Fin 1) (Fin 2) :=
  ofSide monogonSide (by decide) (by unfold SideLeTwo; decide)

/-- The triangle with two sides glued to each other is a self-gluing of the triangle. -/
def monogonSelfGluing : SelfGluing triangle monogon where
  edge₁ := 0
  edge₂ := 1
  faceMap := id
  edgeMap := ![0, 0, 1]
  map := IdealRealization.map id (by decide) ![0, 0, 1] (by decide)
  edge_ne := by decide
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap := by decide
  edgeMap_eq_iff := by decide
  map_faceMap := fun _ _ => rfl

/-- In the triangle with two sides glued, the glued edge is interior and the third side is the
only boundary edge. -/
theorem monogon_isBoundaryEdge_iff (e : Fin 2) : monogon.IsBoundaryEdge e ↔ e = 1 := by
  unfold IsBoundaryEdge ExistsUnique
  revert e
  decide

/-- The labelling of the square with its opposite sides `1` and `3` glued to each other. -/
def annulusSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3]]

/-- The annulus with one puncture on each boundary circle, triangulated by two arcs joining the
punctures. -/
def annulus : IdealTriangulation (IdealRealization annulusSide) (Fin 2) (Fin 4) :=
  ofSide annulusSide (by decide) (by unfold SideLeTwo; decide)

/-- The punctured annulus is the square with two opposite sides glued to each other. -/
def annulusSelfGluing : SelfGluing square annulus where
  edge₁ := 1
  edge₂ := 3
  faceMap := id
  edgeMap := ![0, 1, 2, 1, 3]
  map := IdealRealization.map id (by decide) ![0, 1, 2, 1, 3] (by decide)
  edge_ne := by decide
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap := by decide
  edgeMap_eq_iff := by decide
  map_faceMap := fun _ _ => rfl

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, triangulated by three arcs. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured torus is the punctured annulus with its two boundary edges glued to each
other: the square with both pairs of opposite sides glued. -/
def torusSelfGluing : SelfGluing annulus torus where
  edge₁ := 2
  edge₂ := 3
  faceMap := id
  edgeMap := ![0, 1, 2, 2]
  map := IdealRealization.map id (by decide) ![0, 1, 2, 2] (by decide)
  edge_ne := by decide
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap := by decide
  edgeMap_eq_iff := by decide
  map_faceMap := fun _ _ => rfl

/-- The once-punctured torus has no boundary edge. -/
theorem torus_not_isBoundaryEdge (e : Fin 3) : ¬ torus.IsBoundaryEdge e := by
  unfold IsBoundaryEdge ExistsUnique
  revert e
  decide

/-- The edge form of the once-punctured torus, computed through the two self-gluings from the
edge form of the square: the edges `1` and `0` of the torus share two corners. -/
theorem edgeForm_torus_one_zero :
    edgeForm torus.side (Pi.single 1 1) (Pi.single 0 1) = 2 := by
  rw [edgeForm_eq torusSelfGluing, edgeForm_eq annulusSelfGluing]
  simp [edgeForm_apply, square, ofSide, squareSide, torusSelfGluing, annulusSelfGluing,
    Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]

/-- A triangle is not a self-gluing of itself: a self-gluing removes an edge. -/
theorem isEmpty_selfGluing_triangle : IsEmpty (SelfGluing triangle triangle) :=
  ⟨fun G => by
    have h := card_edge G
    simp at h⟩

/-- The triangle with two sides glued is not a self-gluing of the square: a self-gluing keeps
the faces. -/
theorem isEmpty_selfGluing_square_monogon : IsEmpty (SelfGluing square monogon) :=
  ⟨fun G => by
    have h := card_face G
    simp at h⟩

/-- The once-punctured torus is not obtained from the square by a single self-gluing: two pairs
of sides have to be glued. -/
theorem isEmpty_selfGluing_square_torus : IsEmpty (SelfGluing square torus) :=
  ⟨fun G => by
    have h := card_edge G
    simp at h⟩

/-- The triangle with two sides glued is a self-gluing of the triangle. -/
theorem nonempty_selfGluing_monogon : Nonempty (SelfGluing triangle monogon) :=
  ⟨monogonSelfGluing⟩

end Surface.IdealTriangulation.SelfGluingSanity
