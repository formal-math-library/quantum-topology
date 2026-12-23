/-
Tests of the layering steps.
-/
import Canon.Published3.Triangulation.LayeringStep
import Canon.ThreeDIndex.Subordinate

/-!
# Tests of the layering steps

* The number of the exposed faces does not change, and the new tetrahedron has two of them.
* The two covered faces have two vertices in common, so nothing can be layered onto a single face or
  onto disjoint faces.
* The layered triangulations of polygonal pillows of the library are those that are built by
  layering steps.
* A tetrahedron layered onto two faces of another one.
-/

namespace Published3.LayeringStepSanity

open TuraevViro.GluedTetrahedra
open scoped Manifold

section General

variable {τ V : Type*} {g : TetrahedralGluing τ} {v : τ → Fin 4 → V} {X Y : Set (τ × Fin 4)}
  {t : τ}

private theorem ncard_two {a a' : Fin 4} (h : a ≠ a') : {c | c ≠ a ∧ c ≠ a'}.ncard = 2 := by
  have e : {c | c ≠ a ∧ c ≠ a'} = ((Finset.univ.filter fun c => c ≠ a ∧ c ≠ a' : Finset (Fin 4)) :
      Set (Fin 4)) := by simp
  rw [e, Set.ncard_coe_finset]
  clear e
  revert a a'
  decide

/-- The vertices of a covered face are those of the face that covers it. -/
private theorem image_partner {f : τ × Fin 4} (h : CoversFace g v X f) :
    v (g.partner f).1 '' {b | b ≠ (g.partner f).2} = v f.1 '' {b | b ≠ f.2} := by
  have e : {b | b ≠ (g.partner f).2} = g.vertexMap f '' {b | b ≠ f.2} := by
    ext b
    rw [← g.vertexMap_self f]
    constructor
    · exact fun hb => ⟨(g.vertexMap f).symm b, fun e => hb (by simp [← e]), by simp⟩
    · rintro ⟨c, hc, rfl⟩
      exact (g.vertexMap f).injective.ne hc
  rw [e, Set.image_image]
  exact Set.image_congr h.2

/-- The two covered faces have exactly two vertices in common, the ends of the flipped diagonal. -/
theorem exists_common_edge (h : IsLayeringStep g v X t Y) : ∃ s ∈ X, ∃ s' ∈ X, s ≠ s' ∧
    (v s.1 '' {b | b ≠ s.2} ∩ v s'.1 '' {b | b ≠ s'.2}).ncard = 2 := by
  obtain ⟨-, ht, a, a', ha, hs, hs', -⟩ := h
  refine ⟨_, hs.1, _, hs'.1, fun e => ha ?_, ?_⟩
  · have := congrArg g.partner e
    rw [g.partner_partner, g.partner_partner] at this
    exact congrArg Prod.snd this
  · rw [image_partner hs, image_partner hs', ← Set.image_inter ht,
      Set.ncard_image_of_injective _ ht]
    exact ncard_two ha

/-- Nothing can be layered onto a single exposed face. -/
theorem not_isLayeringStep_singleton (s : τ × Fin 4) : ¬IsLayeringStep g v {s} t Y := by
  intro h
  obtain ⟨_, rfl, _, rfl, h, -⟩ := exists_common_edge h
  exact h rfl

/-- Nothing can be layered onto exposed faces that have no vertex in common. -/
theorem not_isLayeringStep_of_disjoint
    (h : ∀ s ∈ X, ∀ s' ∈ X, s ≠ s' → ∀ b, b ≠ s.2 → ∀ b', b' ≠ s'.2 → v s.1 b ≠ v s'.1 b') :
    ¬IsLayeringStep g v X t Y := by
  intro hl
  obtain ⟨s, hs, s', hs', hne, h2⟩ := exists_common_edge hl
  obtain ⟨_, ⟨b, hb, rfl⟩, b', hb', e⟩ := Set.nonempty_of_ncard_ne_zero (h2.trans_ne two_ne_zero)
  exact h s hs s' hs' hne b hb b' hb' e.symm

/-- Exactly two faces of the new tetrahedron are exposed. -/
theorem ncard_new_faces (h : IsLayeringStep g v X t Y) : {a | (t, a) ∈ Y}.ncard = 2 := by
  obtain ⟨ht, -, a, a', ha, -, -, rfl⟩ := h
  rw [← ncard_two ha]
  congr 1
  ext c
  simp [ht]

/-- The number of the exposed faces does not change. -/
theorem ncard_eq (h : IsLayeringStep g v X t Y) (hX : X.Finite) : Y.ncard = X.ncard := by
  obtain ⟨ht, -, a, a', ha, hs, hs', rfl⟩ := h
  have e : {y : τ × Fin 4 | y.1 = t ∧ y.2 ≠ a ∧ y.2 ≠ a'} = Prod.mk t '' {c | c ≠ a ∧ c ≠ a'} := by
    ext ⟨u, c⟩
    simp [eq_comm]
    tauto
  have h2 : ({g.partner (t, a), g.partner (t, a')} : Set (τ × Fin 4)) ⊆ X := by
    rintro _ (rfl | rfl)
    exacts [hs.1, hs'.1]
  have hne : g.partner (t, a) ≠ g.partner (t, a') := fun e => ha <| by
    have := congrArg g.partner e
    rw [g.partner_partner, g.partner_partner] at this
    exact congrArg Prod.snd this
  have hd : Disjoint (X \ {g.partner (t, a), g.partner (t, a')})
      {y : τ × Fin 4 | y.1 = t ∧ y.2 ≠ a ∧ y.2 ≠ a'} := by
    refine Set.disjoint_left.2 fun y hy hy' => ht y.2 ?_
    rw [← hy'.1]
    exact hy.1
  rw [Set.ncard_union_eq hd hX.sdiff (e ▸ (Set.toFinite _).image _), e,
    Set.ncard_image_of_injective _ (Prod.mk_right_injective t), ncard_two ha,
    ← Set.ncard_pair hne, Set.ncard_sdiff_add_ncard_of_subset h2 hX]

end General

/-- Two tetrahedra are glued along all four faces.  When two faces of the first are exposed and the
second is layered onto them, its other two faces are exposed afterwards. -/
theorem isLayeringStep_two : IsLayeringStep
    ⟨fun f => (f.1 + 1, f.2), fun _ => 1, by decide, by decide, fun _ => rfl, fun _ => rfl⟩
    (fun (_ : Fin 2) b => b) {(0, 0), (0, 1)} 1 {(1, 2), (1, 3)} := by
  refine ⟨by simp, fun _ _ => id, 0, 1, by simp, ⟨by simp, fun _ _ => rfl⟩,
    ⟨by simp, fun _ _ => rfl⟩, ?_⟩
  ext ⟨u, c⟩
  simp
  revert u c
  decide

section Lifts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : TuraevViro.GluedTetrahedra M} {S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M)}
  {g : TetrahedralGluing (T.Lift S)} {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
  {X Y : Set (T.Lift S × Fin 4)} {L : T.Lift S} {l : List (T.Lift S)}

private theorem sideVertices_partner
    (hv : ∀ s b, b ≠ s.2 → v (g.partner s).1 (g.vertexMap s b) = v s.1 b) (s : T.Lift S × Fin 4) :
    sideVertices v (g.partner s) = sideVertices v s :=
  image_partner (X := Set.univ) ⟨trivial, hv s⟩

/-- A tetrahedron that covers two triangles of a polygon has four different vertices. -/
private theorem injective_of_mem
    (hv : ∀ s b, b ≠ s.2 → v (g.partner s).1 (g.vertexMap s b) = v s.1 b)
    (hX : IsPolygonTriangulation v F X) {a a' : Fin 4} (ha : a ≠ a') (h : g.partner (L, a) ∈ X)
    (h' : g.partner (L, a') ∈ X) : (v L).Injective := by
  have hinj : ∀ {c : Fin 4}, g.partner (L, c) ∈ X → Set.InjOn (v L) {b | b ≠ c} := fun {c} hc => by
    refine Set.injOn_of_ncard_image_eq ?_ (Set.toFinite _)
    have h3 := (hX.2.2.1 _ hc).2
    rw [sideVertices_partner hv] at h3
    refine h3.trans ?_
    rw [← Set.compl_singleton_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  have hne : v L a ≠ v L a' := fun e => ha <| by
    have he : sideVertices v (L, a) = sideVertices v (L, a') := by
      have : ∀ {c c' : Fin 4}, c ≠ c' → v L c = v L c' →
          sideVertices v (L, c) ⊆ sideVertices v (L, c') := by
        rintro c c' hc e _ ⟨b, hb, rfl⟩
        by_cases h : b = c'
        · exact ⟨c, hc, e.trans (congrArg _ h.symm)⟩
        · exact ⟨b, h, rfl⟩
      exact (this ha e).antisymm (this ha.symm e.symm)
    rw [← sideVertices_partner hv, ← sideVertices_partner hv (L, a')] at he
    exact congrArg Prod.snd (Function.Involutive.injective g.partner_partner (hX.2.1 h h' he))
  intro b c e
  by_contra hbc
  by_cases h1 : b ≠ a ∧ c ≠ a
  · exact hbc (hinj h h1.1 h1.2 e)
  by_cases h2 : b ≠ a' ∧ c ≠ a'
  · exact hbc (hinj h' h2.1 h2.2 e)
  have : b = a ∧ c = a' ∨ b = a' ∧ c = a := by
    clear * - hbc h1 h2 ha
    omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hne e, hne e.symm]

/-- The layered triangulations of polygonal pillows are those that are built by layering steps: on a
triangulation `X` of the polygon one tetrahedron is layered after another.  Here `g` is the gluing
of the lifts to hyperbolic space of the tetrahedra, and `v` gives their ideal vertices. -/
theorem isLayered_cons_iff
    (hg : ∀ s s', g.partner s = s' ↔
      s.1.IsGlued s.2 s'.1 ∧ (T.neighbourSide s.1.tet s.2).2 = s'.2)
    (hv : ∀ s b, b ≠ s.2 → v (g.partner s).1 (g.vertexMap s b) = v s.1 b)
    (hX : IsPolygonTriangulation v F X) (hL : ∀ a, (L, a) ∉ X) :
    IsLayered v F X (L :: l) Y ↔ ∃ X', IsLayeringStep g v X L X' ∧ IsLayered v F X' l Y := by
  have hglue : ∀ s a, IsGluedSide v s (L, a) ↔ g.partner (L, a) = s := fun s a => by
    have h : g.partner s = (L, a) ↔ g.partner (L, a) = s :=
      (Function.Involutive.eq_iff g.partner_partner).trans eq_comm
    rw [← h, hg]
    exact ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, (hg s (L, a)).2 h ▸ (sideVertices_partner hv s).symm⟩⟩
  constructor
  · rintro (_ | ⟨-, hs, hs', ha, h, h', hl⟩)
    obtain rfl := (hglue _ _).1 h
    obtain rfl := (hglue _ _).1 h'
    exact ⟨_, ⟨hL, injective_of_mem hv hX ha hs hs', _, _, ha, ⟨hs, hv _⟩, ⟨hs', hv _⟩, rfl⟩, hl⟩
  · rintro ⟨_, ⟨-, -, a, a', ha, h, h', rfl⟩, hl⟩
    exact .cons hX h.1 h'.1 ha ((hglue _ _).2 rfl) ((hglue _ _).2 rfl) hl

end Lifts

end Published3.LayeringStepSanity
