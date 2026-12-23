/-
Tests for the edges of a triangulation.
-/
import Canon.Lemmas.Hyperbolic.FigureEightEdgeClasses
import Canon.Published3.Triangulation.Edges
import Canon.Published2.FacePairing.Sanity
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the edges of a triangulation

* The edges of a triangulation are the images of the edges of its tetrahedra in the triangulated
  space.
* They are the edges of `GluedTetrahedra.Edge`.
* The triangulation of the complement of the figure-eight knot by two tetrahedra has two edges.
-/

namespace Published3.EdgesSanity

open Published2.FacePairing Published2.FacePairingSanity TetrahedralGluing.Sanity TuraevViro

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The edges on whose inner points a point of the triangulated space lies: one or none. -/
def edgesAt : g.space → Set g.Edge :=
  Quot.lift (fun x => {e | ∃ s : TetrahedronEdge, (∀ c, (x.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s.1) ∧
    Quot.mk _ (x.1, s) = e}) (by
      have key : ∀ x y, g.Glued x y → ∀ s : TetrahedronEdge,
          (∀ c, (x.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s.1) → ∃ s' : TetrahedronEdge,
            (∀ c, (y.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s'.1) ∧
              (Quot.mk _ (y.1, s') : g.Edge) = Quot.mk _ (x.1, s) := by
        rintro x y ⟨a, ha, hp, hc⟩ s hs
        refine ⟨⟨s.1.map (g.vertexMap (x.1, a)), fun h => s.2 ?_⟩, fun c => ?_, ?_⟩
        · exact (Sym2.isDiag_map (g.vertexMap (x.1, a)).injective).1 h
        · obtain ⟨c, rfl⟩ := (g.vertexMap (x.1, a)).surjective c
          rw [hc, hs, Sym2.mem_map]
          simp
        · exact (Quot.sound ⟨a, fun h => (hs a).2 h ha, hp, rfl⟩).symm
      intro x y h
      ext e
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact key x y h s hs
      · rintro ⟨s, hs, rfl⟩
        exact key y x (glued_symm g h) s hs)

/-- A point of the edge `k l` of a tetrahedron lies on the inner points of no other edge. -/
theorem edgesAt_edgePoint_subset (t : τ) {k l : Fin 4} (h : k ≠ l) (s : unitInterval) :
    edgesAt g (Quot.mk _ (edgePoint t k l s)) ⊆ {g.edge t k l h} := by
  rintro _ ⟨⟨p, hp⟩, hs, rfl⟩
  induction p using Sym2.ind with
  | _ a b =>
    have key : ∀ c, c ∈ s(a, b) → c = k ∨ c = l := fun c hc => by
      by_contra hn
      rw [not_or] at hn
      refine (hs c).2 hc ?_
      change ((1 - (s : ℝ)) • Pi.single k 1 + (s : ℝ) • Pi.single l 1 : Fin 4 → ℝ) c = 0
      simp [hn.1, hn.2]
    refine congrArg (fun e : TetrahedronEdge => (Quot.mk _ (t, e) : g.Edge)) (Subtype.ext ?_)
    have hab : a ≠ b := fun e => hp (Sym2.mk_isDiag_iff.2 e)
    rcases key a (Sym2.mem_mk_left a b) with rfl | rfl <;>
      rcases key b (Sym2.mem_mk_right a b) with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

/-- The midpoint of the edge `k l` of a tetrahedron is an inner point of that edge. -/
theorem edge_mem_edgesAt (t : τ) {k l : Fin 4} (h : k ≠ l) :
    g.edge t k l h ∈ edgesAt g (Quot.mk _ (edgePoint t k l ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  refine ⟨tetrahedronEdge k l h, fun c => ?_, rfl⟩
  change ((1 - (1 / 2 : ℝ)) • Pi.single k 1 + (1 / 2 : ℝ) • Pi.single l 1 : Fin 4 → ℝ) c ≠ 0 ↔
    c ∈ s(k, l)
  rw [Sym2.mem_iff]
  by_cases hk : c = k <;> by_cases hl : c = l
  · exact absurd (hk.symm.trans hl) h
  · subst hk; simp [hl]; norm_num
  · subst hl; simp [hk]
  · simp [hk, hl]

/-- The image of an edge of a tetrahedron depends only on the edge of the triangulation. -/
def image : TriangulationEdge g → Set g.space :=
  Quot.lift (fun x => Sym2.lift ⟨edgeImage g x.1, edgeImage_comm g x.1⟩ x.2.1) (by
    rintro ⟨t, p, hp⟩ ⟨_, _, hq⟩ ⟨a, ha, rfl, rfl⟩
    induction p using Sym2.ind with
    | _ k l =>
      rw [Sym2.mem_iff, not_or] at ha
      exact edgeImage_eq_of_face g t (Ne.symm ha.1) (Ne.symm ha.2))

/-- **The edges in the space.** The edges of a triangulation correspond to the images of the edges
of its tetrahedra in the triangulated space: edges of tetrahedra are the same edge of the
triangulation exactly when they have the same image. -/
theorem exists_equiv_edgeImage :
    ∃ e : TriangulationEdge g ≃ {E : Set g.space // ∃ t k l, k ≠ l ∧ edgeImage g t k l = E},
      ∀ t k l (h : k ≠ l), (e (g.edge t k l h) : Set g.space) = edgeImage g t k l := by
  have rep : ∀ x : TriangulationEdge g, ∃ t k l, ∃ h : k ≠ l, g.edge t k l h = x := by
    rintro ⟨t, p, hp⟩
    induction p using Sym2.ind with
    | _ k l => exact ⟨t, k, l, fun e => hp (Sym2.mk_isDiag_iff.2 e), rfl⟩
  refine ⟨Equiv.ofBijective (fun x => ⟨image g x, ?_⟩) ⟨fun x y hxy => ?_, ?_⟩,
    fun _ _ _ _ => rfl⟩
  · obtain ⟨t, k, l, h, rfl⟩ := rep x
    exact ⟨t, k, l, h, rfl⟩
  · obtain ⟨t, k, l, h, rfl⟩ := rep x
    obtain ⟨t', k', l', h', rfl⟩ := rep y
    have he : edgeImage g t k l = edgeImage g t' k' l' := congrArg Subtype.val hxy
    obtain ⟨s, hs⟩ := he.subset ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
    exact edgesAt_edgePoint_subset g t' h' s
      ((congrArg (edgesAt g) hs).superset (edge_mem_edgesAt g t h))
  · rintro ⟨_, t, k, l, h, rfl⟩
    exact ⟨g.edge t k l h, rfl⟩

/-- The edges of a tetrahedron as pairs of vertices and as sets of two vertices. -/
noncomputable def toTetEdge : TetrahedronEdge ≃ TetEdge :=
  Equiv.ofBijective (fun p => ⟨p.1.toFinset, Sym2.card_toFinset_of_not_isDiag _ p.2⟩) (by decide)

/-- Pairs of vertices are permuted like sets of vertices. -/
theorem toFinset_map (σ : Equiv.Perm (Fin 4)) (p : Sym2 (Fin 4)) :
    (p.map σ).toFinset = p.toFinset.image σ := by
  ext c
  simp [Sym2.mem_map]

/-- **Triangulated spaces.** The edges of a triangulation of a space by glued tetrahedra are the
edges of the triangulation that its face pairing and its gluing maps give. -/
theorem exists_equiv_gluedTetrahedra {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (K : TetrahedralGluing T.Tet) (hp : K.partner = (facePairing T).partner)
    (hm : K.vertexMap = (facePairing T).vertexMap) : ∃ e : TriangulationEdge K ≃ T.Edge,
      ∀ t k l (h : k ≠ l), e (K.edge t k l h) = T.edge t ⟨{k, l}, Finset.card_pair h⟩ := by
  refine ⟨⟨Quot.lift (fun x => T.edge x.1 (toTetEdge x.2)) ?_,
    Quot.lift (fun x => Quot.mk K.EdgeGlued (x.1, toTetEdge.symm x.2)) ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨t, p, h⟩ ⟨t', p', h'⟩ ⟨a, ha, ht, hq⟩
    obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (t, a)
    have h1 : (T.side (f, b)).1 = t := congrArg Prod.fst hf
    have h2 : (T.side (f, b)).2 = a := congrArg Prod.snd hf
    simp only at ht hq ha
    rw [hp, ← hf, partner_side] at ht
    rw [hm, ← hf] at hq
    cases b
    · rw [(facePairing_side T f).2] at hq
      refine Quot.sound ⟨f, h1.symm, ?_, ht.symm, ?_⟩
      · rw [h2]
        exact fun h => ha (Sym2.mem_toFinset.1 h)
      · exact (congrArg Sym2.toFinset hq).trans (toFinset_map _ _)
    · rw [(facePairing_side_true T f).2] at hq
      have hq' : p = p'.map (T.perm f) := by
        rw [hq, Sym2.map_map]
        simp
      refine (Quot.sound ⟨f, ht.symm, fun h => ha ?_, h1.symm, ?_⟩).symm
      · rw [hq', Sym2.mem_map]
        exact ⟨_, Sym2.mem_toFinset.1 h, (T.perm_apex f).trans h2⟩
      · exact (congrArg Sym2.toFinset hq').trans (toFinset_map _ _)
  · rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, rfl, hs, rfl, hs'⟩
    obtain ⟨p, rfl⟩ := toTetEdge.surjective s
    obtain ⟨p', rfl⟩ := toTetEdge.surjective s'
    simp only [Equiv.symm_apply_apply]
    refine Quot.sound ⟨(T.side (f, false)).2, fun h => hs (Sym2.mem_toFinset.2 h), ?_, ?_⟩
    · rw [hp]
      exact congrArg Prod.fst (partner_side T f false)
    · have h' : toTetEdge p' = toTetEdge ⟨p.1.map (T.perm f), fun h =>
          p.2 ((Sym2.isDiag_map (T.perm f).injective).1 h)⟩ :=
        Subtype.ext (hs'.trans (toFinset_map _ _).symm)
      rw [toTetEdge.injective h', hm]
      exact congrArg (fun σ : Equiv.Perm (Fin 4) => p.1.map σ) (facePairing_side T f).2.symm
  · rintro ⟨t, p⟩
    exact congrArg (fun q => Quot.mk K.EdgeGlued (t, q)) (toTetEdge.symm_apply_apply p)
  · rintro ⟨t, s⟩
    exact congrArg (fun q => Quot.mk T.EdgeStep (t, q)) (toTetEdge.apply_symm_apply s)
  · intro t k l h
    exact congrArg (T.edge t) (Subtype.ext Sym2.toFinset_mk_eq)

/-- **The figure-eight knot.** The triangulation of its complement by two tetrahedra has two
edges. -/
theorem card_figureEight : Nat.card (TriangulationEdge FigureEightKnot.gluing) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨FigureEightKnot.gluing.edge 0 0 1, FigureEightKnot.gluing.edge 0 0 2, fun h => ?_, ?_⟩
  · exact absurd ((FigureEightKnot.mk_eq_edge_zero_one_iff _).1 h.symm) (by decide)
  · exact Set.eq_univ_of_forall FigureEightKnot.edge_eq_or

end Published3.EdgesSanity
