import Canon.Published2.FatGraph.Triangulation
import Canon.Skein.Teichmuller.Higher.Triangulation
import Canon.Topology.Surface.MarkedSurface.Triangulation

/-!
# Tests for the fat graph dual to an ideal triangulation

The edges of the dual graph are those of the triangulation, and every vertex has three edge ends.
For the once-punctured torus and for the sphere with three punctures the graph has the Euler
characteristic of the closed surface.  The construction undoes the dual triangulation of a trivalent
ribbon graph.
-/

namespace Published2.FatGraph.TriangulationSanity

open Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}
  (hT : ∀ e, ¬ T.IsBoundaryEdge e)

/-- The reverse of an oriented edge is the other side that is glued to it. -/
theorem reverse_eq_iff {p q : F × Fin 3} : (ofTriangulation T hT).reverse p = q ↔
    q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 := by
  have h := existsUnique_side T hT p
  exact ⟨fun e => e ▸ h.choose_spec.1, fun e => h.unique h.choose_spec.1 e⟩

/-- The edges of the graph are those of the triangulation. -/
theorem side_eq_iff {p q : F × Fin 3} : T.side q.1 q.2 = T.side p.1 p.2 ↔
    q = p ∨ q = (ofTriangulation T hT).reverse p := by
  constructor
  · intro h
    by_cases hq : q = p
    · exact .inl hq
    · exact .inr ((reverse_eq_iff hT).2 ⟨hq, h⟩).symm
  · rintro (rfl | rfl)
    · rfl
    · exact ((reverse_eq_iff hT).1 rfl).2

/-- Every vertex has three edge ends. -/
theorem card_target (f : F) : Nat.card {p // (ofTriangulation T hT).target p = f} = 3 := by
  let e : {p : F × Fin 3 // p.1 = f} ≃ Fin 3 :=
    { toFun := fun p => p.1.2
      invFun := fun k => ⟨(f, k), rfl⟩
      left_inv := fun ⟨⟨_, k⟩, h⟩ => by subst h; rfl
      right_inv := fun k => rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin 3)

/-- Every plaquette contains a marked point, a vertex of the triangulation. -/
theorem markedPlaquette_eq : (ofTriangulation T hT).markedPlaquette = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  rcases p with q | x
  · obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨i, trivial, rfl⟩
  · exact (x.2 (x.1, 0) rfl).elim

/-- The half-edges of the dual graph, with the rotation and the pairing by which the library finds
its loops, are those of the fat graph. -/
theorem dualFatGraph_eq {Δ : CombinatorialTriangulation} {T : IdealTriangulation S Δ.Face Δ.Edge}
    (hT : ∀ e, ¬ T.IsBoundaryEdge e) (h : T.side = Δ.side) :
    Δ.dualFatGraph = ((ofTriangulation T hT).target, (ofTriangulation T hT).next⁻¹,
      (ofTriangulation T hT).reverse) := by
  refine Prod.ext rfl (Prod.ext (Equiv.ext fun p => rfl) (funext fun p => ?_))
  have hp : ∃ q, q ≠ p ∧ Δ.side q.1 q.2 = Δ.side p.1 p.2 := h ▸ (existsUnique_side T hT p).exists
  exact (dif_pos hp).trans ((reverse_eq_iff hT).2
    ⟨hp.choose_spec.1, by rw [h]; exact hp.choose_spec.2⟩).symm

/-- A trivalent ribbon graph is the dual graph of its dual triangulation. -/
theorem reverse_dualTriangulation {Γ : TrivalentRibbonGraph}
    {T : IdealTriangulation S Γ.Vertex Γ.Edge} (hT : ∀ e, ¬ T.IsBoundaryEdge e)
    (h : T.side = Γ.dualTriangulation.side) : (ofTriangulation T hT).reverse = Γ.pair := by
  funext p
  obtain ⟨hne, hs⟩ := (reverse_eq_iff hT (p := p)).1 rfl
  set q := (ofTriangulation T hT).reverse p
  rw [h] at hs
  have hs' : ({q, Γ.pair q} : Finset _) = {p, Γ.pair p} := congrArg Subtype.val hs
  have hq := Finset.mem_insert_self q {Γ.pair q}
  rw [hs'] at hq
  exact Finset.mem_singleton.1 ((Finset.mem_insert.1 hq).resolve_left hne)

/-- The ideal triangulation of the once-punctured torus: two triangles, each side of one glued to
the side of the other with the same number. -/
def torus : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3)
    where
  side _ k := k
  finite_faces := inferInstance
  side_surjective e := ⟨0, e, rfl⟩
  side_le_two := by decide
  toHomeomorph := Homeomorph.refl _

/-- The ideal triangulation of the sphere with three punctures: two triangles glued along their
boundaries. -/
def sphere : IdealTriangulation (IdealRealization fun (f : Fin 2) (k : Fin 3) =>
    if f = 0 then k else -k) (Fin 2) (Fin 3) where
  side f k := if f = 0 then k else -k
  finite_faces := inferInstance
  side_surjective e := ⟨0, e, rfl⟩
  side_le_two := by decide
  toHomeomorph := Homeomorph.refl _

theorem torus_not_boundary (e : Fin 3) : ¬ torus.IsBoundaryEdge e := fun ⟨p, _, h⟩ => by
  have h0 := h (0, e) rfl
  have h1 := h (1, e) rfl
  exact zero_ne_one (congrArg Prod.fst (h0.trans h1.symm))

theorem sphere_not_boundary (e : Fin 3) : ¬ sphere.IsBoundaryEdge e := fun ⟨p, _, h⟩ => by
  have h0 := h (0, e) rfl
  have h1 := h (1, -e) (neg_neg e)
  exact zero_ne_one (congrArg Prod.fst (h0.trans h1.symm))

/-- The Euler characteristic, from the face permutation. -/
theorem eulerChar_eq {σ : Equiv.Perm (F × Fin 3)}
    (h : ∀ p, σ p ≠ ((ofTriangulation T hT).next p) ∧
      T.side (σ p).1 (σ p).2 = T.side (p.1) (p.2 - 1)) :
    (ofTriangulation T hT).eulerChar = Nat.card F - (Nat.card (F × Fin 3) / 2 : ℕ) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  have hσ : (ofTriangulation T hT).facePerm = σ :=
    Equiv.ext fun p => (reverse_eq_iff hT).2 (h p)
  have : IsEmpty {x : F // ∀ i, (ofTriangulation T hT).target i ≠ x} :=
    ⟨fun x => x.2 (x.1, 0) rfl⟩
  rw [FatGraph.eulerChar, FatGraph.Plaquette, hσ, Nat.card_congr (Equiv.sumEmpty _ _)]

local instance (σ : Equiv.Perm (Fin 2 × Fin 3)) :
    DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
  inferInstanceAs (DecidableRel σ.SameCycle)

/-- The dual graph of the once-punctured torus lies on a closed surface of Euler characteristic
`0`. -/
theorem eulerChar_torus : (ofTriangulation torus torus_not_boundary).eulerChar = 0 := by
  rw [eulerChar_eq torus_not_boundary
    (σ := Equiv.prodCongr (Equiv.addRight 1) (Equiv.subRight 1)) (by decide)]
  simp only [Nat.card_eq_fintype_card]
  decide

/-- The dual graph of the sphere with three punctures lies on a closed surface of Euler
characteristic `2`. -/
theorem eulerChar_sphere : (ofTriangulation sphere sphere_not_boundary).eulerChar = 2 := by
  rw [eulerChar_eq sphere_not_boundary
    (σ := Equiv.prodCongr (Equiv.addRight 1) (Equiv.subLeft 1)) (by decide)]
  simp only [Nat.card_eq_fintype_card]
  decide

end Published2.FatGraph.TriangulationSanity
