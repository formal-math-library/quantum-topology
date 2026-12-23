/-
Tests for the edges of a gluing with free faces.
-/
import Canon.Lemmas.Links3.NormalSurface.TwistedTetrahedron
import Canon.Lemmas.Links3.Triangulation.TwoTetrahedra
import Canon.Published3.NormalSurface.ElementaryDisc.Sanity
import Canon.Published3.Triangulation.Edges
import Canon.Published3.Triangulation.GluingEdge

/-!
# Edges of a gluing with free faces: tests

* `mk_eq_mk_iff`: edges of tetrahedra form one edge exactly when they have the same image in the
  glued space.
* `exists_equiv_triangulationEdge`: without free faces, the edges are those of `TriangulationEdge`.
* `card_of_free`: tetrahedra that are not glued have six edges each.
* `card_twoTetrahedra`: two tetrahedra with a common face have nine edges.
* `mk_twistedTetrahedron`: three edges of one tetrahedron that form one edge.
-/

namespace Published3.GluingEdgeSanity

open TuraevViro TwoTetrahedra ElementaryDiscSanity

variable {n : ℕ} {G : PartialGluing n}

/-- The edge of the glued space formed by an edge of a tetrahedron. -/
def mk (G : PartialGluing n) (x : Fin n × TetrahedronEdge) : GluingEdge G :=
  Quot.mk _ x

/-- The image of an edge of a tetrahedron in the glued space. -/
def edgeImage (G : PartialGluing n) (x : Fin n × TetrahedronEdge) : Set G.space :=
  {p | ∃ y : stdSimplex ℝ (Fin 4), (∀ c, (y : Fin 4 → ℝ) c ≠ 0 → c ∈ x.2.1) ∧
    Quot.mk G.Glued ⟨x.1, y⟩ = p}

/-- If a point inside an edge of a tetrahedron is glued to another point, then that point lies
inside an edge, which forms the same edge of the glued space. -/
theorem exists_edge_of_glued {u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (h : G.Glued u v)
    (s : TetrahedronEdge) (hs : ∀ c, (u.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s.1) :
    ∃ s' : TetrahedronEdge, (∀ c, (v.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s'.1) ∧
      mk G (v.1, s') = mk G (u.1, s) := by
  obtain ⟨a, f, σ, hp, ha, hf, hc⟩ := h
  refine ⟨⟨s.1.map σ, fun h => s.2 ((Sym2.isDiag_map σ.injective).1 h)⟩, fun c => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    rw [hc, hs, Sym2.mem_map]
    simp
  · exact (Quot.sound ⟨a, f, σ, hp, fun h => (hs a).2 h ha, hf, rfl⟩).symm

/-- If a point inside an edge of a tetrahedron is the same point of the glued space as another one,
then that point lies inside an edge, which forms the same edge of the glued space. -/
theorem exists_edge_of_eq {u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk G.Glued u = Quot.mk G.Glued v) (s : TetrahedronEdge)
    (hs : ∀ c, (u.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s.1) : ∃ s' : TetrahedronEdge,
      (∀ c, (v.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s'.1) ∧ mk G (v.1, s') = mk G (u.1, s) := by
  have h1 : ∀ x y, Relation.ReflTransGen G.Glued x y → ∀ s : TetrahedronEdge,
      (∀ c, (x.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s.1) → ∃ s' : TetrahedronEdge,
      (∀ c, (y.2 : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s'.1) ∧ mk G (y.1, s') = mk G (x.1, s) := by
    intro x y h s hs
    induction h with
    | refl => exact ⟨s, hs, rfl⟩
    | tail _ h ih =>
      obtain ⟨s', hs', e⟩ := ih
      obtain ⟨s'', hs'', e'⟩ := exists_edge_of_glued h s' hs'
      exact ⟨s'', hs'', e'.trans e⟩
  have h2 := Quot.eqvGen_exact h
  refine h1 u v ?_ s hs
  clear hs h
  have : Std.Symm G.Glued := ⟨fun _ _ => glued_symm⟩
  induction h2 with
  | rel _ _ h => exact .single h
  | refl _ => exact .refl
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The gluings of edges go both ways. -/
theorem gluesEdge_symm {x y : Fin n × TetrahedronEdge} (h : GluesEdge G x y) :
    GluesEdge G y x := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := y
  obtain ⟨a, ⟨t'', b⟩, σ, hp, ha, rfl, hs⟩ := h
  refine ⟨b, _, _, G.pairing_symm _ _ _ hp, fun h => ha ?_, rfl, ?_⟩
  · obtain ⟨c, hc, e⟩ := Sym2.mem_map.1 (hs ▸ h)
    obtain rfl : c = a := σ.injective (e.trans (G.pairing_opposite _ _ _ hp).symm)
    exact hc
  · change s'.1.map (σ⁻¹ : Equiv.Perm (Fin 4)) = s.1
    rw [← hs, Sym2.map_map]
    simp

/-- Edges that are glued have the same image. -/
theorem edgeImage_subset {x y : Fin n × TetrahedronEdge} (h : GluesEdge G x y) :
    edgeImage G x ⊆ edgeImage G y := by
  obtain ⟨a, f, σ, hp, ha, hf, hs⟩ := h
  rintro _ ⟨p, hc, rfl⟩
  refine ⟨⟨fun c => (p : Fin 4 → ℝ) (σ.symm c), fun c => p.2.1 _,
    (Equiv.sum_comp σ.symm _).trans p.2.2⟩, fun c h => ?_, ?_⟩
  · rw [← hs, Sym2.mem_map]
    exact ⟨_, hc _ h, σ.apply_symm_apply c⟩
  · exact (Quot.sound ⟨a, f, σ, hp, not_not.1 fun h => ha (hc a h), hf,
      fun c => congrArg (p : Fin 4 → ℝ) (σ.symm_apply_apply c)⟩).symm

/-- **The edges in the space**: edges of tetrahedra form the same edge of the glued space exactly
when they have the same image. -/
theorem mk_eq_mk_iff (x y : Fin n × TetrahedronEdge) :
    mk G x = mk G y ↔ edgeImage G x = edgeImage G y := by
  constructor
  · exact congrArg (Quot.lift (edgeImage G) fun _ _ h =>
      (edgeImage_subset h).antisymm (edgeImage_subset (gluesEdge_symm h)))
  · intro h
    obtain ⟨t, ⟨e, he⟩⟩ := x
    induction e using Sym2.ind with
    | _ k l =>
      have hkl : k ≠ l := fun h => he (Sym2.mk_isDiag_iff.2 h)
      have h1 (c) : (midpoint k l : Fin 4 → ℝ) c ≠ 0 ↔ c ∈ s(k, l) := by
        rw [midpoint_apply, Sym2.mem_iff]
        by_cases hk : c = k <;> by_cases hl : c = l <;> simp [hk, hl, hkl, hkl.symm]
      obtain ⟨q, hq, hqe⟩ := h.subset ⟨midpoint k l, fun c => (h1 c).1, rfl⟩
      obtain ⟨⟨e', he'⟩, hs', e1⟩ := exists_edge_of_eq hqe.symm ⟨s(k, l), he⟩ h1
      refine e1.symm.trans (congrArg (fun s => mk G (y.1, s)) (Subtype.ext ?_))
      induction e' using Sym2.ind with
      | _ i j =>
        refine ((Sym2.mem_and_mem_iff fun h => he' (Sym2.mk_isDiag_iff.2 h)).1 ⟨?_, ?_⟩).symm
        · exact hq i ((hs' i).2 (Sym2.mem_mk_left i j))
        · exact hq j ((hs' j).2 (Sym2.mem_mk_right i j))

/-- **Gluings without free faces**: the edges are those of the triangulation. -/
theorem exists_equiv_triangulationEdge (g : TetrahedralGluing (Fin n)) :
    ∃ e : GluingEdge g.toPartialGluing ≃ TriangulationEdge g,
      ∀ t k l (h : k ≠ l), e (mk _ (t, tetrahedronEdge k l h)) = g.edge t k l h := by
  refine ⟨Quot.congr (.refl _) fun x y => ?_, fun _ _ _ _ => rfl⟩
  constructor
  · rintro ⟨a, f, σ, hp, ha, hf, hs⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
    exact ⟨a, ha, hf, hs.symm⟩
  · rintro ⟨a, ha, hf, hs⟩
    exact ⟨a, _, _, rfl, ha, hf, hs.symm⟩

/-- Tetrahedra that are not glued have six edges each. -/
theorem card_of_free (h : ∀ f, G.pairing f = none) : Nat.card (GluingEdge G) = 6 * n := by
  have e : GluingEdge G ≃ Fin n × TetrahedronEdge :=
    { toFun := Quot.lift id fun x y hxy => by
        obtain ⟨a, f, σ, hp, -⟩ := hxy
        exact absurd ((h _).symm.trans hp) (Option.some_ne_none _).symm
      invFun := Quot.mk _
      left_inv := by rintro ⟨x⟩; rfl
      right_inv := fun _ => rfl }
  have h6 : Fintype.card TetrahedronEdge = 6 := by decide
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h6,
    Fintype.card_fin, mul_comm]

/-- **Two tetrahedra with a common face** have nine edges: three in the common face and three more
in each of the tetrahedra. -/
theorem card_twoTetrahedra : Nat.card (GluingEdge twoTetrahedra) = 9 := by
  let r (x : Fin 2 × TetrahedronEdge) : Fin 2 × TetrahedronEdge :=
    if 3 ∈ x.2.1 then x else (0, x.2)
  have hr (x y) (h : GluesEdge twoTetrahedra x y) : r x = r y := by
    obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    obtain ⟨a, f, σ, hp, ha, hf, hs⟩ := h
    simp only [twoTetrahedra] at hp
    split_ifs at hp with h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
    obtain rfl : a = 3 := h3
    obtain rfl : s = s' := Subtype.ext (by simpa using hs)
    simp [r, ha]
  have e : GluingEdge twoTetrahedra ≃ {x : Fin 2 × TetrahedronEdge // 3 ∈ x.2.1 ∨ x.1 = 0} :=
    { toFun := Quot.lift (fun x => ⟨r x, by by_cases h : 3 ∈ x.2.1 <;> simp [r, h]⟩)
        fun x y h => Subtype.ext (hr x y h)
      invFun := fun x => mk _ x
      left_inv := by
        rintro ⟨t, s⟩
        by_cases h : 3 ∈ s.1
        · exact congrArg (mk _) (if_pos h)
        · refine (congrArg (mk _) (if_neg h)).trans ?_
          fin_cases t
          · rfl
          · exact Quot.sound ⟨3, (1, 3), 1, rfl, h, rfl, by simp⟩
      right_inv := by
        rintro ⟨⟨t, s⟩, h⟩
        refine Subtype.ext ?_
        by_cases h3 : 3 ∈ s.1
        · exact if_pos h3
        · obtain rfl : t = 0 := h.resolve_left h3
          exact if_neg h3 }
  have h9 : Fintype.card {x : Fin 2 × TetrahedronEdge // 3 ∈ x.2.1 ∨ x.1 = 0} = 9 := by decide
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, h9]

/-- **A twisted tetrahedron**: the gluing of two of its faces takes the edge 12 to 13, and 13 to
03. -/
theorem mk_twistedTetrahedron :
    mk NormalSurface.twistedTetrahedron (0, tetrahedronEdge 1 2) = mk _ (0, tetrahedronEdge 1 3) ∧
      mk NormalSurface.twistedTetrahedron (0, tetrahedronEdge 1 3) =
        mk _ (0, tetrahedronEdge 0 3) := by
  constructor <;>
    exact Quot.sound ⟨0, (0, 2), NormalSurface.twistedMap, rfl, by decide, rfl, by decide⟩

end Published3.GluingEdgeSanity
