/-
Tests of the gluing of tetrahedra given by a simplicial complex.
-/
import Canon.Published2.ComplexGluing.Basic

/-!
# Tests of the gluing of tetrahedra given by a simplicial complex

The gluing is the only one in which every vertex of a face is glued to itself.  The five tetrahedra
in the boundary of a simplex of dimension four make up a closed complex, a single one does not.
-/

namespace Published2.ComplexGluing.BasicSanity

variable {V τ : Type*} {v : τ → Fin 4 ↪ V} (h : IsClosed v)

/-- Property. The face to which `f` is glued is the only other one with the same vertices. -/
theorem partner_eq_iff (f f' : τ × Fin 4) : (gluing h).partner f = f' ↔ f' ≠ f ∧
    ({f'.2}ᶜ : Finset (Fin 4)).map (v f'.1) = ({f.2}ᶜ : Finset (Fin 4)).map (v f.1) :=
  ⟨fun hf => hf ▸ (h f).choose_spec.1, fun hf => (h f).unique (h f).choose_spec.1 hf⟩

/-- Property. A vertex of a face is glued to the same vertex of the other tetrahedron. -/
theorem apply_vertexMap (f : τ × Fin 4) {a : Fin 4} (ha : a ≠ f.2) :
    v ((gluing h).partner f).1 ((gluing h).vertexMap f a) = v f.1 a := by
  rw [gluing, Equiv.ofBijective_apply, if_neg ha]
  exact (apply_invFun (h f).choose_spec.1.2 ha).2

/-- Property. The gluing is the only one that glues every vertex of a face to itself. -/
theorem eq_gluing_iff (g : TetrahedralGluing τ) :
    g = gluing h ↔ ∀ f, ∀ a ≠ f.2, v (g.partner f).1 (g.vertexMap f a) = v f.1 a := by
  constructor
  · rintro rfl f a ha
    exact apply_vertexMap h f ha
  · intro hg
    have hp (f : τ × Fin 4) : g.partner f = (gluing h).partner f := by
      refine ((partner_eq_iff h f _).2 ⟨g.partner_ne f, ?_⟩).symm
      ext x
      simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, rfl⟩ := (g.vertexMap f).surjective b
        have ha : a ≠ f.2 := fun ha => hb (by rw [ha, g.vertexMap_self])
        exact ⟨a, ha, (hg f a ha).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨g.vertexMap f a, fun hb => ha ((g.vertexMap f).injective
          (hb.trans (g.vertexMap_self f).symm)), hg f a ha⟩
    have hm (f : τ × Fin 4) : g.vertexMap f = (gluing h).vertexMap f := by
      ext1 a
      by_cases ha : a = f.2
      · rw [ha, g.vertexMap_self, hp, (gluing h).vertexMap_self]
      · refine (v ((gluing h).partner f).1).injective ?_
        rw [apply_vertexMap h f ha, ← hp, hg f a ha]
    revert hp hm
    generalize gluing h = k
    intro hp hm
    obtain ⟨p, m, _, _, _, _⟩ := g
    obtain ⟨p', m', _, _, _, _⟩ := k
    obtain rfl : p = p' := funext hp
    obtain rfl : m = m' := funext hm
    rfl

/-- Property. Points that are glued together are the same point of the polyhedron. -/
theorem sum_eq_of_mk_eq (p q : Σ _ : τ, stdSimplex ℝ (Fin 4))
    (hpq : Quot.mk (gluing h).Glued p = Quot.mk (gluing h).Glued q) :
    ∑ a, Finsupp.single (v p.1 a) (p.2 a) = ∑ a, Finsupp.single (v q.1 a) (q.2 a) := by
  refine congrArg (Quot.lift (fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
    ∑ a, Finsupp.single (v p.1 a) (p.2 a)) ?_) hpq
  rintro ⟨t, x⟩ ⟨u, y⟩ ⟨a, ha, rfl, hy⟩
  dsimp only at ha hy ⊢
  rw [← Equiv.sum_comp ((gluing h).vertexMap (t, a)) fun b =>
    Finsupp.single (v ((gluing h).partner (t, a)).1 b) (y b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = a
  · have h0 : x b = 0 := hb ▸ ha
    rw [hy b, h0, Finsupp.single_zero, Finsupp.single_zero]
  · rw [hy b, apply_vertexMap h (t, a) hb]

/-- Example. The tetrahedra in the boundary of the simplex with the vertices `0`, `1`, `2`, `3`, and
`4` make up a complex without boundary; the tetrahedron `t` has all vertices except `t`. -/
theorem isClosed_boundary : IsClosed fun t : Fin 5 => t.succAboveEmb :=
  (by decide : ∀ f : Fin 5 × Fin 4, ∃ f' : Fin 5 × Fin 4, (f' ≠ f ∧
    ({f'.2}ᶜ : Finset (Fin 4)).map f'.1.succAboveEmb =
      ({f.2}ᶜ : Finset (Fin 4)).map f.1.succAboveEmb) ∧
    ∀ g : Fin 5 × Fin 4, g ≠ f ∧ ({g.2}ᶜ : Finset (Fin 4)).map g.1.succAboveEmb =
      ({f.2}ᶜ : Finset (Fin 4)).map f.1.succAboveEmb → g = f')

/-- Value. The face `1 2 4` of the tetrahedron `1 2 3 4` is glued to the tetrahedron `0 1 2 4`.  The
number of the vertex `1` is `0` in the first and `1` in the second. -/
theorem gluing_boundary (h : IsClosed fun t : Fin 5 => t.succAboveEmb) :
    (gluing h).partner (0, 2) = (3, 0) ∧ (gluing h).vertexMap (0, 2) 0 = 1 := by
  have h1 : (gluing h).partner (0, 2) = (3, 0) := (partner_eq_iff h _ _).2 (by decide)
  have h2 := apply_vertexMap h (0, 2) (a := 0) (by decide)
  rw [h1] at h2
  exact ⟨h1, (Fin.succAboveEmb (3 : Fin 5)).injective (h2.trans (by decide))⟩

/-- Non-example. A single tetrahedron is not a complex without boundary. -/
theorem not_isClosed_single (v : Unit → Fin 4 ↪ V) : ¬ IsClosed v := by
  intro h
  obtain ⟨⟨⟨⟩, a⟩, ⟨hne, hf⟩, -⟩ := h ((), 0)
  have h0 : v () 0 ∈ ({a}ᶜ : Finset (Fin 4)).map (v ()) :=
    Finset.mem_map_of_mem _ (by simpa using fun ha : 0 = a => hne (by rw [ha]))
  rw [hf] at h0
  obtain ⟨b, hb, hb0⟩ := Finset.mem_map.1 h0
  exact (by simpa using hb : b ≠ 0) ((v ()).injective hb0)

end Published2.ComplexGluing.BasicSanity
