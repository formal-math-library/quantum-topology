import Canon.Lemmas.Links2.ComplexGluing.Matching
import Canon.Published2.VertexColouring
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the colourings of the vertices of a triangulation
-/

namespace Published2.VertexColouring.Sanity

open TetrahedralGluing.Sanity

variable {τ V : Type*} {g g' : TetrahedralGluing τ} {c : τ → Fin 4 → V}

/-- Corners at the same point of the glued space have the same colour. -/
theorem eq_of_vertex_eq (h : IsProperColouring g c) {t t' : τ} {a a' : Fin 4}
    (hv : g.vertex t a = g.vertex t' a') : c t a = c t' a' := by
  let F (x : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Set V := {v | ∃ b, (x.2 : Fin 4 → ℝ) b = 1 ∧ c x.1 b = v}
  have hF (x y) (hxy : g.Glued x y) : F x = F y := by
    obtain ⟨t, x, hx⟩ := x
    obtain ⟨t', y, hy⟩ := y
    obtain ⟨i, hi, rfl, hc⟩ := hxy
    have hne (b : Fin 4) (hb : x b = 1) : b ≠ i := by
      rintro rfl
      exact one_ne_zero (hb.symm.trans hi)
    ext v
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, (hc b).trans hb, h.map_eq (t, i) b (hne b hb)⟩
    · rintro ⟨b', hb, rfl⟩
      obtain ⟨b, rfl⟩ := (g.vertexMap (t, i)).surjective b'
      have hb' := (hc b).symm.trans hb
      exact ⟨b, hb', (h.map_eq (t, i) b (hne b hb')).symm⟩
  have hFv (t : τ) (a : Fin 4) : Quot.lift F hF (g.vertex t a) = {c t a} := by
    ext v
    simp [TetrahedralGluing.vertex, F, Pi.single_apply, eq_comm]
  exact Set.singleton_injective (by rw [← hFv, ← hFv, hv])

/-- A proper colouring is a function on the vertices of the glued space that takes different values at
the vertices of a tetrahedron. -/
theorem isProperColouring_iff : IsProperColouring g c ↔
    (∀ t t' a a', g.vertex t a = g.vertex t' a' → c t a = c t' a') ∧ ∀ t, Function.Injective (c t) :=
  ⟨fun h ↦ ⟨fun _ _ _ _ ↦ eq_of_vertex_eq h, fun t _ _ hab ↦ not_imp_not.1 (h.ne t _ _) hab⟩,
    fun h ↦ ⟨fun f _ ha ↦ (h.1 _ _ _ _ (vertex_eq_vertex g f.1 ha)).symm, fun t _ _ ↦ (h.2 t).ne⟩⟩

/-- With a proper colouring the gluing maps are determined by the pairs of glued faces. -/
theorem eq_of_partner_eq (h : IsProperColouring g c) (h' : IsProperColouring g' c)
    (hp : g.partner = g'.partner) : g = g' := by
  have hv : g.vertexMap = g'.vertexMap := by
    funext f
    ext1 a
    by_cases ha : a = f.2
    · rw [ha, g.vertexMap_self, g'.vertexMap_self, hp]
    · refine (isProperColouring_iff.1 h).2 (g.partner f).1 ((h.map_eq f a ha).trans ?_)
      rw [hp]
      exact (h'.map_eq f a ha).symm
  cases g
  cases g'
  cases hp
  cases hv
  rfl

/-- Tetrahedra with coloured vertices can be glued by colour along pairs of faces whose vertices have the
same colours. -/
theorem exists_isProperColouring_iff {p : τ × Fin 4 → τ × Fin 4} :
    (∃ g : TetrahedralGluing τ, g.partner = p ∧ IsProperColouring g c) ↔
      (∀ t, Function.Injective (c t)) ∧
        ∀ f, p (p f) = f ∧ p f ≠ f ∧ c (p f).1 '' {(p f).2}ᶜ = c f.1 '' {f.2}ᶜ := by
  constructor
  · rintro ⟨g, rfl, h⟩
    refine ⟨(isProperColouring_iff.1 h).2, fun f ↦ ⟨g.partner_partner f, g.partner_ne f, ?_⟩⟩
    rw [← g.vertexMap_self, ← Set.image_singleton, ← Set.image_compl_eq (g.vertexMap f).bijective,
      Set.image_image]
    exact Set.image_congr fun a ha ↦ h.map_eq f a ha
  · rintro ⟨hc, hp⟩
    let v (t : τ) : Fin 4 ↪ V := ⟨c t, hc t⟩
    have hv (f : τ × Fin 4) : ({(p f).2}ᶜ : Finset (Fin 4)).map (v (p f).1) =
        ({f.2}ᶜ : Finset (Fin 4)).map (v f.1) := by
      apply Finset.coe_injective
      simpa [v] using (hp f).2.2
    refine ⟨⟨p, fun f ↦ Equiv.ofBijective _ (ComplexGluing.bijective_matching (hv f)), fun f ↦ (hp f).1,
      fun f ↦ (hp f).2.1, fun f ↦ if_pos rfl, fun f ↦ ?_⟩, rfl, fun f a ha ↦ ?_, fun t _ _ ↦ (hc t).ne⟩
    · refine eq_inv_of_mul_eq_one_left (Equiv.ext fun a ↦ ?_)
      simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, (hp f).1]
      exact ComplexGluing.matching_matching (hv f) a
    · change v (p f).1 (if a = f.2 then _ else _) = v f.1 a
      rw [if_neg ha]
      exact (ComplexGluing.apply_invFun (hv f) ha).2

/-- Two tetrahedra that are glued to each other along all their faces. Vertices with the same number are
glued, except that one of the triangles may be turned before it is glued. -/
def double (turned : Bool) : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap f := if turned ∧ f.2 = 0 then Equiv.swap 2 3 else 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide +revert
  vertexMap_partner := by decide +revert

/-- The four vertices of the double of a tetrahedron have a proper colouring by four colours. -/
theorem isProperColouring_double : IsProperColouring (double false) fun _ a ↦ a :=
  ⟨by decide, by decide⟩

/-- If a triangle is turned before it is glued, two vertices of a tetrahedron are glued to each other, and
there is no proper colouring. -/
theorem not_isProperColouring_double (c : Fin 2 → Fin 4 → ℕ) : ¬IsProperColouring (double true) c :=
  fun h ↦ h.ne 0 2 3 (by decide)
    ((h.map_eq (0, 0) 2 (by decide)).symm.trans (h.map_eq (0, 1) 3 (by decide)))

end Published2.VertexColouring.Sanity
