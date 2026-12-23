import Canon.Published2.GluingComplex
import Mathlib.Tactic.FinCases

/-!
# Tests for the vertex scheme of a gluing of tetrahedra

The vertex scheme of the boundary of the 4-simplex, glued from five tetrahedra, consists of all
proper nonempty subsets of its five vertices.  Two tetrahedra glued along all their faces give the
complex of all nonempty subsets of four vertices: this is a gluing that its vertex scheme does not
determine.
-/

namespace Published2.GluingComplex.Test

/-- The vertices of a gluing correspond under the vertex map of a face. -/
theorem vertex_partner {τ : Type*} (g : TetrahedralGluing τ) (t : τ) {a c : Fin 4} (h : c ≠ a) :
    g.vertex (g.partner (t, a)).1 (g.vertexMap (t, a) c) = g.vertex t c :=
  .symm <| Quot.sound ⟨a, Pi.single_eq_of_ne (Ne.symm h) 1, rfl, fun d => by
    simp [Pi.single_apply]⟩

/-- A simplex of the vertex scheme has at most four vertices. -/
theorem card_le_four {τ : Type*} (g : TetrahedralGluing τ) {s : Finset g.idealVertices}
    (hs : s ∈ (vertexScheme g).faces) : s.card ≤ 4 := by
  obtain ⟨-, t, ht⟩ := hs
  classical
  have h : s.image Subtype.val ⊆ Finset.univ.image (g.vertex t) := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha⟩ := ht w hw
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  rw [← Finset.card_image_of_injective s Subtype.val_injective]
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-! ### The boundary of the 4-simplex -/

/-- The boundary of the 4-simplex with the vertices `0, …, 4`, as a gluing of five tetrahedra.  The
tetrahedron `t` is opposite to the vertex `t`, and its vertices keep their order. -/
def boundary : TetrahedralGluing (Fin 5) where
  partner f := (f.1.succAbove f.2, f.2.predAbove f.1)
  vertexMap f := (finSuccEquiv' f.2).trans (finSuccEquiv' (f.2.predAbove f.1)).symm
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The barycentric coordinates of the 4-simplex, as functions on the glued space. -/
noncomputable def coord (v : Fin 5) : boundary.space → ℝ :=
  Quot.lift (fun x => ∑ a, if x.1.succAbove a = v then (x.2 : Fin 4 → ℝ) a else 0) <| by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨a, ha, rfl, h⟩
    have hv : ∀ (t : Fin 5) (a c : Fin 4), c ≠ a →
        (boundary.partner (t, a)).1.succAbove (boundary.vertexMap (t, a) c) = t.succAbove c := by
      decide
    refine Fintype.sum_equiv (boundary.vertexMap (t, a)) _ _ fun c => ?_
    obtain rfl | hc := eq_or_ne c a
    · simp only [h c, ha, ite_self]
    · simp only [h c, hv t a c hc]

theorem coord_vertex (v t : Fin 5) (a : Fin 4) :
    coord v (boundary.vertex t a) = if t.succAbove a = v then 1 else 0 := by
  simp [coord, TetrahedralGluing.vertex, Pi.single_apply, Finset.sum_ite]

/-- The vertices of the tetrahedra are glued as in the 4-simplex. -/
theorem vertex_eq_iff {t u : Fin 5} {a b : Fin 4} :
    boundary.vertex t a = boundary.vertex u b ↔ t.succAbove a = u.succAbove b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (coord (t.succAbove a)) h
    rw [coord_vertex, coord_vertex, if_pos rfl] at h1
    by_contra hn
    simp [Ne.symm hn] at h1
  · obtain rfl | hn := eq_or_ne u t
    · rw [Fin.succAbove_right_injective h]
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hn
      have h1 : ∀ (t : Fin 5) (a b c : Fin 4), t.succAbove a = (t.succAbove c).succAbove b →
          a ≠ c ∧ boundary.vertexMap (t, c) a = b := by decide
      obtain ⟨hac, rfl⟩ := h1 t a b c h
      exact (vertex_partner boundary t hac).symm

/-- The vertex scheme of the boundary of the 4-simplex consists of all proper nonempty subsets of
its five vertices. -/
theorem vertexScheme_boundary : ∃ e : Fin 5 ≃ boundary.idealVertices, ∀ s : Finset (Fin 5),
    s.map e.toEmbedding ∈ (vertexScheme boundary).faces ↔ s.Nonempty ∧ s ≠ Finset.univ := by
  have h1 : ∀ v : Fin 5, (v.succAbove 0).succAbove ((0 : Fin 4).predAbove v) = v := by decide
  let f : Fin 5 → boundary.idealVertices := fun v =>
    ⟨boundary.vertex (v.succAbove 0) ((0 : Fin 4).predAbove v), (_, _), rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun v w h => ?_, ?_⟩
    · have := vertex_eq_iff.mp (congrArg Subtype.val h)
      rwa [h1, h1] at this
    · rintro ⟨_, ⟨t, a⟩, rfl⟩
      exact ⟨t.succAbove a, Subtype.ext (vertex_eq_iff.mpr (h1 _))⟩
  refine ⟨Equiv.ofBijective f hf, fun s => ?_⟩
  have h2 : ∀ t v, (∃ a, boundary.vertex t a = (f v : boundary.space)) ↔ v ≠ t := fun t v => by
    simp only [f, vertex_eq_iff, h1, Fin.exists_succAbove_eq_iff]
  change (_ ∧ ∃ t, ∀ v ∈ s.map _, _) ↔ _
  simp only [Finset.map_nonempty, Finset.forall_mem_map, Equiv.coe_toEmbedding,
    Equiv.ofBijective_apply, h2, ne_eq, Finset.eq_univ_iff_forall, not_forall]
  exact and_congr_right fun _ => exists_congr fun t =>
    ⟨fun h ht => h t ht rfl, fun h v hv e => h (e ▸ hv)⟩

/-! ### Two tetrahedra glued along all faces -/

/-- Two tetrahedra glued along all their faces, with the vertices matched by their numbers. -/
def double : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- The vertices of the two tetrahedra are glued along their numbers. -/
theorem vertex_double {t u : Fin 2} {a b : Fin 4} :
    double.vertex t a = double.vertex u b ↔ a = b := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg
      (Quot.lift (fun x => (x.2 : Fin 4 → ℝ) a) fun x y ⟨_, _, _, h⟩ => (h a).symm) h
    by_contra hn
    simp [TetrahedralGluing.vertex, hn] at h1
  · rintro rfl
    obtain rfl | rfl : u = t ∨ u = t.rev := by decide +revert
    · rfl
    · obtain ⟨c, hc⟩ := exists_ne a
      exact (vertex_partner double t hc.symm).symm

/-- If two tetrahedra are glued along all their faces, there are four vertices, and every nonempty
finite set of them is a simplex of the vertex scheme. -/
theorem vertexScheme_double : Nat.card double.idealVertices = 4 ∧
    ∀ s : Finset double.idealVertices, s ∈ (vertexScheme double).faces ↔ s.Nonempty := by
  refine ⟨?_, fun s => ⟨fun h => h.1, fun h => ⟨h, 0, ?_⟩⟩⟩
  · have h : Function.Bijective fun a =>
        (⟨double.vertex 0 a, (0, a), rfl⟩ : double.idealVertices) :=
      ⟨fun a b h => vertex_double.mp (congrArg Subtype.val h),
        fun ⟨_, ⟨t, a⟩, h⟩ => ⟨a, Subtype.ext ((vertex_double.mpr rfl).trans h)⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_fin]
  · rintro ⟨_, ⟨t, a⟩, rfl⟩ -
    exact ⟨a, vertex_double.mpr rfl⟩

end Published2.GluingComplex.Test
