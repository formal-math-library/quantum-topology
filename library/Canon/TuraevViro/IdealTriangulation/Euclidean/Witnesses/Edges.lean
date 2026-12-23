/-
The edges of glued tetrahedra as subsets of the space.
-/
import Canon.TuraevViro.IdealTriangulation.Coordinates
import Mathlib.Data.Set.Card

/-!
# The edges of a triangulation as subsets of the space

An edge of a triangulation by glued tetrahedra is a class of edges of tetrahedra.  Two edges of
tetrahedra are in the same class exactly when they have the same image in the space.

## Main results

* `ComparisonTheorems.IdealTriangulation.edgeImage_eq_iff`
* `ComparisonTheorems.IdealTriangulation.ncard_range_edgeImage`
-/

open TuraevViro

namespace ComparisonTheorems.IdealTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The image in the space of an edge of a tetrahedron. -/
def edgeImage (x : T.Tet × TetEdge) : Set M :=
  {p | ∃ z, HasCoordinates T x.1 z p ∧ ∀ a ∉ x.2.1, z a = 0}

variable {T}

/-- A point of a truncated tetrahedron on the first side of a face is glued to a point of the
truncated tetrahedron on the other side. -/
theorem comp_symm_mem_truncatedTetrahedron (f : T.Face) {z : Fin 4 → ℝ}
    (h0 : z (T.side (f, false)).2 = 0) :
    z ∘ (T.perm f).symm ∈ truncatedTetrahedron (T.ideal (T.side (f, true)).1) ↔
      z ∈ truncatedTetrahedron (T.ideal (T.side (f, false)).1) := by
  refine and_congr (and_congr
    ((T.perm f).symm.surjective.forall (p := fun a => 0 ≤ z a)).symm (by
      rw [← Equiv.sum_comp (T.perm f).symm z]; rfl)) ?_
  rw [(T.perm f).surjective.forall]
  refine forall_congr' fun a => ?_
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rcases eq_or_ne a (T.side (f, false)).2 with rfl | ha
  · rw [h0]
    norm_num
  · rw [T.ideal_perm f a ha]

/-- Edges of tetrahedra that are glued have the same image. -/
theorem edgeImage_eq_of_edgeStep {x y : T.Tet × TetEdge} (h : T.EdgeStep x y) :
    edgeImage T x = edgeImage T y := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := y
  obtain ⟨f, rfl, hs, rfl, hs'⟩ := h
  change s'.1 = s.1.image (T.perm f) at hs'
  ext p
  constructor
  · rintro ⟨z, ⟨hz, rfl⟩, h0⟩
    have hz0 := h0 _ hs
    refine ⟨z ∘ (T.perm f).symm, ⟨(comp_symm_mem_truncatedTetrahedron f hz0).2 hz, ?_⟩, ?_⟩
    · exact congrArg T.homeo (Quot.sound ⟨f, rfl, hz0, rfl, rfl⟩).symm
    · intro a ha
      refine h0 _ fun h => ha ?_
      rw [hs', Finset.mem_image]
      exact ⟨_, h, (T.perm f).apply_symm_apply a⟩
  · rintro ⟨z, ⟨hz, rfl⟩, h0⟩
    obtain ⟨z, rfl⟩ : ∃ w : Fin 4 → ℝ, w ∘ (T.perm f).symm = z :=
      ⟨z ∘ T.perm f, by ext; simp⟩
    have h0' : ∀ a ∉ s.1, z a = 0 := fun a ha => by
      rw [← h0 (T.perm f a), Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs', Finset.mem_image]
      rintro ⟨b, hb, hba⟩
      exact ha ((T.perm f).injective hba ▸ hb)
    have hz0 := h0' _ hs
    exact ⟨z, ⟨(comp_symm_mem_truncatedTetrahedron f hz0).1 hz,
      congrArg T.homeo (Quot.sound ⟨f, rfl, hz0, rfl, rfl⟩)⟩, h0'⟩

/-- The edge of the triangulation that contains an inner point of an edge of a tetrahedron does not
depend on the tetrahedron. -/
theorem exists_edge_eq_of_eqvGen {E : T.Edge}
    {q q' : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : Relation.EqvGen (GlueStep T.side T.perm T.ideal) q q') :
    (∃ s : TetEdge, (∀ a, (q.2 : Fin 4 → ℝ) a ≠ 0 ↔ a ∈ s.1) ∧ T.edge q.1 s = E) ↔
      ∃ s : TetEdge, (∀ a, (q'.2 : Fin 4 → ℝ) a ≠ 0 ↔ a ∈ s.1) ∧ T.edge q'.1 s = E := by
  induction h with
  | rel q q' h =>
    obtain ⟨f, h1, h0, h2, h3⟩ := h
    have key : ∀ s s' : TetEdge, s'.1 = s.1.image (T.perm f) →
        (∀ a, (q.2 : Fin 4 → ℝ) a ≠ 0 ↔ a ∈ s.1) → T.edge q.1 s = T.edge q'.1 s' :=
      fun s s' hs hq => Quot.sound ⟨f, h1, fun h => (hq _).2 h h0, h2, hs⟩
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s.1.image (T.perm f), (Finset.card_image_of_injective _ (T.perm f).injective).trans
        s.2⟩, fun a => ?_, (key _ _ rfl hs).symm⟩
      rw [h3, Function.comp_apply, hs, Finset.mem_image]
      exact ⟨fun h => ⟨_, h, (T.perm f).apply_symm_apply a⟩, by
        rintro ⟨b, hb, rfl⟩
        rwa [Equiv.symm_apply_apply]⟩
    · rintro ⟨s, hs, rfl⟩
      have hs' : ∀ a, (q.2 : Fin 4 → ℝ) a ≠ 0 ↔ a ∈ s.1.image (T.perm f).symm := fun a => by
        rw [Finset.mem_image]
        have := hs (T.perm f a)
        rw [h3, Function.comp_apply, Equiv.symm_apply_apply] at this
        rw [this]
        exact ⟨fun h => ⟨_, h, (T.perm f).symm_apply_apply a⟩, by
          rintro ⟨b, hb, rfl⟩
          rwa [Equiv.apply_symm_apply]⟩
      refine ⟨⟨s.1.image (T.perm f).symm, (Finset.card_image_of_injective _
        (T.perm f).symm.injective).trans s.2⟩, hs', key _ _ ?_ hs'⟩
      rw [Finset.image_image]
      simp
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two edges of tetrahedra have the same image in the space exactly when they carry the same edge
of the triangulation. -/
theorem edgeImage_eq_iff {x y : T.Tet × TetEdge} :
    edgeImage T x = edgeImage T y ↔ T.edge x.1 x.2 = T.edge y.1 y.2 := by
  constructor
  · intro h
    obtain ⟨t, s⟩ := x
    obtain ⟨b, c, hbc, hs⟩ := Finset.card_eq_two.1 s.2
    let m : Fin 4 → ℝ := fun a => if a ∈ s.1 then 1 / 2 else 0
    have hm : m ∈ truncatedTetrahedron (T.ideal t) := by
      refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
      · dsimp only [m]
        split_ifs <;> norm_num
      · simp only [m, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, s.2]
        norm_num
      · dsimp only [m]
        split_ifs <;> norm_num
    have hp : T.homeo (Quot.mk _ ⟨t, m, hm⟩) ∈ edgeImage T (t, s) :=
      ⟨m, ⟨hm, rfl⟩, fun a ha => if_neg ha⟩
    rw [h] at hp
    obtain ⟨z, ⟨hz, hzm⟩, h0⟩ := hp
    have := (exists_edge_eq_of_eqvGen (E := T.edge t s)
      (Quot.eqvGen_exact (T.homeo.injective hzm))).2
      ⟨s, fun a => by simp [m], rfl⟩
    obtain ⟨s', hs', hE⟩ := this
    obtain rfl : s' = y.2 := Subtype.ext <| Finset.eq_of_subset_of_card_le
      (fun a ha => by
        by_contra hn
        exact (hs' a).2 ha (h0 a hn)) (by rw [s'.2, y.2.2])
    exact hE.symm
  · intro h
    have key : ∀ x y, Relation.EqvGen T.EdgeStep x y → edgeImage T x = edgeImage T y := by
      intro x y hxy
      induction hxy with
      | rel _ _ h => exact edgeImage_eq_of_edgeStep h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact key x y (Quot.eqvGen_exact h)

/-- A triangulation has as many edges as there are images of edges of tetrahedra. -/
theorem ncard_range_edgeImage : (Set.range (edgeImage T)).ncard = Nat.card T.Edge := by
  let g : T.Edge → Set M := Quot.lift (edgeImage T) fun _ _ h => edgeImage_eq_of_edgeStep h
  have hg : Function.Injective g := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact edgeImage_eq_iff.1 h
  have hr : Set.range (edgeImage T) = Set.range g := Quot.mk_surjective.range_comp g
  rw [hr]
  exact Nat.card_range_of_injective hg

end ComparisonTheorems.IdealTriangulation
