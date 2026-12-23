/-
Tests of isomorphisms of triangulations with distinguished edges.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Sides
import Canon.Lemmas.ThreeDIndex.Relabelling
import Canon.Published2.TriangulationIso
import Canon.SpineCalculus.HMoves

/-!
# Tests of isomorphisms of triangulations

The identity is an isomorphism of a triangulation with itself only if the same edges are
distinguished (`refl_iff`), and it is one onto every renumbering of the triangulation (`relabel`).
Isomorphisms can be inverted and composed (`symm`, `trans`), they keep the number of tetrahedra
(`card_tet`) and map the distinguished edges onto the distinguished edges (`image_edges`).  Two
H-triangulations of links are isotopic exactly if the last stage of an ambient isotopy is an
isomorphism between them (`isIsotopic_iff`).
-/

namespace Published2.TriangulationIso.Sanity

open TuraevViro

section

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {T : GluedTetrahedra M} {T' : GluedTetrahedra N} {T'' : GluedTetrahedra P} {H : Set T.Edge}
  {H' : Set T'.Edge} {H'' : Set T''.Edge} {f : M ≃ₜ N} {g : N ≃ₜ P}

/-- The point with renumbered coordinates. -/
private def push {I I' : Fin 4 → Prop} (σ : Equiv.Perm (Fin 4)) (h : ∀ a, I' (σ a) ↔ I a)
    (p : TuraevViro.truncatedTetrahedron I) : TuraevViro.truncatedTetrahedron I' :=
  ⟨fun a => p.1 (σ.symm a), ⟨fun a => p.2.1.1 _, (Equiv.sum_comp σ.symm p.1).trans p.2.1.2⟩,
    fun a ha => p.2.2 _ ((h _).1 (by rwa [Equiv.apply_symm_apply]))⟩

private theorem push_apply {I I' : Fin 4 → Prop} (σ : Equiv.Perm (Fin 4)) (h : ∀ a, I' (σ a) ↔ I a)
    (p : TuraevViro.truncatedTetrahedron I) (a : Fin 4) : (push σ h p).1 (σ a) = p.1 a :=
  congrArg p.1 (σ.symm_apply_apply a)

/-- Isomorphic triangulations have equally many tetrahedra. -/
theorem card_tet (h : IsTriangulationIso f T H T' H') :
    Fintype.card T.Tet = Fintype.card T'.Tet := by
  obtain ⟨e, -⟩ := h
  exact Fintype.card_congr e

/-- The inverse of an isomorphism is an isomorphism. -/
theorem symm (h : IsTriangulationIso f T H T' H') : IsTriangulationIso f.symm T' H' T H := by
  obtain ⟨e, π, hI, hm, hl⟩ := h
  refine ⟨e.symm, fun t => (π (e.symm t)).symm, fun t a => ?_, fun t p p' hp => ?_,
    fun t s s' hs => ?_⟩
  · obtain ⟨t, rfl⟩ := e.surjective t
    simp only [e.symm_apply_apply, ← hI, Equiv.apply_symm_apply]
  · obtain ⟨t, rfl⟩ := e.surjective t
    have key : ∀ u, u = t → ∀ p' : TuraevViro.truncatedTetrahedron (T.ideal u),
        (∀ a, p'.1 ((π u).symm a) = p.1 a) →
          f.symm (T'.tetrahedronMap (e t) p) = T.tetrahedronMap u p' := by
      rintro u rfl p' h
      rw [← hm u p' p fun a => by rw [← h, Equiv.symm_apply_apply], f.symm_apply_apply]
    exact key _ (e.symm_apply_apply t) p' hp
  · obtain ⟨t, rfl⟩ := e.surjective t
    simp only [e.symm_apply_apply] at hs ⊢
    exact (hl t s' s (by rw [hs, Finset.image_image]; simp)).symm

/-- The composite of two isomorphisms is an isomorphism. -/
theorem trans (h : IsTriangulationIso f T H T' H') (h' : IsTriangulationIso g T' H' T'' H'') :
    IsTriangulationIso (f.trans g) T H T'' H'' := by
  obtain ⟨e, π, hI, hm, hl⟩ := h
  obtain ⟨e', π', hI', hm', hl'⟩ := h'
  refine ⟨e.trans e', fun t => π' (e t) * π t, fun t a => (hI' _ _).trans (hI t a),
    fun t p p' hp => ?_, fun t s s' hs => ?_⟩
  · rw [Homeomorph.trans_apply, hm t p (push (π t) (hI t) p) (push_apply _ _ p)]
    refine hm' _ _ _ fun a => ?_
    obtain ⟨a, rfl⟩ := (π t).surjective a
    exact (hp a).trans (push_apply _ _ p a).symm
  · refine (hl' (e t) ⟨s.1.image (π t), ?_⟩ s' ?_).trans (hl t s _ rfl)
    · rw [Finset.card_image_of_injective _ (π t).injective, s.2]
    · rw [hs, Finset.image_image]
      rfl

private theorem image_edges_subset (h : IsTriangulationIso f T H T' H') :
    f '' ⋃ x ∈ H, T.edgeSet x ⊆ ⋃ x ∈ H', T'.edgeSet x := by
  obtain ⟨e, π, hI, hm, hl⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, hy, t, s, p, rfl, hp, rfl⟩ := Set.mem_iUnion₂.1 hx
  let s' : TetEdge := ⟨s.1.image (π t), by
    rw [Finset.card_image_of_injective _ (π t).injective, s.2]⟩
  exact Set.mem_biUnion ((hl t s s' rfl).2 hy) ⟨e t, s', push (π t) (hI t) p, rfl,
    fun a ha => hp _ fun h => ha (Finset.mem_image.2 ⟨_, h, Equiv.apply_symm_apply _ _⟩),
    (hm t p _ (push_apply _ _ p)).symm⟩

/-- An isomorphism maps the distinguished edges onto the distinguished edges. -/
theorem image_edges (h : IsTriangulationIso f T H T' H') :
    f '' ⋃ x ∈ H, T.edgeSet x = ⋃ x ∈ H', T'.edgeSet x :=
  (image_edges_subset h).antisymm fun x hx =>
    ⟨f.symm x, image_edges_subset (symm h) ⟨x, hx, rfl⟩, f.apply_symm_apply x⟩

/-- The identity is an isomorphism from a triangulation to itself exactly if the same edges are
distinguished. -/
theorem refl_iff (H H' : Set T.Edge) :
    IsTriangulationIso (Homeomorph.refl M) T H T H' ↔ H = H' := by
  constructor
  · rintro ⟨e, π, hI, hm, hl⟩
    ext x
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep x
    let v : Fin 4 → ℝ := ![1 / 10, 2 / 10, 3 / 10, 4 / 10]
    have hv : v ∈ TuraevViro.truncatedTetrahedron (T.ideal t) := by
      refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
      · fin_cases a <;> norm_num [v]
      · rw [Fin.sum_univ_four]
        change (1 / 10 : ℝ) + 2 / 10 + 3 / 10 + 4 / 10 = 1
        norm_num
      · fin_cases a <;> norm_num [v]
    have h0 : ∀ a, v a ≠ 0 := fun a => by fin_cases a <;> norm_num [v]
    have hinj : Function.Injective v := fun a b => by
      fin_cases a <;> fin_cases b <;> norm_num [v]
    obtain ⟨ht, hv'⟩ := SpineCalculus.eq_of_tetrahedronMap_eq_of_ne_zero T (x := ⟨v, hv⟩) h0
      (hm t ⟨v, hv⟩ (push (π t) (hI t) ⟨v, hv⟩) (push_apply _ _ _))
    have hπ : π t = 1 := Equiv.ext fun a => by
      have := congrFun hv' (π t a)
      exact hinj (this.trans (push_apply _ _ _ a))
    have := hl t s s (by simp [hπ])
    rw [← ht] at this
    exact this.symm
  · rintro rfl
    refine ⟨Equiv.refl _, fun _ => 1, fun _ _ => Iff.rfl, fun t p p' hp => ?_, fun t s s' hs => ?_⟩
    · exact congrArg (T.tetrahedronMap t) (Subtype.ext (funext hp)).symm
    · rw [show s' = s from Subtype.ext (by simpa using hs)]
      rfl

/-- The identity is an isomorphism from a triangulation to every renumbering of it. -/
theorem relabel (e : Equiv.Perm T.Tet) (σ : T.Tet → Equiv.Perm (Fin 4)) :
    IsTriangulationIso (Homeomorph.refl M) T H (T.relabel e σ) (T.relabelEdge e σ '' H) := by
  refine ⟨e, σ, fun t a => ?_, fun t p p' hp => ?_, fun t s s' hs => ?_⟩
  · change T.ideal (e.symm (e t)) ((σ (e.symm (e t))).symm (σ t a)) ↔ _
    rw [e.symm_apply_apply, Equiv.symm_apply_apply]
  · have h : T.relabelPoints e σ ⟨t, p⟩ = ⟨e t, p'⟩ := Sigma.subtype_ext rfl (funext fun a => by
      obtain ⟨a, rfl⟩ := (σ t).surjective a
      exact (congrArg p.1 ((σ t).symm_apply_apply a)).trans (hp a).symm)
    exact congrArg (fun q => T.homeo (Quot.mk _ q))
      ((T.relabelPoints e σ).symm_apply_apply ⟨t, p⟩).symm |>.trans
        (congrArg (fun q => T.homeo (Quot.mk _ ((T.relabelPoints e σ).symm q))) h)
  · have h : T.relabelEdge e σ (T.edge t s) = (T.relabel e σ).edge (e t) s' :=
      congrArg ((T.relabel e σ).edge (e t)) (Subtype.ext hs.symm)
    rw [← h, (T.relabelEdge e σ).injective.mem_set_image]

end

/-- Two H-triangulations are isotopic exactly if the last stage of an ambient isotopy is an
isomorphism that takes the edges of the one link to the edges of the other. -/
theorem isIsotopic_iff {M : Type*} [TopologicalSpace M] {L L' : Set M} (H : HTriangulation M L)
    (H' : HTriangulation M L') :
    SpineCalculus.IsIsotopic H H' ↔ ∃ h : unitInterval → M ≃ₜ M,
      Continuous (fun p : unitInterval × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
        IsTriangulationIso (h 1) H.tri H.linkEdges H'.tri H'.linkEdges := by
  constructor
  · rintro ⟨h, e, π, hc, h0, hm, hl⟩
    exact ⟨h, hc, h0, e, π,
      fun t a => iff_of_false (H'.quasiRegular.1 _ _) (H.quasiRegular.1 _ _), hm, hl⟩
  · rintro ⟨h, hc, h0, e, π, -, hm, hl⟩
    exact ⟨h, e, π, hc, h0, hm, hl⟩

end Published2.TriangulationIso.Sanity
