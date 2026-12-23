/-
Triangulations with their tetrahedra and vertices renamed.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Relabelled triangulations

Renaming the tetrahedra of a triangulation of a space and the four vertices of each of them gives
another description of the same triangulation.

## Main definition

* `Published3.relabelledTriangulation T e σ`: the triangulation `T` with its tetrahedra renamed by
  `e` and their vertices by `σ`.
-/

namespace Published3

open TuraevViro

section Points

variable {Tet : Type} (e : Equiv.Perm Tet) (σ : Tet → Equiv.Perm (Fin 4))
  (ideal : Tet → Fin 4 → Prop)

/-- The ideal vertices after the tetrahedra are renamed by `e` and their vertices by `σ`. -/
def relabelledIdeal (t : Tet) (a : Fin 4) : Prop :=
  ideal (e.symm t) ((σ (e.symm t)).symm a)

theorem comp_mem_truncatedTetrahedron {I J : Fin 4 → Prop} (π : Equiv.Perm (Fin 4))
    (h : ∀ a, J a → I (π a)) {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron I) :
    x ∘ π ∈ truncatedTetrahedron J :=
  ⟨⟨fun a => hx.1.1 (π a), (Equiv.sum_comp π x).trans hx.1.2⟩, fun a ha => hx.2 _ (h a ha)⟩

/-- The points of the renamed tetrahedra as points of the old ones: the coordinate of a point at a
vertex does not change with the name of the vertex. -/
def relabelledPoint : (Σ t, truncatedTetrahedron (relabelledIdeal e σ ideal t)) ≃ₜ
    Σ t, truncatedTetrahedron (ideal t) where
  toFun p := ⟨e.symm p.1, p.2.1 ∘ σ (e.symm p.1), comp_mem_truncatedTetrahedron _
    (fun a h => by simpa [relabelledIdeal] using h) p.2.2⟩
  invFun p := ⟨e p.1, p.2.1 ∘ (σ p.1).symm, comp_mem_truncatedTetrahedron _
    (fun a h => by simpa [relabelledIdeal] using h) p.2.2⟩
  left_inv p := Sigma.subtype_ext (e.apply_symm_apply p.1) (by ext a; simp)
  right_inv p := Sigma.subtype_ext (e.symm_apply_apply p.1) (by ext a; simp)
  continuous_toFun := continuous_sigma fun t => (continuous_sigmaMk (i := e.symm t)).comp <|
    continuous_induced_rng.2 <| (Pi.continuous_precomp (σ (e.symm t))).comp continuous_subtype_val
  continuous_invFun := continuous_sigma fun t => (continuous_sigmaMk (i := e t)).comp <|
    continuous_induced_rng.2 <| (Pi.continuous_precomp (σ t).symm).comp continuous_subtype_val

theorem glueStep_relabelledPoint_iff {Face : Type} (side : Face × Bool ≃ Tet × Fin 4)
    (perm : Face → Equiv.Perm (Fin 4))
    (p q : Σ t, truncatedTetrahedron (relabelledIdeal e σ ideal t)) :
    GlueStep (side.trans (e.prodShear σ)) (fun f => (σ (side (f, false)).1).symm.trans
        ((perm f).trans (σ (side (f, true)).1))) (relabelledIdeal e σ ideal) p q ↔
      GlueStep side perm ideal (relabelledPoint e σ ideal p) (relabelledPoint e σ ideal q) := by
  refine exists_congr fun f => ?_
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  change t = e _ ∧ x.1 (σ _ _) = 0 ∧ t' = e _ ∧ y.1 = x.1 ∘ _ ↔
    e.symm t = _ ∧ x.1 (σ _ _) = 0 ∧ e.symm t' = _ ∧ y.1 ∘ σ _ = (x.1 ∘ σ _) ∘ _
  rw [← e.symm_apply_eq, ← e.symm_apply_eq]
  refine and_congr_right fun h => and_congr (by rw [h]) (and_congr_right fun h' => ?_)
  rw [← (σ (side (f, true)).1).surjective.injective_comp_right.eq_iff, h, h']
  exact Eq.congr_right (funext fun a => by simp)

end Points

/-- The **relabelled triangulation**: the tetrahedron `t` of the triangulation `T` gets the name
`e t`, and its vertex `a` becomes the vertex `σ t a`.  The tetrahedra keep their places in the space
`M`, so the new triangulation is equal to `T` in the sense of the source: the new names are a
combinatorial isomorphism that commutes with the homeomorphisms to `M`.

See more: coward-lackenby-upper-bound p.6
See more: standard notion (relabelling of a triangulation; B. A. Burton, Enumeration of non-orientable 3-manifolds) -/
def relabelledTriangulation {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (e : Equiv.Perm T.Tet) (σ : T.Tet → Equiv.Perm (Fin 4)) : GluedTetrahedra M where
  Tet := T.Tet
  Face := T.Face
  side := T.side.trans (e.prodShear σ)
  perm f := (σ (T.side (f, false)).1).symm.trans ((T.perm f).trans (σ (T.side (f, true)).1))
  perm_apex f := by simp [T.perm_apex]
  ideal := relabelledIdeal e σ T.ideal
  ideal_perm f b hb := by
    obtain ⟨b, rfl⟩ := (σ (T.side (f, false)).1).surjective b
    simpa [relabelledIdeal] using T.ideal_perm f b fun h => hb (by simp [h])
  homeo := (Homeomorph.Quot.congr (relabelledPoint e σ T.ideal)
    (glueStep_relabelledPoint_iff e σ T.ideal T.side T.perm)).trans T.homeo

end Published3
