import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.ThreeDIndex.Moves
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# The two moves called 0–2

The triangular 0–2 move of gluings (`TetrahedralGluing.IsMove02`) opens one face and adds a vertex.
The quadrilateral 0–2 move (`TuraevViro.GluedTetrahedra.ZeroTwoMove`) opens two faces with a common
edge and adds none. So no move is both.

## Main results

* `TetrahedralGluing.not_isMove02_of_zeroTwoMove`
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

universe u

namespace TetrahedralGluing

/-- The vertices of a gluing, as points of its space. -/
abbrev vertices {σ : Type u} (g : TetrahedralGluing σ) : Set g.space :=
  Set.range fun x : σ × Fin 4 => g.vertex x.1 x.2

/-- Isomorphic gluings have equally many vertices. -/
theorem ncard_vertices_eq_of_isIso {σ σ' : Type u} {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} (h : K.IsIso L) : K.vertices.ncard = L.vertices.ncard := by
  obtain ⟨e, π, φ, hφ⟩ := TetrahedralGluing.Sanity.exists_homeomorph_of_isIso h
  rw [← Set.ncard_image_of_injective K.vertices φ.injective]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨⟨t, a⟩, rfl⟩, rfl⟩
    exact ⟨(e t, π t a), (hφ t a).symm⟩
  · rintro ⟨⟨t, a⟩, rfl⟩
    refine ⟨_, ⟨(e.symm t, (π (e.symm t)).symm a), rfl⟩, ?_⟩
    rw [hφ, apply_symm_apply, apply_symm_apply]

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

private theorem vertexMap_paired (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) :
    (pairedGluing T).vertexMap (t, a) = T.gluingPerm t a := by
  show sideGluing T (t, a) = T.gluingPerm t a
  unfold GluedTetrahedra.gluingPerm sideGluing
  cases (T.side.symm (t, a)).2 <;> rfl

/-- A quadrilateral 0–2 move adds no vertex. -/
theorem ncard_vertices_le_of_zeroTwoMove (m : ZeroTwoMove T T') :
    (pairedGluing T').vertices.ncard ≤ (pairedGluing T).vertices.ncard := by
  classical
  have ai (σ : Perm (Fin 4)) (c : Fin 4) : σ (σ⁻¹ c) = c := σ.apply_symm_apply c
  have ia (σ : Perm (Fin 4)) (c : Fin 4) : σ⁻¹ (σ c) = c := σ.symm_apply_apply c
  set K := pairedGluing T
  set P := pairedGluing T'
  -- the vertices of the two new tetrahedra with one name agree
  have inner (x : Fin 4) :
      P.vertex (m.pillow 1) (m.label 1 x) = P.vertex (m.pillow 0) (m.label 0 x) := by
    obtain ⟨o, ho, hx⟩ := (by decide : ∀ x : Fin 4, ∃ o : Fin 4, (o = 0 ∨ o = 1) ∧ x ≠ o) x
    have := P.vertex_vertexMap (m.pillow 0, m.label 0 o) (c := m.label 0 x)
      ((m.label 0).injective.ne hx)
    rw [vertexMap_paired, (m.glue_inner o ho).2] at this
    rw [← this, Perm.mul_apply, ia]
    exact congrArg (fun y : T'.Tet × Fin 4 => P.vertex y.1 (m.label 1 x)) (m.glue_inner o ho).1.symm
  have first (i : Fin 2) {c : Fin 4} (hc : c ≠ (m.outerSide i).2) :
      P.vertex (m.pillow 0) (m.label 0 ((m.outerMap i)⁻¹ c)) =
        P.vertex (m.keep (m.outerSide i).1).1 c := by
    have := P.vertex_vertexMap ((m.keep (m.outerSide i).1).1, (m.outerSide i).2) hc
    rw [vertexMap_paired, (m.glue_first i).2] at this
    rw [← this]
    exact congrArg (fun y : T'.Tet × Fin 4 => P.vertex y.1 (m.label 0 ((m.outerMap i)⁻¹ c)))
      (m.glue_first i).1.symm
  have second (i : Fin 2) {c : Fin 4} (hc : c ≠ (m.outerSide i).2) :
      P.vertex (m.keep (T.neighbourSide (m.outerSide i).1 (m.outerSide i).2).1).1
        (T.gluingPerm (m.outerSide i).1 (m.outerSide i).2 c) =
      P.vertex (m.pillow 1) (m.label 1 ((m.outerMap i)⁻¹ c)) := by
    have hc' : T.gluingPerm (m.outerSide i).1 (m.outerSide i).2 c ≠
        (T.neighbourSide (m.outerSide i).1 (m.outerSide i).2).2 := fun e => hc <| by
      have := K.vertexMap_self (m.outerSide i)
      rw [vertexMap_paired] at this
      exact (T.gluingPerm _ _).injective (e.trans this.symm)
    have := P.vertex_vertexMap
      ((m.keep (T.neighbourSide (m.outerSide i).1 (m.outerSide i).2).1).1, _) hc'
    rw [vertexMap_paired, (m.glue_second i).2, Perm.mul_apply, ia, Perm.mul_apply] at this
    rw [← this]
    exact congrArg (fun y : T'.Tet × Fin 4 => P.vertex y.1 (m.label 1 ((m.outerMap i)⁻¹ c)))
      (m.glue_second i).1
  have hn : ∀ f c, c ≠ f.2 → P.vertex (m.keep (K.partner f).1).1 (K.vertexMap f c) =
      P.vertex (m.keep f.1).1 c := by
    intro f c hc
    by_cases h1 : ∃ i, f = m.outerSide i
    · obtain ⟨i, rfl⟩ := h1
      rw [vertexMap_paired, ← first i hc, ← inner]
      exact second i hc
    by_cases h2 : ∃ i, f = T.neighbourSide (m.outerSide i).1 (m.outerSide i).2
    · obtain ⟨i, hi⟩ := h2
      have hf : K.partner f = m.outerSide i := by
        rw [hi]
        exact K.partner_partner (m.outerSide i)
      have hd : K.vertexMap f c ≠ (m.outerSide i).2 := fun e => hc <| by
        refine (K.vertexMap f).injective ?_
        rw [e, K.vertexMap_self, hf]
      have h3 := second i hd
      rw [inner, first i hd] at h3
      have h4 : T.gluingPerm (m.outerSide i).1 (m.outerSide i).2 (K.vertexMap f c) = c := by
        rw [← vertexMap_paired, ← hf, K.vertexMap_partner]
        exact ia _ _
      rw [h4, ← hi] at h3
      rw [hf]
      exact h3.symm
    · have := m.glue_keep f.1 f.2 fun i => ⟨fun e => h1 ⟨i, e⟩, fun e => h2 ⟨i, e⟩⟩
      have h3 := P.vertex_vertexMap ((m.keep f.1).1, f.2) hc
      rw [vertexMap_paired, this.2] at h3
      rw [← h3, vertexMap_paired]
      exact congrArg (fun y : T'.Tet × Fin 4 => P.vertex y.1 (T.gluingPerm f.1 f.2 c)) this.1.symm
  have hall (s : T'.Tet) (a : Fin 4) : ∃ t b, P.vertex (m.keep t).1 b = P.vertex s a := by
    by_cases hs : s ∈ Set.range m.pillow
    · obtain ⟨i, rfl⟩ := hs
      obtain ⟨a, rfl⟩ := (m.label i).surjective a
      have h0 : P.vertex (m.pillow i) (m.label i a) = P.vertex (m.pillow 0) (m.label 0 a) := by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        exacts [rfl, inner a]
      obtain ⟨k, hk⟩ := (by decide : ∀ a : Fin 4, ∃ k, a ≠ cavityApex k) a
      have := first k (c := m.outerMap k a) (by
        rw [← m.outerMap_apex]
        exact (m.outerMap k).injective.ne hk)
      rw [ia] at this
      exact ⟨_, _, this.symm.trans h0.symm⟩
    · exact ⟨m.keep.symm ⟨s, hs⟩, a, by rw [apply_symm_apply]⟩
  have hfin : K.vertices.Finite := Set.finite_range _
  refine (Set.ncard_le_ncard (t := (fun p => if hp : p ∈ K.vertices then
    P.vertex (m.keep hp.choose.1).1 hp.choose.2 else P.vertex (m.pillow 0) 0) '' K.vertices) ?_
      (hfin.image _)).trans (Set.ncard_image_le hfin)
  rintro _ ⟨⟨s, a⟩, rfl⟩
  obtain ⟨t, b, h⟩ := hall s a
  have hp : K.vertex t b ∈ K.vertices := ⟨(t, b), rfl⟩
  refine ⟨_, hp, ?_⟩
  simp only [dif_pos hp]
  rw [← h]
  exact K.names_eq_of_vertex_eq (n := fun t => P.vertex (m.keep t).1) hn hp.choose_spec

/-- A quadrilateral 0–2 move is never a triangular one. -/
theorem not_isMove02_of_zeroTwoMove (m : ZeroTwoMove T T') (L : TetrahedralGluing (T.Tet ⊕ Fin 2))
    (h : (pairedGluing T).IsMove02 L) : ¬L.IsIso (pairedGluing T') := fun h' => by
  have h1 := Sanity.ncard_vertices_of_isMove02 h
  have h2 : L.vertices.ncard = _ := ncard_vertices_eq_of_isIso h'
  have h3 := ncard_vertices_le_of_zeroTwoMove m
  simp only [vertices] at h2 h3
  omega

end TetrahedralGluing
