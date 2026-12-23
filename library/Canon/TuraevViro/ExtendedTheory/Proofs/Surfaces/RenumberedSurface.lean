/-
Triangulated surfaces with their vertices renumbered.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport

/-!
# Renumbered surfaces

For every numbering of its vertices a triangulated surface has a copy with that numbering: the
same simplices at the same points, the same positive triangles and the relabelled closure by
discs.  So the receiving end of a step between two surfaces can be given the order of the vertices
that the step asks for.

## Main results

* `TuraevViro.Surfaces.nonempty_discClosure_of_equiv`: closures by discs along renumberings.
* `TuraevViro.Surfaces.exists_renumberedSurface`: the copy.
-/

open Function Set PreAbstractSimplicialComplex BordismB DefectTQFT AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

open ShortProofs.TuraevViroExtended ShortProofs.TuraevViroExtended.Pieces

/-- Conjugated permutations have corresponding cycles. -/
theorem sameCycle_permCongr_iff {α β : Type*} (g : α ≃ β) (f : Equiv.Perm α) (x y : β) :
    (g.permCongr f).SameCycle x y ↔ f.SameCycle (g.symm x) (g.symm y) := by
  refine exists_congr fun i => ?_
  rw [show g.permCongr f ^ i = g.permCongr (f ^ i) from (map_zpow g.permCongrHom f i).symm,
    Equiv.permCongr_apply]
  exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩

section Closure

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')}

open Classical in
/-- **A closure by discs along a renumbering** of complexes with positive triangles. -/
theorem nonempty_discClosure_of_equiv (σ : Fin n ≃ Fin n') (hP : IsTriangleOrder K P)
    (hP' : IsTriangleOrder K' P') (hK : ∀ s, s.image σ ∈ K'.faces ↔ s ∈ K.faces)
    (hmem : ∀ a b c, ![σ a, σ b, σ c] ∈ P' ↔ ![a, b, c] ∈ P) (S : DiscClosure K P v) :
    Nonempty (DiscClosure K' P' (σ ∘ v)) := by
  have hpair : ∀ a b, ({σ a, σ b} : Finset (Fin n')) ∈ K'.faces ↔ {a, b} ∈ K.faces := fun a b => by
    rw [← hK, Finset.image_insert, Finset.image_singleton]
  let g : K.Dart ≃ K'.Dart :=
    { toFun := fun d => ⟨(σ d.1.1, σ d.1.2), σ.injective.ne d.2.1, (hpair _ _).2 d.2.2⟩
      invFun := fun d => ⟨(σ.symm d.1.1, σ.symm d.1.2), σ.symm.injective.ne d.2.1, (hpair _ _).1
        (by rw [σ.apply_symm_apply, σ.apply_symm_apply]; exact d.2.2)⟩
      left_inv := fun d => Subtype.ext (Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _))
      right_inv := fun d => Subtype.ext (Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)) }
  have hcard : ∀ t : K.OrdTriangle, ((triangleVertices t).image σ).card = 3 := fun t => by
    rw [Finset.card_image_of_injective _ σ.injective, (triangleVertices_mem t).2]
  choose tr htr using fun t : K.OrdTriangle =>
    exists_triangleVertices_eq ((hK _).2 (triangleVertices_mem t).1) (hcard t)
  have htr_inj : Injective tr := fun t t' e => triangleVertices_injective
    (Finset.image_injective σ.injective ((htr t).symm.trans ((congrArg _ e).trans (htr t'))))
  have hnext : ∀ d, ((g.permCongr S.rot)⁻¹ * Dart.flip K') d =
      g.permCongr (S.rot⁻¹ * Dart.flip K) d := fun d => by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.permCongr_apply]
    rfl
  refine ⟨
    { rot := g.permCongr S.rot
      face := fun d => Sum.map tr id (S.face (g.symm d))
      discBase := fun j => g (S.discBase j)
      vert_surjective := fun x => ?_
      card_le_three := fun s hs => ?_
      vert_eq_iff := fun d d' => ?_
      face_eq_iff := fun d d' => ?_
      face_side := fun t => ?_
      next_side := fun t i => ?_
      face_discBase := fun j => ?_
      vert_discBase := fun j => congrArg σ (S.vert_discBase j)
      disc_vertex_inj := fun d d' j j' hd hd' e => ?_
      disc_opposite := fun d j hd => ?_ }⟩
  · obtain ⟨d, hd⟩ := S.vert_surjective (σ.symm x)
    exact ⟨g d, show σ d.1.1 = x by rw [hd, σ.apply_symm_apply]⟩
  · have h := S.card_le_three (s.image σ.symm) ((hK _).1 (by
      rw [Finset.image_image, σ.self_comp_symm, Finset.image_id]; exact hs))
    rwa [Finset.card_image_of_injective _ σ.symm.injective] at h
  · rw [sameCycle_permCongr_iff, ← S.vert_eq_iff]
    exact σ.symm.injective.eq_iff.symm
  · rw [show (g.permCongr S.rot)⁻¹ * Dart.flip K' = g.permCongr (S.rot⁻¹ * Dart.flip K) from
      Equiv.ext hnext, sameCycle_permCongr_iff, ← S.face_eq_iff]
    exact ((Sum.map_injective.2 ⟨htr_inj, injective_id⟩).eq_iff)
  · set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P')
    obtain ⟨c, hc, hc'⟩ := triangle_side_spec hP' t 0
    have hset : ({(t.side b 0).1.1, (t.side b 0).1.2, c} : Finset (Fin n')) =
        triangleVertices t := by
      rw [show c = (t.side b (0 + 1)).1.2 from (congrArg Prod.snd hc').symm]
      cases b
      · ext u
        simp only [OrdTriangle.side, Dart.swap, triangleVertices, zero_add, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      · rfl
    obtain ⟨⟨t₀, ht₀, hv⟩, -⟩ := side_of_mem hP S (d := g.symm (t.side b 0)) (c := σ.symm c)
      ((hmem _ _ _).1 (by
        show ![σ (σ.symm _), σ (σ.symm _), σ (σ.symm c)] ∈ P'
        simpa only [σ.apply_symm_apply] using hc))
    show Sum.map tr id (S.face (g.symm (t.side b 0))) = _
    rw [ht₀]
    refine congrArg Sum.inl (triangleVertices_injective ((htr t₀).trans ?_))
    rw [show triangleVertices t₀ = _ from hv, ← hset]
    show Finset.image σ {σ.symm _, σ.symm _, σ.symm c} = _
    simp
  · set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P')
    obtain ⟨c, hc, hc'⟩ := triangle_side_spec hP' t i
    obtain ⟨-, h2⟩ := side_of_mem hP S (d := g.symm (t.side b i)) (c := σ.symm c)
      ((hmem _ _ _).1 (by
        show ![σ (σ.symm _), σ (σ.symm _), σ (σ.symm c)] ∈ P'
        simpa only [σ.apply_symm_apply] using hc))
    refine Subtype.ext ?_
    rw [hnext, Equiv.permCongr_apply, hc']
    show (σ _, σ _) = _
    rw [h2]
    exact Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)
  · rw [Equiv.symm_apply_apply, S.face_discBase]
    rfl
  · obtain ⟨i, hi⟩ : ∃ i, S.face (g.symm d) = Sum.inr i := by
      rcases h : S.face (g.symm d) with t | i <;> simp_all
    obtain ⟨i', hi'⟩ : ∃ i, S.face (g.symm d') = Sum.inr i := by
      rcases h : S.face (g.symm d') with t | i <;> simp_all
    exact g.symm.injective (S.disc_vertex_inj _ _ i i' hi hi' (congrArg σ.symm e))
  · obtain ⟨i, hi⟩ : ∃ i, S.face (g.symm d) = Sum.inr i := by
      rcases h : S.face (g.symm d) with t | i <;> simp_all
    obtain ⟨t, ht⟩ := S.disc_opposite _ i hi
    refine ⟨tr t, ?_⟩
    show Sum.map tr id (S.face (g.symm d.swap)) = _
    rw [show g.symm d.swap = (g.symm d).swap from rfl, ht]
    rfl

end Closure

variable {N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {ι : Type} {p : ι → N.carrier}

/-- A triangulation with the simplices, points and positive orderings of a triangulated surface
is one, with relabelled closure by discs. -/
theorem exists_surface_of_equiv (T : SurfaceTriangulation false S p)
    (R : TriangulationB S.carrier) (σ : Fin T.triangulation.numVertices ≃ Fin R.numVertices)
    (hfaces : ∀ s, s.image σ ∈ R.faces ↔ s ∈ T.triangulation.faces)
    (hex : ∀ s ∈ R.faces, ∃ t ∈ T.triangulation.faces, t.image σ = s)
    (hord : ∀ u : Fin 3 → Fin T.triangulation.numVertices,
      R.IsPositiveOrdering S.orientation (fun i => σ (u i)) ↔
        T.triangulation.IsPositiveOrdering S.orientation u)
    (hpt : ∀ (y : T.triangulation.complex.stdRealization) (y' : R.complex.stdRealization),
      (∀ u, (y' : Fin R.numVertices → ℝ) (σ u) = (y : Fin T.triangulation.numVertices → ℝ) u) →
        R.toHomeomorph y' = T.triangulation.toHomeomorph y) :
    ∃ (T' : SurfaceTriangulation false S p)
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      (∀ u w, τ u ≤ τ w ↔ σ u ≤ σ w) ∧
      IsRelabelling T.closure T'.closure τ (Equiv.refl ι) ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      (∀ (y : T.triangulation.complex.stdRealization)
        (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = T.triangulation.toHomeomorph y) ∧
      ∀ a b c, T'.triangulation.IsPositiveOrdering S.orientation ![τ a, τ b, τ c] ↔
        T.triangulation.IsPositiveOrdering S.orientation ![a, b, c] := by
  classical
  have hpos : ∀ a b c, R.IsPositiveOrdering S.orientation ![σ a, σ b, σ c] ↔
      T.triangulation.IsPositiveOrdering S.orientation ![a, b, c] := fun a b c => by
    rw [show (![σ a, σ b, σ c] : Fin 3 → Fin R.numVertices) = fun i => σ (![a, b, c] i) from
      funext fun i => by fin_cases i <;> rfl]
    exact hord ![a, b, c]
  have hsm : R.IsSmoothlyOrientable (orientBy false S.orientation) id 2 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hex s hs
    rw [Finset.card_image_of_injective _ σ.injective]
    refine ⟨(T.smooth t ht).1, fun h3 => ?_⟩
    obtain ⟨u, hu, hp⟩ := (T.smooth t ht).2 h3
    exact ⟨fun i => σ (u i), by rw [← hu, Finset.image_image]; rfl, (hord u).2 hp⟩
  obtain ⟨D⟩ := nonempty_discClosure_of_equiv
    (P' := {s | R.IsPositiveOrdering (orientBy false S.orientation) s})
    σ (isTriangleOrder_positive T.smooth) (isTriangleOrder_positive hsm) hfaces hpos T.closure
  have hmark : ∀ j, R.simplex {σ (T.marked j)} = {S.outCollar (⟨0, le_rfl⟩, p j)} := by
    intro j
    obtain ⟨y, hy, hye⟩ := (T.simplex_marked j).ge (Set.mem_singleton _)
    obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := R) σ.injective (fun s hs => (hfaces s).2 hs) y
    have hv : ∀ u, y'.1 (σ u) = y.1 u := fun u =>
      (congrFun hy' _).trans (σ.injective.extend_apply _ _ u)
    have hy₁ : y'.1 ∈ closedFace ({σ (T.marked j)} : Finset (Fin R.numVertices)) := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · obtain ⟨u, rfl⟩ := σ.surjective i
        exact (hv u).symm ▸ hy.1.1 u
      · rw [← σ.sum_comp]
        simpa only [hv] using hy.1.2
      · obtain ⟨u, rfl⟩ := σ.surjective i
        exact (hv u).trans (hy.2 u (by simpa using hi))
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨y', hy₁, (hpt y y' hv).trans hye⟩)
    rintro _ ⟨z, hz, rfl⟩
    refine Set.mem_singleton_iff.2 ?_
    rw [← hye, ← hpt y y' hv]
    refine congrArg _ (Subtype.ext (funext fun i => ?_))
    have key : ∀ w : Fin R.numVertices → ℝ, w ∈ closedFace ({σ (T.marked j)} : Finset _) →
        w i = if i = σ (T.marked j) then 1 else 0 := fun w hw => by
      split_ifs with h
      · subst h
        rw [← hw.1.2]
        exact (Finset.sum_eq_single _ (fun b _ hb => hw.2 b (Finset.notMem_singleton.2 hb))
          fun hh => absurd (Finset.mem_univ _) hh).symm
      · exact hw.2 i (Finset.notMem_singleton.2 h)
    rw [key _ hz, key _ hy₁]
  refine ⟨⟨R, hsm, fun j => σ (T.marked j), hmark, D⟩, σ, fun _ _ => Iff.rfl,
    isRelabelling_of_iff (isTriangleOrder_positive T.smooth) (isTriangleOrder_positive hsm) σ
      (Equiv.refl ι) (fun a b _ => ?_) hpos (fun _ => rfl), hfaces, hpt, hpos⟩
  rw [← hfaces, Finset.image_insert, Finset.image_singleton]

/-- **A surface with renumbered vertices.**  For every numbering it has the simplices, points and
positive triangles of the given one, and its closure by discs is relabelled. -/
theorem exists_renumberedSurface (T : SurfaceTriangulation false S p) {n : ℕ}
    (σ : Fin T.triangulation.numVertices ≃ Fin n) :
    ∃ (T' : SurfaceTriangulation false S p)
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      (∀ u w, τ u ≤ τ w ↔ σ u ≤ σ w) ∧
      IsRelabelling T.closure T'.closure τ (Equiv.refl ι) ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      (∀ (y : T.triangulation.complex.stdRealization)
        (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = T.triangulation.toHomeomorph y) ∧
      ∀ a b c, T'.triangulation.IsPositiveOrdering S.orientation ![τ a, τ b, τ c] ↔
        T.triangulation.IsPositiveOrdering S.orientation ![a, b, c] :=
  exists_surface_of_equiv T (reindex T.triangulation σ) σ
    (fun _ => mem_reindex_faces T.triangulation σ)
    (fun _ hs => exists_of_mem_reindex_faces T.triangulation σ hs)
    (isPositiveOrderingOver_reindex_iff _ _ T.triangulation σ)
    (fun y y' h => reindex_apply T.triangulation σ y y' h)

end TuraevViro.Surfaces
