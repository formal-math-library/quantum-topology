/-
A straight triangulation of a planar surface on a graph of curves.
-/
import Canon.Lemmas.Triangulation.PiecewiseLinear
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.LensStraightening
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightClass
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightTriangulation

/-!
# Triangulations through a graph of curves

A planar surface has, for every large `N`, a triangulation of class `C¹` that a homeomorphism of
the plane makes straight, in which `N` equal pieces of each of some regular curves are edges,
straightened affinely in the parameter, and the only simplices on the division points are these
edges and points.

## Main results

* `TuraevViro.Surfaces.exists_curveGraph`: the triangulation.
* `TuraevViro.Surfaces.exists_numbering`: a chosen numbering of some of the vertices.
-/

open Function Set AbstractSimplicialComplex Manifold
open scoped Topology Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- Some vertices are numbered first, in a chosen order. -/
theorem exists_numbering {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {L : ℕ}
    (w : Fin L → Fin T.numVertices) (hw : Injective w) :
    ∃ (T' : TriangulationB X) (σ : Fin T.numVertices ≃ Fin T'.numVertices),
      StrictMono (σ ∘ w) ∧ (∀ s, s.map σ.toEmbedding ∈ T'.faces ↔ s ∈ T.faces) ∧
      ∀ y : T'.complex.stdRealization, ∃ hy, T'.toHomeomorph y =
        T.toHomeomorph ⟨(y : Fin T'.numVertices → ℝ) ∘ σ, hy⟩ := by
  classical
  have hL : L ≤ T.numVertices := by simpa using Fintype.card_le_of_injective w hw
  let e : {x // x ∈ range w} ≃ {x // x ∈ range (Fin.castLE hL)} :=
    (Equiv.ofInjective w hw).symm.trans (Equiv.ofInjective _ (Fin.castLE_injective hL))
  let σ : Equiv.Perm (Fin T.numVertices) := e.extendSubtype
  have hσ : ∀ i, σ (w i) = Fin.castLE hL i := fun i => by
    show e.extendSubtype (w i) = _
    rw [Equiv.extendSubtype_apply_of_mem e (w i) (mem_range_self i)]
    simp [e]
  refine ⟨T.reindex σ, σ, fun i l hil => ?_, fun s => ?_, fun y =>
    ⟨(TriangulationB.reindexHomeomorph T.faces σ y).2, rfl⟩⟩
  · show σ (w i) < σ (w l)
    rw [hσ, hσ]
    exact hil
  · show (s.map σ.toEmbedding).map σ.symm.toEmbedding ∈ T.faces ↔ _
    rw [Finset.map_map, ← Equiv.trans_toEmbedding, Equiv.self_trans_symm,
      Equiv.refl_toEmbedding, Finset.map_refl]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] [CompactSpace X]

/-- **The triangulation on the graph.**  The curves `α` contain the boundary of the surface; read
by `ι` they are the curves `g`, which meet at ends only, in distinct directions. -/
theorem exists_curveGraph {ι : X → ℂ} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι) (hιi : Injective ι)
    (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x)) {K : ℕ}
    {g : Fin K → ℝ → ℂ} (hg : ∀ q, ContDiff ℝ 1 (g q))
    (hd : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, deriv (g q) t ≠ 0)
    (hmeet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g i s = g j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (g i) s ≠ r • ((1 - 2 * t) • deriv (g j) t))
    (α : Fin K → ℝ → X) (hgα : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, g q t = ι (α q t))
    (hcover : ∀ x, ¬ (𝓡∂ 2).IsInteriorPoint x → ∃ q, ∃ t ∈ Icc (0 : ℝ) 1, α q t = x) :
    ∃ N₀, ∀ N, N₀ ≤ N → 2 ≤ N ∧ ∃ (T : TriangulationB X) (p : Fin T.numVertices → ℂ) (h : ℂ ≃ₜ ℂ)
      (V : Fin K → ℕ → Fin T.numVertices), Injective p ∧
      (∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → h z = z) ∧
      (∀ y, h (ι (T.toHomeomorph y)) = ∑ v, (y : Fin T.numVertices → ℝ) v • p v) ∧
      (∀ s ∈ T.faces, s.card ≤ 3) ∧ T.IsOfClass (𝓡∂ 2) 1 ∧ AntilipschitzWith 2 h.symm ∧
      (∀ s ∈ T.faces, ContDiffOn ℝ 1 h.symm
        (convexHull ℝ (p '' (s : Set (Fin T.numVertices))))) ∧
      (∀ q a, a ≤ N → p (V q a) = g q (a / N) ∧ h (g q (a / N)) = g q (a / N)) ∧
      (∀ q a, a < N → V q a ≠ V q (a + 1) ∧ {V q a, V q (a + 1)} ∈ T.faces ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          h (g q ((a + s) / N)) = (1 - s) • p (V q a) + s • p (V q (a + 1))) ∧
      ∀ s ∈ T.faces, (∀ v ∈ s, ∃ q a, a ≤ N ∧ v = V q a) →
        s.card = 1 ∨ ∃ q a, a < N ∧ s = {V q a, V q (a + 1)} := by
  classical
  obtain ⟨δ, hδ, N₁, hN₁⟩ := exists_lens_straightening hg hd hmeet
  refine ⟨max N₁ 2, fun N hN => ⟨le_of_max_le_right hN, ?_⟩⟩
  have hN0 : 0 < N := lt_of_lt_of_le two_pos (le_of_max_le_right hN)
  obtain ⟨h, hbdd, hanti, hpiece, hC, hid, hsep⟩ := hN₁ N (le_of_max_le_left hN)
  let P : Fin K → ℕ → ℂ := fun q a => g q (a / N)
  let E : Fin K × Fin N ≃ Fin (K * N) := finProdFinEquiv
  let A : Fin (K * N) → ℂ := fun e => P (E.symm e).1 (E.symm e).2
  let B : Fin (K * N) → ℂ := fun e => P (E.symm e).1 ((E.symm e).2 + 1)
  have hne : ∀ e, A e ≠ B e := fun e => (hpiece _ _ (E.symm e).2.2).1
  have hline : ∀ q a, a < N → ∀ s ∈ Icc (0 : ℝ) 1,
      h (g q ((a + s) / N)) = (1 - s) • P q a + s • P q (a + 1) := fun q a ha s hs => by
    rw [← (hpiece q a ha).2 s hs, Homeomorph.apply_symm_apply]
  have hfix : ∀ q a, a ≤ N → h (P q a) = P q a := fun q a ha => by
    rcases ha.lt_or_eq with hlt | rfl
    · simpa [P] using hline q a hlt 0 (left_mem_Icc.2 zero_le_one)
    · have := hline q (a - 1) (Nat.sub_lt hN0 one_pos) 1 (right_mem_Icc.2 zero_le_one)
      simpa [P, Nat.sub_add_cancel (Nat.one_le_of_lt hN0), Nat.cast_sub (Nat.one_le_of_lt hN0)]
        using this
  have hdiamond : ∀ q q' (a b : ℕ), a < N → b < N → (q, a) ≠ (q', b) → ∀ c c',
      ∀ z ∈ halfDiamond (P q a) (P q (a + 1)) δ c,
        z ∈ halfDiamond (P q' b) (P q' (b + 1)) δ c' →
          (z = P q a ∨ z = P q (a + 1)) ∧ (z = P q' b ∨ z = P q' (b + 1)) :=
    fun q q' a b ha hb hne c c' z hz hz' => by
      have := hsep q q' a b ha hb hne c c' ⟨hz, hz'⟩
      simpa [P] using this
  have hinne : ∀ e e', e ≠ e' → ((E.symm e).1, ((E.symm e).2 : ℕ)) ≠
      ((E.symm e').1, ((E.symm e').2 : ℕ)) := fun e e' hee heq => hee (E.symm.injective
    (Prod.ext (Prod.ext_iff.1 heq).1 (Fin.ext (Prod.ext_iff.1 heq).2)))
  -- the straightened surface
  let f : X → ℂ := h ∘ ι
  have hfc : Continuous f := h.continuous.comp hι.continuous
  have hfi : Injective f := h.injective.comp hιi
  have hrange : range f = h '' range ι := range_comp h ι
  have hcl : closure (interior (range f)) = range f := by
    rw [hrange, ← h.image_interior, ← h.image_closure, closure_interior_range hι.continuous hιi]
  have hseg : ∀ e, segment ℝ (A e) (B e) ⊆ range f := fun e => by
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    have ha := (E.symm e).2.2
    refine ⟨α (E.symm e).1 (((E.symm e).2 + y) / N), ?_⟩
    have ht : (((E.symm e).2 : ℕ) + y : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
      have : (((E.symm e).2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast ha
      exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    show h (ι _) = _
    rw [← hgα _ _ ht, hline _ _ ha y ⟨hy, by linarith⟩, show x = 1 - y by linarith]
  have hfr : frontier (range f) ⊆ ⋃ e, segment ℝ (A e) (B e) := by
    intro z hz
    rw [(isCompact_range hfc).isClosed.frontier_eq] at hz
    obtain ⟨⟨x, rfl⟩, hnot⟩ := hz
    obtain ⟨q, t, ht, rfl⟩ := hcover x fun hi => hnot (by
      rw [hrange, ← h.image_interior]
      exact mem_image_of_mem h ((isInteriorPoint_iff_mem_interior_range' hι.continuous hιi x).1 hi))
    -- a piece holds the parameter
    set a := min ⌊t * N⌋₊ (N - 1)
    have ha : a < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN0 one_pos)
    have htN : 0 ≤ t * N := mul_nonneg ht.1 (by positivity)
    have hlo : (a : ℝ) / N ≤ t := by
      rw [div_le_iff₀ (by exact_mod_cast hN0)]
      exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le htN)
    have hhi : t ≤ ((a + 1 : ℕ) : ℝ) / N := by
      rw [le_div_iff₀ (by exact_mod_cast hN0)]
      rcases min_choice ⌊t * N⌋₊ (N - 1) with h' | h'
      · simp only [a, h']
        push_cast
        exact (Nat.lt_floor_add_one _).le
      · simp only [a, h', Nat.sub_add_cancel (Nat.one_le_of_lt hN0)]
        exact mul_le_of_le_one_left (by positivity) ht.2
    refine mem_iUnion.2 ⟨E (q, ⟨a, ha⟩), ?_⟩
    simp only [A, B, E.symm_apply_apply]
    show h (ι (α q t)) ∈ segment ℝ (g q _) (g q _)
    rw [div_le_iff₀ (by exact_mod_cast hN0)] at hlo
    rw [le_div_iff₀ (by exact_mod_cast hN0)] at hhi
    push_cast at hhi
    have hs : t * N - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e := hline q a ha (t * N - a) hs
    rw [add_sub_cancel, mul_div_cancel_right₀ _ (by exact_mod_cast hN0.ne' : (N : ℝ) ≠ 0)] at e
    rw [← hgα q t ht, e]
    exact ⟨1 - (t * N - a), t * N - a, by linarith [hs.2], hs.1, by ring, rfl⟩
  obtain ⟨T₀, p, hpi, hΛ, hcard, hends, hall, hcell⟩ := exists_straightTriangulation A B hne hδ
    (fun e e' hee => hdiamond _ _ _ _ (E.symm e).2.2 (E.symm e').2.2 (hinne e e' hee))
    (isCompact_range hfc) hcl hseg hfr
  let φ : X ≃ₜ range f := (hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  let T : TriangulationB X := { T₀ with toHomeomorph := T₀.toHomeomorph.trans φ.symm }
  have hvert : ∀ q a, a ≤ N → ∃ v, p v = P q a := fun q a ha => by
    rcases ha.lt_or_eq with hlt | rfl
    · obtain ⟨v, w, hv, -⟩ := hends (E (q, ⟨a, hlt⟩))
      exact ⟨v, by simpa [A] using hv⟩
    · obtain ⟨v, w, -, hw, -⟩ := hends (E (q, ⟨a - 1, Nat.sub_lt hN0 one_pos⟩))
      exact ⟨w, by simpa [B, Nat.sub_add_cancel (Nat.one_le_of_lt hN0)] using hw⟩
  choose V hV using hvert
  let W : Fin K → ℕ → Fin T₀.numVertices := fun q a => V q (min a N) (min_le_right a N)
  have hW : ∀ q a, a ≤ N → p (W q a) = P q a := fun q a ha => by
    simp only [W, hV, min_eq_left ha]
  have hedge : ∀ q a, a < N → {W q a, W q (a + 1)} ∈ T₀.faces := fun q a ha => by
    obtain ⟨v, w, hv, hw, hf⟩ := hends (E (q, ⟨a, ha⟩))
    simp only [A, B, E.symm_apply_apply] at hv hw
    rwa [← hpi (hv.trans (hW q a ha.le).symm), ← hpi (hw.trans (hW q (a + 1) ha).symm)]
  have hcls : ∀ s ∈ T₀.faces,
      ContDiffOn ℝ 1 h.symm (convexHull ℝ (p '' (s : Set (Fin T₀.numVertices)))) := fun s hs => by
    rcases hcell s hs with ⟨e, c, hs'⟩ | hs'
    · exact (hC _ _ c (E.symm e).2.2).mono hs'
    · exact contDiffOn_id.congr fun z hz => hid z fun q a ha hO =>
        hs' hz (mem_iUnion.2 ⟨E (q, ⟨a, ha⟩), by simpa [A, B, P] using hO⟩)
  have hΛι : ∀ y, h (ι (T.toHomeomorph y)) = ∑ v, (y : Fin T₀.numVertices → ℝ) v • p v := fun y => by
    rw [← hΛ y]
    exact congrArg Subtype.val (φ.apply_symm_apply (T₀.toHomeomorph y))
  refine ⟨T, p, h, W, hpi, hbdd, hΛι, hcard,
    isOfClass_of_straight hι hιi hιd T p hanti (fun y => (h.symm_apply_eq.2 (hΛι y).symm).symm)
      hcls, hanti, hcls, fun q a ha => ⟨hW q a ha, hfix q a ha⟩,
    fun q a ha => ⟨fun he => ?_, hedge q a ha, ?_⟩, fun s hs hv => ?_⟩
  · exact (hpiece q a ha).1 (by
      have := congrArg p he
      rwa [hW q a ha.le, hW q (a + 1) ha] at this)
  · rw [hW q a ha.le, hW q (a + 1) ha]
    exact hline q a ha
  · have hv' : ∀ v ∈ s, ∃ e, p v = A e ∨ p v = B e := fun v hv' => by
      obtain ⟨q, a, ha, rfl⟩ := hv v hv'
      rcases ha.lt_or_eq with hlt | rfl
      · exact ⟨E (q, ⟨a, hlt⟩), Or.inl (by simp [A, hW q a ha])⟩
      · exact ⟨E (q, ⟨a - 1, Nat.sub_lt hN0 one_pos⟩), Or.inr (by
          simp [B, hW q a le_rfl, Nat.sub_add_cancel (Nat.one_le_of_lt hN0)])⟩
    refine (hall s hs hv').imp_right fun ⟨e, he⟩ => ⟨(E.symm e).1, (E.symm e).2, (E.symm e).2.2, ?_⟩
    refine Finset.image_injective hpi ?_
    rw [he, Finset.image_insert, Finset.image_singleton, hW _ _ (E.symm e).2.2.le,
      hW _ _ (Nat.succ_le_of_lt (E.symm e).2.2)]

end TuraevViro.Surfaces
