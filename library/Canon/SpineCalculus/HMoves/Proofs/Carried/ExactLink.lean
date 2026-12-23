/-
Weights exact over weights with link edges have link edges.
-/
import Canon.SpineCalculus.HMoves.Proofs.Carried.Exact

/-!
# Link edges of exact weights

When a tame link of a closed 3-manifold is a union of edges of base weights, two or none at each
vertex, it is one of edges of every finite weights exact over them.

Route: the link is cut by the exact weights, since carriers in the base grow with carriers. In a
smooth structure in which it is straight it holds no triangle, so near each vertex on it it is two
edges.

## Main results

* `SpineCalculus.exists_isLinkEdges_of_isExactOver`
-/

noncomputable section

open Set Function Manifold3 QuantumHyperbolic

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {U V : Type*}

/-- With a larger carrier in exact weights the carrier in the base is larger. -/
theorem IsExactOver.carrier_subset {W : Weights M U} {B : Weights M V} {car : U → Finset V}
    (hW : IsExactOver W B car) {p q : M} (h : W.carrier q ⊆ W.carrier p) :
    B.carrier q ⊆ B.carrier p := fun v hv =>
  let ⟨x, hx, hvx⟩ := (hW q v).1 hv
  (hW p v).2 ⟨x, h hx, hvx⟩

/-- A closed simplex with three vertices lies in no straight set. -/
theorem card_le_two_of_closedFace_subset [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Set M} (hs : IsStraightLink L)
    (W : Weights M U) {s : Finset U} (hsW : s ∈ W.faces) (hsub : W.closedFace s ⊆ L) :
    s.card ≤ 2 := by
  classical
  obtain ⟨n, hn, g, hgc, hgi, hgr⟩ : ∃ (n : ℕ) (_ : s.card ≤ n + 1)
      (g : stdSimplex ℝ (Fin (n + 1)) → M),
      Continuous g ∧ Injective g ∧ range g = W.closedFace s := by
    obtain ⟨g, -, hgc, hgi, hgr, -⟩ := exists_cellMap W hsW
    exact ⟨s.card - 1, by omega, g, hgc, hgi, hgr⟩
  let b : Fin (n + 1) → Fin (n + 1) → ℝ := fun a => Pi.single a 1
  have hb : Injective b := fun a a' h => by
    by_contra hne
    simpa [b, hne] using congrFun h a
  set t : Finset (Fin (n + 1) → ℝ) := Finset.univ.image b
  have hli : LinearIndependent ℝ b := Pi.linearIndependent_single_one (Fin (n + 1)) ℝ
  have htr : (t : Set (Fin (n + 1) → ℝ)) = range b := by simp [t]
  have hhull : convexHull ℝ (t : Set (Fin (n + 1) → ℝ)) = stdSimplex ℝ (Fin (n + 1)) := by
    rw [htr]
    exact convexHull_rangle_single_eq_stdSimplex ℝ (Fin (n + 1))
  have hind : AffineIndependent ℝ ((↑) : t → Fin (n + 1) → ℝ) := by
    have h := (hli.affineIndependent).range
    rw [← htr] at h
    exact h
  let h : (Fin (n + 1) → ℝ) → M := fun x =>
    if hx : x ∈ stdSimplex ℝ (Fin (n + 1)) then g ⟨x, hx⟩ else g ⟨b 0, single_mem_stdSimplex ℝ 0⟩
  have hh : ∀ x, ∀ hx : x ∈ stdSimplex ℝ (Fin (n + 1)), h x = g ⟨x, hx⟩ := fun x hx => dif_pos hx
  have := hs.card_le_two (h := h) hind
    (by
      rw [hhull, continuousOn_iff_continuous_domRestrict]
      exact hgc.congr fun x => (hh x.1 x.2).symm)
    (by
      rw [hhull]
      intro x hx y hy he
      rw [hh x hx, hh y hy] at he
      exact congrArg Subtype.val (hgi he))
    (by
      rw [hhull]
      intro x hx
      rw [hh x hx]
      exact hsub (hgr.subset (mem_range_self _)))
  rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin] at this
  omega

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [DecidableEq U]
  [DecidableEq V]

/-- A tame link which is a union of link edges of base weights is one of link edges of finite
weights exact over them. -/
theorem exists_isLinkEdges_of_isExactOver {L : Set M} (hL : IsTameLink L) {B : Weights M V}
    {H : Finset (Finset V)} {W : Weights M U} {car : U → Finset V} (hB : IsLinkEdges B H L)
    (hfin : W.faces.Finite) (hW : IsExactOver W B car) :
    ∃ HW, IsLinkEdges W HW L := by
  obtain ⟨O, cs, -, hO, -, hs⟩ := hL.exists_straight fun y =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  let e : M ≃ₜ O := ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hO.symm))
  have : CompactSpace O := e.compactSpace
  have hcut : ∀ p ∈ L, W.closedFace (W.carrier p) ⊆ L := by
    intro p hp q hq
    obtain ⟨f, hf, hpf⟩ := mem_iUnion₂.1 (hB.iUnion_eq.symm.subset hp)
    exact hB.iUnion_eq.subset (mem_iUnion₂.2 ⟨f, hf, (hW.carrier_subset hq).trans hpf⟩)
  obtain ⟨HW, hHW⟩ := hs.isLinkEdges (W := W.comap e.symm) hfin
    (fun q (hq : (q : M) ∈ L) r hr => hcut _ hq hr)
    fun s hs' hsub => card_le_two_of_closedFace_subset hs _ hs' hsub
  refine ⟨HW, hHW.mem_faces, hHW.card_eq_two, hHW.degree, ?_⟩
  ext p
  have h := Set.ext_iff.1 hHW.iUnion_eq (e p)
  simp only [mem_iUnion₂, Weights.closedFace_comap, mem_preimage, e.symm_apply_apply] at h ⊢
  exact h

end SpineCalculus

end
