import Canon.Lemmas.Topology.InteriorInvariance
import Canon.Lemmas.Topology.Isotopy
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Surface.IdealTriangulation.Witnesses.Square

/-!
# Isotopies of the square without its corners

A homeomorphism of the unit square without its corners that is isotopic to the identity carries
each of the four sides into itself: by invariance of domain the stages of the isotopy keep the
boundary, and a point of the boundary cannot pass from one side to another.  So the square cut by
one diagonal and the square cut by the other are not isotopic, however the edges are numbered.
-/

open Topology Set

namespace Published3

namespace SquareIsotopy

open Surface.IdealTriangulation

/-- The unit square without its corners. -/
abbrev CutSquare : Type :=
  (squareCornersᶜ : Set (unitInterval × unitInterval))

/-- The inclusion of the square without its corners in the plane. -/
def inPlane (p : CutSquare) : ℝ × ℝ :=
  (((p : unitInterval × unitInterval).1 : ℝ), ((p : unitInterval × unitInterval).2 : ℝ))

/-- The inclusion is an embedding. -/
theorem isEmbedding_inPlane : IsEmbedding inPlane :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

/-- The point `p` lies on one of the four sides of the square. -/
def OnSide (p : CutSquare) : Prop :=
  ∃ e : Fin 5, e ≠ 0 ∧ p ∈ square.edgeSet e

/-- A point is off the sides exactly when it is interior to the square as a subset of the plane. -/
theorem inPlane_mem_interior_iff (p : CutSquare) :
    inPlane p ∈ interior (range inPlane) ↔ ¬ OnSide p := by
  have hside : OnSide p ↔ (inPlane p).2 = 0 ∨ (inPlane p).1 = 1 ∨ (inPlane p).2 = 1 ∨
      (inPlane p).1 = 0 := by
    constructor
    · rintro ⟨e, he, hp⟩
      rw [square_edgeSet] at hp
      fin_cases e
      · exact absurd rfl he
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr hp))
    · rintro (h | h | h | h)
      · exact ⟨1, by decide, by rw [square_edgeSet]; exact h⟩
      · exact ⟨2, by decide, by rw [square_edgeSet]; exact h⟩
      · exact ⟨3, by decide, by rw [square_edgeSet]; exact h⟩
      · exact ⟨4, by decide, by rw [square_edgeSet]; exact h⟩
  have hmem : ∀ q ∈ range inPlane, q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 := by
    rintro _ ⟨q, rfl⟩
    exact ⟨(q : unitInterval × unitInterval).1.2, (q : unitInterval × unitInterval).2.2⟩
  rw [hside]
  constructor
  · intro h
    rw [mem_interior_iff_mem_nhds] at h
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ((inPlane p).1 + t, (inPlane p).2) ∈ range inPlane := by
      have hc : ContinuousAt (fun t : ℝ => ((inPlane p).1 + t, (inPlane p).2)) 0 := by fun_prop
      exact hc.eventually_mem (by simpa using h)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, ((inPlane p).1, (inPlane p).2 + t) ∈ range inPlane := by
      have hc : ContinuousAt (fun t : ℝ => ((inPlane p).1, (inPlane p).2 + t)) 0 := by fun_prop
      exact hc.eventually_mem (by simpa using h)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    have hp := hball (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have hn := hball (y := -(ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
    have a1 := (hmem _ hp.1).1.2
    have a2 := (hmem _ hn.1).1.1
    have a3 := (hmem _ hp.2).2.2
    have a4 := (hmem _ hn.2).2.1
    simp only at a1 a2 a3 a4
    rintro (h | h | h | h) <;> linarith
  · intro h
    push Not at h
    obtain ⟨n1, n2, n3, n4⟩ := h
    have hp := hmem _ ⟨p, rfl⟩
    refine mem_interior.2 ⟨Ioo 0 1 ×ˢ Ioo 0 1, ?_, isOpen_Ioo.prod isOpen_Ioo,
      ⟨⟨lt_of_le_of_ne hp.1.1 n4.symm, lt_of_le_of_ne hp.1.2 n2⟩,
        ⟨lt_of_le_of_ne hp.2.1 n1.symm, lt_of_le_of_ne hp.2.2 n3⟩⟩⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine ⟨⟨(⟨u, hu.1.le, hu.2.le⟩, ⟨v, hv.1.le, hv.2.le⟩), ?_⟩, rfl⟩
    rintro ⟨h | h, -⟩
    · exact hu.1.ne' h
    · exact hu.2.ne h

/-- A homeomorphism of the square without its corners keeps the union of the sides. -/
theorem onSide_iff (h : CutSquare ≃ₜ CutSquare) (p : CutSquare) : OnSide (h p) ↔ OnSide p := by
  let j := isEmbedding_inPlane.toHomeomorph
  have hloc : ∀ x : ℝ × ℝ, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ φ.source :=
    fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩
  have key := Brouwer.mem_interior_iff_of_homeomorph rfl hloc hloc
    (j.symm.trans (h.trans j)) (j p)
  have e1 : ((j.symm.trans (h.trans j)) (j p) : ℝ × ℝ) = inPlane (h p) := by
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have e2 : ((j p : range inPlane) : ℝ × ℝ) = inPlane p := rfl
  rw [e1, e2, inPlane_mem_interior_iff, inPlane_mem_interior_iff] at key
  exact not_iff_not.1 key

/-- The edges of the square are closed. -/
theorem isClosed_edgeSet (e : Fin 5) : IsClosed (square.edgeSet e) := by
  rw [square_edgeSet]
  have h1 : Continuous fun p : CutSquare => ((p : unitInterval × unitInterval).1 : ℝ) := by
    fun_prop
  have h2 : Continuous fun p : CutSquare => ((p : unitInterval × unitInterval).2 : ℝ) := by
    fun_prop
  fin_cases e
  · exact isClosed_eq h1 h2
  · exact isClosed_eq h2 continuous_const
  · exact isClosed_eq h1 continuous_const
  · exact isClosed_eq h2 continuous_const
  · exact isClosed_eq h1 continuous_const

/-- An isotopy of the square without its corners keeps each side. -/
theorem mem_edgeSet_of_isotopic {h : CutSquare ≃ₜ CutSquare}
    (hh : (Homeomorph.refl CutSquare).IsotopicB h) {e : Fin 5} (he : e ≠ 0) {p : CutSquare}
    (hp : p ∈ square.edgeSet e) : h p ∈ square.edgeSet e := by
  obtain ⟨G, h0, h1, hG⟩ := Homeomorph.isotopic_iff.1 hh
  have hon : ∀ t, OnSide (G (t, p)) := fun t =>
    (onSide_iff (hG t).homeomorph p).2 ⟨e, he, hp⟩
  have hγ : Continuous fun t => G (t, p) := by fun_prop
  have hA : IsClosed {t | G (t, p) ∈ square.edgeSet e} := (isClosed_edgeSet e).preimage hγ
  have hB : IsClosed {t | G (t, p) ∉ square.edgeSet e} := by
    have : {t | G (t, p) ∉ square.edgeSet e} =
        ⋃ i ∈ {i : Fin 5 | i ≠ 0 ∧ i ≠ e}, {t | G (t, p) ∈ square.edgeSet i} := by
      ext t
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro ht
        obtain ⟨i, hi, hti⟩ := hon t
        exact ⟨i, ⟨hi, fun hie => ht (hie ▸ hti)⟩, hti⟩
      · rintro ⟨i, ⟨-, hie⟩, hti⟩ ht
        exact disjoint_left.1 (edgeSet_disjoint square hie) hti ht
    rw [this]
    exact (toFinite _).isClosed_biUnion fun i _ => (isClosed_edgeSet i).preimage hγ
  have huniv : {t | G (t, p) ∈ square.edgeSet e} = univ :=
    IsClopen.eq_univ ⟨hA, isClosed_compl_iff.1 hB⟩ ⟨0, by simpa [h0] using hp⟩
  have := huniv.ge (mem_univ 1)
  simpa [h1] using this

/-- An isotopy between the square cut by a diagonal and a triangulation with the same four sides
keeps the numbers of all edges. -/
theorem eq_refl_of_isIsotopic {F : Type*} {T : Surface.IdealTriangulation CutSquare F (Fin 5)}
    (hT : ∀ e, e ≠ 0 → T.edgeSet e = square.edgeSet e)
    {σ : Fin 5 ≃ Fin 5} (h : square.IsIsotopic T σ) : σ = Equiv.refl _ := by
  obtain ⟨g, hg, he⟩ := h
  have hfix : ∀ e, e ≠ 0 → σ e = e := by
    intro e hne
    by_contra hσ
    obtain ⟨p, hp⟩ := square.edgeSet_nonempty e
    have h1 : g p ∈ T.edgeSet (σ e) := he e ▸ mem_image_of_mem g hp
    have h2 : g p ∈ T.edgeSet e := hT e hne ▸ mem_edgeSet_of_isotopic hg hne hp
    exact disjoint_left.1 (edgeSet_disjoint T hσ) h1 h2
  ext e
  by_cases hne : e = 0
  · subst hne
    by_contra hσ
    have h0 : σ 0 ≠ 0 := fun h => hσ (by rw [h]; rfl)
    exact h0 (σ.injective (hfix _ h0))
  · rw [hfix e hne]
    rfl

/-- The square cut by one diagonal and the square cut by the other are not isotopic, for any
numbering of the edges. -/
theorem not_isIsotopic_squareFlip (σ : Fin 5 ≃ Fin 5) : ¬ square.IsIsotopic squareFlip σ := by
  intro h
  have hsides : ∀ e, e ≠ 0 → squareFlip.edgeSet e = square.edgeSet e := by
    intro e he
    rw [squareFlip_edgeSet, square_edgeSet]
    fin_cases e
    · exact absurd rfl he
    all_goals rfl
  obtain rfl := eq_refl_of_isIsotopic hsides h
  exact Surface.IdealTriangulationMovesSanity.not_isIsotopic_square_squareFlip.2 h

end SquareIsotopy

end Published3
