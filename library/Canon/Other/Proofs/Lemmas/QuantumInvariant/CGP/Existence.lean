import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.IsotopyColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# The constants and the existence of a value in the surgery formula

The two constants are the scalars of every Kirby colour of the degree of a generic strand, and a
computable presentation with Kirby colours of the induced degrees has a renormalised value, since
every colour of a component is then projective.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Canon

universe u v

open UnrolledWeightModule SlicedTangle RenormalizedInvariant

variable {r : ℕ} [r.AtLeastTwo]

/-- The colour of a component or of a strand of the graph is that of an edge of every colouring
of a diagram of them. -/
lemma SurgeryRibbonDiagram.Depicts.hasEdgeColouredIn_colour {D : SurgeryRibbonDiagram r}
    {L : SpatialFramedLink} {num : Fin L.numComponents ≃ Fin D.numSurgery}
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : D.Depicts L num T)
    (c : Fin D.numSurgery → UnrolledWeightModule r) {I : ObjectProperty (UnrolledWeightModule r)}
    {k : Fin L.numComponents ⊕ T.Strand}
    (hk : I (Sum.elim c id (Sum.map num T.strandColour k))) :
    HasEdgeColouredIn (D.colour c) I := by
  obtain ⟨-, G, G', ⟨eL, eE, -, hlc, hec, -⟩, hiso, hdr⟩ := h
  obtain ⟨e, he⟩ : ∃ e, G.1.strandColour e = Sum.map num T.strandColour k := by
    rcases k with i | l | i
    exacts [⟨.inl (eL (.inl i)), hlc _⟩, ⟨.inl (eL (.inr l)), hlc _⟩, ⟨.inr (eE i), hec _⟩]
  obtain ⟨e', he'⟩ := (hiso.exists_strandColour_eq_iff _).1 ⟨e, he⟩
  obtain ⟨x, hx, a, ha, hac⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdr e'
  refine ⟨_, List.mem_map_of_mem hx, Prod.map (Sum.elim c id) id a, ?_, ?_⟩
  · rw [Slice.src_mapColours, Slice.tgt_mapColours, ← List.map_append]
    exact List.mem_map_of_mem ha
  · simpa [hac.trans he'] using hk

/-- The modules in a Kirby colour are projective. -/
lemma projective_of_isKirbyColour {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {Ω : UnrolledWeightModule r →₀ ℂ} (hΩ : IsKirbyColour r g Ω) {U : UnrolledWeightModule r}
    (hU : U ∈ Ω.support) : Projective U := by
  classical
  obtain ⟨α, hα, -, rfl⟩ := hΩ
  obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hU)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
  exact projective_highestWeightModule fun n hn =>
    hα (n - r + 1 + 2 * i) (by push_cast; linear_combination hn)

/-- A graph with an edge of projective colour has a value. -/
lemma exists_isProjectiveRenormalizedValue (L : ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    (h : HasEdgeColouredIn L fun P => Projective P) :
    ∃ x, IsProjectiveRenormalizedValue r L x := by
  obtain ⟨V, hV, T, hT⟩ := exists_isCuttingPresentation L h
  exact ⟨_, projectiveTrace r, isModifiedTrace_projectiveTrace,
    fun α hα h => projectiveTrace_highestWeightModule hα h, V, hV, T, hT, rfl⟩

/-- At every generic parameter the two constants are the scalars of every Kirby colour of the
degree of the strand. -/
theorem sum_encircled_of_isKirbyColour (a : ℂ) (ha : ∀ n : ℤ, a ≠ n)
    (Ω : UnrolledWeightModule r →₀ ℂ)
    (hΩ : IsKirbyColour r (QuotientAddGroup.mk (a + r - 1)) Ω) :
    encircledPlus Ω (highestWeightModule r a) =
        deltaPlus r • 𝟙 (highestWeightModule r a) ∧
      encircledMinus Ω (highestWeightModule r a) =
        deltaMinus r • 𝟙 (highestWeightModule r a) := by
  obtain ⟨α, -, h, rfl⟩ := hΩ
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul] at hk
  have e : α = a + r - 1 + 2 * ((-k : ℤ) : ℂ) := by push_cast; linear_combination hk
  rw [deltaPlus_eq, deltaMinus_eq]
  exact ⟨sum_encircledPlus ha e, sum_encircledMinus ha e⟩

/-- A computable presentation with Kirby colours of the induced degrees has a value, which gives
a value of the invariant of the triple. -/
theorem exists_isCGPInvariant_of_presents (hr : ¬ 4 ∣ r) (X : ColouredTriple r)
    (hX : X.IsCompatible)
    (D : SurgeryRibbonDiagram r) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (L : SpatialFramedLink) (hP : D.Presents X g L) (hC : D.IsComputable X g)
    (Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ) (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) :
    ∃ y : ℂ, D.IsKirbyColouredValue g Ω y ∧
      X.IsCGPInvariant (y / (deltaPlus r ^ L.sigmaPos * deltaMinus r ^ L.sigmaNeg)) := by
  classical
  have key : ∀ c ∈ Fintype.piFinset fun i => (Ω i).support,
      ∃ x, IsProjectiveRenormalizedValue r (D.colour c) x := by
    intro c hc
    refine exists_isProjectiveRenormalizedValue _ ?_
    obtain ⟨num, T, τ, ψ, σ, hdep, -, -, hcar, -⟩ := hP
    rcases hC.2 with ⟨hne, -⟩ | ⟨-, e, he⟩
    · let i : Fin D.numSurgery := ⟨0, Nat.pos_of_ne_zero hne⟩
      exact hdep.hasEdgeColouredIn_colour c (k := .inl (num.symm i))
        (by simpa using projective_of_isKirbyColour (hΩ i) (Fintype.mem_piFinset.1 hc i))
    · obtain ⟨eL, eE, eC, hLc, hEc, -⟩ := hcar
      obtain ⟨e', he'⟩ : ∃ e' : T.Strand, T.strandColour e' = X.graph.strandColour e := by
        rcases e with l | l
        · exact ⟨Sum.inl (eL.symm l), by
            simp [EmbeddedRibbonGraph.strandColour, ← hLc]⟩
        · exact ⟨Sum.inr (eE.symm l), by
            simp [EmbeddedRibbonGraph.strandColour, ← hEc]⟩
      exact hdep.hasEdgeColouredIn_colour c (k := .inr e') (by simpa [he'] using he)
  choose value hvalue using key
  refine ⟨∑ c ∈ (Fintype.piFinset fun i => (Ω i).support), (∏ i, Ω i (c i)) *
      (if h : c ∈ Fintype.piFinset fun i => (Ω i).support then value c h else 0),
    ⟨hΩ, _, fun c hc => by rw [dif_pos hc]; exact hvalue c hc, rfl⟩, hX, hr, D, g, L, Ω, _, hP, hC,
    ⟨hΩ, _, fun c hc => by rw [dif_pos hc]; exact hvalue c hc, rfl⟩, rfl⟩

end Canon
