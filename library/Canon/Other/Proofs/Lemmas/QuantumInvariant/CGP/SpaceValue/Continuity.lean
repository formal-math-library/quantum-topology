import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SubstitutionContinuity

/-!
# The value of a graph is continuous in the colours of added loops

A graph in space with loops coloured by a continuous family of modules has continuous value when
the graph has a projective strand, or when some loop has a colour on which the trace is continuous,
as a module `V_α` with non-integral `α`.

## Main results

* `Canon.SpaceRibbonGraph.continuousAt_value_withLoops_of_projective`
* `Canon.SpaceRibbonGraph.continuousAt_value_withLoops`
-/

noncomputable section

open CategoryTheory MonoidalCategory Filter Function
open scoped Topology Manifold ContDiff

namespace Canon

open SlicedTangle

namespace SpaceRibbonGraph

open UnrolledWeightModule Skein

variable {r : ℕ} [r.AtLeastTwo] {A : Type*} [TopologicalSpace A] {a₀ : A}
  (G : SpaceRibbonGraph r) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))

/-- A continuous colour can be cut at: it is projective near the parameter and the trace is
continuous on its endomorphisms. -/
abbrev Cuttable {ι : Type} (X : A → UnrolledWeightModule r)
    (b : ∀ a, Module.Basis ι ℂ (X a).obj) (a₀ : A) : Prop :=
  (∀ᶠ a in 𝓝 a₀, Projective (X a)) ∧ open scoped Classical in
    ∀ T : ∀ a, X a ⟶ X a, IsContinuousMorphism a₀ b b T →
      ContinuousAt (fun a => if h : Projective (X a) then projectiveTrace r _ h (T a) else 0) a₀

/-- Loops of continuous colours give a continuous value, if the graph has a projective strand or
some loop can be cut. -/
theorem continuousAt_value_withLoops_of_cut (hd : Disjoint L.image G.1.image)
    (c : A → Fin L.numComponents → UnrolledWeightModule r) {ι : Fin L.numComponents → Type}
    [∀ i, Fintype (ι i)] (b : ∀ a i, Module.Basis (ι i) ℂ (c a i).obj)
    (hb : ∀ i, IsContinuousColour a₀ (c · i) (b · i))
    (h : G.HasProjectiveStrand ∨ ∃ i, Cuttable (c · i) (b · i) a₀) :
    ContinuousAt (fun a => (G.withLoops L (c a) hd).value) a₀ := by
  classical
  -- placeholders too large to be a colour of the graph or of a loop
  obtain ⟨N, hG, hι⟩ : ∃ N, (∀ e, Module.finrank ℂ (G.1.strandColour e).obj ≤ N) ∧
      ∀ i, Fintype.card (ι i) ≤ N :=
    ⟨(∑ e, Module.finrank ℂ (G.1.strandColour e).obj) + ∑ i, Fintype.card (ι i),
      fun e => (Finset.single_le_sum (f := fun e => Module.finrank ℂ (G.1.strandColour e).obj)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (Nat.le_add_right _ _),
      fun i => (Finset.single_le_sum (f := fun i => Fintype.card (ι i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  have hinf : {V : UnrolledWeightModule r | N < Module.finrank ℂ V.obj}.Infinite := fun hfin => by
    obtain ⟨M, hM⟩ := (hfin.image fun V : UnrolledWeightModule r =>
      Module.finrank ℂ V.obj).bddAbove
    obtain ⟨V, hV⟩ := exists_lt_finrank (r := r) (max M N)
    exact (lt_of_le_of_lt (le_max_left _ _) hV).not_ge
      (hM ⟨V, lt_of_le_of_lt (le_max_right _ _) hV, rfl⟩)
  let c₀ : Fin L.numComponents → UnrolledWeightModule r := fun i => hinf.natEmbedding _ i
  have hc₀ : Function.Injective c₀ := fun i j h =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  have hN : ∀ i, N < Module.finrank ℂ (c₀ i).obj := fun i => (hinf.natEmbedding _ i).2
  have hc₀G : ∀ i e, c₀ i ≠ G.1.strandColour e := fun i e h => (hG e).not_gt (h ▸ hN i)
  have hc₀c : ∀ a i, c a i ≠ c₀ i := fun a i h =>
    (hι i).not_gt ((Module.finrank_eq_card_basis (b a i)).symm ▸ h.symm ▸ hN i)
  let σ : A → UnrolledWeightModule r → UnrolledWeightModule r := fun a => extend c₀ (c a) id
  -- bases of all substituted colours
  have hB : ∀ V, ∃ (κ : Type) (_ : Fintype κ) (β : ∀ a, Module.Basis κ ℂ (σ a V).obj),
      IsContinuousColour a₀ (σ · V) β ∧
      (((∀ a, σ a V = V) ∧ ∀ a a', (⟨σ a V, β a⟩ :
          Σ' X : UnrolledWeightModule r, Module.Basis κ ℂ X.obj) = ⟨σ a' V, β a'⟩) ∨
        ∀ a, σ a V ≠ V) ∧
      ((Projective V ∧ ∀ a, σ a V = V) ∨ (∃ i, V = c₀ i ∧ Cuttable (c · i) (b · i) a₀) →
        Cuttable (σ · V) β a₀) := by
    intro V
    by_cases hV : ∃ i, c₀ i = V
    · obtain ⟨i, rfl⟩ := hV
      have e : (fun a => σ a (c₀ i)) = (c · i) := funext fun a => hc₀.extend_apply _ _ i
      suffices key : ∀ X : A → UnrolledWeightModule r, X = (c · i) →
          ∃ (κ : Type) (_ : Fintype κ) (β : ∀ a, Module.Basis κ ℂ (X a).obj),
            IsContinuousColour a₀ X β ∧
            (((∀ a, X a = c₀ i) ∧ ∀ a a', (⟨X a, β a⟩ :
                Σ' X : UnrolledWeightModule r, Module.Basis κ ℂ X.obj) = ⟨X a', β a'⟩) ∨
              ∀ a, X a ≠ c₀ i) ∧
            ((Projective (c₀ i) ∧ ∀ a, X a = c₀ i) ∨
                (∃ j, c₀ i = c₀ j ∧ Cuttable (c · j) (b · j) a₀) → Cuttable X β a₀) from
        key _ e
      rintro _ rfl
      refine ⟨ι i, inferInstance, (b · i), hb i, .inr fun a => hc₀c a i, ?_⟩
      rintro (⟨-, h⟩ | ⟨j, hj, h⟩)
      · exact absurd (h a₀) (hc₀c a₀ i)
      · obtain rfl := hc₀ hj
        exact h
    · have e : (fun a => σ a V) = fun _ => V := funext fun a => extend_apply' _ _ _ hV
      suffices key : ∀ X : A → UnrolledWeightModule r, (X = fun _ => V) →
          ∃ (κ : Type) (_ : Fintype κ) (β : ∀ a, Module.Basis κ ℂ (X a).obj),
            IsContinuousColour a₀ X β ∧
            (((∀ a, X a = V) ∧ ∀ a a', (⟨X a, β a⟩ :
                Σ' X : UnrolledWeightModule r, Module.Basis κ ℂ X.obj) = ⟨X a', β a'⟩) ∨
              ∀ a, X a ≠ V) ∧
            ((Projective V ∧ ∀ a, X a = V) ∨ (∃ j, V = c₀ j ∧ Cuttable (c · j) (b · j) a₀) →
              Cuttable X β a₀) from key _ e
      rintro _ rfl
      obtain ⟨κ, _, β, hβ⟩ := exists_isContinuousColour_const a₀ V
      refine ⟨κ, inferInstance, fun _ => β, hβ, .inl ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
      rintro (⟨hP, -⟩ | ⟨j, hj, -⟩)
      · exact ⟨.of_forall fun _ => hP, fun T => continuousAt_projectiveTrace_const β⟩
      · exact absurd ⟨j, hj.symm⟩ hV
  choose κ _ β hβ hfix hcut using hB
  -- one drawing
  obtain ⟨G', d, hiso, hdraw⟩ := RibbonLevel.exists_isIsotopic_isDrawing (G.withLoops L c₀ hd)
  -- a strand at which it is cut
  obtain ⟨V, ⟨e, he⟩, hV⟩ : ∃ V, V ∈ Set.range (G.withLoops L c₀ hd).1.strandColour ∧
      ((Projective V ∧ ∀ a, σ a V = V) ∨ ∃ i, V = c₀ i ∧ Cuttable (c · i) (b · i) a₀) := by
    rcases h with ⟨e, he⟩ | ⟨i, hi⟩
    · refine ⟨_, ?_, .inl ⟨he, fun a => G.extend_strandColour hc₀G (c a) e⟩⟩
      rcases e with j | j
      · exact ⟨.inl (Fin.natAdd L.numComponents j), Fin.append_right c₀ G.1.loopColour j⟩
      · refine ⟨.inr (finSumFinEquiv (.inr j)), ?_⟩
        show Sum.elim _ G.1.edgeColour (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
        rw [Equiv.symm_apply_apply]
        rfl
    · exact ⟨_, ⟨.inl (Fin.castAdd G.1.numLoops i), Fin.append_left c₀ G.1.loopColour i⟩,
        .inr ⟨i, rfl, hi⟩⟩
  obtain ⟨e', he'⟩ := (hiso.exists_strandColour_eq_iff V).1 ⟨e, he⟩
  obtain ⟨x, hx, end', hend, hendV⟩ := RibbonLevel.exists_end_of_isDrawing hdraw e'
  have hedge : HasEdgeColouredIn d (· = V) := ⟨x, hx, end', hend, hendV.trans he'⟩
  refine continuousAt_projectiveValue σ (fun a => substituteBox (σ a)) hβ
    (fun box => isContinuousMorphism_substituteBox hfix box) hedge (hcut V hV).1 (hcut V hV).2 ?_
  filter_upwards [(hcut V hV).1] with a ha
  obtain ⟨G'', hiso', hdraw'⟩ := G.exists_isDrawing_substitute hc₀ hc₀G hd hiso hdraw (c a)
  obtain ⟨y, hy⟩ := exists_isProjectiveRenormalizedValue
    (d.mapColours (σ a) (substituteBox (σ a))) ⟨x.mapColours (σ a) (substituteBox (σ a)),
      List.mem_map_of_mem hx, Prod.map (σ a) _root_.id end', by
        rw [Slice.src_mapColours, Slice.tgt_mapColours, ← List.map_append]
        exact List.mem_map_of_mem hend, by
        show Projective (σ a end'.1)
        rw [hendV, he']; exact ha⟩
  have hval : (G.withLoops L (c a) hd).HasValue y := ⟨G'', _, hiso', hdraw', hy⟩
  rw [hval.value_eq]
  exact hy

/-- **Continuity in the colours beside a projective strand.** -/
theorem continuousAt_value_withLoops_of_projective (hG : G.HasProjectiveStrand)
    (hd : Disjoint L.image G.1.image) (c : A → Fin L.numComponents → UnrolledWeightModule r)
    {ι : Fin L.numComponents → Type} [∀ i, Fintype (ι i)]
    (b : ∀ a i, Module.Basis (ι i) ℂ (c a i).obj)
    (h : ∀ i, IsContinuousColour a₀ (c · i) (b · i)) :
    ContinuousAt (fun a => (G.withLoops L (c a) hd).value) a₀ :=
  G.continuousAt_value_withLoops_of_cut L hd c b h (.inl hG)

/-- **Continuity in the parameters of loops coloured by the modules `V_α`**: it holds where the
graph has a projective strand or one of the parameters is not integral. -/
theorem continuousAt_value_withLoops (hd : Disjoint L.image G.1.image)
    (a₀ : Fin L.numComponents → ℂ)
    (h : G.HasProjectiveStrand ∨ ∃ i, ∀ m : ℤ, a₀ i ≠ m) :
    ContinuousAt (fun a : Fin L.numComponents → ℂ =>
      (G.withLoops L (fun i => highestWeightModule r (a i)) hd).value) a₀ := by
  have hco : ∀ i, ContinuousAt (fun a : Fin L.numComponents → ℂ => a i) a₀ := fun i =>
    (continuous_apply i).continuousAt
  refine G.continuousAt_value_withLoops_of_cut L hd _
    (fun _ _ => (Pi.basisFun ℂ (Fin r) : Module.Basis (Fin r) ℂ (Fin r → ℂ)))
    (fun i => isContinuousColour_highestWeightModule (hco i)) (h.imp id ?_)
  rintro ⟨i, hi⟩
  refine ⟨i, ?_, fun T => continuousAt_projectiveTrace_highestWeightModule (hco i) hi⟩
  have ho : IsOpen {z : ℂ | ∀ m : ℤ, z ≠ m} := by
    simpa [Set.compl_ofPred, Set.range, eq_comm] using Complex.isClosed_range_intCast.isOpen_compl
  exact ((hco i).eventually (ho.mem_nhds hi)).mono fun a ha => projective_highestWeightModule ha

end SpaceRibbonGraph

end Canon

end
