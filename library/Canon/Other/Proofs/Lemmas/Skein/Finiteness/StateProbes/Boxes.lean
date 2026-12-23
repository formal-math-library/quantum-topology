import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrix
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Chart
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Bands

/-!
# The boxes of the bands in a full drawing

Two diagrams on the two sides of the pillow together with meridians hold, in the boxes of the
bands, rows of straight strands with loops; outside the boxes they are the two diagrams, whatever
the meridians. Boxes may be read in the manifold or in the open thickening.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

open LineKink (Space framed)
open Encircling (HoldsInBoxes inBox meridianAt loopedRow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- A link of an open piece holds sets in boxes of the piece exactly when, as a link of the
manifold, it holds them in these boxes seen in the manifold. -/
theorem holdsInBoxes_pieceLink_iff {ι : Type*} {U : TopologicalSpace.Opens M}
    {φ : ι → Space → M} {φ' : ι → Space → U} (hsm : ∀ e, ContMDiff (𝓡 3) I ∞ (φ' e))
    (hval : ∀ e, Subtype.val ∘ φ' e = φ e) {C : Set (TangentBundle I M)}
    (hC : TotalSpace.proj '' C ⊆ U) {Q : ι → Set (Space × Space)} (L : FramedLink I U) :
    HoldsInBoxes φ C Q (pieceLink L) ↔
      HoldsInBoxes φ' (tangentMap I I (Subtype.val : U → M) ⁻¹' C) Q L := by
  set v := tangentMap I I (Subtype.val : U → M)
  have hinj : Injective v :=
    injective_tangentMap Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U)
  have hproj : ∀ z, (v z).proj = (z.proj : M) := fun _ => rfl
  have hfr : ∀ e (S : Set (Space × Space)), framed I (φ e) '' S = v '' (framed I (φ' e) '' S) := by
    intro e S
    rw [image_image]
    refine image_congr fun q _ => ?_
    rw [framed, framed, ← hval e, tangentMap_comp_at _
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((hsm e).mdifferentiableAt (by simp))]
  have hCv : C ⊆ range v := fun z hz => by
    obtain ⟨y, hy⟩ : ∃ y : U, (y : M) = z.proj := ⟨⟨_, hC (mem_image_of_mem _ hz)⟩, rfl⟩
    have : FiniteDimensional ℝ (TangentSpace I y) := inferInstanceAs (FiniteDimensional ℝ E)
    have : FiniteDimensional ℝ (TangentSpace I (y : M)) := inferInstanceAs (FiniteDimensional ℝ E)
    obtain ⟨x, hx⟩ := (LinearMap.surjective_of_injective
      (f := (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
      (injective_mfderiv_opens_val_of_isManifold U y)) z.2
    exact ⟨⟨y, x⟩, TotalSpace.ext hy (heq_of_eq hx)⟩
  have hdisj : ∀ e, Disjoint (TotalSpace.proj '' C) (φ e '' modelBox) ↔
      Disjoint (TotalSpace.proj '' (v ⁻¹' C)) (φ' e '' modelBox) := fun e => by
    constructor <;> intro h <;> rw [Set.disjoint_left] at h ⊢
    · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, hpz⟩
      exact h ⟨v z, hz, hproj z⟩ ⟨p, hp, (congrFun (hval e) p).symm.trans (congrArg _ hpz)⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, hpz⟩
      obtain ⟨x, rfl⟩ := hCv hz
      exact h ⟨x, hz, rfl⟩ ⟨p, hp, Subtype.ext ((congrFun (hval e) p).trans hpz)⟩
  have hs : (pieceLink L).support = v '' L.support := FramedLink.support_map _ _ _ _
  refine and_congr (forall_congr' hdisj) ?_
  simp only [hs, hfr, ← image_iUnion]
  conv_lhs => rw [← image_preimage_eq_of_subset hCv, ← image_union]
  exact hinj.image_injective.eq_iff

namespace GraphModel

variable (Γ : GraphModel o) {a a' : Γ.Edge → ℕ} {c : ℝ}

/-- The colours of a state, as numbers of strands. -/
abbrev stateColours {N : ℕ} (s : TL.GraphState Γ.endPoint Γ.portOrder N) (e : Γ.Edge) : ℕ :=
  s.1 e

/-- The diagram of a state. -/
abbrev stateDiagram {N : ℕ} (s : TL.GraphState Γ.endPoint Γ.portOrder N) :
    Γ.Diagram (Γ.stateColours s) :=
  fun v => (s.2 v).1

/-- The levels of the meridians of a band in its box. -/
def bandLevels (m : ℕ) : Finset ℝ :=
  Finset.univ.image (bandLevel (m := m))

/-- The levels are as many as the meridians and lie well inside the box. -/
theorem bandLevels_spec (m : ℕ) : (bandLevels m).card = m ∧ ∀ u ∈ bandLevels m, |u| < 3 / 4 := by
  have hinj : Injective (bandLevel (m := m)) := fun i j h => by
    simpa [bandLevel, meridianLevel, Fin.val_inj, Nat.cast_add_one_ne_zero] using h
  refine ⟨by rw [bandLevels, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin], fun u hu => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
  have h₁ := (share_mem j).2
  have h₂ : (0 : ℝ) < ((j : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
  rw [bandLevel, meridianLevel, abs_lt]
  constructor <;> linarith

/-- The framed points of two diagrams outside the boxes of the bands. -/
def outerSupport (c : ℝ) (D : Γ.Diagram a) (D' : Γ.Diagram a') : Set (TangentBundle I M) :=
  {z ∈ Γ.diagramSupport c (-1) 1 D ∪ Γ.diagramSupport c 1 1 D' |
    ∀ e, z.proj ∉ Γ.rowChart c (a e + a' e) e '' modelBox}

/-- The boxes of different bands are disjoint. -/
theorem pairwise_disjoint_rowChart (hc : 0 < c) (hcw : 32 * c ≤ Γ.width) (n : Γ.Edge → ℕ) :
    Pairwise fun e e' => Disjoint (range (Γ.rowChart c (n e) e))
      (range (Γ.rowChart c (n e') e')) := fun e e' h =>
  have hsub : openSlab ⊆ closedSlab := fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  (Γ.disjoint_tube e e' h).mono
    ((Γ.range_rowChart_subset hc hcw _ e).trans
      (image_mono hsub))
    ((Γ.range_rowChart_subset hc hcw _ e').trans
      (image_mono hsub))

/-- A link through the framed points of both diagrams and of meridians holds in every box the row
of both diagrams with a loop for each meridian. -/
theorem holdsInBoxes_fullDrawing (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (D : Γ.Diagram a)
    (D' : Γ.Diagram a') (m : Γ.Edge → ℕ) {L : FramedLink I M}
    (hL : L.support = Γ.diagramSupport c (-1) 1 D ∪ Γ.diagramSupport c 1 1 D' ∪
      Γ.meridianSupport c m) :
    HoldsInBoxes (fun e => Γ.rowChart c (a e + a' e) e) (Γ.outerSupport c D D')
      (fun e => loopedRow (rowPos (a e) (a' e)) (bandLevels (m e))) L := by
  refine ⟨fun e => ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hb
    exact hz.2 e hb
  set φ := fun e => Γ.rowChart c (a e + a' e) e
  have hrow : ∀ e, {z ∈ Γ.diagramSupport c (-1) 1 D ∪ Γ.diagramSupport c 1 1 D' |
      z.proj ∈ φ e '' modelBox} =
        framed I (φ e) '' inBox (Encircling.lineSet (rowSet (a e) (a' e))) :=
    fun e => Γ.diagramSupport_inBox hc hcw e D D'
  have hloop : ∀ e : Γ.Edge, (⋃ j : Fin (m e), Γ.meridianPiece c m ⟨e, j⟩ '' Icc 0 1) =
      framed I (φ e) '' inBox (⋃ t ∈ bandLevels (m e), meridianAt t) := fun e => by
    have hin : ∀ t ∈ bandLevels (m e), inBox (meridianAt t) = meridianAt t := fun t ht =>
      Set.sep_eq_self_iff_mem_true.2 fun q hq i => by
        obtain ⟨θ, rfl⟩ := hq
        have h1 := ((bandLevels_spec (m e)).2 t ht)
        have := Real.abs_cos_le_one θ
        have := Real.abs_sin_le_one θ
        fin_cases i <;> simp [abs_mul] <;> linarith
    have h2 : inBox (⋃ t ∈ bandLevels (m e), meridianAt t) =
        ⋃ j : Fin (m e), meridianAt (bandLevel j) := by
      ext q
      simp only [bandLevels, mem_iUnion, inBox, mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨t, ⟨j, rfl⟩, hq⟩, -⟩
        exact ⟨j, hq⟩
      · rintro ⟨j, hq⟩
        have ht : bandLevel j ∈ bandLevels (m e) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact ⟨⟨_, ⟨j, rfl⟩, hq⟩, ((hin _ ht).symm.subset hq).2⟩
    rw [h2, image_iUnion]
    exact iUnion_congr fun j => Γ.meridianPiece_image c _ m ⟨e, j⟩
  rw [hL]
  ext z
  simp only [mem_union, mem_iUnion, GraphModel.outerSupport, GraphModel.meridianSupport]
  constructor
  · rintro (hz | ⟨⟨e, j⟩, hz⟩)
    · by_cases hb : ∀ e, z.proj ∉ φ e '' modelBox
      · exact .inl ⟨hz, hb⟩
      · obtain ⟨e, he⟩ := not_forall_not.1 hb
        obtain ⟨q, hq, rfl⟩ := (hrow e).subset ⟨hz, he⟩
        exact .inr ⟨e, q, ⟨.inl hq.1, hq.2⟩, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (hloop e).subset (mem_iUnion.2 ⟨j, hz⟩)
      exact .inr ⟨e, q, ⟨.inr hq.1, hq.2⟩, rfl⟩
  · rintro (⟨hz, -⟩ | ⟨e, q, ⟨hq | hq, hb⟩, rfl⟩)
    · exact .inl hz
    · exact .inl ((hrow e).symm.subset ⟨q, ⟨hq, hb⟩, rfl⟩).1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 ((hloop e).symm.subset ⟨q, ⟨hq, hb⟩, rfl⟩)
      exact .inr ⟨⟨e, j⟩, hj⟩

end GraphModel

end Canon.Skein

end
