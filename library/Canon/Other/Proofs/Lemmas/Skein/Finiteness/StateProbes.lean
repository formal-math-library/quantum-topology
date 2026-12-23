import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Expansion
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Boxes
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Links
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Pairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Speed
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Value
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Weights

/-!
# The states of a graph model are told apart by probes

A probe is a state drawn on the upper side of the pillow with at most `2N` meridians at each band.
Weighted by the coefficients of `∏ (z - μ k)` it pairs with a state near the graph to the entry of
the probe matrix, times a non-zero scalar, so the rows of the inverse matrix tell the states apart.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

open LineKink (Space)
open Encircling (HoldsInBoxes loopEigen)
open TL (GraphState rowSize)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) {K : Type*} [Field K] {A : Kˣ} {c : ℝ}

open Classical in
/-- Drawn probes and low links, beside which the lower drawings keep their classes, tell the
states apart. -/
theorem hasStateProbes_of_drawings [T2Space M] [Nonempty Γ.Vertex] (hc : Γ.IsNarrow c)
    (hcw : 32 * c ≤ Γ.width)
    (hA : Injective (Polynomial.aeval (R := ℤ) (A : K)))
    {Q : Set M} (hQ : IsCompact Q) (hQd : Disjoint Q Γ.spine)
    (l : ∀ N, GraphState Γ.endPoint Γ.portOrder N → (Γ.Edge → ℕ) → FramedLink I Γ.regionOpens)
    (hlQ : ∀ N s m, (∀ e, m e ≤ 2 * N) → (pieceLink (l N s m)).image ⊆ Q)
    (hlvar : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h → ∃ C : ℕ, ∀ N s m, (∀ e, m e ≤ 2 * N) →
      (pieceLink (l N s m)).variation h ≤ C * (N + 1))
    (hlow : ∀ N, ∀ W : Set M, IsOpen W → Γ.spine ⊆ W →
      ∃ b : GraphState Γ.endPoint Γ.portOrder N → FramedLink I Γ.regionOpens,
        ∃ hd : ∀ s m, (∀ e, m e ≤ 2 * N) → ∀ t, Disjoint (l N s m).image (b t).image,
          (∀ t, (pieceLink (b t)).image ⊆ W) ∧
          ∀ s t m (hm : ∀ e, m e ≤ 2 * N), ∃ F : FramedLink I Γ.regionOpens,
            (pieceLink F).support = Γ.diagramSupport c (-1) 1 (Γ.stateDiagram t) ∪
                Γ.diagramSupport c 1 1 (Γ.stateDiagram s) ∪ Γ.meridianSupport c m ∧
              SkeinModule.mk (o.restrict Γ.regionOpens) K A
                  ((l N s m).union (b t) (hd s m hm t)) =
                SkeinModule.mk (o.restrict Γ.regionOpens) K A F) :
    Γ.HasStateProbes A := by
  set δ : K := -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2) with hδdef
  have hδ' : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 := by rw [hδdef]; ring
  have hδ : Injective (Polynomial.aeval (R := ℤ) δ) :=
    hδ' ▸ TL.injective_aeval_loopValue_of_transcendental hA
  set P : ℕ → Set (FramedLink I Γ.regionOpens) := fun N =>
    {L | ∃ s m, (∀ e, m e ≤ 2 * N) ∧ L = l N s m} with hP
  refine ⟨Q, P, hQ, hQd, ?_, fun h hh => ?_⟩
  swap
  · obtain ⟨C, hC⟩ := hlvar h hh
    exact ⟨C, fun N L ⟨s, m, hm, e⟩ => e ▸ hC N s m hm⟩
  refine hasProbes_of_pairing o (S := fun N => GraphState Γ.endPoint Γ.portOrder N)
    (fun N => ?_) (fun N L ⟨s, m, hm, e⟩ => e ▸ hlQ N s m hm) fun N W hW hGW => ?_
  · rw [stateNumber, ← Int.natCast_inj.1 ((TL.card_graphState Γ.endPoint Γ.portOrder N).trans
      (TL.stateCount_eq Γ.endPoint N))]
  obtain ⟨b, hd, hbW, hF⟩ := hlow N W hW hGW
  set q : K[X] := ∏ k ∈ Finset.Icc 1 (2 * N), (X - C (loopEigen A k)) with hq
  have hdeg : q.natDegree = 2 * N := by
    rw [hq, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp
  have hq0 : q.eval δ ≠ 0 := by
    simp only [hq, eval_prod, eval_sub, eval_X, eval_C, loopEigen, hδ']
    exact TL.prod_loopValue_sub_ne_zero hA (2 * N)
  refine ⟨b, fun L ⟨s, m, hm, e⟩ t => e ▸ hd s m hm t,
    q.eval δ ^ Fintype.card Γ.Edge • TL.probeMatrix Γ.endPoint Γ.portOrder N δ, hbW, ?_,
    fun s => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hq0)) (TL.det_probeMatrix_ne_zero hδ)
  let f := Fintype.equivFin (Γ.Edge → Fin (q.natDegree + 1))
  have hm : ∀ (j : Γ.Edge → Fin (q.natDegree + 1)) e, (j e : ℕ) ≤ 2 * N := fun j e =>
    hdeg ▸ Nat.lt_succ_iff.1 (j e).2
  refine ⟨_, fun i => l N s (fun e => (f.symm i e : ℕ)), fun i => ⟨s, _, hm _, rfl⟩,
    fun i => ∏ e, q.coeff (f.symm i e), fun t => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul,
    f.symm.sum_comp fun j : Γ.Edge → Fin (q.natDegree + 1) => (∏ e, q.coeff (j e)) •
      SkeinModule.mk (o.restrict Γ.regionOpens) K A
        ((l N s fun e => (j e : ℕ)).union (b t) (hd s _ (hm j) t))]
  choose F hFs hFmk using fun j : Γ.Edge → Fin (q.natDegree + 1) => hF s t _ (hm j)
  simp only [hFmk]
  -- the boxes, in the thickening
  choose φ hφ hval using fun e => Γ.exists_rowChart_lift hc.pos hcw (rowSize s t e) e
  set a : Γ.Edge → ℕ := Γ.stateColours t
  set a' : Γ.Edge → ℕ := Γ.stateColours s
  have hbox : ∀ j, HoldsInBoxes (fun e => Γ.rowChart c (rowSize s t e) e)
      (Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s))
      (fun e => Encircling.loopedRow (rowPos (a e) (a' e)) (bandLevels (j e : ℕ)))
      (pieceLink (F j)) := fun j =>
    Γ.holdsInBoxes_fullDrawing hc hcw (Γ.stateDiagram t) (Γ.stateDiagram s) _ (hFs j)
  have hCU : Bundle.TotalSpace.proj '' Γ.outerSupport c (Γ.stateDiagram t) (Γ.stateDiagram s) ⊆
      (Γ.regionOpens : Set M) :=
    (image_mono ((hbox 0).2.symm ▸ subset_union_left)).trans (image_pieceLink_subset (F 0))
  have hiff := fun Q' L => holdsInBoxes_pieceLink_iff (φ := fun e => Γ.rowChart c (rowSize s t e) e)
    (φ' := φ) (fun e => (hφ e).2.1) hval hCU (Q := Q') L
  have hsmall : ∀ e (i : Fin (rowSize s t e)), |rowPos (a e) (a' e) i| < 1 / 16 := fun e i =>
    (abs_rowPos_lt i).trans (rowBound_mem _).2
  refine Encircling.exists_sum_eq_probeMatrix s t hφ
    (fun e e' h => Set.disjoint_left.2 ?_) q (τ := fun _ => bandLevels)
    (fun e j _ => bandLevels_spec j) (fun j => (hiff _ _).1 (hbox j))
    (fun e => Encircling.exists_reduces_of_dvd _ _ (rowPos_strictMono _ _) (hsmall e) q ?_)
    (fun h0 e ι _ coef T hT => Γ.sum_reduces_eq_gramMatrix_inv hA h0 _ _ (rowPos_strictMono _ _)
      (hsmall e) q ι coef T hT)
    fun T L' hL' => mk_eq_pow_smul_empty_of_splitTangles hc hcw s t T L' ((hiff _ _).2 hL')
  · rintro _ ⟨p, -, rfl⟩ ⟨p', -, hp'⟩
    exact (Γ.pairwise_disjoint_rowChart hc.pos hcw (rowSize s t) h).le_bot
      ⟨⟨p, (congrFun (hval e) p).symm⟩, p',
        (congrFun (hval e') p').symm.trans (congrArg Subtype.val hp')⟩
  · exact Encircling.rootPoly_dvd A (by
      have := (t.1 e).2; have := (s.1 e).2; omega)

/-- **The states of a connected graph model are told apart by probes**, when the parameter is
transcendental. -/
theorem hasStateProbes [T2Space M] (hΓ : Γ.IsConnectedGraph)
    (hA : Injective (Polynomial.aeval (R := ℤ) (A : K))) :
    Γ.HasStateProbes A := by
  classical
  have := hΓ.1
  obtain ⟨c, hc, hcw⟩ : ∃ c, Γ.IsNarrow c ∧ 32 * c ≤ Γ.width :=
    (Γ.eventually_isNarrow.and (((eventually_le_nhds (show (0 : ℝ) < Γ.width / 32 by
      linarith [Γ.width_pos])).filter_mono nhdsWithin_le_nhds).mono fun c h => by linarith)).exists
  choose l hl hlvar using fun N (s : GraphState Γ.endPoint Γ.portOrder N) m =>
    Γ.exists_probeLink hc hcw m (Γ.stateDiagram s)
  have hbody : ∀ N s m, (pieceLink (l N s m)).image ⊆ Γ.probeBody c := fun N s m => by
    rw [FramedLink.image, hl]
    exact Γ.proj_probeSupport hc hcw m _
  refine Γ.hasStateProbes_of_drawings hc hcw hA (Γ.isCompact_probeBody c)
    (Γ.disjoint_probeBody_spine hc.pos) l (fun N s m _ => hbody N s m) (fun h hh => ?_)
    fun N W hW hsW => ?_
  · obtain ⟨B, hB0, hB⟩ := Γ.exists_speed_bound hc hh
    refine ⟨4 * Fintype.card Γ.Edge * ⌈B⌉₊, fun N s m hm => ?_⟩
    refine (hlvar N s m h B hB0 fun τ hτ => ⟨fun x => (hB τ hτ).1 _ x,
      fun x => (hB τ hτ).2.1 _ _ x, fun x => (hB τ hτ).2.2 m x⟩).trans ?_
    have hle : Fintype.card (Γ.StrandEnd (Γ.stateColours s)) + ∑ e, m e ≤
        4 * Fintype.card Γ.Edge * N := by
      have h₁ : ∀ e, Γ.stateColours s e ≤ N := fun e => Nat.lt_succ_iff.1 (s.1 e).2
      have h₂ := Finset.sum_le_card_nsmul Finset.univ m (2 * N) fun e _ => hm e
      have h₃ := Finset.sum_le_card_nsmul Finset.univ
        (fun x : Γ.Edge × Bool => Fintype.card (Fin (Γ.stateColours s x.1))) N fun x _ => by
          simpa using h₁ x.1
      rw [Fintype.card_sigma]
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at h₂ h₃ ⊢
      calc _ ≤ Fintype.card Γ.Edge * 2 * N + Fintype.card Γ.Edge * (2 * N) := add_le_add h₃ h₂
        _ = _ := by ring
    calc _ ≤ ((4 * Fintype.card Γ.Edge * N : ℕ) : ℝ) * (⌈B⌉₊ : ℕ) :=
          mul_le_mul (by exact_mod_cast hle) (Nat.le_ceil B) hB0 (Nat.cast_nonneg _)
      _ ≤ _ := by
          push_cast
          nlinarith [show (0 : ℝ) ≤ 4 * Fintype.card Γ.Edge * ⌈B⌉₊ by positivity]
  choose b hbW hbd hbF using fun t : GraphState Γ.endPoint Γ.portOrder N =>
    Γ.exists_lowLink hc hcw hW hsW (Γ.stateDiagram t)
  have hd : ∀ s m t, Disjoint (l N s m).image (b t).image := fun s m t =>
    Set.disjoint_left.2 fun x hx hx' => (hbd t).le_bot
      ⟨by rw [pieceLink, FramedLink.image_map]; exact mem_image_of_mem _ hx',
        hbody N s m (by rw [pieceLink, FramedLink.image_map]; exact mem_image_of_mem _ hx)⟩
  refine ⟨b, fun s m _ t => hd s m t, hbW, fun s t m _ => ?_⟩
  obtain ⟨F, hF, hiso⟩ := hbF t m (Γ.stateDiagram s) _ (hl N s m) (hd s m t)
  exact ⟨F, hF, SkeinModule.mk_eq_mk_of_isIsotopic hiso⟩

end Canon.Skein.GraphModel

end
