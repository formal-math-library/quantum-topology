import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicShadow

/-!
# Shadows of crossingless diagrams

An admissible layout of a crossingless diagram gives vertically framed pieces with an embedded
shadow. A crossingless diagram needs no levels, so it has flat admissible layouts for all small
radii, which may be prescribed at each port up to a common factor. The piece of a chord depends
only on its two ports, that of a strand only on the speeds at its two ends.
-/

noncomputable section

open Set Filter Function Canon.ChordCalculus
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

namespace BandData

variable {F : Type*} (G : BandData F)

/-- The standard places of the strands with all chords at the same height and given radii. -/
def flatLayout (ρ : Port (Fin G.numEdges) → ℝ) : Layout (Fin G.numEdges) :=
  { G.rankLayout [] with radius := ρ, level := fun _ => 0 }

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F}
  {Λ Λ' : Layout (Fin G.numEdges)}
  {l m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

open BandData

/-- With small radii in given proportions a flat layout of a crossingless diagram is admissible. -/
theorem IsBandGraph.eventually_isAdmissible_flatLayout (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc l) (hcl : IsCrossingless G.sidePos l)
    {ρ : Port (Fin G.numEdges) → ℝ} (hρ : ∀ p ∈ ends l, 0 < ρ p) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), G.IsAdmissible (G.flatLayout (κ • ρ)) l := by
  have hr := hG.isAdmissible_rankLayout hl
  have hfin : {p | p ∈ ends l}.Finite := List.finite_toSet _
  have hsmall : ∀ C, Tendsto (fun κ : ℝ => κ * C) (𝓝[>] 0) (𝓝 0) := fun C => by
    have hc : Continuous fun κ : ℝ => κ * C := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hle : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | p ∈ ends l}, κ * ρ p ≤ 1 / 50 :=
    (eventually_all_finite hfin).2 fun p _ =>
      (hsmall (ρ p)).eventually (eventually_le_nhds (by norm_num))
  have hsep : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | p ∈ ends l}, ∀ q ∈ {q | q ∈ ends l},
      p.1.1 = q.1.1 → p.1.2 < q.1.2 → 4 * (κ * ρ p + κ * ρ q) <
        G.width * ((G.rankLayout l).pos q.1 - (G.rankLayout l).pos p.1) := by
    refine (eventually_all_finite hfin).2 fun p hp => (eventually_all_finite hfin).2 fun q hq => ?_
    by_cases h : p.1.1 = q.1.1 ∧ p.1.2 < q.1.2
    · have hsep := hr.separated p hp q hq h.1 h.2
      have hp' := hr.radius_pos p hp
      have hq' := hr.radius_pos q hq
      filter_upwards [(hsmall (4 * (ρ p + ρ q))).eventually (eventually_lt_nhds (lt_trans
        (by linarith) hsep))] with κ hκ _ _
      linarith
    · exact Eventually.of_forall fun κ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  filter_upwards [self_mem_nhdsWithin, hle, hsep] with κ hκ h₁ h₂
  exact ⟨hr.pos_le, fun p hp => mul_pos hκ (hρ p hp), h₁, h₂, fun _ _ => rfl, fun _ _ => rfl,
    hr.base_mem, fun p hp => by
      show (1 : ℝ) / 2 + 0 ∈ Ioo (0 : ℝ) 1
      norm_num,
    one_pos, List.Pairwise.imp_of_mem (R := fun _ _ => True)
      (fun hx hy _ hc => absurd hc (hcl _ hx _ hy)) (List.pairwise_of_forall fun _ _ => trivial)⟩

namespace BandData

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The piece of a chord depends only on its ports. -/
lemma chordPoint_congr (hpos : Λ'.pos = Λ.pos) (hbase : Λ'.base = Λ.base)
    (hlevel : Λ'.level = Λ.level) (hscale : Λ'.scale = Λ.scale) {p : Port (Fin G.numEdges)}
    (hm : mate m p = mate l p) (hp : Λ'.radius p = Λ.radius p)
    (hq : Λ'.radius (mate l p) = Λ.radius (mate l p)) :
    G.chordPoint I Λ' m p = G.chordPoint I Λ l p := by
  funext τ
  simp only [chordPoint, chordHeight, chordCurve, foot, portHeight, hm, hp, hq, hpos, hbase,
    hlevel, hscale]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The piece of a strand depends only on the speeds at its ends. -/
lemma strandPoint_congr (hpos : Λ'.pos = Λ.pos) (hbase : Λ'.base = Λ.base)
    (hscale : Λ'.scale = Λ.scale) {r : Fin G.numEdges × ℕ}
    (hs : ∀ b, G.speed Λ' m (r, b) = G.speed Λ l (r, b)) :
    G.strandPoint I Λ' m r = G.strandPoint I Λ l r := by
  funext τ
  simp only [strandPoint, strandCurve, hs, hpos, hbase, hscale]

namespace IsAdmissible

/-- The pieces of a crossingless layout are vertically framed with an embedded shadow. -/
theorem isShadowFamily (hΛ : G.IsAdmissible Λ l) (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc l) (hcl : IsCrossingless G.sidePos l)
    {A : Set (Port (Fin G.numEdges))} (hA : ∀ p ∈ A, p ∈ ends l)
    (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A) (hAp : ∀ p ∈ A, partner (mate l p) ∈ A)
    {succ : Equiv.Perm (A × Bool)} (hsucc : ∀ x, succ x = G.pieceSucc l A hAp x) :
    IsShadowFamily succ fun x a => G.piece I Λ l A x a.2 where
  toIsPieceFamily := BandModel.isPieceFamily (Λs := fun _ => Λ)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
      fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG hA hAm hAp succ hsucc
  vertical := by
    rintro ⟨p, b⟩ τ -
    exact ⟨Λ.scale, hΛ.scale_pos, by cases b <;> simp [piece, chordPoint, strandPoint] <;> rfl⟩
  shadow_injective _ _ _ hσ _ hτ h := hΛ.piece_fst_injective hl hG hA hAm hAp hcl hσ hτ h

end IsAdmissible

end BandData

end Canon.Skein.BandModel

end
