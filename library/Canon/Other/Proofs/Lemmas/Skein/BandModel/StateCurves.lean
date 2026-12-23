import Canon.Other.Proofs.Lemmas.Skein.BandModel.ConnectedLoop
import Canon.Other.Proofs.Lemmas.Skein.FlatLift

/-!
# The curves of a crossingless diagram

In a layout of a crossingless diagram, every connected part lies over one simple closed curve of
the surface, whose flat lift has the skein of the part for all coefficients, and parts without
common ends lie over disjoint curves. These curves do not refer to coefficients.

## Main definitions

* `Canon.Skein.BandModel.BandData.shadow`

## Main results

* `Canon.Skein.BandModel.exists_range_eq_shadow`
* `Canon.Skein.BandModel.diagramSkein_eq_of_range_eq_shadow`
* `Canon.Skein.BandModel.disjoint_shadow`
-/

noncomputable section

open Set Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {G : BandData F}

variable (I) in
/-- The points of the surface under the framed points of a layout. -/
def BandData.shadow (G : BandData F) (Λ : Layout (Fin G.numEdges))
    (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) : Set F :=
  (fun v => v.proj.1) '' G.supportSet I Λ l

variable {Λ : Layout (Fin G.numEdges)}
  {l m m' : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

omit [TopologicalSpace F] [IsManifold I ∞ F] in
/-- An admissible layout of a crossingless diagram is admissible for any of its chords, in any
order. -/
lemma BandData.IsAdmissible.of_subset (h : G.IsAdmissible Λ l)
    (hcl : IsCrossingless G.sidePos l) (hm : ∀ c ∈ m, c ∈ l) : G.IsAdmissible Λ m := by
  have he : ∀ p ∈ ends m, p ∈ ends l := fun p hp => by
    obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
    exact List.mem_flatMap.2 ⟨c, hm c hc, hpc⟩
  exact ⟨fun p hp => h.pos_le p (he p hp), fun p hp => h.radius_pos p (he p hp),
    fun p hp => h.radius_le p (he p hp), fun p hp q hq => h.separated p (he p hp) q (he q hq),
    fun c hc => h.base_eq c (hm c hc), fun c hc => h.level_eq c (hm c hc),
    fun p hp => h.base_mem p (he p hp), fun p hp => h.top_mem p (he p hp), h.scale_pos,
    List.pairwise_of_forall_mem_list fun x hx y hy hc => absurd hc (hcl x (hm x hx) y (hm y hy))⟩

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I F} (hG : IsBandGraph o G)
include hG

/-- A connected crossingless diagram lies over a simple closed curve. -/
theorem exists_range_eq_shadow [T2Space F] (hΛ : G.IsAdmissible Λ m) (hm : IsState G.sideDisc m)
    (hc : IsConnected G.sideDisc m) (hcl : IsCrossingless G.sidePos m) :
    ∃ γ : SimpleClosedCurve I F, γ.range = G.shadow I Λ m := by
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hm hΛ
  have h1 := numComponents_eq_one_of_isConnected hG hΛ hm hL hc
  obtain ⟨c, hc', -⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed
    (hΛ.isVerticallyFramed hL) (injective_projection_of_isCrossingless hG hΛ hm hL hcl)
  refine ⟨c (Fin.cast h1.symm 0), ?_⟩
  rw [BandData.shadow, ← hL]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨_, t, rfl⟩, (hc' _ t).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    obtain rfl : i = Fin.cast h1.symm 0 := by
      ext
      have := i.2
      simp only [Fin.val_cast, Fin.val_zero]
      omega
    exact ⟨t, hc' _ t⟩

/-- A connected crossingless diagram has the skein of the flat lift of the curve under it. -/
theorem diagramSkein_eq_of_range_eq_shadow [T2Space F] (hΛ : G.IsAdmissible Λ m)
    (hm : IsState G.sideDisc m) (hc : IsConnected G.sideDisc m)
    (hcl : IsCrossingless G.sidePos m) {γ : SimpleClosedCurve I F}
    (hγ : γ.range = G.shadow I Λ m) (R : Type*) [CommRing R] (a : Rˣ) :
    diagramSkein o R a G m = SkeinAlgebra.mk o R a γ.flatLift := by
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hm hΛ
  have h1 := numComponents_eq_one_of_isConnected hG hΛ hm hL hc
  obtain ⟨c, hc', hd⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed
    (hΛ.isVerticallyFramed hL) (injective_projection_of_isCrossingless hG hΛ hm hL hcl)
  have hrange : γ.range = (c (Fin.cast h1.symm 0)).range := by
    rw [hγ, BandData.shadow, ← hL]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      obtain rfl : i = Fin.cast h1.symm 0 := by
        ext
        have := i.2
        simp only [Fin.val_cast, Fin.val_zero]
        omega
      exact ⟨t, hc' _ t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨_, t, rfl⟩, (hc' _ t).symm⟩
  rw [diagramSkein_eq o R a hG hm hΛ hL,
    SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R a (hΛ.isVerticallyFramed hL) c hc' hd,
    SkeinAlgebra.mk_eq_of_isIsotopic o R a
      (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hrange),
    List.ofFn_congr h1]
  simp

/-- Parts without common ends of a crossingless diagram lie over disjoint sets of points. -/
theorem disjoint_shadow (hΛ : G.IsAdmissible Λ l) (hl : IsState G.sideDisc l)
    (hcl : IsCrossingless G.sidePos l) (hm : IsState G.sideDisc m) (hml : ∀ c ∈ m, c ∈ l)
    (hm' : IsState G.sideDisc m') (hml' : ∀ c ∈ m', c ∈ l)
    (hd : ∀ p ∈ ends m, p ∉ ends m') : Disjoint (G.shadow I Λ m) (G.shadow I Λ m') := by
  obtain ⟨A, hA, hAm, hAp⟩ := hl.exists_starts
  have key : ∀ {n}, IsState G.sideDisc n → (∀ c ∈ n, c ∈ l) → ∀ v ∈ G.supportSet I Λ n,
      ∃ x : A × Bool, (x.1 : Port (Fin G.numEdges)) ∈ ends n ∧ ∃ τ ∈ Ico (0 : ℝ) 1,
        v = G.piece I Λ l A x τ := by
    intro n hn hnl v hv
    have hne : ∀ p ∈ ends n, p ∈ ends l := fun p hp => by
      obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
      exact List.mem_flatMap.2 ⟨c, hnl c hc, hpc⟩
    have hmate : ∀ p ∈ ends n, mate l p = mate n p := fun p hp => by
      obtain ⟨c, hc, h⟩ := exists_chord hn.nodup hp
      obtain ⟨e₁, e₂⟩ := mate_of_mem hl.nodup (hnl c hc)
      rcases h with rfl | rfl
      exacts [e₁, e₂]
    have hΛn := hΛ.of_subset hcl hnl
    set An : Set (Port (Fin G.numEdges)) := {p | p ∈ A ∧ p ∈ ends n}
    have hAn : ∀ p ∈ An, p ∈ ends n := fun p hp => hp.2
    have hAmn : ∀ p ∈ ends n, p ∈ An ↔ mate n p ∉ An := fun p hp => by
      have := hAm p (hne p hp)
      rw [hmate p hp] at this
      simp only [An, mem_ofPred_eq, hp, (hn.mate_spec hp).1, and_true, this]
    have hApn : ∀ p ∈ An, partner (mate n p) ∈ An := fun p hp =>
      ⟨hmate p hp.2 ▸ hAp p hp.1, hn.partner_mem _ (hn.mate_spec hp.2).1⟩
    have hsame : ∀ (y : An × Bool) τ, G.piece I Λ n An y τ =
        G.piece I Λ l A (⟨y.1, y.1.2.1⟩, y.2) τ := by
      rintro ⟨⟨p, hpA, hp⟩, b⟩ τ
      cases b
      · simp only [piece, Bool.false_eq_true, if_false, chordPoint, hmate p hp]
      · have hq := (hn.mate_spec hp).1
        have hs : ∀ e : Bool, G.speed Λ l ((mate n p).1, e) = G.speed Λ n ((mate n p).1, e) :=
          fun e => by simp only [speed, hmate _ (G.mem_both hn hq e)]
        simp only [piece, if_true, hmate p hp, strandPoint, strandCurve, hs]
    rw [← hΛn.iUnion_piece hn hAn hAmn hApn] at hv
    obtain ⟨y, τ, hτ, rfl⟩ := mem_iUnion.1 hv
    rcases hτ.2.lt_or_eq with h1 | rfl
    · exact ⟨(⟨y.1, y.1.2.1⟩, y.2), y.1.2.2, τ, ⟨hτ.1, h1⟩, hsame y τ⟩
    · refine ⟨(⟨(G.pieceSucc n An hApn y).1, (G.pieceSucc n An hApn y).1.2.1⟩,
        (G.pieceSucc n An hApn y).2), (G.pieceSucc n An hApn y).1.2.2, 0, by simp, ?_⟩
      rw [← hsame]
      have := piece_next (I := I) (Λs := fun _ => Λ) (fun _ => hΛn) hn hG hAn hApn y 0 0
        (by norm_num)
      rwa [add_zero] at this
  rw [Set.disjoint_left]
  rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
  obtain ⟨y, hy, σ, hσ, rfl⟩ := key hm hml v hv
  obtain ⟨z, hz, τ, hτ, rfl⟩ := key hm' hml' w hw
  obtain ⟨rfl, -⟩ := hΛ.piece_fst_injective hl hG hA hAm hAp hcl hσ hτ hwv.symm
  exact hd _ hy hz

end Canon.Skein.BandModel

end
