/-
Wajnryb's presentation of the mapping class group of a closed surface: proof.
-/
import Canon.Surface.Wajnryb.Proofs.Completeness
import Canon.Surface.Wajnryb.Proofs.GenusOne
import Canon.Surface.Wajnryb.Proofs.Relations.Realised
import Canon.Surface.Wajnryb.Statements

/-!
# Proof of Wajnryb's presentation

The named curves are realised on the standard surface and carried to every configuration; twists
about one curve are unique, so the words naming a curve give its twist. Genus one is the
presentation of `SL(2, ℤ)` and genus two rests on the six points of the hyperelliptic quotient.
-/

open FreeGroup (of)
open Set
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Surface

open Wajnryb in
/-- The twists of a configuration in genus three and more present the mapping class group. -/
theorem ClosedOriented.isPresentation_configuration {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    (FreeGroup.lift T).IsPresentation
      (braidRelators (fun i : Fin (2 * g + 1) => c i) ∪ extraRelators g) := by
  obtain ⟨D, E, hE⟩ := exists_homeoModEquiv_model Sg hg hc hN hT
  have hT' : ∀ i : Fin (2 * g + 1), T i = E (D.twist i) := fun i => by
    rw [hE i (by omega), Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  refine isPresentation_of_isComplete Sg hg hc hN hT
    (isRealised_and_relations Sg hg hc hN hT).2 ?_
    (IsComplete.of_mulEquiv (a := D.twist) ?_ E hE)
  · rw [show range T = E.toMonoidHom '' range fun i : Fin (2 * g + 1) => D.twist i from
      (congrArg range (funext hT')).trans (range_comp E.toMonoidHom _)]
    rw [← MonoidHom.map_closure]
    exact (congrArg (Subgroup.map E.toMonoidHom)
      (Canon.StandardSurface.closure_twists_stdCurve_eq_top (g := g) (by omega)
        (T := fun i : Fin (2 * g + 1) => D.twist i) fun i => D.isLeftDehnTwist i (by omega))).trans
      (Subgroup.map_top_of_surjective _ E.surjective)
  · exact (isComplete_model_iff (by omega) D.isLeftDehnTwist).2 (isComplete_outerTwist (by omega))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Wajnryb.** Presentations of the mapping class group of a closed oriented surface of genus
`g ≥ 1` on left-handed Dehn twists.

Route: genus one is the presentation of `SL(2, ℤ)` (`Surface.Wajnryb.isPresentation_genus_one`).
Genus two, cited by Wajnryb from Birman and Hilden, is
`Surface.ClosedOriented.isPresentation_genus_two`, through the six cone points of the hyperelliptic
quotient.  In genus three and more the relations are true on the standard surface and are carried
to every configuration (`Surface.Wajnryb.isRealised_and_relations`), the twists generate
(`Canon.StandardSurface.closure_twists_stdCurve_eq_top`), and the relators are complete
(`Surface.Wajnryb.isComplete_outerTwist`).  As in Wajnryb's proof this rests on the simple
connectivity of the complex of cut systems
(`Surface.CutSystem.isSimplyConnectedWith_cells_proved`); departing from it, completeness is by
induction on the genus: the group of the first curve maps injectively to the stabiliser of that
curve by the genus below and point pushes
(`Surface.Wajnryb.TwistMarking.eq_one_of_curveGroup`), and a covering argument replaces the
check of each type of cell on the stabiliser of one cut system. -/
theorem wajnryb_presentation_proved (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    let o := Sg.orientation
    (∀ c : Set S, IsSimpleClosedCurve c → ∃! T : HomeoMod o (∅ : Set S), IsLeftDehnTwist o c T) ∧
    (∀ (c : Set S) (T : HomeoMod o (∅ : Set S))
      (h : homeoGroup o (∅ : Set S)), IsLeftDehnTwist o c T →
        IsLeftDehnTwist o ((h : S ≃ₜ S) '' c)
          (QuotientGroup.mk h * T * (QuotientGroup.mk h)⁻¹)) ∧
    (g = 1 → ∀ (c : Fin 2 → Set S) (T : Fin 2 → HomeoMod o (∅ : Set S)),
      IsCurveChain c → (∀ i, IsLeftDehnTwist o (c i) (T i)) →
        (FreeGroup.lift T).IsPresentation
          {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹, (of 0 * of 1) ^ 6}) ∧
    (2 ≤ g →
      (∃ c : ℕ → Set S, IsCurveChain fun i : Fin (2 * g) => c (i + 1)) ∧
      ∀ c : ℕ → Set S, IsCurveChain (fun i : Fin (2 * g) => c (i + 1)) →
        let IsChoice : Set S → Set S → Set S → Prop := fun c₀ d N =>
          IsChainNeighbourhood (c 1) (c 2) (c 3) c₀ d N ∧
            (∀ i, 5 ≤ i → i ≤ 2 * g → Disjoint N (c i)) ∧
            Nonempty ((N ∩ c 4 : Set S) ≃ₜ unitInterval) ∧ CrossOnce (c 3) (N ∩ c 4) ∧
            CrossOnce c₀ (c 4) ∧ CrossOnce d (c 4)
        (∃ c₀ d N, IsChoice c₀ d N) ∧
        ∀ (d N : Set S) (T : Fin (2 * g + 1) → HomeoMod o (∅ : Set S)),
        IsChoice (c 0) d N →
        (∀ i : Fin (2 * g + 1), IsLeftDehnTwist o (c i) (T i)) →
        let cg : Fin (2 * g + 1) → Set S := fun i => c i
        let x : ℕ → FreeGroup (Fin (2 * g + 1)) := fun i => of (Fin.ofNat _ i)
        let φ := FreeGroup.lift T
        let B := braidRelators cg
        ((∀ i, i ≠ 0 → i ≠ 4 → i ≤ 2 * g → Disjoint (c 0) (c i)) ∧ CrossOnce (c 0) (c 4)) ∧
        (∀ (a : Set S) (u : FreeGroup (Fin (2 * g + 1)))
          (Ta : HomeoMod o (∅ : Set S)),
          IsNamedConjugate o cg φ a u → IsLeftDehnTwist o a Ta →
            φ u = Ta) ∧
        (g = 2 → IsCurveChain ![c 1, c 2, c 3, c 4, c 0] ∧
          let h := x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1
          φ.IsPresentation (B ∪ {(x 1 * x 2 * x 3 * x 4 * x 0) ^ 6, h ^ 2, ⁅h, x 1⁆})) ∧
        (3 ≤ g →
          ∃ (e : Fin 3 → Set S) (P : Set S) (Te : Fin 3 → HomeoMod o (∅ : Set S))
            (last δ : Set S) (z₀ : FreeGroup (Fin (2 * g + 1)))
            (z : Fin 3 → FreeGroup (Fin (2 * g + 1))) (y zδ : FreeGroup (Fin (2 * g + 1))),
            IsNamedConjugate o cg φ d z₀ ∧
            ((∀ k, IsSimpleClosedCurve (e k) ∧ IsLeftDehnTwist o (e k) (Te k) ∧
                IsNamedConjugate o cg φ (e k) (z k)) ∧
              IsLanternPiece P ![c 1, c 3, c 5, e 2] ∧
              (IsPantsCut P (c 0) ∧ IsPantsCut P (e 0) ∧ IsPantsCut P (e 1)) ∧
              φ (x 0) * Te 1 * Te 0 = φ (x 1) * φ (x 3) * φ (x 5) * Te 2) ∧
            (IsCurveChain (Fin.snoc (fun i : Fin (2 * g) => c (i + 1)) last) ∧
              IsNamedConjugate o cg φ last y) ∧
            (IsSimpleClosedCurve δ ∧ IsNamedConjugate o cg φ δ zδ) ∧
            let down := ((List.range' 1 (2 * g)).map x).reverse.prod
            let up := ((List.range' 1 (2 * g)).map x).prod
            let h := y * down * up * y
            (∃ τ : homeoGroup o (∅ : Set S),
              IsHyperellipticHomeomorph o g τ ∧
              (QuotientGroup.mk τ : HomeoMod o (∅ : Set S)) = φ h) ∧
            HomeoMod.FixesCurve (o := o) (φ h) δ ∧
            φ.IsPresentation (B ∪ {(x 1 * x 2 * x 3) ^ 4 * (x 0 * z₀)⁻¹,
              x 0 * z 1 * z 0 * (x 1 * x 3 * x 5 * z 2)⁻¹, ⁅h, zδ⁆}))) := by
  have := Sg.isOfType.compactSpace
  intro o
  refine ⟨fun c hc => Sg.existsUnique_isLeftDehnTwist hc, fun c T h hT => hT.conj h, ?_,
    fun h2 => ⟨Sg.exists_isCurveChain h2, fun c hc => ⟨?_, ?_⟩⟩⟩
  · rintro rfl c T hc hT
    exact Wajnryb.isPresentation_genus_one Sg c T hc hT
  · obtain ⟨c', d, N, hcc, hN⟩ := hc.exists_isChainNeighbourhood Sg h2
    refine ⟨c' 0, d, N, ?_, fun i h5 hi => ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hcc 1 one_ne_zero, hcc 2 (by norm_num), hcc 3 (by norm_num)] using
        hN.toIsChainNeighbourhood
    · simpa only [hcc i (by omega)] using hN.disjoint_later i h5 hi
    · rw [← hcc 4 (by norm_num)]; exact hN.arc
    · simpa only [hcc 3 (by norm_num), hcc 4 (by norm_num)] using hN.crossOnce_arc
    · simpa only [hcc 4 (by norm_num)] using hN.crossOnce_zero
    · simpa only [hcc 4 (by norm_num)] using hN.crossOnce_other
  intro d N T ⟨hN₁, hlater, harc, harc₃, hzero, hoth⟩ hT cg x φ B
  have hN : IsWajnrybNeighbourhood g c d N := ⟨hN₁, hlater, harc, harc₃, hzero, hoth⟩
  refine ⟨⟨fun i h0 h4 hi => hN.disjoint_zero h0 h4 hi, hN.crossOnce_zero⟩,
    fun a u Ta hu hTa => hu.map_eq (fun i => by rw [FreeGroup.lift_apply_of]; exact hT i) hTa,
    ?_, fun h3 => ?_⟩
  · intro hg2
    subst hg2
    exact Sg.isPresentation_genus_two hc hN hT
  obtain ⟨⟨hother, ⟨e, P, Te, he, hP, hcut, hrel⟩, ⟨last, hlast, hname, hfix⟩, hinv⟩, -⟩ :=
    Wajnryb.isRealised_and_relations Sg h3 hc hN hT
  exact ⟨e, P, Te, last, last, _, _, _, _, hother, ⟨he, hP, hcut, hrel⟩, ⟨hlast, hname⟩,
    ⟨by simpa using hlast.isSimpleClosedCurve (Fin.last _), hname⟩, hinv, hfix,
    Sg.isPresentation_configuration h3 hc hN hT⟩

end Surface
