import Canon.Other.Proofs.StableHomotopy.ThomMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinHomotopy

/-!
# Enlarging the group around the same subgroup is a stable equivalence

If the groups of two data differ but their subgroups correspond, a continuous map of Milnor spaces
compatible with the subgroup gives a homotopy inverse in each level, as maps of Milnor spaces
compatible with translations are homotopic.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval Topology
open Topology.Homotopy

/-- Maps of spectra that are homotopic in each level relative to the base point agree on stable
homotopy. -/
theorem Spectrum.stableHomotopyMap_eq_of_homotopicRel {E F : Spectrum} {φ ψ : E ⟶ F}
    (h : ∀ n, (φ.app n).HomotopicRel (ψ.app n) {E.base n}) (k : ℤ) :
    Spectrum.stableHomotopyMap φ k = Spectrum.stableHomotopyMap ψ k := by
  funext a
  obtain ⟨⟨n, m, hm, f⟩⟩ := a
  obtain ⟨H⟩ := h n
  refine Quot.sound (Spectrum.Step.homotopic hm ?_)
  refine ⟨⟨⟨⟨fun p => H (p.1, f p.2), (map_continuous H).comp
    (continuous_fst.prodMk ((map_continuous f.1).comp continuous_snd))⟩,
    fun y => H.apply_zero (f y), fun y => H.apply_one (f y)⟩, fun r y hy => ?_⟩⟩
  exact H.eq_fst r (f.2 y hy)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem pushVector_of_forall_eq {e : ι ↪ ι} (he : ∀ i, e i = i) {q : ℕ} (w : Ambient ι q) :
    pushVector e w = w := by
  have e1 : (e : ι → ι) = id := funext he
  funext k
  rcases k with a | a
  · simp only [pushVector, Sum.elim_inl, e1]
    exact Function.injective_id.extend_apply _ _ a
  · rfl

namespace ThomDatum

variable (D : ThomDatum ι) {q : ℕ}

/-- Classes moved by a homotopy of Milnor's space that commutes with the subgroup. -/
theorem homotopicRel_of_homotopy (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hh : ∀ g ∈ D.N, ∀ r x, h (r, g • x) = g • h (r, x)) (f₀ f₁ : C(D.ThomSpace q, D.ThomSpace q))
    (h₀ : ∀ p : D.Point q, f₀ (Quotient.mk _ p) =
      Quotient.mk _ ⟨(h (0, p.1.1), p.1.2.1, p.1.2.2), p.2⟩)
    (h₁ : ∀ p : D.Point q, f₁ (Quotient.mk _ p) =
      Quotient.mk _ ⟨(h (1, p.1.1), p.1.2.1, p.1.2.2), p.2⟩) :
    f₀.HomotopicRel f₁ {D.basePoint q} := by
  let move : I × D.ThomSpace q → D.ThomSpace q := fun a =>
    Quotient.map (fun p : D.Point q => (⟨(h (a.1, p.1.1), p.1.2.1, p.1.2.2), p.2⟩ : D.Point q))
      (fun p p' hp => by
        rcases hp with ⟨hp, hp'⟩ | ⟨g, hg, rfl⟩
        · exact Or.inl ⟨hp, hp'⟩
        · exact Or.inr ⟨g, hg, Subtype.ext (Prod.ext (hh g hg a.1 p.1.1).symm rfl)⟩) a.2
  have hc : Continuous move := by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := move) ?_
    refine continuous_quotient_mk'.comp
      (f := fun a : I × D.Point q =>
        (⟨(h (a.1, a.2.1.1), a.2.1.2.1, a.2.1.2.2), a.2.2⟩ : D.Point q))
      (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact (map_continuous h).comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))
    · exact (continuous_snd.comp continuous_subtype_val).comp continuous_snd
  refine ⟨⟨⟨⟨move, hc⟩, fun x => ?_, fun x => ?_⟩, fun r x hx => ?_⟩⟩
  · induction x using Quotient.inductionOn with | _ p => exact (h₀ p).symm
  · induction x using Quotient.inductionOn with | _ p => exact (h₁ p).symm
  · obtain rfl : x = D.basePoint q := hx
    exact Eq.trans (Quotient.sound (Or.inl ⟨rfl, rfl⟩)) (h₀ _).symm

variable {D} {D' : ThomDatum ι} (F : D'.Map D)

/-- A map over the identity of the coordinates whose subgroups correspond, with a map of Milnor
spaces backwards compatible with them, is a stable equivalence. -/
theorem Map.stableEquivalences_spectrumMap_of_retraction (hc : ∀ i, F.coord i = i)
    (hN : ∀ g ∈ D.N, ∃ n ∈ D'.N, F.hom n = g)
    (r : C(UniversalSpace D.K, UniversalSpace D'.K))
    (hr : ∀ n ∈ D'.N, ∀ x, r (F.hom n • x) = n • r x) :
    stableEquivalences F.spectrumMap := by
  have hρ : ∀ n ∈ D'.N, D.ρ (F.hom n) = D'.ρ n := fun n _ => by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    simpa only [hc] using (F.extendsMatrix n).1 i j
  have hframe : ∀ {a} (f : Frame ι a), Frame.complete F.coord f = f := fun f => by
    refine Subtype.ext (funext fun i => ?_)
    have e1 : (F.coord : ι → ι) = id := funext hc
    simp only [Frame.complete, e1, pushVector_of_forall_eq hc]
    exact Function.injective_id.extend_apply _ _ i
  have hvec : ∀ {a} (v : OnePoint (Ambient ι a)), OnePoint.map (pushVector F.coord) v = v :=
    fun v => by
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg _ (pushVector_of_forall_eq hc v)
  let back : ∀ {a}, D.Point a → D'.Point a := fun p => ⟨(r p.1.1, p.1.2.1, p.1.2.2), p.2⟩
  let G : D.madsenTillmann ⟶ D'.madsenTillmann :=
    { app := fun a => ⟨Quotient.map back (fun p p' hp => by
          rcases hp with ⟨hp, hp'⟩ | ⟨g, hg, rfl⟩
          · exact Or.inl ⟨hp, hp'⟩
          · obtain ⟨n, hn, rfl⟩ := hN g hg
            exact Or.inr ⟨n, hn, Subtype.ext (Prod.ext (hr n hn p.1.1).symm
              (Prod.ext (congrArg (· • p.1.2.1) (hρ n hn).symm) rfl))⟩),
        (Continuous.subtype_mk (((map_continuous r).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val)) _).quotient_map' _⟩
      map_base := fun _ => Quotient.sound (Or.inl ⟨rfl, rfl⟩)
      comm := fun a t x => by
        induction x using Quotient.inductionOn with
        | _ p => rfl }
  obtain ⟨h, h0, h1, hh⟩ := UniversalSpace.exists_equivariant_homotopy
    ((⟨UniversalSpace.map F.hom, UniversalSpace.continuous_map F.continuous_hom⟩ :
      C(UniversalSpace D'.K, UniversalSpace D.K)).comp r) (D.N : Set D.K) fun g hg x => by
    obtain ⟨n, hn, rfl⟩ := hN g hg
    exact (congrArg (UniversalSpace.map F.hom) (hr n hn x)).trans
      (UniversalSpace.map_smul F.hom n _)
  obtain ⟨h', h0', h1', hh'⟩ := UniversalSpace.exists_equivariant_homotopy
    (r.comp ⟨UniversalSpace.map F.hom, UniversalSpace.continuous_map F.continuous_hom⟩)
    (D'.N : Set D'.K) fun n hn x =>
      (congrArg r (UniversalSpace.map_smul F.hom n x)).trans (hr n hn _)
  have e : ∀ k, Spectrum.stableHomotopyMap (G ≫ F.spectrumMap) k = id := fun k => by
    rw [← Spectrum.stableHomotopyMap_id]
    refine (Spectrum.stableHomotopyMap_eq_of_homotopicRel (fun a => ?_) k).symm
    exact D.homotopicRel_of_homotopy h hh (ContinuousMap.id _) _
      (fun p => congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h0 p.1.1).symm rfl)))
      (fun p => congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h1 p.1.1).symm
        (Prod.ext (hframe p.1.2.1) (hvec p.1.2.2)))))
  have e' : ∀ k, Spectrum.stableHomotopyMap (F.spectrumMap ≫ G) k = id := fun k => by
    rw [← Spectrum.stableHomotopyMap_id]
    refine (Spectrum.stableHomotopyMap_eq_of_homotopicRel (fun a => ?_) k).symm
    exact D'.homotopicRel_of_homotopy h' hh' (ContinuousMap.id _) _
      (fun p => congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h0' p.1.1).symm rfl)))
      (fun p => congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h1' p.1.1).symm
        (Prod.ext (hframe p.1.2.1) (hvec p.1.2.2)))))
  intro k
  simp only [Spectrum.stableHomotopyMap_comp] at e e'
  exact ⟨Function.LeftInverse.injective (congrFun (e' k)),
    Function.RightInverse.surjective (congrFun (e k))⟩

end ThomDatum

end StableHomotopy

end Canon

end
