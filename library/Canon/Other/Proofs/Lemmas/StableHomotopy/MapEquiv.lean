import Canon.Other.Proofs.StableHomotopy.ThomMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinHomotopy

/-!
# Maps of Madsen–Tillmann spectra that are stable equivalences

A map of spectra with a homotopy inverse level by level is a stable equivalence. A homomorphism
over the same coordinates that carries the subgroup `N` onto `N'`, and has a continuous retraction
commuting with the translations by `N`, induces such a map: the two composites move only the point
of Milnor's space, where any two maps commuting with the translations are homotopic.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval Topology

/-- Levelwise based homotopic maps induce one map in stable homotopy. -/
theorem Spectrum.stableHomotopyMap_eq_of_homotopy {E F : Spectrum} {φ ψ : E ⟶ F}
    (h : ∀ n, ∃ H : C(I × E.space n, F.space n), (∀ x, H (0, x) = φ.app n x) ∧
      (∀ x, H (1, x) = ψ.app n x) ∧ ∀ t, H (t, E.base n) = F.base n) (k : ℤ) :
    Spectrum.stableHomotopyMap φ k = Spectrum.stableHomotopyMap ψ k := by
  funext a
  obtain ⟨n, m, hm, f⟩ := a
  obtain ⟨H, h0, h1, hb⟩ := h n
  refine Quot.sound (Spectrum.Step.homotopic hm ⟨⟨⟨⟨fun z => H (z.1, f z.2),
    (map_continuous H).comp (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))⟩,
    fun y => h0 _, fun y => h1 _⟩, fun t y hy => ?_⟩⟩)
  have e : f y = E.base n := f.2 y hy
  exact ((congrArg (fun z => H (t, z)) e).trans (hb t)).trans
    ((congrArg (φ.app n) e).trans (φ.map_base n)).symm

/-- A map with a levelwise homotopy inverse is a stable equivalence. -/
theorem Spectrum.stableEquivalences_of_homotopyInverse {E F : Spectrum} (φ : E ⟶ F) (ψ : F ⟶ E)
    (h : ∀ n, ∃ H : C(I × E.space n, E.space n), (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = (φ ≫ ψ).app n x) ∧ ∀ t, H (t, E.base n) = E.base n)
    (h' : ∀ n, ∃ H : C(I × F.space n, F.space n), (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = (ψ ≫ φ).app n x) ∧ ∀ t, H (t, F.base n) = F.base n) :
    stableEquivalences φ := fun k => by
  have e := Spectrum.stableHomotopyMap_eq_of_homotopy (φ := 𝟙 E) h k
  have e' := Spectrum.stableHomotopyMap_eq_of_homotopy (φ := 𝟙 F) h' k
  rw [Spectrum.stableHomotopyMap_comp, Spectrum.stableHomotopyMap_id] at e e'
  exact Function.bijective_iff_has_inverse.2
    ⟨_, fun x => (congrFun e x).symm, fun x => (congrFun e' x).symm⟩

namespace ThomDatum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D D' : ThomDatum ι}

/-- A self-map of the spectrum that moves only the point of Milnor's space, by a map commuting
with the translations by `N`, is homotopic to the identity level by level. -/
theorem exists_homotopy_of_universal (φ : D.madsenTillmann ⟶ D.madsenTillmann)
    (T : C(UniversalSpace D.K, UniversalSpace D.K))
    (hT : ∀ g ∈ D.N, ∀ x, T (g • x) = g • T x)
    (hφ : ∀ q (p : D.Point q), φ.app q (Quotient.mk _ p) =
      (Quotient.mk _ ⟨(T p.1.1, p.1.2.1, p.1.2.2), p.2⟩ : D.ThomSpace q)) (q : ℕ) :
    ∃ H : C(I × D.madsenTillmann.space q, D.madsenTillmann.space q),
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = φ.app q x) ∧
        ∀ t, H (t, D.madsenTillmann.base q) = D.madsenTillmann.base q := by
  obtain ⟨h, h0, h1, hh⟩ := UniversalSpace.exists_equivariant_homotopy T (D.N : Set D.K) hT
  let F : I × D.Point q → D.Point q :=
    fun a => ⟨(h (a.1, a.2.1.1), a.2.1.2.1, a.2.1.2.2), a.2.2⟩
  let G : I × D.ThomSpace q → D.ThomSpace q := fun a =>
    Quotient.lift (fun p => (Quotient.mk _ (F (a.1, p)) : D.ThomSpace q)) (fun p p' hp =>
      Quotient.sound <| by
        rcases hp with ⟨hp, hp'⟩ | ⟨g, hg, rfl⟩
        · exact Or.inl ⟨hp, hp'⟩
        · exact Or.inr ⟨g, hg, Subtype.ext (Prod.ext (hh g hg a.1 p.1.1).symm rfl)⟩) a.2
  have hF : Continuous F := Continuous.subtype_mk
    (((map_continuous h).comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)) _
  have hG : Continuous G :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := G)
      (continuous_quotient_mk'.comp hF)
  refine ⟨⟨G, hG⟩, fun x => ?_, fun x => ?_, fun t => Quotient.sound (Or.inl ⟨rfl, rfl⟩)⟩
  · induction x using Quotient.inductionOn with
    | _ p =>
      change (Quotient.mk _ (F (0, p)) : D.ThomSpace q) = Quotient.mk _ p
      exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h0 p.1.1) rfl))
  · induction x using Quotient.inductionOn with
    | _ p =>
      refine Eq.trans ?_ (hφ q p).symm
      change (Quotient.mk _ (F (1, p)) : D.ThomSpace q) = Quotient.mk _ _
      exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h1 p.1.1) rfl))

namespace Map

variable (F : D.Map D') (hc : ∀ i, F.coord i = i)

include hc in
theorem point_of_coord_eq {q : ℕ} (p : D.Point q) :
    (F.point p).1 = (UniversalSpace.map F.hom p.1.1, p.1.2.1, p.1.2.2) := by
  have e : (F.coord : ι → ι) = id := funext hc
  have hv : (pushVector F.coord : Ambient ι q → Ambient ι q) = id := by
    funext w k
    rcases k with a | a
    · simp only [pushVector, Sum.elim_inl, e, id_eq]
      exact Function.injective_id.extend_apply _ _ a
    · rfl
  refine Prod.ext rfl (Prod.ext (Subtype.ext (funext fun a => ?_)) ?_)
  · change (Frame.complete F.coord p.1.2.1).1 a = p.1.2.1.1 a
    simp only [Frame.complete, hv, e]
    exact Function.injective_id.extend_apply _ _ a
  · change OnePoint.map (pushVector F.coord) p.1.2.2 = p.1.2.2
    rw [hv]
    exact congrFun Option.map_id p.1.2.2

include hc in
/-- A homomorphism over the same coordinates, carrying `N` onto `N'` and with a continuous
retraction that commutes with the translations by `N`, induces a stable equivalence. -/
theorem stableEquivalences_spectrumMap (r : C(D'.K, D.K))
    (hr : ∀ n ∈ D.N, ∀ k, r (F.hom n * k) = n * r k)
    (hN : ∀ n' ∈ D'.N, ∃ n ∈ D.N, F.hom n = n') :
    stableEquivalences F.spectrumMap := by
  have hρ : ∀ n ∈ D.N, D'.ρ (F.hom n) = D.ρ n := fun n _ => Subtype.ext <| Matrix.ext fun i j => by
    simpa [hc] using (F.extendsMatrix n).1 i j
  have hm : ∀ n ∈ D.N, ∀ x, UniversalSpace.map r (F.hom n • x) = n • UniversalSpace.map r x :=
    fun n hn x => Subtype.ext <| funext fun i => by
      change Cone.map r (Cone.map (F.hom n * ·) (x.1 i)) = Cone.map (n * ·) (Cone.map r (x.1 i))
      induction x.1 i using Quotient.inductionOn with
      | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (hr n hn a.2))
  let b : ∀ q, D'.Point q → D.Point q :=
    fun q p => ⟨(UniversalSpace.map r p.1.1, p.1.2.1, p.1.2.2), p.2⟩
  have hb : ∀ q, Continuous (b q) := fun q => Continuous.subtype_mk
    (((UniversalSpace.continuous_map r.continuous).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  have hq : ∀ q, ∀ p p' : D'.Point q, (D'.thomSetoid q).r p p' →
      (D.thomSetoid q).r (b q p) (b q p') := by
    rintro q p p' (⟨hp, hp'⟩ | ⟨n', hn', rfl⟩)
    · exact Or.inl ⟨hp, hp'⟩
    · obtain ⟨n, hn, rfl⟩ := hN n' hn'
      refine Or.inr ⟨n, hn, Subtype.ext (Prod.ext (hm n hn p.1.1).symm (Prod.ext ?_ rfl))⟩
      exact congrArg (· • p.1.2.1) (hρ n hn).symm
  let ψ : D'.madsenTillmann ⟶ D.madsenTillmann :=
    { app := fun q => ⟨Quotient.map (b q) (hq q), (hb q).quotient_map' _⟩
      map_base := fun _ => Quotient.sound (Or.inl ⟨rfl, rfl⟩)
      comm := fun q t x => by
        induction x using Quotient.inductionOn with
        | _ p => rfl }
  refine Spectrum.stableEquivalences_of_homotopyInverse _ ψ
    (D.exists_homotopy_of_universal _ ⟨fun x => UniversalSpace.map r (UniversalSpace.map F.hom x),
      (UniversalSpace.continuous_map r.continuous).comp
        (UniversalSpace.continuous_map F.continuous_hom)⟩ (fun n hn x => ?_) fun q p => ?_)
    (D'.exists_homotopy_of_universal _ ⟨fun x => UniversalSpace.map F.hom (UniversalSpace.map r x),
      (UniversalSpace.continuous_map F.continuous_hom).comp
        (UniversalSpace.continuous_map r.continuous)⟩ (fun n' hn' x => ?_) fun q p => ?_)
  · show UniversalSpace.map r (UniversalSpace.map F.hom (n • x)) = _
    rw [UniversalSpace.map_smul, hm n hn]
    rfl
  · exact congrArg (Quotient.mk _) (Subtype.ext (by
      change (UniversalSpace.map r (F.point p).1.1, (F.point p).1.2) = _
      rw [F.point_of_coord_eq hc p]
      rfl))
  · obtain ⟨n, hn, rfl⟩ := hN n' hn'
    show UniversalSpace.map F.hom (UniversalSpace.map r (F.hom n • x)) = _
    rw [hm n hn, UniversalSpace.map_smul]
    rfl
  · exact congrArg (Quotient.mk _) (Subtype.ext (F.point_of_coord_eq hc (b q p)))

end Map

end ThomDatum

end StableHomotopy

end Canon

end
