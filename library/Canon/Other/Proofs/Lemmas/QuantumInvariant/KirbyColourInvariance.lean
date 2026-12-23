import Canon.Other.Proofs.Lemmas.Braid.Closure.SplitCurl
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationKirby
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# The invariant of a Kirby colour

The number `τ(Ω)` of a Kirby colour is kept by isotopies and handle slides, as the colour asks,
and by blow-ups, as a split curl multiplies the value of the link by its own. So it is the same
along every chain of Kirby moves and, by Kirby's theorem, for all presentations of a manifold.

## Main results

* `Canon.SpatialFramedLink.IsKirbyEquivalent.isKirbyColourValue_eq`
* `Canon.ClosedOrientedManifold.IsKirbyColourInvariant.unique`
* `Canon.ClosedOrientedManifold.IsLieWRTInvariant.unique`
-/

noncomputable section

namespace Canon

variable {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : CartanDatum.Colour I ℂ}

namespace SpatialFramedLink

/-- For a datum of finite type a framed link has at most one number `τ(Ω)`. -/
theorem IsKirbyColourValue.unique {L : SpatialFramedLink} {x y : ℂ}
    (hx : L.IsKirbyColourValue D ζ Ω x) (hy : L.IsKirbyColourValue D ζ Ω y) : x = y := by
  obtain ⟨a, u, ha, hu, rfl⟩ := hx
  obtain ⟨b, v, hb, hv, rfl⟩ := hy
  have key : ∀ ε, u ε = v ε := fun ε => by
    obtain ⟨-, value, hval, e⟩ := (hu ε).2
    obtain ⟨-, value', hval', e'⟩ := (hv ε).2
    rw [e, e']
    exact Finset.sum_congr rfl fun g hg =>
      congrArg _ ((hval g hg).unique ha.1 (hval' g hg))
  rw [ha.unique hb, key 1, key (-1)]

/-- Where `Ω` is a Kirby colour every framed link has a number `τ(Ω)`. -/
theorem exists_isKirbyColourValue (hΩ : D.IsKirbyColour ζ Ω) (L : SpatialFramedLink) :
    ∃ x, L.IsKirbyColourValue D ζ Ω x := by
  choose u hu using hΩ.2
  obtain ⟨y, hy⟩ := CartanDatum.exists_isLinkColourValue hΩ.1.1.1 ζ L fun _ => Ω
  exact ⟨_, y, u, hy, hu, rfl⟩

/-- Isotopies and reversals keep the value of a Kirby colour. -/
theorem IsIsotopicUnoriented.isKirbyColourValue_eq {A B : SpatialFramedLink}
    (hΩ : D.IsKirbyColour ζ Ω) (h : A.IsIsotopicUnoriented B) {x y : ℂ}
    (hx : A.IsKirbyColourValue D ζ Ω x) (hy : B.IsKirbyColourValue D ζ Ω y) : x = y := by
  obtain ⟨a, u, ha, hu, rfl⟩ := hx
  obtain ⟨r, hr⟩ := id h
  obtain ⟨b, hb⟩ := CartanDatum.exists_isLinkColourValue hΩ.1.1.1 ζ (A.reverseComponents r)
    fun _ => Ω
  have hc := h.matrixCongruent_linkingMatrix
  refine IsKirbyColourValue.unique (L := B) ⟨a, u, ?_, hu, ?_⟩ hy
  · rw [hΩ.1.2.1 A r a b ha hb]
    exact hb.of_isIsotopic hr
  · rw [sigmaPos, sigmaNeg, sigmaPos, sigmaNeg, hc.equivalent_realForm.sigPos_eq,
      hc.equivalent_realForm.sigNeg_eq]

/-- A split circle framed `±1` keeps the value of a Kirby colour. -/
theorem IsUnitCircleAdded.isKirbyColourValue_eq {A B : SpatialFramedLink}
    (hΩ : D.IsKirbyColour ζ Ω) (h : A.IsUnitCircleAdded B) {x y : ℂ}
    (hx : A.IsKirbyColourValue D ζ Ω x) (hy : B.IsKirbyColourValue D ζ Ω y) : x = y := by
  obtain ⟨n, β, f, hl⟩ := BraidGroup.exists_isLabelledClosure A
  obtain ⟨o, B', f', hB, hl', hn, hp, hm⟩ := h.exists_isLabelledClosure hl
  choose u hu using hΩ.2
  obtain ⟨ε, hε, hpow⟩ : ∃ ε : ℤˣ, BraidGroup.stabilization (n := 1) Nat.one_pos 1 o =
      BraidGroup.σ (n := 2) 0 ^ (ε : ℤ) ∧
      ∀ p q : ℕ, u 1 ^ (p + cond o 1 0) * u (-1) ^ (q + cond o 0 1) =
        u 1 ^ p * u (-1) ^ q * u ε := by
    cases o
    · refine ⟨-1, ?_, fun p q => by simp [pow_succ]; ring⟩
      simp [BraidGroup.stabilization]
    · refine ⟨1, ?_, fun p q => by simp [pow_succ]; ring⟩
      simp [BraidGroup.stabilization]
  obtain ⟨a, haA, haB⟩ := CartanDatum.exists_isLinkColourValue_mul hΩ.1.1.1 ζ hn hl o hl' Ω
    (hε ▸ (hu ε).2)
  obtain ⟨b, hb⟩ := exists_isKirbyColourValue hΩ B'
  rw [hB.isKirbyColourValue_eq hΩ hy hb,
    hx.unique (⟨a, u, haA, hu, rfl⟩ : A.IsKirbyColourValue D ζ Ω _),
    hb.unique (⟨_, u, haB, hu, rfl⟩ : B'.IsKirbyColourValue D ζ Ω _)]
  have hc := hB.matrixCongruent_linkingMatrix
  rw [show B'.sigmaPos = B.sigmaPos from hc.equivalent_realForm.sigPos_eq,
    show B'.sigmaNeg = B.sigmaNeg from hc.equivalent_realForm.sigNeg_eq, hp, hm, hpow,
    mul_div_mul_right _ _ (hu ε).1]

/-- A handle slide keeps the value of a Kirby colour. -/
theorem IsHandleSlide.isKirbyColourValue_eq {A B : SpatialFramedLink}
    (hΩ : D.IsKirbyColour ζ Ω) (h : A.IsHandleSlide B) {x y : ℂ}
    (hx : A.IsKirbyColourValue D ζ Ω x) (hy : B.IsKirbyColourValue D ζ Ω y) : x = y := by
  obtain ⟨a, u, ha, hu, rfl⟩ := hx
  obtain ⟨b, v, hb, hv, rfl⟩ := hy
  have hc := h.matrixCongruent_linkingMatrix
  refine IsKirbyColourValue.unique (L := B) ⟨a, u, ?_, hu, ?_⟩ ⟨b, v, hb, hv, rfl⟩
  · rwa [hΩ.1.2.2 A B a b h ha hb]
  · rw [sigmaPos, sigmaNeg, sigmaPos, sigmaNeg, hc.equivalent_realForm.sigPos_eq,
      hc.equivalent_realForm.sigNeg_eq]

/-- Kirby equivalent framed links have the same value of a Kirby colour. -/
theorem IsKirbyEquivalent.isKirbyColourValue_eq {L L' : SpatialFramedLink}
    (hΩ : D.IsKirbyColour ζ Ω) (h : L.IsKirbyEquivalent L') {x y : ℂ}
    (hx : L.IsKirbyColourValue D ζ Ω x) (hy : L'.IsKirbyColourValue D ζ Ω y) : x = y := by
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q → ∀ {x y}, P.IsKirbyColourValue D ζ Ω x →
      Q.IsKirbyColourValue D ζ Ω y → x = y := by
    rintro P Q ⟨A, B, hA, hAB, hB⟩ x y hx hy
    obtain ⟨a, ha⟩ := exists_isKirbyColourValue hΩ A
    obtain ⟨b, hb⟩ := exists_isKirbyColourValue hΩ B
    exact (hA.isKirbyColourValue_eq hΩ hx ha).trans
      ((hAB.isKirbyColourValue_eq hΩ ha hb).trans (hB.isKirbyColourValue_eq hΩ hb hy))
  induction h generalizing x y with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | h
    exacts [h.isKirbyColourValue_eq hΩ hx hy, blowUp h hx hy, (blowUp h hy hx).symm,
      h.isKirbyColourValue_eq hΩ hx hy]
  | refl => exact hx.unique hy
  | symm _ _ _ ih => exact (ih hy hx).symm
  | trans _ Q _ _ _ ih₁ ih₂ =>
    obtain ⟨z, hz⟩ := exists_isKirbyColourValue hΩ Q
    exact (ih₁ hx hz).trans (ih₂ hz hy)

end SpatialFramedLink

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {x y : ℂ}

/-- A manifold has at most one value of `τ(Ω)` for a Kirby colour `Ω`, by Kirby's theorem. -/
theorem IsKirbyColourInvariant.unique (hx : M.IsKirbyColourInvariant D ζ Ω x)
    (hy : M.IsKirbyColourInvariant D ζ Ω y) : x = y := by
  obtain ⟨hΩ, L, hL, hv⟩ := hx
  obtain ⟨-, L', hL', hv'⟩ := hy
  exact (hL.isKirbyEquivalent hL').isKirbyColourValue_eq hΩ hv hv'

/-- A manifold has at most one value of the invariant of a simple Lie algebra. -/
theorem IsLieWRTInvariant.unique (hx : M.IsLieWRTInvariant D ζ x)
    (hy : M.IsLieWRTInvariant D ζ y) : x = y :=
  hx.2.unique hy.2

end ClosedOrientedManifold

end Canon

end
