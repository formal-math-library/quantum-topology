/-
The Chern–Simons invariant of a cusped manifold from an ordered gluing of ideal tetrahedra.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellFamily
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedChain
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.StructureIndependence
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareCycle

/-!
# The cusped value of the Chern–Simons invariant

Let the group of a positive structure of finite volume with a gauge be the group of an ordered
gluing of ideal tetrahedra, with vectors at the vertices that the pairings match up to sign.  Then
minus the real part of the signed sum of the Rogers dilogarithms of the flattenings given by
logarithms of the squared determinants of the vectors is the Chern–Simons invariant.

Route: the symmetric square of every gauge, corrected on horoballs, develops the cycle of the
cells to a chain of `SL(3, ℂ)` whose cocycle is four times the integral of the gauge and four
times the sum of the dilogarithms.

## Main results

* `VolumeConjecture.Expansion.chernSimonsClass_eq_of_idealGluing`
* `VolumeConjecture.Expansion.isChernSimonsInvariant_of_idealGluing`
-/

noncomputable section

open Matrix Set MeasureTheory
open scoped MatrixGroups OnePoint Real

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure
open Canon.IdealTetrahedron (vecDet vecDet_ne_zero)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The first column of a matrix is a multiple of every vector over the image of `∞`. -/
theorem exists_column_eq_mul {C : SL(2, ℂ)} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : moebiusAtInfinity C ∞ = vectorPoint v) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ i, C.1 i 0 = r * v i := by
  have hc : (fun i => C.1 i 0) ≠ 0 := fun e => by
    have := C.2
    rw [det_fin_two, congrFun e 0, congrFun e 1] at this
    simp at this
  have hd := (vectorPoint_eq_iff hc hv).1 <| by
    rw [← h, moebiusAtInfinity, OnePoint.smul_infty_def]
    simp [vectorPoint, DecoratedSimplex.pointOf, SpecialLinearGroup.toGL, div_eq_mul_inv, mul_comm]
  simp only [vecDet] at hd
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  simp only [Pi.zero_apply] at hj
  have key : ∀ i, C.1 i 0 = C.1 j 0 / v j * v i := fun i => by
    field_simp
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      first | linear_combination (0 : ℂ) * hd | linear_combination hd | linear_combination -hd
  refine ⟨C.1 j 0 / v j, fun hr => hc (funext fun i => ?_), key⟩
  simpa [hr] using key i

variable {n : ℕ} [NeZero n] {D : Canon.IdealGluing (Fin n)} {ord : Fin n → Equiv.Perm (Fin 4)}
  {w : Fin n → Fin 4 → Fin 2 → ℂ} {l : Fin n → Fin 4 → Fin 4 → ℂ}
  {F : Fin n → FlattenedBloch.Flattening}

/-- **The class of every gauge and fundamental domain of a cusped structure.** -/
theorem chernSimonsClass_eq_of_idealGluing (hΓ : S.IsOriented) (hv : S.volume ≠ ⊤)
    (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) (hgroup : otherGroup S.Γ = D.group)
    (hord : IsVertexOrder D ord)
    (hw : ∀ t k, ∃ r : ℂ, r ≠ 0 ∧ w t k = r • orderedVertices D ord t k)
    (hmatch : ∀ (f : Fin n × Fin 4) (i : Fin 3),
      (D.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w f.1 (f.2.succAbove i) =
          w (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i) ∨
        (D.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w f.1 (f.2.succAbove i) =
          -w (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i))
    (hl : ∀ t a b, a < b →
      Complex.exp (2 * l t a b) = (w t a 0 * w t b 1 - w t a 1 * w t b 0) ^ 2)
    (hlglue : ∀ f, facePairs (l f.1) f.2 =
      facePairs (l (orderedPair D ord f).1) (orderedPair D ord f).2)
    (h₀ : ∀ t, (F t).logParam 0 = l t 0 3 + l t 1 2 - l t 0 2 - l t 1 3)
    (h₁ : ∀ t, (F t).logParam 1 = l t 0 2 + l t 1 3 - l t 0 1 - l t 2 3)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) {U : Set UpperHalfSpace}
    (hU : IsFundamentalDomain S.Γ U) :
    chernSimonsClass g U =
      ((-(∑ t, (cellSign (orderedVertices D ord t) : ℂ) * rogersTerm (F t)).re : ℝ) :
        AddCircle (π ^ 2)) := by
  let _ := cuspAction hΓ
  obtain ⟨k, m, m', c, a, b, h⟩ := S.exists_isCuspCoordinates hΓ hv.lt_top
  obtain ⟨T, hT, htri⟩ := exists_gauge_height hΓ h hg
  have hT' : (2 : ℝ) ≤ 2 * T := by linarith
  obtain ⟨σ, p, hvert, -, hpv, hoff, hsm, hsign, hglue, hint⟩ :=
    exists_cellFamily hΓ h hT' hv.lt_top hD hp hgroup hord
  have hind := isIndependent_orderedVertices hD ord
  have hne : ∀ t q, orderedVertices D ord t q ≠ 0 := fun t q =>
    ne_zero_of_isIndependent (hind t) q
  have hcol : ∀ t q, ∃ r : ℂ, r ≠ 0 ∧ ∀ i, (h.coord hΓ (p t q)).1 i 0 = r * w t q i := by
    intro t q
    obtain ⟨r, hr, hrc⟩ := exists_column_eq_mul (hne t q)
      ((h.coord_infty hΓ (p t q)).trans (hpv t q))
    obtain ⟨s, hs, hsw⟩ := hw t q
    refine ⟨r / s, div_ne_zero hr hs, fun i => ?_⟩
    rw [hrc i, hsw, Pi.smul_apply, smul_eq_mul]
    field_simp
  choose lam hlam0 hlam using hcol
  have hd : ∀ t i j, i < j → columnDet (h.coord hΓ (p t i)) (h.coord hΓ (p t j)) ≠ 0 := by
    intro t i j hij
    obtain ⟨r, hr, hwr⟩ := hw t i
    obtain ⟨s, hs, hws⟩ := hw t j
    have hdet := vecDet_ne_zero (hind t) hij.ne
    simp only [columnDet, hlam, hwr, hws, Pi.smul_apply, smul_eq_mul]
    refine ne_of_eq_of_ne ?_ (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hlam0 t i) (hlam0 t j)) hr) hs) hdet)
    simp only [vecDet]
    ring
  have hlam2 : ∀ (f : Fin n × Fin 4) i, lam f.1 (f.2.succAbove i) ^ 2 =
      lam (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i) ^ 2 := by
    intro f i
    obtain ⟨γ, hγ, hγp, -⟩ := hglue f
    set q := p f.1 (f.2.succAbove i)
    set q' := p (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i)
    have hvec : ∀ q : S.Cusp, cuspVector hΓ h q = fun j => (h.coord hΓ q).1 j 0 := fun _ => rfl
    have e1 : cuspVector hΓ h q = lam f.1 (f.2.succAbove i) • w f.1 (f.2.succAbove i) :=
      funext fun j => hlam _ _ j
    have e2 : cuspVector hΓ h q' = lam (orderedPair D ord f).1
        ((orderedPair D ord f).2.succAbove i) • w (orderedPair D ord f).1
          ((orderedPair D ord f).2.succAbove i) :=
      funext fun j => hlam _ _ j
    have hL : (lift hΓ).toFun γ = D.pairing f.1 (ord f.1 f.2) ∨
        (lift hΓ).toFun γ = -D.pairing f.1 (ord f.1 f.2) :=
      eq_or_eq_neg_of_moebius_eq ((moebius_lift hΓ γ).trans hγ)
    have key : ∃ s : ℂ, s ^ 2 = 1 ∧
        (lam f.1 (f.2.succAbove i) * s - lam (orderedPair D ord f).1
          ((orderedPair D ord f).2.succAbove i)) • w (orderedPair D ord f).1
            ((orderedPair D ord f).2.succAbove i) = 0 := by
      have hsmul := cuspVector_smul hΓ h γ q
      rw [show γ • q = q' from hγp i, e1, e2, mulVec_smul] at hsmul
      rcases hL with eL | eL <;> rcases hmatch f i with ew | ew <;>
        simp only [eL, SpecialLinearGroup.coe_neg, neg_mulVec, ew, neg_neg, smul_neg] at hsmul <;>
        rcases hsmul with hs | hs
      all_goals
        first
        | exact ⟨1, one_pow 2, by rw [sub_smul, mul_one, hs, sub_self]⟩
        | exact ⟨-1, by norm_num, by rw [sub_smul, mul_neg, mul_one, neg_smul, hs, sub_self]⟩
        | exact ⟨-1, by norm_num, by
            rw [sub_smul, mul_neg, mul_one, neg_smul, ← hs, sub_self]⟩
        | exact ⟨1, one_pow 2, by rw [sub_smul, mul_one, ← neg_inj.1 hs, sub_self]⟩
        | exact ⟨-1, by norm_num, by
            rw [sub_smul, mul_neg, mul_one, neg_smul, hs, neg_neg, sub_self]⟩
    obtain ⟨s, hs, hs0⟩ := key
    have hw0 : w (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i) ≠ 0 := by
      obtain ⟨r, hr, hwr⟩ := hw (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i)
      rw [hwr]
      exact smul_ne_zero hr (hne _ _)
    rw [← sub_eq_zero.1 ((smul_eq_zero.1 hs0).resolve_right hw0), mul_pow, hs, mul_one]
  refine chernSimonsClass_eq_of_four_mul ?_
  rw [← sum_regulatorHom_eq_four_mul_chernSimonsIntegral hΓ h hg hT htri hT' le_rfl σ p
      (fun t => cellSign (orderedVertices D ord t)) (orderedPair D ord) hvert hoff hsm
      (IsVertexOrder.involutive_orderedPair hD) hsign
      (fun f => (hglue f).imp fun γ e => ⟨e.2.2, e.2.1⟩) hd
      (fun φ hc hz hi => hint φ hc hz hi U hU),
    sum_regulatorHom_symSquare w lam (fun t q i => hlam t q i) hd hl h₀ h₁
      (IsVertexOrder.involutive_orderedPair hD) hsign (fun f => ?_) hlglue hlam2]
  obtain ⟨γ, -, hγp, -⟩ := hglue f
  refine ⟨squareRepresentation hΓ γ, funext fun i => ?_⟩
  show squareRepresentation hΓ γ • symSquareCoset (h.coord hΓ (p f.1 (f.2.succAbove i))) =
    symSquareCoset (h.coord hΓ (p (orderedPair D ord f).1
      ((orderedPair D ord f).2.succAbove i)))
  rw [← symSquareCoset_coord_smul, hγp i]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **The Chern–Simons invariant of a cusped manifold from an ordered gluing**: minus the real
part of the signed sum of the Rogers dilogarithms of the flattenings. -/
theorem isChernSimonsInvariant_of_idealGluing {S : CompleteStructure M} (hS : S.IsPositive o)
    (hv : S.volume ≠ ⊤) (hgauge : ∃ g, S.IsGauge g) (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) (hgroup : otherGroup S.Γ = D.group)
    (hord : IsVertexOrder D ord)
    (hw : ∀ t k, ∃ r : ℂ, r ≠ 0 ∧ w t k = r • orderedVertices D ord t k)
    (hmatch : ∀ (f : Fin n × Fin 4) (i : Fin 3),
      (D.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w f.1 (f.2.succAbove i) =
          w (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i) ∨
        (D.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w f.1 (f.2.succAbove i) =
          -w (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove i))
    (hl : ∀ t a b, a < b →
      Complex.exp (2 * l t a b) = (w t a 0 * w t b 1 - w t a 1 * w t b 0) ^ 2)
    (hlglue : ∀ f, facePairs (l f.1) f.2 =
      facePairs (l (orderedPair D ord f).1) (orderedPair D ord f).2)
    (h₀ : ∀ t, (F t).logParam 0 = l t 0 3 + l t 1 2 - l t 0 2 - l t 1 3)
    (h₁ : ∀ t, (F t).logParam 1 = l t 0 2 + l t 1 3 - l t 0 1 - l t 2 3) :
    IsChernSimonsInvariant o
      (-(∑ t, (cellSign (orderedVertices D ord t) : ℂ) * rogersTerm (F t)).re) := by
  obtain ⟨g₀, hg₀⟩ := hgauge
  exact isChernSimonsInvariant_of_structure hS hv hg₀ fun g U hg hU =>
    (chernSimonsClass_eq_of_idealGluing (isOriented_of_isPositive hS) hv hD hp hgroup hord hw
      hmatch hl hlglue h₀ h₁ hg hU).symm

end VolumeConjecture.Expansion

end
