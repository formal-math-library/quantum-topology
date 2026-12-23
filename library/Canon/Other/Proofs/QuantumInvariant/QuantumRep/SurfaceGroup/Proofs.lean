import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.LetterGeneration
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideLetters
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceLetters
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceLevel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SurfaceGroupMass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SurfaceGroupTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SurfaceGroupWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TraceParity
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveSectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.LetterTrace
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideCurves
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceFrame
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StateSpaceDimension
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LoopDetection
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.MarkedTwists
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.SurfaceGroup
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.Surface.SimpleElement
import Canon.Other.Proofs.QuantumInvariant.WRT.TracePolynomial
import Canon.Other.Proofs.Skein.GraphKnot
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Proof that trace polynomials other than zero and units give the AMU conjecture for surface groups

The class is carried to the standard surface, where its image under a map to the free group on the
upper loops is not one, and is written as a word of letters. Finite order at arbitrarily large
levels would make the operators of the letters, on the slice of the coloured point in the state
space of the next genus, force the polynomial to be zero or a unit.

## Main results

* `Canon.QuantumRep.amu_surfaceGroup_of_tracePolynomial_proved`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile RegularFunction StrandShift BHMVPlanar
open TL (petalMultiplicity)

/-- Operators for the letters: their bands fix the exponent of the trace equation before the
level. -/
theorem exists_letterOperators {g j : ℕ} (hg : 2 ≤ g) {N : ClosedOrientedManifold 3}
    (e : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving
      ((StandardCollar.orientation g).prod TQFT.circleOrientation) N.orientation e)
    {γ : FundamentalGroup (Surface g) (base g)}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (Surface g × Circle)} (hL : IsGraphKnot (base g) γ L)
    {D : LinkDiagram} {S : Finset D.Component} {P : ℤ[T;T⁻¹]}
    (hP : N.IsTracePolynomial (L.map e.contMDiff e.injective
      fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) D S (j + 1) P)
    (hj : Even j) :
    ∃ ex : Fin g → Bool → ℤ, (∀ i pos, Even (ex i pos)) ∧
        ∀ (ps : List ((Fin g × Bool) × List (Fin g × ℤ))),
          (ps.map (conjugateClass upperLetterClass
            fun m : Fin g => arcTwistMarked g true m.isLt 1)).prod = γ →
          ∃ k : ℤ, ∀ (r : ℕ), 3 ≤ r → j + 2 ≤ r →
          ∀ (A : ℂˣ) (hA : IsPrimitiveRoot A (4 * r)) {δ : ℂ} (hδ0 : δ ≠ 0)
            (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2),
          ∃ (U₀ : Fin g → Bool → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))
            (D₀ : Fin g → (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ),
            (∀ i pos, Intertwines (G := StandardCollar.surface (g + 1))
              (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
              (injective_sideEmbedding (by omega))
              (isOrientationPreserving_sideEmbedding (by omega))
              (petalSlice A g j) (upperLetterDiffeo hg i pos) (U₀ i pos)) ∧
            (∀ m, Intertwines (G := StandardCollar.surface (g + 1))
              (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
              (injective_sideEmbedding (by omega))
              (isOrientationPreserving_sideEmbedding (by omega))
              (petalSlice A g j) (arcTwistMarked g true m.isLt 1) (D₀ m : Module.End ℂ _) ∧
            Intertwines (G := StandardCollar.surface (g + 1))
              (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
              (injective_sideEmbedding (by omega))
              (isOrientationPreserving_sideEmbedding (by omega))
              (petalSlice A g j) (arcTwistMarked g true m.isLt 1)⁻¹
              (((D₀ m)⁻¹ : (Module.End ℂ _)ˣ) : Module.End ℂ _)) ∧
            (∀ T : Module.End ℂ (bhmvStateSpace ℂ A [g + 1]),
              ((∃ i pos, T = U₀ i pos) ∨
                ∃ m, T = D₀ m ∨ T = ((D₀ m)⁻¹ : (Module.End ℂ _)ˣ)) →
              T ∈ Submonoid.closure (besideTwists A g r)) ∧
            (∀ i pos σ, IsInterior j r 0 σ → ∀ l,
              U₀ i pos (combVector (slicePetalModel (g := g) hδA hδ0 hj) A σ l) =
                ((A ^ ex i pos : ℂˣ) : ℂ) • (slicePetalModel hδA hδ0 hj).v
                  ((HandleLetter.upper i pos).colours j (petalColours σ))
                  ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i pos) *
                    (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g))) ∧
            (∀ m σ, IsInterior j r 0 σ → ∀ l,
              (D₀ m : Module.End ℂ _) (combVector (slicePetalModel (g := g) hδA hδ0 hj) A σ l) =
                ((-1 : ℂ) ^ σ (.inl m) * (A : ℂ) ^ (σ (.inl m) ^ 2 + 2 * σ (.inl m))) •
                  combVector (slicePetalModel (g := g) hδA hδ0 hj) A σ l) ∧
            ∀ (U : Fin g → Bool → Module.End ℂ (petalSlice A g j))
              (Dt : Fin g → (Module.End ℂ (petalSlice A g j))ˣ),
              (∀ i pos (v : petalSlice A g j),
                (U i pos v : bhmvStateSpace ℂ A [g + 1]) = U₀ i pos v) →
              (∀ m (v : petalSlice A g j),
                ((Dt m : Module.End ℂ (petalSlice A g j)) v : bhmvStateSpace ℂ A [g + 1]) =
                  (D₀ m : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])) v) →
              ∀ t : ℂ, D.IsNormalisedTrace S (j + 1) (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
                LinearMap.trace ℂ (petalSlice A g j) (ps.map (letterOperator U Dt)).prod /
                  ((∑ a : Fin g → Fin (r - 1),
                    petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ) := by
  refine ⟨fun _ pos => upperExponent j pos, fun _ pos => ?_, fun ps hps => ?_⟩
  · have h : Even ((j ^ 2 + 2 * j : ℕ) : ℤ) :=
      (Int.even_coe_nat _).2 ((hj.pow_of_ne_zero two_ne_zero).add (even_two_mul j))
    cases pos
    · exact h
    · exact h.neg
  have hbands : ∀ (r : ℕ), 3 ≤ r → j + 2 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ p, ∃ u, IsLetterBand (pointedRepresentation A (by omega))
        (Skein.twistPolynomial A r ^ (4 * r - 1)) (Skein.twistPolynomial A r)
        (conjugateBand upperLetterBand (fun m : Fin g => arcTwistMarked g true m.isLt 1) p)
        (conjugateClass upperLetterClass (fun m : Fin g => arcTwistMarked g true m.isLt 1) p)
        (conjugateLetter (upperLetterDiffeo hg) (fun m : Fin g => arcTwistMarked g true m.isLt 1) p)
        u := fun r hr3 hjr A hA p => by
    obtain ⟨D₀, -, -, hDeq, -⟩ := exists_petalTwists (j := j) hg hj hr3 hA
    obtain ⟨U₀, hU, -⟩ := exists_upperLetters (j := j) hg hj hjr hA
    exact ⟨_, isLetterBand_conjugateLetter hU hDeq p⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℂˣ, IsPrimitiveRoot A (4 * (j + 3)) :=
    ⟨_, (Complex.isPrimitiveRoot_exp _ (by omega)).isUnit_unit (by omega)⟩
  have hband₁ := hbands (j + 3) (by omega) (by omega) A₁ hA₁
  obtain ⟨k, hk⟩ := exists_eq_mul_trace_letterOperator (j := j) (show 0 < g by omega) e he hj
    (conjugateClass upperLetterClass (fun m : Fin g => arcTwistMarked g true m.isLt 1)) ps
    (conjugateBand upperLetterBand (fun m : Fin g => arcTwistMarked g true m.isLt 1))
    (fun p _ => by
      obtain ⟨u, he, h0, hpos, hcls, -⟩ := hband₁ p
      exact ⟨he, h0, hpos, hcls⟩)
    (hps.symm ▸ hL) hP.1
  refine ⟨k, fun r hr3 hjr A hA δ hδ0 hδA => ?_⟩
  obtain ⟨D₀, hD₀, hDmem, hDeq, hDc⟩ := exists_petalTwists (j := j) hg hj hr3 hA
  obtain ⟨U₀, hU, hU₀, hUmem, hUc⟩ := exists_upperLetters (j := j) hg hj hjr hA
  refine ⟨U₀, D₀, hU₀, hD₀, ?_, fun i pos σ hσ l => hUc hδA hδ0 i pos σ hσ l,
    fun m σ hσ l => hDc hδA hδ0 m σ hσ l,
    hk r hjr hr3 A hA U₀ D₀ fun p _ => ?_⟩
  · rintro T (⟨i, pos, rfl⟩ | ⟨m, rfl | rfl⟩)
    exacts [hUmem i pos, (hDmem m).1, (hDmem m).2]
  · have h : IsLetterBand _ _ _ _ _ _ _ := isLetterBand_conjugateLetter hU hDeq p
    exact h.choose_spec.choose_spec.2.2.2

/-- On the standard surface the image of a loop with free image other than one whose knot has a
polynomial neither zero nor a unit has infinite order at all large levels. -/
theorem not_frequently_isOfFinOrder {g : ℕ} (hg : 2 ≤ g)
    {W : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g)}
    (hW : ∀ k : Fin g, W ((loops g).x k) = FreeGroup.of k ∧ W ((loops g).s k) = 1)
    {γ : FundamentalGroup (Surface g) (base g)} (hγ : W γ ≠ 1) {N : ClosedOrientedManifold 3}
    (e : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving
      ((StandardCollar.orientation g).prod TQFT.circleOrientation) N.orientation e)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (Surface g × Circle)} (hL : IsGraphKnot (base g) γ L)
    {D : LinkDiagram} {S : Finset D.Component}
    {n : ℕ} {P : ℤ[T;T⁻¹]}
    (hP : N.IsTracePolynomial (L.map e.contMDiff e.injective
      fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) D S n P)
    (hP0 : P ≠ 0) (hP1 : ¬ IsUnit P) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ ρ, IsSurfaceGroupImage (StandardCollar.orientation g) (base g) A γ ρ →
        ¬ IsOfFinOrder ρ := by
  by_contra! hfin
  have hn : 2 ≤ n := two_le_of_isTracePolynomial hP.2 hP1
  have hodd : Odd n := Nat.not_even_iff_odd.1 fun h =>
    hP0 (ClosedOrientedManifold.IsTracePolynomial.eq_zero_of_isGraphKnot hL e _ hP h)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hj : Even j := by simpa [Nat.odd_add_one] using hodd
  have hj0 : 1 ≤ j := by omega
  -- the letters
  obtain ⟨cls, fU, fD, ps, hps, hpsγ, hpush, ex, hex, k, hlevel⟩ :
      ∃ (cls : (Fin g × Bool) × List (Fin g × ℤ) → FundamentalGroup (Surface g) (base g))
        (fU : Fin g → Bool → markedDiffeomorphismGroup (StandardCollar.orientation g)
          (({base g} : Finset (Surface g)) : Set (Surface g)))
        (fD : Fin g → markedDiffeomorphismGroup (StandardCollar.orientation g)
          (({base g} : Finset (Surface g)) : Set (Surface g)))
        (ps : List ((Fin g × Bool) × List (Fin g × ℤ))),
        (ps.map fun p => (HandleLetter.upper p.1.1 p.1.2 : HandleLetter g).freeImage).prod ≠ 1 ∧
        (ps.map cls).prod = γ ∧
        (∀ p ∈ ps, ∃ φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g, IsPointPush (base g) (cls p) φ ∧
          ∀ x, ((conjugateLetter fU fD p : markedDiffeomorphismGroup
            (StandardCollar.orientation g) (({base g} : Finset (Surface g)) : Set (Surface g))) :
            Surface g ≃ₜ Surface g) x = φ x) ∧
        ∃ (ex : Fin g → Bool → ℤ), (∀ i pos, Even (ex i pos)) ∧ ∃ k : ℤ,
          ∀ w₀ r₁ : ℕ, ∃ r ≥ r₁, ∃ A : ℂˣ, IsPrimitiveRoot A (4 * r) ∧
            ∃ (δ : ℂ) (R : Type) (_ : Ring R) (_ : Algebra ℂ R) (Sh : StrandShift δ R) (V : Type)
              (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
              (M : Sh.PetalModel j g V) (U : Fin g → Bool → Module.End ℂ V)
              (Dt : Fin g → (Module.End ℂ V)ˣ),
              δ = -qInt (A ^ 2) 2 ∧ (∀ a x, M.v a (Sh.projection (A ^ 2) j * x) = M.v a x) ∧
              (∀ i pos σ, IsInterior j r w₀ σ → ∀ l, U i pos (combVector M A σ l) =
                ((A ^ ex i pos : ℂˣ) : ℂ) •
                  M.v ((HandleLetter.upper i pos).colours j (petalColours σ))
                  (Sh.letterMove A j (petalColours σ) (.upper i pos) *
                    Sh.comb (A ^ 2) j σ l (2 * g))) ∧
              (∀ m σ, IsInterior j r 0 σ → ∀ l, (Dt m : Module.End ℂ V) (combVector M A σ l) =
                ((-1 : ℂ) ^ σ (.inl m) * (A : ℂ) ^ (σ (.inl m) ^ 2 + 2 * σ (.inl m))) •
                  combVector M A σ l) ∧
              IsOfFinOrder (ps.map (letterOperator U Dt)).prod ∧
              (∀ t : ℂ, D.IsNormalisedTrace S (j + 1) (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
                LinearMap.trace ℂ V (ps.map (letterOperator U Dt)).prod /
                  ((∑ a : Fin g → Fin (r - 1),
                    petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ)) ∧
              Module.finrank ℂ V ≤
                ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j ∧
              ∀ w : ℕ, LinearIndependent ℂ
                (fun x : combPoints g j r w × Fin (j + 1) => combVector M A x.1 x.2) := by
    let fU := upperLetterDiffeo hg
    let fD := fun m : Fin g => arcTwistMarked g true m.isLt 1
    let c := upperLetterClass (g := g)
    have hcneg : ∀ i, c i false = (c i true)⁻¹ := fun i => by
      simp [c, upperLetterClass]
    obtain ⟨V, hV, hVne⟩ := exists_turnedHom hW
    have hpush : ∀ p, ∃ φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g,
        IsPointPush (base g) (conjugateClass c fD p) φ ∧
        ∀ x, ((conjugateLetter fU fD p : markedDiffeomorphismGroup
          (StandardCollar.orientation g) (({base g} : Finset (Surface g)) : Set (Surface g))) :
          Surface g ≃ₜ Surface g) x = φ x :=
      exists_isPointPush_conjugateLetter fun i pos => by
        cases pos
        · exact ⟨_, (isPointPush_roundPush hg).symm.conj (holesTurnDiffeo g i.1.succ_pos i.2 1)
            (holesTurnDiffeo_base i.1.succ_pos i.2 1), fun x => rfl⟩
        · exact ⟨_, (isPointPush_roundPush hg).conj (holesTurnDiffeo g i.1.succ_pos i.2 1)
            (holesTurnDiffeo_base i.1.succ_pos i.2 1), fun x => rfl⟩
    obtain ⟨ps, -, hpsγ, hps⟩ := exists_word_freeImage_ne_one V (conjugateClass c fD) Set.univ
      (by
        rw [Set.image_univ]
        exact closure_range_conjugateClass (fun _ _ => rfl) (.inl fun _ => rfl) (.inl rfl))
      (fun p _ => ⟨_, trivial, exists_conjugateClass_eq_inv hcneg p⟩) 1
      (fun p _ => by
        rw [one_mul, inv_one, mul_one]
        exact map_conjugateClass (fun _ _ => rfl) (.inl fun _ => rfl) hcneg hV p) (hVne γ hγ)
    obtain ⟨ex, hex, hletters⟩ := exists_letterOperators hg e he hL hP hj (γ := γ)
    obtain ⟨k, hk⟩ := hletters ps hpsγ
    refine ⟨conjugateClass c fD, fU, fD, ps, hps, hpsγ, fun p _ => hpush p, ex, hex, k,
      fun w₀ r₁ => ?_⟩
    obtain ⟨r, hr, A, hA, ρ, hρ, hρfin⟩ := hfin (max r₁ (j + 3))
    have hr3 : 3 ≤ r := by omega
    have hjr : j + 2 ≤ r := by omega
    have hA' : IsPrimitiveRoot (A : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
    set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hδA
    have hδ : δ = -qInt (A ^ 2) 2 := by rw [hδA, ← BHMVPlanar.neg_qInt_sq_two A]; ring
    have hδ0 : δ ≠ 0 := hδ ▸ neg_ne_zero.2
      (BHMVPlanar.qInt_sq_ne_zero (d := 2) hA (by omega) (by omega) (by omega))
    obtain ⟨U₀, D₀, hU₀, hD₀, htwists, hUc, hDc, htr⟩ := hk r hr3 hjr A hA hδ0 hδA
    obtain ⟨hM₀, hmem, hli, hdiag, hdim⟩ := slicePetalModel_frame (g := g) hg hj hjr hr3 hA hδ hδ0
      hδA
    obtain ⟨W', i₁, i₂, i₃, M, U, Dt, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      exists_sliceLevel hg hjr hA (conjugateClass c fD) fU fD ps (fun p _ => hpush p)
        (slicePetalModel hδA hδ0 hj) hM₀ hmem hli hdiag U₀ D₀ hU₀ hD₀ htwists w₀ ex k
        (fun i pos σ hσ => hUc i pos σ (hσ.mono (Nat.zero_le _))) hDc (D := D) (S := S) htr hdim
        (hpsγ ▸ hρ) hρfin
    exact ⟨r, le_of_max_le_left hr, A, hA, δ, _, inferInstance, inferInstance, TL.stableStrands δ,
      W', i₁, i₂, i₃, M, U, Dt, hδ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  exact hP1 (isUnit_of_letterOperators hP.2 hP0 hg hj hj0 k ex hex ps hps hlevel)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A class satisfies the surface group AMU property as soon as one of its coloured knots has a
trace polynomial other than zero and the units.

Route: the normalised trace as the trace of the image over the dimension of the space of the
surface, which the published proof takes by definition, is the trace equation
`exists_eq_mul_trace_letterOperator`, read on the slice of the point in the state space of genus
`g + 1`; `exists_sliceLevel` gives the finite order there. Proposition 1.4 and Lemma 1.7 are
replaced: the published bound by one on the trace compares the spaces with and without the
coloured point, whose dimensions differ by a factor near the colour, so the limit on the circle is
departed from. Instead a word with free image other than one (`exists_word_freeImage_ne_one`)
moves the vectors of combs as a banded family, whence `isUnit_of_letterOperators` bounds the sum
of the absolute values of the coefficients below two. The transport to the standard surface is
`exists_standardSurface_loop`. -/
theorem amu_surfaceGroup_of_tracePolynomial_proved (o : ManifoldOrientation (𝓡 2) M) (g : ℕ)
    (hg : 2 ≤ g)
    (hM : IsSurfaceOfType g 0 M) (x₀ : M) (γ : FundamentalGroup M x₀)
    (N : ClosedOrientedManifold 3) (e : (M × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (o.prod TQFT.circleOrientation) N.orientation e)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (M × Circle)) (hL : IsGraphKnot x₀ γ L)
    (n : ℕ) (P : ℤ[T;T⁻¹]) (D : LinkDiagram) (S : Finset D.Component)
    (hP : N.IsTracePolynomial (L.map e.contMDiff e.injective
      fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) D S n P)
    (hP0 : P ≠ 0) (hP1 : ¬ IsUnit P) (hγ : γ ≠ 1)
    (_hsimple : ∀ δ : FundamentalGroup M x₀, IsSimpleElement (𝓡 2) δ → ∀ k : ℤ, γ ≠ δ ^ k) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      (∃ ρ, IsSurfaceGroupImage o x₀ A γ ρ) ∧
        ∀ ρ, IsSurfaceGroupImage o x₀ A γ ρ → ¬ IsOfFinOrder ρ := by
  obtain ⟨W, hW⟩ := StandardSurface.exists_upperHom g
  obtain ⟨γ', e', L', hγ', he', hL', hD', hrep⟩ :=
    exists_standardSurface_loop hM hW e he hL hP.1 hγ
  obtain ⟨r₀, hr₀⟩ := not_frequently_isOfFinOrder hg hW hγ' e' he' hL' ⟨hD', hP.2⟩ hP0 hP1
  refine ⟨max r₀ 2, fun r hr A hA => ?_⟩
  have h4 : 2 ≤ orderOf (A ^ 4) := by
    rw [← (hA.pow (a := 4) (by omega) rfl).eq_orderOf]
    omega
  obtain ⟨hex, hfin⟩ := hrep A h4
  refine ⟨hex, fun ρ hρ hρfin => ?_⟩
  obtain ⟨ρ', hρ', hρ'fin⟩ := hfin ρ hρ hρfin
  exact hr₀ r ((le_max_left _ _).trans hr) A hA ρ' hρ' hρ'fin

end Canon.QuantumRep

end
