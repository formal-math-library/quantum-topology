import Canon.Other.Proofs.Lemmas.Manifold.Double.Existence
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoublePresentation
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.BarycentricInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.BoundaryValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ClosedValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ColouringSumBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Instances
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LevelVertexFamily
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MultiplicativeValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.OrderedComplex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.WordBracket
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Double
import Canon.Other.Proofs.Manifold.EulerCharacteristic
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum
import Canon.Other.Proofs.QuantumInvariant.WRT.DisjointUnion

/-!
# Turaev–Viro invariants and Reshetikhin–Turaev invariants of doubles: proof
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Canon

open LinkDiagram (so3Eta)
open RobertsDouble TruncatedGluing SlicedTangle

/-- For odd `r ≥ 3` the number `η_r = 2 sin (2π/r) / √r` is the invariant of the 3-sphere; a
compact oriented 3-manifold has a double and a partially ideal triangulation, and the state sum of
each triangulation is `η_r^(-χ(M))` times the invariant of every double.

Route: Roberts' chain mail, on each component of `M` (`so3TuraevViroSum_eq_of_connected`). Two
barycentric subdivisions keep the sum, by the identities of the elementary moves in `PSU(2)` at
odd level (`RobertsDouble.hasMoveIdentities_of_odd`), and reach the gluing of an ordered complex
with ideal vertices (`GluedTriangulation.exists_orderedComplex`). Its chain mail has the spin
network sum as even Kirby bracket, by that category and a change of root
(`RobertsDouble.bracketEval_word_eq_sum`, `Sl2Level.colouringSum_integer_eq_bracketEval`), and
presents the double beside split unknots framed zero (`TruncatedGluing.exists_presentation`), so
Kirby's theorem compares the values (`RobertsDouble.so3TuraevViroSum_eq_mul_of_presentation`); for
a closed component, whose double is the component and its reverse, this is
`RobertsDouble.so3TuraevViroSum_eq_of_boundary_empty`. Triangulations and doubles exist by
`nonempty_gluedTriangulation` and `exists_isDouble`. Departures: the chain mail is drawn on the
complex, not on the given gluing; homeomorphic manifolds are made diffeomorphic. -/
theorem so3TuraevViroSum_eq_rtInvariant_double_proved (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (o : ManifoldOrientation (𝓡∂ 3) M) (r : ℕ) (hr : 3 ≤ r) (hodd : Odd r)
    (q : ℂˣ) (hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r)) (a : ℂˣ)
    (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / r)) :
    (∀ S : ClosedOrientedManifold 3, Nonempty (S.carrier ≃ₜ SphereThree) →
      ∀ x, S.IsSO3RTInvariant r a x ↔
        x = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)) ∧
    Nonempty (GluedTriangulation M) ∧
    (∃ D : ClosedOrientedManifold 3, IsDouble o D.orientation) ∧
    ∀ D : ClosedOrientedManifold 3, IsDouble o D.orientation →
      ∃ x, D.IsMultiplicativeSO3RTInvariant r a x ∧ ∀ y, D.IsMultiplicativeSO3RTInvariant r a y →
        ∀ T : GluedTriangulation M,
          T.so3TuraevViroSum r q =
            ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^
              (-eulerCharacteristic M) * y := by
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * r) := by
    rw [ha, show (Real.pi : ℂ) * Complex.I / r = 2 * Real.pi * Complex.I / (2 * r : ℕ) by
      push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  have hqa : q = a ^ 2 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, ha, hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring)
  have hηval := LinkDiagram.so3Eta_of_eq_exp ha
  have hη : so3Eta r a ≠ 0 := LinkDiagram.eta_ne_zero hprim hr
  refine ⟨fun S ⟨e⟩ x => hηval ▸
      ClosedOrientedManifold.isSO3RTInvariant_iff_of_homeomorph_sphere hr hodd hprim e,
    nonempty_gluedTriangulation M, exists_isDouble M o, fun D hD => ?_⟩
  obtain ⟨x, hx, huniq⟩ :=
    D.existsUnique_isMultiplicativeSO3RTInvariant hr hodd hprim
  refine ⟨x, hx, fun y hy T => ?_⟩
  rw [← hηval]
  have hF := fun X : ClosedOrientedManifold 3 =>
    X.existsUnique_isMultiplicativeSO3RTInvariant hr hodd hprim
  choose F hF using hF
  have hχ : ∀ (N : Type) [TopologicalSpace N] (T : GluedTriangulation N),
      -eulerCharacteristic N = T.defectExponent := fun N _ T => by
    rw [T.eulerCharacteristic_eq, GluedTriangulation.defectExponent,
      Nat.card_eq_fintype_card (α := T.Tetrahedron)]
    ring
  rw [hχ M T, show y = F D from (hF D).2 y hy, hqa]
  refine so3TuraevViroSum_eq_of_connected hη F
    (fun X hX => haveI := hX; (hF X).1.eq_one_of_isEmpty)
    (fun X Y Z e => ((hF X).2 _ ((hF Y).1.disjointUnion (hF Z).1 e)).symm) ?_ M o hD T
  intro M _ _ _ _ _ _ o D hD T
  obtain ⟨k, hr2, hk⟩ : ∃ k, k + 2 = r ∧ Odd k := ⟨r - 2, by omega, by
    obtain ⟨m, rfl⟩ := hodd; exact ⟨m - 1, by omega⟩⟩
  have hmoves : HasMoveIdentities r (a ^ 2) (so3TuraevViroEta r (a ^ 2) ^ 2)⁻¹ := by
    refine hasMoveIdentities_of_odd hodd hr ?_
    rw [Units.val_pow_eq_pow_val]
    exact (hprim.pow (by omega) rfl).pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  let s : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * (k + 2) : ℕ)))
    (Complex.exp_ne_zero _)
  have hs : IsPrimitiveRoot (s : ℂ) (4 * (k + 2)) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hs2 : s ^ 2 = Sl2Level.param k := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Sl2Level.val_param, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring)
  obtain ⟨n, S, I, hlink, hI, T', hT', hsame⟩ := T.exists_orderedComplex o
  have hdefect : T'.defectExponent = T.defectExponent := (hχ M T').symm.trans (hχ M T)
  rw [← hsame r (a ^ 2) hmoves (by rw [so3TuraevViroEta_sq_unit]; exact hη), ← hdefect]
  have hsum : ∀ (m : ℕ) (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m),
      bracketEval a ((ChainMail.word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
          SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket r) *
        (so3Eta r a ^ 2) ^ Fintype.card (S.Simplex 2) =
          ∑ c ∈ T'.so3AdmissibleColorings r, T'.spinNetworkTerm (a ^ 2) c := by
    intro m lab
    subst hr2
    have : Fintype (SimpleClass (Sl2Level.integer k).prop.FullSubcategory) :=
      Fintype.ofEquiv _ (Sl2Level.integerClassEquiv k)
    have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ
      (C := (Sl2Level.integer k).prop.FullSubcategory)
    refine bracketEval_word_eq_sum S lab hk hs hs2 hprim T' (fun hd =>
        Sl2Level.colouringSum_integer_eq_bracketEval hk hs2 _ hd) ?_
    rw [hs2]
    convert sum_simplicialInvariant_rep_eq_sum_spinNetworkTerm S T' hT'
  rcases ((𝓡∂ 3).boundary M).eq_empty_or_nonempty with hb | hb
  · obtain rfl := eq_empty_of_boundary_eq_empty hT' hlink hb
    exact so3TuraevViroSum_eq_of_boundary_empty hD hb hlink hT' hr hodd hprim
      (fun m lab _ _ => hsum m lab) (hF D).1
  · have : ConnectedSpace D.carrier := hD.connectedSpace hb
    obtain ⟨x, hx⟩ := D.exists_isSO3RTInvariant hr hodd hprim
    rw [← (hF D).2 x (.of_isSO3RTInvariant hx)]
    exact so3TuraevViroSum_eq_mul_of_presentation hr hodd hprim hT' hlink hsum D
      (fun A D' hA hDD => exists_presentation hI hlink hb T' hT' hD hA hDD) hx

end Canon

end
