import Canon.Bridge.Proofs.Casson.AdditiveRokhlin
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Lemmas.Manifold3.RokhlinDiffeomorph
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin.Proofs.TauFour
import Canon.WRT.KirbyMelvin.Statements

/-!
# The invariant of level four of homology spheres: proof

The theorem of Kirby and Melvin for integral homology spheres, proved.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- The theorem of Kirby and Melvin on integral homology spheres at level four.

Route: the source quotes Kirby and Melvin. The homology sphere has a diffeomorphic copy in the other
part of the library, where `Canon.wrt_four_eq_neg_one_pow_rokhlin_proved` evaluates the invariant. The copy is
surgery on a framed link with even framings
(`Canon.SpatialFramedLink.exists_related_even_framings`), at a primitive sixteenth root of unity
such a link has the value `(-1)` to an eighth of the signature
(`Canon.SpatialFramedLink.isWRTValue_four_iff_of_hasRokhlinValue`), and by Kirby's theorem
(`Canon.SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent`) every surgery link of the
manifold has this value. The Rokhlin invariant modulo two of a spin filling is the parity of the
Casson invariant
(`Canon.existsUnique_cassonInvariant_proved`, `Casson.isRokhlinInvariantMod2_iff_of_agree`), which
is that of the even unimodular presentation
(`Canon.IsCassonInvariant.intCast_eq_rokhlin`), and diffeomorphisms carry both relations
(`Manifold3.IsRokhlinInvariantMod2.of_diffeomorph`, `WRT.IsValue.of_diffeomorphic`).
Departure: Kirby and Melvin sum over the spin structures, given by characteristic sublinks, with the
Arf invariants of these; no such sum and no Arf invariant is used here. -/
theorem isValue_four_iff_of_isIntegralHomologySphere_proved (M : Type*) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hM : Manifold3.IsIntegralHomologySphere (𝓡∂ 3) M)
    (o : Manifold.Orientation (𝓡∂ 3) M) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = Complex.I) :
    (∃! c : ZMod 2, Manifold3.IsRokhlinInvariantMod2 o c) ∧
      ∀ c : ZMod 2, Manifold3.IsRokhlinInvariantMod2 o c →
        ∀ t : ℂ, IsValue 4 A M o t ↔ t = (-1) ^ c.val := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  let B := BordismB.ClosedOrientedManifold.ofOther T.toClosedOrientedManifold
  have hT : Manifold3.IsIntegralHomologySphere (𝓡 3) B.carrier :=
    T.isIntegralHomologySphere_ofOther
  have := T.isIntegralHomologySphere.connectedSpace
  have : ConnectedSpace B.carrier := this
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_cassonInvariant_proved.2
  obtain ⟨μ, hμ⟩ := Canon.ClosedOrientedManifold.exists_isRokhlinInvariant
    (M := T.toClosedOrientedManifold) T.isIntegralHomologySphere
  have hc : ∀ c : ZMod 2, Manifold3.IsRokhlinInvariantMod2 o c ↔ c = μ := fun c => by
    rw [← hf.intCast_eq_rokhlin hμ]
    have h := Casson.isRokhlinInvariantMod2_iff_of_agree (lam := Casson.toOurs f) hf
      (fun _ _ => rfl) B.orientation hT c
    exact ⟨fun hc => h.1 (hc.of_diffeomorph hT hΦ.diffeomorph_symm),
      fun hc => (h.2 hc).of_diffeomorph hM hΦ⟩
  refine ⟨⟨μ, (hc μ).2 rfl, fun c => (hc c).1⟩, fun c hcM t => ?_⟩
  obtain rfl := (hc c).1 hcM
  have h4 : ((-A : ℂˣ) : ℂ) ^ 4 = Complex.I := by
    rw [Units.val_neg, neg_pow, hA]
    norm_num
  have h16 : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * 4) := by
    have h8 : ¬((-A : ℂˣ) : ℂ) ^ 2 ^ 3 = 1 := by
      rw [show 2 ^ 3 = 4 * 2 from rfl, pow_mul, h4, Complex.I_sq]
      norm_num
    have h : ((-A : ℂˣ) : ℂ) ^ 2 ^ (3 + 1) = 1 := by
      rw [show 2 ^ (3 + 1) = 4 * 4 from rfl, pow_mul, h4, Complex.I_pow_four]
    exact IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow h8 h)
  have key : ∀ s, IsValue 4 (-(-A)) B.carrier B.orientation s → s = (-1) ^ c.val := fun s hs => by
    exact (((Canon.wrt_four_eq_neg_one_pow_rokhlin_proved _ T.isIntegralHomologySphere _ h4).2
      c hμ) s).1 (hs.isWRTInvariant (by norm_num) h16)
  refine ⟨fun h => key t (by rw [neg_neg]; exact h.of_diffeomorphic ⟨Φ, hΦ⟩), ?_⟩
  rintro rfl
  obtain ⟨s, hs, -⟩ := existsUnique_isValue (a := -A)
    (Or.inr ⟨by norm_num, h16⟩) B
  rw [← key s hs]
  rw [neg_neg] at hs
  exact hs.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩

end WRT

end
