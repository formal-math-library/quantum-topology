/-
The Kauffman polynomial and the quantum invariant of the symplectic series: proof.
-/
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.MixedLemmas.YangBaxter.Eigenvalues
import Canon.Lemmas.MixedLemmas.YangBaxter.KauffmanForm
import Canon.Lemmas.MixedLemmas.YangBaxter.LinkValue
import Canon.Lemmas.MixedLemmas.YangBaxter.SphereDiagram
import Canon.Lemmas.MixedLemmas.YangBaxter.UniversalBraiding
import Canon.Lemmas.YangBaxter.VectorKauffman
import Canon.YangBaxter.VectorRep.Statements.Symplectic.Statements

/-!
# The Kauffman polynomial and the quantum invariant of `sp_{2N}`: proof
-/

open scoped Kronecker Manifold

open LaurentPolynomial

namespace YangBaxter

/-- The quantum invariant of a framed link for the quantum group of `sp_{2N}`, every component
being coloured by the vector representation, is up to a sign the quantum dimension times the value
of the Dubrovnik form of the Kauffman polynomial at `a = -q ^ (2 N + 1)`, `z = q - q⁻¹`.  For
complex `q`, roots of unity among them, the state sum of the closed formula for the braiding
has the same value.

Route: comparison through closed braids.  The Dubrovnik form and the Kauffman polynomial exist
(`LinkPoly.exists_isDubrovnik`, `LinkPoly.exists_isKauffmanF`).

The closed formula for the braiding commutes with the quantum group
(`MixedLemmas.VectorRep.vectorBraiding_mul_pairMatrix`) and acts as the universal R-matrix does on
the products with a vector of highest weight.  These two properties characterise the braiding
(`QuantumGroup.IsBraiding.unique`), so the formula is the braiding of the vector representation in
a rescaled basis (`MixedLemmas.VectorRep.exists_braiding_mul_eq`); its eigenvalues come from the
cubic relation and from eigenvectors
(`MixedLemmas.VectorRep.mem_spectrum_vectorBraiding_iff`).  Every framed link is a closed braid
(`Knot.IntFramedLink.exists_isFramedClosure`); the quantum invariant does not depend on the braid
(`QuantumInvariant.IsLinkValue.unique`), and it is the state sum of the formula
(`MixedLemmas.VectorRep.isLinkValue_iff`).

Multiplied by a fourth root of unity that depends on the diagram, the Dubrovnik form becomes
Kauffman's invariant of regular isotopy with parameters `i a` and `-i z`
(`LinkPoly.IsDubrovnik.isKauffmanLambda_twist`), which on closure diagrams is a Markov family on
the Birman–Murakami–Wenzl algebras
(`BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda`); by uniqueness
(`BMWAlgebraB.IsMarkovFamily.ext_of_isUnit`) it is the family of the weighted traces of the
braiding of the vector representation (`BMW.exists_isVector`, `BMW.Datum.isMarkovFamily`), which
gives the formula on the closure diagram of a braid word
(`MixedLemmas.VectorRep.vectorFramedInvariant_eq_of_isDubrovnik`).  A diagram whose blackboard
framing is that of the link and the closure diagram of the word are joined by Reidemeister moves
(`Diagram.PD.IsDiagramOf.planarChain`) and have the same writhe, an invariant of the framed link
(`MixedLemmas.VectorRep.writhe_eq_sum_linkingMatrix`,
`Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_framed_equivalent`); so the Dubrovnik form takes
the same value on both (`LinkPoly.IsDubrovnikF.eq_of_planarChain`).  The assembly is
`MixedLemmas.VectorRep.vectorFramedInvariant_eq_of_isFramedDiagramOfSphere` for links in the
3-sphere and `YangBaxter.vectorFramedInvariant_symplectic_eq_of_isDubrovnik` for complex `q`.

Kauffman's invariant of regular isotopy is unique on planar diagrams
(`LinkPoly.IsKauffmanLambda.eq_of_isPlanar`).  With the same fourth roots of unity this gives the
uniqueness of the Dubrovnik form (`MixedLemmas.VectorRep.eq_of_isDubrovnik`) and its relation to the
Kauffman polynomial (`MixedLemmas.VectorRep.zpow_writhe_mul_eq_of_isKauffmanF`).
Departure: where the factor `1 + (a - a⁻¹) / z` is zero there is no Markov trace to compare
with, and both sides are shown to be zero (`YangBaxter.vectorFramedInvariant_eq_zero`). -/
theorem vectorFramedInvariant_symplectic_eq_dubrovnik_proved :
    (∃ Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ) ∧
    (∃ K : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) K) ∧
    ∀ Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ →
      (∀ (N : ℕ) (F : Type*) [Field F] (s q : Fˣ), 1 ≤ N → ¬ IsOfFinOrder s →
        s ^ (ClassicalSeries.C.cartanDatum N).index = q →
        (∀ a z : Fˣ, (a : F) = -(q : F) ^ (2 * N + 1) → (z : F) = (q : F) - (q : F)⁻¹ →
          ∀ (m : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
            (P : Diagram.PD) (o : P.Orientation) (x : F), 1 ≤ m →
            P.IsFramedDiagramOfSphere o (fun c => P.linking o c c) L →
            (QuantumInvariant.IsLinkValue (ClassicalSeries.C.cartanDatum N) s L
                (fun _ i => if (i : ℕ) = 0 then 1 else 0) x ↔
              x = (-1) ^ (m + P.numCrossings) * (1 + ((a : F) - (a : F)⁻¹) / (z : F)) *
                eval₂ (eval₂ (Int.castRingHom F) z) a (Λ P))) ∧
        ∃ (π : QuantumGroup.Uq F (s ^ (ClassicalSeries.C.cartanDatum N).index)
              (QuantumGroup.RootDatum.rootLattice (ClassicalSeries.C.cartanDatum N)) →ₐ[F]
              Matrix (Fin (2 * N)) (Fin (2 * N)) F) (g : Matrix (Fin (2 * N)) (Fin (2 * N)) F),
          ClassicalSeries.C.IsVectorRepresentation N _ π ∧ IsUnit g ∧
            ∀ w, (ClassicalSeries.C.cartanDatum N).IsLongestWord w →
              QuantumGroup.braiding (ClassicalSeries.C.cartanDatum N) s π π w * g ⊗ₖ g =
                g ⊗ₖ g * vectorBraiding (-1) (2 * N) (q : F) ∧
              ∀ x : F,
                x ∈ spectrum F
                    (QuantumGroup.braiding (ClassicalSeries.C.cartanDatum N) s π π w) ↔
                  x = q ∨ N ≠ 1 ∧ x = -(q : F)⁻¹ ∨ x = -((q : F) ^ (2 * N + 1))⁻¹) ∧
      (∀ (N : ℕ) (q a z : ℂˣ), 1 ≤ N → (a : ℂ) = -(q : ℂ) ^ (2 * N + 1) →
        (z : ℂ) = (q : ℂ) - (q : ℂ)⁻¹ →
        ∀ (m : ℕ) (L K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
          (P : Diagram.PD) (o : P.Orientation) (D : Diagram.PlaneDiagram m)
          (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          1 ≤ m → P.Presents o D → D.IsBlackboardProjectionOf K → K.Equivalent L →
          Braid.IsBlackboardClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
          vectorFramedInvariant (-1) (2 * N) (q : ℂ) n w =
            (-1) ^ (m + P.numCrossings) * (1 + ((a : ℂ) - (a : ℂ)⁻¹) / (z : ℂ)) *
              eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P)) ∧
      ∀ (m : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (P : Diagram.PD) (o : P.Orientation), 1 ≤ m → P.IsDiagramOfSphere o L →
        (∀ Λ' : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹],
          LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ' → Λ' P = Λ P) ∧
        ∀ K : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
          LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) K →
          ∀ a z a' z' : ℂˣ, (a' : ℂ) = Complex.I * a → (z' : ℂ) = -Complex.I * z →
            (a : ℂ) ^ (-P.writhe o) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P) =
              (-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z') a' (K ⟨P, o⟩) := by
  have hz (y : ℤ[T;T⁻¹][T;T⁻¹]) : C (T 1) * (C (T (-1)) * y) = y := by
    rw [← mul_assoc, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one, one_mul]
  refine ⟨LinkPoly.exists_isDubrovnik _ _ _ (hz _), LinkPoly.exists_isKauffmanF _ _
    (C (T (-1)) * _ - 1) (by rw [sub_add_cancel, hz]), fun Λ hΛ => ⟨?_, ?_, ?_⟩⟩
  · rintro N F _ s q hN hs rfl
    refine ⟨fun a z ha hz m L P o x hm hP => ?_, ?_⟩
    · obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
      have hr : (((⟨0, by change 0 < 2 * N; omega⟩ : Fin (ClassicalSeries.C.dim N)).rev.rev :
          Fin (ClassicalSeries.C.dim N)) : ℕ) = 0 := by rw [Fin.rev_rev]
      have h := MixedLemmas.VectorRep.isLinkValue_iff (S := .C) (by decide) hN hs hw hr x
      rw [MixedLemmas.VectorRep.coordinate_C hr, show ClassicalSeries.C.scale = 1 from rfl,
        pow_one] at h
      exact h.trans (by
        rw [← MixedLemmas.VectorRep.vectorFramedInvariant_eq_of_isFramedDiagramOfSphere hΛ ha hz hm
          hw hP]
        rfl)
    · have hs' := QuantumInvariant.pow_index_pow_ne_one (ClassicalSeries.C.cartanDatum N) s
        (ClassicalSeries.isFiniteType_cartanDatum (by decide) hN) hs
      obtain ⟨π, g, hπ, hg, h⟩ := MixedLemmas.VectorRep.exists_braiding_mul_eq (S := .C) hN hs'
        (by decide)
      rw [show ClassicalSeries.C.scale = 1 from rfl, pow_one] at h
      exact ⟨π, g, hπ, hg, fun w hw => ⟨h w hw, fun x =>
        (Set.ext_iff.1 (MixedLemmas.VectorRep.spectrum_eq_of_mul_kronecker_eq hg (h w hw)) x).trans
          (MixedLemmas.VectorRep.mem_spectrum_vectorBraiding_iff hN (Units.ne_zero _)
            (sub_ne_zero.2 fun h => hs' 2 two_ne_zero (Units.ext h)))⟩⟩
  · intro N q a z _ ha hz m L K P o D n w hm hP hD hKL hcl
    exact vectorFramedInvariant_symplectic_eq_of_isDubrovnik hΛ N q a z ha hz hm hP hD hKL hcl
  · exact fun m L P o hm hP => ⟨fun Λ' hΛ' => MixedLemmas.VectorRep.eq_of_isDubrovnik hΛ' hΛ hm hP,
      fun K hK a z a' z' ha hz =>
        MixedLemmas.VectorRep.zpow_writhe_mul_eq_of_isKauffmanF hΛ hK ha hz hm hP⟩

end YangBaxter
