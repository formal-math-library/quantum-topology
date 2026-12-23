import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transfer
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.WordValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue

/-!
# The state sum from a presentation by the chain mail

If the chain mail of a complex has the values of a framed link followed by split unknots framed
zero, and its even Kirby bracket is the spin network sum of a triangulation with the same edges
and triangles, the `SO(3)` state sum of that triangulation is a power of `η'_r` times the value of
that link.

## Main results

* `Canon.RobertsDouble.so3TuraevViroSum_eq_of_presentation`
-/

noncomputable section

namespace Canon

open LinkDiagram (so3Eta)

namespace RobertsDouble

open SlicedTangle ChainMail

variable {V : Type*} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V) {m : ℕ}
  (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m)

/-- If each split unknot framed zero divides `⟨·⟩'_r` by `η'_r`, then so do `j` of them `j`
times. -/
theorem isSO3RTValue_flatUnknots {r : ℕ} {a : ℂˣ}
    (hsplit : ∀ {A B : SpatialFramedLink} {x : ℂ}, A.IsSplitUnion CircleFraming.flatUnknot B →
      A.IsSO3RTValue r a x → B.IsSO3RTValue r a (x / so3Eta r a))
    (Q : ℕ → SpatialFramedLink) {x : ℂ} (h0 : (Q 0).IsSO3RTValue r a x) :
    ∀ {j : ℕ}, (∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) →
      (Q j).IsSO3RTValue r a (x / so3Eta r a ^ j)
  | 0, _ => by simpa using h0
  | j + 1, h => by
    simpa [pow_succ, div_div] using hsplit (h j j.lt_succ_self)
      (isSO3RTValue_flatUnknots hsplit Q h0 fun i hi => h i (hi.trans j.lt_succ_self))

/-- The state sum of a triangulation `T` with the edges and faces of `S` is
`η'_r ^ (2 v + 2 t - e - 1 - j)` times the value of `Q 0`, when the chain mail of `S` has the
values of `Q j`, which is `Q 0` with `j` split unknots framed zero, and its bracket is the spin
network sum of `T`. -/
theorem so3TuraevViroSum_eq_of_presentation {r : ℕ} {q a : ℂˣ} (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hq : q = a ^ 2)
    {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)
    (he : Fintype.card (S.Simplex 1) = Nat.card T.Edge)
    (hf : Fintype.card (S.Simplex 2) = 2 * Nat.card T.Tetrahedron)
    {L : SpatialFramedLink}
    (hL : (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L)
    (hsum : bracketEval a ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket r) *
      (so3Eta r a ^ 2) ^ Fintype.card (S.Simplex 2) =
        ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c)
    (hsplit : ∀ {A B : SpatialFramedLink} {x : ℂ}, A.IsSplitUnion CircleFraming.flatUnknot B →
      A.IsSO3RTValue r a x → B.IsSO3RTValue r a (x / so3Eta r a))
    (Q : ℕ → SpatialFramedLink) {j : ℕ}
    (hQ : ∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1)))
    {x : ℂ} (h0 : (Q 0).IsSO3RTValue r a x)
    (hsame : ∀ y, L.IsSO3RTValue r a y ↔ (Q j).IsSO3RTValue r a y) :
    T.so3TuraevViroSum r q = so3Eta r a ^ (2 * (T.numInteriorVertices : ℤ) +
      2 * Nat.card T.Tetrahedron - Nat.card T.Edge - 1 - j) * x := by
  have h₁ := isSO3RTValue_word S lab hr ha hL hsum
  have h₂ := (hsame _).2 (isSO3RTValue_flatUnknots hsplit Q h0 hQ)
  obtain ⟨D, hD, h₁⟩ := h₁
  obtain ⟨D', hD', h₂⟩ := h₂
  have hη : so3Eta r a ≠ 0 := LinkDiagram.eta_ne_zero ha hr
  have h : so3Eta r a ^ ((1 + Fintype.card (S.Simplex 1) : ℤ) - Fintype.card (S.Simplex 2)) *
      (∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c) = x / so3Eta r a ^ j := by
    rw [h₁, h₂, hD.so3RTValue_eq hD' (SpatialFramedLink.isIsotopicUnoriented_refl L)]
  subst hq
  rw [GluedTriangulation.so3TuraevViroSum, so3TuraevViroEta_sq_unit,
    eq_div_iff_mul_eq (zpow_ne_zero _ hη) |>.2 ((mul_comm _ _).trans h), he, hf]
  rw [← zpow_natCast, ← zpow_natCast (so3Eta r a) j, div_div, ← zpow_add₀ hη,
    mul_div_left_comm, ← zpow_sub₀ hη, mul_comm]
  congr 2
  push_cast
  ring

end RobertsDouble

end Canon

end
