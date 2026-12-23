import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Formal
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Global
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.ThickeningHom
import Canon.QuantumRep.AsymptoticFaithfulness.Statements

/-!
# Asymptotic faithfulness: proofs

The theorem of Freedman, Walker and Wang for closed connected surfaces, and the local form of
Charles and Marché for all closed surfaces.

## Main results

* `QuantumRep.asymptotic_faithfulness_proved`
* `QuantumRep.eventually_rep_ne_one_of_formal_skein_moved_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Skein.OtherBridge

/-- **Theorem of Freedman, Walker and Wang.**

Route: the source detects a class outside the centre by a moved simple closed curve and the
operators of that curve.  Here a class is compared through characters, so that neither the pants
decomposition of the source's Lemma 4.1 nor the generation of the mapping class group by Dehn twists
is used.  A class fixing the skein algebra at the formal parameter keeps every character in
`SL(2, ℂ)` (`Canon.QuantumRep.fixesCharacters_of_forall_map_eq`), and then is central
(`Canon.QuantumRep.IsCharacterFixing.mem_center`, with `Canon.Baer.isSmoothlyIsotopicToId_of_inner`
for inner classes).  Any other class moves a generic skein by one that pairs non-trivially in space
(`Canon.QuantumRep.exists_isPairingSeparated_moved`, resting on the basis theorem
`Canon.SkeinAlgebra.free`), hence by one outside the radical at all large levels
(`QuantumRep.AsymptoticFaithfulness.notMem_radical_of_pairing_ne_zero`).  A central class is an
involution keeping characters (`Canon.QuantumRep.isCharacterFixing_of_mem_center_closed`), so it
fixes every skein algebra (`Canon.SkeinAlgebra.map_eq_self_of_involutive`).  The centre, which the
source quotes, is `Surface.ClosedOriented.center_mod`. -/
theorem asymptotic_faithfulness_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : Surface.ClosedOriented S g) :
    (∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ φ ∈ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)),
        rep Sg.orientation ∅ A 0 0 φ = 1) ∧
    (∀ h : Surface.Mod Sg.orientation (∅ : Set S),
      h ∉ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) →
        ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
          rep Sg.orientation ∅ A 0 0 h ≠ 1) ∧
    (∀ 𝒜 : Set ℂˣ, 𝒜.Infinite → (∀ A ∈ 𝒜, ∃ r : ℕ, 3 ≤ r ∧ IsPrimitiveRoot A (4 * r)) →
      ∀ φ : Surface.Mod Sg.orientation (∅ : Set S),
        (∀ A ∈ 𝒜, rep Sg.orientation ∅ A 0 0 φ = 1) ↔
          φ ∈ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S))) ∧
    (g = 0 ∨ 3 ≤ g → Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) = ⊥) ∧
    (g = 1 ∨ g = 2 →
      (∃ ι : Surface.Mod Sg.orientation (∅ : Set S), Surface.IsHyperellipticInvolution Sg ι) ∧
      ∀ ι : Surface.Mod Sg.orientation (∅ : Set S), Surface.IsHyperellipticInvolution Sg ι →
        orderOf ι = 2 ∧
          Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) = Subgroup.zpowers ι) :=
  AsymptoticFaithfulness.asymptotic_faithfulness_of_hom
    (fun T a => exists_thickening_hom T ℂ a) Sg

-- Further imports change the instances found for the charts and the smooth structure of `ℝ`;
-- with these two preferred the statement below elaborates as in the statements file.
attribute [local instance 2000] chartedSpaceSelf ContMDiffAdd.toIsManifold in
/-- **Asymptotic faithfulness, local form.**

Route: the source derives this from its asymptotics of curve operators, Theorems 1.3 and 1.4, and
refers to Marché and Narimannejad for details.  Neither theorem is used.  A skein moved at the
formal parameter lifts to a moved generic skein
(`Canon.SkeinAlgebra.exists_generic_ne_zero_of_moved`), one of whose differences pairs
non-trivially in space (`Canon.QuantumRep.exists_isPairingSeparated_moved`, resting on the basis
theorem `Canon.SkeinAlgebra.free` and on
`Canon.LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero`); specialised at a root of large
order it lies outside the radical
(`QuantumRep.AsymptoticFaithfulness.notMem_radical_of_pairing_ne_zero`). -/
theorem eventually_rep_ne_one_of_formal_skein_moved_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [CompactSpace S] [T2Space S] [BoundarylessManifold I S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (f : Surface.diffeoGroup o (∅ : Set S))
    (hf : ∃ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) (PowerSeries ℂ) Skein.formalParameter L'
        ≠ Skein.SkeinModule.mk (Skein.thickenedOrientation o) (PowerSeries ℂ)
          Skein.formalParameter L) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      rep o ∅ (-(Circle.toUnits (Circle.exp (Real.pi / (2 * k))))) 0 0
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ≠ 1 :=
  AsymptoticFaithfulness.eventually_rep_ne_one_of_hom
    (fun T R _ A => exists_thickening_hom T R A) hE o f hf

end QuantumRep
