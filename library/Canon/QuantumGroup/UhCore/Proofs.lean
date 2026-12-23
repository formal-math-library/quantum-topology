/-
The invariant of integral homology spheres given by the core subalgebra `X_h` of the quantum
group over `ℂ⟦√h⟧`: proof.
-/
import Canon.QuantumGroup.UhCore.Statements
import Canon.Bridge.Proofs.QuantumGroup.Formal.TangleInvariant
import Canon.Bridge.Proofs.QuantumGroup.Formal.Twist
import Canon.Bridge.Proofs.Surgery.ClosurePresentation
import Canon.Bridge.Proofs.Hennings.ClosurePresentation
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.UniversalInvariant.Proofs

/-!
# Proof of the invariant `J_M` of integral homology spheres from the core subalgebra

The submodule `X_h` is the core subalgebra of the other part of the library read in `U_√h`; universal
invariants, twist forms and surgery presentations correspond, so the invariant of the other
part of the library is the common value of the tensor products of twist forms at all the presentations of one
manifold.
-/

noncomputable section

open scoped Manifold ContDiff
open PowerSeries Metric Canon.FormalQuantumGroup

namespace QuantumGroup

namespace UhSqrt

open Bridge.UhFormal

/-- **The invariant `J_M` of integral homology spheres from the core subalgebra `X_h`** (Habiro
and Lê).

Route: core axioms (Theorem 4.9): `Bridge.UhFormal.isCoreSubalgebra`; independence of the word:
`Bridge.UhFormal.coreSubalgebra_eq`; twist forms: `Bridge.UhFormal.exists_twistForms`;
invariants of bottom tangles (Proposition 2.23):
`Bridge.UhFormal.bottomTangleInvariant_mem_range`; surgery along closures:
`Diagram.Sliced.IsClosureLink.exists_isFramedPresentation`; a presentation of every homology
sphere: `Manifold3.IsIntegralHomologySphere.exists_isClosureLink_isSurgery`; invariance
(Theorem 2.22): `Canon.FormalQuantumGroup.exists_coreInvariant_proved`. Departures: the invariant
of a bottom tangle is put into the core by moving beads, not through generation by the Borromean
tangle; invariance is not taken from the refined Fenn–Rourke calculus but from the values at roots
of unity and Kirby's theorem. -/
theorem exists_isCoreSubalgebra_and_twistForm_invariant_proved {I : Type} [Fintype I]
    [DecidableEq I] (C : CartanDatum I) (hC : C.IsSimple) (w : List I) (hw : C.IsLongestWord w) :
    let t : ℂ⟦X⟧ := (2⁻¹ : ℚ) • (X : ℂ⟦X⟧)
    let S : UhSqrt ℂ C →ₗ[ℂ⟦X⟧] UhSqrt ℂ C := UhB.antipode ℂ C t
    let R : Hadic.completedTensor ℂ (UhSqrt ℂ C) (UhSqrt ℂ C) := UhB.rMatrixOp ℂ C t hC.1 w
    let g : UhSqrt ℂ C := (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)
    ∃ B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C),
      Subalgebra.toSubmodule B = coreSubmodule ℂ C w ∧
      (∀ w' : List I, C.IsLongestWord w' → coreSubmodule ℂ C w' = coreSubmodule ℂ C w) ∧
      ∃ (hB : Hadic.IsCoreSubalgebra ℂ (UhB.comul ℂ C t) S R g B) (Tp Tm : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧),
        (∀ {ι : Type} (c' c'' : ι → B),
          Hadic.IsClaspPresentation ℂ S R B c' c'' →
          ∀ T : B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧,
            (Hadic.IsTwistForm ℂ hB c' c'' 1 T ↔ T = Tp) ∧
              (Hadic.IsTwistForm ℂ hB c' c'' (-1) T ↔ T = Tm)) ∧
        (∀ (n : ℕ) (d : List (List Diagram.Elementary)),
          Diagram.Sliced.IsBottomTangle d n → Diagram.Sliced.bottomLinkingMatrix d n = 0 →
          Hadic.bottomTangleInvariant ℂ S R g d n ∈
            LinearMap.range (Hadic.completedPowerMap ℂ n B.val.toLinearMap)) ∧
        (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
          (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
          [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M'),
          Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          Manifold3.IsIntegralHomologySphere (𝓡 3) M' → o.Diffeomorphic o' →
          ∀ (n n' : ℕ) (d d' : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
            (ε' : Fin n' → ℤˣ)
            (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
            (K' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'),
            Diagram.Sliced.IsBottomTangle d n → Diagram.Sliced.bottomLinkingMatrix d n = 0 →
            Diagram.Sliced.IsClosureLink d n K →
            Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o →
            Diagram.Sliced.IsBottomTangle d' n' →
            Diagram.Sliced.bottomLinkingMatrix d' n' = 0 →
            Diagram.Sliced.IsClosureLink d' n' K' →
            Kirby.IsSurgery { toLink := K'.toLink, framing := fun i => (ε' i : ℤ) } M' o' →
            ∀ (z : Hadic.completedPower ℂ B n) (z' : Hadic.completedPower ℂ B n'),
              Hadic.completedPowerMap ℂ n B.val.toLinearMap z =
                Hadic.bottomTangleInvariant ℂ S R g d n →
              Hadic.completedPowerMap ℂ n' B.val.toLinearMap z' =
                Hadic.bottomTangleInvariant ℂ S R g d' n' →
              Hadic.completedPowerForm ℂ (fun i => if ε i = 1 then Tp else Tm) z =
                Hadic.completedPowerForm ℂ (fun i => if ε' i = 1 then Tp else Tm) z') ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          ∃ (n : ℕ) (d : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
            (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            Diagram.Sliced.IsBottomTangle d n ∧ Diagram.Sliced.bottomLinkingMatrix d n = 0 ∧
            Diagram.Sliced.IsClosureLink d n K ∧
            Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o := by
  intro t S R g
  have h := isStandardData_toOther (k := ℂ) hC hw
  have hR := (square_rMatrixOp hC.1 h).trans (coe_rootRMatrix h)
  obtain ⟨hmem, -, J, -, hJ⟩ := exists_coreInvariant_proved C.toOther (C.isSimple_toOther hC) hC.2.2
    (scaling ℂ C) fun i => scaling_val ℂ C i
  obtain ⟨Tp, Tm, huniq, hval⟩ := exists_twistForms h hC.1
  refine ⟨coreSubalgebra h, (coreSubmodule_eq h).symm,
    fun w' hw' => coreSubmodule_word_eq h (isStandardData_toOther hC hw'),
    isCoreSubalgebra h hC.1, Tp, Tm, fun c' c'' hc T => huniq c' c'' hc T,
    fun n d hd h0 => bottomTangleInvariant_mem_range h hR hw hd h0, ?_,
    fun M _ _ _ o hM => hM.exists_isClosureLink_isSurgery o⟩
  intro M _ _ _ o M' _ _ _ o' _ hM' hMM' n n' d d' ε ε' K K' hd h0 hK hS hd' h0' hK' hS' z z'
    hz hz'
  obtain ⟨N, hN, hN'⟩ := o'.exists_homologySphere_other hM'
  obtain ⟨Φ, hΦ⟩ := hMM'
  obtain ⟨Ψ, hΨ⟩ := hN'
  obtain ⟨L, hL, hLN⟩ :=
    hK.exists_isFramedPresentation h0 ε hS ⟨Φ.trans Ψ, hΦ.diffeomorph_trans hΨ⟩
  obtain ⟨L', hL', hLN'⟩ := hK'.exists_isFramedPresentation h0' ε' hS' ⟨Ψ, hΨ⟩
  have key : ∀ {m : ℕ} {e : List (List Diagram.Elementary)}
      (he : Diagram.Sliced.IsBottomTangle e m) (η : Fin m → ℤˣ) (F : Canon.SpatialFramedLink),
      he.toDiagram.IsFramedPresentation (fun i => (η i : ℤ)) F → N.IsPresentedBy F →
      ∀ y : Hadic.completedPower ℂ (coreSubalgebra h) m,
        Hadic.completedPowerMap ℂ m (coreSubalgebra h).val.toLinearMap y =
          Hadic.bottomTangleInvariant ℂ (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
            (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
            (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : U ℂ C) e m →
        Hadic.completedPowerForm ℂ (fun i => if η i = 1 then Tp else Tm) y = J N := by
    intro m e he η F hF hFN y hy
    exact ((hmem w h.isLongestWord).2 m he.toDiagram hF.2.1 η).2.unique
      (isTwistTensorValue_completedPowerForm h hR hw he η _ (fun i J => hval (η i) J) y hy)
      (hJ N hN m he.toDiagram η F hF hFN w h.isLongestWord)
  exact (key hd ε L hL hLN z hz).trans (key hd' ε' L' hL' hLN' z' hz').symm

end UhSqrt

end QuantumGroup

end
