/-
Ptolemy varieties parametrise decorated representations.
-/
import Canon.Ptolemy.Statements
import Canon.Lemmas.Ptolemy.DecorationUnipotent
import Canon.Lemmas.Ptolemy.Parametrisation

/-!
# The Ptolemy variety of a triangulated manifold: proof

* `Ptolemy.decoratedRepresentation_variety_bijection_proved`: points of the variety are classes of
  generic decorated boundary-unipotent representations.

The complex volume of a point is in `Canon.Ptolemy.Proofs.ComplexVolume`, its scaling in
`Canon.Ptolemy.Proofs.Scaling`.
-/

open scoped Manifold ContDiff Real

universe u v

noncomputable section

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The Ptolemy variety parametrises generically decorated representations.**

Route: a generic tuple with given coordinates is `Ptolemy.exists_cosets`, found column by column;
the source writes it down by diamond coordinates and compares by unique factorisation. The
coordinates determine it up to translation (`Ptolemy.exists_smul_eq`, `Ptolemy.eq_one_of_smul_eq`),
and they satisfy the Ptolemy relations, the lemma of Fock and Goncharov
(`Ptolemy.cosetDet_ptolemy`). Departure: there are no cocycles on truncated tetrahedra, so neither
Zickert's counter-diagonal form of a generic matrix nor Jacobi's identity for minors is used; the
changes of cosets across faces give local primitives whose holonomy is the representation
(`Ptolemy.exists_decoration`), unipotent on the boundary by a push of the boundary to the corners
(`Ptolemy.exists_pushToCorners`), and uniqueness propagates across faces
(`TetrahedralGluing.eq_of_crossing_invariant`). -/
theorem decoratedRepresentation_variety_bijection_proved (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb : ((𝓡∂ 3).boundary M).Nonempty) {τ : Type v} [Finite τ] (g : TetrahedralGluing τ)
    (hord : ∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c)
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) (x₀ : M) {n : ℕ} (hn : 2 ≤ n) :
    let ι := g.toManifold h hv
    let bd := (𝓡∂ 3).boundary M
    (∀ d : DecoratedRepresentation g ι x₀ n, FundamentalGroup.IsUnipotentOn bd d.rep ∧
      ∀ (v : LiftedVertex g ι x₀) (a : Matrix.SpecialLinearGroup (Fin n) ℂ), d.vertexCoset v = a →
        ∀ p ∈ MulAction.stabilizer (FundamentalGroup M x₀) v,
          a⁻¹ * d.rep p * a ∈ unipotentSubgroup n) ∧
    (∀ d : DecoratedRepresentation g ι x₀ n, d.IsGeneric →
      FundamentalGroup.IsUnipotentOn bd d.rep →
      (∃! c, d.HasCoordinates c) ∧
      ∀ c, d.HasCoordinates c → c ∈ variety g n ∧
        ∀ d' : DecoratedRepresentation g ι x₀ n, d.Equivalent d' → d'.HasCoordinates c) ∧
    (∀ c ∈ variety g n, ∃ d : DecoratedRepresentation g ι x₀ n,
      (d.IsGeneric ∧ FundamentalGroup.IsUnipotentOn bd d.rep ∧ d.HasCoordinates c) ∧
      ∀ d' : DecoratedRepresentation g ι x₀ n,
        d'.IsGeneric → FundamentalGroup.IsUnipotentOn bd d'.rep → d'.HasCoordinates c →
          d.Equivalent d') ∧
    ∀ c ∈ variety g n, ∃ ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ,
      FundamentalGroup.IsUnipotentOn bd ρ ∧
      (∃ d : DecoratedRepresentation g ι x₀ n,
        d.IsGeneric ∧ d.HasCoordinates c ∧ d.rep = ρ) ∧
      ∀ d : DecoratedRepresentation g ι x₀ n, d.IsGeneric →
        FundamentalGroup.IsUnipotentOn bd d.rep → d.HasCoordinates c →
          ∃ a, ∀ p, d.rep p = a * ρ p * a⁻¹ := by
  intro ι bd
  rw [show (ι : C(_, M)) = g.complementMap h hv.ge from g.toManifold_eq h hv]
  have := TetrahedralGluing.pathConnectedSpace_of_connectedSpace (M := M)
  refine ⟨fun d => ⟨d.isUnipotentOn_boundary, fun v a ha p hp =>
    d.conj_mem_unipotentSubgroup ha hp⟩, fun d hd _ => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, hco⟩ := d.exists_mem_variety hord hd
    refine ⟨⟨c, hco, fun c' hc' => DecoratedRepresentation.eq_of_hasCoordinates hc' hco⟩,
      fun c' hc' => ⟨DecoratedRepresentation.eq_of_hasCoordinates hco hc' ▸ hc,
        fun d' he => he.hasCoordinates_iff.2 hc'⟩⟩
  · obtain ⟨d, hgen, huni, hco⟩ :=
      g.exists_isUnipotentOn_hasCoordinates h hv.ge (y₀ := x₀) hord hc
    exact ⟨d, ⟨hgen, huni, hco⟩, fun d' _ _ hd' =>
      g.equivalent_of_hasCoordinates h hv.ge hord hc hco hd'⟩
  · obtain ⟨d, hgen, huni, hco⟩ :=
      g.exists_isUnipotentOn_hasCoordinates h hv.ge (y₀ := x₀) hord hc
    refine ⟨d.rep, huni, ⟨d, hgen, hco, rfl⟩, fun d' _ _ hd' => ?_⟩
    obtain ⟨a, ha, -⟩ := g.equivalent_of_hasCoordinates h hv.ge hord hc hco hd'
    exact ⟨a, ha⟩

end Ptolemy
