import Canon.Lemmas.StringNet.CutSpectrum
import Canon.Lemmas.StringNet.EntanglementHeader
import Canon.Lemmas.StringNet.SplitEdgeEntropy
import Canon.StringNet.EntanglementEntropy.Statements
import Canon.Lemmas.CombinatorialMap.DualFaceCut
import Canon.Lemmas.StringNet.SplitEdgeGround
import Canon.Lemmas.StringNet.SplitEdgeHermitian

/-!
# Topological entanglement entropy of string-net ground states: proof

The amplitudes of the ground state are the values of a functional on string nets of the graph with a
vertex in the middle of every link, drawn on the dual decomposition, that removes loops around the
vertices of the latter. Erasing edges and vertices inside either side of the cut keeps the spectrum
of its amplitudes across the cut, which reduces a disc with `n` boundary links to a cycle of `n`
edges between two faces, where the spectrum is explicit.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Supplements.LevinWen

/-- Topological entanglement entropy of Levin–Wen ground states, proved.

Route: Levin–Wen's argument. In place of the graphical rules that determine the amplitudes there is
a functional on string nets that removes loops (`Supplements.LevinWen.exists_loops_functional`);
with split links the ground state is the vector of its conjugate values
(`StringNet.groundSpace_latticeHamiltonian_eq_span`). The labels on the boundary links decompose it,
with weights `∏ d / D ^ (n - 1)` on each morphism of the boundary word
(`StringNet.cutSpectrumSum_eq_sum`). The sum over boundary words, for which the source refers to
relations in an earlier paper of its authors, is `α n - log D` by
`StringNet.sum_finrank_mul_negMulLog_eq_slope`. That `D` is the total quantum dimension of the
centre is `StringNet.exists_centerDim_sqrt_sum_sq`. Departure: the weights are not computed by local
moves on the nets inside and outside but by erasing edges and vertices of the dual cell
decomposition inside one side, which preserves the spectrum, down to a cycle between two faces. -/
theorem levinWen_topologicalEntanglementEntropy_proved
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
    [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
    {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype F] (Γ : CombinatorialMapB D V E F) (hΓ : Γ.HasGenus 0)
    (_h3 : ∀ v, Nat.card {h : D // Γ.vert h = v} = 3)
    (o : {o : D → Bool // ∀ h, o (Γ.dual.flip h) = !o h})
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) :
    (∃ B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W),
      ∀ W, IsOrthonormalFamily (B W)) ∧
    ((∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear ℂ (DrinfeldCenter C)),
      DrinfeldCenter.IsInherited ℂ C)) ∧
    ∃ d : SimpleClass C → ℝ, (∀ k, 0 < d k) ∧
      (∀ k, (d k : ℂ) • 𝟙 (𝟙_ C) = PivotalCategoryB.dim k.out) ∧
      (∀ [Preadditive (DrinfeldCenter C)] [Linear ℂ (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited ℂ C → ∃ dZ : SimpleClass (DrinfeldCenter C) → ℝ,
          (∀ a, (dZ a : ℂ) • 𝟙 (𝟙_ (DrinfeldCenter C)) = PivotalCategoryB.dim a.out) ∧
          Real.sqrt (∑ᶠ a, dZ a ^ 2) = ∑ᶠ k, d k ^ 2) ∧
      ∀ B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
          ∀ W, IsOrthonormalFamily (B W)},
        Module.finrank ℂ (Quantum.groundSpace (latticeHamiltonian Γ o first B true)) = 1 ∧
        ∀ ψ ∈ Quantum.groundSpace (latticeHamiltonian Γ o first B true), ‖ψ‖ = 1 →
          ∀ R : Finset V, R.Nonempty → Rᶜ.Nonempty →
            (∀ v ∈ R, ∀ w ∈ R, ∃ γ, Γ.IsPath γ v w ∧
              ∀ x ∈ γ, Γ.vert x ∈ R ∧ Γ.vert (Γ.flip x) ∈ R) →
            (∀ v ∉ R, ∀ w ∉ R, ∃ γ, Γ.IsPath γ v w ∧
              ∀ x ∈ γ, Γ.vert x ∉ R ∧ Γ.vert (Γ.flip x) ∉ R) →
            ∀ n : ℕ, n = {h : D | Γ.vert h ∈ R ∧ Γ.vert (Γ.flip h) ∉ R}.ncard → 2 ≤ n →
              Quantum.vonNeumannEntropy (Quantum.reducedState
                  ((Finset.univ.filter fun h => Γ.vert h ∈ R).disjSum R) ψ) =
                (-∑ᶠ k, d k ^ 2 / (∑ᶠ j, d j ^ 2) * Real.log (d k / ∑ᶠ j, d j ^ 2)) * n -
                  Real.log (∑ᶠ k, d k ^ 2) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X :=
    IsUnitarySphericalFusion.isUnitaryPivotal
  have : IsSphericalFusion ℂ C := ⟨⟩
  refine ⟨exists_orthonormal_vertexBases, exists_center_isInherited,
    fun k => (PivotalCategoryB.scalarDim ℂ k.out).re, scalarDim_re_pos hU,
    re_scalarDim_smul_id hU, fun h => exists_centerDim_sqrt_sum_sq hU h, fun ⟨B, hB⟩ => ?_⟩
  have hbase : ∀ v, (CombinatorialMapB.dual (halved Γ)).face
      ((halved Γ).flip ((halvedFirst o first).1 v)) = v := fun v =>
    (congrArg (halved Γ).vert ((halved Γ).flip_flip _)).trans ((halvedFirst o first).2 v)
  obtain ⟨φ, h0, hφ⟩ := exists_loops_functional (C := C) (o := halvedOrientation o)
    (first := halvedFirst o first) (hasGenus_halved hΓ)
  have hspan := groundSpace_latticeHamiltonian_eq_span ⟨B, hB⟩ hΓ h0 hφ
  refine ⟨?_, fun ψ hψ hnorm R hne hne' hR hR' n hn h2 => ?_⟩
  · rw [hspan]
    exact finrank_span_singleton (conjAmplitudes_halvedConfig_ne_zero ⟨B, hB⟩ h0)
  rw [hspan] at hψ
  rw [vonNeumannEntropy_reducedState_eq_cutSpectrumSum B (scalarDim_re_pos hU) hB hbase φ ψ hψ
      hnorm R,
    cutSpectrumSum_eq_sum hU hB (rootDim_sq hU) (fun _ => Complex.conj_ofReal _) (rootDim_dual)
      (isFaceCut_dual_halved hΓ (by simpa using hne)
        (by obtain ⟨v, hv⟩ := hne'; exact ⟨v, by simpa using hv⟩) hR hR' hn h2)
      hbase h0 hφ Real.negMulLog_zero,
    sum_finrank_mul_negMulLog_eq_slope hU h2]

end StringNet
