import Canon.Lemmas.Subfactor.EvenBimodSimple
import Canon.Lemmas.Subfactor.HaagerupDualInvertible
import Canon.Lemmas.Subfactor.HaagerupEvenPartRules
import Canon.Lemmas.Subfactor.LabelHom
import Canon.Subfactor.EvenPart.Proofs.Fusion
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# The fusion rules of the even part of a Haagerup subfactor

For factors `N ≤ M` of type II₁ of finite index whose principal graph and dual principal graph
are the two graphs of the Haagerup pair, the even part `Subfactor.EvenPart N M hN hM hNM hfin`
has the Haagerup fusion rules (`Subfactor.hasHaagerupFusionRules_evenPart`): its simple objects
are `1, α, α², ρ, α ρ, α² ρ` with `α³ = 1`, `ρ α = α² ρ` and `ρ² = 1 + ρ + α ρ + α² ρ`. The
algebraic statement is `Subfactor.hasHaagerupFusionRules_evenBimod`; this file supplies its
hypotheses for a subfactor.
-/

universe u

namespace Subfactor

open CategoryTheory MonoidalCategory

/-- **The even part of a Haagerup subfactor has the Haagerup fusion rules.** Let `N ≤ M` be
factors of type II₁ of finite index and finite depth whose principal graph is the first graph of
the Haagerup pair and whose dual principal graph is the second one. Then the simple objects of
the even part are the six classes `1, α, α², ρ, α ρ, α² ρ` for two simple even bimodules `α` and
`ρ` with `α³ = 1`, `α ≠ 1`, `ρ α = α² ρ`, `ρ² = 1 + ρ + α ρ + α² ρ` and `α ρ ≠ ρ`.

The simple even bimodules are the labels of the vertices `0, 2, 4, 6, 7, 9` of the principal
graph (`Subfactor.exists_haagerup_even_labels`). The dimension of the space of maps
`T ⊗_N M ⟶ T'` between two of them is the number of paths of length two between their vertices
(`Subfactor.finrank_hom_tensor_inclusionBimodule`, by Frobenius reciprocity), which gives the
products with `ρ` on the right. The same count for the bimodules over `M` and `N` in the dual
principal graph shows that an invertible even bimodule which commutes with `M` is absorbed by
`M` (`Subfactor.nonempty_tensor_iso_inclusionBimodule_of_haagerupDual`), which excludes
`ρ α = α ρ`. -/
theorem hasHaagerupFusionRules_evenPart {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (hP : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      PointedGraph.haagerup)
    (hD : IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      PointedGraph.haagerupDual) :
    TensorCat.HasHaagerupFusionRules (EvenPart N M hN hM hNM hfin) := by
  obtain ⟨τ, E₀, n, b₀, r, -, -, -, -, -, -, E, b, bs, tr, -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  obtain ⟨hNN, hNT, hTN, hTT⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hfin
  obtain ⟨-, X, hX, hX0⟩ := hP
  obtain ⟨-, Y, hY, hY0⟩ := hD
  have hF : TensorCat.IsFusion ℂ
      (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :=
    isFusion_evenPart N M hN hM hNM hfin hfd
  exact hasHaagerupFusionRules_evenBimod (simple_evenBimod_iff fun j => (hNN j).1)
    (fun j => (hNN j).1) X hX hX0
    (fun v v' S S' hv hv' =>
      finrank_hom_tensor_inclusionBimodule hEN hEl hEr b bs hb hbs hNN hNT hX hv hv')
    (fun S α β _ ⟨eS⟩ _ ⟨e₁⟩ ⟨e₂⟩ ⟨e₃⟩ =>
      nonempty_tensor_iso_inclusionBimodule_of_haagerupDual hNN hTN hY hY0
        (fun x T hx =>
          finrank_hom_tensor_inclusionBimodule hEN hEl hEr b bs hb hbs hTN hTT hY hx hx)
        S α β eS e₁ e₂ e₃)

end Subfactor
