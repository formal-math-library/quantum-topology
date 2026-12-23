import Canon.Lemmas.Subfactor.SchurSemisimple
import Canon.Subfactor.Witnesses.AlgebraicData
import Canon.Subfactor.Witnesses.TensorPowerModel

/-!
# The tensor powers of a subfactor of finite index as bimodules over `N` or `M` on either side

For an inclusion `N ≤ M` of factors of type II₁ of finite Jones index, every tensor power
`M ⊗_N ⋯ ⊗_N M` is semisimple and finitely generated, with only scalar endomorphisms on its
simple sub-bimodules, as an `N`-`N`, `N`-`M`, `M`-`N` and `M`-`M` bimodule
(`Subfactor.isSchurSemisimple_tensorPowerSucc`). The `N`-`N` case is
`Subfactor.isRankedSemisimple_tensorPowerSucc`; the others follow by averaging over a
Pimsner–Popa basis on the right and on the left.
-/

namespace Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The tensor powers of a subfactor of finite index are semisimple on both sides.** For an
inclusion `N ≤ M` of factors of type II₁ of finite index, every tensor power `M ⊗_N ⋯ ⊗_N M` is a
semisimple and finitely generated bimodule over `P` and `Q`, whose simple sub-bimodules have only
scalar endomorphisms, for each of `P` and `Q` equal to `N` or to `M`. -/
theorem isSchurSemisimple_tensorPowerSucc (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊤ ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊤
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        ⊤ ⊤ := by
  obtain ⟨τ, E₀, n, b₀, r, hτ, hPP, -, hr, -, hbr₀, E, b, bs, tr, hE, hbc, hbsc, htrτ, hEN, -,
    hEr, hb, hbs, hbr, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  have hPE := hPP.isConditionalExpectation
  exact TensorPowerSucc.isSchurSemisimple_of_forall_isRankedSemisimple hEN b bs hb hbs
    (Complex.ofReal_ne_zero.2 hr.ne') hbr fun k =>
      isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
        (N' := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) hN.1 hτ hPE.2.1 hPE.2.2
        hPP.isQuasiBasis hbr₀ hr.ne' Subtype.val_injective (fun _ => Iff.rfl)
        (fun x hx => ⟨⟨x, hNM hx⟩, rfl⟩) hEr hEN b bs hb hE hbc hbsc tr htrτ k

end Subfactor
