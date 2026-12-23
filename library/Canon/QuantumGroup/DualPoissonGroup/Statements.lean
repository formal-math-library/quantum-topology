/-
The spectrum of the l-centre of the De Concini–Kac algebra: statement.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Canon.QuantumGroup.DeConciniKacBracket
import Canon.QuantumGroup.DeConciniKacFormAlgebra
import Canon.QuantumGroup.DeConciniKacLCenter
import Canon.QuantumGroup.DualPoissonGroup
import Canon.QuantumGroup.RootLattice
import Canon.QuantumInvariant.WeightForm
import Canon.RootSystem.ReducedWord

/-!
# The spectrum of the `l`-centre is the dual Poisson group: statement

The centre of the De Concini–Kac algebra carries a Poisson bracket that comes from the
quantisation, the `l`-centre is closed under it, and its spectrum is the dual group of the
adjoint group with a multiple of its standard Poisson structure.
-/

namespace QuantumGroup

namespace Uq

/-- **The spectrum of the `l`-centre is the Poisson dual group** (De Concini, Kac, Procesi).
Let `C` be the Cartan datum of a simple complex Lie algebra `𝔤`, with coprime symmetrizers
`d i`, let `l > 1` be odd and prime to every `d i`, let `ε` be a primitive `l`-th root of unity,
let `U_ε` be the specialisation at `v = ε` of the form `U_A` over `ℂ[v, v⁻¹]`, which is generated
by the `E_i`, `F_i`, `K_i^{±1}` (and so contains their commutators `L_i`), and let `Z₀` be the
`l`-centre of a reduced word of the longest element.  Then `U_A` is a free module; `Z₀` is
central and is the same for every such word; the bracket `{a, b} = (âb̂ - b̂â) / (v - ε)` is
well defined on the centre and is a Poisson bracket there, under which `Z₀` is closed; and an
isomorphism of algebras from the regular functions of the dual group `G* ⊆ B₊ × B₋` of the
adjoint group onto `Z₀` takes a standard Poisson structure of `G*` to a nonzero constant multiple
of this bracket.

Catalogue: qt-thm-w-the-spectrum-of-the-l-centre-of-the-de-concinika
First proved or stated (we believe): De Concini–Kac–Procesi (1992), Quantum coadjoint action. -/
theorem deConciniKacLCenter_spectrum {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l) (w : List I) (hw : C.IsLongestWord w) :
    Module.Free (laurentSubalgebra ℂ ℂ) (DeConciniKacFormAlgebra ℂ (RootDatum.rootLattice C)) ∧
    (deConciniKacSpecialization.lCenter ℂ C ε w l ≤
        Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε) ∧
      ∀ w', C.IsLongestWord w' → deConciniKacSpecialization.lCenter ℂ C ε w' l =
        deConciniKacSpecialization.lCenter ℂ C ε w l) ∧
    (∃ P : PoissonAlgebra ℂ
        (Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε)),
      (∀ a b : Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε),
        ∀ c : deConciniKacSpecialization ℂ C ε,
        deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
            (a : deConciniKacSpecialization ℂ C ε) (b : deConciniKacSpecialization ℂ C ε) c ↔
          c = P.bracket a b) ∧
      ∀ a b : Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε),
        (a : deConciniKacSpecialization ℂ C ε) ∈
            deConciniKacSpecialization.lCenter ℂ C ε w l →
          (b : deConciniKacSpecialization ℂ C ε) ∈
            deConciniKacSpecialization.lCenter ℂ C ε w l →
          (P.bracket a b : deConciniKacSpecialization ℂ C ε) ∈
            deConciniKacSpecialization.lCenter ℂ C ε w l) ∧
    ∃ (e : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
        deConciniKacSpecialization.lCenter ℂ C ε w l)
      (Q : PoissonAlgebra ℂ (CartanMatrix.dualGroupFunctions C.cartan)) (t : ℂ),
      t ≠ 0 ∧ (∃ c, CartanMatrix.IsStandardDualPoisson C hC.1 c Q) ∧
        ∀ f g, deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
          (e f : deConciniKacSpecialization ℂ C ε) (e g : deConciniKacSpecialization ℂ C ε)
          (t • (e (Q.bracket f g) :
            deConciniKacSpecialization ℂ C ε)) :=
  sorry

end Uq

end QuantumGroup
