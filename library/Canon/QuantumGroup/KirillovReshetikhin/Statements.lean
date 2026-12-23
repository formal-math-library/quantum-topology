/-
The Kirillov–Reshetikhin conjecture: the T-system, the Q-system and the fermionic formula.
-/
import Canon.QuantumGroup.QuantumAffineModule
import Canon.QuantumGroup.QuantumAffineRestriction
import Canon.RootSystem.FermionicSum
import Canon.Hopf.FDRep.TensorList
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineTSystem
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Rat.Floor

/-!
# The Kirillov–Reshetikhin conjecture

Three theorems of Hernandez: the T-system satisfied by the classes of Kirillov–Reshetikhin
modules in the Grothendieck ring, the Q-system satisfied by their characters, and the fermionic
formula for the multiplicities in their tensor products.
-/

namespace QuantumGroup

open QuantumGroup.QuantumAffine in
/-- The T-system.  For a simple Lie algebra and `q` not a root of unity Kirillov–Reshetikhin
modules `W^{(i)}_{k,a}` exist; let `W i k a` be such modules.  For `k ≥ 1` the tensor products and
the module `S = S^{(i)}_{k,a}` exist, and for all of them
`[W i k a] [W i k (a q_i²)] = [W i (k+1) a] [W i (k-1) (a q_i²)] + [S]`
holds in the Grothendieck ring, where a product of classes is the class of the tensor product,
and the same identity holds for the q-characters.

Catalogue: qt-thm-w-t-system-relations-for-kirillovreshetikhin-modul
First proved or stated (we believe): Nakajima (2003), t-analogs of q-characters of Kirillov–Reshetikhin modules of quantum affine algebras (simply laced); Hernandez (2006), The Kirillov–Reshetikhin conjecture and solutions of T-systems (all untwisted types). -/
theorem kirillovReshetikhin_tSystem {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (∀ (i : I) (k : ℕ) (a : ℂˣ),
      ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i k a) ∧
    ∀ W : I → ℕ → ℂˣ → TypeOneModule C q,
      (∀ i k a, IsKirillovReshetikhin C q (W i k a) i k a) →
    ∀ (i : I) (k : ℕ) (a : ℂˣ), 1 ≤ k →
      (∃ T U S : TypeOneModule C q,
        IsTensorProduct C q (W i k a) (W i k (a * q ^ (2 * C.d i))) T ∧
        IsTensorProduct C q (W i (k + 1) a) (W i (k - 1) (a * q ^ (2 * C.d i))) U ∧
        tSystemFactors C q i k a S) ∧
      (∀ T U S : TypeOneModule C q,
        IsTensorProduct C q (W i k a) (W i k (a * q ^ (2 * C.d i))) T →
        IsTensorProduct C q (W i (k + 1) a) (W i (k - 1) (a * q ^ (2 * C.d i))) U →
        tSystemFactors C q i k a S →
        RepGroup.of C q T = RepGroup.of C q U + RepGroup.of C q S) ∧
      ∀ S : TypeOneModule C q, tSystemFactors C q i k a S →
        qCharacter C q (W i k a) * qCharacter C q (W i k (a * q ^ (2 * C.d i))) =
          qCharacter C q (W i (k + 1) a) * qCharacter C q (W i (k - 1) (a * q ^ (2 * C.d i))) +
            qCharacter C q S :=
  sorry

/-- The Q-system.  For a simple Lie algebra and `q` not a root of unity the character `Q i m` of
a Kirillov–Reshetikhin module `W^{(i)}_{m,a}` does not depend on `a`, is `1` for `m = 0`, and
satisfies
`(Q i m)^2 = Q i (m+1) * Q i (m-1) + ∏_{j : C_ij < 0} ∏_{t < -C_ij} Q j ⌊(C_ji m - t) / C_ij⌋`
in `ℤ[P]` for `m ≥ 1`.  The modules exist for all parameters; as `a` runs over all nonzero
numbers, the family is the same whichever point of the string is called `a`.

Catalogue: qt-thm-w-q-system-for-characters-of-kirillovreshetikhin-m
First proved or stated (we believe): Kirillov (1984), Completeness of states of the generalized Heisenberg magnet (type A); Nakajima (2003), t-analogs of q-characters of Kirillov–Reshetikhin modules of quantum affine algebras (simply laced); Hernandez (2006), The Kirillov–Reshetikhin conjecture and solutions of T-systems (all untwisted types). -/
theorem kirillovReshetikhin_qSystem {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ Q : I → ℕ → AddMonoidAlgebra ℤ (I → ℤ),
      (∀ (i : I) (m : ℕ) (a : ℂˣ), ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module (QuantumAffine C q) V) (_ : IsScalarTower ℂ (QuantumAffine C q) V),
        QuantumAffine.IsKirillovReshetikhin C q V i m a) ∧
      (∀ (i : I) (m : ℕ) (a : ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V]
        [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V],
        QuantumAffine.IsKirillovReshetikhin C q V i m a →
          QuantumAffine.character C q V = Q i m) ∧
      (∀ i, Q i 0 = 1) ∧
      ∀ (i : I) (m : ℕ), 1 ≤ m →
        Q i m ^ 2 = Q i (m + 1) * Q i (m - 1) +
          ∏ j ∈ Finset.univ.filter (fun j => C.cartan i j < 0),
            ∏ t ∈ Finset.range (-C.cartan i j).toNat,
              Q j ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat :=
  sorry

/-- The fermionic formula.  For a simple Lie algebra, `q` not a root of unity, and a tensor
product, in any order and with any spectral parameters, of Kirillov–Reshetikhin modules
restricted to `U_q(𝔤)`, the multiplicity of the simple module of dominant highest weight `y` is
the fermionic sum `N(ν, y)`, where `ν i k` is the number of factors of the form `W^{(i)}_{k,a}`.
The modules exist for all parameters.

Catalogue: qt-thm-w-fermionic-formula-for-multiplicities-in-tensor-p
First proved or stated (we believe): Kirillov (1984), Completeness of states of the generalized Heisenberg magnet (type A); Nakajima (2003), t-analogs of q-characters of Kirillov–Reshetikhin modules of quantum affine algebras (simply laced); Hernandez (2006), The Kirillov–Reshetikhin conjecture and solutions of T-systems (all untwisted types). -/
theorem kirillovReshetikhin_fermionicFormula {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (∀ (i : I) (m : ℕ+) (a : ℂˣ), ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module (QuantumAffine C q) V) (_ : IsScalarTower ℂ (QuantumAffine C q) V),
      QuantumAffine.IsKirillovReshetikhin C q V i m a) ∧
    ∀ (l : ℕ) (i : Fin l → I) (m : Fin l → ℕ+) (a : Fin l → ℂˣ) (V : Fin l → Type)
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, Module (QuantumAffine C q) (V p)]
      [∀ p, IsScalarTower ℂ (QuantumAffine C q) (V p)] [∀ p, Module.Finite ℂ (V p)],
      (∀ p, QuantumAffine.IsKirillovReshetikhin C q (V p) (i p) (m p) (a p)) →
        ∀ y : I → ℤ, (∀ j, 0 ≤ y j) →
          (Uq.multiplicity q (RootDatum.rootLattice C)
              (Hopf.FDRep.tensorList (List.ofFn fun p => QuantumAffine.restrict C q (V p)))
              (C.weight y) : ℚ) =
            C.fermionicSum (∑ p, Finsupp.single (i p, m p) 1) y :=
  sorry

end QuantumGroup
