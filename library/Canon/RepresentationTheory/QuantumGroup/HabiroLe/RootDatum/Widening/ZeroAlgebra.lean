import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace HabiroLeRootDatumWidening.ZeroAlgebra

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The zero Lie algebra over `ℂ`: the one-point ring `PUnit` with the commutator bracket. Its
Killing form lives on the zero space and is non-degenerate.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance isKilling_zeroLie : IsKilling ℂ PUnit where
  killingCompl_top_eq_bot := (LieSubmodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0

/-- On the zero Lie algebra every weight space is zero, so there is no root.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem isEmpty_root (H : LieSubalgebra ℂ PUnit) [H.IsCartanSubalgebra] :
    IsEmpty H.root :=
  ⟨fun i => i.1.genWeightSpace_ne_bot'
    ((LieSubmodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0)⟩

/-- The datum `(𝔤, 𝔥, Π) = (0, 0, ∅)`: the zero Lie algebra over `ℂ`, its only subalgebra `𝔥 = ⊤`
as Cartan subalgebra (abelian, hence nilpotent), and the empty base of its empty root system.
Degenerate: there are no roots. The source's standing assumption that `𝔤` is simple fails here
(`not_isSimple_zeroLie`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def zeroCartanBase : CartanBase ℂ PUnit where
  cartan := ⊤
  isCartanSubalgebra := LieAlgebra.top_isCartanSubalgebra_of_nilpotent
  base :=
    { support := ∅
      linearIndepOn_root := by simp
      linearIndepOn_coroot := by simp
      root_mem_or_neg_mem := fun i => (isEmpty_root ⊤).elim i
      coroot_mem_or_neg_mem := fun i => (isEmpty_root ⊤).elim i }

/-- Restates the field `support := ∅`: its card is 0.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem card_support_zeroCartanBase : zeroCartanBase.base.support.card = 0 :=
  Finset.card_empty

/-- The source's assumption fails at the same instance: the zero Lie algebra over `ℂ` is not
simple, being abelian.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem not_isSimple_zeroLie : ¬ IsSimple ℂ PUnit := fun h =>
  h.non_abelian ⟨fun _ _ => Subsingleton.elim _ _⟩

end HabiroLeRootDatumWidening.ZeroAlgebra
