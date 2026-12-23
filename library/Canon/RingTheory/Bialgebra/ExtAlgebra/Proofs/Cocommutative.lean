/-
Finite generation of the cohomology of finite group schemes.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Bridge
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Coinduction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Descent.Descent
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Classes
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Group
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.NormClass
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.CharZero
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.Embedding
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.Smash
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.Splitting
import Canon.RingTheory.Bialgebra.ExtAlgebra.Statements

/-!
# Finite generation of the cohomology of finite group schemes

* `Bialgebra.finiteType_cohomologyAlgebra_of_isCocomm_proved`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat TensorProduct

namespace GarsideBaxter.FiniteGeneration

/-- In characteristic `p` a split cocommutative Hopf algebra has finite cohomology: it is the
smash product of a group with a Hopf subalgebra of a Frobenius kernel of a general linear
group. -/
theorem hasFiniteCohomology_of_split (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [Coalgebra.IsCocomm k H] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hsplit : ∀ m : Ideal (Hopf.Dual k H),
      m.IsMaximal → Function.Surjective (algebraMap k (Hopf.Dual k H ⧸ m))) :
    HasFiniteCohomology k H := by
  have : Fintype (GroupLike k H) := Fintype.ofFinite _
  obtain ⟨K, _, _, _, _, hloc, ⟨D⟩⟩ := exists_smashData hsplit
  obtain ⟨n, r, ψ, -, hψ⟩ := exists_injective_distribution p hloc
  exact D.hasFiniteCohomology_of_norm (hasFiniteCohomology_monoidAlgebra k (GroupLike k H))
    ((GeneralLinear.hasFiniteCohomology_distribution k (Fin n) p r).of_injective ψ hψ)
    D.exists_norm

/-- **Finite-dimensional cocommutative Hopf algebras have finite cohomology.** -/
theorem hasFiniteCohomology_of_isCocomm (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [Coalgebra.IsCocomm k H] : HasFiniteCohomology k H := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · obtain ⟨L, _, _, _, b, hb⟩ := exists_finiteDimensional_split (k := k) (H := H)
    have : Fact p.Prime := ⟨hprime⟩
    have : CharP L p := charP_of_injective_algebraMap' k p
    exact HasFiniteCohomology.of_baseChange L (hasFiniteCohomology_of_split L (L ⊗[k] H) p
      (surjective_algebraMap_of_splits L b hb))
  · have := CharP.charP_to_charZero k
    have := isSemisimpleRing_of_isCocomm (k := k) (H := H)
    exact hasFiniteCohomology_of_isSemisimpleRing

end GarsideBaxter.FiniteGeneration

namespace Bialgebra

open GarsideBaxter.FiniteGeneration

/-- **Finite generation of cohomology for finite group schemes.**

Route: the published proof of Friedlander and Suslin rests on strict polynomial functors, on
spectral sequences for the Frobenius kernels and on the theorem of Evens and Venkov for finite
groups; none of these is used.
Departures, by lemma: after a finite extension of the field (`HasFiniteCohomology.of_baseChange`)
the Hopf algebra is the smash product of a finite group and a Hopf algebra with local dual
(`exists_smashData`), which lies in a Frobenius kernel of a general linear group
(`exists_injective_distribution`), and finite cohomology passes to it
(`HasFiniteCohomology.of_injective`).  The induction on the kernels replaces the spectral sequence
by modules injective over the subalgebra (`hasFiniteCohomology_of_extension`); the classes come
from an explicit exact complex of polynomials and restrict on the first kernel to powers of the
classes of a regular quotient of the enveloping algebra of `gl_n`
(`GeneralLinear.glMemberClass_pow_eq_comap_universalClass`).  For smash products and finite groups
the norms of classes restrict to products of conjugates (`SmashData.exists_norm`,
`SmashData.hasFiniteCohomology_of_norm`), with wreath products and transfer to a Sylow subgroup
(`hasFiniteCohomology_monoidAlgebra`).  In characteristic zero the algebra is semisimple
(`isSemisimpleRing_of_isCocomm`); centrality is `Bialgebra.extAction_mul_of` and the passage to
`Ext^•(M, M)` is `Bialgebra.exists_generators_extAlgebra`. -/
theorem finiteType_cohomologyAlgebra_of_isCocomm_proved (k H : Type u) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H] :
    (∀ (M : ModuleCat.{u} H) (i j : ℕ) (a : Ext (trivialModule k H) (trivialModule k H) i)
        (v : Ext M M j),
      extAction M (ExtAlgebra.of i a) * ExtAlgebra.of j v =
        (-1 : k) ^ (i * j) • (ExtAlgebra.of j v * extAction M (ExtAlgebra.of i a))) ∧
    Algebra.FiniteType k (CohomologyAlgebra k H) ∧
      ∀ M : ModuleCat.{u} H, FiniteDimensional k M →
        ∃ (m : ℕ) (g : Fin m → ExtAlgebra M), ∀ x : ExtAlgebra M,
          ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction M (a i) * g i :=
  have h := hasFiniteCohomology_of_isCocomm k H
  ⟨fun M _ _ a v => extAction_mul_of M a v, h.finiteType,
    fun M _ => h.exists_generators M⟩

end Bialgebra

end
