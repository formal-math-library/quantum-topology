/-
Modular tensor categories give modular functors: the proof.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Assembly.Core
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Assembly.Reduction
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Modular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval
import Canon.TensorCat.ExtendedModularFunctor.Statements

/-!
# Modular tensor categories give modular functors: proof

The field theory of the surgery invariant of a small modular category, restricted to surfaces,
is a modular functor on simple labels; its general labels and its transport along an equivalence
give the modular functor of any modular category.  Conversely, in a modular functor the push of a
hole with a transparent label once round a torus acts by a scalar, so the label is the unit.

## Main results

* `TensorCat.exists_extendedModularFunctor_of_isModular_proved`.
-/

open CategoryTheory MonoidalCategory BordismPresentation.ModularFunctor

universe v u

noncomputable section

namespace TensorCat

/-- **A modular tensor category gives a modular functor** with a square root of its dimension, and
a premodular category with any modular functor is modular.

Route: Freed takes the theorem from Turaev's book, after Walker and Moore–Seiberg: a theory from
surgery, or spaces of marked surfaces with the moves and the completeness of their relations.
Departure: no markings and no completeness of relations are used.  The invariant of closed
decorated manifolds by surgery (`Lyubashenko.renormalized_invariant_proved`) rests on the theorem
of Lickorish (`CGP.exists_isSurgeryPresentation`) and on that of Kirby, for the sphere alone
(`Canon.SphereSurgery.induction_on_steps`).  It gives a theory on decorated cobordisms by the
universal construction
(`BordismPresentation.ModularFunctor.exists_graphTheory`).  Its gluing maps are bijective
(`BordismPresentation.ModularFunctor.HasInvariantValue.bijective_toModule_glueMap`), its spheres
are the spaces of morphisms
(`BordismPresentation.ModularFunctor.HasInvariantValue.sphereEquiv`) with the twist, braiding and
fusion of the category, and its S-move is the loop of two linked solid tori
(`BordismPresentation.ModularFunctor.exists_picture`,
`BordismPresentation.ModularFunctor.HasInvariantValue.sMove`).  General labels and any category
come from simple labels in a small equivalent one
(`BordismPresentation.ModularFunctor.exists_extendedModularFunctor_of_labelCore`).
The converse is stated there without a proof; the usual one inverts the S-matrix.  Departure: the
S-move is not used.  The push of a hole with a transparent label once round the torus is the
quotient of two twists which act alike, so it acts by a scalar; as it carries one seam of the torus
to another, the label is the unit
(`StatementNotions.HoledTorus.isModular_of_extendedModularFunctor`).  So the category is modular, by
the criterion of Müger
(`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`), since its dimension is
positive (`TensorCat.isTotallyPositive_globalDim`). -/
theorem exists_extendedModularFunctor_of_isModular_proved {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular ℂ θ) (hC : IsSemisimple C ∧ Finite (SimpleClass C)) :
    (IsModular ℂ θ → ∃ r : ℂ, r ^ 2 = premodularDim ℂ θ ∧
      ∃ τ : ExtendedModularFunctor C θ hθ.2 hC, τ.HasModularData r) ∧
    (Nonempty (ExtendedModularFunctor C θ hθ.2 hC) → IsModular ℂ θ) :=
  ⟨exists_extendedModularFunctor_of_labelCore (fun {D} _ _ _ _ _ _ _ _ θ h => by
    have := h.1.1
    obtain ⟨_, -⟩ := h.2
    have : Fintype (SimpleClass D) := Fintype.ofFinite _
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (premodularDim ℂ θ) two_pos
    obtain ⟨I⟩ := nonempty_invariantData h
    obtain ⟨T, hT⟩ := exists_graphTheory h I hr
    obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
    exact ⟨r, hr, hT.nonempty_labelCore h hr M (hT.respectsEval h)⟩) θ,
    fun ⟨τ⟩ => StatementNotions.HoledTorus.isModular_of_extendedModularFunctor hθ τ⟩

end TensorCat

end
