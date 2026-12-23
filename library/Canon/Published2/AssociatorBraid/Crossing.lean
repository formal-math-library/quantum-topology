/-
The series of horizontal chord diagrams with a permutation of the strands that a Drinfeld
associator assigns to a crossing.
-/
import Canon.Braid.Perm
import Canon.Lemmas.Links2.AssociatorBraid.Series
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The series of a crossing

A Drinfeld associator `Φ(A, B)` assigns to every crossing of two neighbouring strands among `n`
strands a pair of an invertible formal series of horizontal chord diagrams and a transposition.
These pairs are elements of the semidirect product of the group of the invertible series with the
permutations of the strands, in which `(D₁, s₁) (D₂, s₂) = (D₁ s₁(D₂), s₁ s₂)`.

## Main definitions

* `Published2.AssociatorBraid.relabel k π`: the formal series of horizontal chord diagrams with
  their strands permuted by `π`.
* `Published2.AssociatorBraid.relabelUnits k n`: the action of the permutations of the strands on
  the invertible series.
* `Published2.AssociatorBraid.crossing hΦ n i`: the value of the crossing of the strands `i` and
  `i + 1`.
-/

namespace Published2.AssociatorBraid

open ChordDiagram ChordDiagram.HorizontalAlgebra Braid.BraidGroup

section Strands

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The map that permutes the strands of a formal series of horizontal chord diagrams on `n`
strands: the permutation `π` moves every strand `i` to the place `π i`, so that the chord between
`i` and `j` goes to the chord between `π i` and `π j`.

See more: le-murakami-universal-vk p.23 -/
noncomputable def relabel (π : Equiv.Perm (Fin n)) :
    GradedCompletion (gradedPart k n) →ₐ[k] GradedCompletion (gradedPart k n) :=
  GradedCompletion.map (permute k π) fun _ _ => permute_mem_gradedPart k π

/-- The identity permutation fixes every series. -/
theorem relabel_one (x : GradedCompletion (gradedPart k n)) : relabel k 1 x = x :=
  GradedCompletion.ext fun d => by
    rw [relabel, GradedCompletion.component_map, permute_one_apply]

/-- A product of permutations acts by its second factor and then by its first. -/
theorem relabel_mul (π ρ : Equiv.Perm (Fin n)) (x : GradedCompletion (gradedPart k n)) :
    relabel k (π * ρ) x = relabel k π (relabel k ρ x) :=
  GradedCompletion.ext fun d => by
    rw [relabel, relabel, relabel, GradedCompletion.component_map, GradedCompletion.component_map,
      GradedCompletion.component_map, permute_mul_apply]

variable (n) in
/-- The action of the permutations of `n` strands on the group of the invertible formal series of
horizontal chord diagrams: a permutation moves the strands.

See more: le-murakami-universal-vk p.23 -/
noncomputable def relabelUnits :
    Equiv.Perm (Fin n) →* MulAut (GradedCompletion (gradedPart k n))ˣ where
  toFun π := MonoidHom.toMulEquiv (Units.map (relabel k π).toMonoidHom)
    (Units.map (relabel k π⁻¹).toMonoidHom)
    (MonoidHom.ext fun x => Units.ext <| by
      change relabel k π⁻¹ (relabel k π x) = x
      rw [← relabel_mul, inv_mul_cancel, relabel_one])
    (MonoidHom.ext fun x => Units.ext <| by
      change relabel k π (relabel k π⁻¹ x) = x
      rw [← relabel_mul, mul_inv_cancel, relabel_one])
  map_one' := MulEquiv.ext fun x => Units.ext (relabel_one k x.val)
  map_mul' π ρ := MulEquiv.ext fun x => Units.ext (relabel_mul k π ρ x.val)

end Strands

variable {k : Type*} [CommRing k] [Algebra ℚ k]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The element that a Drinfeld associator `Φ(A, B)` with parameter `1` assigns to the generator
`σ i` of the braid group on `n` strands, the crossing of the strands `i` and `i + 1`: the pair of
the series `Φ_i⁻¹ exp(t / 2) s_i(Φ_i)` and the transposition `s_i` of the two strands.  Here `t` is
the chord between the strands `i` and `i + 1`, and `Φ_i` is the value of `Φ` at the sum of the
chords from the strands before `i` to the strand `i` and at `t`: the associator of the block of the
strands before `i`, the strand `i` and the strand `i + 1`.  The opposite crossing has the inverse
element.

See more: le-murakami-universal-vk p.23
Convention: strands are numbered from 0, so `σ i` is the source's `σ_{i+1}`; in a product of chord diagrams the first factor is on top. -/
noncomputable def crossing (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (n : ℕ)
    (i : Fin (n - 1)) :
    (GradedCompletion (gradedPart k n))ˣ ⋊[relabelUnits k n] Equiv.Perm (Fin n) :=
  let Φᵢ := associatorUnit hΦ (StrandChord.BraidRep.cab n i.val)
  ⟨Φᵢ⁻¹ * StrandBlocks.blockBraiding k (StrandChord.BraidRep.pair n i.val) *
    relabelUnits k n (adjSwap n i) Φᵢ, adjSwap n i⟩

end Published2.AssociatorBraid
