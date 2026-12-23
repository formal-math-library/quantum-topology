/-
Horizontal chord diagrams as the enveloping algebra of the Drinfeld–Kohno Lie algebra.
-/
import Canon.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Horizontal chord diagrams as an enveloping algebra

The Drinfeld–Kohno Lie algebra `t_n` and the algebra `A_h(n)` of horizontal chord diagrams on `n`
strands have the same generators and the same relations, the infinitesimal pure braid relations, the
first as a Lie algebra and the second as an associative algebra.  So `A_h(n)` is the universal
enveloping algebra of `t_n`.

## Main definitions

* `Published3.DrinfeldKohno.toHorizontal R n`: the map of Lie algebras from `t_n` to `A_h(n)`.
* `Published3.DrinfeldKohno.envelopingEquiv R n`: the isomorphism of algebras `U(t_n) ≃ A_h(n)`.
* `Published3.DrinfeldKohno.completedEquiv R n`: the isomorphism of their degree completions.
-/

noncomputable section

open ChordDiagram

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.DrinfeldKohno

open DrinfeldKohnoLieAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The diagrams with one chord satisfy the relations of the Drinfeld–Kohno Lie algebra. -/
theorem relationIdeal_le_ker :
    relationIdeal R n ≤ (FreeLieAlgebra.lift R (HorizontalAlgebra.ι R (n := n))).ker := by
  refine LieSubmodule.lieSpan_le.mpr ?_
  rintro a (⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl⟩ | ⟨i, j, l, hij, hil, hjl, rfl⟩)
  · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie, Ring.lie_def, sub_eq_zero]
    simpa using HorizontalAlgebra.ι_mul_ι_of_disjoint (k := R) i j l m hij hlm h1 h2 h3 h4
  · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie, Ring.lie_def, sub_eq_zero]
    simpa using HorizontalAlgebra.ι_mul_add (k := R) i j l hij hil hjl

/-- The homomorphism of Lie algebras from the Drinfeld–Kohno Lie algebra `t_n` to the algebra
`A_h(n)` of horizontal chord diagrams, whose bracket is the commutator: the generator `t_ij` goes to
the diagram `u_ij` with a single chord, which joins the strands `i` and `j`.

See more: standard textbooks -/
def toHorizontal : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ HorizontalAlgebra R n where
  toLinearMap := (relationIdeal R n).toSubmodule.liftQ
    (FreeLieAlgebra.lift R (HorizontalAlgebra.ι R)).toLinearMap (relationIdeal_le_ker R n)
  map_lie' {a b} := by
    induction a using Submodule.Quotient.induction_on with | _ u => ?_
    induction b using Submodule.Quotient.induction_on with | _ v => ?_
    exact (FreeLieAlgebra.lift R (HorizontalAlgebra.ι R)).map_lie u v

/-- The generator of a chord goes to the diagram with this chord. -/
theorem toHorizontal_genChord (c : Chord n) :
    toHorizontal R n (genChord R c) = HorizontalAlgebra.ι R c :=
  FreeLieAlgebra.lift_of_apply _ c

/-- Elements of the Drinfeld–Kohno Lie algebra with vanishing bracket commute in its enveloping
algebra. -/
theorem mul_comm_of_lie_eq_zero {a b : DrinfeldKohnoLieAlgebra R n} (h : ⁅a, b⁆ = 0) :
    UniversalEnvelopingAlgebra.ι R a * UniversalEnvelopingAlgebra.ι R b =
      UniversalEnvelopingAlgebra.ι R b * UniversalEnvelopingAlgebra.ι R a := by
  rw [← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie, h, map_zero]

/-- The map of algebras from `A_h(n)` to the universal enveloping algebra of the Drinfeld–Kohno Lie
algebra that sends the diagram `u_ij` to the generator `t_ij`. -/
def ofHorizontal :
    HorizontalAlgebra R n →ₐ[R] UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n) :=
  HorizontalAlgebra.lift (fun c => UniversalEnvelopingAlgebra.ι R (genChord R c))
    (fun i j l hij hil hjl => by
      have h := lie_genFamily_add R i j l hij hil hjl
      rw [genFamily_of_ne R hij, genFamily_of_ne R hil, genFamily_of_ne R hjl] at h
      rw [← map_add]
      exact mul_comm_of_lie_eq_zero R n h)
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      have h := lie_genFamily_of_disjoint R i j l m hij hlm h1 h2 h3 h4
      rw [genFamily_of_ne R hij, genFamily_of_ne R hlm] at h
      exact mul_comm_of_lie_eq_zero R n h)

/-- The isomorphism of algebras from the universal enveloping algebra `U(t_n)` of the Drinfeld–Kohno
Lie algebra to the algebra `A_h(n)` of horizontal chord diagrams on `n` strands.  It sends the
generator `t_ij` to the diagram `u_ij` with a single chord.

See more: standard textbooks -/
def envelopingEquiv :
    UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n) ≃ₐ[R] HorizontalAlgebra R n :=
  AlgEquiv.ofAlgHom (UniversalEnvelopingAlgebra.lift R (toHorizontal R n)) (ofHorizontal R n)
    (HorizontalAlgebra.algHom_ext fun c => by
      rw [AlgHom.comp_apply, ofHorizontal, HorizontalAlgebra.lift_ι,
        UniversalEnvelopingAlgebra.lift_ι_apply, toHorizontal_genChord, AlgHom.id_apply])
    (UniversalEnvelopingAlgebra.hom_ext R (lieHom_ext R fun i j h => by
      change ofHorizontal R n (UniversalEnvelopingAlgebra.lift R (toHorizontal R n)
        (UniversalEnvelopingAlgebra.ι R (genChord R (Chord.mk i j h)))) = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, toHorizontal_genChord, ofHorizontal,
        HorizontalAlgebra.lift_ι]
      rfl))

/-- The isomorphism `U(t_n) ≃ A_h(n)` sends the generator of a chord to the diagram with this
chord. -/
theorem envelopingEquiv_ι_genChord (c : Chord n) :
    envelopingEquiv R n (UniversalEnvelopingAlgebra.ι R (genChord R c)) =
      HorizontalAlgebra.ι R c :=
  (UniversalEnvelopingAlgebra.lift_ι_apply R _ _).trans (toHorizontal_genChord R n c)

/-- The isomorphism `U(t_n) ≃ A_h(n)` carries the part of degree `d` onto the span of the diagrams
with `d` chords. -/
theorem map_envelopingPart (d : ℕ) :
    (envelopingPart R n d).map (envelopingEquiv R n).toAlgHom.toLinearMap =
      HorizontalAlgebra.gradedPart R n d := by
  rw [envelopingPart, Submodule.map_pow, envelopingGens, Submodule.map_span, ← Set.range_comp,
    HorizontalAlgebra.gradedPart_eq_pow]
  congr 2
  exact congrArg Set.range (funext fun c => envelopingEquiv_ι_genChord R n c)

/-- The isomorphism of the degree completions of `U(t_n)` and of the algebra `A_h(n)` of horizontal
chord diagrams that applies the isomorphism `U(t_n) ≃ A_h(n)` to the term of every degree.

See more: standard textbooks -/
def completedEquiv :
    GradedCompletion (envelopingPart R n) ≃ₐ[R]
      GradedCompletion (HorizontalAlgebra.gradedPart R n) :=
  AlgEquiv.ofAlgHom
    (GradedCompletion.map (envelopingEquiv R n).toAlgHom fun d a ha =>
      (map_envelopingPart R n d).le (Submodule.mem_map_of_mem ha))
    (GradedCompletion.map (envelopingEquiv R n).symm.toAlgHom fun d a ha => by
      rw [← map_envelopingPart R n d] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact ((envelopingEquiv R n).symm_apply_apply b).symm ▸ hb)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact (envelopingEquiv R n).apply_symm_apply _)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact (envelopingEquiv R n).symm_apply_apply _)

end Published3.DrinfeldKohno

end
