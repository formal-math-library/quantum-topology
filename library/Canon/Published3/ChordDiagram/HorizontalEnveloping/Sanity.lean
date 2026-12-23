/-
Tests for horizontal chord diagrams as the enveloping algebra of the Drinfeld–Kohno Lie algebra.
-/
import Canon.Published3.ChordDiagram.HorizontalEnveloping

/-!
# Tests for horizontal chord diagrams as an enveloping algebra

* The generator `t_ij` goes to the diagram `u_ij`, a bracket to a commutator, and a product of
  generators to the stack of their chords.
* Every map of Lie algebras from `t_n` to an associative algebra extends to exactly one map of
  algebras from `A_h(n)`.
* The unit of `A_h(n)` does not come from `t_n`, and on three strands `t_n` is not abelian.
* On the completions the isomorphism is applied in every degree.
-/

noncomputable section

namespace Published3.DrinfeldKohnoSanity

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra DrinfeldKohno

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Value. The generator `t_ij` goes to the diagram `u_ij`. -/
theorem toHorizontal_gen (i j : Fin n) (h : i ≠ j) :
    toHorizontal R n (gen R i j h) = HorizontalAlgebra.chord R i j h :=
  toHorizontal_genChord R n _

/-- Property. A bracket goes to a commutator. -/
theorem toHorizontal_lie (a b : DrinfeldKohnoLieAlgebra R n) :
    toHorizontal R n ⁅a, b⁆ =
      toHorizontal R n a * toHorizontal R n b - toHorizontal R n b * toHorizontal R n a := by
  rw [LieHom.map_lie, Ring.lie_def]

/-- Non-example. The empty diagram is not in the image of the Drinfeld–Kohno Lie algebra. -/
theorem one_notMem_range_toHorizontal [Nontrivial R] (a : DrinfeldKohnoLieAlgebra R n) :
    toHorizontal R n a ≠ 1 := by
  intro h
  let ε : HorizontalAlgebra R n →ₐ[R] R :=
    HorizontalAlgebra.liftCommute (fun _ => 0) fun _ _ => Commute.all _ _
  have h0 : (AlgHom.toLieHom ε).comp (toHorizontal R n) = 0 := lieHom_ext R fun i j hij => by
    change ε (toHorizontal R n (gen R i j hij)) = 0
    rw [toHorizontal_gen]
    exact HorizontalAlgebra.liftCommute_ι _ _ _
  have h1 : ε (toHorizontal R n a) = 0 := LieHom.congr_fun h0 a
  rw [h, map_one] at h1
  exact one_ne_zero h1

/-- Example. On three strands the generators `t_01` and `t_02` do not commute, since a stack of two
chords depends on their order. -/
theorem lie_gen_gen_ne_zero [Nontrivial R] :
    ⁅gen R (0 : Fin 3) 2 (by decide), gen R (0 : Fin 3) 1 (by decide)⁆ ≠ 0 := by
  intro h
  have h1 := congrArg (toHorizontal R 3) h
  rw [toHorizontal_lie, toHorizontal_gen, toHorizontal_gen, map_zero, sub_eq_zero] at h1
  have h2 := HorizontalAlgebra.chord_mul_add (k := R) (0 : Fin 3) 2 1 (by decide) (by decide)
    (by decide)
  have h3 : Commute (HorizontalAlgebra.chord R (0 : Fin 3) 2 (by decide))
      (HorizontalAlgebra.chord R 2 1 (by decide)) := by
    simpa using (show Commute _ _ from h2).sub_right (show Commute _ _ from h1)
  rw [HorizontalAlgebra.chord_comm R (2 : Fin 3) 1 (by decide)] at h3
  refine HorizontalAlgebra.chord_mul_chord_mul_chord_ne (k := R) (0 : Fin 3) 1 2 (by decide)
    (by decide) (by decide) ?_
  rw [mul_assoc]
  exact h3.mul_right h1

/-- Value. On `t_n` the isomorphism is the map to the diagrams. -/
theorem envelopingEquiv_ι (a : DrinfeldKohnoLieAlgebra R n) :
    envelopingEquiv R n (UniversalEnvelopingAlgebra.ι R a) = toHorizontal R n a :=
  UniversalEnvelopingAlgebra.lift_ι_apply R _ a

/-- Value. A product of generators goes to the diagram in which their chords are stacked. -/
theorem envelopingEquiv_prod (w : List (Chord n)) :
    envelopingEquiv R n (w.map fun c => UniversalEnvelopingAlgebra.ι R (genChord R c)).prod =
      HorizontalAlgebra.ofWord R w := by
  rw [map_list_prod, List.map_map, HorizontalAlgebra.ofWord]
  exact congrArg List.prod (List.map_congr_left fun c _ => envelopingEquiv_ι_genChord R n c)

/-- Property. The algebra of horizontal chord diagrams has the universal property of the enveloping
algebra: a map of Lie algebras from `t_n` to an associative algebra extends to exactly one map of
algebras. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B]
    (f : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ B) :
    ∃! g : HorizontalAlgebra R n →ₐ[R] B, ∀ a, g (toHorizontal R n a) = f a := by
  refine ⟨(UniversalEnvelopingAlgebra.lift R f).comp (envelopingEquiv R n).symm.toAlgHom,
    fun a => ?_, fun g hg => HorizontalAlgebra.algHom_ext fun c => ?_⟩
  · rw [← envelopingEquiv_ι]
    exact (congrArg (UniversalEnvelopingAlgebra.lift R f)
      ((envelopingEquiv R n).symm_apply_apply _)).trans
        (UniversalEnvelopingAlgebra.lift_ι_apply R f a)
  · rw [← toHorizontal_genChord, hg, ← envelopingEquiv_ι]
    exact ((congrArg (UniversalEnvelopingAlgebra.lift R f)
      ((envelopingEquiv R n).symm_apply_apply _)).trans
        (UniversalEnvelopingAlgebra.lift_ι_apply R f _)).symm

/-- Value. On the completions the isomorphism is applied to the term of every degree. -/
theorem component_completedEquiv (d : ℕ) (x : GradedCompletion (envelopingPart R n)) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R n) d (completedEquiv R n x) =
      envelopingEquiv R n (GradedCompletion.component (envelopingPart R n) d x) :=
  GradedCompletion.component_map (envelopingEquiv R n).toAlgHom (fun d _ ha =>
    (map_envelopingPart R n d).le (Submodule.mem_map_of_mem ha)) d x

end Published3.DrinfeldKohnoSanity

end
