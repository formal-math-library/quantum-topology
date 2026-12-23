/-
Tests for the comultiplication of horizontal chord diagrams.
-/
import Canon.Published3.ChordDiagram.HorizontalComul
import Canon.Published3.ChordDiagram.HorizontalEnveloping
import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.Chords

/-!
# Tests for the comultiplication of horizontal chord diagrams

* Diagrams with one chord are primitive, and a diagram in general gives one term for every way to
  distribute its chords into two classes; a stack of two chords gives four terms.
* The comultiplication is coassociative and cocommutative.
* It is the comultiplication of the enveloping algebra of the Drinfeld–Kohno Lie algebra, and the
  coproduct of all chord diagrams on `n` strands extends it.
-/

noncomputable section

namespace Published3.HorizontalComulSanity

open ChordDiagram TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Value. The diagram with a single chord is primitive. -/
theorem horizontalComul_chord (i j : Fin n) (h : i ≠ j) :
    horizontalComul R n (HorizontalAlgebra.chord R i j h) =
      HorizontalAlgebra.chord R i j h ⊗ₜ 1 + 1 ⊗ₜ HorizontalAlgebra.chord R i j h :=
  HorizontalAlgebra.liftAdd_ι _ _ _ _

/-- The ways to distribute the entries of a list into two lists, which keep their order. -/
def distributions {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: w => (distributions w).flatMap fun p => [(a :: p.1, p.2), (p.1, a :: p.2)]

/-- Value. A diagram goes to the sum over all ways to distribute its chords into two classes. -/
theorem horizontalComul_ofWord (w : List (Chord n)) :
    horizontalComul R n (HorizontalAlgebra.ofWord R w) =
      ((distributions w).map fun p =>
        HorizontalAlgebra.ofWord R p.1 ⊗ₜ[R] HorizontalAlgebra.ofWord R p.2).sum := by
  induction w with
  | nil => simp [distributions, Algebra.TensorProduct.one_def]
  | cons c w ih =>
    rw [HorizontalAlgebra.ofWord_cons, map_mul, ih, distributions]
    have hc : horizontalComul R n (HorizontalAlgebra.ι R c) =
        HorizontalAlgebra.ι R c ⊗ₜ 1 + 1 ⊗ₜ HorizontalAlgebra.ι R c :=
      HorizontalAlgebra.liftAdd_ι _ _ _ _
    rw [hc]
    induction distributions w with
    | nil => simp
    | cons p L ihL =>
      rw [List.map_cons, List.sum_cons, mul_add, ihL, List.flatMap_cons, List.map_append,
        List.sum_append]
      congr 1
      simp [add_mul, HorizontalAlgebra.ofWord_cons]

/-- Value. A stack of two chords `u` on `v` gives the four terms
`u v ⊗ 1 + u ⊗ v + v ⊗ u + 1 ⊗ u v`. -/
theorem horizontalComul_chord_mul_chord (c d : Chord n) :
    horizontalComul R n (HorizontalAlgebra.ofWord R [c, d]) =
      HorizontalAlgebra.ofWord R [c, d] ⊗ₜ 1 +
        HorizontalAlgebra.ofWord R [c] ⊗ₜ HorizontalAlgebra.ofWord R [d] +
        HorizontalAlgebra.ofWord R [d] ⊗ₜ HorizontalAlgebra.ofWord R [c] +
        1 ⊗ₜ HorizontalAlgebra.ofWord R [c, d] := by
  rw [horizontalComul_ofWord]
  simp [distributions]
  abel

/-- Property. The comultiplication is coassociative. -/
theorem horizontalComul_coassoc :
    (Algebra.TensorProduct.assoc R R R (HorizontalAlgebra R n) (HorizontalAlgebra R n)
        (HorizontalAlgebra R n)).toAlgHom.comp
        ((Algebra.TensorProduct.map (horizontalComul R n) (AlgHom.id R _)).comp
          (horizontalComul R n)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (horizontalComul R n)).comp
        (horizontalComul R n) := by
  refine HorizontalAlgebra.algHom_ext fun c => ?_
  have hc : horizontalComul R n (HorizontalAlgebra.ι R c) =
      HorizontalAlgebra.ι R c ⊗ₜ 1 + 1 ⊗ₜ HorizontalAlgebra.ι R c :=
    HorizontalAlgebra.liftAdd_ι _ _ _ _
  simp only [AlgHom.comp_apply, hc, map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    map_one, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
  abel

/-- Property. The comultiplication is cocommutative. -/
theorem horizontalComul_cocomm :
    (Algebra.TensorProduct.comm R (HorizontalAlgebra R n) (HorizontalAlgebra R n)).toAlgHom.comp
      (horizontalComul R n) = horizontalComul R n := by
  refine HorizontalAlgebra.algHom_ext fun c => ?_
  have hc : horizontalComul R n (HorizontalAlgebra.ι R c) =
      HorizontalAlgebra.ι R c ⊗ₜ 1 + 1 ⊗ₜ HorizontalAlgebra.ι R c :=
    HorizontalAlgebra.liftAdd_ι _ _ _ _
  rw [AlgHom.comp_apply, hc, map_add]
  exact add_comm _ _

/-- Link. Under the isomorphism with the enveloping algebra of the Drinfeld–Kohno Lie algebra it is
the comultiplication of the enveloping algebra. -/
theorem horizontalComul_envelopingEquiv
    (x : UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n)) :
    horizontalComul R n (DrinfeldKohno.envelopingEquiv R n x) =
      Algebra.TensorProduct.map (DrinfeldKohno.envelopingEquiv R n).toAlgHom
        (DrinfeldKohno.envelopingEquiv R n).toAlgHom
        (UniversalEnvelopingAlgebra.hopfAlgebra.comul R (DrinfeldKohnoLieAlgebra R n) x) := by
  refine AlgHom.congr_fun
    (φ₁ := (horizontalComul R n).comp (DrinfeldKohno.envelopingEquiv R n).toAlgHom)
    (φ₂ := (Algebra.TensorProduct.map (DrinfeldKohno.envelopingEquiv R n).toAlgHom
      (DrinfeldKohno.envelopingEquiv R n).toAlgHom).comp
        (UniversalEnvelopingAlgebra.hopfAlgebra.comul R (DrinfeldKohnoLieAlgebra R n))) ?_ x
  refine UniversalEnvelopingAlgebra.hom_ext R (DrinfeldKohnoLieAlgebra.lieHom_ext R fun i j h => ?_)
  have hg := DrinfeldKohno.envelopingEquiv_ι_genChord R n (Chord.mk i j h)
  change horizontalComul R n (DrinfeldKohno.envelopingEquiv R n (UniversalEnvelopingAlgebra.ι R
      (DrinfeldKohnoLieAlgebra.genChord R (Chord.mk i j h)))) =
    Algebra.TensorProduct.map (DrinfeldKohno.envelopingEquiv R n).toAlgHom
      (DrinfeldKohno.envelopingEquiv R n).toAlgHom
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul R _ (UniversalEnvelopingAlgebra.ι R
        (DrinfeldKohnoLieAlgebra.genChord R (Chord.mk i j h))))
  rw [hg, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one]
  refine (HorizontalAlgebra.liftAdd_ι _ _ _ _).trans ?_
  exact congrArg₂ (fun a b => a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] b) hg.symm hg.symm

/-- Link. The map from horizontal chord diagrams to all chord diagrams on `n` strands respects the
coproducts. -/
theorem horizontalComul_strandChord
    (f : HorizontalAlgebra R n →ₐ[R] StrandChord.ChordAlgebra R (Fin n))
    (hf : ∀ (i j : Fin n) (h : i ≠ j), f (HorizontalAlgebra.chord R i j h) =
      StrandChord.ChordAlgebra.of R (Fin n) (StrandChord.Diagram.chord i j))
    (x : HorizontalAlgebra R n) :
    StrandChord.ChordAlgebra.comul R (Fin n) (f x) =
      Algebra.TensorProduct.map f f (horizontalComul R n x) := by
  let δ : StrandChord.ChordAlgebra R (Fin n) →ₐ[R]
      StrandChord.ChordAlgebra R (Fin n) ⊗[R] StrandChord.ChordAlgebra R (Fin n) :=
    AlgHom.ofLinearMap (StrandChord.ChordAlgebra.comul R (Fin n))
      (StrandChord.ChordAlgebra.comul_one R (Fin n)) (StrandChord.ChordAlgebra.comul_mul R)
  refine AlgHom.congr_fun (φ₁ := δ.comp f)
    (φ₂ := (Algebra.TensorProduct.map f f).comp (horizontalComul R n)) ?_ x
  refine HorizontalAlgebra.algHom_ext fun c => ?_
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  have hc := hf i j h
  change StrandChord.ChordAlgebra.comul R (Fin n) (f (HorizontalAlgebra.chord R i j h)) =
    Algebra.TensorProduct.map f f (horizontalComul R n (HorizontalAlgebra.chord R i j h))
  rw [horizontalComul_chord, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, hc, StrandChord.ChordAlgebra.comul_of_chord]

end Published3.HorizontalComulSanity

end
