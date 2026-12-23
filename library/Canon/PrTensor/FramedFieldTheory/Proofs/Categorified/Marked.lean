/-
Marked bordisms exist and mapping classes act through every mapping loop.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Theories
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Categorified framed field theories

Every closed framed manifold is a marked bordism, and the framed mapping class group acts on the
vector space of a field theory there by the monodromy of any mapping loop of each class.

## Main results

* `BraidedDualizability.FFT.nonempty_marked`: the marked bordism.
* `BraidedDualizability.FFT.mappingClassAction_eq_monodromy_two`,
  `mappingClassAction_eq_monodromy_three`: all loops of a class act as it does.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor HigherBord
open scoped Manifold ContDiff

namespace BraidedDualizability.FFT

/-- Every closed framed manifold is a marked bordism of a level `(1, …, 1)`. -/
theorem nonempty_marked {n : ℕ} [NeZero n]
    (hK : ∀ i : Fin n, (loopIndex n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i)).len = 1)
    (X : Manifold.ClosedTangentFramed (𝓡∂ n)) : Nonempty (FramedBordism.Marked X) := by
  obtain ⟨p, hp⟩ := PBordFrGamma.exists_isClosedFramedManifold
    (K := fun i : Fin n => loopIndex n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i))
    (M := X.carrier) hK
    X.isTangentFraming.1
  obtain ⟨-, -, r, j, hj, hinj, hd, hs, -, hF⟩ := id hp
  exact ⟨⟨p, r, j, hp, hj, hinj, hd, hs, hF⟩⟩

variable {k : Type u} [Field k]

/-- On the space of a closed framed surface a mapping class acts by the monodromy of each of
its mapping loops. -/
theorem mappingClassAction_eq_monodromy_two {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : FramedBordism.Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.SurfaceLoop.{u} m a) :
    TensPresentation.mappingClassAction hP Z m a = TensPresentation.monodromy hP Z l := by
  obtain ⟨μ, hμ⟩ := exists_monoidHom_monodromy_two Z (p := ULift.up m.vertex)
    m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  have key : (TensPresentation.unitLoops hP).inv.map
        ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
          (hoCat.homOfPath (FramedBordism.nonempty_surfaceLoop.{u} m a).some.path
            (FramedBordism.nonempty_surfaceLoop.{u} m a).some.source
            (FramedBordism.nonempty_surfaceLoop.{u} m a).some.target)) =
      (TensPresentation.unitLoops hP).inv.map
        ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
          (hoCat.homOfPath l.path l.source l.target)) :=
    congrArg _
      ((hμ a _ _ _ (FramedBordism.nonempty_surfaceLoop.{u} m a).some.isMappingLoop).trans
        (hμ a _ _ _ l.isMappingLoop).symm)
  show TensPresentation.monodromy hP Z (FramedBordism.nonempty_surfaceLoop.{u} m a).some = _
  unfold TensPresentation.monodromy TensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, Functor.comp_map, key]

/-- On the space of a closed framed 3-manifold a mapping class acts by the monodromy of each of
its mapping loops. -/
theorem mappingClassAction_eq_monodromy_three {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : FramedBordism.Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.ThreeManifoldLoop.{u} m a) :
    BrTensPresentation.mappingClassAction hP Z m a = BrTensPresentation.monodromy hP Z l := by
  obtain ⟨μ, hμ⟩ := exists_monoidHom_monodromy_three Z (p := ULift.up m.vertex)
    m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  have key : (BrTensPresentation.unitLoops hP).inv.map
        ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
          (hoCat.homOfPath (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some.path
            (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some.source
            (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some.target)) =
      (BrTensPresentation.unitLoops hP).inv.map
        ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
          (hoCat.homOfPath l.path l.source l.target)) :=
    congrArg _
      ((hμ a _ _ _ (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some.isMappingLoop).trans
        (hμ a _ _ _ l.isMappingLoop).symm)
  show BrTensPresentation.monodromy hP Z (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some = _
  unfold BrTensPresentation.monodromy BrTensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, Functor.comp_map, key]

end BraidedDualizability.FFT
