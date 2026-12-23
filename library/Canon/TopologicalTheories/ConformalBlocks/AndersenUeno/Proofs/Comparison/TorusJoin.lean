/-
The step across a crossing on a torus, in the shape which the induction on the rank takes.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.ThirdCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.DoubleCut
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Induction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TorusStep

/-!
# The torus step for the induction

Curves which cross once do not separate, so both cuts give connected surfaces of rank zero when
the surface has rank two, and cuts along disjoint curves into spheres transport alike by a double
cut.

## Main results

* `FarTopology.ConformalBlocks.connectedSpace_source_of_crossesOnce`: crossed cuts do not separate.
* `FarTopology.ConformalBlocks.cutTransport_eq_of_isLinked`: linked cuts transport alike.
* `FarTopology.ConformalBlocks.glueTransport_eq_on_torus`: the step of the induction in genus one,
  from the frames of `TorusFrames`.
-/

noncomputable section

open Set CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Y : MarkedSurface}

/-- **Crossed cuts do not separate.** -/
theorem connectedSpace_source_of_crossesOnce [ConnectedSpace Y.surface.carrier]
    (D D' : SurfaceCut Y) (h : CrossesOnce D.curve D'.curve) :
    ConnectedSpace D.source.surface.carrier ∧ ConnectedSpace D'.source.surface.carrier := by
  let U : Set Y.surface.carrier := (Y.points : Set Y.surface.carrier)ᶜ
  have hU : IsOpen U := Y.points.finite_toSet.isClosed.isOpen_compl
  let other : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier →
      Canon.SimpleClosedCurve (𝓡 2) Y.surface.carrier := fun γ =>
    ⟨γ.toFun, γ.contMDiff_toFun, γ.periodic, γ.injective_mod, γ.immersion⟩
  obtain ⟨a, haD, haU⟩ := D.exists_simpleClosedCurve
  obtain ⟨b, hbD, hbU⟩ := D'.exists_simpleClosedCurve
  obtain ⟨ht, h1⟩ := meetsOnce_of_crossesOnce (a := other a) (b := other b)
    (show CrossesOnce a.range b.range by rw [haD, hbD]; exact h)
  have hconn : IsPreconnected U :=
    connectedSpace_iff_isPreconnected_compl.1 (inferInstance : ConnectedSpace Y.surface.carrier)
  have hodd : Odd (a.range ∩ b.range).ncard := by
    rw [show (a.range ∩ b.range).ncard = 1 from h1]
    exact odd_one
  exact ⟨D.connectedSpace_source_iff.2 (haD ▸ Port.isPreconnected_diff_of_odd
      Y.surface.orientation.toPort hU hconn haU hbU ht hodd),
    D'.connectedSpace_source_iff.2 (hbD ▸ Port.isPreconnected_diff_of_odd
      Y.surface.orientation.toPort hU hconn hbU haU
      (fun s t hst => by rw [pair_comm]; exact ht t s hst.symm) (by rwa [inter_comm]))⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}
  {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}

/-- **Linked cuts transport alike.** -/
theorem cutTransport_eq_of_isLinked (hI : IsComparisonOn V W (HasRankLE 0) I)
    (E E' : SurfaceCut Y) (l : Y.points → Λ) (h : IsLinked E E') :
    cutTransport V W I E l = cutTransport V W I E' l :=
  cutTransport_eq_of_disjoint (j := 0) (k := 0)
    (fun D D' hd => exists_doubleCut D D' hd)
    (fun G k h => hasRankLE_of_glueing G h)
    (fun f k => hasRankLE_iff f k) le_rfl I
    (fun A B f hA => by
      obtain ⟨φ, -⟩ := Quot.exists_rep f.toMorphism.isotopyClass
      exact hI.natural A B f hA ((hasRankLE_iff φ 0).1 hA))
    (fun G m h1 h2 => hI.glue G m h1 h2) E E' h.1 h.2.1 h.2.2 l

/-- **The torus step of the induction**, from the frames on a torus. -/
theorem glueTransport_eq_on_torus (hsep : SeparatesLabels V)
    (hdescent : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, CrossesOnce A.curve B.curve → Nonempty (DescentFrame A B))
    (htwist : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → Nonempty (TwistFrame A B))
    (hloop : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → ∀ (r : S.points)
          {p q : ((standardSphere 3).union (standardSphere 3)).points}
          {c : Module.RaySpace (TangentSpace (𝓡 2)
              (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2)
              (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
          (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)),
          Set.range G.seam = {x | x.1 1 = x.1 2} →
          (∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔
            j = 0 ∨ j = 3) →
          Nonempty (LoopFrame A B r G))
    (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A) (hI : IsComparisonOn V W (HasRankLE 0) I)
    {S : MarkedSurface} (hc : ConnectedSpace S.surface.carrier) (hS : HasRankLE 1 S)
    (D D' : SurfaceCut S) (h : CrossesOnce D.curve D'.curve) (l : S.points → Λ)
    (lD : D.target.points → Λ) (lD' : D'.target.points → Λ)
    (f : Labeled.mk S l ⟶ Labeled.mk D.target lD)
    (f' : Labeled.mk S l ⟶ Labeled.mk D'.target lD')
    (hf : f.toMorphism.isotopyClass = Quot.mk _ D.diffeo)
    (hf' : f'.toMorphism.isotopyClass = Quot.mk _ D'.diffeo)
    (_ : f.toMorphism.weight = 0) (_ : f'.toMorphism.weight = 0)
    (x : V.obj (Labeled.mk S l)) (y z : W.obj (Labeled.mk S l))
    (hy : W.map f y = glueTransport V W I D.glueing lD (V.map f x))
    (hz : W.map f' z = glueTransport V W I D'.glueing lD' (V.map f' x)) : y = z := by
  obtain ⟨hD, hD'⟩ := connectedSpace_source_of_crossesOnce D D' h
  exact glueTransport_eq_of_crossesOnce hsep hI
    (fun E E' m => cutTransport_eq_of_isLinked hI E E' m)
    hdescent htwist hloop hS D D' (hasRankLE_source D hS) (hasRankLE_source D' hS) h l lD lD' f f'
    hf hf' x y z hy hz

end FarTopology.ConformalBlocks
