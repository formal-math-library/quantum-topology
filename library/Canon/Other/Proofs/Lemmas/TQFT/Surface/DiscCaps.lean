import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Circle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo
import Canon.Other.Proofs.TQFT.Disc
import Mathlib.Analysis.Convex.Contractible

/-!
# Discs filling one-manifolds

Every closed oriented one-manifold bounds discs, one for each circle, on either side: a bordism
from or to an empty manifold without first cohomology in which no class of points of the boundary
dies.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {A B A' B' : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

/-- A chain of points bounding in the target of an inclusion already bounds in the source. -/
def ReflectsPointBoundaries (i : C(A, A')) : Prop :=
  ∀ c : singularChains A 0, pushChain i 0 c ∈ (singularBoundary A' 0).range →
    c ∈ (singularBoundary A 0).range

theorem ReflectsPointBoundaries.reducedMap_injective {i : C(A, A')}
    (h : ReflectsPointBoundaries i) : Function.Injective (reducedMap i 0) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨c, rfl⟩ := reducedClass_surjective y
  rw [reducedMap_reducedClass, reducedClass_eq_zero] at hy
  exact reducedClass_eq_zero.2 (h c.1 hy)

theorem ReflectsPointBoundaries.of_pathConnected [PathConnectedSpace A] (i : C(A, A')) :
    ReflectsPointBoundaries i := fun c ⟨w, hw⟩ ↦
  exists_boundary_eq_of_chainAugmentation_eq_zero <| by
    rw [← chainAugmentation_pushChain i, ← hw, chainAugmentation_boundary]

theorem ReflectsPointBoundaries.of_isEmpty [IsEmpty A] (i : C(A, A')) :
    ReflectsPointBoundaries i := fun c _ ↦ ⟨0, (map_zero _).trans
  (DFunLike.congr_fun (singularChains_addHom_ext (f := 0) (g := AddMonoidHom.id _)
    fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) c)⟩

theorem ReflectsPointBoundaries.comp_homeomorph {i : C(A, A')} (h : ReflectsPointBoundaries i)
    (e : B ≃ₜ A) : ReflectsPointBoundaries (i.comp (e : C(B, A))) := fun c hc ↦ by
  rw [pushChain_comp] at hc
  obtain ⟨w, hw⟩ := h _ hc
  refine ⟨pushChain (e.symm : C(A, B)) 1 w, ?_⟩
  rw [← pushChain_singularBoundary, hw, ← pushChain_comp]
  exact (congrArg (fun f ↦ pushChain f 0 c) (ContinuousMap.ext fun x ↦ e.symm_apply_apply x)).trans
    (pushChain_id c)

theorem ReflectsPointBoundaries.sumMap {i : C(A, A')} {j : C(B, B')}
    (hi : ReflectsPointBoundaries i) (hj : ReflectsPointBoundaries j) (f : C(A ⊕ B, A' ⊕ B'))
    (hf : ∀ p, f p = Sum.map i j p) : ReflectsPointBoundaries f := by
  rintro c ⟨w, hw⟩
  obtain rfl : f = ⟨Sum.map i j, i.continuous.sumMap j.continuous⟩ := ContinuousMap.ext hf
  set f : C(A ⊕ B, A' ⊕ B') := ⟨Sum.map i j, i.continuous.sumMap j.continuous⟩
  have e : pushChain f 0 c = pushChain inlMap 0 (pushChain i 0 (leftPart c)) +
      pushChain inrMap 0 (pushChain j 0 (rightPart c)) := by
    conv_lhs => rw [← pushChain_parts c]
    rw [map_add, ← pushChain_comp, ← pushChain_comp, ← pushChain_comp, ← pushChain_comp]
    rfl
  rw [e] at hw
  have hl : singularBoundary A' 0 (leftPart w) = pushChain i 0 (leftPart c) :=
    (singularBoundary_parts w).1.trans ((congrArg _ hw).trans (leftPart_add _ _))
  have hr : singularBoundary B' 0 (rightPart w) = pushChain j 0 (rightPart c) :=
    (singularBoundary_parts w).2.trans ((congrArg _ hw).trans (rightPart_add _ _))
  obtain ⟨a, ha⟩ := hi _ ⟨_, hl⟩
  obtain ⟨b, hb⟩ := hj _ ⟨_, hr⟩
  exact ⟨pushChain inlMap 1 a + pushChain inrMap 1 b, by
    rw [map_add, ← pushChain_singularBoundary, ← pushChain_singularBoundary, ha, hb,
      pushChain_parts]⟩

theorem RealFirstCohomology.subsingleton_sum [Subsingleton (RealFirstCohomology A)]
    [Subsingleton (RealFirstCohomology B)] : Subsingleton (RealFirstCohomology (A ⊕ B)) :=
  ⟨fun _ _ ↦ RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)⟩

theorem RealFirstCohomology.subsingleton_of_isEmpty [IsEmpty A] :
    Subsingleton (RealFirstCohomology A) := by
  refine subsingleton_of_forall_eq 0 fun u ↦ AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  rw [show z = 0 from Subtype.ext (DFunLike.congr_fun (singularChains_addHom_ext
    (f := AddMonoidHom.id _) (g := 0) fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) z.1),
    map_zero, map_zero, map_zero]

theorem RealFirstCohomology.subsingleton_of_contractible [ContractibleSpace A] :
    Subsingleton (RealFirstCohomology A) :=
  ⟨fun u v ↦ AddMonoidHom.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := (reducedHomologyEquiv A 0).surjective x
    rw [@Subsingleton.elim _ subsingleton_reducedHomology_of_contractible a 0, map_zero, map_zero,
      map_zero]⟩

namespace TQFT

open FiniteGauge

theorem subsingleton_realFirstCohomology_disc :
    Subsingleton (RealFirstCohomology Canon.Manifold.CollaredDisc) := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let e : {z : ℂ // ‖z‖ ≤ 1} ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (Homeomorph.refl ℂ).subtype fun z ↦ by simp
  have : ContractibleSpace Canon.Manifold.CollaredDisc := e.contractibleSpace
  exact RealFirstCohomology.subsingleton_of_contractible

/-- Every power of the circle is bounded by discs on either side. -/
theorem exists_disc_bordisms_circlePower (n : ℕ) :
    ∃ (E : ClosedOrientedManifold 1) (_ : IsEmpty E.carrier)
      (D : Bordism E (circlePower n).manifold) (D' : Bordism (circlePower n).manifold E),
      Subsingleton (RealFirstCohomology D.carrier) ∧
        Subsingleton (RealFirstCohomology D'.carrier) ∧
          ReflectsPointBoundaries (outInclusion D) ∧ ReflectsPointBoundaries (inInclusion D') := by
  induction n with
  | zero =>
    let O := ClosedOrientedManifold.empty 1
    have : IsEmpty (O.carrier × Icc (0 : ℝ) 1) := inferInstance
    let C : Bordism O O := Bordism.cylinder (Diffeomorph.refl (𝓡 1) O.carrier _)
      (isOrientationPreserving_id O.orientation)
    exact ⟨O, inferInstance, C, C, RealFirstCohomology.subsingleton_of_isEmpty
        (A := O.carrier × Icc (0 : ℝ) 1),
      RealFirstCohomology.subsingleton_of_isEmpty (A := O.carrier × Icc (0 : ℝ) 1),
      ReflectsPointBoundaries.of_isEmpty _, ReflectsPointBoundaries.of_isEmpty _⟩
  | succ n ih =>
    obtain ⟨E, hE, D, D', h, h', hD, hD'⟩ := ih
    have : Subsingleton (RealFirstCohomology discFrom.carrier) :=
      subsingleton_realFirstCohomology_disc
    have : Subsingleton (RealFirstCohomology discTo.carrier) :=
      subsingleton_realFirstCohomology_disc
    have : PathConnectedSpace circle.carrier :=
      Circle.exp_surjective.pathConnectedSpace (by fun_prop)
    refine ⟨E.disjointUnion (ClosedOrientedManifold.empty 1),
      inferInstanceAs (IsEmpty (E.carrier ⊕ (ClosedOrientedManifold.empty 1).carrier)),
      D.sum discFrom, D'.sum discTo,
      RealFirstCohomology.subsingleton_sum (A := D.carrier) (B := discFrom.carrier),
      RealFirstCohomology.subsingleton_sum (A := D'.carrier) (B := discTo.carrier), ?_, ?_⟩
    · exact ReflectsPointBoundaries.sumMap (A := (circlePower n).manifold.carrier)
        (B := circle.carrier) hD (ReflectsPointBoundaries.of_pathConnected (outInclusion discFrom))
        (outInclusion (D.sum discFrom)) fun p ↦ by rcases p with x | z <;> rfl
    · exact ReflectsPointBoundaries.sumMap (A := (circlePower n).manifold.carrier)
        (B := circle.carrier) hD' (ReflectsPointBoundaries.of_pathConnected (inInclusion discTo))
        (inInclusion (D'.sum discTo)) fun p ↦ by rcases p with x | z <;> rfl

/-- Every closed oriented one-manifold is bounded by discs on either side. -/
theorem exists_disc_bordisms (X : ClosedOrientedManifold 1) :
    ∃ (E : ClosedOrientedManifold 1) (_ : IsEmpty E.carrier) (D : Bordism E X) (D' : Bordism X E),
      Subsingleton (RealFirstCohomology D.carrier) ∧
        Subsingleton (RealFirstCohomology D'.carrier) ∧
          Function.Injective (reducedMap (outInclusion D) 0) ∧
            Function.Injective (reducedMap (inInclusion D') 0) := by
  obtain ⟨n, φ, hφ⟩ := exists_circlePower_diffeomorph X
  obtain ⟨E, hE, D, D', h, h', hD, hD'⟩ := exists_disc_bordisms_circlePower n
  exact ⟨E, hE, D.postcomp φ hφ, D'.precomp φ.symm hφ.symm_diffeomorph, h, h',
    (ReflectsPointBoundaries.comp_homeomorph hD φ.symm.toHomeomorph).reducedMap_injective,
    (ReflectsPointBoundaries.comp_homeomorph hD' φ.symm.toHomeomorph).reducedMap_injective⟩

end TQFT

end Canon

end
