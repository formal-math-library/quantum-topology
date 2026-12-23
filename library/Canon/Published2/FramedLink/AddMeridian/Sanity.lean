/-
Tests for adding a meridian to a framed link.
-/
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Published2.FramedLink.AddMeridian

/-!
# Tests for adding a meridian

Without its last component the new link is the old one; the new component bounds a disc that meets
the old link in one point, on the chosen component.  In the 3-sphere it links the chosen component
once and the others not at all, and the great circle with a meridian is the Hopf link.
-/

namespace Published2.FramedLink.Sanity

open Metric
open scoped Manifold ContDiff

variable {n : ℕ}

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M n}

/-- Forgetting the last component gives the link one started with. -/
theorem sublink_castSucc_addMeridian (T : Knot.Tube L) (j : Fin n) :
    (addMeridian T j).sublink Fin.castSuccEmb = L :=
  Knot.Link.ext fun i _ => congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → M) _ _ i) _

/-- The new component bounds an embedded disc that meets the old link in one point, the base point
of the component `j`. -/
theorem exists_disc_addMeridian (T : Knot.Tube L) (j : Fin n) :
    ∃ d : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧ Function.Injective d ∧
      (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = addMeridian T j (Fin.last n) t) ∧
      d '' closedBall 0 1 ∩ L.carrier = {L j 0} := by
  refine ⟨fun w => T j (0, w),
    (T.contMDiff j).comp (contMDiff_const.prodMk contMDiff_id), fun w w' h =>
      T.disc_eq_of_apply_eq h, fun t => ?_, ?_⟩
  · exact (congrFun (Fin.snoc_last (α := fun _ => ℝ → M) (T.meridian j 0) _) t).symm
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, -, rfl⟩, hw⟩
      obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hw
      have h := T.injective (((T.core i s).trans hs : T i (s, 0) = T j (0, w)))
      rw [Set.mem_singleton_iff, ← T.core, ← h.2.1]
    · rintro _ rfl
      exact ⟨⟨0, mem_closedBall_self zero_le_one, T.core j 0⟩, Set.mem_iUnion.2 ⟨j, 0, rfl⟩⟩

end Manifold

/-- In the 3-sphere the new component links the chosen component once and the others not at all. -/
theorem sphereLinkingNumber_addMeridian
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i j : Fin n) :
    (addMeridian T j).sphereLinkingNumber i.castSucc (Fin.last n) = if i = j then 1 else 0 := by
  have hlast : ∀ t, addMeridian T j (Fin.last n) t = T j (0, Complex.exp (t * Complex.I)) :=
    congrFun (Fin.snoc_last (α := fun _ => ℝ → _) (T.meridian j 0) _)
  have hcast : ∀ i t, addMeridian T j i.castSucc t = L i t := fun i =>
    congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → _) (T.meridian j 0) _ i)
  split_ifs with hij
  · subst hij
    let f : Fin 2 ↪ Fin (n + 1) := ⟨![i.castSucc, Fin.last n], fun a b => by
      revert a b
      simp [Fin.forall_fin_two, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne']⟩
    have hpair : T.meridianPair i = (addMeridian T i).sublink f := by
      refine Knot.Link.ext fun k t => ?_
      revert k
      exact Fin.forall_fin_two.2 ⟨(hcast i t).symm, (hlast t).symm⟩
    have h := (T.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair).1 hT i
    rwa [hpair, Knot.Link.sphereLinkingNumber_sublink] at h
  · refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc _ _ _ (d := fun w => T j (0, w))
      ((T.contMDiff j).comp (contMDiff_const.prodMk contMDiff_id)) (fun t => (hlast t).symm) ?_
    rintro w - ⟨s, hs⟩
    rw [hcast, ← T.core] at hs
    exact hij (T.injective hs).1

/-- The great circle with a meridian is the Hopf link, for every framing of the great circle. -/
theorem isotopicB_addMeridian_greatCircle (k : ℤ) :
    (addMeridian (Knot.SphereTube.tube k) 0).IsotopicB Kirby.complexHopf := by
  have h : addMeridian (Knot.SphereTube.tube k) 0 = (Knot.SphereTube.tube k).meridianPair 0 := by
    refine Knot.Link.ext fun i t => ?_
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  exact h ▸ Knot.SphereTube.isotopic_meridianPair_complexHopf k

end Published2.FramedLink.Sanity
