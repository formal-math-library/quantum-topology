/-
The collapse of a gluing of surfaces with parametrised boundary.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# The collapse of a gluing

The data of a gluing contain a map of the glued capped surface to the pinched one.  It exists as
soon as the gluing map is there: the glued capped surface is a quotient of the surface and the
remaining caps.

## Main results

* `StatementNotions.HoledTorus.exists_collapse`
-/

open Set Function Metric Topology
open BordismB BordismPresentation.ModularFunctor

noncomputable section

namespace StatementNotions.HoledTorus

/-- The surface is closed in the capped surface. -/
theorem isClosed_body (S : ParametrizedSurface) : IsClosed S.body := by
  obtain ⟨D, hD, hDe, -⟩ := exists_extendedDiscs S
  refine (isOpen_iUnion fun i => ?_).isClosed_compl
  rw [← ((hDe i).mono ball_subset_closedBall).image_eq]
  exact (hD i).isOpenMap _ isOpen_ball

/-- **The collapse of a gluing exists**: a gluing map and its values on the remaining circles
determine the map of the glued capped surface to the pinched one. -/
theorem exists_collapse {S T : ParametrizedSurface} {a b : S.index} (keep : T.index → S.index)
    {f : S.surface.carrier → T.surface.carrier} (hf : ContinuousOn f S.body)
    (himg : f '' S.body = T.body)
    (heq : ∀ x ∈ S.body, ∀ y ∈ S.body, f x = f y ↔ x = y ∨ S.Seam a b x y ∨ S.Seam a b y x)
    (hdisc : ∀ j, ∀ w ∈ sphere (0 : ℂ) 1, f (S.disc (keep j) w) = T.disc j w) :
    ∃ c : C(T.surface.carrier, S.Pinched a b), (∀ x ∈ S.body, c (f x) = S.pinch a b x) ∧
      ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, c (T.disc j z) = S.pinch a b (S.disc (keep j) z) := by
  classical
  have : CompactSpace S.body := isCompact_iff_compactSpace.1 (isClosed_body S).isCompact
  have : ∀ j : T.index, CompactSpace (closedBall (0 : ℂ) 1) := fun _ =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let q : S.body ⊕ (Σ _ : T.index, closedBall (0 : ℂ) 1) → T.surface.carrier :=
    Sum.elim (fun x => f x) fun p => T.disc p.1 p.2
  let q' : S.body ⊕ (Σ _ : T.index, closedBall (0 : ℂ) 1) → S.Pinched a b :=
    Sum.elim (fun x => S.pinch a b x) fun p => S.pinch a b (S.disc (keep p.1) p.2)
  have hq : Continuous q := hf.domRestrict.sumElim
    (continuous_sigma fun j => (T.continuousOn_disc j).domRestrict)
  have hq' : Continuous q' := ((S.pinch a b).continuous.comp continuous_subtype_val).sumElim
    (continuous_sigma fun j =>
      (S.pinch a b).continuous.comp (S.continuousOn_disc (keep j)).domRestrict)
  have hsurj : Surjective q := fun y => by
    by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := himg.ge hy
      exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy : y ∈ ⋃ j, T.disc j '' ball 0 1)
      exact ⟨.inr ⟨j, ⟨z, ball_subset_closedBall hz⟩⟩, rfl⟩
  -- the glued circles bound the caps, which are pinched to one point
  have hseam : ∀ {x y}, S.Seam a b x y → S.CapRel a b x y := fun ⟨w, hw, hx, hy⟩ =>
    ⟨Or.inl ⟨w, sphere_subset_closedBall hw, hx.symm⟩, Or.inr ⟨-starRingEnd ℂ w, by
      simpa [mem_closedBall_zero_iff] using (mem_sphere_zero_iff_norm.1 hw).le, hy.symm⟩⟩
  -- a point of the surface over a point of a cap is the point of the kept circle
  have hmix : ∀ x ∈ S.body, ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, f x = T.disc j z →
      S.pinch a b x = S.pinch a b (S.disc (keep j) z) := fun x hx j z hz e => by
    have hw : z ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_of_disc_mem_body j hz (e ▸ himg.le (mem_image_of_mem _ hx))
    have hb := disc_mem_body_of_mem_sphere (S := S) (keep j) hw
    rcases (heq x hx _ hb).1 (e.trans (hdisc j z hw).symm) with h | h | h
    exacts [congrArg _ h, Quot.sound (hseam h), (Quot.sound (hseam h)).symm]
  have hrel : ∀ u v, q u = q v → q' u = q' v := by
    rintro (⟨x, hx⟩ | ⟨j, z, hz⟩) (⟨y, hy⟩ | ⟨k, v, hv⟩) e
    · rcases (heq x hx y hy).1 e with h | h | h
      exacts [congrArg (S.pinch a b) h, Quot.sound (hseam h), (Quot.sound (hseam h)).symm]
    · exact hmix x hx k v hv e
    · exact (hmix y hy j z hz e.symm).symm
    · change T.disc j z = T.disc k v at e
      obtain rfl : j = k := by
        by_contra hne
        exact (T.disjoint_disc hne).ne_of_mem (mem_image_of_mem _ hz) (mem_image_of_mem _ hv) e
      obtain rfl := T.injOn_disc j hz hv e
      rfl
  have hquot : IsQuotientMap q := .of_surjective_continuous hsurj hq
  have hg : ∀ u, q' (surjInv hsurj (q u)) = q' u := fun u => hrel _ _ (surjInv_eq hsurj _)
  exact ⟨⟨fun y => q' (surjInv hsurj y), hquot.continuous_iff.2 (by
    rwa [show (fun y => q' (surjInv hsurj y)) ∘ q = q' from funext hg])⟩,
    fun x hx => hg (.inl ⟨x, hx⟩), fun j z hz => hg (.inr ⟨j, z, hz⟩)⟩

end StatementNotions.HoledTorus

end
