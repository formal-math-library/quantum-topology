/-
The value of a manifold with loops joined to the sphere along pairs of discs.
-/
import Canon.Trisection.Proofs.ChainMail.Defs
import Canon.Trisection.Proofs.ChainMail.Sum.Value

/-!
# Joins with the sphere

Along one pair of discs the join with the sphere changes nothing.  The further pairs are pairs in
the manifold itself, off the loops, so a join along `n` pairs is presented with `n - 1` more
1-handles and multiplies the value of the loops by the `(n - 1)`-st power of the dimension.

## Main definitions

* `HandleCalculus.twoPieces`: two pieces and pairs of discs from one to the other.

## Main results

* `HandleCalculus.IsPairPresentation.exists_of_isSphereJoin`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Metric
open scoped Manifold ContDiff Topology
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold SphereThree sphericalDim
  SphereGluingData ManifoldOrientation IsTopologicallyOrientationPreserving standardOrientation
  IsTopologicallyOrientationPreservingAt AreOrientedHomeomorphic orientedSphereThree)
open Canon.Smoothing (regularSet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two pieces with pairs of discs, the positive one in the first piece and the negative one in
the second. -/
def twoPieces {ι : Type} (Y S : ClosedOrientedManifold 3) (d : ι → E3 → Y.carrier)
    (e : ι → E3 → S.carrier) (hd : ∀ i, Topology.IsOpenEmbedding (d i))
    (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hdo : ∀ i, IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (d i))
    (heo : ∀ i,
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-S.orientation) (e i))
    (hdd : Pairwise fun i j => Disjoint (d i '' closedBall 0 1) (d j '' closedBall 0 1))
    (hee : Pairwise fun i j => Disjoint (e i '' closedBall 0 1) (e j '' closedBall 0 1)) :
    SphereGluingData Bool ι where
  part | true => Y | false => S
  piece _ b := b
  disc | i, true => d i | i, false => e i
  isOpenEmbedding | i, true => hd i | i, false => he i
  orientation_true := hdo
  orientation_false := heo
  disjoint := fun ⟨i, b⟩ ⟨j, c⟩ huv => disjoint_left.2 fun z hu hv => by
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, e'⟩ := hv
    obtain rfl : c = b := congrArg Sigma.fst e'
    obtain rfl : y = x := eq_of_heq (Sigma.mk.inj e').2
    have hij : i ≠ j := fun h => huv (Prod.ext h rfl)
    cases c
    · exact disjoint_left.1 (hee hij) hx hy
    · exact disjoint_left.1 (hdd hij) hx hy


universe w v u

/-- Along one pair of discs, gluing a sphere to a manifold gives the manifold. -/
private theorem exists_isGluedBy_sphere {ι : Type} {Y S : ClosedOrientedManifold 3}
    {d : ι → E3 → Y.carrier} {e : ι → E3 → S.carrier}
    {hd : ∀ i, Topology.IsOpenEmbedding (d i)} {he : ∀ i, Topology.IsOpenEmbedding (e i)}
    {hdo : ∀ i,
      IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (d i)}
    {heo : ∀ i,
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-S.orientation) (e i)}
    {hdd : Pairwise fun i j => Disjoint (d i '' closedBall 0 1) (d j '' closedBall 0 1)}
    {hee : Pairwise fun i j => Disjoint (e i '' closedBall 0 1) (e j '' closedBall 0 1)}
    (hS : AreOrientedHomeomorphic orientedSphereThree.orientation S.orientation) (s₀ : ι)
    (hk : Injective fun _ : Unit => s₀) :
    ∃ f : ∀ b, ((twoPieces Y S d e hd he hdo heo hdd hee).part b).carrier →
        Y.carrier,
      ((twoPieces Y S d e hd he hdo heo hdd hee).comap _ hk).IsGluedBy
        (fun _ : Unit => Y) (fun _ => ()) f ∧ f true = id := by
  set D := (twoPieces Y S d e hd he hdo heo hdd hee).comap _ hk
  obtain ⟨i, j, ⟨hil, hii, hio, hib, -⟩, ⟨hjl, hji, hjo, hjb, -⟩, hij, hie⟩ :=
    Canon.exists_hemisphere_discs one_pos
  have hi : Topology.IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun v => (hil v).contMDiffAt.continuousAt) hii
      (IsLocalDiffeomorph.isOpenMap hil)
  have hj : Topology.IsOpenEmbedding j := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun v => (hjl v).contMDiffAt.continuousAt) hji
    (IsLocalDiffeomorph.isOpenMap hjl)
  have hjo' : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (-orientedSphereThree.orientation) j :=
    Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun v => (hjl v).mdifferentiableAt (by simp)) hjo
  have hio' : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) i :=
    Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun v => (hil v).mdifferentiableAt (by simp)) hio
  obtain ⟨η, hη, hηd⟩ : ∃ η : SphereThree ≃ₜ S.carrier,
      IsTopologicallyOrientationPreserving (ManifoldOrientation.sphere 3) S.orientation η ∧
        ∀ v, ‖v‖ ≤ 1 → η (j v) = e s₀ v := by
    have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    obtain ⟨η, hη, hηd⟩ := hS.exists_homeomorph_discs Canon.Smoothing.handleStraightens_zero
      (k := Unit) (fun _ => j) (fun _ => e s₀) (fun _ => hj) (fun _ => he s₀)
      (fun _ => .inr ⟨hjo', heo s₀⟩) Subsingleton.pairwise Subsingleton.pairwise
    exact ⟨η, hη, hηd ()⟩
  set Φ := hi.toOpenPartialHomeomorph i
  have hΦt : Φ.target = range i := hi.toOpenPartialHomeomorph_target i
  have hΦ : ∀ v, Φ.symm (i v) = v := fun v => hi.toOpenPartialHomeomorph_left_inv i
  -- off the open ball of the negative disc the sphere is the closed ball of the positive one
  have hcov : ∀ q : SphereThree, q ∉ j '' ball 0 1 → ∃ v, ‖v‖ ≤ 1 ∧ i v = q := fun q hq => by
    rw [hjb, mem_ofPred_eq, not_lt] at hq
    rcases hq.lt_or_eq with h | h
    · obtain ⟨v, hv, e'⟩ := hib.superset h
      exact ⟨v, (mem_ball_zero_iff.1 hv).le, e'⟩
    · obtain ⟨v, hv, e'⟩ := hie.superset h.symm
      exact ⟨v, (mem_sphere_zero_iff_norm.1 hv).le, e'⟩
  have hoff : ∀ v : E3, ‖v‖ ≤ 1 → i v ∉ j '' ball 0 1 := fun v hv hm => by
    rw [hjb, mem_ofPred_eq] at hm
    rcases hv.lt_or_eq with h | h
    · exact hm.not_gt (hib.subset (mem_image_of_mem i (mem_ball_zero_iff.2 h)))
    · exact hm.ne (hie.subset (mem_image_of_mem i (mem_sphere_zero_iff_norm.2 h)))
  -- the exterior
  have hext₁ : ∀ x : Y.carrier,
      (⟨true, x⟩ : D.Parts) ∈ D.exterior ↔ x ∉ d s₀ '' ball 0 1 := fun x => by
    rw [SphereGluingData.mem_exterior_iff]
    refine ⟨fun hx ⟨v, hv, e'⟩ => hx () true v (mem_ball_zero_iff.1 hv)
      (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) true) e'.symm),
      fun hx s b v hv e' => ?_⟩
    obtain rfl : true = b := congrArg Sigma.fst e'
    exact hx ⟨v, mem_ball_zero_iff.2 hv, (eq_of_heq (Sigma.mk.inj e').2).symm⟩
  have hext₂ : ∀ x : S.carrier,
      (⟨false, x⟩ : D.Parts) ∈ D.exterior ↔ η.symm x ∉ j '' ball 0 1 := fun x => by
    rw [SphereGluingData.mem_exterior_iff]
    refine ⟨fun hx => ?_, fun hx s b v hv e' => ?_⟩
    · rintro ⟨v, hv, e'⟩
      refine hx () false v (mem_ball_zero_iff.1 hv)
        (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) false) ?_)
      show x = e s₀ v
      rw [← hηd v (mem_ball_zero_iff.1 hv).le, e', η.apply_symm_apply]
    · obtain rfl : false = b := congrArg Sigma.fst e'
      refine hx ⟨v, mem_ball_zero_iff.2 hv, ?_⟩
      rw [eq_of_heq (Sigma.mk.inj e').2]
      show j v = η.symm (e s₀ v)
      rw [← hηd v hv.le, η.symm_apply_apply]
  let f : ∀ b, (D.part b).carrier → Y.carrier := fun
    | true => id
    | false => fun x => d s₀ (Φ.symm (η.symm x))
  refine ⟨f, ⟨?_, fun ⟨⟨⟩, y⟩ _ => ?_, ?_, fun b => ?_⟩, rfl⟩
  · rintro ⟨b, z⟩ hz
    rw [ContinuousWithinAt, nhdsWithin, Sigma.nhds_mk, ← Filter.map_inf_principal_preimage,
      Filter.tendsto_map'_iff]
    refine ((continuous_sigmaMk (σ := fun _ : Unit => Y.carrier) (i := ())).tendsto _).comp ?_
    cases b
    · have hc : ContinuousOn (fun x : S.carrier => Φ.symm (η.symm x))
          {x | (⟨false, x⟩ : D.Parts) ∈ D.exterior} :=
        Φ.continuousOn_symm.comp η.symm.continuous.continuousOn fun x hx => by
          obtain ⟨v, -, hv⟩ := hcov _ ((hext₂ x).1 hx)
          exact hΦt.superset ⟨v, hv⟩
      exact (hd s₀).continuous.continuousAt.comp_continuousWithinAt (hc z hz)
    · exact continuousWithinAt_id
  · by_cases hy : y ∈ d s₀ '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hy
      refine ⟨⟨false, η (i v)⟩, (hext₂ _).2 ?_, congrArg (Sigma.mk ()) ?_⟩
      · rw [η.symm_apply_apply]
        exact hoff v (mem_ball_zero_iff.1 hv).le
      · show d s₀ (Φ.symm (η.symm (η (i v)))) = _
        rw [η.symm_apply_apply, hΦ]
    · exact ⟨⟨true, y⟩, (hext₁ y).2 hy, rfl⟩
  · have hmix : ∀ (x : Y.carrier) (q : S.carrier),
        (⟨true, x⟩ : D.Parts) ∈ D.exterior → (⟨false, q⟩ : D.Parts) ∈ D.exterior →
        x = d s₀ (Φ.symm (η.symm q)) → ∃ v ∈ sphere (0 : E3) 1, x = d s₀ v ∧ q = e s₀ v :=
      fun x q hx hq e' => by
        obtain ⟨v, hv, hvq⟩ := hcov _ ((hext₂ q).1 hq)
        rw [← hvq, hΦ] at e'
        have h1 : ‖v‖ = 1 := hv.antisymm (not_lt.1 fun h =>
          (hext₁ x).1 hx ⟨v, mem_ball_zero_iff.2 h, e'.symm⟩)
        refine ⟨v, mem_sphere_zero_iff_norm.2 h1, e', ?_⟩
        rw [← hηd v hv, ← hij v (mem_sphere_zero_iff_norm.2 h1), hvq]
        exact (η.apply_symm_apply q).symm
    have hrim : ∀ v ∈ sphere (0 : E3) 1, d s₀ (Φ.symm (η.symm (e s₀ v))) = d s₀ v := fun v hv => by
      rw [← hηd v (mem_sphere_zero_iff_norm.1 hv).le, η.symm_apply_apply, ← hij v hv, hΦ]
    intro x hx y hy
    refine ⟨fun h => ?_, ?_⟩
    · have h' := congrArg (fun z : Σ _ : Unit, Y.carrier => z.2) h
      obtain ⟨_ | _, x⟩ := x <;> obtain ⟨_ | _, y⟩ := y
      · obtain ⟨v, -, hv⟩ := hcov _ ((hext₂ x).1 hx)
        obtain ⟨w, -, hw⟩ := hcov _ ((hext₂ y).1 hy)
        have h'' := (hd s₀).injective h'
        rw [← hv, ← hw, hΦ, hΦ] at h''
        refine .inl (congrArg (Sigma.mk false) (η.symm.injective ?_))
        rw [← hv, ← hw, h'']
      · obtain ⟨v, hv, e₁, e₂⟩ := hmix y x hy hx h'.symm
        exact .inr ⟨(), false, v, hv, congrArg (Sigma.mk false) e₂, congrArg (Sigma.mk true) e₁⟩
      · obtain ⟨v, hv, e₁, e₂⟩ := hmix x y hx hy h'
        exact .inr ⟨(), true, v, hv, congrArg (Sigma.mk true) e₁, congrArg (Sigma.mk false) e₂⟩
      · exact .inl (congrArg (Sigma.mk true) h')
    · rintro (rfl | ⟨s, b, v, hv, rfl, rfl⟩)
      · rfl
      · cases b
        · exact congrArg (Sigma.mk ()) (hrim v hv)
        · exact congrArg (Sigma.mk ()) (hrim v hv).symm
  · cases b
    · have hball : ∀ x : D.interior false, ∃ v ∈ ball (0 : E3) 1, i v = η.symm (x.1 : S.carrier) :=
          fun x => by
        obtain ⟨v, hv, hvx⟩ :=
          hcov _ ((hext₂ _).1 (SphereGluingData.mk_mem_exterior_of_mem_interior x.2))
        refine ⟨v, mem_ball_zero_iff.2 (hv.lt_of_ne fun h => ?_), hvx⟩
        refine SphereGluingData.notMem_interior_of_eq_discIn (s := ()) (b := false) hv ?_ x.2
        refine congrArg (Sigma.mk false) (show x.1 = e s₀ v from ?_)
        rw [← hηd v hv, ← hij v (mem_sphere_zero_iff_norm.2 h), hvx]
        exact (η.apply_symm_apply _).symm
      have hO : IsOpen (η '' range i) := η.isOpenMap _ hi.isOpen_range
      have hcont : ContinuousOn (f false) (η '' range i) :=
        (hd s₀).continuous.comp_continuousOn (Φ.continuousOn_symm.comp
          η.symm.continuous.continuousOn fun x ⟨q, hq, e'⟩ => hΦt.superset
            (by rw [← e', η.symm_apply_apply]; exact hq))
      have hinj : InjOn (f false) (η '' range i) := by
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩ _ ⟨_, ⟨w, rfl⟩, rfl⟩ e'
        have h' := (hd s₀).injective e'
        rw [η.symm_apply_apply, η.symm_apply_apply, hΦ, hΦ] at h'
        rw [h']
      have hmem : ∀ x : D.interior false, x.1 ∈ η '' range i := fun x => by
        obtain ⟨v, -, hv⟩ := hball x
        exact ⟨i v, mem_range_self v, by rw [hv]; exact η.apply_symm_apply _⟩
      refine Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨hcont.comp_continuous continuous_subtype_val hmem, fun x => ?_⟩
      refine (Canon.isTopologicallyOrientationPreservingAt_restrict_iff (f := f false) x).2 ?_
      obtain ⟨v, -, hv⟩ := hball x
      have hx : (η ∘ i) v = x.1 := by
        rw [Function.comp_apply, hv]
        exact η.apply_symm_apply _
      rw [← hx]
      refine (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        (η.continuous.comp hi.continuous).continuousOn
        (η.injective.comp hii).injOn hO ⟨i v, mem_range_self v, rfl⟩ hcont hinj
        ((hη.homeomorph_comp hio').at v)).1 ?_
      refine ((hdo s₀).at v).congr (Eventually.of_forall fun u => ?_)
      show d s₀ u = d s₀ (Φ.symm (η.symm (η (i u))))
      rw [η.symm_apply_apply, hΦ]
    · refine Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨continuous_subtype_val, fun x => ?_⟩
      refine (Canon.isTopologicallyOrientationPreservingAt_restrict_iff (f := f true) x).2 ?_
      exact (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable (M := Y.carrier)
        mdifferentiable_id (Canon.isOrientationPreserving_id Y.orientation)).at x.1

/-- An open disc can be turned so as to keep the orientation, by an isometry of space. -/
private theorem exists_isometry_disc {X : ClosedOrientedManifold 3} [ConnectedSpace X.carrier]
    {p : E3 → X.carrier} (hp : Topology.IsOpenEmbedding p) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3,
      IsTopologicallyOrientationPreserving (standardOrientation 3) X.orientation (p ∘ R) := by
  have hcomp : ∀ {τ : ManifoldOrientation (𝓡 3) E3} {R : E3 ≃ₗᵢ[ℝ] E3},
      IsTopologicallyOrientationPreserving (standardOrientation 3) τ R →
      IsTopologicallyOrientationPreserving τ X.orientation p →
      IsTopologicallyOrientationPreserving (standardOrientation 3) X.orientation (p ∘ R) :=
    fun {τ R} hR h => Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨hp.continuous.comp R.continuous, fun v =>
        (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
          R.continuous.continuousOn R.injective.injOn isOpen_univ (mem_univ _)
          hp.continuous.continuousOn hp.injective.injOn (hR.at v)).2 (h.at _)⟩
  rcases Canon.isTopologicallyOrientationPreserving_or_neg X.orientation hp with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, hcomp
      (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
        (Canon.isOrientationPreserving_id _)) h⟩
  · exact ⟨Canon.PuncturedSum.reflect 2, hcomp
      (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
        (fun v => ((Canon.PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph
          |>.isLocalDiffeomorph v).mdifferentiableAt (by simp))
        (Canon.isOrientationPreserving_reflect 2)) h⟩

/-- A join with the sphere, at least one loop being carried with its orientation, is glued from
two oriented pieces, by the given map of the first. -/
private theorem exists_isGluedBy_twoPieces {ι : Type} [Finite ι] {Y N : ClosedOrientedManifold 3}
    [ConnectedSpace Y.carrier] [ConnectedSpace N.carrier] {m : ℕ} (hm : 0 < m)
    {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {T' : Fin m → ℝ → TangentBundle (𝓡 3) N.carrier} (h : ChainMail.IsSphereJoin ι Y T N T') :
    ∃ (S : ClosedOrientedManifold 3) (d : ι → E3 → Y.carrier) (e : ι → E3 → S.carrier)
      (hd : ∀ i, Topology.IsOpenEmbedding (d i)) (he : ∀ i, Topology.IsOpenEmbedding (e i))
      (hdo : ∀ i,
        IsTopologicallyOrientationPreserving (standardOrientation 3) Y.orientation (d i))
      (heo : ∀ i,
        IsTopologicallyOrientationPreserving (standardOrientation 3) (-S.orientation) (e i))
      (hdd : Pairwise fun i j => Disjoint (d i '' closedBall 0 1) (d j '' closedBall 0 1))
      (hee : Pairwise fun i j => Disjoint (e i '' closedBall 0 1) (e j '' closedBall 0 1))
      (f : ∀ b, ((twoPieces Y S d e hd he hdo heo hdd hee).part b).carrier →
        N.carrier),
      AreOrientedHomeomorphic orientedSphereThree.orientation S.orientation ∧
      (∀ l t, (T l t).proj ∈
          (twoPieces Y S d e hd he hdo heo hdd hee).interior true) ∧
      (twoPieces Y S d e hd he hdo heo hdd hee).IsGluedBy
        (fun _ : Unit => N) (fun _ => ()) f ∧
      ∃ g : Y.carrier → N.carrier, f true = g ∧ ∀ l t, (T l t).proj ∈ regularSet g ∧
        tangentMap (𝓡 3) (𝓡 3) g (T l t) = T' l t := by
  classical
  obtain ⟨disc, star, fY, fO, hdisc, hstar, hdd, hss, hcY, hcO, hsurj, hiY, hiO, hglue, hT⟩ := h
  set AY : Set Y.carrier := (⋃ i, disc i '' ball 0 1)ᶜ
  set AO : Set SphereThree := (⋃ i, star i '' ball 0 1)ᶜ
  set UY : Set Y.carrier := (⋃ i, disc i '' closedBall 0 1)ᶜ
  set UO : Set SphereThree := (⋃ i, star i '' closedBall 0 1)ᶜ
  have hUYA : UY ⊆ AY :=
    compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall)
  have hUOA : UO ⊆ AO :=
    compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall)
  have hUYo : IsOpen UY := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (hdisc i).1.continuous).isClosed).isOpen_compl
  have hUOo : IsOpen UO := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (hstar i).continuous).isClosed).isOpen_compl
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  -- the orientations of the pieces
  have hx : ∀ l t, (T l t).proj ∈ UY := fun l t hm' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm'
    exact (hdisc i).2 l t (image_subset_range _ _ hi)
  have hYo : ∀ x ∈ UY,
      IsTopologicallyOrientationPreservingAt Y.orientation N.orientation fY x := fun x hxU => by
    obtain ⟨hl, hp, -⟩ := hT ⟨0, hm⟩ 0
    exact Canon.IsTopologicallyOrientationPreservingAt.of_isPreconnected hUYo
      (Canon.isPreconnected_compl_balls (fun i => (hdisc i).1) hdd) (hcY.mono hUYA)
      (hiY.mono hUYA) (hx _ _) hxU
      (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hUYo (hx _ _)
        (hcY.mono hUYA) (hiY.mono hUYA) (hl.mdifferentiableAt (by simp))
        ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 hp))
  obtain ⟨o, ho, hOo⟩ := Canon.exists_orientation_preserved (N := N) hUOo
    (Canon.isPreconnected_compl_balls hstar hss) (hcO.mono hUOA) (hiO.mono hUOA)
  choose R hR using fun i => exists_isometry_disc (hdisc i).1
  have hball : ∀ i (v : E3), ‖R i v‖ = ‖v‖ := fun i => (R i).norm_map
  have hd : ∀ i, Topology.IsOpenEmbedding (disc i ∘ R i) := fun i =>
    (hdisc i).1.comp (R i).toHomeomorph.isOpenEmbedding
  have he : ∀ i, Topology.IsOpenEmbedding (star i ∘ R i) := fun i =>
    (hstar i).comp (R i).toHomeomorph.isOpenEmbedding
  -- the second disc of a pair is negative
  have heo : ∀ i,
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (star i ∘ R i) := by
    intro i
    rcases Canon.isTopologicallyOrientationPreserving_or_neg o (he i) with hpos | hneg
    swap
    · exact Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨(he i).continuous, fun v => by simpa using (hneg.at v).neg⟩
    exfalso
    -- a collar of the sphere off the other balls
    have key : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {b : ι → E3 → X}
        (hb : ∀ j, Topology.IsOpenEmbedding (b j))
        (hbb : Pairwise fun j l => Disjoint (b j '' closedBall 0 1) (b l '' closedBall 0 1)),
        ∃ ε : ℝ, 0 < ε ∧ ∀ v : E3, 1 ≤ ‖v‖ → ‖v‖ < 1 + ε →
          b i v ∈ (⋃ j, b j '' ball 0 1)ᶜ ∧
            (1 < ‖v‖ → b i v ∈ (⋃ j, b j '' closedBall 0 1)ᶜ) := by
      intro X _ _ b hb hbb
      have hopen : IsOpen (b i ⁻¹' (⋃ (j) (_ : j ≠ i), b j '' closedBall 0 1)ᶜ) :=
        (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
          ((isCompact_closedBall _ _).image (hb j).continuous).isClosed).isOpen_compl.preimage
            (hb i).continuous
      obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E3) 1).exists_thickening_subset_open hopen
        fun v hv hm' => by
          obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hm'
          exact disjoint_left.1 (hbb hji) hj (mem_image_of_mem _ hv)
      rw [thickening_closedBall hε zero_le_one] at hsub
      refine ⟨ε, hε, fun v h1 h2 => ?_⟩
      have hoff := hsub (mem_ball_zero_iff.2 (h2.trans_eq (add_comm 1 ε)))
      refine ⟨fun hm' => ?_, fun h hm' => ?_⟩ <;>
        obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 hm' <;>
        rcases eq_or_ne j i with rfl | hji
      · rw [(hb j).injective e, mem_ball_zero_iff] at hw
        exact h1.not_gt hw
      · exact hoff (mem_iUnion₂.2 ⟨j, hji, w, ball_subset_closedBall hw, e⟩)
      · rw [(hb j).injective e, mem_closedBall_zero_iff] at hw
        exact hw.not_gt h
      · exact hoff (mem_iUnion₂.2 ⟨j, hji, w, hw, e⟩)
    obtain ⟨ε₁, hε₁, hA₁⟩ := key (fun j => (hdisc j).1) hdd
    obtain ⟨ε₂, hε₂, hA₂⟩ := key hstar hss
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hY : ∀ v : E3, 1 ≤ ‖v‖ → ‖v‖ < 1 + ε →
        disc i (R i v) ∈ AY ∧ (1 < ‖v‖ → disc i (R i v) ∈ UY) := fun v h1 h2 => by
      have := hA₁ (R i v) (by rwa [hball])
        (by rw [hball]; linarith [min_le_left ε₁ ε₂])
      rwa [hball] at this
    have hO : ∀ v : E3, 1 ≤ ‖v‖ → ‖v‖ < 1 + ε →
        star i (R i v) ∈ AO ∧ (1 < ‖v‖ → star i (R i v) ∈ UO) := fun v h1 h2 => by
      have := hA₂ (R i v) (by rwa [hball])
        (by rw [hball]; linarith [min_le_right ε₁ ε₂])
      rwa [hball] at this
    obtain ⟨v, hv⟩ : ∃ v : E3, ‖v‖ = 1 + ε / 2 := ⟨(1 + ε / 2) • EuclideanSpace.single 0 1, by
      simp [norm_smul, abs_of_pos (by linarith : 0 < 1 + ε / 2)]⟩
    refine Canon.not_isTopologicallyOrientationPreservingAt_of_collars (N := N)
      (g := fY ∘ disc i ∘ R i) (h := fO ∘ star i ∘ R i) hε
      (hcY.comp (hd i).continuous.continuousOn fun w hw => (hY w hw.1 hw.2).1)
      (hcO.comp (he i).continuous.continuousOn fun w hw => (hO w hw.1 hw.2).1)
      (hiY.comp (hd i).injective.injOn fun w hw => (hY w hw.1 hw.2).1)
      (hiO.comp (he i).injective.injOn fun w hw => (hO w hw.1 hw.2).1)
      (fun w hw => ?_) (fun w z hw hw' hz hz' e => ?_) (.inl rfl) (v := v) (by linarith)
      (by linarith) ?_ ?_
    · have hw' := mem_sphere_zero_iff_norm.1 hw
      refine (hglue _ (hY w hw'.ge (by linarith)).1 _ (hO w hw'.ge (by linarith)).1).2
        ⟨i, R i w, ?_, rfl, rfl⟩
      rw [mem_sphere_zero_iff_norm, hball, hw']
    · obtain ⟨j, u, hu, -, e₂⟩ := (hglue _ (hY w hw hw').1 _ (hO z hz.le hz').1).1 e
      exact (hO z hz.le hz').2 hz (mem_iUnion.2 ⟨j, u, sphere_subset_closedBall hu, e₂.symm⟩)
    · have hvU := (hY v (by linarith) (by linarith)).2 (by linarith)
      exact (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        (hd i).continuous.continuousOn (hd i).injective.injOn hUYo hvU (hcY.mono hUYA)
        (hiY.mono hUYA) ((hR i).at v)).2 (hYo _ hvU)
    · have hvU := (hO v (by linarith) (by linarith)).2 (by linarith)
      exact (Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
        (he i).continuous.continuousOn (he i).injective.injOn hUOo hvU (hcO.mono hUOA)
        (hiO.mono hUOA) (hpos.at v)).2 (hOo _ hvU)
  -- the data
  let S : ClosedOrientedManifold 3 := { orientedSphereThree with orientation := o }
  have hdd' : Pairwise fun i j =>
      Disjoint ((disc i ∘ R i) '' closedBall 0 1) ((disc j ∘ R j) '' closedBall 0 1) :=
    fun i j hij => by
      simpa only [image_comp, LinearIsometryEquiv.image_closedBall, map_zero] using hdd hij
  have hee' : Pairwise fun i j =>
      Disjoint ((star i ∘ R i) '' closedBall 0 1) ((star j ∘ R j) '' closedBall 0 1) :=
    fun i j hij => by
      simpa only [image_comp, LinearIsometryEquiv.image_closedBall, map_zero] using hss hij
  set D := twoPieces Y S (fun i => disc i ∘ R i) (fun i => star i ∘ R i)
    hd he hR heo hdd' hee'
  have hmY : ∀ x : Y.carrier, (⟨true, x⟩ : D.Parts) ∈ D.exterior ↔ x ∈ AY := fun x => by
    rw [SphereGluingData.mem_exterior_iff]
    refine ⟨fun hx hm' => ?_, fun hx s b v hv e => ?_⟩
    · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hm'
      refine hx i true ((R i).symm w) ((LinearIsometryEquiv.norm_map _ _).trans_lt
        (mem_ball_zero_iff.1 hw)) (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) true)
          ?_)
      show x = disc i (R i ((R i).symm w))
      rw [(R i).apply_symm_apply, e]
    · obtain rfl : true = b := congrArg Sigma.fst e
      exact hx (mem_iUnion.2 ⟨s, R s v, mem_ball_zero_iff.2 (by rwa [hball]),
        (eq_of_heq (Sigma.mk.inj e).2).symm⟩)
  have hmO : ∀ x : SphereThree, (⟨false, x⟩ : D.Parts) ∈ D.exterior ↔ x ∈ AO := fun x => by
    rw [SphereGluingData.mem_exterior_iff]
    refine ⟨fun hx hm' => ?_, fun hx s b v hv e => ?_⟩
    · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hm'
      refine hx i false ((R i).symm w) ((LinearIsometryEquiv.norm_map _ _).trans_lt
        (mem_ball_zero_iff.1 hw)) (congrArg (Sigma.mk (β := fun a => (D.part a).carrier) false)
          ?_)
      show x = star i (R i ((R i).symm w))
      rw [(R i).apply_symm_apply, e]
    · obtain rfl : false = b := congrArg Sigma.fst e
      exact hx (mem_iUnion.2 ⟨s, R s v, mem_ball_zero_iff.2 (by rwa [hball]),
        (eq_of_heq (Sigma.mk.inj e).2).symm⟩)
  refine ⟨S, fun i => disc i ∘ R i, fun i => star i ∘ R i, hd, he, hR, heo, hdd', hee',
    (fun | true => fY | false => fO), ?_, fun l t => ?_, ⟨?_, ?_, ?_, fun b => ?_⟩, fY, rfl,
    fun l t => ⟨(hT l t).1, (hT l t).2.2⟩⟩
  · rcases ho with rfl | rfl
    · exact .refl _
    · exact Canon.exists_reversing_homeomorph_sphere (n := 3)
  · intro hm'
    obtain ⟨s, hs⟩ := mem_iUnion.1 hm'
    obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hs
    obtain rfl : b = true := congrArg Sigma.fst e
    exact (hdisc s).2 l t ⟨R s v, eq_of_heq (Sigma.mk.inj e).2⟩
  · rintro ⟨b, z⟩ hz
    rw [ContinuousWithinAt, nhdsWithin, Sigma.nhds_mk, ← Filter.map_inf_principal_preimage,
      Filter.tendsto_map'_iff]
    refine ((continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).tendsto _).comp ?_
    cases b
    · exact (hcO z ((hmO z).1 hz)).mono fun x hx => (hmO x).1 hx
    · exact (hcY z ((hmY z).1 hz)).mono fun x hx => (hmY x).1 hx
  · rintro ⟨⟨⟩, y⟩ -
    rcases hsurj.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨⟨true, x⟩, (hmY x).2 hx, rfl⟩
    · exact ⟨⟨false, x⟩, (hmO x).2 hx, rfl⟩
  · intro x hx y hy
    refine ⟨fun h => ?_, ?_⟩
    · have h' := congrArg (fun z : Σ _ : Unit, N.carrier => z.2) h
      have hrim : ∀ i (w : E3), w ∈ sphere (0 : E3) 1 → ∃ v ∈ sphere (0 : E3) 1, R i v = w :=
        fun i w hw => ⟨(R i).symm w, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            mem_sphere_zero_iff_norm.1 hw], (R i).apply_symm_apply w⟩
      obtain ⟨_ | _, x⟩ := x <;> obtain ⟨_ | _, y⟩ := y
      · exact .inl (congrArg (Sigma.mk false) (hiO ((hmO x).1 hx) ((hmO y).1 hy) h'))
      · obtain ⟨i, w, hw, e₁, e₂⟩ := (hglue y ((hmY y).1 hy) x ((hmO x).1 hx)).1 h'.symm
        obtain ⟨v, hv, rfl⟩ := hrim i w hw
        exact .inr ⟨i, false, v, hv, congrArg (Sigma.mk false) e₂, congrArg (Sigma.mk true) e₁⟩
      · obtain ⟨i, w, hw, e₁, e₂⟩ := (hglue x ((hmY x).1 hx) y ((hmO y).1 hy)).1 h'
        obtain ⟨v, hv, rfl⟩ := hrim i w hw
        exact .inr ⟨i, true, v, hv, congrArg (Sigma.mk true) e₁, congrArg (Sigma.mk false) e₂⟩
      · exact .inl (congrArg (Sigma.mk true) (hiY ((hmY x).1 hx) ((hmY y).1 hy) h'))
    · rintro (rfl | ⟨i, b, v, hv, rfl, rfl⟩)
      · rfl
      · have hv' : R i v ∈ sphere (0 : E3) 1 := by
          rwa [mem_sphere_zero_iff_norm, hball, ← mem_sphere_zero_iff_norm]
        cases b
        · exact congrArg (Sigma.mk ())
            ((hglue _ ((hmY _).1 hy) _ ((hmO _).1 hx)).2 ⟨i, R i v, hv', rfl, rfl⟩).symm
        · exact congrArg (Sigma.mk ())
            ((hglue _ ((hmY _).1 hx) _ ((hmO _).1 hy)).2 ⟨i, R i v, hv', rfl, rfl⟩)
  · cases b
    · have hint : ∀ x : D.interior false, (x.1 : SphereThree) ∈ UO := fun x hm' => by
        obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hm'
        refine SphereGluingData.notMem_interior_of_eq_discIn (s := i) (b := false)
          (v := (R i).symm w) ((LinearIsometryEquiv.norm_map _ _).trans_le
            (mem_closedBall_zero_iff.1 hw)) (congrArg (Sigma.mk false) ?_) x.2
        show x.1 = star i (R i ((R i).symm w))
        rw [(R i).apply_symm_apply]
        exact e.symm
      refine Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨(hcO.mono hUOA).comp_continuous continuous_subtype_val hint, fun x => ?_⟩
      refine (Canon.isTopologicallyOrientationPreservingAt_restrict_iff x).2 ?_
      exact hOo _ (hint x)
    · have hint : ∀ x : D.interior true, (x.1 : Y.carrier) ∈ UY := fun x hm' => by
        obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hm'
        refine SphereGluingData.notMem_interior_of_eq_discIn (s := i) (b := true)
          (v := (R i).symm w) ((LinearIsometryEquiv.norm_map _ _).trans_le
            (mem_closedBall_zero_iff.1 hw)) (congrArg (Sigma.mk true) ?_) x.2
        show x.1 = disc i (R i ((R i).symm w))
        rw [(R i).apply_symm_apply]
        exact e.symm
      refine Canon.isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨(hcY.mono hUYA).comp_continuous continuous_subtype_val hint, fun x => ?_⟩
      refine (Canon.isTopologicallyOrientationPreservingAt_restrict_iff x).2 ?_
      exact hYo _ (hint x)
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- **Joins with the sphere.**  A presentation of a manifold with loops gives one of its join
with the sphere along `n` pairs of discs off the loops, with `n - 1` more 1-handles and the
number times the `(n - 1)`-st power of the dimension. -/
theorem IsPairPresentation.exists_of_isSphereJoin {ι : Type} [Finite ι] [Nonempty ι]
    {Y N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier] {m : ℕ} (hm : 0 < m)
    {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {T' : Fin m → ℝ → TangentBundle (𝓡 3) N.carrier} {F K : SpatialFramedLink}
    {e : Fin m ≃ Fin K.numComponents} (hjoin : ChainMail.IsSphereJoin ι Y T N T')
    (hP : IsPairPresentation Y T F K e) :
    ∃ J : SpatialFramedLink, IsPairPresentation N T' J K e ∧
      oneHandleCount J = oneHandleCount F + (Nat.card ι - 1) ∧
      ∀ W : Fin K.numComponents → SimpleClass C → k,
        pairValue k J K W = sphericalDim k C ^ (Nat.card ι - 1) * pairValue k F K W := by
  classical
  have : ConnectedSpace Y.carrier := by
    obtain ⟨-, τ, ψ, σ, -, g, -⟩ := id hP
    exact g.connectedSpace
  obtain ⟨S, d, d', hd, hd', hdo, hdo', hdd, hdd', f, hS, hTi, hf, fY, hfY, hT⟩ :=
    exists_isGluedBy_twoPieces hm hjoin
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  have hk : Injective fun _ : Unit => s₀ := fun _ _ _ => rfl
  obtain ⟨f₀, hf₀, hf₀id⟩ := exists_isGluedBy_sphere (hd := hd) (he := hd') (hdo := hdo)
    (heo := hdo') (hdd := hdd) (hee := hdd') hS s₀ hk
  let l : {s // s ≠ s₀} → ι := Subtype.val
  have hdisj : ∀ (s : Unit) t, (fun _ : Unit => s₀) s ≠ l t := fun _ t => t.2.symm
  set E := hf₀.induced Subtype.val_injective hdisj
  have hTE : ∀ i t, (T i t).proj ∈ E.interior () := fun i t => by
    have := (mem_interior_induced hf₀ Subtype.val_injective hdisj (hTi i t)).2
    rwa [hf₀id] at this
  obtain ⟨N', g, J, hg, hgreg, hJ, hcount, hval⟩ :=
    IsPairPresentation.exists_isGluedBy (k := k) (C := C) (D := E) hP hTE
  have hcomp := hf₀.compose (E := E)
    (fun s => (eq_or_ne s s₀).imp (fun e => ⟨(), e.symm⟩) fun e => ⟨⟨s, e⟩, rfl⟩) hdisj hg
    fun t b _ hv => hf₀.induced_discIn Subtype.val_injective hdisj t b hv
  have hcard : Nat.card {s // s ≠ s₀} = Nat.card ι - 1 := by
    have := Fintype.ofFinite ι
    simp
  rw [hcard] at hcount hval
  refine ⟨J, ?_, hcount, hval⟩
  have key := IsPairPresentation.of_isGluedBy (a := true) (T := T) hcomp hf
    hTi (fun i t => by rw [hf₀id]; exact hgreg i t) (fun i t => by rw [hfY]; exact (hT i t).1)
    (by rw [hf₀id]; exact hJ)
  rw [hfY] at key
  exact (funext₂ fun i t => ((hT i t).2).symm : T' = _) ▸ key

end HandleCalculus

end
