/-
Tests for connected sums of oriented topological manifolds.
-/
import Canon.Lemmas.Checks.TopManifold.BallGluing
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneSquares
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Riemannian.Elliptisation.SumGroup
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.ConnectedSum.Sphere
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.PreservesOnOpen
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.TopManifold.ConnectedSum
import Canon.TopManifold.ConnectedSum.Witnesses.FlatBall
import Canon.TopManifold.OrientationPreserving.Sanity

/-!
# Tests for `TopManifold.IsConnectedSum`

* Laws: symmetry (`isConnectedSum_symm`), invariance under orientation-preserving homeomorphisms
  of the sum and of a summand (`isConnectedSum_of_homeomorphic`,
  `isConnectedSum_of_homeomorphic_left`, `isConnectedSum_of_homeomorphic_right`), associativity
  (`exists_isConnectedSum_assoc`), the sphere as unit (`isConnectedSum_sphere_right`,
  `isConnectedSum_sphere_right_iff`) and reversal of all orientations (`isConnectedSum_neg`).
* Closed manifolds have closed sums (`exists_isConnectedSum_closed`).  From dimension three on the
  fundamental group of a sum is a free product (`nonempty_coprod_mulEquiv_of_isConnectedSum`).
* Closed examples: `T³ # T³` (`exists_isConnectedSum_torus`), `ℂP² # ℂP²` and `ℂP² # -ℂP²`
  (`exists_isConnectedSum_projectivePlane`), while the 3-sphere is no sum with a 3-torus
  (`not_isConnectedSum_torus_sphere`).
* Shape: a sum is the union of the summands minus the open unit balls of the charts, meeting in
  the identified spheres (`isConnectedSum_ball_form`); sums of compact manifolds are compact
  (`compactSpace_of_isConnectedSum`), sums of manifolds that points do not disconnect are
  connected (`connectedSpace_of_isConnectedSum`), and the boundary of the sum comes from the
  boundaries of the summands (`mem_boundary_iff_of_isConnectedSum`).
* The sign rule: if one chart preserves an orientation of `ℝⁿ`, `n > 0`, the other reverses it
  (`exists_charts_opposite_of_isConnectedSum`).
* Values: the sphere is the sum of two spheres (`isConnectedSum_sphere`), Euclidean space is the
  sum of itself and a sphere (`isConnectedSum_euclidean_sphere`), and punctured Euclidean space
  is the sum of two copies of Euclidean space (`exists_isConnectedSum_punctured`).
* Agreement: for `n > 0` the relation holds exactly for the gluings of the source, of the summands
  minus locally flat open balls along the boundary spheres (`IsBallGluing`,
  `isConnectedSum_iff_gluing`).
* The pieces of a smooth connected sum form a topological one
  (`exists_pieces_of_smooth_isConnectedSum`).
* Non-example: Euclidean space is no sum of two spheres (`not_isConnectedSum_sphere_euclidean`).
* Dimension zero: two points and a point make a point, the kept point keeping its sign
  (`exists_isConnectedSum_two_points`, `not_isConnectedSum_left_sign`,
  `not_isConnectedSum_right_sign`), and the kept points of the two summands stay distinct
  (`not_isConnectedSum_of_subsingleton`).  Two single points have no sum
  (`not_isConnectedSum_points`), where the gluing would give the empty manifold.
-/

namespace TopManifold

open AlgebraicTopology Set Topology Metric DoubleModels
open scoped Manifold

section Calculus

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- The inverse of an orientation-preserving open embedding preserves orientation on its image. -/
theorem preservesOn_leftInverse [T2Space M] [T2Space N] {o : Orientation n M}
    {o' : Orientation n N} {f : M → N} (hf : IsOpenEmbedding f) (h : o.PreservesOn o' f univ)
    {g : N → M} (hg : ∀ x, g (f x) = x) : o'.PreservesOn o g (range f) := by
  have hU : IsOpen (range f) := hf.isOpen_range
  let F : ↥(manifoldInterior n M) → ↥(manifoldInterior n N) :=
    fun x => ⟨f x, (mem_manifoldInterior_iff_of_isOpenEmbedding hf x.1).2 x.2⟩
  have hF : IsOpenEmbedding F :=
    ((manifoldInterior n N).restrictPreimage_isOpenEmbedding hf).comp (Homeomorph.setCongr
      (Set.ext fun x => (mem_manifoldInterior_iff_of_isOpenEmbedding hf x).symm :
        manifoldInterior n M = f ⁻¹' manifoldInterior n N)).isOpenEmbedding
  have hm : ∀ y : ↥(manifoldInterior n N), (y : N) ∈ range f → g y ∈ manifoldInterior n M := by
    rintro ⟨_, hy⟩ ⟨x, rfl⟩
    rw [hg]
    exact (mem_manifoldInterior_iff_of_isOpenEmbedding hf x).1 hy
  let G : {y : ↥(manifoldInterior n N) // (y : N) ∈ range f} → ↥(manifoldInterior n M) :=
    fun y => ⟨g y.1, hm y.1 y.2⟩
  have hFG : ∀ y, F (G y) = y.1 := fun y => by
    obtain ⟨x, hx⟩ := y.2
    refine Subtype.ext ?_
    change f (g y.1.1) = y.1.1
    rw [← hx, hg]
  have hGc : Continuous G := hF.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun y => (hFG y).symm)
  have hGi : Function.Injective G := fun a b hab =>
    Subtype.ext ((hFG a).symm.trans ((congrArg F hab).trans (hFG b)))
  refine (Orientation.preservesOn_iff_of_isOpen hU).2 ⟨hm, hGc, hGi, fun y => ?_⟩
  obtain ⟨β, hβ⟩ :=
    (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_val_of_isOpen hU) y n).2 (o'.toFun y.1).val
  refine ⟨β, hβ, (homologyAlong.bijective_map ℤ F hF (G y) n).1 ?_⟩
  have key : ∀ (k : {y : ↥(manifoldInterior n N) // (y : N) ∈ range f} → ↥(manifoldInterior n N))
      (_ : k = Subtype.val) (hk : Continuous k) (hki : Function.Injective k),
      (homologyAlong.map ℤ k hk hki y n).hom β = (o'.toFun (k y)).val := by
    rintro k rfl hk hki
    exact hβ
  have h₂ := PreservesOn.map_eq h isOpen_univ id continuous_id Function.injective_id
    (fun _ => trivial) F hF.continuous hF.injective (fun _ => rfl) (G y) (o.toFun (G y)).val
    (homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl)
      (i := n) (fun z => (o.toFun z).val) (G y))
  refine (homologyAlong.map_map ℤ G hGc hGi F hF.continuous hF.injective y n β).trans ?_
  exact (key (F ∘ G) (funext hFG) _ _).trans h₂.symm

/-- Two orientations of Euclidean space are equal or opposite. -/
theorem orientation_euclideanSpace_eq_or_eq_neg {n : ℕ}
    (o o' : Orientation n (EuclideanSpace ℝ (Fin n))) :
    o = o' ∨ ∀ x, (o'.toFun x).val = -(o.toFun x).val := by
  have hconn : IsConnected (manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    manifoldInterior_euclideanSpace n ▸ isConnected_univ
  have : ConnectedSpace ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    Subtype.connectedSpace hconn
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))))
  obtain ⟨e, he⟩ := exists_chart_of_orientation o x₀
  rcases localOrientation_int_eq_or_eq_neg e he (o.toFun x₀) (o'.toFun x₀) with h | h
  · exact Or.inl (orientation_eq_of_val_eq o o' h.symm)
  · obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
    obtain rfl := orientation_eq_of_val_eq o' o₁ (h.trans (ho₁ x₀).symm)
    exact Or.inr ho₁

/-- An orientation whose negative is `o'` is the negative of `o'`. -/
theorem val_eq_neg_symm {o o' : Orientation n M} (h : ∀ x, (o'.toFun x).val = -(o.toFun x).val)
    (x : ↥(manifoldInterior n M)) : (o.toFun x).val = -(o'.toFun x).val := by
  rw [h x, neg_neg]

end Calculus

section Laws

variable {n : ℕ} {M N P M' N' P' : OrientedManifold.{0} n}

/-- The inversion maps the punctured space to itself. -/
theorem inversion_ne_zero' {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hx

/-- **Property.**  The connected sum is symmetric in its summands. -/
theorem isConnectedSum_symm (h : IsConnectedSum M N P) : IsConnectedSum N M P := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h9' : ∀ y, y ≠ 0 → j₂ (i₂ y) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 y)) := fun y hy => by
    rw [h9 _ (inversion_ne_zero' hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine ⟨i₂, i₁, j₂, j₁, h2, h1, h4, h3, h6, h5, by rw [union_comm, h7], ?_, h9'⟩
  rw [inter_comm, h8]
  ext p
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, inversion_ne_zero' hx, rfl⟩, (h9 x hx).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, inversion_ne_zero' hy, rfl⟩, (h9' y hy).symm⟩

/-- **Property.**  A manifold homeomorphic to a sum, orientations included, is a sum of the same
manifolds. -/
theorem isConnectedSum_of_homeomorphic (h : IsConnectedSum M N P) (e : P.Homeomorphic P') :
    IsConnectedSum M N P' := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨f, hf⟩ := e
  have := P.t2Space
  refine ⟨i₁, i₂, f ∘ j₁, f ∘ j₂, h1, h2, f.isOpenEmbedding.comp h3, f.isOpenEmbedding.comp h4,
    PreservesOn.comp h5 hf isOpen_univ (mapsTo_univ _ _),
    PreservesOn.comp h6 hf isOpen_univ (mapsTo_univ _ _), ?_, ?_, fun x hx => congrArg f (h9 x hx)⟩
  · rw [image_comp, image_comp, ← image_union, h7, image_univ]
    exact f.surjective.range_eq
  · rw [image_comp, image_comp, ← image_inter f.injective, h8, image_comp]

/-- **Property.**  A summand may be replaced by a homeomorphic oriented manifold. -/
theorem isConnectedSum_of_homeomorphic_left (h : IsConnectedSum M N P) (e : M.Homeomorphic M') :
    IsConnectedSum M' N P := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨g, hg⟩ := homeomorphic_symm e
  have := M.t2Space
  have := M'.t2Space
  have hmaps : MapsTo g {g.symm (i₁ 0)}ᶜ {i₁ 0}ᶜ := fun x hx hgx =>
    hx ((g.symm_apply_apply x).symm.trans (congrArg g.symm hgx))
  have himage : g '' {g.symm (i₁ 0)}ᶜ = {i₁ 0}ᶜ := by
    rw [image_compl_eq g.bijective, image_singleton, g.apply_symm_apply]
  refine ⟨g.symm ∘ i₁, i₂, j₁ ∘ g, j₂, g.symm.isOpenEmbedding.comp h1, h2, ?_, h4,
    PreservesOn.comp (PreservesOn.mono hg (subset_univ _)) h5
      isOpen_compl_singleton hmaps, h6, ?_, ?_, fun x hx => ?_⟩
  · let q : ({g.symm (i₁ 0)}ᶜ : Set M'.carrier) → ({i₁ 0}ᶜ : Set M.carrier) :=
      fun x => ⟨g x, hmaps x.2⟩
    have hq : IsOpenEmbedding q := IsOpenEmbedding.of_comp _
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (g.isOpenEmbedding.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
    exact h3.comp hq
  · rw [Function.comp_apply, image_comp, himage]
    exact h7
  · rw [Function.comp_apply, image_comp, himage, h8]
    simp only [image_image, Function.comp_apply, g.apply_symm_apply]
  · simp only [Function.comp_apply, g.apply_symm_apply]
    exact h9 x hx

/-- **Property.**  The same for the second summand. -/
theorem isConnectedSum_of_homeomorphic_right (h : IsConnectedSum M N P) (e : N.Homeomorphic N') :
    IsConnectedSum M N' P :=
  isConnectedSum_symm (isConnectedSum_of_homeomorphic_left (isConnectedSum_symm h) e)

/-- **Property (the form with balls removed).**  The sum is the union of the two summands minus
the open unit balls of the charts, embedded, meeting exactly along the two unit spheres, which
are identified by the charts. -/
theorem isConnectedSum_ball_form (h : IsConnectedSum M N P) :
    ∃ (i₁ : EuclideanSpace ℝ (Fin n) → M.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → N.carrier)
      (j₁ : M.carrier → P.carrier) (j₂ : N.carrier → P.carrier),
      IsOpenEmbedding i₁ ∧ IsOpenEmbedding i₂ ∧
      ContinuousOn j₁ (i₁ '' ball 0 1)ᶜ ∧ InjOn j₁ (i₁ '' ball 0 1)ᶜ ∧
      ContinuousOn j₂ (i₂ '' ball 0 1)ᶜ ∧ InjOn j₂ (i₂ '' ball 0 1)ᶜ ∧
      j₁ '' (i₁ '' ball 0 1)ᶜ ∪ j₂ '' (i₂ '' ball 0 1)ᶜ = univ ∧
      j₁ '' (i₁ '' ball 0 1)ᶜ ∩ j₂ '' (i₂ '' ball 0 1)ᶜ = j₁ '' (i₁ '' sphere 0 1) ∧
      ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, j₁ (i₁ u) = j₂ (i₂ u) := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩ := h
  have h9' : ∀ y, y ≠ 0 → j₂ (i₂ y) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 y)) := fun y hy => by
    rw [h9 _ (inversion_ne_zero' hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hsub₁ : (i₁ '' ball 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set M.carrier) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hsub₂ : (i₂ '' ball 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set N.carrier) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hinj₁ : InjOn j₁ {i₁ 0}ᶜ := injOn_iff_injective.2 h3.injective
  have hinj₂ : InjOn j₂ {i₂ 0}ᶜ := injOn_iff_injective.2 h4.injective
  have hsph : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, j₁ (i₁ u) = j₂ (i₂ u) := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_mem_sphere hu one_ne_zero
    have := h9 u hu0
    rwa [EuclideanGeometry.inversion_of_mem_sphere hu] at this
  have hlt : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → dist x 0 < 1 →
      ¬ dist (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 x) 0 < 1 := by
    intro x hx hx1 hlt
    rw [EuclideanGeometry.dist_inversion_center, one_pow, div_lt_one (dist_pos.2 hx)] at hlt
    linarith
  refine ⟨i₁, i₂, j₁, j₂, h1, h2, (continuousOn_iff_continuous_domRestrict.2 h3.continuous).mono
    hsub₁, hinj₁.mono hsub₁, (continuousOn_iff_continuous_domRestrict.2 h4.continuous).mono hsub₂,
    hinj₂.mono hsub₂, ?_, ?_, hsph⟩
  · refine eq_univ_of_forall fun p => ?_
    rcases (h7.symm ▸ mem_univ p : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ) with
      ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · by_cases hmb : m ∈ i₁ '' ball 0 1
      · obtain ⟨x, hx, rfl⟩ := hmb
        have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        refine Or.inr ⟨i₂ (EuclideanGeometry.inversion 0 1 x), ?_, (h9 x hx0).symm⟩
        rintro ⟨y, hy, hyx⟩
        exact hlt x hx0 (mem_ball.1 hx) (mem_ball.1 (h2.injective hyx ▸ hy))
      · exact Or.inl ⟨m, hmb, rfl⟩
    · by_cases hmb : m ∈ i₂ '' ball 0 1
      · obtain ⟨x, hx, rfl⟩ := hmb
        have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        refine Or.inl ⟨i₁ (EuclideanGeometry.inversion 0 1 x), ?_, (h9' x hx0).symm⟩
        rintro ⟨y, hy, hyx⟩
        exact hlt x hx0 (mem_ball.1 hx) (mem_ball.1 (h1.injective hyx ▸ hy))
      · exact Or.inr ⟨m, hmb, rfl⟩
  · ext p
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, m', hm', hmm'⟩
      have hp : j₁ m ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
        ⟨⟨m, hsub₁ hm, rfl⟩, ⟨m', hsub₂ hm', hmm'⟩⟩
      rw [h8] at hp
      obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ := hp
      have hxm' : i₁ x = m := hinj₁ (fun h0 => hx (h1.injective h0)) (hsub₁ hm) hxm
      have hm'x : m' = i₂ (EuclideanGeometry.inversion 0 1 x) :=
        hinj₂ (hsub₂ hm') (fun h0 => inversion_ne_zero' hx (h2.injective h0))
          (by rw [hmm', ← hxm, h9 x hx])
      have hx1 : ¬ dist x 0 < 1 := fun h' => hm ⟨x, mem_ball.2 h', hxm'⟩
      have hx2 : ¬ dist (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 x) 0 < 1 :=
        fun h' => hm' ⟨_, mem_ball.2 h', hm'x.symm⟩
      rw [EuclideanGeometry.dist_inversion_center, one_pow, div_lt_one (dist_pos.2 hx)] at hx2
      exact ⟨i₁ x, ⟨x, mem_sphere.2 (by linarith), rfl⟩, by rw [hxm']⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu1 : dist u 0 = 1 := mem_sphere.1 hu
      refine ⟨⟨i₁ u, ?_, rfl⟩, i₂ u, ?_, (hsph u hu).symm⟩
      · rintro ⟨y, hy, hyu⟩
        rw [h1.injective hyu, mem_ball, hu1] at hy
        exact lt_irrefl _ hy
      · rintro ⟨y, hy, hyu⟩
        rw [h2.injective hyu, mem_ball, hu1] at hy
        exact lt_irrefl _ hy

/-- **Property.**  A connected sum of compact manifolds is compact. -/
theorem compactSpace_of_isConnectedSum [CompactSpace M.carrier] [CompactSpace N.carrier]
    (h : IsConnectedSum M N P) : CompactSpace P.carrier := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, hc₁, -, hc₂, -, hu, -⟩ := isConnectedSum_ball_form h
  refine ⟨?_⟩
  rw [← hu]
  exact ((h1.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn hc₁).union
    ((h2.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn hc₂)

/-- **Property.**  In positive dimension, a sum of manifolds which no point disconnects is
connected. -/
theorem connectedSpace_of_isConnectedSum [NeZero n] (h : IsConnectedSum M N P)
    (hM : ∀ p : M.carrier, IsPreconnected ({p}ᶜ : Set M.carrier))
    (hN : ∀ q : N.carrier, IsPreconnected ({q}ᶜ : Set N.carrier)) :
    ConnectedSpace P.carrier := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, -, h9⟩ := h
  have hx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simp
  have hA : IsPreconnected (j₁ '' {i₁ 0}ᶜ) :=
    (hM _).image _ (continuousOn_iff_continuous_domRestrict.2 h3.continuous)
  have hB : IsPreconnected (j₂ '' {i₂ 0}ᶜ) :=
    (hN _).image _ (continuousOn_iff_continuous_domRestrict.2 h4.continuous)
  have hU : IsPreconnected (univ : Set P.carrier) := by
    rw [← h7]
    exact hA.union _ ⟨_, fun h0 => hx (h1.injective h0), rfl⟩
      ⟨_, fun h0 => inversion_ne_zero' hx (h2.injective h0), (h9 _ hx).symm⟩ hB
  have : PreconnectedSpace P.carrier := ⟨hU⟩
  exact { toNonempty := ⟨j₁ (i₁ (EuclideanSpace.single 0 1))⟩ }

/-- **Property.**  The boundary of the sum is formed by the boundaries of the summands. -/
theorem mem_boundary_iff_of_isConnectedSum [NeZero n] (h : IsConnectedSum M N P) :
    ∃ (a : M.carrier) (b : N.carrier) (j₁ : M.carrier → P.carrier) (j₂ : N.carrier → P.carrier),
      j₁ '' {a}ᶜ ∪ j₂ '' {b}ᶜ = univ ∧
      (∀ x ≠ a, (j₁ x ∈ boundary n P.carrier ↔ x ∈ boundary n M.carrier)) ∧
      ∀ y ≠ b, (j₂ y ∈ boundary n P.carrier ↔ y ∈ boundary n N.carrier) := by
  obtain ⟨i₁, i₂, j₁, j₂, -, -, h3, h4, -, -, h7, -, -⟩ := h
  have := M.t2Space
  have := N.t2Space
  refine ⟨i₁ 0, i₂ 0, j₁, j₂, h7, fun x hx => ?_, fun y hy => ?_⟩
  · exact (mem_boundary_iff_of_isOpenEmbedding h3 ⟨x, hx⟩).trans
      (mem_boundary_iff_of_isOpenEmbedding isOpen_compl_singleton.isOpenEmbedding_subtypeVal
        (⟨x, hx⟩ : ({i₁ 0}ᶜ : Set M.carrier))).symm
  · exact (mem_boundary_iff_of_isOpenEmbedding h4 ⟨y, hy⟩).trans
      (mem_boundary_iff_of_isOpenEmbedding isOpen_compl_singleton.isOpenEmbedding_subtypeVal
        (⟨y, hy⟩ : ({i₂ 0}ᶜ : Set N.carrier))).symm

/-- The charts of the two pieces of a sum: one preserves an orientation of `ℝⁿ`, which the other
reverses. -/
theorem exists_opposite_of_pieces [NeZero n] {i₁ : EuclideanSpace ℝ (Fin n) → M.carrier}
    {i₂ : EuclideanSpace ℝ (Fin n) → N.carrier} {j₁ : M.carrier → P.carrier}
    {j₂ : N.carrier → P.carrier} (h1 : IsOpenEmbedding i₁) (h2 : IsOpenEmbedding i₂)
    (h5 : M.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ)
    (h6 : N.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ)
    (h9 : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    ∃ o o' : Orientation n (EuclideanSpace ℝ (Fin n)), (∀ x, (o'.toFun x).val = -(o.toFun x).val) ∧
      o.PreservesOn M.orientation i₁ univ ∧ o'.PreservesOn N.orientation i₂ univ := by
  have := M.t2Space
  have := N.t2Space
  have := P.t2Space
  obtain ⟨o, ho⟩ := exists_orientation_preservesOn h1 M.orientation
  obtain ⟨o₂, ho₂⟩ := exists_orientation_preservesOn h2 N.orientation
  refine ⟨o, o₂, ?_, ho, ho₂⟩
  rcases orientation_euclideanSpace_eq_or_eq_neg o o₂ with rfl | hneg
  · exfalso
    obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
    obtain ⟨oP, hoP⟩ := exists_orientation_neg P.orientation
    have hm₁ : MapsTo i₁ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) {i₁ 0}ᶜ :=
      fun x hx h0 => hx (h1.injective h0)
    have hm₂ : MapsTo i₂ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) {i₂ 0}ᶜ :=
      fun x hx h0 => hx (h2.injective h0)
    have a : o.PreservesOn P.orientation (j₂ ∘ i₂) {0}ᶜ :=
      PreservesOn.comp (PreservesOn.mono ho₂ (subset_univ _)) h6
        isOpen_compl_singleton hm₂
    have b : o₁.PreservesOn oP (j₁ ∘ i₁) {0}ᶜ :=
      PreservesOn.neg (PreservesOn.comp
        (PreservesOn.mono ho (subset_univ _)) h5
        isOpen_compl_singleton hm₁) ho₁ hoP
    have c : o.PreservesOn oP (j₂ ∘ i₂) {0}ᶜ :=
      PreservesOn.congr (PreservesOn.comp (preservesOn_inversion ho₁) b isOpen_compl_singleton
        fun x hx => inversion_ne_zero' hx) fun x hx => by
          simp only [Function.comp_apply]
          rw [h9 _ (inversion_ne_zero' hx), EuclideanGeometry.inversion_inversion _ one_ne_zero]
    let x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
      ⟨EuclideanSpace.single 0 1, by rw [manifoldInterior_euclideanSpace]; trivial⟩
    obtain ⟨hy, e⟩ := PreservesOn.val_eq_val a c isOpen_compl_singleton x (by simp [x])
    obtain ⟨φ, hφ⟩ := exists_chart_of_orientation P.orientation ⟨_, hy⟩
    exact neg_localOrientation_int_ne φ hφ (P.orientation.toFun ⟨_, hy⟩) ((hoP _).symm.trans e.symm)
  · exact hneg

/-- **Property (the sign rule).**  In positive dimension a sum has charts `i₁`, `i₂` and an
orientation of `ℝⁿ` which the first chart preserves and the second reverses. -/
theorem exists_charts_opposite_of_isConnectedSum [NeZero n] (h : IsConnectedSum M N P) :
    ∃ (i₁ : EuclideanSpace ℝ (Fin n) → M.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → N.carrier)
      (o o' : Orientation n (EuclideanSpace ℝ (Fin n))),
      IsOpenEmbedding i₁ ∧ IsOpenEmbedding i₂ ∧ (∀ x, (o'.toFun x).val = -(o.toFun x).val) ∧
      o.PreservesOn M.orientation i₁ univ ∧ o'.PreservesOn N.orientation i₂ univ := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, -, -, h5, h6, -, -, h9⟩ := h
  obtain ⟨o, o', h⟩ := exists_opposite_of_pieces h1 h2 h5 h6 h9
  exact ⟨i₁, i₂, o, o', h1, h2, h⟩

/-- **Agreement with the smooth notion.**  The two pieces of a smooth oriented connected sum,
which preserve the smooth orientations, form a connected sum in the topological sense for any
topological orientations which they preserve. -/
theorem exists_pieces_of_smooth_isConnectedSum [NeZero n] {M N P : OrientedManifold.{0} n}
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [ChartedSpace H M.carrier] [IsManifold I (⊤ : ℕ∞) M.carrier] [ChartedSpace H N.carrier]
    [IsManifold I (⊤ : ℕ∞) N.carrier] [ChartedSpace H P.carrier]
    [IsManifold I (⊤ : ℕ∞) P.carrier] {oM : Manifold.Orientation I M.carrier}
    {oN : Manifold.Orientation I N.carrier} {oP : Manifold.Orientation I P.carrier}
    (h : Manifold3.IsConnectedSum oM oN oP) :
    ∃ (p : M.carrier) (q : N.carrier) (j₁ : M.carrier → P.carrier) (j₂ : N.carrier → P.carrier),
      (∀ x, x ≠ p → oM.PreservesAt oP j₁ x) ∧ (∀ y, y ≠ q → oN.PreservesAt oP j₂ y) ∧
        (M.orientation.PreservesOn P.orientation j₁ {p}ᶜ →
          N.orientation.PreservesOn P.orientation j₂ {q}ᶜ → IsConnectedSum M N P) := by
  have := M.t2Space
  have := N.t2Space
  have hres : ∀ {X : Type} [TopologicalSpace X] {s : Set X} {f : X → P.carrier}, IsOpen s →
      IsLocalHomeomorphOn f s → InjOn f s → IsOpenEmbedding (s.domRestrict f) := by
    intro X _ s f hs hf hi
    have hloc : IsLocalHomeomorph (s.domRestrict f) :=
      isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
        (hf.comp hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
          fun x _ => x.2)
    exact hloc.isOpenEmbedding_of_injective (injOn_iff_injective.1 hi)
  obtain ⟨i₁, i₂, j₁, j₂, h1, h1i, h2, h2i, -, h3, h3i, h4, h4i, h5, h6, h7, h8, h9⟩ :=
    Manifold3.isConnectedSum_iff_mapsInto.1 h
  exact ⟨i₁ 0, i₂ 0, j₁, j₂, h5, h6, fun hp hq => ⟨i₁, i₂, j₁, j₂,
    h1.isLocalHomeomorph.isOpenEmbedding_of_injective h1i,
    h2.isLocalHomeomorph.isOpenEmbedding_of_injective h2i,
    hres isOpen_compl_singleton h3.isLocalHomeomorphOn h3i,
    hres isOpen_compl_singleton h4.isLocalHomeomorphOn h4i, hp, hq, h7, h8, h9⟩⟩

end Laws

section Gluing

variable {n : ℕ} {M P : Type} [TopologicalSpace M] [TopologicalSpace P]

/-- Orientations of the source which a map sends to the same orientation agree. -/
theorem val_eq_of_preservesOn [T2Space M] [T2Space P] {o o₁ : Orientation n M}
    {o' : Orientation n P} {j : M → P} (hj : IsOpenEmbedding j) {V : Set M} (hV : IsOpen V)
    (h : o.PreservesOn o' j V) (h₁ : o₁.PreservesOn o' j univ) (x : ↥(manifoldInterior n M))
    (hx : (x : M) ∈ V) : (o.toFun x).val = (o₁.toFun x).val := by
  have : Nonempty M := ⟨x⟩
  let g := Function.invFun j
  have hg : ∀ x, g (j x) = x := Function.leftInverse_invFun hj.injective
  have h₂ : o.PreservesOn o₁ id V := PreservesOn.congr (PreservesOn.comp h
    (preservesOn_leftInverse hj h₁ hg) hj.isOpen_range fun _ _ => mem_range_self _) fun x _ => hg x
  obtain ⟨hy, e⟩ := PreservesOn.val_eq_val (preservesOn_id o V) h₂ hV x hx
  exact e

/-- A map preserves orientation on an open set if its restriction does. -/
theorem preservesOn_of_domRestrict [T2Space M] [T2Space P] {o : Orientation n M}
    {o' : Orientation n P} {j : M → P} {W : Set M} (hW : IsOpen W) {oW : Orientation n W}
    (h : oW.PreservesOn o Subtype.val univ) (hj : oW.PreservesOn o' (W.domRestrict j) univ) :
    o.PreservesOn o' j W := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact preservesOn_of_forall_notMem o o' j fun x hx => hx.elim
  have : Nonempty W := ⟨⟨w₀, hw₀⟩⟩
  have hv : IsOpenEmbedding (Subtype.val : W → M) := hW.isOpenEmbedding_subtypeVal
  let g := Function.invFun (Subtype.val : W → M)
  have hg : ∀ x : W, g x = x := Function.leftInverse_invFun hv.injective
  have h₁ := preservesOn_leftInverse hv h hg
  rw [Subtype.range_coe] at h₁
  exact PreservesOn.congr (PreservesOn.comp h₁ hj isOpen_univ (mapsTo_univ _ _)) fun x hx =>
    congrArg j (congrArg Subtype.val (hg ⟨x, hx⟩))

/-- An open embedding of an open set preserves orientation there if it does so on an open part
which is met by a coordinate ball round every other point. -/
theorem preservesOn_of_forall_ball [T2Space M] [T2Space P] {o : Orientation n M}
    {o' : Orientation n P} {j : M → P} {W V : Set M} (hW : IsOpen W)
    (hj : IsOpenEmbedding (W.domRestrict j)) (hV : IsOpen V) (h : o.PreservesOn o' j V)
    (hm : ∀ x ∈ W, x ∉ V → ∃ ε : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding ε ∧ range ε ⊆ W ∧
      x ∈ range ε ∧ (range ε ∩ V).Nonempty) : o.PreservesOn o' j W := by
  have hv : IsOpenEmbedding (Subtype.val : W → M) := hW.isOpenEmbedding_subtypeVal
  obtain ⟨oW, hoW⟩ := exists_orientation_preservesOn hv o
  obtain ⟨o₁, ho₁⟩ := exists_orientation_preservesOn hj o'
  have hVo : IsOpen (Subtype.val ⁻¹' V : Set W) := hV.preimage continuous_subtype_val
  have key : ∀ x : ↥(manifoldInterior n W), (x : W).1 ∈ V → (oW.toFun x).val = (o₁.toFun x).val :=
    fun x hx => val_eq_of_preservesOn hj hVo (PreservesOn.comp
      (PreservesOn.mono hoW (subset_univ _)) h hV fun _ h => h) ho₁ x hx
  have e : oW = o₁ := (orientation_eq_iff oW o₁).2 fun x => by
    by_cases hx : (x : W).1 ∈ V
    · exact key x hx
    obtain ⟨ε, hε, hεW, ⟨a, ha⟩, _, ⟨b, rfl⟩, hb⟩ := hm _ x.1.2 hx
    let η : EuclideanSpace ℝ (Fin n) → W := fun y => ⟨ε y, hεW (mem_range_self y)⟩
    have hη : IsOpenEmbedding η := IsOpenEmbedding.of_comp _ hv hε
    obtain ⟨e₁, he₁⟩ := exists_orientation_preservesOn hη oW
    obtain ⟨e₂, he₂⟩ := exists_orientation_preservesOn hη o₁
    have hint : ∀ y, y ∈ manifoldInterior n (EuclideanSpace ℝ (Fin n)) := fun y => by
      rw [manifoldInterior_euclideanSpace]; trivial
    obtain ⟨o₂, ho₂⟩ := exists_orientation_neg o₁
    rcases orientation_euclideanSpace_eq_or_eq_neg e₁ e₂ with rfl | hneg
    · obtain ⟨hy, e⟩ := PreservesOn.val_eq_val he₁ he₂ isOpen_univ ⟨a, hint a⟩ trivial
      have hax : η a = x.1 := Subtype.ext ha
      obtain ⟨x, hx'⟩ := x
      subst hax
      exact e
    · obtain ⟨hy, e⟩ := PreservesOn.val_eq_val he₁ (PreservesOn.neg he₂ (val_eq_neg_symm hneg) ho₂)
        isOpen_univ ⟨b, hint b⟩ trivial
      obtain ⟨φ, hφ⟩ := exists_chart_of_orientation o₁ ⟨_, hy⟩
      exact (neg_localOrientation_int_ne φ hφ (o₁.toFun ⟨_, hy⟩)
        ((ho₂ _).symm.trans (e.symm.trans (key ⟨_, hy⟩ hb)))).elim
  exact preservesOn_of_domRestrict hW hoW (e ▸ ho₁)

/-- An open embedding of a punctured manifold preserves orientation if it does so off the closed
unit ball of a chart at the puncture. -/
theorem preservesOn_of_ball_form [NeZero n] [T2Space M] [T2Space P] {o : Orientation n M}
    {o' : Orientation n P} {i : EuclideanSpace ℝ (Fin n) → M} (hi : IsOpenEmbedding i) {j : M → P}
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set M).domRestrict j))
    (h : o.PreservesOn o' j (i '' closedBall 0 1)ᶜ) : o.PreservesOn o' j {i 0}ᶜ := by
  refine preservesOn_of_forall_ball isOpen_compl_singleton hj
    ((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl h fun x hx hxV => ?_
  obtain ⟨y, -, rfl⟩ := not_not.1 hxV
  have hy : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => hx (congrArg i h0)
  set c := (1 + ‖y‖⁻¹) • y
  have hc : ‖c‖ = ‖y‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, inv_mul_cancel₀ hy.ne']
  have hc0 : 0 < ‖c‖ := by rw [hc]; positivity
  have hr : range (OpenPartialHomeomorph.univBall c ‖c‖) = ball c ‖c‖ := by
    rw [← OpenPartialHomeomorph.univBall_target c hc0, ← image_univ,
      ← OpenPartialHomeomorph.univBall_source c ‖c‖, OpenPartialHomeomorph.image_source_eq_target]
  have hε : range (i ∘ OpenPartialHomeomorph.univBall c ‖c‖) = i '' ball c ‖c‖ := by
    rw [range_comp, hr]
  refine ⟨i ∘ OpenPartialHomeomorph.univBall c ‖c‖, hi.comp (OpenPartialHomeomorph.isOpenEmbedding _
    (OpenPartialHomeomorph.univBall_source c ‖c‖)), ?_, ?_, ?_⟩
  · rw [hε]
    rintro _ ⟨z, hz, rfl⟩ h0
    rw [hi.injective h0, mem_ball, dist_zero_left] at hz
    exact lt_irrefl _ hz
  · rw [hε]
    refine ⟨y, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm, show y - c = -(‖y‖⁻¹ • y) by simp [c, add_smul], norm_neg,
      norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne', hc]
    exact lt_add_of_pos_left 1 hy
  · rw [hε]
    refine ⟨i c, mem_image_of_mem i (mem_ball_self hc0), fun ⟨z, hz, hzc⟩ => ?_⟩
    rw [hi.injective hzc, mem_closedBall_zero_iff, hc] at hz
    linarith

/-- A space covered by two closed pieces, which meet along the spheres of two balls, is the glued
space. -/
theorem exists_homeomorph_glued {N : Type} [TopologicalSpace N] {i₁ : EuclideanSpace ℝ (Fin n) → M}
    {i₂ : EuclideanSpace ℝ (Fin n) → N} {k₁ : ↥(i₁ '' ball 0 1)ᶜ → P} {k₂ : ↥(i₂ '' ball 0 1)ᶜ → P}
    (h₁ : IsClosedEmbedding k₁) (h₂ : IsClosedEmbedding k₂) (hu : range k₁ ∪ range k₂ = univ)
    (hm : ∀ a b, k₁ a = k₂ b ↔ ∃ u ∈ sphere 0 1, i₁ u = a ∧ i₂ u = b) :
    ∃ e : Checks.BallGluing.Glued i₁ i₂ ≃ₜ P, (∀ a, e (Quot.mk _ (.inl a)) = k₁ a) ∧
      ∀ b, e (Quot.mk _ (.inr b)) = k₂ b := by
  have hr : ∀ x y, Checks.BallGluing.Rel i₁ i₂ x y → Sum.elim k₁ k₂ x = Sum.elim k₁ k₂ y := by
    rintro _ _ ⟨u, hu, ha, hb⟩
    exact (hm ⟨_, ha⟩ ⟨_, hb⟩).2 ⟨u, hu, rfl, rfl⟩
  have hc : Continuous (Sum.elim k₁ k₂) := h₁.continuous.sumElim h₂.continuous
  have hs : Function.Surjective (Sum.elim k₁ k₂) := by
    rw [← range_eq_univ, Sum.elim_range, hu]
  have hf : IsQuotientMap (Quot.lift _ hr) := IsQuotientMap.of_comp continuous_quot_mk
    (continuous_quot_lift hr hc) ((h₁.isClosedMap.sumElim h₂.isClosedMap).isQuotientMap hc hs)
  have hfi : Function.Injective (Quot.lift _ hr) := by
    rintro ⟨⟨a, ha⟩ | ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩ | ⟨b', hb'⟩⟩ hab
    · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (h₁.injective hab)
    · obtain ⟨u, hu, rfl, rfl⟩ := (hm _ _).1 hab
      exact Quot.sound ⟨u, hu, ha, hb'⟩
    · obtain ⟨u, hu, rfl, rfl⟩ := (hm _ _).1 hab.symm
      exact (Quot.sound ⟨u, hu, ha', hb⟩).symm
    · exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (h₂.injective hab)
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hf, hfi⟩).homeomorph _, fun _ => rfl,
    fun _ => rfl⟩

end Gluing

section Agreement

variable {n : ℕ} {M N P : OrientedManifold.{0} n}

/-- The connected sum as the source builds it.  There are locally flat closed balls `φ₁`, `φ₂` off
the boundaries, of which the first preserves and the second reverses an orientation of the open
ball, such that `P` is the union of two closed copies `k₁`, `k₂` of `M` and `N` minus these open
balls, glued along the spheres by `φ₁ u ↦ φ₂ u`, and `M` and `N` minus the closed balls are oriented
submanifolds of `P`. -/
def IsBallGluing [NeZero n] (M N P : OrientedManifold.{0} n) : Prop :=
  ∃ (φ₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → M.carrier)
    (φ₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → N.carrier)
    (k₁ : ↥(φ₁ '' {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1})ᶜ → P.carrier)
    (k₂ : ↥(φ₂ '' {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1})ᶜ → P.carrier),
    (IsEmbedding φ₁ ∧ IsSubmanifold n n (range φ₁) ∧ ∀ x, φ₁ x ∉ boundary n M.carrier) ∧
    (IsEmbedding φ₂ ∧ IsSubmanifold n n (range φ₂) ∧ ∀ x, φ₂ x ∉ boundary n N.carrier) ∧
    (∃ o o' : Orientation n (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ x, (o'.toFun x).val = -(o.toFun x).val) ∧
      o.PreservesOn M.orientation (φ₁ ∘ inclusion ball_subset_closedBall) univ ∧
      o'.PreservesOn N.orientation (φ₂ ∘ inclusion ball_subset_closedBall) univ) ∧
    IsClosedEmbedding k₁ ∧ IsClosedEmbedding k₂ ∧ range k₁ ∪ range k₂ = univ ∧
    (∀ a b, k₁ a = k₂ b ↔ ∃ u : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 ∧ φ₁ u = a ∧ φ₂ u = b) ∧
    (∃ o : Orientation n ↥(range φ₁)ᶜ, o.PreservesOn M.orientation Subtype.val univ ∧
      o.PreservesOn P.orientation
        (k₁ ∘ inclusion (compl_subset_compl.2 (image_subset_range _ _))) univ) ∧
    ∃ o : Orientation n ↥(range φ₂)ᶜ, o.PreservesOn N.orientation Subtype.val univ ∧
      o.PreservesOn P.orientation
        (k₂ ∘ inclusion (compl_subset_compl.2 (image_subset_range _ _))) univ

/-- **Agreement with the gluing of the source**, in positive dimension. -/
theorem isConnectedSum_iff_gluing [NeZero n] : IsConnectedSum M N P ↔ IsBallGluing M N P := by
  have := M.t2Space
  have := N.t2Space
  have := P.t2Space
  have hball : ∀ {X : Type} (i : EuclideanSpace ℝ (Fin n) → X),
      (fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x) ''
        {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1} = i '' ball 0 1 := by
    intro X i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, mem_ball_zero_iff.2 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩
  have hW : ∀ {X : OrientedManifold.{0} n} {i : EuclideanSpace ℝ (Fin n) → X.carrier},
      IsOpenEmbedding i →
        IsOpen (range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x)ᶜ := by
    intro X i hi
    have := X.t2Space
    exact (isCompact_range (hi.continuous.comp continuous_subtype_val)).isClosed.isOpen_compl
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have h : Checks.BallGluing.IsMatched i₁ i₂ j₁ j₂ := ⟨h1, h2, h3, h4, h7, h8, h9⟩
    obtain ⟨o, o', hoo, ho₁, ho₂⟩ := exists_opposite_of_pieces h1 h2 h5 h6 h9
    obtain ⟨p, hp⟩ := exists_orientation_preservesOn
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).isOpenEmbedding_subtypeVal o
    obtain ⟨p', hp'⟩ := exists_orientation_neg p
    have hp₁ := PreservesOn.comp hp ho₁ isOpen_univ (mapsTo_univ _ _)
    have hp₂ := PreservesOn.comp (PreservesOn.neg hp hp' hoo) ho₂ isOpen_univ (mapsTo_univ _ _)
    have hflat : ∀ {X : OrientedManifold.{0} n} {i : EuclideanSpace ℝ (Fin n) → X.carrier},
        IsOpenEmbedding i →
          IsEmbedding (fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x) ∧
          IsSubmanifold n n (range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x) ∧
          ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, i x ∉ boundary n X.carrier := by
      intro X i hi
      have := X.t2Space
      refine ⟨hi.isEmbedding.comp .subtypeVal, ?_, fun x hx => ?_⟩
      · rw [← image_eq_range]
        exact isSubmanifold_image_closedBall X.isTopologicalManifold hi
      · rw [mem_boundary_iff_of_isOpenEmbedding hi, boundary_euclideanSpace] at hx
        exact hx
    have hout : ∀ {X : OrientedManifold.{0} n} {i : EuclideanSpace ℝ (Fin n) → X.carrier}
        {j : X.carrier → P.carrier}, IsOpenEmbedding i →
        X.orientation.PreservesOn P.orientation j {i 0}ᶜ →
        ∃ q : Orientation n ↥(range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x)ᶜ,
          q.PreservesOn X.orientation Subtype.val univ ∧
            q.PreservesOn P.orientation (fun x => j x) univ := by
      intro X i j hi hj
      have := X.t2Space
      obtain ⟨q, hq⟩ :=
        exists_orientation_preservesOn (hW hi).isOpenEmbedding_subtypeVal X.orientation
      exact ⟨q, hq, PreservesOn.comp hq hj isOpen_compl_singleton fun x _ h0 =>
        x.2 ⟨⟨0, mem_closedBall_self zero_le_one⟩, h0.symm⟩⟩
    refine ⟨fun x => i₁ x, fun x => i₂ x, fun a => j₁ a, fun b => j₂ b, hflat h1, hflat h2,
      ⟨p, p', hp', hp₁, hp₂⟩, ?_, ?_, ?_, fun a b => ?_, hout h1 h5, hout h2 h6⟩
    · have hc := h.isClosedEmbedding
      rw [← hball i₁] at hc
      exact hc
    · have hc := h.symm.isClosedEmbedding
      rw [← hball i₂] at hc
      exact hc
    · rw [← image_eq_range, ← image_eq_range, hball, hball, ← compl_subset_iff_union, h.compl_image]
      exact image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
    · constructor
      · intro hab
        obtain ⟨u, hu, hua, hub⟩ := h.exists_sphere (hball i₁ ▸ a.2) (hball i₂ ▸ b.2) hab
        exact ⟨⟨u, sphere_subset_closedBall hu⟩, mem_sphere_zero_iff_norm.1 hu, hua, hub⟩
      · rintro ⟨u, hu, hua, hub⟩
        change j₁ a = j₂ b
        rw [← hua, ← hub]
        have hu' : (u : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 := mem_sphere_zero_iff_norm.2 hu
        exact (h9 u (ne_of_mem_sphere hu' one_ne_zero)).trans
          (congrArg (fun x => j₂ (i₂ x)) (EuclideanGeometry.inversion_of_mem_sphere hu'))
  · rintro ⟨φ₁, φ₂, k₁, k₂, ⟨e₁, s₁, b₁⟩, ⟨e₂, s₂, b₂⟩, -, c₁, c₂, hu, hm, ⟨o₁, hM₁, hP₁⟩, o₂, hN₂,
      hP₂⟩
    obtain ⟨i₁, h1, hi₁⟩ := exists_isOpenEmbedding_of_isSubmanifold e₁ s₁ b₁
    obtain ⟨i₂, h2, hi₂⟩ := exists_isOpenEmbedding_of_isSubmanifold e₂ s₂ b₂
    obtain rfl : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i₁ x) = φ₁ := funext hi₁
    obtain rfl : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i₂ x) = φ₂ := funext hi₂
    let t₁ := Homeomorph.setCongr (congrArg compl (hball i₁).symm)
    let t₂ := Homeomorph.setCongr (congrArg compl (hball i₂).symm)
    obtain ⟨e, he₁, he₂⟩ := exists_homeomorph_glued (c₁.comp t₁.isClosedEmbedding)
      (c₂.comp t₂.isClosedEmbedding)
      (by rw [t₁.surjective.range_comp, t₂.surjective.range_comp, hu]) fun a b =>
      (hm (t₁ a) (t₂ b)).trans ⟨fun ⟨u, hu, h⟩ => ⟨u, mem_sphere_zero_iff_norm.2 hu, h⟩,
        fun ⟨u, hu, h⟩ => ⟨⟨u, sphere_subset_closedBall hu⟩, mem_sphere_zero_iff_norm.1 hu, h⟩⟩
    obtain ⟨j₁, j₂, h, hj₁, hj₂⟩ := Checks.BallGluing.exists_isMatched h1 h2 e
    have q₁ := preservesOn_of_domRestrict (hW h1) hM₁ (PreservesOn.congr hP₁ fun a _ =>
      (he₁ (t₁.symm (inclusion (compl_subset_compl.2 (image_subset_range _ _)) a))).symm.trans
        (hj₁ _))
    have q₂ := preservesOn_of_domRestrict (hW h2) hN₂ (PreservesOn.congr hP₂ fun a _ =>
      (he₂ (t₂.symm (inclusion (compl_subset_compl.2 (image_subset_range _ _)) a))).symm.trans
        (hj₂ _))
    rw [← image_eq_range] at q₁ q₂
    exact ⟨i₁, i₂, j₁, j₂, h1, h2, h.fst, h.snd, preservesOn_of_ball_form h1 h.fst q₁,
      preservesOn_of_ball_form h2 h.snd q₂, h.union_eq, h.inter_eq, h.match_eq⟩

end Agreement

section Values

variable {n : ℕ}

/-- The ball charts of the sphere are open embeddings. -/
theorem isOpenEmbedding_sphereBall
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsOpenEmbedding (Manifold.sphereBall (n := n) v) ∧
      IsOpenEmbedding (Manifold.sphereBall' (n := n) v) :=
  ⟨(Manifold.isLocalDiffeomorph_sphereBall v).isLocalHomeomorph.isOpenEmbedding_of_injective
      (Manifold.injective_sphereBall v),
    (Manifold.isLocalDiffeomorph_sphereBall' v).isLocalHomeomorph.isOpenEmbedding_of_injective
      (Manifold.injective_sphereBall' v)⟩

/-- **Value.**  The sphere is the connected sum of two copies of itself, for every orientation. -/
theorem isConnectedSum_sphere (hS : IsTopologicalManifold n
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (o : Orientation n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    IsConnectedSum (⟨_, hS, o⟩ : OrientedManifold.{0} n) ⟨_, hS, o⟩ ⟨_, hS, o⟩ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨v₀, hv₀⟩ : (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨hi₁, hi₂⟩ := isOpenEmbedding_sphereBall (n := n) ⟨v₀, hv₀⟩
  refine ⟨_, _, id, id, hi₁, hi₂, isOpen_compl_singleton.isOpenEmbedding_subtypeVal,
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal, preservesOn_id o _,
    preservesOn_id o _, ?_, ?_,
    fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion _ hx⟩
  · rw [image_id, image_id]
    exact Manifold.compl_sphereBall_zero_union _
  · rw [image_id, image_id, image_id]
    exact Manifold.compl_sphereBall_zero_inter _

/-- **Non-example.**  Euclidean space of positive dimension is no connected sum of two spheres. -/
theorem not_isConnectedSum_sphere_euclidean [NeZero n] {A B P : OrientedManifold.{0} n}
    (hA : Nonempty (A.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hB : Nonempty (B.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hP : Nonempty (P.carrier ≃ₜ EuclideanSpace ℝ (Fin n))) : ¬ IsConnectedSum A B P := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨p⟩⟩ := And.intro hA (And.intro hB hP)
  intro h
  have := a.symm.compactSpace
  have := b.symm.compactSpace
  have := compactSpace_of_isConnectedSum h
  have := p.compactSpace
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ isCompact_univ

/-- **Value (unit law).**  A manifold with an interior point is the connected sum of itself and a
sphere, whatever the orientations, for `n > 0`. -/
theorem isConnectedSum_sphere_right [NeZero n] {M S : OrientedManifold.{0} n}
    {i : EuclideanSpace ℝ (Fin n) → M.carrier} (hi : IsOpenEmbedding i)
    (s : S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : IsConnectedSum M S M := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := M.t2Space
  have := S.t2Space
  let v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b := s.symm ∘ Manifold.sphereBall (n := n) v
  let b' := s.symm ∘ Manifold.sphereBall' (n := n) v
  have hb₁ : IsOpenEmbedding b := s.symm.isOpenEmbedding.comp (isOpenEmbedding_sphereBall v).1
  have hb₂ : IsOpenEmbedding b' := s.symm.isOpenEmbedding.comp (isOpenEmbedding_sphereBall v).2
  obtain ⟨oE, hoE⟩ := exists_orientation_preservesOn hi M.orientation
  -- a twist `T`, the identity or the reflection, after which the first ball chart preserves
  obtain ⟨T, hT0, hTι, hTo⟩ : ∃ T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      T 0 = 0 ∧
      (∀ x, T (EuclideanGeometry.inversion 0 1 x) = EuclideanGeometry.inversion 0 1 (T x)) ∧
      oE.PreservesOn S.orientation (b ∘ T) univ := by
    obtain ⟨o, ho⟩ := exists_orientation_preservesOn hb₁ S.orientation
    rcases orientation_euclideanSpace_eq_or_eq_neg oE o with rfl | hneg
    · exact ⟨Homeomorph.refl _, rfl, fun _ => rfl, ho⟩
    · have hL := (hasFDerivAt_inversion_axis (n := n) (s := 1) abs_one
        (u := EuclideanSpace.single 0 1) rfl).1
      refine ⟨reflectHomeomorph n, ?_, fun x => ?_,
        PreservesOn.comp (preservesOn_reflect hneg) ho isOpen_univ (mapsTo_univ _ _)⟩
      · exact (hL 0).trans (map_zero _)
      · change reflect n _ = EuclideanGeometry.inversion 0 1 (reflect n x)
        rw [hL, hL, Manifold.inversion_zero_one, Manifold.inversion_zero_one, map_smul,
          LinearIsometryEquiv.norm_map]
  let κ := b ∘ T
  have hκ : IsOpenEmbedding κ := hb₁.comp T.isOpenEmbedding
  let g := Function.invFun κ
  have hg : ∀ x, g (κ x) = x := Function.leftInverse_invFun hκ.injective
  have hrange : range κ = {(b' ∘ T) 0}ᶜ := by
    have h1 : range (Manifold.sphereBall (n := n) v ∘ T) =
        {Manifold.sphereBall' (n := n) v 0}ᶜ := by
      rw [Manifold.sphereBall'_zero, ← Manifold.range_sphereBall (n := n) v]
      exact T.surjective.range_comp _
    rw [Function.comp_apply, hT0]
    change range (s.symm ∘ (Manifold.sphereBall (n := n) v ∘ T)) = {s.symm _}ᶜ
    rw [range_comp, h1, image_compl_eq s.symm.bijective, image_singleton]
  refine ⟨i, b' ∘ T, id, i ∘ g, hi, hb₂.comp T.isOpenEmbedding,
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal, ?_, preservesOn_id _ _, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · rw [← hrange]
    have e : (range κ).domRestrict (i ∘ g) = i ∘ (hκ.isEmbedding.toHomeomorph).symm :=
      funext fun y => by
        obtain ⟨x, hx⟩ := y.2
        rw [show y = hκ.isEmbedding.toHomeomorph x from Subtype.ext hx.symm]
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
        exact congrArg i (hg x)
    rw [e]
    exact hi.comp (hκ.isEmbedding.toHomeomorph).symm.isOpenEmbedding
  · rw [← hrange]
    exact PreservesOn.comp (preservesOn_leftInverse hκ hTo hg) hoE isOpen_univ (mapsTo_univ _ _)
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = i 0
    · refine Or.inr ⟨κ 0, hrange ▸ mem_range_self 0, ?_⟩
      rw [hx, Function.comp_apply, hg]
    · exact Or.inl ⟨x, hx, rfl⟩
  · rw [← hrange, image_id, image_id, ← range_comp]
    have e : (i ∘ g) ∘ κ = i := funext fun x => congrArg i (hg x)
    rw [e]
    ext x
    constructor
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, fun h0 => hx (congrArg i h0), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun h0 => hy (hi.injective h0), mem_range_self y⟩
  · have hTx : T x ≠ 0 := fun h0 => hx (T.injective (h0.trans hT0.symm))
    change i x = i (g (s.symm (Manifold.sphereBall' v (T (EuclideanGeometry.inversion 0 1 x)))))
    rw [hTι, ← Manifold.sphereBall_eq_sphereBall'_inversion v hTx]
    exact congrArg i (hg x).symm

/-- **Value.**  Euclidean space is the connected sum of itself and a sphere, whatever the
orientations, for `n > 0`. -/
theorem isConnectedSum_euclidean_sphere [NeZero n]
    (hS : IsTopologicalManifold n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (oS : Orientation n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (oE : Orientation n (EuclideanSpace ℝ (Fin n))) :
    IsConnectedSum
      (⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, oE⟩ : OrientedManifold.{0} n)
      ⟨_, hS, oS⟩ ⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, oE⟩ :=
  isConnectedSum_sphere_right (i := id) IsOpenEmbedding.id (Homeomorph.refl _)

/-- **Value.**  Euclidean space minus a point is the connected sum of two copies of Euclidean
space with opposite orientations, for `n > 0`. -/
theorem exists_isConnectedSum_punctured (n : ℕ) [NeZero n] :
    ∃ A B P : OrientedManifold.{0} n,
      Nonempty (A.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (B.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (P.carrier ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) ∧
      IsConnectedSum A B P := by
  classical
  let W : Set (EuclideanSpace ℝ (Fin n)) := {0}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  have hv : IsOpenEmbedding (Subtype.val : W → EuclideanSpace ℝ (Fin n)) :=
    hW.isOpenEmbedding_subtypeVal
  have hE : IsTopologicalManifold n (EuclideanSpace ℝ (Fin n)) :=
    IsTopologicalManifold.of_chartedSpace_euclideanSpace
  obtain ⟨o⟩ := nonempty_orientation_euclideanSpace n
  obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
  obtain ⟨oW, hoW⟩ := exists_orientation_preservesOn hv o
  let w₀ : W := ⟨EuclideanSpace.single 0 1, by simp [W]⟩
  let g : EuclideanSpace ℝ (Fin n) → W := fun x => if h : x ∈ W then ⟨x, h⟩ else w₀
  have hg : ∀ w : W, g w = w := fun w => dif_pos w.2
  have hpg : o.PreservesOn oW g W := by
    have h := preservesOn_leftInverse hv hoW hg
    rwa [Subtype.range_coe] at h
  have hmaps : MapsTo (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1) W W :=
    fun x hx => inversion_ne_zero' hx
  let σ : W → W := fun w => ⟨EuclideanGeometry.inversion 0 1 w.1, hmaps w.2⟩
  have hσc : Continuous σ :=
    (Continuous.inversion continuous_const continuous_const continuous_subtype_val
      fun w => w.2).subtype_mk _
  have hσσ : ∀ w, σ (σ w) = w := fun w =>
    Subtype.ext (EuclideanGeometry.inversion_inversion _ one_ne_zero _)
  refine ⟨⟨_, hE, o⟩, ⟨_, hE, o₁⟩, ⟨W, hE.of_isOpen hW, oW⟩, ⟨Homeomorph.refl _⟩,
    ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, id, id, g, g ∘ EuclideanGeometry.inversion 0 1,
    IsOpenEmbedding.id, IsOpenEmbedding.id, ?_, ?_, hpg,
    PreservesOn.comp (preservesOn_inversion (val_eq_neg_symm ho₁)) hpg hW hmaps, ?_, ?_,
    fun x _ => ?_⟩
  · have e : ({id (0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _).domRestrict g = (id : W → W) :=
      funext fun w => hg w
    rw [e]
    exact IsOpenEmbedding.id
  · have e : ({id (0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _).domRestrict
        (g ∘ EuclideanGeometry.inversion 0 1) = σ :=
      funext fun w => hg (σ w)
    rw [e]
    exact Homeomorph.isOpenEmbedding
      (⟨⟨σ, σ, hσσ, hσσ⟩, hσc, hσc⟩ : W ≃ₜ W)
  · exact eq_univ_of_forall fun w => Or.inl ⟨w, w.2, hg w⟩
  · rw [image_id]
    refine Subset.antisymm inter_subset_left fun p hp => ⟨hp, ?_⟩
    exact ⟨σ p, (σ p).2,
      (congrArg g (EuclideanGeometry.inversion_inversion _ one_ne_zero _)).trans (hg p)⟩
  · simp only [id_eq, Function.comp_apply, EuclideanGeometry.inversion_inversion _ one_ne_zero]

end Values

section Closed

variable {n : ℕ} {A B K M N P S : OrientedManifold.{0} n}

/-- **Property.**  A connected sum of closed manifolds is closed. -/
theorem isClosedManifold_of_isConnectedSum [NeZero n] (h : IsConnectedSum M N P)
    (hM : IsClosedManifold n M.carrier) (hN : IsClosedManifold n N.carrier) :
    IsClosedManifold n P.carrier := by
  have := hM.compactSpace
  have := hN.compactSpace
  refine isClosedManifold_iff_isTopologicalManifold.2 ⟨P.isTopologicalManifold,
    compactSpace_of_isConnectedSum h, eq_empty_of_forall_notMem fun p hp => ?_⟩
  obtain ⟨a, b, j₁, j₂, hu, h₁, h₂⟩ := mem_boundary_iff_of_isConnectedSum h
  rcases (hu.symm ▸ mem_univ p : p ∈ j₁ '' {a}ᶜ ∪ j₂ '' {b}ᶜ) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact hM.boundary_eq_empty.subset ((h₁ x hx).1 hp)
  · exact hN.boundary_eq_empty.subset ((h₂ y hy).1 hp)

/-- **Property (existence).**  Closed connected oriented manifolds of dimension at least two have a
connected sum, and every such sum is closed and connected. -/
theorem exists_isConnectedSum_closed (hn : 1 < n) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (hM : IsClosedManifold n M.carrier)
    (hN : IsClosedManifold n N.carrier) :
    (∃ P, IsConnectedSum M N P) ∧
      ∀ P, IsConnectedSum M N P → IsClosedManifold n P.carrier ∧ ConnectedSpace P.carrier := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨exists_isConnectedSum M N, fun P h =>
    ⟨isClosedManifold_of_isConnectedSum h hM hN, h.connectedSpace hn⟩⟩

/-- **Property (associativity).**  From dimension two on, a sum `(A # B) # K` of connected manifolds
is a sum `A # (B # K)`. -/
theorem exists_isConnectedSum_assoc (hn : 1 < n) [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (h : IsConnectedSum A B M) (h' : IsConnectedSum M K P) :
    ∃ N, IsConnectedSum B K N ∧ IsConnectedSum A N P :=
  have : NeZero n := ⟨by omega⟩
  h.exists_assoc hn h'

/-- **Property.**  When all orientations are reversed, a connected sum stays a connected sum. -/
theorem isConnectedSum_neg (h : IsConnectedSum M N P) {o₁ : Orientation n M.carrier}
    {o₂ : Orientation n N.carrier} {o : Orientation n P.carrier}
    (h₁ : ∀ x, (o₁.toFun x).val = -(M.orientation.toFun x).val)
    (h₂ : ∀ x, (o₂.toFun x).val = -(N.orientation.toFun x).val)
    (ho : ∀ x, (o.toFun x).val = -(P.orientation.toFun x).val) :
    IsConnectedSum ⟨_, M.isTopologicalManifold, o₁⟩ ⟨_, N.isTopologicalManifold, o₂⟩
      ⟨_, P.isTopologicalManifold, o⟩ :=
  let ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, PreservesOn.neg h5 h₁ ho, PreservesOn.neg h6 h₂ ho, h7⟩

/-- **Value (unit law).**  From dimension two on, the sums of a manifold and a sphere are exactly
the manifolds with the oriented homeomorphism type of the first. -/
theorem isConnectedSum_sphere_right_iff (hn : 1 < n) [Nonempty M.carrier]
    (s : S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsConnectedSum M S P ↔ M.Homeomorphic P :=
  ⟨fun h => (isConnectedSum_sphere_iff hn s).1 (isConnectedSum_symm h),
    fun h => isConnectedSum_symm ((isConnectedSum_sphere_iff hn s).2 h)⟩

/-- **Property.**  From dimension three on, the fundamental group of a sum of connected manifolds is
the free product of the fundamental groups of the summands. -/
theorem nonempty_coprod_mulEquiv_of_isConnectedSum [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (hn : 2 < n) (h : IsConnectedSum M N P)
    (x : M.carrier) (y : N.carrier) (z : P.carrier) :
    Nonempty (Monoid.Coprod (FundamentalGroup M.carrier x) (FundamentalGroup N.carrier y) ≃*
      FundamentalGroup P.carrier z) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, -⟩ := h
  have := M.t2Space
  have := N.t2Space
  have := M.isTopologicalManifold.pathConnectedSpace
  have := N.isTopologicalManifold.pathConnectedSpace
  have hE : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  refine Manifold3.nonempty_coprod_mulEquiv_of_copies hE h1 h2 h3 h4 h7 ?_ x y z
  have hs : i₁ '' {0}ᶜ ⊆ {i₁ 0}ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h0
    exact hx (h1.injective h0)
  have e : j₁ '' (i₁ '' {0}ᶜ) = ({i₁ 0}ᶜ : Set M.carrier).domRestrict j₁ ''
      (Subtype.val ⁻¹' (i₁ '' {0}ᶜ)) := by
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hs]
  rw [h8, e, h3.isEmbedding.isSimplyConnected_image,
    ← (IsEmbedding.subtypeVal (p := (· ∈ ({i₁ 0}ᶜ : Set M.carrier)))).isSimplyConnected_image,
    Subtype.image_preimage_coe, inter_eq_right.2 hs]
  exact Manifold3.isSimplyConnected_image_compl_zero hE h1

/-- **Property.**  From dimension three on, a sum of connected manifolds is simply connected exactly
when both summands are. -/
theorem simplyConnectedSpace_iff_of_isConnectedSum [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (hn : 2 < n) (h : IsConnectedSum M N P) :
    SimplyConnectedSpace P.carrier ↔
      SimplyConnectedSpace M.carrier ∧ SimplyConnectedSpace N.carrier := by
  have : NeZero n := ⟨by omega⟩
  have := h.connectedSpace (by omega)
  have key : ∀ X : OrientedManifold.{0} n, ConnectedSpace X.carrier →
      (SimplyConnectedSpace X.carrier ↔ ∀ x, Subsingleton (FundamentalGroup X.carrier x)) :=
    fun X hX => by
      have := X.isTopologicalManifold.pathConnectedSpace
      refine ⟨fun _ _ => inferInstance, fun hs => simply_connected_iff_loops_nullhomotopic.2
        ⟨‹_›, fun x γ => Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath
          (Subsingleton.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)))))⟩⟩
  have e := nonempty_coprod_mulEquiv_of_isConnectedSum hn h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨z₀⟩ := (inferInstance : Nonempty P.carrier)
  rw [key P ‹_›, key M ‹_›, key N ‹_›]
  constructor
  · intro hP
    exact ⟨fun x => ((e x y₀ z₀).some.injective.comp Monoid.Coprod.inl_injective).subsingleton,
      fun y => ((e x₀ y z₀).some.injective.comp Monoid.Coprod.inr_injective).subsingleton⟩
  · rintro ⟨hM, hN⟩ z
    have : Subsingleton (Monoid.Coprod (FundamentalGroup M.carrier x₀)
        (FundamentalGroup N.carrier y₀)) := subsingleton_of_forall_eq 1 fun a => by
      induction a using Monoid.Coprod.induction_on with
      | inl m => rw [Subsingleton.elim m 1, map_one]
      | inr m => rw [Subsingleton.elim m 1, map_one]
      | mul a b ha hb => rw [ha, hb, mul_one]
    exact (e x₀ y₀ z).some.symm.injective.subsingleton

/-- The 3-torus with an orientation. -/
theorem exists_oriented_torus :
    ∃ T : OrientedManifold.{0} 3, Nonempty (T.carrier ≃ₜ (Circle × Circle) × Circle) := by
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := ((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
    (M := (Circle × Circle) × Circle)).1
    ⟨(Surface.circleOrientation.prod Surface.circleOrientation).prod Surface.circleOrientation⟩
  rw [show Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
    EuclideanSpace ℝ (Fin 1)) = 3 by simp] at h
  obtain ⟨o⟩ := h
  exact ⟨⟨_, (isTopologicalManifold_circle.prod_one isTopologicalManifold_circle).prod_one
    isTopologicalManifold_circle, o⟩, ⟨Homeomorph.refl _⟩⟩

/-- **Example (a closed 3-manifold).**  Two 3-tori have a connected sum `T³ # T³`.  It is closed and
connected, and it is no sphere, as its fundamental group is not trivial. -/
theorem exists_isConnectedSum_torus :
    ∃ T P : OrientedManifold.{0} 3, Nonempty (T.carrier ≃ₜ (Circle × Circle) × Circle) ∧
      IsConnectedSum T T P ∧ IsClosedManifold 3 P.carrier ∧ ConnectedSpace P.carrier ∧
      ¬ SimplyConnectedSpace P.carrier := by
  obtain ⟨T, ⟨t⟩⟩ := exists_oriented_torus
  have := t.symm.surjective.connectedSpace t.symm.continuous
  have hT := isClosedManifold_threeTorus.of_homeomorph t.symm
  obtain ⟨⟨P, hP⟩, h⟩ := exists_isConnectedSum_closed (by norm_num) hT hT
  exact ⟨T, P, ⟨t⟩, hP, (h P hP).1, (h P hP).2, fun hs =>
    Circle.not_simplyConnectedSpace_prod (Circle × Circle)
      (have := ((simplyConnectedSpace_iff_of_isConnectedSum (by norm_num) hP).1 hs).1
      t.symm.toHomotopyEquiv.simplyConnectedSpace)⟩

/-- **Non-example.**  The 3-sphere is no sum of a 3-torus and a connected manifold. -/
theorem not_isConnectedSum_torus_sphere {T N S : OrientedManifold.{0} 3} [ConnectedSpace N.carrier]
    (t : T.carrier ≃ₜ (Circle × Circle) × Circle)
    (s : S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ¬ IsConnectedSum T N S := by
  intro h
  have := t.symm.surjective.connectedSpace t.symm.continuous
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := ((simplyConnectedSpace_iff_of_isConnectedSum (by norm_num) h).1
    s.toHomotopyEquiv.simplyConnectedSpace).1
  exact Circle.not_simplyConnectedSpace_prod (Circle × Circle)
    t.symm.toHomotopyEquiv.simplyConnectedSpace

/-- **Example (closed 4-manifolds).**  The complex projective plane has two opposite orientations,
and the sums `ℂP² # ℂP²` and `ℂP² # -ℂP²` exist; they are closed and simply connected. -/
theorem exists_isConnectedSum_projectivePlane :
    ∃ (h : IsTopologicalManifold 4 Kirby.ProjectivePlane)
      (o o' : Orientation 4 Kirby.ProjectivePlane), (∀ x, (o'.toFun x).val = -(o.toFun x).val) ∧
      ∀ p ∈ ({o, o'} : Set (Orientation 4 Kirby.ProjectivePlane)), ∃ P : OrientedManifold.{0} 4,
        IsConnectedSum ⟨_, h, o⟩ ⟨_, h, p⟩ P ∧ IsClosedManifold 4 P.carrier ∧
          SimplyConnectedSpace P.carrier := by
  have ho := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 4)
    (M := Kirby.ProjectivePlane)).1 ⟨Kirby.ProjectivePlane.orientation⟩
  rw [finrank_euclideanSpace_fin] at ho
  obtain ⟨o⟩ := ho
  obtain ⟨o', ho'⟩ := exists_orientation_neg o
  have hs := FurtherTheory.ProjectivePlaneSquare.simplyConnectedSpace
  have hC : IsClosedManifold 4 Kirby.ProjectivePlane := .of_chartedSpace
  have h := (isClosedManifold_iff_isTopologicalManifold.1 hC).1
  refine ⟨h, o, o', ho', fun p _ => ?_⟩
  let C (q : Orientation 4 Kirby.ProjectivePlane) : OrientedManifold.{0} 4 := ⟨_, h, q⟩
  have hc (q) : ConnectedSpace (C q).carrier :=
    inferInstanceAs (ConnectedSpace Kirby.ProjectivePlane)
  obtain ⟨⟨P, hP⟩, h'⟩ := exists_isConnectedSum_closed (M := C o) (N := C p) (by norm_num) hC hC
  exact ⟨P, hP, (h' P hP).1,
    (simplyConnectedSpace_iff_of_isConnectedSum (by norm_num) hP).2 ⟨hs, hs⟩⟩

end Closed

section DimensionZero

/-- Two oriented points side by side: every choice of the two signs gives an orientation. -/
theorem exists_orientation_pair (a b : Orientation 0 (EuclideanSpace ℝ (Fin 0))) :
    ∃ s : Orientation 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)),
      a.PreservesOn s Sum.inl univ ∧ b.PreservesOn s Sum.inr univ := by
  have hint : ∀ {X : Type} [TopologicalSpace X] (x : X), x ∈ manifoldInterior 0 X := fun x => by
    rw [manifoldInterior_zero]; trivial
  let L : ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0))) →
      ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) :=
    fun x => ⟨Sum.inl x.1, hint _⟩
  let R : ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0))) →
      ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) :=
    fun x => ⟨Sum.inr x.1, hint _⟩
  have hL : IsOpenEmbedding L := IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology (fun x y h => Subtype.ext (Sum.inl_injective (congrArg
      Subtype.val h))) fun U _ => isOpen_discrete _
  have hR : IsOpenEmbedding R := IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology (fun x y h => Subtype.ext (Sum.inr_injective (congrArg
      Subtype.val h))) fun U _ => isOpen_discrete _
  let μ : ∀ p : ↥(manifoldInterior 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))),
      LocalOrientation ℤ 0 _ p := fun p =>
    match p with
    | ⟨Sum.inl x, _⟩ => ⟨(homologyAlong.map ℤ L hL.continuous hL.injective ⟨x, hint x⟩ 0).hom
        (a.toFun ⟨x, hint x⟩).val, (span_singleton_apply_eq_top_iff _
          (homologyAlong.bijective_map ℤ L hL ⟨x, hint x⟩ 0) _).2 (a.toFun _).span_eq_top⟩
    | ⟨Sum.inr x, _⟩ => ⟨(homologyAlong.map ℤ R hR.continuous hR.injective ⟨x, hint x⟩ 0).hom
        (b.toFun ⟨x, hint x⟩).val, (span_singleton_apply_eq_top_iff _
          (homologyAlong.bijective_map ℤ R hR ⟨x, hint x⟩ 0) _).2 (b.toFun _).span_eq_top⟩
  obtain ⟨s, hs⟩ := exists_orientation_of_discreteTopology μ
  refine ⟨s, ?_, ?_⟩
  · refine (Orientation.preservesOn_iff_of_isOpen isOpen_univ).2
      ⟨fun x _ => hint _, hL.continuous.comp continuous_subtype_val,
      hL.injective.comp Subtype.val_injective, fun x => ?_⟩
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_val_of_isOpen
      (U := (univ : Set _)) isOpen_univ) x 0).2 (a.toFun x.1).val
    refine ⟨α, hα, Eq.trans ?_ (hs (L x.1)).symm⟩
    exact (homologyAlong.map_map ℤ _ _ _ L hL.continuous hL.injective x 0 α).symm.trans
      (congrArg _ hα)
  · refine (Orientation.preservesOn_iff_of_isOpen isOpen_univ).2
      ⟨fun x _ => hint _, hR.continuous.comp continuous_subtype_val,
      hR.injective.comp Subtype.val_injective, fun x => ?_⟩
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_val_of_isOpen
      (U := (univ : Set _)) isOpen_univ) x 0).2 (b.toFun x.1).val
    refine ⟨α, hα, Eq.trans ?_ (hs (R x.1)).symm⟩
    exact (homologyAlong.map_map ℤ _ _ _ R hR.continuous hR.injective x 0 α).symm.trans
      (congrArg _ hα)

/-- **Value (dimension zero).**  Two points and a third one add up to one point, with the sign of
the point that is kept; the signs of the removed points play no part. -/
theorem exists_isConnectedSum_two_points (a b c : Orientation 0 (EuclideanSpace ℝ (Fin 0))) :
    ∃ M N P : OrientedManifold.{0} 0,
      IsConnectedSum M N P ∧
      (∃ h : M.carrier ≃ₜ EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0),
        a.PreservesOn M.orientation (h.symm ∘ Sum.inl) univ ∧
        b.PreservesOn M.orientation (h.symm ∘ Sum.inr) univ) ∧
      N = ⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, c⟩ ∧
      P = ⟨_, IsTopologicalManifold.of_chartedSpace_euclideanSpace, b⟩ := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_orientation_pair a b
  have hD : IsTopologicalManifold 0 (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
    isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩
  refine ⟨⟨_, hD, s⟩, _, _, ?_, ⟨Homeomorph.refl _, hs₁, hs₂⟩, rfl, rfl⟩
  have hinr : ∀ x : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0), x ≠ Sum.inl 0 →
      x = Sum.inr 0 := by
    rintro (x | y) hx
    · exact absurd (congrArg Sum.inl (Subsingleton.elim x 0)) hx
    · rw [Subsingleton.elim y 0]
  have hempty : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ :=
    eq_empty_of_forall_notMem fun y hy => hy (Subsingleton.elim y 0)
  refine ⟨Sum.inl, id, Sum.elim id id, id, IsOpenEmbedding.inl, IsOpenEmbedding.id, ?_,
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal, ?_,
    preservesOn_of_forall_notMem c b id fun y hy => absurd (Subsingleton.elim y _) hy, ?_, ?_,
    fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
      (fun x y _ => Subtype.ext ((hinr _ x.2).trans (hinr _ y.2).symm)) fun U _ => isOpen_discrete _
  · have h := preservesOn_leftInverse IsOpenEmbedding.inr hs₂ (g := Sum.elim id id) fun _ => rfl
    have e : ({Sum.inl 0}ᶜ : Set (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) =
        range Sum.inr := by
      ext x
      exact ⟨fun hx => ⟨0, (hinr x hx).symm⟩, fun ⟨y, hy⟩ => hy ▸ Sum.inr_ne_inl⟩
    rw [e]
    exact h
  · exact eq_univ_of_forall fun p => Or.inl ⟨Sum.inr p, Sum.inr_ne_inl, rfl⟩
  · rw [show ({id 0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ from hempty, hempty]
    simp

/-- **Non-example.**  The kept point of the first summand keeps its sign: two points of one sign
and a point do not add up to a point of the opposite sign. -/
theorem not_isConnectedSum_left_sign {M N P : OrientedManifold.{0} 0}
    (a a' : Orientation 0 (EuclideanSpace ℝ (Fin 0)))
    (ha : ∀ x, (a'.toFun x).val = -(a.toFun x).val)
    {f g : EuclideanSpace ℝ (Fin 0) → M.carrier} (hfg : f 0 ≠ g 0)
    (hf : a.PreservesOn M.orientation f univ) (hg : a.PreservesOn M.orientation g univ)
    {p : EuclideanSpace ℝ (Fin 0) → P.carrier} (hp : a'.PreservesOn P.orientation p univ)
    [Subsingleton P.carrier] : ¬ IsConnectedSum M N P := by
  rintro ⟨i₁, i₂, j₁, j₂, -, -, -, -, h5, -⟩
  have := M.t2Space
  have key : ∀ k : EuclideanSpace ℝ (Fin 0) → M.carrier, a.PreservesOn M.orientation k univ →
      k 0 ≠ i₁ 0 → False := by
    intro k hk hne
    have h₁ : a.PreservesOn P.orientation p univ :=
      PreservesOn.congr (PreservesOn.comp hk h5 isOpen_compl_singleton
        fun x _ h0 => hne (by rwa [Subsingleton.elim x 0] at h0))
        fun x _ => Subsingleton.elim _ _
    obtain ⟨oP, hoP⟩ := exists_orientation_neg P.orientation
    have h₂ : a.PreservesOn oP p univ := PreservesOn.neg hp (val_eq_neg_symm ha) hoP
    obtain ⟨hy, e⟩ := PreservesOn.val_eq_val h₁ h₂ isOpen_univ
      ⟨0, by rw [manifoldInterior_zero]; trivial⟩ trivial
    obtain ⟨φ, hφ⟩ := exists_chart_of_orientation P.orientation ⟨_, hy⟩
    exact neg_localOrientation_int_ne φ hφ (P.orientation.toFun ⟨_, hy⟩) ((hoP _).symm.trans e.symm)
  rcases ne_or_eq (f 0) (i₁ 0) with h | h
  · exact key f hf h
  · exact key g hg (h ▸ hfg.symm)

/-- **Non-example.**  So does the kept point of the second summand. -/
theorem not_isConnectedSum_right_sign {M N P : OrientedManifold.{0} 0}
    (a a' : Orientation 0 (EuclideanSpace ℝ (Fin 0)))
    (ha : ∀ x, (a'.toFun x).val = -(a.toFun x).val)
    {f g : EuclideanSpace ℝ (Fin 0) → N.carrier} (hfg : f 0 ≠ g 0)
    (hf : a.PreservesOn N.orientation f univ) (hg : a.PreservesOn N.orientation g univ)
    {p : EuclideanSpace ℝ (Fin 0) → P.carrier} (hp : a'.PreservesOn P.orientation p univ)
    [Subsingleton P.carrier] : ¬ IsConnectedSum M N P := fun h =>
  not_isConnectedSum_left_sign a a' ha hfg hf hg hp (isConnectedSum_symm h)

/-- **Non-example.**  The kept points of the two summands are distinct: two manifolds with two
points each have no one-point sum. -/
theorem not_isConnectedSum_of_subsingleton {M N P : OrientedManifold.{0} 0}
    [Nontrivial M.carrier] [Nontrivial N.carrier] [Subsingleton P.carrier] :
    ¬ IsConnectedSum M N P := by
  rintro ⟨i₁, i₂, j₁, j₂, -, -, -, -, -, -, -, h8, -⟩
  obtain ⟨x, hx⟩ := exists_ne (i₁ 0)
  obtain ⟨y, hy⟩ := exists_ne (i₂ 0)
  have h : j₁ x ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
    ⟨⟨x, hx, rfl⟩, ⟨y, hy, Subsingleton.elim _ _⟩⟩
  rw [h8] at h
  obtain ⟨_, ⟨z, hz, -⟩, -⟩ := h
  exact hz (Subsingleton.elim z 0)

/-- **Non-example.**  Two single points have no connected sum: nothing is left of them, while the
relation asks for maps from them to the sum.  The gluing of the source gives the empty manifold. -/
theorem not_isConnectedSum_points {M N P : OrientedManifold.{0} 0} [Subsingleton M.carrier]
    [Subsingleton N.carrier] : ¬ IsConnectedSum M N P := by
  rintro ⟨i₁, i₂, j₁, j₂, -, -, -, -, -, -, h7, -, -⟩
  rcases (h7.symm ▸ mem_univ (j₁ (i₁ 0)) : j₁ (i₁ 0) ∈ j₁ '' _ ∪ j₂ '' _) with
    ⟨x, hx, -⟩ | ⟨x, hx, -⟩
  · exact hx (Subsingleton.elim x _)
  · exact hx (Subsingleton.elim x _)

end DimensionZero

end TopManifold
