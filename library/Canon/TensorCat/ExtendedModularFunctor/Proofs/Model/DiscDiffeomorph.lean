/-
Diffeomorphisms of smooth models representing homeomorphisms of extended surfaces.
-/
import Canon.DGGPR.Proofs.Universal.SurfaceIso
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Exists

/-!
# Diffeomorphisms between smooth models

A homeomorphism of capped surfaces which respects the discs becomes, between smooth models, one
that is smooth where the parameters of the discs are short.  It is joined to a diffeomorphism by
a path of homeomorphisms which is constant near the centres.  Such diffeomorphisms carry marks to
marks, act on cohomology as the homeomorphism, compose, and for isotopic homeomorphisms are
joined by paths constant near the marks.

## Main definitions

* `BordismPresentation.ModularFunctor.SmoothModel.Represents X Y h d`.

## Main results

* `BordismPresentation.ModularFunctor.SmoothModel.exists_discDiffeomorph`.
* `BordismPresentation.ModularFunctor.SmoothModel.Represents.exists_isotopy`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter AlgebraicTopology BordismB BordismB.ParametrizedSurface DGGPR

noncomputable section

universe u

namespace BordismPresentation.ModularFunctor

variable {M N : ClosedOrientedManifold 2}

/-- The end of a path of homeomorphisms of closed surfaces preserves orientation if its start
does. -/
theorem homeomorphPreserves_of_path {b b' : M.carrier ≃ₜ N.carrier}
    (hb : M.orientation.HomeomorphPreserves N.orientation b)
    (H : C(unitInterval × M.carrier, N.carrier))
    (hbij : ∀ t, Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = b x)
    (h1 : ∀ x, H (1, x) = b' x) : M.orientation.HomeomorphPreserves N.orientation b' := by
  let F : unitInterval → N.carrier ≃ₜ N.carrier := fun t => b.symm.trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij t))
      (H.continuous.comp (continuous_const.prodMk continuous_id)))
  have hF : Continuous fun p : unitInterval × N.carrier => F p.1 p.2 :=
    H.continuous.comp (continuous_fst.prodMk (b.symm.continuous.comp continuous_snd))
  have hF0 : F 0 = 1 := Homeomorph.ext fun y => (h0 _).trans (b.apply_symm_apply y)
  have key : b.trans (F 1) = b' := Homeomorph.ext fun x => by
    show H (1, b.symm (b x)) = b' x
    rw [b.symm_apply_apply, h1]
  exact key ▸ hb.trans_of_isInteriorPoint (Manifold.Orientation.homeomorphPreserves_of_family
    (o := N.orientation) hF hF0) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The same, for a path ending at a diffeomorphism. -/
theorem preserves_of_path {b : M.carrier ≃ₜ N.carrier}
    (hb : M.orientation.HomeomorphPreserves N.orientation b)
    {d : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier} (H : C(unitInterval × M.carrier, N.carrier))
    (hbij : ∀ t, Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = b x)
    (h1 : ∀ x, H (1, x) = d x) : M.orientation.Preserves N.orientation d :=
  (preserves_iff_homeomorphPreserves d).2
    (homeomorphPreserves_of_path hb H hbij h0 h1)

/-- A homeomorphism of closed surfaces is joined to a diffeomorphism by a path of homeomorphisms
which is constant near a compact set where it is a local diffeomorphism. -/
theorem exists_diffeomorph_path (b : M.carrier ≃ₜ N.carrier) {P : Set M.carrier} (hP : IsCompact P)
    (hreg : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x) :
    ∃ (d : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (H : C(unitInterval × M.carrier, N.carrier)),
      (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = b x) ∧ (∀ x, H (1, x) = d x) ∧
        ∃ V, IsOpen V ∧ P ⊆ V ∧ ∀ t, ∀ x ∈ V, H (t, x) = H (0, x) := by
  obtain ⟨K, hK, hPK, hKreg⟩ := exists_compact_between hP
    (Canon.isOpen_setOf_localDiffeomorphAt (J := 𝓡 2) (f := b)) hreg
  obtain ⟨K', hK', hPK', hK'K⟩ := exists_compact_between hP isOpen_interior hPK
  have hchart : ∀ x ∈ (interior K)ᶜ, ∃ c : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) M.carrier ℂ ∞,
      x ∈ c.source ∧ c.source ⊆ K'ᶜ := by
    intro x hx
    obtain ⟨c, hc⟩ := Canon.exists_complexChart (S := M.carrier) x
    have hU := hK'.isClosed.isOpen_compl
    exact ⟨{ toPartialEquiv := c.toPartialEquiv.restr K'ᶜ
             open_source := c.open_source.inter hU
             open_target := (c.toOpenPartialHomeomorph.restrOpen K'ᶜ hU).open_target
             contMDiffOn_toFun := c.contMDiffOn_toFun.mono inter_subset_left
             contMDiffOn_invFun := c.contMDiffOn_invFun.mono inter_subset_left },
      ⟨hc, fun h => hx (hK'K h)⟩, inter_subset_right⟩
  obtain ⟨F, hF, hFb, hF0, hFU, hFreg⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2) b
    (K := K) (C := (interior K)ᶜ) (U := K'ᶜ) hK.isClosed hKreg
    isOpen_interior.isClosed_compl.isCompact hchart (fun x _ => Canon.exists_complexChart (b x))
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ F 1) := fun x => hFreg x <| by
    by_cases hx : x ∈ K
    · exact .inl hx
    · exact .inr fun h => hx (interior_subset h)
  refine ⟨hloc.diffeomorphOfBijective (b.bijective.comp (hFb 1)),
    ⟨fun p => b (F p.1 p.2), b.continuous.comp hF⟩, fun t => b.bijective.comp (hFb t),
    fun x => congrArg b (hF0 x), fun x => rfl,
    interior K', isOpen_interior, hPK', fun t x hx => ?_⟩
  show b (F t x) = b (F 0 x)
  rw [hFU t x fun h => h (interior_subset hx), hF0]

namespace SmoothModel

variable {S T U : ParametrizedSurface} {σ : S.index ≃ T.index}

/-- The diffeomorphism `d` represents `h` between the models `X` and `Y`: a path of
homeomorphisms, constant near the centres of the discs, leads from `h` read in the models to
`d`. -/
def Represents (X : SmoothModel S) (Y : SmoothModel T) (h : DiscHomeo σ)
    (d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier) : Prop :=
  ∃ H : C(unitInterval × X.surface.carrier, Y.surface.carrier),
    (∀ t, Bijective fun x => H (t, x)) ∧
    (∀ x, H (0, x) = Y.homeo (h.1 (X.homeo.symm x))) ∧ (∀ x, H (1, x) = d x) ∧
    ∀ i, ∀ᶠ x in 𝓝 (X.disc i 0), ∀ t, H (t, x) = H (0, x)

variable (X : SmoothModel S) (Y : SmoothModel T)

/-- Read in the models a homeomorphism respecting the discs takes disc to disc. -/
theorem read_disc (h : DiscHomeo σ) (i : S.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Y.homeo (h.1 (X.homeo.symm (X.disc i z))) = Y.disc (σ i) z := by
  show Y.homeo (h.1 (X.homeo.symm (X.homeo (S.disc i z)))) = Y.homeo (T.disc (σ i) z)
  rw [X.homeo.symm_apply_apply, h.2.2 i z hz]

/-- Near a short parameter every point of a model is in a disc. -/
theorem eventually_exists_disc (i : S.index) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    ∀ᶠ x in 𝓝 (X.disc i z), ∃ w ∈ closedBall (0 : ℂ) 1, X.disc i w = x := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := X.smooth i z hz
  rw [show X.disc i z = Φ z from hΦ hzΦ]
  have hback : Φ.symm (Φ z) = z := Φ.left_inv hzΦ
  have hc : ContinuousAt Φ.symm (Φ z) :=
    Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds (Φ.map_source hzΦ))
  have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 (Φ.symm (Φ z)) := by
    rw [hback]
    exact mem_of_superset (isOpen_ball.mem_nhds hz)
      ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
  filter_upwards [hc hball, Φ.open_target.mem_nhds (Φ.map_source hzΦ)] with y hy hyt
  exact ⟨Φ.symm y, hy, (hΦ (Φ.map_target hyt)).trans (Φ.right_inv hyt)⟩

/-- Read in the models such a homeomorphism is smooth at short parameters. -/
theorem isLocalDiffeomorphAt_read (h : DiscHomeo σ) (i : S.index) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun x => Y.homeo (h.1 (X.homeo.symm x)))
      (X.disc i z) := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := X.smooth i z hz
  rw [show X.disc i z = Φ z from hΦ hzΦ]
  have hback : Φ.symm (Φ z) = z := Φ.left_inv hzΦ
  have hs : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ Φ.symm (Φ z) :=
    ⟨Φ.symm, Φ.map_source hzΦ, fun _ _ => rfl⟩
  have hY := Y.smooth (σ i) z hz
  rw [← hback] at hY
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
    (hs.comp (K := 𝓡 2) (P := Y.surface.carrier) hY) ?_
  have hc : ContinuousAt Φ.symm (Φ z) :=
    Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds (Φ.map_source hzΦ))
  have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 (Φ.symm (Φ z)) := by
    rw [hback]
    exact mem_of_superset (isOpen_ball.mem_nhds hz)
      ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
  filter_upwards [hc hball, Φ.open_target.mem_nhds (Φ.map_source hzΦ)] with y hy hyt
  show Y.homeo (h.1 (X.homeo.symm y)) = Y.disc (σ i) (Φ.symm y)
  rw [← X.read_disc Y h i hy,
    show X.disc i (Φ.symm y) = y from (hΦ (Φ.map_target hyt)).trans (Φ.right_inv hyt)]

/-- The homeomorphism read in the models preserves orientation. -/
theorem preserves_read (h : DiscHomeo σ) :
    X.surface.orientation.HomeomorphPreserves Y.surface.orientation
      ((X.homeo.symm.trans h.1).trans Y.homeo) :=
  ((X.preserves.symm_of_isInteriorPoint fun _ _ =>
    BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint h.2.1 fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint Y.preserves fun _ _ =>
        BoundarylessManifold.isInteriorPoint

/-- **Every homeomorphism respecting the discs is represented by a diffeomorphism**, which can be
taken to respect the discs up to any radius below one half. -/
theorem exists_discDiffeomorph (h : DiscHomeo σ) {r : ℝ} (hr : r < 1 / 2) :
    ∃ d, X.Represents Y h d ∧
      ∀ i, ∀ z ∈ closedBall (0 : ℂ) r, d (X.disc i z) = Y.disc (σ i) z := by
  have hc : max r 0 < 1 / 2 := max_lt hr (by norm_num)
  have hsub : closedBall (0 : ℂ) (max r 0) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by linarith)
  let P : Set X.surface.carrier := ⋃ i, X.disc i '' closedBall 0 (max r 0)
  have hP : IsCompact P := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn
    (X.homeo.continuous.comp_continuousOn ((S.continuousOn_disc i).mono hsub))
  have hmem : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (max r 0), X.disc i z ∈ P := fun i z hz =>
    mem_iUnion.2 ⟨i, z, hz, rfl⟩
  obtain ⟨d, H, hbij, h0, h1, V, hV, hPV, hfix⟩ := exists_diffeomorph_path
    ((X.homeo.symm.trans h.1).trans Y.homeo) hP fun x hx => by
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact X.isLocalDiffeomorphAt_read Y h i (closedBall_subset_ball hc hz)
  refine ⟨d, ⟨H, hbij, h0, h1, fun i => eventually_of_mem (hV.mem_nhds
    (hPV (hmem i 0 (mem_closedBall_self (le_max_right _ _))))) fun x hx t => hfix t x hx⟩,
    fun i z hz => ?_⟩
  have hz' : z ∈ closedBall (0 : ℂ) (max r 0) :=
    closedBall_subset_closedBall (le_max_left _ _) hz
  rw [← h1, hfix 1 _ (hPV (hmem i z hz')), h0]
  exact X.read_disc Y h i (hsub hz')

namespace Represents

variable {X Y} {h h' : DiscHomeo σ} {d d' : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier}

/-- A representative preserves orientation. -/
theorem preserves (hd : X.Represents Y h d) :
    X.surface.orientation.Preserves Y.surface.orientation d := by
  obtain ⟨H, hbij, h0, h1, -⟩ := hd
  exact preserves_of_path (X.preserves_read Y h) H hbij h0 h1

/-- Near the centre a representative takes disc to disc. -/
theorem eventually_apply_disc (hd : X.Represents Y h d) (i : S.index) :
    (fun z => d (X.disc i z)) =ᶠ[𝓝 0] Y.disc (σ i) := by
  obtain ⟨H, -, h0, h1, hfix⟩ := hd
  filter_upwards [(X.smooth i 0 (mem_ball_self (by norm_num))).contMDiffAt.continuousAt
    |>.preimage_mem_nhds (hfix i), closedBall_mem_nhds (0 : ℂ) one_pos] with z hz hz'
  rw [← h1, show H (1, X.disc i z) = H (0, X.disc i z) from hz 1, h0, X.read_disc Y h i hz']

/-- A representative carries the mark of a circle to that of the image circle. -/
theorem map_mark {C : Type u} (hd : X.Represents Y h d) (i : S.index) (V : C) :
    MarkedPoint.map d (X.mark i V) = Y.mark (σ i) V :=
  MarkedPoint.ext_of (hd.eventually_apply_disc i).self_of_nhds rfl
    (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (-Complex.I))
      ((mfderiv_comp (0 : ℂ) (d.mdifferentiable (by simp) _)
        ((X.smooth i 0 (mem_ball_self (by norm_num))).contMDiffAt.mdifferentiableAt
          (by simp))).symm.trans (hd.eventually_apply_disc i).mfderiv_eq))
    rfl

/-- A representative carries the marked points onto the marked points. -/
theorem image_marks {C : Type u} (hd : X.Represents Y h d) (l : T.index → C) :
    MarkedPoint.map d '' (X.decorate fun i => l (σ i)).marks = (Y.decorate l).marks := by
  show MarkedPoint.map d '' range (fun i => X.mark i (l (σ i))) = range fun j => Y.mark j (l j)
  rw [← range_comp, show MarkedPoint.map d ∘ (fun i => X.mark i (l (σ i))) =
    (fun j => Y.mark j (l j)) ∘ σ from funext fun i => hd.map_mark i _]
  exact σ.surjective.range_comp _

/-- A representative acts on cohomology as the homeomorphism read in the models. -/
theorem map_eq (hd : X.Represents Y h d) :
    singularCohomologyB.map ℝ ℝ 1 (⟨d, d.continuous⟩ : C(X.surface.carrier, Y.surface.carrier)) =
      (singularCohomologyB.map ℝ ℝ 1 (X.homeo.symm : C(X.surface.carrier, S.surface.carrier))).comp
        ((singularCohomologyB.map ℝ ℝ 1 (h.1 : C(S.surface.carrier, T.surface.carrier))).comp
          (singularCohomologyB.map ℝ ℝ 1 (Y.homeo : C(T.surface.carrier, Y.surface.carrier)))) := by
  obtain ⟨H, -, h0, h1, -⟩ := hd
  let a : C(X.surface.carrier, S.surface.carrier) := X.homeo.symm
  let b : C(T.surface.carrier, Y.surface.carrier) := Y.homeo
  let k : C(S.surface.carrier, T.surface.carrier) := h.1
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
    (⟨⟨H, fun x => h0 x, fun x => h1 x⟩⟩ : ((b.comp k).comp a).Homotopic ⟨d, d.continuous⟩),
    singularCohomologyB.map_comp, singularCohomologyB.map_comp]

/-- The image of a subspace of the model under a representative is the model of its image. -/
theorem comap_lagrangian (hd : X.Represents Y h d)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    (L.comap (singularCohomologyB.map ℝ ℝ 1
        (X.homeo : C(S.surface.carrier, X.surface.carrier)))).comap
      (singularCohomologyB.map ℝ ℝ 1 ⟨d, d.continuous⟩) =
    (L.comap (singularCohomologyB.map ℝ ℝ 1 (h.1 : C(S.surface.carrier, T.surface.carrier)))).comap
      (singularCohomologyB.map ℝ ℝ 1 (Y.homeo : C(T.surface.carrier, Y.surface.carrier))) := by
  rw [hd.map_eq, ← Submodule.comap_comp, ← Submodule.comap_comp, ← LinearMap.comp_assoc,
    ← singularCohomologyB.map_comp]
  have hX : (X.homeo.symm : C(X.surface.carrier, S.surface.carrier)).comp
      (X.homeo : C(S.surface.carrier, X.surface.carrier)) = ContinuousMap.id _ :=
    ContinuousMap.ext X.homeo.symm_apply_apply
  rw [hX, singularCohomologyB.map_id, LinearMap.id_comp]

/-- The identity is represented by the identity. -/
theorem refl (X : SmoothModel S) :
    X.Represents X (σ := _root_.Equiv.refl S.index) ⟨Homeomorph.refl _, isDiscHomeo_refl⟩
      (Diffeomorph.refl (𝓡 2) X.surface.carrier ∞) :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ => bijective_id,
    fun x => (X.homeo.apply_symm_apply x).symm, fun _ => rfl,
    fun _ => Eventually.of_forall fun _ _ => rfl⟩

/-- Representatives compose. -/
theorem trans {W : SmoothModel U} {τ : T.index ≃ U.index} {k : DiscHomeo τ}
    {e : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ W.surface.carrier} (hd : X.Represents Y h d)
    (he : Y.Represents W k e) :
    X.Represents W (σ := σ.trans τ) ⟨h.1.trans k.1, h.2.trans k.2⟩ (d.trans e) := by
  obtain ⟨H, hb, h0, h1, hfix⟩ := hd
  obtain ⟨K, kb, k0, k1, kfix⟩ := he
  refine ⟨K.comp ⟨fun p => (p.1, H p), continuous_fst.prodMk H.continuous⟩,
    fun t => (kb t).comp (hb t), fun x => ?_, fun x => ?_, fun i => ?_⟩
  · show K (0, H (0, x)) = _
    rw [h0, k0, Y.homeo.symm_apply_apply]
    rfl
  · show K (1, H (1, x)) = _
    rw [h1, k1]
    rfl
  · have hc : Tendsto (fun x => H (0, x)) (𝓝 (X.disc i 0)) (𝓝 (Y.disc (σ i) 0)) := by
      rw [← X.read_disc Y h i (mem_closedBall_self zero_le_one), ← h0]
      exact (H.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    filter_upwards [hfix i, hc (kfix (σ i))] with x hx hkx t
    show K (t, H (t, x)) = K (0, H (0, x))
    rw [hx t, hkx t]

/-- Representatives of isotopic homeomorphisms are isotopic rel the marks: a path of
homeomorphisms joins them and agrees with the first near all centres. -/
theorem exists_isotopy (hd : X.Represents Y h d) (hd' : X.Represents Y h' d')
    (hh : Isotopic h h') :
    ∃ H : C(unitInterval × X.surface.carrier, Y.surface.carrier),
      (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = d x) ∧ (∀ x, H (1, x) = d' x) ∧
      ∃ V : Set Y.surface.carrier, IsOpen V ∧ (∀ j, Y.disc j 0 ∈ V) ∧
        ∀ t x, d x ∈ V → H (t, x) = d x := by
  obtain ⟨H₁, hb₁, h10, h11, hf₁⟩ := hd
  obtain ⟨H₃, hb₃, h30, h31, hf₃⟩ := hd'
  obtain ⟨G, g0, g1, gk⟩ := hh
  choose k hk using gk
  let H₂ : C(unitInterval × X.surface.carrier, Y.surface.carrier) :=
    ⟨fun p => Y.homeo (G (p.1, X.homeo.symm p.2)), Y.homeo.continuous.comp
      (G.continuous.comp (continuous_fst.prodMk (X.homeo.symm.continuous.comp continuous_snd)))⟩
  have hH₂ : ∀ t, (fun x => H₂ (t, x)) = fun x => Y.homeo ((k t).1 (X.homeo.symm x)) :=
    fun t => funext fun x => congrArg Y.homeo (hk t _)
  have hf₂ : ∀ i, ∀ᶠ x in 𝓝 (X.disc i 0), ∀ t, H₂ (t, x) = H₂ (0, x) := fun i => by
    filter_upwards [X.eventually_exists_disc i (mem_ball_self (by norm_num))] with x hx t
    obtain ⟨w, hw, rfl⟩ := hx
    rw [congrFun (hH₂ t), congrFun (hH₂ 0), X.read_disc Y _ i hw, X.read_disc Y _ i hw]
  let p : ContinuousMap.Homotopy
      (⟨fun x => H₁ (1, x), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
        C(X.surface.carrier, Y.surface.carrier))
      ⟨fun x => H₁ (0, x), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩ :=
    (ContinuousMap.Homotopy.mk H₁ (fun _ => rfl) (fun _ => rfl)).symm
  let q : ContinuousMap.Homotopy
      (⟨fun x => H₁ (0, x), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
        C(X.surface.carrier, Y.surface.carrier))
      ⟨fun x => H₃ (0, x), H₃.continuous.comp (continuous_const.prodMk continuous_id)⟩ :=
    ContinuousMap.Homotopy.mk H₂
      (fun x => ((congrArg Y.homeo (g0 _)).trans (h10 x).symm))
      (fun x => ((congrArg Y.homeo (g1 _)).trans (h30 x).symm))
  let r : ContinuousMap.Homotopy
      (⟨fun x => H₃ (0, x), H₃.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
        C(X.surface.carrier, Y.surface.carrier))
      ⟨fun x => H₃ (1, x), H₃.continuous.comp (continuous_const.prodMk continuous_id)⟩ :=
    ContinuousMap.Homotopy.mk H₃ (fun _ => rfl) (fun _ => rfl)
  let L := (p.trans q).trans r
  have hp : ∀ s x, p (s, x) = H₁ (unitInterval.symm s, x) := fun _ _ => rfl
  have hq : ∀ s x, q (s, x) = H₂ (s, x) := fun _ _ => rfl
  have hr : ∀ s x, r (s, x) = H₃ (s, x) := fun _ _ => rfl
  -- at each time the path is a stage of one of the three paths
  have hslice : ∀ t, (∃ s, ∀ x, L (t, x) = H₁ (s, x)) ∨ (∃ s, ∀ x, L (t, x) = H₂ (s, x)) ∨
      ∃ s, ∀ x, L (t, x) = H₃ (s, x) := by
    intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · by_cases ht' : (2 * t : ℝ) ≤ 1 / 2
      · left
        simp only [L, ContinuousMap.Homotopy.trans_apply, dif_pos ht, dif_pos ht']
        exact ⟨unitInterval.symm ⟨2 * (2 * t), by linarith [t.2.1], by linarith⟩, fun x => hp _ x⟩
      · right; left
        simp only [L, ContinuousMap.Homotopy.trans_apply, dif_pos ht, dif_neg ht']
        exact ⟨⟨2 * (2 * t) - 1, by linarith, by linarith⟩, fun x => hq _ x⟩
    · right; right
      simp only [L, ContinuousMap.Homotopy.trans_apply, dif_neg ht]
      exact ⟨⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, fun x => hr _ x⟩
  have hL0 : ∀ x, L (0, x) = d x := fun x => (L.apply_zero x).trans (h11 x)
  have hL1 : ∀ x, L (1, x) = d' x := fun x => (L.apply_one x).trans (h31 x)
  have hnear : ∀ i, ∀ᶠ x in 𝓝 (X.disc i 0), ∀ t, L (t, x) = d x := by
    intro i
    filter_upwards [hf₁ i, hf₂ i, hf₃ i] with x e₁ e₂ e₃ t
    have a₁ : H₁ (0, x) = d x := (e₁ 1).symm.trans (h11 x)
    have a₂ : H₂ (0, x) = d x := (congrArg Y.homeo (g0 _)).trans ((h10 x).symm.trans a₁)
    have a₃ : H₃ (0, x) = d x := by
      rw [h30, ← a₂, ← e₂ 1]
      exact (congrArg Y.homeo (g1 _)).symm
    rcases hslice t with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, e₁, a₁]
    · rw [hs, e₂, a₂]
    · rw [hs, e₃, a₃]
  refine ⟨L.toContinuousMap, fun t => ?_, hL0, hL1,
    interior {y | ∀ t, L (t, d.symm y) = y}, isOpen_interior, fun j => ?_, fun t x hx => ?_⟩
  · show Bijective fun x => L (t, x)
    rcases hslice t with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [funext hs]
    · exact hb₁ s
    · rw [hH₂ s]
      exact Y.homeo.bijective.comp ((k s).1.bijective.comp X.homeo.symm.bijective)
    · exact hb₃ s
  · obtain ⟨i, rfl⟩ := σ.surjective j
    have hpt : d (X.disc i 0) = Y.disc (σ i) 0 := by
      rw [← h11, (hf₁ i).self_of_nhds 1, h10,
        X.read_disc Y h i (mem_closedBall_self zero_le_one)]
    rw [← hpt, mem_interior_iff_mem_nhds]
    have hd0 : Tendsto d.symm (𝓝 (d (X.disc i 0))) (𝓝 (X.disc i 0)) := by
      have h2 := d.symm.continuous.continuousAt (x := d (X.disc i 0))
      rwa [ContinuousAt, d.symm_apply_apply] at h2
    filter_upwards [hd0 (hnear i)] with y hy t
    rw [hy t, d.apply_symm_apply]
  · have h2 : L (t, d.symm (d x)) = d x := interior_subset hx t
    rwa [d.symm_apply_apply] at h2

end Represents

end SmoothModel

end BordismPresentation.ModularFunctor

end
