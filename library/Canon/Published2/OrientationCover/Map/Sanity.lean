/-
Tests for the maps of orientation coverings and for the lifts to them.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Links2.OrientationCover
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Published2.OrientationCover.Map
import Canon.Published2.OrientationCover.Sanity

/-!
# Tests for the maps of orientation coverings

The induced map: its values, its smoothness, that it preserves the canonical orientations and is
the only map over the given one that does, and that it respects composition and the exchange of the
sheets.  The lift: the same properties, and its values for the inclusion of an open subset and for
the projection of the orientation covering itself.  Examples: a reflection, and the covering of a
projective space of even dimension by the sphere, whose lift is a homeomorphism.
-/

namespace Published2.OrientationCoverMapSanity

open scoped Manifold Topology ContDiff
open Module OrientationCover

universe u v u' v' u'' v''

section General

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type v'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {f : N → M} (hf : ContMDiff J I 1 f) (hf' : ∀ y, Function.Bijective (mfderiv J I f y))

/-- A linear isomorphism that carries one basis to another carries the orientation of the first to
that of the second. -/
private theorem congr_orientation_basis {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (b : Basis (Fin (finrank ℝ V)) ℝ V)
    (c : Basis (Fin (finrank ℝ W)) ℝ W) (h : finrank ℝ V = finrank ℝ W)
    (hbc : ∀ i, c (finCongr h i) = e (b i)) :
    Orientation.congr e b.orientation = c.orientation := by
  rw [Orientation.congr_basis_orientation]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  obtain ⟨i, rfl⟩ := (finCongr h).surjective i
  rw [hbc]
  simp

/-! ### The induced map -/

/-- Value. The induced map lies over the given one. -/
theorem proj_map (ξ : OrientationCover J N) : (map f hf hf' ξ).proj = f ξ.proj := rfl

/-- Value. The orientation of a basis of the tangent space at `y` goes to the orientation of its
image, a basis of the tangent space at `f y`. -/
theorem map_mk_basis (y : N) (b : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J y))
    (c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (f y))) (h : finrank ℝ E' = finrank ℝ E)
    (hbc : ∀ i, c (finCongr h i) = mfderiv J I f y (b i)) :
    map f hf hf' (mk y b.orientation) = mk (f y) c.orientation :=
  congrArg (mk (f y)) (congr_orientation_basis _ b c h hbc)

/-- Property. The induced map is as smooth as the given one. -/
theorem contMDiff_map (n : WithTop ℕ∞) [IsManifold I n M] [IsManifold J n N]
    (hfn : ContMDiff J I n f) : ContMDiff J I n (map f hf hf') :=
  PullbackCharts.contMDiff_of_comp isLocalHomeomorph_proj (map f hf hf').continuous
    (hfn.comp (isLocalDiffeomorph_proj n).contMDiff)

/-! ### The lift -/

/-- Value. The lift lies over the given map. -/
theorem proj_orientedLift (o : Manifold.Orientation J N) (y : N) :
    (orientedLift f hf hf' o y).proj = f y := rfl

/-- Property. The lift is as smooth as the given map. -/
theorem contMDiff_orientedLift (n : WithTop ℕ∞) [IsManifold I n M] (hfn : ContMDiff J I n f)
    (o : Manifold.Orientation J N) : ContMDiff J I n (orientedLift f hf hf' o) :=
  PullbackCharts.contMDiff_of_comp isLocalHomeomorph_proj (orientedLift f hf hf' o).continuous hfn

/-- Property. The lift preserves orientation. -/
theorem orientedLift_preserves (o : Manifold.Orientation J N) :
    o.Preserves orientation (orientedLift f hf hf' o) := fun y =>
  (preservesAt_orientation_iff o
    ((contMDiff_orientedLift hf hf' 1 hf o).mdifferentiable one_ne_zero y)).2 ⟨_, fun _ => rfl, rfl⟩

/-- Uniqueness. A map over `f` into the orientation covering that preserves orientation at a point
agrees there with the lift. -/
theorem eq_orientedLift_of_preservesAt (o : Manifold.Orientation J N)
    {s : N → OrientationCover I M} {y : N} (hs : MDifferentiableAt J I s y) (h : proj ∘ s = f)
    (hp : o.PreservesAt orientation s y) :
    s y = orientedLift f hf hf' o y := by
  subst h
  obtain ⟨A, hA, hAo⟩ := (preservesAt_orientation_iff o hs).1 hp
  have hA' : A = LinearEquiv.ofBijective (mfderiv J I (proj ∘ s) y).toLinearMap (hf' y) :=
    LinearEquiv.ext hA
  subst hA'
  exact congrArg (mk (s y).proj) hAo.symm

/-- Property. For the opposite orientation the lift lies in the other sheet. -/
theorem orientedLift_neg (o : Manifold.Orientation J N) (y : N) :
    orientedLift f hf hf' (-o) y = deck 1 (orientedLift f hf hf' o y) :=
  congrArg (mk (f y)) (Orientation.congr_neg _ _)

/-- Link. The lift of the inclusion of an open subset is the section given by the orientation. -/
theorem orientedLift_subtypeVal [FiniteDimensional ℝ E] {U : TopologicalSpace.Opens M}
    (hU : ContMDiff I I 1 (Subtype.val : U → M))
    (hU' : ∀ x, Function.Bijective (mfderiv I I (Subtype.val : U → M) x))
    (o : Manifold.Orientation I U) : ⇑(orientedLift Subtype.val hU hU' o) = ofOrientation o :=
  funext fun x => (eq_orientedLift_of_preservesAt hU hU' o
    (((OrientationCoverSanity.contMDiff_iff 1
      (OrientationCoverSanity.continuous_ofOrientation o)).2 hU).mdifferentiable one_ne_zero x) rfl
    (OrientationCoverSanity.ofOrientation_preserves o x)).symm

/-- Value. The lift of the projection of the orientation covering is the identity. -/
theorem orientedLift_proj [FiniteDimensional ℝ E]
    (hp : ContMDiff I I 1 (proj : OrientationCover I M → M))
    (hp' : ∀ ξ, Function.Bijective (mfderiv I I (proj : OrientationCover I M → M) ξ)) :
    orientedLift proj hp hp' orientation = ContinuousMap.id (OrientationCover I M) :=
  ContinuousMap.ext fun ξ => (eq_orientedLift_of_preservesAt hp hp' orientation
    mdifferentiableAt_id rfl (Manifold.Orientation.preservesAt_id _ ξ)).symm

/-! ### The induced map and the canonical orientations -/

omit [IsManifold I 1 M] [FiniteDimensional ℝ E'] in
/-- The projection of the orientation covering does not change the differential of a map. -/
private theorem mfderiv_comp_proj (hf : ContMDiff J I 1 f) (ξ : OrientationCover J N) :
    mfderiv J I (f ∘ proj) ξ = mfderiv J I f ξ.proj := by
  refine (mfderiv_comp ξ (hf.mdifferentiable one_ne_zero _)
    ((isLocalDiffeomorph_proj 1).contMDiff.mdifferentiable one_ne_zero ξ)).trans ?_
  rw [mfderiv_proj]
  exact ContinuousLinearMap.comp_id _

/-- Property. The induced map preserves the canonical orientations. -/
theorem map_preserves :
    (orientation : Manifold.Orientation J (OrientationCover J N)).Preserves orientation
      (map f hf hf') := by
  intro ξ
  refine (preservesAt_orientation_iff _
    ((contMDiff_map hf hf' 1 hf).mdifferentiable one_ne_zero ξ)).2 ?_
  have h : mfderiv J I (proj ∘ map f hf hf') ξ = mfderiv J I f ξ.proj := mfderiv_comp_proj hf ξ
  rw [orientation_toFun, h]
  exact ⟨_, fun _ => rfl, rfl⟩

/-- Uniqueness. A map over `f` of the orientation coverings that preserves the canonical
orientations is the induced map. -/
theorem eq_map_of_preserves {g : OrientationCover J N → OrientationCover I M}
    (hg : MDifferentiable J I g) (h : ∀ ξ, (g ξ).proj = f ξ.proj)
    (hp : orientation.Preserves orientation g) : g = map f hf hf' := by
  have hc : ContMDiff J I 1 (f ∘ (proj : OrientationCover J N → N)) :=
    hf.comp (isLocalDiffeomorph_proj 1).contMDiff
  have hc' (ξ) : Function.Bijective (mfderiv J I (f ∘ (proj : OrientationCover J N → N)) ξ) := by
    rw [mfderiv_comp_proj hf]
    exact hf' ξ.proj
  funext ξ
  rw [eq_orientedLift_of_preservesAt hc hc' orientation (hg ξ) (funext h) (hp ξ),
    eq_orientedLift_of_preservesAt hc hc' orientation
      ((contMDiff_map hf hf' 1 hf).mdifferentiable one_ne_zero ξ) rfl (map_preserves hf hf' ξ)]

/-- Value. The map induced by the identity is the identity. -/
theorem map_id (h : ContMDiff J J 1 (id : N → N))
    (h' : ∀ y, Function.Bijective (mfderiv J J (id : N → N) y)) :
    map id h h' = ContinuousMap.id (OrientationCover J N) :=
  ContinuousMap.ext fun ξ => (congrFun (eq_map_of_preserves h h' mdifferentiable_id (fun _ => rfl)
    fun ξ => Manifold.Orientation.preservesAt_id _ ξ) ξ).symm

/-- Property. The induced map of a composite is the composite of the induced maps. -/
theorem map_comp {E'' H'' : Type u''} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type v''}
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P] {g : P → N}
    (hg : ContMDiff K J 1 g) (hg' : ∀ y, Function.Bijective (mfderiv K J g y))
    (hfg : ContMDiff K I 1 (f ∘ g)) (hfg' : ∀ y, Function.Bijective (mfderiv K I (f ∘ g) y)) :
    map (f ∘ g) hfg hfg' = (map f hf hf').comp (map g hg hg') := by
  have hf₁ := (contMDiff_map hf hf' 1 hf).mdifferentiable one_ne_zero
  have hg₁ := (contMDiff_map hg hg' 1 hg).mdifferentiable one_ne_zero
  exact ContinuousMap.ext fun ξ => (congrFun (eq_map_of_preserves hfg hfg' (hf₁.comp hg₁)
    (fun _ => rfl) fun ξ => Manifold.Orientation.PreservesAt.comp (map_preserves hf hf' _)
      (map_preserves hg hg' ξ) (hf₁ _) (hg₁ ξ)) ξ).symm

/-- Property. The induced map commutes with the exchange of the sheets. -/
theorem map_deck (ξ : OrientationCover J N) :
    map f hf hf' (deck 1 ξ) = deck 1 (map f hf hf' ξ) :=
  congrArg (mk (f ξ.proj)) (Orientation.congr_neg _ _)

end General

/-! ### Examples -/

/-- Example. The map induced by the reflection of the line reverses the orientation. -/
theorem map_neg_real (h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 fun x : ℝ => -x)
    (h' : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => -x) x)) (x : ℝ)
    (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    map (fun x : ℝ => -x) h h' (mk (I := 𝓘(ℝ)) x o) = mk (I := 𝓘(ℝ)) (-x) (-o) := by
  set e : ℝ ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => -x) x).toLinearMap (h' x)
  have he : LinearMap.det (e : ℝ →ₗ[ℝ] ℝ) = -1 := by
    rw [LinearMap.det_ring]
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => -x) x (1 : ℝ) = -1
    rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
    rfl
  refine congrArg (mk (I := 𝓘(ℝ)) (-x)) ((Orientation.congr_self e o).trans ?_)
  exact (Orientation.map_eq_neg_iff_det_neg o e (Fintype.card_fin _)).2 (by rw [he]; norm_num)

/-- Example. The lift of the identity of the line sends each point to the pair of the point and the
orientation there. -/
theorem orientedLift_id_real (h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (id : ℝ → ℝ))
    (h' : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) x))
    (o : Manifold.Orientation 𝓘(ℝ) ℝ) (x : ℝ) : orientedLift id h h' o x = mk x (o.toFun x) :=
  DFunLike.congr_fun (map_id h h') (mk x (o.toFun x))

/-- In even dimension the map `x ↦ -x` of the sphere reverses orientation. -/
private theorem reverses_neg_sphereOrientation {n : ℕ} (hn : Even n) :
    (Manifold.sphereOrientation n).Reverses (Manifold.sphereOrientation n)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) := by
  have h := mt (Manifold.preserves_neg_sphereOrientation_iff n).1 (Nat.not_odd_iff_even.2 hn)
  have h1 : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) =
      Manifold.sphereEquiv (LinearIsometryEquiv.neg ℝ) := funext fun x => Subtype.ext (by simp)
  rw [h1] at h ⊢
  rw [Manifold.preserves_sphereEquiv_iff, not_lt] at h
  exact (Manifold.reverses_sphereEquiv_iff n _).2
    (lt_of_le_of_ne h (LinearEquiv.isUnit_det' _).ne_zero)

/-- Example. The orientation covering of the projective space of even dimension `n` is the sphere:
the lift of the covering by the sphere is a homeomorphism. -/
theorem isHomeomorph_orientedLift_sphere {n : ℕ} (hn : Even n)
    (h : ContMDiff (𝓡 n) (𝓡 n) 1 (FinRealProjectiveSpace.proj n))
    (h' : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (FinRealProjectiveSpace.proj n) x)) :
    IsHomeomorph
      (orientedLift (FinRealProjectiveSpace.proj n) h h' (Manifold.sphereOrientation n)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set s := orientedLift (FinRealProjectiveSpace.proj n) h h' (Manifold.sphereOrientation n)
  have hs : MDifferentiable (𝓡 n) (𝓡 n) s :=
    (contMDiff_orientedLift h h' 1 h (Manifold.sphereOrientation n)).mdifferentiable one_ne_zero
  have hd : MDifferentiable (𝓡 n) (𝓡 n)
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x :=
    (contMDiff_neg_sphere (m := 1)).mdifferentiable one_ne_zero
  have hneg (x) : s (-x) = deck 1 (s x) := by
    rw [← orientedLift_neg]
    refine eq_orientedLift_of_preservesAt h h' _ ((hs (-x)).comp x (hd x))
      (funext fun z => FinRealProjectiveSpace.proj_eq_proj_iff.2 (Or.inr rfl)) ?_
    exact Manifold.Orientation.PreservesAt.comp (orientedLift_preserves h h' _ (-x))
      (Manifold.Orientation.preservesAt_neg_left_iff.2 (reverses_neg_sphereOrientation hn x))
      (hs (-x)) (hd x)
  refine isHomeomorph_iff_continuous_bijective.2 ⟨s.continuous, fun x y hxy => ?_, fun ξ => ?_⟩
  · rcases FinRealProjectiveSpace.proj_eq_proj_iff.1 (congrArg proj hxy) with rfl | rfl
    · rfl
    · exact absurd ((hneg y).symm.trans hxy) (OrientationCoverSanity.deck_ne 1 (s y))
  · obtain ⟨x, hx⟩ := FinRealProjectiveSpace.surjective_proj n ξ.proj
    rcases (OrientationCoverSanity.proj_eq_proj_iff (s x) ξ).1 hx.symm with rfl | rfl
    · exact ⟨x, rfl⟩
    · exact ⟨-x, hneg x⟩

end Published2.OrientationCoverMapSanity
