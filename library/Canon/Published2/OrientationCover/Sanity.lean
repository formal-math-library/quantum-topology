/-
Tests for the orientation covering of a manifold.
-/
import Canon.Lemmas.Links2.OrientationCover
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.SpinCovering
import Canon.Published2.OrientationCover
import Canon.Published2.OrientationCover.Space.Sanity

/-!
# Tests for the orientation covering

The covering: its two sheets and its smooth structure.  The exchange of the sheets: its values and
that it is the covering transformation other than the identity.  The canonical orientation: its
values, its uniqueness, and that the exchange of the sheets reverses it.  Sections: they are the
orientations of the open subsets, and they preserve orientation.  Example: an oriented manifold,
which is covered by two copies of itself.
-/

namespace Published2.OrientationCoverSanity

open scoped Manifold Topology ContDiff
open Module TopologicalSpace Set OrientationCover Bundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-! ### The covering -/

/-- Property. The points over the point under `ξ` are `ξ` and its image under the exchange of the
sheets. -/
theorem proj_eq_proj_iff (ξ η : OrientationCover I M) : η.proj = ξ.proj ↔ η = ξ ∨ η = deck 1 ξ :=
  ⟨Manifold.TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq, by rintro (rfl | rfl) <;> rfl⟩

/-- Property. The covering has exactly two sheets. -/
theorem isDoubleCovering_proj : IsDoubleCovering (proj : OrientationCover I M → M) := by
  refine ⟨isCoveringMap_proj, fun x => ?_⟩
  obtain ⟨ξ, rfl⟩ : ∃ ξ : OrientationCover I M, ξ.proj = x :=
    Manifold.TwistedIBundle.Cover.surjective_proj x
  have h : (proj ⁻¹' {ξ.proj} : Set (OrientationCover I M)) = {ξ, deck 1 ξ} :=
    Set.ext fun η => proj_eq_proj_iff ξ η
  have hne : ξ ≠ deck 1 ξ := (Manifold.TwistedIBundle.Cover.deck_ne ξ).symm
  rw [h, Set.ncard_pair hne]

/-- Property. The smooth structure is that of a covering space: the projection is a local
diffeomorphism, and a continuous map into the covering is smooth when its composite with the
projection is. -/
theorem contMDiff_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] (n : WithTop ℕ∞) [IsManifold I n M] {f : N → OrientationCover I M}
    (hf : Continuous f) : ContMDiff J I n f ↔ ContMDiff J I n (proj ∘ f) :=
  ⟨fun h => (isLocalDiffeomorph_proj n).contMDiff.comp h,
    PullbackCharts.contMDiff_of_comp isLocalHomeomorph_proj hf⟩

/-! ### The exchange of the sheets -/

/-- Value. The exchange of the sheets keeps the point and reverses the orientation. -/
theorem deck_mk (n : WithTop ℕ∞) [IsManifold I n M] (x : M)
    (o : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) : deck n (mk x o) = mk x (-o) := rfl

/-- Property. The exchange of the sheets is an involution. -/
theorem deck_deck (n : WithTop ℕ∞) [IsManifold I n M] (ξ : OrientationCover I M) :
    deck n (deck n ξ) = ξ := Manifold.TwistedIBundle.Cover.deck_deck ξ

/-- Property. The exchange of the sheets moves every point. -/
theorem deck_ne (n : WithTop ℕ∞) [IsManifold I n M] (ξ : OrientationCover I M) : deck n ξ ≠ ξ :=
  Manifold.TwistedIBundle.Cover.deck_ne ξ

/-- Link. The exchange of the sheets is the deck transformation of a double covering. -/
theorem deck_eq_sheetSwap (n : WithTop ℕ∞) [IsManifold I n M] (ξ : OrientationCover I M) :
    deck n ξ = isDoubleCovering_proj.sheetSwap ξ := by
  have h := (proj_eq_proj_iff ξ (isDoubleCovering_proj.sheetSwap ξ)).1
    (isDoubleCovering_proj.apply_otherPoint ξ)
  exact (h.resolve_left (isDoubleCovering_proj.otherPoint_ne ξ)).symm

/-! ### The canonical orientation -/

/-- Value. The differential of the projection carries the canonical orientation at a point to the
orientation that the point stands for. -/
theorem orientation_carries (ξ : OrientationCover I M) :
    ∃ A : TangentSpace I ξ ≃ₗ[ℝ] TangentSpace I ξ.proj,
      (∀ v, A v = mfderiv I I (proj : OrientationCover I M → M) ξ v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (orientation.toFun ξ) = ξ.localOrientation :=
  ⟨((isLocalDiffeomorph_proj 1).mfderivToContinuousLinearEquiv one_ne_zero ξ).toLinearEquiv,
    fun _ => rfl, (Orientation.map (Fin (finrank ℝ E)) _).apply_symm_apply _⟩

/-- Property. It is the only orientation with these values. -/
theorem orientation_unique (o : Manifold.Orientation I (OrientationCover I M))
    (h : ∀ ξ, ∃ A : TangentSpace I ξ ≃ₗ[ℝ] TangentSpace I ξ.proj,
      (∀ v, A v = mfderiv I I (proj : OrientationCover I M → M) ξ v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (o.toFun ξ) = ξ.localOrientation) :
    o = orientation := by
  refine Manifold.Orientation.ext fun ξ => ?_
  obtain ⟨A, hA, hAo⟩ := h ξ
  obtain ⟨B, hB, hBo⟩ := orientation_carries ξ
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact (Orientation.map (Fin (finrank ℝ E)) A).injective (hAo.trans hBo.symm)

/-- Property. The exchange of the sheets reverses the canonical orientation. -/
theorem deck_reverses (n : WithTop ℕ∞) [IsManifold I n M] (hn : n ≠ 0) :
    (orientation : Manifold.Orientation I (OrientationCover I M)).Reverses orientation
      (deck n) := by
  intro ξ
  have hd : mfderiv I I (deck n) ξ = ContinuousLinearMap.id ℝ E :=
    (mfderiv_proj_comp ((deck n).mdifferentiable hn ξ)).symm.trans (mfderiv_proj ξ)
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation, hd,
    Manifold.Orientation.neg_toFun, orientation_toFun, orientation_toFun]
  exact (neg_neg ξ.localOrientation).symm ▸ Manifold.CarriesOrientation.id _

/-! ### Sections -/

/-- Property. The section given by an orientation of an open subset is continuous. -/
theorem continuous_ofOrientation {U : Opens M} (o : Manifold.Orientation I U) :
    Continuous (ofOrientation o) := by
  refine continuous_iff_continuousAt.2 fun x₀ =>
    (Manifold.TwistedIBundle.Cover.nhds_hasBasis _).tendsto_right_iff.2 fun V hV => ?_
  filter_upwards [o.locally_const x₀, continuous_subtype_val.continuousAt hV] with x ⟨A, hA, hAo⟩ hx
  have h := Manifold.tangentCoordChange_opens (I := I) U x x₀
  exact ⟨hx, A, fun v => (hA v).trans (DFunLike.congr_fun h v), hAo⟩

/-- Property. The continuous sections over an open subset are given by its orientations. -/
theorem exists_eq_ofOrientation {U : Opens M} {s : U → OrientationCover I M} (hs : Continuous s)
    (h : ∀ x, (s x).proj = x) : ∃! o : Manifold.Orientation I U, s = ofOrientation o := by
  refine ⟨⟨fun x => (s x).localOrientation, fun x₀ => ?_⟩, ?_, ?_⟩
  · filter_upwards [hs.continuousAt
      (Manifold.TwistedIBundle.Cover.sheet_mem_nhds (s x₀) Filter.univ_mem)] with x ⟨_, A, hA, hAo⟩
    have key : tangentCoordChange I (s x).proj (s x₀).proj (s x).proj =
        tangentCoordChange I x x₀ x := by
      rw [h x, h x₀, Manifold.tangentCoordChange_opens U x x₀]
    exact ⟨A, fun v => (hA v).trans (DFunLike.congr_fun key v), hAo⟩
  · exact funext fun x => Manifold.TwistedIBundle.Cover.ext (h x) rfl
  · rintro o rfl
    rfl

/-- Property. The section given by an orientation of an open subset preserves orientation. -/
theorem ofOrientation_preserves {U : Opens M} (o : Manifold.Orientation I U) :
    o.Preserves orientation (ofOrientation o) := by
  intro x
  have hs : ContMDiff I I 1 (ofOrientation o) :=
    (contMDiff_iff 1 (continuous_ofOrientation o)).2 contMDiff_subtype_val
  refine (preservesAt_orientation_iff o (hs.mdifferentiable one_ne_zero x)).2 ?_
  have h : mfderiv I I (proj ∘ ofOrientation o) x = ContinuousLinearMap.id ℝ E :=
    Manifold.mfderiv_opens_subtype_val (I := I) U x
  exact h ▸ Manifold.CarriesOrientation.id _

/-! ### Examples -/

/-- Example. An oriented manifold is covered by two copies of itself, one for its orientation and
one for the opposite orientation. -/
theorem isHomeomorph_sumElim (o : Manifold.Orientation I M) :
    IsHomeomorph (Sum.elim (fun x => mk x (o.toFun x)) fun x => mk x (-o.toFun x) :
      M ⊕ M → OrientationCover I M) := by
  have h (o : Manifold.Orientation I M) : IsLocalHomeomorph
      (fun x => mk x (o.toFun x) : M → OrientationCover I M) :=
    IsLocalHomeomorph.of_comp (g := (proj : OrientationCover I M → M))
      (Homeomorph.refl M).isLocalHomeomorph isLocalHomeomorph_proj
      (Manifold.TwistedIBundle.Cover.continuous_mk_orientation o)
  have hne (x y : M) : mk x (o.toFun x) ≠ mk y (-o.toFun y) := by
    intro hxy
    obtain rfl : x = y := congrArg proj hxy
    exact deck_ne 1 (mk x (o.toFun x)) hxy.symm
  refine ⟨(h o).continuous.sumElim (h (-o)).continuous, ?_, ?_, fun ξ => ?_⟩
  · exact isOpenMap_sum.2 ⟨(h o).isOpenMap, (h (-o)).isOpenMap⟩
  · rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (congrArg proj hxy)
    · exact absurd hxy (hne x y)
    · exact absurd hxy.symm (hne y x)
    · exact congrArg Sum.inr (congrArg proj hxy)
  · rcases (proj_eq_proj_iff (mk ξ.proj (o.toFun ξ.proj)) ξ).1 rfl with h | h
    · exact ⟨Sum.inl ξ.proj, h.symm⟩
    · exact ⟨Sum.inr ξ.proj, h.symm⟩

end General

/-- Example. On the orientation covering of the line all tangent spaces are the line, and the
canonical orientation at the pair of `x` and `o` is `o`. -/
theorem orientation_real (x : ℝ) (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    orientation.toFun (mk (I := 𝓘(ℝ)) x o) = o :=
  orientation_toFun _

/-- Example. The exchange of the sheets has no fixed point on the orientation covering of the
line. -/
theorem deck_ne_real (ξ : OrientationCover 𝓘(ℝ) ℝ) : deck 1 ξ ≠ ξ := deck_ne 1 ξ

/-- Example. Over an open subset of the line, the section given by an orientation preserves
orientation. -/
theorem ofOrientation_preserves_real (U : Opens ℝ) (o : Manifold.Orientation 𝓘(ℝ) U) :
    o.Preserves orientation (ofOrientation o) := ofOrientation_preserves o

end Published2.OrientationCoverSanity
