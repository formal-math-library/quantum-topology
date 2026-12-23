/-
Infinitely many pseudo-Anosov classes of infinite order in the quantum representations
(Detcherry and Kalfagianni), proved.
-/
import Canon.Bridge.Proofs.QuantumRep.CappedOperator
import Canon.Bridge.Proofs.QuantumRep.ClosedMoves
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.CappedCurves
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Bridge.Proofs.Surface.SlideClasses
import Canon.Bridge.Proofs.Surface.WordSlideCurves
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.QuantumRep.Colour
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.InfiniteFamily
import Canon.QuantumRep.AMU.Statements

/-!
# An infinite family satisfying the conjecture of Andersen, Masbaum and Ueno: proof

The surface is realised as the closed model surface less discs about marked points.  The classes
are those of twists in the handles followed by a slide of the points that is the identity about
them.

## Main results

* `QuantumRep.exists_infinite_pseudoAnosov_infinite_order_proved`.
-/

namespace Manifold

open scoped Manifold Topology ContDiff
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The inverse carries orientations back. -/
private theorem map_symm_eq_of_map_eq {ι : Type*} (e : E' ≃ₗ[ℝ] E')
    {x y : _root_.Orientation ℝ E' ι} (h : _root_.Orientation.map ι e x = y) :
    _root_.Orientation.map ι e.symm y = x := by
  subst h
  exact (_root_.Orientation.map ι e).symm_apply_apply x

/-- An automorphism of positive determinant keeps orientations. -/
private theorem map_eq_self_of_det_pos [FiniteDimensional ℝ E']
    (x : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) (C : E' ≃ₗ[ℝ] E')
    (h : 0 < LinearMap.det (C : E' →ₗ[ℝ] E')) :
    _root_.Orientation.map (Fin (finrank ℝ E')) C x = x :=
  (_root_.Orientation.map_eq_iff_det_pos x C (Fintype.card_fin _)).2 h

/-- Nearby members of a continuous family of linear maps differ by positive determinants. -/
private theorem eventually_det_pos [FiniteDimensional ℝ E'] {T : ℝ → E →L[ℝ] E'} {t₀ : ℝ}
    (hT : ContinuousAt T t₀) (e : E ≃ₗ[ℝ] E') (he : ∀ v, T t₀ v = e v) :
    ∀ᶠ t in 𝓝 t₀, ∀ C : E' ≃ₗ[ℝ] E', (∀ v, T t v = C (e v)) →
      0 < LinearMap.det (C : E' →ₗ[ℝ] E') := by
  let s : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E' →ₗ[ℝ] E)
  have h1 : Continuous fun L : E →L[ℝ] E' => L.comp s := by
    exact continuous_id.clm_comp continuous_const
  have h2 : Continuous fun L : E →L[ℝ] E' => (L.comp s).det :=
    ContinuousLinearMap.continuous_det.comp h1
  have hc : ContinuousAt (fun t => ((T t).comp s).det) t₀ :=
    ContinuousAt.comp (f := T) (g := fun L : E →L[ℝ] E' => (L.comp s).det) h2.continuousAt hT
  have h0 : (T t₀).comp s = ContinuousLinearMap.id ℝ E' :=
    ContinuousLinearMap.ext fun v => (he (e.symm v)).trans (e.apply_symm_apply v)
  have hid : (ContinuousLinearMap.id ℝ E').det = 1 := LinearMap.det_id
  have hpos : 0 < ((T t₀).comp s).det := by
    rw [h0, hid]
    exact one_pos
  filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hpos)] with t ht C hC
  have hCe : (C : E' →ₗ[ℝ] E') = (((T t).comp s : E' →L[ℝ] E') : E' →ₗ[ℝ] E') :=
    LinearMap.ext fun v =>
      ((hC (e.symm v)).trans (congrArg (fun u => C u) (e.apply_symm_apply v))).symm
  rw [hCe]
  exact ht

/-- For a jointly `C¹` family of maps with bijective differentials at `x₀`, preserving orientation
at `x₀` is locally constant in the parameter. -/
private theorem eventually_preservesAt_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  let D : ℝ → E →L[ℝ] E' := fun t => mfderiv I I' (f t) x₀
  let T : ℝ → E →L[ℝ] E' := inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀
  let e : ℝ → E ≃ₗ[ℝ] E' := fun t => LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E') (hbij t)
  have hTc : ContinuousAt T t₀ := hD
  have hT₀ : ∀ v, T t₀ v = e t₀ v := fun v => congrArg (fun L : E →L[ℝ] E' => L v) hD₀
  have h3 := eventually_det_pos hTc (e t₀) hT₀
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  have hTB : ∀ v, T t v = B' (D t v) := hDx
  let C : E' ≃ₗ[ℝ] E' := ((e t₀).symm.trans (e t)).trans B'
  have hCe : ∀ v, T t v = C (e t₀ v) := fun v =>
    (hTB v).trans (congrArg (fun u => B' (e t u)) ((e t₀).symm_apply_apply v)).symm
  have hTC : ∀ v, T t v = C (D t₀ v) := hCe
  have hCo := map_eq_self_of_det_pos (E' := E') (o'.toFun (f t₀ x₀)) C (ht3 C hCe)
  constructor
  · intro h
    have h1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀)) (D t) := h
    have h2 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (T t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'.symm
        (by rw [_root_.Orientation.map_refl]; rfl) (map_symm_eq_of_map_eq (E' := E') B' hB'o) h1
        (fun v => (B'.symm_apply_apply (D t v)).symm.trans
          (congrArg (fun u => B'.symm u) (hTB v).symm))
    exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C
      (by rw [_root_.Orientation.map_refl]; rfl) hCo h2 hTC
  · intro h
    have h1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (D t₀) := h
    have h2 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (T t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C.symm
        (by rw [_root_.Orientation.map_refl]; rfl) (map_symm_eq_of_map_eq C hCo) h1
        (fun v => (C.symm_apply_apply (D t₀ v)).symm.trans
          (congrArg (fun u => C.symm u) (hTC v).symm))
    exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
      (by rw [_root_.Orientation.map_refl]; rfl) hB'o h2 hDx

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hloc : IsLocallyConstant fun t => o.PreservesAt o' (f t) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (eventually_preservesAt_iff (hf s) hbij).mono fun _ h => propext h
  exact cast (hloc.apply_eq_of_preconnectedSpace t₀ t) h₀

end Manifold

open Set Function Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction

variable {g : ℕ}

/-- The flat composite and the word of twists, as members of the group of the closed surface,
have the same class. -/
theorem exists_diffeoGroup_flatWordSlide (hg : 0 < g) (n : ℕ) (k : ℕ → ℤ) :
    ∃ F W : _root_.Surface.diffeoGroup (closedModelOrientation g) (∅ : Set (Surface g)),
      ⇑(F : Surface g ≃ₜ Surface g) = flatWordSlide hg n k ∧
      ⇑(W : Surface g ≃ₜ Surface g) = handleWord g k g ∧
      (QuotientGroup.mk F : _root_.Surface.Mod (closedModelOrientation g) (∅ : Set (Surface g))) =
        QuotientGroup.mk W := by
  obtain ⟨G, hG, h0, h1⟩ := smoothIsotopicThrough_flatWordSlide_handleWord hg n k
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hor : ∀ t, (closedModelOrientation g).Preserves (closedModelOrientation g) (G t) := by
    intro t p
    refine Manifold.Orientation.PreservesAt.of_family (f := fun s => ⇑(G s)) (t₀ := 1)
      (fun s => ?_) (fun s => ?_) ?_ t
    · exact (hG.of_le (by simp)).contMDiffAt
    · exact (((G s).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv hn0).bijective
    · rw [h1]; exact preserves_handleWord_closedModel g k p
  have hmem : ∀ t, (G t).toHomeomorph ∈
      _root_.Surface.diffeoGroup (closedModelOrientation g) (∅ : Set (Surface g)) := fun t =>
    ⟨⟨⟨(G t).contMDiff, (G t).symm.contMDiff, hor t⟩, fun x hx => by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩, image_empty _⟩
  exact ⟨⟨_, hmem 0⟩, ⟨_, hmem 1⟩, h0, h1,
    _root_.Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => (G t).toHomeomorph, hmem, hG, rfl, rfl⟩⟩

/-- A power in the group of homeomorphisms is the iterate. -/
theorem coe_pow_diffeoGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}
    (f : _root_.Surface.diffeoGroup o P) (m : ℕ) :
    ⇑((f ^ m : _root_.Surface.diffeoGroup o P) : S ≃ₜ S) = (⇑(f : S ≃ₜ S))^[m] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ', ← ih, pow_succ']; rfl

/-- If every power of the word of twists moves, modulo the radical, a link off given points, so
does every power of an isotopic diffeomorphism. -/
theorem exists_moved_of_mk_eq {F W : _root_.Surface.diffeoGroup (closedModelOrientation g)
      (∅ : Set (Surface g))} {A : ℂˣ} {Z : Set (Surface g × ℝ)}
    (hFW : (QuotientGroup.mk F : _root_.Surface.Mod (closedModelOrientation g)
      (∅ : Set (Surface g))) =
      QuotientGroup.mk W) (m : ℕ)
    (h : ∃ K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (Surface g)) × ℝ),
        Disjoint (shadow K) Z ∧
        shadow K' = Prod.map (((W ^ m : _root_.Surface.diffeoGroup (closedModelOrientation g)
          (∅ : Set (Surface g))) : Surface g ≃ₜ Surface g)) id '' shadow K ∧
        Skein.SkeinModule.mk (Skein.thickenedOrientation
            ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) ℂ A K -
          Skein.SkeinModule.mk (Skein.thickenedOrientation
            ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) ℂ A K' ∉
        radical (Skein.thickenedOrientation
            ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) A) :
    ∃ K K' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (Surface g)) × ℝ),
        Disjoint (shadow K) Z ∧
        shadow K' = Prod.map (((F ^ m : _root_.Surface.diffeoGroup (closedModelOrientation g)
          (∅ : Set (Surface g))) : Surface g ≃ₜ Surface g)) id '' shadow K ∧
        Skein.SkeinModule.mk (Skein.thickenedOrientation
            ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) ℂ A K -
          Skein.SkeinModule.mk (Skein.thickenedOrientation
            ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) ℂ A K' ∉
        radical (Skein.thickenedOrientation
            ((closedModelOrientation g).restrictOpens (punctured (∅ : Set (Surface g))))) A := by
  obtain ⟨K, K', hK, hK', hne⟩ := h
  obtain ⟨K'', hK''⟩ := exists_shadow_eq_image (F ^ m).2 K
  refine ⟨K, K'', hK, hK'', ?_⟩
  have hiso : _root_.Surface.SmoothIsotopicThrough (𝓡 2)
      (_root_.Surface.diffeoGroup (closedModelOrientation g) (∅ : Set (Surface g)))
      ((F ^ m : _root_.Surface.diffeoGroup (closedModelOrientation g) (∅ : Set (Surface g))) :
        Surface g ≃ₜ Surface g)
      ((W ^ m : _root_.Surface.diffeoGroup (closedModelOrientation g) (∅ : Set (Surface g))) :
        Surface g ≃ₜ Surface g) :=
    _root_.Surface.Mod.mk_eq_mk_iff.1 (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, hFW])
  rw [← skeinMap_mk (F ^ m).2 A hK'',
    skeinMap_eq_of_smoothIsotopicThrough (F ^ m).2 (W ^ m).2 hiso A,
    skeinMap_mk (W ^ m).2 A hK']
  exact hne

/-- The two forms of a relation between conjugate integral powers. -/
theorem conj_zpow_cases {G : Type*} [Group G] {c a b : G} {k l : ℤ}
    (h : c * a ^ k * c⁻¹ = b ^ l) :
    c * a ^ k.natAbs = b ^ l.natAbs * c ∨ b ^ l.natAbs * (c * a ^ k.natAbs) = c := by
  rcases Int.natAbs_eq l with hl | hl <;> rcases Int.natAbs_eq k with hk | hk <;>
    rw [hl, hk] at h <;> simp only [zpow_natCast, zpow_neg] at h
  · exact .inl (by rw [← h]; group)
  · exact .inr (by rw [← h]; group)
  · exact .inr (by
      have h' : b ^ l.natAbs = (c * a ^ k.natAbs * c⁻¹)⁻¹ := by rw [h, inv_inv]
      rw [h']; group)
  · exact .inl (by
      have h' : b ^ l.natAbs = c * a ^ k.natAbs * c⁻¹ := by
        rw [← inv_inj, ← h]; group
      rw [h']; group)

section FreeIsotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The diffeomorphisms fixing the boundary that are isotopic to the identity when the isotopy may
move the boundary. -/
def freelyTrivial (o : Manifold.Orientation (𝓡∂ 2) S) :
    Subgroup (_root_.Surface.diffeoGroup o (∅ : Set S)) where
  carrier := {t | _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2)
    (_root_.Surface.orientationPreserving o) (t : S ≃ₜ S) 1}
  one_mem' := .refl (one_mem _) contMDiff_id
  mul_mem' := fun {f g} hf hg => by
    have h := _root_.Surface.SmoothIsotopicThrough.mul hf hg
    rwa [mul_one] at h
  inv_mem' := fun {g} hg => by
    have h1 : _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o)
        ((g : S ≃ₜ S))⁻¹ ((g : S ≃ₜ S))⁻¹ :=
      .refl (inv_mem g.2.1.1) (_root_.Surface.contMDiff_symm_of_mem_diffeoGroup g.2)
    have h2 := (_root_.Surface.SmoothIsotopicThrough.symm hg).mul h1
    simpa using h2

instance freelyTrivial_normal : (freelyTrivial o).Normal where
  conj_mem := fun g hg k => by
    have h1 : _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o)
        (k : S ≃ₜ S) k := .refl k.2.1.1 (_root_.Surface.contMDiff_of_mem_diffeoGroup k.2)
    have h2 : _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o)
        ((k : S ≃ₜ S))⁻¹ ((k : S ≃ₜ S))⁻¹ :=
      .refl (inv_mem k.2.1.1) (_root_.Surface.contMDiff_symm_of_mem_diffeoGroup k.2)
    have h3 := (h1.mul hg).mul h2
    change _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o)
      ((k : S ≃ₜ S) * g * (k : S ≃ₜ S)⁻¹) 1
    simpa using h3

/-- Isotopic diffeomorphisms agree modulo those that are freely isotopic to the identity. -/
theorem mk_freelyTrivial_eq_of_mk_eq {f g : _root_.Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : _root_.Surface.Mod o (∅ : Set S)) = QuotientGroup.mk g) :
    (QuotientGroup.mk f : _ ⧸ freelyTrivial o) = QuotientGroup.mk g := by
  rw [QuotientGroup.eq] at h ⊢
  obtain ⟨F, hF, hs, h0, h1⟩ := _root_.Surface.mem_smoothIsotopicToOne.1 h
  exact ⟨F, fun t => (hF t).1.1, hs, h0, h1⟩

/-- Diffeomorphisms that agree modulo those freely isotopic to the identity extend to maps of the
capped surface homotopic relative to the centres. -/
theorem Capping.homotopicRel_of_mk_freelyTrivial_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [CompactSpace S] [T2Space X]
    {n : ℕ} (κ : Capping S X n) {f g : _root_.Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : _ ⧸ freelyTrivial o) = QuotientGroup.mk g) :
    (κ.extendDiffeoHom o f : C(X, X)).HomotopicRel (κ.extendDiffeoHom o g) κ.centres := by
  have h1 : _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o)
      ((f : S ≃ₜ S)⁻¹ * g) 1 := QuotientGroup.eq.1 h
  have h2 : _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o)
      (f : S ≃ₜ S) f := .refl f.2.1.1 (_root_.Surface.contMDiff_of_mem_diffeoGroup f.2)
  have h3 := (h2.mul h1).symm
  rw [mul_one, mul_inv_cancel_left] at h3
  obtain ⟨F, -, hF, h0, h1⟩ := h3
  exact κ.homotopicRel_extendHom (Subgroup.inclusion Capping.diffeoGroup_le_fixing f)
    (Subgroup.inclusion Capping.diffeoGroup_le_fixing g) F hF.continuous h0 h1

end FreeIsotopy

/-- **Theorem of Detcherry and Kalfagianni**, proved.

Route: no published proof is followed, and no published result is cited without proof. Departure:
the source refers to another paper, where the classes are monodromies of fibred links. It names two
ingredients, which are not used: exponential growth of the Turaev-Viro invariants of a hyperbolic
fibred manifold gives infinite order, and Corollary 1.4, by which the complement of a link that
contains the figure-eight knot or the Borromean rings has such growth. Here the classes are explicit
and no geometrisation is used. The surface is the closed model surface of genus `g` less `n` discs
about points on a band round all the holes (`QuantumRep.exists_capping_closedModel`). A class is a
word of twists in the handles, by distinct large numbers of turns, followed by a slide of the points
that is constant about them (`QuantumRep.flatWordSlide`). A map fixing the boundary extends over the
discs (`QuantumRep.Capping.extendHom`). No power is periodic and powers of two members are not
conjugate, even modulo twists along the boundary, by the action on the loops at a point; none is reducible, by the action on homology and
arcs (`QuantumRep.image_ne_of_homotopicRel_wordSlide_pow`). With colour `0` on all circles the
operators map to skeins of the closed surface modulo the radical, where at large odd levels every
power of the word moves a link off the points (`QuantumRep.exists_forall_handleWord_moves_avoiding`,
`QuantumRep.not_isOfFinOrder_rep_of_capping`). -/
theorem exists_infinite_pseudoAnosov_infinite_order_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (g n : ℕ)
    (hS : _root_.Surface.IsOfType S g n 0) (hgn : (n = 2 ∧ 3 ≤ g) ∨ (3 ≤ n ∧ n ≤ g)) :
    ∃ F : Set (_root_.Surface.Mod o (∅ : Set S)), F.Infinite ∧
      (∀ φ ∈ F, _root_.Surface.Mod.IsPseudoAnosov φ ∧
        ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
          ∃ c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ, (∀ b, c b ∈ evenColours r) ∧
            ¬ IsOfFinOrder (rep o ∅ A c 0 φ)) ∧
      ∀ φ ∈ F, ∀ ψ ∈ F, φ ≠ ψ → ∀ k l : ℤ, k ≠ 0 → l ≠ 0 →
        ∀ t : _root_.Surface.diffeoGroup o (∅ : Set S),
          _root_.Surface.SmoothIsotopicThrough (𝓡∂ 2) (_root_.Surface.orientationPreserving o) (t : S ≃ₜ S) 1 →
            ¬ IsConj (φ ^ k) (ψ ^ l * QuotientGroup.mk t) := by
  have hg : 2 ≤ g := by omega
  have hg0 : 0 < g := by omega
  have hn : 0 < n := by omega
  have hng : n ≤ g := by omega
  have := hS.compactSpace
  have hp : Injective fun i : Fin n => slidePoint hg0 n i :=
    fun i j h => Fin.ext (slidePoint_injective hg0 hn h)
  obtain ⟨ι, e, hιs, hιi, hιb, hιo, he, hdisj, hrange, hbd⟩ :=
    exists_capping_closedModel o hS (fun i : Fin n => slidePoint hg0 n i) hp
      (fun i => flatRegion hg0 n i)
      fun i => ⟨isOpen_flatRegion hg0 n i, slidePoint_mem_flatRegion hg n i⟩
  let κ : Capping S (Surface g) n :=
    ⟨ι, e, hιs, hιi, hιb, fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2.1, hdisj,
      hrange, hbd⟩
  have hcent : κ.centres = (slidePoints hg0 n : Set (Surface g)) := by
    ext y
    simp only [Capping.centres, mem_range, Finset.mem_coe, mem_slidePoints]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.2, (he i).2.2.2.1.symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, (he ⟨i, hi⟩).2.2.2.1⟩
  let k : ℕ → ℕ → ℤ := Canon.QuantumRep.familyTurns g
  have hk : ∀ t j, (g : ℤ) < k t j := Canon.QuantumRep.lt_familyTurns g
  choose F W hF hW hFW using fun t => exists_diffeoGroup_flatWordSlide hg0 n (k t)
  have hFV : ∀ t, ∀ y ∈ ⋃ i : Fin n, flatRegion hg0 n i,
      (F t : Surface g ≃ₜ Surface g) y = y := fun t y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [hF, flatWordSlide_eq_self hg0 i.2 _ hi]
  have hVd : ∀ i z, ‖z‖ ≤ 1 → κ.disc i z ∈ ⋃ i : Fin n, flatRegion hg0 n i := fun i z _ =>
    mem_iUnion.2 ⟨i, (he i).2.2.2.2 (mem_range_self z)⟩
  choose f hf using fun t => κ.exists_diffeoGroup_map_eq hιo (F t)
    (isOpen_iUnion fun i : Fin n => isOpen_flatRegion hg0 n i) hVd (hFV t)
  have hext : ∀ t, κ.extendDiffeoHom o (f t) = (F t : Surface g ≃ₜ Surface g) := fun t =>
    κ.extendDiffeoHom_eq_of_map_eq (f t) _ (fun i z hz => hFV t _ (hVd i z hz)) (hf t)
  have hpow : ∀ t m, ((κ.extendDiffeoHom o (f t ^ m) : Surface g ≃ₜ Surface g) :
      C(Surface g, Surface g)) = flatPowerMap hg0 n (k t) m := fun t m => by
    ext1 y
    show κ.extendDiffeoHom o (f t ^ m) y = _
    rw [map_pow, hext, ← SubmonoidClass.coe_pow, coe_pow_diffeoGroup, hF]
    rfl
  let φ : ℕ → _root_.Surface.Mod o (∅ : Set S) := fun t => QuotientGroup.mk (f t)
  have hconj : ∀ s t, ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ∀ u ∈ freelyTrivial o,
      IsConj (φ s ^ a) (φ t ^ b * QuotientGroup.mk u) → s = t := by
    intro s t a b ha hb u hu hst
    obtain ⟨C, hC'⟩ := isConj_iff.1 hst
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective C
    have hC : (QuotientGroup.mk c : _ ⧸ freelyTrivial o) * QuotientGroup.mk (f s) ^ a *
        (QuotientGroup.mk c)⁻¹ = QuotientGroup.mk (f t) ^ b := by
      have h1 := mk_freelyTrivial_eq_of_mk_eq (f := c * f s ^ a * c⁻¹) (g := f t ^ b * u) hC'
      have h2 : (QuotientGroup.mk u : _ ⧸ freelyTrivial o) = 1 :=
        (QuotientGroup.eq_one_iff u).2 hu
      rw [QuotientGroup.mk_mul _ (f t ^ b) u, h2, mul_one] at h1
      exact h1
    refine Canon.QuantumRep.eq_of_range_familyTurns hg
      (range_eq_of_homotopicRel_conj hg hn (k := k s) (k' := k t) (by simp [k,
        Canon.QuantumRep.familyTurns]) (by have := hk s 0; omega)
        (fun j _ => by simp [k, Canon.QuantumRep.familyTurns])
        (fun j _ => by simp [k, Canon.QuantumRep.familyTurns])
        (Int.natAbs_ne_zero.2 ha) (Int.natAbs_ne_zero.2 hb) (κ.extendDiffeoHom o c)
        (fun p hp => κ.extendDiffeoHom_centre c (hcent.symm ▸ hp)) ?_)
    have hmul : ∀ u v : _root_.Surface.diffeoGroup o (∅ : Set S),
        ((κ.extendDiffeoHom o u : Surface g ≃ₜ Surface g) : C(Surface g, Surface g)).comp
          (κ.extendDiffeoHom o v : C(Surface g, Surface g)) =
          (κ.extendDiffeoHom o (u * v) : C(Surface g, Surface g)) := fun u v => by
      rw [map_mul]; rfl
    rw [← hpow, ← hpow, ← hcent]
    rcases conj_zpow_cases hC with h | h
    · refine .inl ?_
      rw [hmul, hmul]
      exact κ.homotopicRel_of_mk_freelyTrivial_eq h
    · refine .inr ?_
      rw [hmul, hmul]
      exact κ.homotopicRel_of_mk_freelyTrivial_eq h
  have hinj : Injective φ := fun s t h =>
    hconj s t 1 1 one_ne_zero one_ne_zero 1 (one_mem _) (by
      rw [zpow_one, zpow_one, h, QuotientGroup.mk_one, mul_one])
  refine ⟨range φ, infinite_range_of_injective hinj, ?_, ?_⟩
  swap
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne a b ha hb u hu hab
    exact hne (congrArg φ (hconj s t a b ha hb u hu hab))
  rintro _ ⟨t, rfl⟩
  refine ⟨⟨⟨g, n, 0, hS⟩, finite_empty, empty_subset _, ?_, ?_⟩, ?_⟩
  · -- not reducible
    rintro ⟨f', hf', C, hC, hCf⟩
    obtain ⟨m, hm, c, hc, hc₀, hc₁, hcm⟩ :=
      exists_iterate_image_eq_of_isEssentialCurveSystem hC _ hCf
    have h := κ.essential_image_curve hc hc₀ hc₁
    rw [hcent] at h
    obtain ⟨C', hC', hsc, hs₀, hs₁⟩ := h
    refine image_ne_of_homotopicRel_wordSlide_pow hg hn hng (fun j _ => hk t j)
      ((Canon.QuantumRep.familyTurns_injective g t).injOn) hm (κ.extendDiffeoHom o (f' ^ m))
      ?_ hsc hs₀ hs₁ ?_
    · have h1 := κ.homotopicRel_of_mk_eq (f := f' ^ m) (g := f t ^ m)
        (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, hf'])
      rw [hpow, hcent] at h1
      refine h1.trans (homotopicRel_flatPowerMap hg n (k t) m _ ?_)
      have hiter : ∀ l : ℕ, ⇑((wordSlide hg n (k t) ^ l : _) : Surface g ≃ₜ Surface g) =
          (⇑(wordSlide hg n (k t) : Surface g ≃ₜ Surface g))^[l] := fun l => by
        induction l with
        | zero => rfl
        | succ l ih => rw [pow_succ', iterate_succ', ← ih]; rfl
      exact hiter m
    · rw [hC']
      rw [show ⇑(κ.extendDiffeoHom o (f' ^ m)) = _ from κ.coe_extendDiffeoHom _, ← image_comp]
      refine Eq.trans (image_congr fun x _ => κ.extendMap_map _ x) ?_
      rw [← image_image κ.map, coe_pow_diffeoGroup, hcm]
  · -- not periodic
    rintro ⟨f', hf', m, hm, hiso⟩
    rw [← SubmonoidClass.coe_pow] at hiso
    have h1 := κ.homotopicRel_one_of_isotopic hiso
    have h2 := κ.homotopicRel_of_mk_eq (f := f' ^ m) (g := f t ^ m)
      (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, hf'])
    rw [hpow, hcent] at h2
    rw [hcent] at h1
    exact not_homotopicRel_id_flatPowerMap hg hn
      (fun j _ => by have := hk t j; omega) (Nat.pos_of_ne_zero hm) (h1.symm.trans h2)
  · obtain ⟨r₀, hr₀⟩ := exists_forall_handleWord_moves_avoiding hg (k t)
      (by have := hk t 0; omega)
    refine ⟨max r₀ 3, fun r hr hodd A hA => ⟨fun _ => 0, fun _ => ?_, ?_⟩⟩
    · exact (mem_evenColours_of_odd hodd).2 ⟨⟨0, rfl⟩, le_of_max_le_right hr⟩
    · refine not_isOfFinOrder_rep_of_capping o _ κ hιo A (f t) (F t) (fun x => (hf t x).symm)
        fun m hm => exists_moved_of_mk_eq (hFW t) m ?_
      rw [hcent]
      refine hr₀ r (le_of_max_le_left hr) hodd A hA (slidePoints hg0 n) (fun q hq => ?_) (W t)
        (hW t) m hm
      obtain ⟨i, -, rfl⟩ := mem_slidePoints.1 hq
      exact (slidePoint_mem_flatRegion hg n i).2.1.le

end QuantumRep

end
