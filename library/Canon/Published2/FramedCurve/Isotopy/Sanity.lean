/-
Tests for the isotopy of framed links relative to some components.
-/
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Links2.FramedCurve.Isotopy
import Canon.Lemmas.Links2.FramedCurve.Plane
import Canon.Published2.FramedCurve.Isotopy
import Canon.Published2.FramedCurve.Link.Sanity
import Canon.Skein.ThreadUnion

/-!
# Tests for the isotopy of framed links relative to some components

* It is an equivalence relation on framed links, and the fewer components are kept, the more framed
  links are isotopic.
* In a vector space and relative to no component it is the library's isotopy of framed links.  In
  any manifold, the middle lines of the bands in the library's isotopies of bands are an example.
* The components other than a kept one move in the complement of its curve.  So a circle inside the
  unit circle of the plane cannot be moved outside while the unit circle is kept.
* The unit circle of the plane is isotopic to its translates, but not relative to itself.
* The vertical framing of the unit circle in space is equivalent to the radial one.  In the plane
  the two radial framings of the unit circle are not equivalent.
-/

namespace Published2.FramedCurveIsotopySanity

open scoped Manifold ContDiff
open Set Real Published2.FramedCurve Published2.FramedCurveSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} {T : ℝ} {S S' : Set ι} {ν ν' : ι → ℝ → TangentBundle I M}

/-- Isotopy relative to the components in `S` is an equivalence relation on framed links. -/
theorem equivalence (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (T : ℝ) (S : Set ι) :
    Equivalence fun ν ν' : {ν : ι → ℝ → TangentBundle I M // IsFramedLinkOn I T ν univ} ↦
      IsotopicRel I T S ν.1 ν'.1 :=
  ⟨fun ν ↦ .refl ν.2 S, .symm, .trans⟩

/-- An isotopy which keeps more components keeps fewer. -/
theorem mono (h : IsotopicRel I T S' ν ν') (hS : S ⊆ S') : IsotopicRel I T S ν ν' := by
  obtain ⟨G, hG, hl, hp, h0, h1⟩ := h
  exact ⟨G, hG, hl, fun i hi ↦ hp i (hS hi), h0, h1⟩

/-- The components other than a kept one move in the complement of its curve. -/
theorem joinedIn_compl (h : IsotopicRel I T S ν ν') {i j : ι} (hi : i ∈ S) (hij : i ≠ j) (t : ℝ) :
    JoinedIn {x | ∀ s, (ν i s).proj ≠ x} (ν j t).proj (ν' j t).proj := by
  obtain ⟨G, hG, hl, hp, rfl, rfl⟩ := h
  have hc : Continuous fun u : ℝ ↦ (G u j t).proj :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
      ((hG j).continuous.comp (f := fun u : ℝ ↦ (u, t)) (by fun_prop))
  refine JoinedIn.ofLine hc.continuousOn rfl rfl ?_
  rintro _ ⟨u, -, rfl⟩ s hs
  rw [← hp i hi u s] at hs
  exact hij ((hl u).2.2 (i, s) trivial (j, t) trivial hs).1

end General

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- **In a vector space** and relative to no component this is the library's isotopy of framed
links. -/
theorem isotopicRel_empty_iff {L L' : Knot.FramedLink V n} :
    IsotopicRel 𝓘(ℝ, V) (M := V) (2 * π) ∅ (fun i t ↦ ⟨L.toFun i t, L.framing i t⟩)
      (fun i t ↦ ⟨L'.toFun i t, L'.framing i t⟩) ↔ L.IsotopicB L' := by
  constructor
  · rintro ⟨G, hG, hl, -, h0, h1⟩
    have h (u : ℝ) := (FramedCurveLinkSanity.isFramedLinkOn_univ_iff
      (c := fun i t ↦ (G u i t).proj) (v := fun i t ↦ ((G u i t).2 : V))).1 (hl u)
    choose K hK hK' using h
    have e (u : ℝ) (i : Fin n) (t : ℝ) :
        (⟨(K u).toFun i t, (K u).framing i t⟩ : TangentBundle 𝓘(ℝ, V) V) = G u i t := by
      rw [hK, hK']
    have hs (i : Fin n) := (contMDiff_framedPoint_iff (c := fun p ↦ (K p.1).toFun i p.2)
      (v := fun p ↦ (K p.1).framing i p.2)).1 ((hG i).congr fun p ↦ e p.1 i p.2)
    have hL {u : ℝ} {L : Knot.FramedLink V n} (h : G u = fun i t ↦ ⟨L.toFun i t, L.framing i t⟩) :
        K u = L := Knot.FramedLink.ext' (fun i t ↦ by rw [hK, h]) fun i t ↦ by rw [hK', h]
    exact ⟨K, fun i ↦ (hs i).1, fun i ↦ (hs i).2, hL h0, hL h1⟩
  · rintro ⟨G, hG, hG', rfl, rfl⟩
    exact ⟨fun u i t ↦ ⟨(G u).toFun i t, (G u).framing i t⟩,
      fun i ↦ contMDiff_framedPoint_iff.2 ⟨hG i, hG' i⟩,
      fun u ↦ FramedCurveLinkSanity.isFramedLinkOn_univ_iff.2 ⟨G u, rfl, rfl⟩, by simp, rfl, rfl⟩

/-- **The library's isotopies of bands** move the middle lines of the bands, with the derivatives
across the bands, by an isotopy. -/
theorem isotopicRel_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {G : ℝ → Fin n → ℝ × ℝ → M}
    (h : Skein.IsFramedLinkIsotopy I G) :
    IsotopicRel I 1 ∅
      (fun i t ↦ ⟨G 1 i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (G 1 i) (t, 0) ((0, 1) : ℝ × ℝ)⟩)
      fun i t ↦ ⟨G 2 i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (G 2 i) (t, 0) ((0, 1) : ℝ × ℝ)⟩ := by
  let w : ℝ → ℝ := fun u ↦ 1 + smoothTransition u
  have hw : ContDiff ℝ ∞ w := contDiff_const.add smoothTransition.contDiff
  let F (r : ℝ) (i : Fin n) (t : ℝ) : TangentBundle I M :=
    ⟨G r i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (G r i) (t, 0) ((0, 1) : ℝ × ℝ)⟩
  refine ⟨fun u ↦ F (w u), fun i ↦ ?_, fun u ↦
    FramedCurveLinkSanity.isFramedLinkOn_band (h.2.1 _ ⟨?_, ?_⟩), by simp,
    congrArg F (by simp [w]), congrArg F (by norm_num [w])⟩
  · have hG := (h.1 i).contMDiff_tangentMap (m := ∞) (by simp)
    have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ ↦
        (⟨(w p.1, p.2, 0), ((0, 0, 1) : ℝ × ℝ × ℝ)⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) :=
      contMDiff_framedPoint_iff.2 ⟨by fun_prop, contDiff_const⟩
    refine (hG.comp hσ).congr fun p ↦ Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have hj : HasFDerivAt (fun x : ℝ × ℝ ↦ (w p.1, x))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.id ℝ (ℝ × ℝ))) (p.2, 0) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hc := mfderiv_comp_apply (p.2, (0 : ℝ)) (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (I'' := I) (g := fun q : ℝ × ℝ × ℝ ↦ G q.1 i q.2) (f := fun x : ℝ × ℝ ↦ (w p.1, x))
      ((h.1 i).mdifferentiableAt (by simp)) hj.differentiableAt.mdifferentiableAt ((0, 1) : ℝ × ℝ)
    have e : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ × ℝ ↦ (w p.1, x)) (p.2, 0)
        ((0, 1) : ℝ × ℝ) : ℝ × ℝ × ℝ) = (0, 0, 1) := by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ ↦ l (0, 1)) hj.fderiv
    rw [e] at hc
    exact hc
  · linarith [smoothTransition.nonneg u]
  · linarith [smoothTransition.le_one u]

end VectorSpace

section Examples

/-- **Equivalent framings.** In space the vertical framing of the unit circle can be deformed into
the radial one. -/
theorem isotopicRel_circle :
    IsotopicRel 𝓘(ℝ, ℝ × ℝ × ℝ) (M := ℝ × ℝ × ℝ) (2 * π) univ
      (fun (_ : Unit) t ↦ ⟨(cos t, sin t, 0), (0 : ℝ), (0 : ℝ), (1 : ℝ)⟩)
      fun _ t ↦ ⟨(cos t, sin t, 0), cos t, sin t, (0 : ℝ)⟩ := by
  let F (u x y : ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
    ⟨(x, y, 0), sin (π / 2 * u) * x, sin (π / 2 * u) * y, cos (π / 2 * u)⟩
  have hF (u t : ℝ) : F u (cos (t + 2 * π)) (sin (t + 2 * π)) = F u (cos t) (sin t) := by
    rw [cos_add_two_pi, sin_add_two_pi]
  refine ⟨fun u _ t ↦ F u (cos t) (sin t),
    fun _ ↦ contMDiff_framedPoint_iff.2 ⟨by fun_prop, by fun_prop⟩, fun u ↦
    ⟨fun _ ↦ hF u, fun p _ ↦ isFramedAt_field_iff.2
      ⟨ContDiff.contDiffAt (by fun_prop), ContDiff.contDiffAt (by fun_prop), ?_⟩,
      fun p _ q _ hpq ↦ ⟨rfl, exists_int_of_cos_sin (congrArg Prod.fst hpq)
        (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hpq)⟩⟩, fun _ _ _ _ ↦ rfl, by simp [F], by simp [F]⟩
  · rw [(HasDerivAt.prodMk (hasDerivAt_cos p.2) (HasDerivAt.prodMk (hasDerivAt_sin p.2)
      (hasDerivAt_const p.2 (0 : ℝ)))).deriv, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a * -sin p.2 + b * (sin (π / 2 * u) * cos p.2) = 0 := congrArg Prod.fst hab
    have h2 : a * cos p.2 + b * (sin (π / 2 * u) * sin p.2) = 0 :=
      congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hab
    have h3 : a * 0 + b * cos (π / 2 * u) = 0 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hab
    have h4 := sin_sq_add_cos_sq p.2
    have h5 := sin_sq_add_cos_sq (π / 2 * u)
    constructor
    · linear_combination -sin p.2 * h1 + cos p.2 * h2 - a * h4
    · linear_combination sin (π / 2 * u) * (cos p.2 * h1 + sin p.2 * h2) +
        cos (π / 2 * u) * h3 - b * h5 - b * sin (π / 2 * u) ^ 2 * h4

/-- **A translate of the unit circle** of the plane is isotopic to it, but not relative to the
circle itself. -/
theorem isotopicRel_translate_iff (S : Set Unit) :
    IsotopicRel 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (2 * π) S
      (fun (_ : Unit) t ↦ ⟨(cos t, sin t), cos t, sin t⟩)
      (fun _ t ↦ ⟨(1 + cos t, sin t), cos t, sin t⟩) ↔ S = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun i hi ↦ ?_
    have h1 : (1 + cos 0, sin 0) = (cos 0, sin 0) := h.proj_eq hi 0
    simpa using congrArg Prod.fst h1
  · rintro rfl
    refine ⟨fun u _ t ↦ ⟨(u + cos t, sin t), cos t, sin t⟩,
      fun _ ↦ contMDiff_framedPoint_iff.2 ⟨by fun_prop, by fun_prop⟩, fun u ↦
      isFramedLinkOn_plane (d := fun _ t ↦ (-sin t, cos t)) (fun _ ↦ by fun_prop)
        (fun _ ↦ by fun_prop) (fun _ t ↦ by simp) (fun _ t ↦ by simp)
        (fun _ t ↦ ((hasDerivAt_cos t).const_add u).prodMk (hasDerivAt_sin t)) (fun p _ ↦ ?_)
        fun p _ q _ hpq ↦ ⟨rfl, ?_⟩, by simp,
      funext₂ fun _ t ↦ Bundle.TotalSpace.ext (by simp) HEq.rfl, rfl⟩
    · have := sin_sq_add_cos_sq p.2
      intro h
      dsimp only at h
      linarith
    · exact exists_int_of_cos_sin (add_left_cancel (congrArg Prod.fst hpq))
        (congrArg Prod.snd hpq)

/-- **A circle in the unit circle** of the plane cannot be moved outside while the unit circle is
kept. -/
theorem not_isotopicRel_outside :
    ¬ IsotopicRel 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (2 * π) {0}
      (fun (i : Fin 2) t ↦ ⟨(![1, 1 / 2] i * cos t, ![1, 1 / 2] i * sin t), cos t, sin t⟩)
      fun i t ↦ ⟨(![0, 3] i + ![1, 1 / 2] i * cos t, ![1, 1 / 2] i * sin t), cos t, sin t⟩ := by
  intro h
  obtain ⟨γ, hγ⟩ := joinedIn_compl h (i := 0) (j := 1) rfl (by simp) 0
  have hc : Continuous fun r ↦ (γ r).1 ^ 2 + (γ r).2 ^ 2 := by fun_prop
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 1)
    ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  obtain ⟨s, hs⟩ := (Complex.norm_eq_one_iff ⟨(γ r).1, (γ r).2⟩).1 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith)
  refine hγ r s (Prod.ext ?_ ?_)
  · simpa using congrArg Complex.re hs
  · simpa using congrArg Complex.im hs

/-- **The two radial framings** of the unit circle of the plane are not equivalent, and the framed
circles not even isotopic. -/
theorem not_isotopicRel_radial :
    ¬ IsotopicRel 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (2 * π) ∅
      (fun (_ : Unit) t ↦ ⟨(cos t, sin t), cos t, sin t⟩)
      fun _ t ↦ ⟨(cos t, sin t), -cos t, -sin t⟩ := by
  rintro ⟨G, hG, hl, -, h0, h1⟩
  let c : ℝ × ℝ → ℝ × ℝ := fun p ↦ (G p.1 () p.2).proj
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (G p.1 () p.2).2
  obtain ⟨hc, hv⟩ := (contMDiff_framedPoint_iff (c := c) (v := v)).1 (hG ())
  let d : ℝ → ℝ × ℝ := fun u ↦ fderiv ℝ c (u, 0) (0, 1)
  have hd (u : ℝ) : deriv (fun t ↦ c (u, t)) 0 = d u := by
    have h := ((hc.differentiable (by simp)).differentiableAt (x := (u, 0))).hasFDerivAt
    exact (h.comp_hasDerivAt (f := fun t : ℝ ↦ (u, t)) (0 : ℝ)
      ((hasDerivAt_const 0 u).prodMk (hasDerivAt_id' 0))).deriv
  have hdc : Continuous d := by
    have := hc.continuous_fderiv (by simp)
    fun_prop
  have hvc : Continuous v := hv.continuous
  have h2 (u : ℝ) : LinearIndependent ℝ ![d u, v (u, 0)] := by
    rw [← hd]
    exact ((isFramedAt_field_iff (c := fun t ↦ c (u, t)) (v := fun t ↦ v (u, t))).1
      ((hl u).2.1 ((), 0) trivial)).2.2
  have e {u : ℝ} (hu : ∀ t, c (u, t) = (cos t, sin t)) : d u = (0, 1) := by
    rw [← hd, funext hu, (HasDerivAt.prodMk (hasDerivAt_cos 0) (hasDerivAt_sin 0)).deriv]
    simp
  have hv' {x y : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} (h : x = y) : (x.2 : ℝ × ℝ) = y.2 := by
    rw [h]
  have e0 : v (0, 0) = (1, 0) := (hv' (congrFun (congrFun h0 ()) 0)).trans
    (Prod.ext cos_zero sin_zero)
  have e1 : v (1, 0) = (-1, 0) := (hv' (congrFun (congrFun h1 ()) 0)).trans
    (Prod.ext (congrArg Neg.neg cos_zero) (neg_eq_zero.2 sin_zero))
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
    (f := fun u ↦ (d u).1 * (v (u, 0)).2 - (d u).2 * (v (u, 0)).1) (by fun_prop)
    ⟨0, by simp [e (u := 0) fun t ↦ by simp [c, h0], e0]⟩
    ⟨1, by simp [e (u := 1) fun t ↦ by simp [c, h1], e1]⟩
  have h3 := LinearIndependent.pair_iff.1 (h2 u)
  have h4 := h3 (v (u, 0)).2 (-(d u).2) (Prod.ext (by simpa [mul_comm, sub_eq_add_neg] using hu)
    (by simp [mul_comm]))
  have h5 := h3 (v (u, 0)).1 (-(d u).1) (Prod.ext (by simp [mul_comm]) (by
    simp
    linarith))
  exact (h2 u).ne_zero 1 (Prod.ext h5.1 h4.1)

end Examples

end Published2.FramedCurveIsotopySanity
