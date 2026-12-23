/-
Tests for handle slides of oriented framed links.
-/
import Canon.Kirby.HandleSlide.Sanity
import Canon.Knot.IntFramed.Sanity
import Canon.Published2.KirbyMoves.OrientedHandleSlide

/-!
# Tests for handle slides of oriented framed links

* A handle slide of the library is an oriented handle slide once the new component has one of its
  two orientations, and an oriented handle slide is a handle slide followed by an isotopy.
* The linking numbers: with the sign `t = 1` for handle addition and `t = -1` for handle
  subtraction, the row of `L_i` in the linking matrix becomes itself plus `t` times the row of
  `L_j`.
* Example: one circle of the Hopf link slides over the other one.  The same link with the new
  component reversed does not arise.
* The move does not change when components are reversed before and after it, nor when one of the
  two links is moved by an isotopy.
-/

namespace Published2.KirbyMoves.OrientedSanity

open scoped Manifold ContDiff
open Metric Knot.IntFramedLink.Sanity

variable {k m n : ℕ} {e : Fin m ≃ Fin n} {i j : Fin m}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A component does not slide over itself. -/
theorem ne_of_isOrientedHandleSlide (h : IsOrientedHandleSlide e i j L L') : i ≠ j := by
  obtain ⟨N, hN, -⟩ := h
  exact hN.ne

/-- An oriented handle slide is a handle slide followed by an isotopy. -/
theorem exists_isHandleSlide (h : IsOrientedHandleSlide e i j L L') :
    ∃ N : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      Kirby.IsHandleSlide L N ∧ N.IsotopicB L' := by
  obtain ⟨N, hN, -, hiso, hf⟩ := h
  exact ⟨N, hN.isHandleSlide, isotopic_of_isotopic hiso hf⟩

/-- The new component may be reversed in a handle slide without orientations. -/
private theorem isHandleSlideAt_reverse (h : Kirby.IsHandleSlideAt e i j L L') (δ : Fin n → Bool)
    (hi : δ (e i) = true) (hk : ∀ k, k ≠ i → δ (e k) = false) :
    Kirby.IsHandleSlideAt e i j L ⟨L'.toLink.reorient δ, L'.framing⟩ := by
  obtain ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hleft, hright, hf⟩ := h
  have hnew : (L'.toLink.reorient δ).component (e i) = (L'.toLink.component (e i)).reverse :=
    Knot.Link.component_reorient_of_eq_true _ hi
  have key (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (hK : L.toLink.reorient (fun k => !ε k) = K) (T' : Knot.Tube K)
      (hT' : (T'.corePair j).sphereLinkingNumber 0 1 = L.framing j)
      (htube' : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∉ T' j '' (Set.univ ×ˢ ball (0 : ℂ) 1))
      (hsum' : Kirby.IsBandSum b (K.component i) (T'.parallel j)
        ((L'.toLink.reorient δ).component (e i)))
      (hleft' : Kirby.Codirected ((L'.toLink.reorient δ).component (e i)) (K.component i))
      (hright' : Kirby.Codirected ((L'.toLink.reorient δ).component (e i)) (T'.parallel j))
      (hf' : L'.framing (e i) = L.framing i + L.framing j + 2 * K.sphereLinkingNumber i j) :
      Kirby.IsHandleSlideAt e i j L ⟨L'.toLink.reorient δ, L'.framing⟩ := by
    subst hK
    refine ⟨hij, fun k hki => ⟨?_, (hkeep k hki).2⟩, _, T', b, hT', hmiss, htube', hsum', hleft',
      hright', hf'⟩
    funext t
    change L'.toLink (e k) (Knot.Link.flip (δ (e k)) t) = L.toLink k t
    rw [hk k hki, (hkeep k hki).1]
    rfl
  refine key (L.toLink.reorient ε).reverse ?_ T.rev ?_ (fun p hp => ?_) ?_ ?_ ?_ ?_
  · rw [← L.toLink.reorient_reorient_not_xor (fun _ => false) ε, Knot.Link.reorient_reorient]
    simp
  · rw [Knot.Tube.corePair_rev, Knot.Link.sphereLinkingNumber_reverse]
    exact hT
  · rw [Knot.Tube.rev_image_ball]
    exact htube p hp
  · refine hsum.of_carrier_eq ?_ ?_ ?_
    · rw [Knot.Link.component_reverse, Knot.Link.carrier_reverse]
    · rw [Knot.Tube.parallel_rev, Knot.Link.carrier_reverse]
    · rw [hnew, Knot.Link.carrier_reverse]
  · rw [hnew, Knot.Link.component_reverse]
    exact hleft.reverse
  · rw [hnew, Knot.Tube.parallel_rev]
    exact hright.reverse
  · rw [Knot.Link.sphereLinkingNumber_reverse]
    exact hf

/-- **Every handle slide is an oriented one** for one of the two orientations of the new
component. -/
theorem exists_isOrientedHandleSlide (h : Kirby.IsHandleSlideAt e i j L L') :
    ∃ δ : Fin n → Bool, (∀ k, k ≠ i → δ (e k) = false) ∧
      IsOrientedHandleSlide e i j L ⟨L'.toLink.reorient δ, L'.framing⟩ := by
  obtain ⟨-, -, ε, T, b, -, -, -, -, hleft, -, -⟩ := id h
  cases hε : ε i
  · refine ⟨fun _ => false, fun _ _ => rfl, L', h, ?_, Knot.Link.IsotopicB.of_eq rfl, rfl⟩
    rwa [Knot.Link.component_reorient_of_eq_false _ hε] at hleft
  · have hi : decide (e i = e i) = true := decide_eq_true rfl
    refine ⟨fun k => decide (k = e i), fun k hk => decide_eq_false fun h => hk (e.injective h),
      _, isHandleSlideAt_reverse h _ hi
        fun k hk => decide_eq_false fun h => hk (e.injective h), ?_, Knot.Link.IsotopicB.refl _, rfl⟩
    rw [Knot.Link.component_reorient_of_eq_true _ hε] at hleft
    have h' := hleft.reverse
    rw [Knot.Link.reverse_reverse] at h'
    rwa [Knot.Link.component_reorient_of_eq_true _ hi]

/-- A knot that meets another one does not run both in its direction and against it. -/
private theorem not_codirected_of_codirected_reverse
    {K K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ K.carrier) (hx₁ : x ∈ K₁.reverse.carrier)
    (h : Kirby.Codirected K K₁.reverse) : ¬ Kirby.Codirected K K₁ := by
  intro h'
  rw [Kirby.carrier_knot] at hx hx₁
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hx₁
  obtain ⟨c, hc, he⟩ := h s t (hs.trans ht.symm)
  obtain ⟨c', hc', he'⟩ := h' s (-t) (hs.trans ht.symm)
  rw [Kirby.mfderiv_reverse_apply, he'] at he
  have key (v : EuclideanSpace ℝ (Fin 3)) (hv : c' • v = c • (-1 : ℝ) • v) : v = 0 := by
    have h0 : (c' + c) • v = 0 := by rw [add_smul, hv, smul_smul, ← add_smul]; simp
    exact (smul_eq_zero.1 h0).resolve_left (by positivity)
  exact Kirby.mfderiv_apply_one_ne_zero K₁ 0 (-t) (key _ he)

/-- **The linking matrix of an oriented handle slide.**  With `t = 1` for handle addition and
`t = -1` for handle subtraction, the new component has the framing `n_i + n_j + 2 t lk(L_i, L_j)`,
and its linking numbers are those of `L_i` plus `t` times those of the push-off of `L_j`. -/
theorem exists_sign_of_isOrientedHandleSlide (h : IsOrientedHandleSlide e i j L L') :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      L'.framing (e i) =
        L.framing i + L.framing j + 2 * (t * L.toLink.sphereLinkingNumber i j) ∧
      L'.toLink.sphereLinkingNumber (e i) (e j) =
        L.toLink.sphereLinkingNumber i j + t * L.framing j ∧
      ∀ k, k ≠ i → k ≠ j → L'.toLink.sphereLinkingNumber (e i) (e k) =
        L.toLink.sphereLinkingNumber i k + t * L.toLink.sphereLinkingNumber j k := by
  obtain ⟨N, ⟨hij, hkeep, ε, T, b, hfr, hbk, -, hsum, hc₁, hc₂, hfr'⟩, hdir, hiso, hf⟩ := h
  have hε : ε i = false := by
    by_contra hne
    rw [Knot.Link.component_reorient_of_eq_true _ (Bool.eq_true_of_not_eq_false hne)] at hc₁ hsum
    exact not_codirected_of_codirected_reverse hsum.corner_left_mem hsum.1.corner_left_mem hc₁ hdir
  obtain ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩ := hsum
  have hlk (k : Fin m) (hk : k ≠ i) := Kirby.sphereLinkingNumber_slide_of_codirected e
    (fun k hk => (hkeep k hk).1) ε T hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hk
  refine ⟨bif ε j then -1 else 1, by cases ε j <;> simp, ?_, ?_, fun k hki hkj => ?_⟩
  · rw [← hf, hfr', Knot.Link.sphereLinkingNumber_reorient, hε]
    simp
  · rw [← hiso.sphereLinkingNumber_eq, hlk j hij.symm, if_pos rfl, hfr,
      Knot.Link.sphereLinkingNumber_reorient, hε]
    cases ε j <;> simp [add_comm]
  · rw [← hiso.sphereLinkingNumber_eq, hlk k hki, if_neg hkj,
      Knot.Link.sphereLinkingNumber_reorient, Knot.Link.sphereLinkingNumber_reorient, hε]
    cases ε j <;> cases ε k <;> simp [add_comm]

/-- Sliding the second circle of the Hopf link with framings `k` and `a` over the first one. -/
theorem isOrientedHandleSlide_hopf (a k : ℤ) :
    IsOrientedHandleSlide (Equiv.refl (Fin 2)) 1 0 ⟨Kirby.complexHopf, ![k, a]⟩
      ⟨Kirby.hopfSlide k, ![k, a + k + 2]⟩ :=
  ⟨_, Kirby.isHandleSlideAt_hopfSlide a k, Kirby.hopfSlide_codirected_left k,
    Knot.Link.IsotopicB.refl _, rfl⟩

/-- The same slide beside a third circle, which keeps its place in the link. -/
theorem isOrientedHandleSlide_tripleHopf (a c k : ℤ) :
    IsOrientedHandleSlide (Equiv.refl (Fin 3)) 1 0 ⟨Kirby.tripleHopf, ![k, a, c]⟩
      ⟨Kirby.tripleSlide k, ![k, a + k + 2, c]⟩ :=
  ⟨_, Kirby.isHandleSlideAt_tripleSlide a c k, Kirby.tripleSlide_codirected_left k,
    Knot.Link.IsotopicB.refl _, rfl⟩

/-- The orientation of the new component matters: with the new circle reversed, the result of the
slide over a circle with framing `0` is not the result of such a slide. -/
theorem not_isOrientedHandleSlide_hopf (a b : ℤ) :
    ¬ IsOrientedHandleSlide (Equiv.refl (Fin 2)) 1 0 ⟨Kirby.complexHopf, ![0, a]⟩
      ⟨(Kirby.hopfSlide 0).reorient ![false, true], ![0, b]⟩ := by
  intro h
  obtain ⟨t, -, -, h1, -⟩ := exists_sign_of_isOrientedHandleSlide h
  obtain ⟨t', -, -, h2, -⟩ := exists_sign_of_isOrientedHandleSlide (isOrientedHandleSlide_hopf a 0)
  simp only [Equiv.refl_apply, Knot.Link.sphereLinkingNumber_reorient,
    Kirby.sphereLinkingNumber_complexHopf'] at h1 h2
  simp [h2] at h1

/-! ### Moving the links by an isotopy -/

/-- The result of an oriented handle slide may be moved by an isotopy. -/
theorem isOrientedHandleSlide_of_isotopic_right
    {L'' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsOrientedHandleSlide e i j L L') (h' : L'.toLink.IsotopicB L''.toLink)
    (hf : L'.framing = L''.framing) : IsOrientedHandleSlide e i j L L'' := by
  obtain ⟨N, hN, hdir, hiso, hfr⟩ := h
  exact ⟨N, hN, hdir, hiso.trans h', hfr.trans hf⟩

private theorem isBandSum_mapDiffeo {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : Kirby.IsBandSum b K₁ K₂ K) :
    Kirby.IsBandSum (Φ ∘ b) (K₁.mapDiffeo Φ) (K₂.mapDiffeo Φ) (K.mapDiffeo Φ) := by
  obtain ⟨⟨hb, hinj, hd, hb₁, hb₂⟩, hdis, hsub, h₁, h₂, hav⟩ := h
  refine ⟨⟨Φ.contMDiff.comp hb, fun x hx y hy hxy => hinj hx hy (Φ.injective hxy),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) p)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) (b p)).injective.comp (hd p hp)
  · rw [Knot.Link.carrier_mapDiffeo, ← hb₁ p hp]
    exact Φ.injective.mem_set_image
  · rw [Knot.Link.carrier_mapDiffeo, ← hb₂ p hp]
    exact Φ.injective.mem_set_image
  all_goals
    have hi : Function.Injective (⇑Φ) := Φ.injective
    simp only [Knot.Link.carrier_mapDiffeo, Set.image_comp, ← Set.image_union,
      ← Set.image_sdiff hi, Set.image_subset_image_iff hi, Set.disjoint_image_iff hi]
    assumption

private theorem codirected_mapDiffeo
    {K K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : Kirby.Codirected K K₁) :
    Kirby.Codirected (K.mapDiffeo Φ) (K₁.mapDiffeo Φ) := by
  intro s t hst
  obtain ⟨c, hc, he⟩ := h s t (Φ.injective hst)
  refine ⟨c, hc, ?_⟩
  have key (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (J.mapDiffeo Φ 0) u (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) Φ (J 0 u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (J 0) u (1 : ℝ)) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Φ ∘ J 0) u (1 : ℝ) = _
    rw [mfderiv_comp u (Φ.mdifferentiable (by simp) _) ((J.contMDiff 0).mdifferentiable (by simp) u)]
    rfl
  have hlin (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hxy : x = y)
      (v : EuclideanSpace ℝ (Fin 3)) :
      (mfderiv (𝓡 3) (𝓡 3) Φ x (c • v) : EuclideanSpace ℝ (Fin 3)) =
        c • (mfderiv (𝓡 3) (𝓡 3) Φ y v : EuclideanSpace ℝ (Fin 3)) := by
    subst hxy
    exact map_smul _ c v
  rw [key, key, he]
  exact hlin _ _ (Φ.injective hst) _

/-- The link on which an oriented handle slide is performed may be moved by an isotopy. -/
theorem isOrientedHandleSlide_of_isotopic_left
    {L₁ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h' : L₁.toLink.IsotopicB L.toLink) (hf : L₁.framing = L.framing)
    (h : IsOrientedHandleSlide e i j L L') : IsOrientedHandleSlide e i j L₁ L' := by
  obtain ⟨N, ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hc₁, hc₂, hfr⟩, hdir, hiso, hN⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h'.symm.exists_diffeomorph_family_sphere
  obtain ⟨K₁, f₁⟩ := L₁
  obtain rfl : f₁ = L.framing := hf
  obtain rfl : L.toLink.mapDiffeo (ψ 1) = K₁ := Knot.Link.ext hψ1
  have hmap {l : ℕ} (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
      (J.mapDiffeo (ψ 1)).IsotopicB J := by
    have h0 : J.mapDiffeo (ψ 0) = J := Knot.Link.ext fun i t => by
      rw [Knot.Link.mapDiffeo_apply, hψ0]
      rfl
    have := Knot.Link.isotopic_of_isSmoothFamily (F := fun s => J.mapDiffeo (ψ s))
      (fun i => hψ.comp (contMDiff_fst.prodMk ((J.contMDiff i).comp contMDiff_snd))) 1 0
    rwa [h0] at this
  refine ⟨⟨N.toLink.mapDiffeo (ψ 1), N.framing⟩, ⟨hij, fun k hk => ⟨?_, (hkeep k hk).2⟩, ε,
    T.mapDiffeo (ψ 1), ψ 1 ∘ b, ?_, ?_, ?_, isBandSum_mapDiffeo (ψ 1) hsum,
    codirected_mapDiffeo (ψ 1) hc₁, codirected_mapDiffeo (ψ 1) hc₂, ?_⟩,
    codirected_mapDiffeo (ψ 1) hdir, (hmap N.toLink).trans hiso, hN⟩
  · funext t
    exact congrArg (ψ 1) (congrFun (hkeep k hk).1 t)
  · exact ((hmap (T.corePair j)).sphereLinkingNumber_eq 0 1).trans hT
  · rintro p hp k hk ⟨t, ht⟩
    exact hmiss p hp k hk ⟨t, (ψ 1).injective ht⟩
  · rintro p hp ⟨q, hq, hqp⟩
    exact htube p hp ⟨q, hq, (ψ 1).injective hqp⟩
  · exact hfr.trans (by rw [← (hmap (L.toLink.reorient ε)).sphereLinkingNumber_eq]; rfl)

end Published2.KirbyMoves.OrientedSanity
