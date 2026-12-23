/-
Piecewise-affine crosscuts of a square.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellBoundary
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Isotopy
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.TopManifold.Basic
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Disc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.EdgeArc
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Piecewise-affine crosscuts of a square

An embedded closed disc in the square whose rim runs in finitely many segments is a cell.  By the
Schoenflies theorem a piecewise-affine crosscut cuts the square into two such discs, so a
piecewise-affine bijection of the square fixing its boundary carries the straight crosscut to it.

## Main results

* `Canon.MarkedSphere.isPLCell_of_disc`: a disc with polygonal rim is a cell.
* `Canon.MarkedSphere.exists_straighten_crosscut`: crosscuts are straight up to a bijection.
-/

noncomputable section

open Set Topology Metric Geometry

namespace Canon.MarkedSphere

/-- The plane as the complex numbers. -/
def toComplex : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.piFinTwo ℝ fun _ : Fin 2 ↦ ℝ).trans Complex.equivRealProdCLM.symm

/-- The interior of the square. -/
theorem interior_plBall : interior (plBall 2) = ball (0 : Fin 2 → ℝ) 1 := by
  rw [plBall_eq_closedBall, interior_closedBall _ one_ne_zero]

/-- The frontier of the square. -/
theorem frontier_plBall : frontier (plBall 2) = plSphere 1 := by
  rw [plBall_eq_closedBall, frontier_closedBall _ one_ne_zero, plSphere_eq_sphere]

/-- A point inside is not on the boundary. -/
theorem notMem_plSphere_of_mem_interior {x : Fin 2 → ℝ} (hx : x ∈ interior (plBall 2)) :
    x ∉ plSphere 1 := fun h ↦ (frontier_plBall.ge h).2 hx

/-- The round disc and the square. -/
theorem exists_homeomorph_disc_square : ∃ h : ℂ ≃ₜ (Fin 2 → ℝ),
    h '' closedBall 0 1 = plBall 2 ∧ h '' sphere 0 1 = plSphere 1 := by
  set e := toComplex.toHomeomorph
  have hne : (interior (e '' plBall 2)).Nonempty := by
    rw [← e.image_interior, interior_plBall]
    exact (nonempty_ball.2 one_pos).image _
  obtain ⟨h₀, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (show Convex ℝ (e '' plBall 2) from
      (convex_plBall 2).linear_image (toComplex : (Fin 2 → ℝ) →ₗ[ℝ] ℂ)) hne
    ((isCompact_plBall 2).image e.continuous).isBounded
  have hc : closure (e '' plBall 2) = e '' plBall 2 :=
    ((isCompact_plBall 2).image e.continuous).isClosed.closure_eq
  refine ⟨h₀.symm.trans e.symm, ?_, ?_⟩
  · rw [← hcl, image_image, hc, image_image]
    simp
  · rw [← hfr, image_image, ← e.image_frontier, image_image, frontier_plBall]
    simp

/-- The square is a surface. -/
theorem isTopologicalManifold_plBall : TopManifold.IsTopologicalManifold 2 (plBall 2) := by
  obtain ⟨h, hh, -⟩ := exists_homeomorph_disc_square
  exact TopManifold.isTopologicalManifold_complexClosedBall.of_homeomorph
    ((h.image _).trans (Homeomorph.setCongr hh))

/-- **A disc with polygonal rim is a cell.** -/
theorem isPLCell_of_disc {H : (Fin 2 → ℝ) → Fin 2 → ℝ} (hc : ContinuousOn H (plBall 2))
    (hi : InjOn H (plBall 2)) (hmaps : MapsTo H (plBall 2) (plBall 2))
    {S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (hS : ∀ p ∈ S, p.1 ∈ plBall 2 ∧ p.2 ∈ plBall 2)
    (hrim : H '' plSphere 1 ⊆ ⋃ p ∈ S, segment ℝ p.1 p.2) :
    Ends.IsPLCell 1 (H '' plBall 2) (H '' plSphere 1) := by
  obtain ⟨Q, hQ, hQs⟩ := Ends.exists_complex_plBall 2
  obtain ⟨K, hK, hsub, hseg⟩ := NormalSurfaces.Conjugacy.exists_subdivision_edges hQ S
    fun p hp ↦ hQs.symm ▸ (convex_plBall 2).segment_subset (hS p hp).1 (hS p hp).2
  obtain ⟨h, hh, hhs⟩ := exists_homeomorph_disc_square
  have hKs : K.space = plBall 2 := hsub.space_eq.trans hQs
  have hmem : ∀ z : closedBall (0 : ℂ) 1, h z ∈ plBall 2 := fun z ↦ hh.le ⟨z, z.2, rfl⟩
  have hM : TopManifold.IsTopologicalManifold 2 K.space :=
    isTopologicalManifold_plBall.of_homeomorph (Homeomorph.setCongr hKs.symm)
  let δ : C(closedBall (0 : ℂ) 1, K.space) :=
    ⟨fun z ↦ ⟨H (h z), hKs.symm ▸ hmaps (hmem z)⟩,
      (hc.comp_continuous (h.continuous.comp continuous_subtype_val) hmem).subtype_mk _⟩
  have hδi : Function.Injective δ := fun z w e ↦
    Subtype.ext (h.injective (hi (hmem z) (hmem w) (congrArg Subtype.val e :)))
  have hδr : (fun z ↦ (δ z : Fin 2 → ℝ)) '' {z | ‖(z : ℂ)‖ = 1} = H '' plSphere 1 := by
    rw [← hhs, image_image]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  have hδd : (range fun z ↦ (δ z : Fin 2 → ℝ)) = H '' plBall 2 := by
    rw [← hh, image_image]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨j, hj, hjr⟩ := NormalSurfaces.Conjugacy.exists_bijOn_plBall_of_disc hM hK hδi <| by
    rw [hδr]
    exact hrim.trans (iUnion₂_subset fun p hp ↦ hseg p hp)
  exact ⟨j, hδd ▸ hj, hjr.trans hδr⟩

/-- A piecewise-affine arc in the square runs in finitely many segments of the square. -/
theorem exists_segments {f : (Fin 1 → ℝ) → Fin 2 → ℝ}
    (hf : IsPiecewiseAffineOn f (plBall 1)) (hmaps : MapsTo f (plBall 1) (plBall 2)) :
    ∃ S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)), (∀ p ∈ S, p.1 ∈ plBall 2 ∧ p.2 ∈ plBall 2) ∧
      f '' plBall 1 ⊆ ⋃ p ∈ S, segment ℝ p.1 p.2 := by
  classical
  obtain ⟨A, hA, hAf⟩ := hf.exists_finite_selection (isCompact_plBall 1)
  set T : ((Fin 1 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ) → Set (Fin 1 → ℝ) := fun g ↦ plBall 1 ∩ g ⁻¹' plBall 2
  have hTc : ∀ g, IsCompact (T g) := fun g ↦ (isCompact_plBall 1).inter_right
    ((isCompact_plBall 2).isClosed.preimage g.continuous)
  have hend : ∀ g : (Fin 1 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      p.1 ∈ plBall 2 ∧ p.2 ∈ plBall 2 ∧
      g '' T g ⊆ segment ℝ p.1 p.2 := fun g ↦ by
    by_cases hne : (T g).Nonempty
    · obtain ⟨a, ha, hamin⟩ := (hTc g).exists_isMinOn hne (continuous_apply 0).continuousOn
      obtain ⟨b, hb, hbmax⟩ := (hTc g).exists_isMaxOn hne (continuous_apply 0).continuousOn
      refine ⟨(g a, g b), ha.2, hb.2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h := image_segment ℝ (g : (Fin 1 → ℝ) →ᵃ[ℝ] Fin 2 → ℝ) a b
      refine h.le (mem_image_of_mem _ ?_)
      have hax : a 0 ≤ x 0 := hamin hx
      have hxb : x 0 ≤ b 0 := hbmax hx
      obtain ⟨s, t, hs, ht, hst, he⟩ :=
        (segment_eq_Icc (hax.trans hxb)).ge (show x 0 ∈ Icc (a 0) (b 0) from ⟨hax, hxb⟩)
      refine ⟨s, t, hs, ht, hst, funext fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0]
      simpa using he
    · refine ⟨(0, 0), (Ends.zero_mem_plBall_sdiff 1).1, (Ends.zero_mem_plBall_sdiff 1).1, ?_⟩
      simp [not_nonempty_iff_eq_empty.1 hne]
  choose p hp1 hp2 hp using hend
  refine ⟨hA.toFinset.image p, ?_, ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨g, -, rfl⟩
    exact ⟨hp1 g, hp2 g⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg, hgx⟩ := hAf x hx
    exact mem_biUnion (Finset.mem_image_of_mem p (hA.mem_toFinset.2 hg))
      (hp g ⟨x, ⟨hx, show g x ∈ plBall 2 from hgx ▸ hmaps hx⟩, hgx.symm⟩)

/-- The four sides of the square. -/
theorem exists_sides : ∃ S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
    (∀ p ∈ S, p.1 ∈ plBall 2 ∧ p.2 ∈ plBall 2) ∧ plSphere 1 ⊆ ⋃ p ∈ S, segment ℝ p.1 p.2 := by
  classical
  refine ⟨{(![-1, -1], ![1, -1]), (![-1, 1], ![1, 1]), (![-1, -1], ![-1, 1]),
    (![1, -1], ![1, 1])}, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl | rfl) <;> exact
      ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp⟩
  · rintro x ⟨hx, i, hi⟩
    obtain ⟨h0, h0'⟩ := abs_le.1 (hx 0)
    obtain ⟨h1, h1'⟩ := abs_le.1 (hx 1)
    simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop, exists_eq_or_imp,
      exists_eq_left, segment_eq_image', mem_image]
    fin_cases i <;> rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> simp at h
    · exact .inr (.inr (.inr ⟨(x 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        funext fun i ↦ by fin_cases i <;> simp [h]; ring⟩))
    · exact .inr (.inr (.inl ⟨(x 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        funext fun i ↦ by fin_cases i <;> simp [h]; ring⟩))
    · exact .inr (.inl ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩,
        funext fun i ↦ by fin_cases i <;> simp [h]; ring⟩)
    · exact .inl ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩,
        funext fun i ↦ by fin_cases i <;> simp [h]; ring⟩

/-- **Straightening a crosscut.**  An arc across the square between the middles of the bottom and
the top is the image of the straight one under a bijection fixing the boundary. -/
theorem exists_straighten_crosscut {β : Set (Fin 2 → ℝ)}
    (hβ : Ends.IsPLCell 0 β {![0, -1], ![0, 1]})
    (hβQ : β ⊆ interior (plBall 2) ∪ {![0, -1], ![0, 1]}) :
    ∃ g, IsPiecewiseAffineBijOn g (plBall 2) (plBall 2) ∧ EqOn g id (plSphere 1) ∧
      g '' segment ℝ ![0, -1] ![0, 1] = β := by
  classical
  set u : Fin 2 → ℝ := ![0, -1]
  set v : Fin 2 → ℝ := ![0, 1]
  set σ₀ := segment ℝ u v
  have huv : u ≠ v := fun h ↦ by
    have := congrFun h 1
    norm_num [u, v] at this
  have huS : u ∈ plSphere 1 := ⟨fun i ↦ by fin_cases i <;> simp [u], 1, by simp [u]⟩
  have hvS : v ∈ plSphere 1 := ⟨fun i ↦ by fin_cases i <;> simp [v], 1, by simp [v]⟩
  have hseg : ∀ x : Fin 2 → ℝ, x ∈ σ₀ ↔ x 0 = 0 ∧ |x 1| ≤ 1 := fun x ↦ by
    simp only [σ₀, segment_eq_image', mem_image, abs_le]
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      simp [u, v]
      constructor <;> linarith
    · rintro ⟨h, h0, h1⟩
      exact ⟨(x 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        funext fun i ↦ by fin_cases i <;> simp [u, v, h]; ring⟩
  have hσQ : σ₀ ⊆ interior (plBall 2) ∪ {u, v} := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := (hseg x).1 hx
    rcases h1.eq_or_lt with h | h
    · refine .inr ?_
      rcases eq_or_eq_neg_of_abs_eq h with h | h
      · exact .inr (funext fun i ↦ by fin_cases i <;> simp [v, h0, h])
      · exact .inl (funext fun i ↦ by fin_cases i <;> simp [u, h0, h])
    · rw [interior_plBall, mem_union, mem_ball_zero_iff]
      exact .inl ((pi_norm_lt_iff one_pos).2 fun i ↦ by fin_cases i <;> simp [h0, h])
  -- the homeomorphism
  obtain ⟨j, hj, hjv, hjR⟩ := GluingSpines.exists_arc_parametrisation hβ (b := v) (by simp)
  have hju : j (fun _ ↦ -1) = u := by
    have : u ∈ ({j (fun _ ↦ -1), v} : Set (Fin 2 → ℝ)) := hjR ▸ mem_insert u {v}
    rcases this with h | h
    · exact h.symm
    · exact absurd h huv
  set c := toComplex.toHomeomorph
  have hA : Convex ℝ (c '' plBall 2) :=
    (convex_plBall 2).linear_image (toComplex : (Fin 2 → ℝ) →ₗ[ℝ] ℂ)
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : Fin 1 ↦ 2 * t - 1) ∈ plBall 1 := fun t ht i ↦
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hL' : Jordan.IsArc (c '' β) (c u) (c v) := by
    refine ⟨fun t ↦ c (j fun _ ↦ 2 * t - 1), ?_, ?_, ?_, ?_, ?_⟩
    · exact c.continuous.comp_continuousOn
        (hj.isPiecewiseAffineOn.1.comp (by fun_prop) hI)
    · intro s hs t ht h
      have := congrFun (hj.bijOn.injOn (hI s hs) (hI t ht) (c.injective h)) 0
      linarith
    · rw [← image_image (g := fun x ↦ c x), ← hj.bijOn.image_eq]
      congr 1
      refine Subset.antisymm (image_subset_iff.2 fun t ht ↦ mem_image_of_mem _ (hI t ht)) ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨h0, h1⟩ := abs_le.1 (hy 0)
      exact ⟨(y 0 + 1) / 2, ⟨by linarith, by linarith⟩,
        congrArg j (funext fun i ↦ by rw [Subsingleton.elim i 0]; ring)⟩
    · rw [← hju]
      norm_num
    · rw [← hjv]
      norm_num
  have hL : Jordan.IsArc (c '' σ₀) (c u) (c v) := by
    refine ⟨fun t ↦ c (u + t • (v - u)), ?_, ?_, ?_, ?_, ?_⟩
    · exact (c.continuous.comp (by fun_prop)).continuousOn
    · intro s _ t _ h
      exact smul_left_injective ℝ (sub_ne_zero.2 huv.symm) (add_left_cancel (c.injective h))
    · rw [← image_image (g := fun x ↦ c x), ← segment_eq_image']
    · simp
    · simp
  have himg : ∀ s : Set (Fin 2 → ℝ), s ⊆ interior (plBall 2) ∪ {u, v} →
      c '' s ⊆ interior (c '' plBall 2) ∪ {c u, c v} := fun s hs ↦
    (image_mono hs).trans (by rw [image_union, c.image_interior, image_pair])
  have hfr : ∀ x ∈ plSphere 1, c x ∈ frontier (c '' plBall 2) := fun x hx ↦ by
    rw [← c.image_frontier, frontier_plBall]
    exact mem_image_of_mem _ hx
  obtain ⟨Φ, hΦout, hΦ⟩ := Jordan.exists_homeomorph_crosscut_of_convex hA
    ((isCompact_plBall 2).image c.continuous) hL hL' (hfr u huS) (hfr v hvS) (himg _ hσQ)
    (himg _ hβQ)
  set H : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := (c.trans Φ).trans c.symm
  have hHfix : ∀ x, x ∉ interior (plBall 2) → H x = x := fun x hx ↦ by
    simp only [H, Homeomorph.trans_apply]
    rw [hΦout, c.symm_apply_apply]
    rwa [← c.image_interior, c.injective.mem_set_image]
  have hHσ : H '' σ₀ = β := by
    rw [show ⇑H = c.symm ∘ Φ ∘ c from rfl, image_comp, image_comp, hΦ, image_image]
    simp
  have hHQ : MapsTo H (plBall 2) (plBall 2) := fun x hx ↦ by
    by_contra h
    have h' : H (H x) = H x := hHfix _ fun hi ↦ h (interior_subset hi)
    exact h (by rwa [H.injective h'])
  have hHS : ∀ x ∈ plSphere 1, H x = x := fun x hx ↦
    hHfix x fun h ↦ notMem_plSphere_of_mem_interior h hx
  obtain ⟨Sβ, hSβ, hβseg⟩ := exists_segments hj.isPiecewiseAffineOn
    fun x hx ↦ (hβQ (hj.bijOn.mapsTo hx)).elim (fun h ↦ interior_subset h) (by
      rintro (h | h)
      · exact h.symm ▸ plSphere_subset_plBall 1 huS
      · exact h.symm ▸ plSphere_subset_plBall 1 hvS)
  obtain ⟨S₄, hS₄, h₄⟩ := exists_sides
  -- the map of the straight crosscut
  obtain ⟨s, hs⟩ := GluingSpines.exists_arc_parametrisation
    (GluingSpines.isPLCell_segment huv) (b := v) (by simp)
  have hsu : s (fun _ ↦ -1) = u := by
    have : u ∈ ({s (fun _ ↦ -1), v} : Set (Fin 2 → ℝ)) := hs.2.2 ▸ mem_insert u {v}
    rcases this with h | h
    · exact h.symm
    · exact absurd h huv
  obtain ⟨s', hs', hsinv⟩ := (IsConvexUnion.of_convex (convex_plBall 1)
    (isCompact_plBall 1)).exists_inverse hs.1
  set σ := j ∘ s'
  have hσ : IsPiecewiseAffineBijOn σ σ₀ β := hj.comp hs'
  have h1 : ∀ a : ℝ, |a| ≤ 1 → (fun _ ↦ a : Fin 1 → ℝ) ∈ plBall 1 := fun a ha _ ↦ ha
  have hσu : σ u = u := by
    show j (s' u) = u
    rw [← hsu, hsinv.1 (h1 _ (by norm_num)), hju, hsu]
  have hσv : σ v = v := by
    show j (s' v) = v
    rw [← hs.2.1, hsinv.1 (h1 _ (by norm_num)), hjv, hs.2.1]
  have half : ∀ ε : ℝ, |ε| = 1 → ∃ g, IsPiecewiseAffineBijOn g {x ∈ plBall 2 | 0 ≤ ε * x 0}
      (H '' {x ∈ plBall 2 | 0 ≤ ε * x 0}) ∧ EqOn g id {x ∈ plSphere 1 | 0 ≤ ε * x 0} ∧
      EqOn g σ σ₀ := by
    intro ε hε
    have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    set Qε := {x ∈ plBall 2 | 0 ≤ ε * x 0}
    set O := {x ∈ plSphere 1 | 0 ≤ ε * x 0}
    let a : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ := (ContinuousLinearMap.pi
      ![(ε / 2) • ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ ![ε / 2, 0]
    have ha : ∀ x, a x = ![ε * ((x 0 + 1) / 2), x 1] := fun x ↦
      funext fun i ↦ by fin_cases i <;> simp [a]; ring
    have hab : BijOn a (plBall 2) Qε := by
      refine ⟨fun x hx ↦ ?_, fun x _ y _ h ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨h0, h1'⟩ := abs_le.1 (hx 0)
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [ha]
          fin_cases i
          · simp [abs_mul, hε]
            rw [abs_le]
            constructor <;> linarith
          · exact hx 1
        · rw [ha]
          simp only [Matrix.cons_val_zero, ← mul_assoc, hε2, one_mul]
          linarith
      · rw [ha, ha] at h
        have e0 := congrFun h 0
        have e1 := congrFun h 1
        simp at e0 e1
        rcases e0 with e0 | e0
        · funext i
          fin_cases i
          · simp; linarith
          · exact e1
        · simp [e0] at hε
      · have h' : ε * y 0 ≤ 1 := (le_abs_self _).trans (by rw [abs_mul, hε, one_mul]; exact hy.1 0)
        refine ⟨![2 * (ε * y 0) - 1, y 1], fun i ↦ ?_, ?_⟩
        · fin_cases i
          · exact abs_le.2 ⟨by simp; linarith [hy.2], by simp; linarith⟩
          · exact hy.1 1
        · rw [ha]
          funext i
          fin_cases i
          · simp; linear_combination (y 0) * hε2
          · simp
    have hrim : a '' plSphere 1 = O ∪ σ₀ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hQ1, hQ2⟩ := hab.mapsTo (plSphere_subset_plBall 1 hx)
        obtain ⟨i, hi⟩ := hx.2
        fin_cases i
        · rcases eq_or_eq_neg_of_abs_eq hi with h | h
          · exact .inl ⟨⟨hQ1, 0, by rw [ha]; simp at h; simp [h, hε]⟩, hQ2⟩
          · refine .inr ((hseg _).2 ⟨?_, hQ1 1⟩)
            simp at h
            rw [ha]
            simp [h]
        · exact .inl ⟨⟨hQ1, 1, by rw [ha]; simpa using hi⟩, hQ2⟩
      · intro x hx
        have hxQ : x ∈ Qε := hx.elim (fun h ↦ ⟨plSphere_subset_plBall 1 h.1, h.2⟩) fun h ↦
          ⟨(hσQ h).elim (fun h ↦ interior_subset h) (by
            rintro (rfl | rfl)
            exacts [plSphere_subset_plBall 1 huS, plSphere_subset_plBall 1 hvS]),
            by rw [((hseg x).1 h).1, mul_zero]⟩
        obtain ⟨y, hy, rfl⟩ := hab.surjOn hxQ
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        rcases hx with ⟨⟨-, i, hi⟩, -⟩ | h
        · rw [ha] at hi
          fin_cases i
          · refine ⟨0, ?_⟩
            simp [abs_mul, hε] at hi
            obtain ⟨e0, e1⟩ := abs_le.1 (hy 0)
            rw [abs_of_nonneg (by linarith)] at hi
            rw [show y 0 = 1 by linarith, abs_one]
          · exact ⟨1, by simpa using hi⟩
        · have := ((hseg _).1 h).1
          rw [ha] at this
          simp at this
          rcases this with h' | h'
          · simp [h'] at hε
          · exact ⟨0, by rw [show y 0 = -1 by linarith, abs_neg, abs_one]⟩
    have hQcell : Ends.IsPLCell 1 Qε (O ∪ σ₀) :=
      ⟨a, .of_affine a hab, hrim⟩
    have hDcell : Ends.IsPLCell 1 (H '' Qε) (H '' (O ∪ σ₀)) := by
      have hd : Ends.IsPLCell 1 ((H ∘ a) '' plBall 2) ((H ∘ a) '' plSphere 1) := by
        refine isPLCell_of_disc (S := Sβ ∪ S₄) (H.continuous.comp a.continuous).continuousOn
          (H.injective.injOn.comp hab.injOn (mapsTo_univ _ _))
          (fun x hx ↦ hHQ (hab.mapsTo hx).1)
          (fun p hp ↦ (Finset.mem_union.1 hp).elim (hSβ p) (hS₄ p)) ?_
        rw [image_comp, hrim, image_union, hHσ]
        refine union_subset ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          rw [hHS x hx.1]
          obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (h₄ hx.1)
          exact mem_biUnion (Finset.mem_union_right Sβ hp) hxp
        · intro x hx
          rw [← hj.bijOn.image_eq] at hx
          obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hβseg hx)
          exact mem_biUnion (Finset.mem_union_left S₄ hp) hxp
      rwa [image_comp, image_comp, hrim, hab.image_eq] at hd
    have hOc : IsClosed O := by
      refine IsClosed.inter ((isCompact_plSphere 1).isClosed) ?_
      exact isClosed_le continuous_const (continuous_const.mul (continuous_apply 0))
    have hHO : H '' O = O := by
      rw [EqOn.image_eq (f₂ := id) fun x hx ↦ hHS x hx.1, image_id]
    have hOσ : ∀ x ∈ O ∩ σ₀, σ x = x := fun x hx ↦ by
      rcases hσQ hx.2 with h | rfl | rfl
      · exact absurd hx.1.1 (notMem_plSphere_of_mem_interior h)
      · exact hσu
      · exact hσv
    have hOu : ∀ x, x = u ∨ x = v → x ∈ O ∩ σ₀ := by
      rintro x (rfl | rfl)
      · exact ⟨⟨huS, by simp [u]⟩, left_mem_segment ℝ u v⟩
      · exact ⟨⟨hvS, by simp [v]⟩, right_mem_segment ℝ u v⟩
    obtain ⟨φ, hφ, hφO, hφσ⟩ := IsPiecewiseAffineBijOn.exists_union hOc
      (GluingSpines.isPLCell_segment huv).isCompact.isClosed
      (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id O)) hσ
      (fun x hx ↦ (hOσ x hx).symm) fun y hy ↦ by
        rcases hβQ hy.2 with h | h
        · exact absurd hy.1.1 (notMem_plSphere_of_mem_interior h)
        · exact ⟨y, hOu y h, rfl⟩
    have hmid : a 0 ∈ Qε ∧ a 0 ∉ O ∪ σ₀ := by
      obtain ⟨h0, h0'⟩ := Ends.zero_mem_plBall_sdiff 1
      exact ⟨hab.mapsTo h0, fun h ↦ h0' (by
        obtain ⟨y, hy, he⟩ := hrim.ge h
        exact hab.injOn (plSphere_subset_plBall 1 hy) h0 he ▸ hy)⟩
    obtain ⟨g, hg, hgφ, -⟩ := hQcell.exists_extend hDcell
      (φ := φ) (by rwa [image_union, hHσ, hHO]) hmid.1 hmid.2 (mem_image_of_mem H hmid.1)
      (fun h ↦ hmid.2 (H.injective.mem_set_image.1 h))
    exact ⟨g, hg, fun x hx ↦ (hgφ (.inl hx)).trans (hφO hx),
      fun x hx ↦ (hgφ (.inr hx)).trans (hφσ hx)⟩
  obtain ⟨gp, hgp, hgpO, hgpσ⟩ := half 1 (by simp)
  obtain ⟨gm, hgm, hgmO, hgmσ⟩ := half (-1) (by simp)
  have hclosed : ∀ ε : ℝ, IsClosed {x ∈ plBall 2 | 0 ≤ ε * x 0} := fun ε ↦
    (isCompact_plBall 2).isClosed.inter
      (isClosed_le continuous_const (continuous_const.mul (continuous_apply 0)))
  have hmeet : ∀ x ∈ {x ∈ plBall 2 | 0 ≤ (1 : ℝ) * x 0} ∩ {x ∈ plBall 2 | 0 ≤ (-1 : ℝ) * x 0},
      x ∈ σ₀ := fun x hx ↦ (hseg x).2 ⟨by linarith [hx.1.2, hx.2.2], hx.1.1 1⟩
  obtain ⟨g, hg, hgp', hgm'⟩ := IsPiecewiseAffineBijOn.exists_union (hclosed 1) (hclosed (-1))
    hgp hgm (fun x hx ↦ (hgpσ (hmeet x hx)).trans (hgmσ (hmeet x hx)).symm) fun y hy ↦ by
      rw [← image_inter H.injective] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨z, hz, hzx⟩ := hσ.bijOn.surjOn (hHσ.le (mem_image_of_mem H (hmeet x hx)))
      have hzQ : z ∈ plBall 2 := (hσQ hz).elim (fun h ↦ interior_subset h) (by
        rintro (rfl | rfl)
        exacts [plSphere_subset_plBall 1 huS, plSphere_subset_plBall 1 hvS])
      have hz0 := ((hseg z).1 hz).1
      exact ⟨z, ⟨⟨hzQ, by rw [hz0, mul_zero]⟩, ⟨hzQ, by rw [hz0, mul_zero]⟩⟩,
        (hgpσ hz).trans hzx⟩
  have hcov : {x ∈ plBall 2 | 0 ≤ (1 : ℝ) * x 0} ∪ {x ∈ plBall 2 | 0 ≤ (-1 : ℝ) * x 0} =
      plBall 2 :=
    Subset.antisymm (union_subset (sep_subset _ _) (sep_subset _ _)) fun x hx ↦
      (le_total 0 (x 0)).imp (fun h ↦ ⟨hx, by linarith⟩) fun h ↦ ⟨hx, by linarith⟩
  have himgQ : H '' plBall 2 = plBall 2 := by
    refine Subset.antisymm hHQ.image_subset fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := H.surjective y
    by_contra h
    refine h (mem_image_of_mem H ?_)
    by_contra hx
    rw [hHfix x fun hi ↦ hx (interior_subset hi)] at hy
    exact hx hy
  rw [hcov, ← image_union, hcov, himgQ] at hg
  refine ⟨g, hg, fun x hx ↦ ?_, ?_⟩
  · rcases le_total 0 (x 0) with h | h
    · exact (hgp' ⟨plSphere_subset_plBall 1 hx, by linarith⟩).trans (hgpO ⟨hx, by linarith⟩)
    · exact (hgm' ⟨plSphere_subset_plBall 1 hx, by linarith⟩).trans (hgmO ⟨hx, by linarith⟩)
  · rw [EqOn.image_eq (f₂ := σ) fun x hx ↦ ?_, hσ.bijOn.image_eq]
    have hzQ : x ∈ plBall 2 := (hσQ hx).elim (fun h ↦ interior_subset h) (by
      rintro (rfl | rfl)
      exacts [plSphere_subset_plBall 1 huS, plSphere_subset_plBall 1 hvS])
    exact (hgp' ⟨hzQ, by rw [((hseg x).1 hx).1, mul_zero]⟩).trans (hgpσ hx)

end Canon.MarkedSphere
