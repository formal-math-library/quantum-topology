/-
Tests for the slices of link cobordisms and for the isotopy pieces of their movies.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Links3.Knot.CollarSlice
import Canon.Published3.LinkCobordism.Slice

/-!
# Tests for slices

* The ends of a link cobordism are its slices at the times `0` and `1`, every slice of the
  cylinder over a link is that link, and the slices of the trace of a moving link are its stages.
* The slice at a given time is unique, with its direction: the reversed link is no slice of the
  cylinder over a knot.
* The cap, the birth of a circle, has no slice at the time `1 / 2`, where the circle is a point.
-/

namespace Published3.LinkCobordism.Sanity

open scoped Manifold ContDiff Topology
open Knot Filter

noncomputable section

variable {n₀ n₁ n m : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : LinkCobordism L₀ L₁} {t : ℝ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Where a link cobordism is a collar over a link, that link is its slice. -/
theorem isSliceAt_of_isCollarOn {I : Set ℝ} (h : IsCollarOn S.carrier S.coframe I L)
    (hI : IsOpen I) (ht : t ∈ I) : IsSliceAt S t L :=
  ⟨(h t ht).1, fun i s => h.exists_isPositiveChart hI ht i s⟩

/-- The first end of a link cobordism is its slice at the time `0`. -/
theorem isSliceAt_zero (S : LinkCobordism L₀ L₁) : IsSliceAt S 0 L₀ := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  exact isSliceAt_of_isCollarOn (I := Set.Iio ε) h isOpen_Iio hε

/-- The last end of a link cobordism is its slice at the time `1`. -/
theorem isSliceAt_one (S : LinkCobordism L₀ L₁) : IsSliceAt S 1 L₁ := by
  obtain ⟨ε, hε, h⟩ := S.top'
  exact isSliceAt_of_isCollarOn (I := Set.Ioi (1 - ε)) h isOpen_Ioi (by simp [hε])

/-- Every slice of the cylinder over a link is that link. -/
theorem isSliceAt_cylinder (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (t : ℝ) : IsSliceAt (LinkCobordism.cylinder L) t L :=
  isSliceAt_of_isCollarOn (LinkCobordism.cylinder_isCollarOn L) isOpen_univ (Set.mem_univ t)

/-- The slice is unique as a set of points. -/
theorem carrier_eq_of_isSliceAt (h : IsSliceAt S t L) (h' : IsSliceAt S t L') :
    L.carrier = L'.carrier :=
  Set.ext fun x => (h.1 x).symm.trans (h'.1 x)

/-- The slice is unique with its direction: where two links that are slices at the same time pass
through one point, their velocities there have the same direction. -/
theorem exists_deriv_eq_smul_of_isSliceAt (h : IsSliceAt S t L) (h' : IsSliceAt S t L')
    {i : Fin n} {j : Fin m} {s s' : ℝ} (hs : L i s = L' j s') :
    ∃ c > 0, deriv (L' j) s' = (c : ℝ) • deriv (L i) s := by
  obtain ⟨V, φ, hφ, q, hq, hqp, hx, hy⟩ := h.2 i s
  obtain ⟨V', φ', hφ', q', hq', hqp', hx', hy'⟩ := h'.2 j s'
  have hqq : φ' q' = φ q := by rw [hqp', hqp, hs]
  have hmem : ∀ᶠ x in 𝓝 q', φ' x ∈ S.carrier := by
    filter_upwards [hφ'.isOpen.mem_nhds hq'] with x hx
    exact hφ'.mapsTo hx
  obtain ⟨⟨a, b⟩, h1⟩ :=
    hφ.fderiv_mem_range_of_eventually_mem (hφ'.differentiableAt hq') hmem hq hqq (1, 0)
  obtain ⟨⟨c, d⟩, h2⟩ :=
    hφ.fderiv_mem_range_of_eventually_mem (hφ'.differentiableAt hq') hmem hq hqq (0, 1)
  have hw := hφ.wedge_pos hq
  have hw' := hφ'.wedge_pos hq'
  set A := fderiv ℝ φ q
  have hA : ∀ u v : ℝ, A (u, v) = u • A (1, 0) + v • A (0, 1) := fun u v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  replace h1 : fderiv ℝ φ' q' (1, 0) = a • A (1, 0) + b • A (0, 1) := by rw [← hA]; exact h1.symm
  replace h2 : fderiv ℝ φ' q' (0, 1) = c • A (1, 0) + d • A (0, 1) := by rw [← hA]; exact h2.symm
  have hb : b = 0 := by
    have := congrArg Prod.snd (hx'.symm.trans h1)
    simp only [hx, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hy.ne'
  have hd : 0 < d := by
    rw [h2, hx] at hy'
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at hy'
    exact (mul_pos_iff_of_pos_right hy).1 hy'
  rw [hqq, h1, h2, hb] at hw'
  have ha : 0 < a := by
    have e : wedge (S.coframe (φ q)) (a • A (1, 0) + (0 : ℝ) • A (0, 1))
        (c • A (1, 0) + d • A (0, 1)) =
        a * d * wedge (S.coframe (φ q)) (A (1, 0)) (A (0, 1)) := by
      simp only [wedge, map_add, map_smul, smul_eq_mul]
      ring
    rw [e] at hw'
    exact (mul_pos_iff_of_pos_right hd).1 ((mul_pos_iff_of_pos_right hw).1 hw')
  refine ⟨a, ha, ?_⟩
  have := congrArg Prod.fst (hx'.symm.trans h1)
  simpa [hx, hb] using this

/-- The reversed link has the same points and is no slice of the cylinder over a link, unless the
link is empty. -/
theorem not_isSliceAt_cylinder_reverse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (t : ℝ) :
    ¬ IsSliceAt (LinkCobordism.cylinder L) t L.reverse := by
  intro h
  obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_smul_of_isSliceAt (isSliceAt_cylinder L t) h (i := 0)
    (j := 0) (s := 0) (s' := 0) (by rw [Link.reverse_apply, neg_zero])
  have hrev : deriv (L.reverse 0) 0 = -deriv (L 0) 0 := by
    have h1 : (L.reverse 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s => L 0 (-s) :=
      funext fun s => Link.reverse_apply L 0 s
    rw [h1, deriv_comp_neg, neg_zero]
  rw [hrev, neg_eq_iff_add_eq_zero] at hcs
  have h2 : (1 + c) • deriv (L 0) 0 = 0 := by
    rw [add_smul, one_smul]
    exact hcs
  exact L.deriv_ne_zero 0 0 ((smul_eq_zero.1 h2).resolve_left (by positivity))

/-- The cap is the birth of a circle: at the time `1 / 2` its level is a single point, and no link
is its slice. -/
theorem not_isSliceAt_capCobordism : ¬ IsSliceAt capCobordism (1 / 2) L := fun h =>
  Link.not_forall_mem_carrier_iff_eq 0 fun x => (h.1 x).symm.trans (mem_capCobordism_half_iff x)

/-- The slices of the track of an isotopy are the stages of the isotopy. -/
theorem isSliceAt_of_isTrackOf {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {f : K.Isotopy K'} (h : S.IsTrackOf f) (t : ℝ) : IsSliceAt S t (f.toFun t) := by
  have hf : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)
  refine ⟨h.2 t, fun i s => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := isPositiveChart_traceMap f.toFun hf i s
  have hS : S.carrier = {p | p.1 ∈ (f.toFun p.2).carrier} := Set.ext fun p => h.2 p.2 p.1
  obtain ⟨⟨e, he⟩, hlev⟩ := h
  obtain ⟨ε, hε, h0⟩ := f.start'
  refine ⟨_, _, ⟨h1, h2, h3, hS ▸ h4, fun q _ =>
    LinkCobordism.wedge_coframe_traceMap_pos_of_relabelled S hf hlev
      (fun t ht i => ⟨e i, fun s => by rw [h0 t (by linarith), he]⟩) i q⟩, (s, t),
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Set.mem_univ _⟩, rfl,
    Link.fderiv_traceMap_fst f.toFun (hf i) (s, t), ?_⟩
  rw [Link.fderiv_traceMap_snd f.toFun (hf i) (s, t)]
  exact one_pos

/-- Between any two times the track of an isotopy is a piece of that isotopy. -/
theorem isIsotopyPiece_of_isTrackOf
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {f : K.Isotopy K'}
    (h : S.IsTrackOf f) {a b : ℝ} (hab : a ≤ b) : IsIsotopyPiece S a b f.toFun := by
  refine ⟨hab, fun i => Continuous.continuousOn ?_, fun t _ => isSliceAt_of_isTrackOf h t⟩
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 :=
    Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)
  have hd : ∀ p : ℝ × ℝ, deriv (f.toFun p.1 i) p.2 =
      (fderiv ℝ (fun q : ℝ × ℝ => (f.toFun q.2 i q.1, q.2)) (p.2, p.1) (1, 0)).1 := fun p => by
    rw [Link.fderiv_traceMap_fst f.toFun hf]
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (f.toFun q.2 i q.1, q.2) :=
    (hf.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  refine hf.continuous.prodMk ?_
  simp only [hd]
  exact continuous_fst.comp (((hg.continuous_fderiv (by simp)).comp
    (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const)

/-- Between any two times the cylinder over a link is a piece of the isotopy at rest. -/
theorem isIsotopyPiece_cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {a b : ℝ}
    (hab : a ≤ b) : IsIsotopyPiece (LinkCobordism.cylinder L) a b fun _ => L :=
  ⟨hab, fun i => (((L.contDiff i).continuous.prodMk
    ((L.contDiff i).continuous_deriv (by simp))).comp continuous_snd).continuousOn,
    fun t _ => isSliceAt_cylinder L t⟩

/-- An isotopy piece follows the components: through slices of the cylinder over a link, none
passes from one component of the link to another. -/
theorem exists_range_of_isIsotopyPiece_cylinder {a b : ℝ}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPiece (LinkCobordism.cylinder K) a b Φ) (i : Fin n) :
    ∃ j, ∀ t ∈ Set.Icc a b, ∀ s, Φ t i s ∈ Set.range (K j) := by
  obtain ⟨hab, hc, hs⟩ := h
  have hc' : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 i p.2) (Set.Icc a b ×ˢ Set.univ) :=
    continuous_fst.comp_continuousOn (hc i)
  have hne : (Set.Icc a b ×ˢ (Set.univ : Set ℝ)).Nonempty := ⟨(a, 0), ⟨le_rfl, hab⟩, trivial⟩
  obtain ⟨j, hj⟩ := K.exists_subset_range_of_subset_carrier
    ((isPreconnected_Icc.prod isPreconnected_univ).image _ hc') (hne.image _) (by
      rintro _ ⟨p, hp, rfl⟩
      exact ((hs p.1 hp.1).1 _).2 (Link.apply_mem_carrier _ i p.2))
  exact ⟨j, fun t ht s => hj ⟨(t, s), ⟨ht, trivial⟩, rfl⟩⟩

/-- A circle that is born and dies is no isotopy of the empty link: the slices at both ends are
empty, but not those between them. -/
theorem not_isIsotopyPiece_sphere
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ¬ IsIsotopyPiece (capCobordism.stack cupCobordism) 0 1 Φ := by
  rintro ⟨-, -, hs⟩
  refine Link.not_forall_mem_carrier_iff_eq (L := Φ (1 / 4)) 0 fun x => ?_
  rw [← (hs (1 / 4) ⟨by norm_num, by norm_num⟩).1 x, ← mem_capCobordism_half_iff x]
  change (_ ∧ _ ∨ _ ∧ _) ↔ _
  norm_num

end

end Published3.LinkCobordism.Sanity
