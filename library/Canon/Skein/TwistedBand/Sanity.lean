/-
Tests for families of annuli and Möbius bands.
-/
import Canon.Lemmas.Skein.TwistBands
import Canon.Skein.TwistedBand
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for families of annuli and Möbius bands

* Examples in `ℝ³`: the flat round annulus, the cylinder and a Möbius band around the unit
  circle, the latter not being an annulus.
* Things that are not families of bands: a constant map, the same band taken twice, an annulus
  run through twice.
* General properties: the cores are closed curves of period `2π`, every band closes up after
  `4π`, different bands are disjoint, the union of the bands is compact and closed, and each
  band is embedded.
* The link with `Skein.IsBandFamily`: up to the scale of the first coordinate, a family of
  annuli in that sense is a family of bands all of which are annuli.
-/

namespace Skein

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Examples -/

/-- The bands `Skein.twistBand θ` around the unit circle of `ℝ³` are families of one band, when
the twisting angle `θ` is smooth and grows by `0` or by `π` along the circle. -/
theorem isTwistedBandFamily_twistBand {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hper : (∀ s, θ (s + 2 * Real.pi) = θ s) ∨ ∀ s, θ (s + 2 * Real.pi) = θ s + Real.pi) :
    IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twistBand θ) := by
  refine ⟨fun _ => (contDiff_twistBand hθ).contMDiff, fun _ => ?_,
    fun _ s u hu => injective_mfderiv_twistBand hθ s hu, ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · rcases hper with h | h
    · refine Or.inl fun s u => ?_
      simp only [twistBand, h s, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · refine Or.inr fun s u => ?_
      have e1 : u / 2 * -Real.cos (θ s) = -u / 2 * Real.cos (θ s) := by ring
      have e2 : u / 2 * -Real.sin (θ s) = -u / 2 * Real.sin (θ s) := by ring
      simp only [twistBand, h s, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_pi,
        Real.sin_add_pi, e1, e2]
  · intro x hx y hy hxy
    have h := injOn_twistBand θ hx hy hxy
    exact Prod.ext (Subsingleton.elim _ _) h

/-- The flat round annulus between the circles of radius `1 / 2` and `3 / 2` in the plane
`z = 0` of `ℝ³` is a family of one band. -/
theorem isTwistedBandFamily_annulus :
    IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      (!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1, 0] :
        EuclideanSpace ℝ (Fin 3))) := by
  have h : (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      (!₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1, 0] :
        EuclideanSpace ℝ (Fin 3))) = fun _ => twistBand fun _ => 0 := by
    funext _ x
    simp [twistBand]
  rw [h]
  exact isTwistedBandFamily_twistBand contDiff_const (Or.inl fun _ => rfl)

/-- The cylinder of height `1` over the unit circle of the plane `z = 0` of `ℝ³` is a family of
one band. -/
theorem isTwistedBandFamily_cylinder :
    IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      (!₂[Real.cos x.1, Real.sin x.1, x.2 / 2] : EuclideanSpace ℝ (Fin 3))) := by
  have h : (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      (!₂[Real.cos x.1, Real.sin x.1, x.2 / 2] : EuclideanSpace ℝ (Fin 3))) =
      fun _ => twistBand fun _ => Real.pi / 2 := by
    funext _ x
    simp [twistBand]
  rw [h]
  exact isTwistedBandFamily_twistBand contDiff_const (Or.inl fun _ => rfl)

/-- The Möbius band around the unit circle of `ℝ³`, whose segment over the point of parameter
`s` makes the angle `s / 2` with the plane of the circle, is a family of one band. -/
theorem isTwistedBandFamily_mobius :
    IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      (!₂[(1 + x.2 / 2 * Real.cos (x.1 / 2)) * Real.cos x.1,
        (1 + x.2 / 2 * Real.cos (x.1 / 2)) * Real.sin x.1, x.2 / 2 * Real.sin (x.1 / 2)] :
        EuclideanSpace ℝ (Fin 3))) := by
  refine isTwistedBandFamily_twistBand (θ := fun s => s / 2) (contDiff_id.div_const 2)
    (Or.inr fun s => ?_)
  ring

/-- A family may have bands of both kinds: the flat annulus around the unit circle and, at height
`2` above it, the Möbius band of the previous test form a family of two bands. -/
theorem isTwistedBandFamily_annulus_mobius :
    IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ![twistBand fun _ => 0,
      fun x => twistBand (fun s => s / 2) x + !₂[0, 0, 2]] := by
  have hθ : ContDiff ℝ ∞ fun s : ℝ => s / 2 := contDiff_id.div_const 2
  obtain ⟨hsm₀, hper₀, hinj₀, -, -⟩ :=
    isTwistedBandFamily_twistBand (θ := fun _ => 0) contDiff_const (Or.inl fun _ => rfl)
  obtain ⟨-, hper₁, -, -, -⟩ :=
    isTwistedBandFamily_twistBand hθ (Or.inr fun s => by ring)
  refine ⟨Fin.forall_fin_two.2 ⟨hsm₀ 0, ?_⟩, Fin.forall_fin_two.2 ⟨hper₀ 0, ?_⟩,
    Fin.forall_fin_two.2 ⟨hinj₀ 0, fun s u hu => ?_⟩, ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact ((contDiff_twistBand hθ).add contDiff_const).contMDiff
  · exact (hper₁ 0).imp (fun h s u => congrArg (· + !₂[0, 0, 2]) (h s u))
      fun h s u => congrArg (· + !₂[0, 0, 2]) (h s u)
  · have h := injective_mfderiv_twistBand hθ s hu
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x => twistBand (fun r => r / 2) x + !₂[0, 0, 2]) (s, u))
    rw [mfderiv_eq_fderiv] at h ⊢
    rw [fderiv_add_const]
    exact h
  -- the heights of the annulus are `0`, those of the Möbius band lie in `[3 / 2, 5 / 2]`
  · have key : ∀ (s t : ℝ), ∀ u : ℝ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
        twistBand (fun _ => 0) (s, u) ≠ twistBand (fun r => r / 2) (t, v) + !₂[0, 0, 2] := by
      intro s t u v hv h
      have h2 := congrFun (congrArg WithLp.ofLp h) 2
      simp [twistBand] at h2
      nlinarith [Real.sin_le_one (t / 2), Real.neg_one_le_sin (t / 2), hv.1, hv.2]
    rintro ⟨i, s, u⟩ hx ⟨j, t, v⟩ hy h
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩ <;>
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨j, rfl⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    · have e := injOn_twistBand _ (x₁ := (s, u)) hx (x₂ := (t, v)) hy h
      rw [e]
    · exact (key s t u v hy.2 h).elim
    · exact (key t s v u hx.2 h.symm).elim
    · have e := injOn_twistBand _ (x₁ := (s, u)) hx (x₂ := (t, v)) hy (add_right_cancel h)
      rw [e]

/-- Going once around the Möbius band of the previous test exchanges its two edges, so this band
is not an annulus: the points of parameters `(2π, 1)` and `(0, 1)` are different. -/
theorem mobius_two_pi_ne :
    (!₂[(1 + 1 / 2 * Real.cos (2 * Real.pi / 2)) * Real.cos (2 * Real.pi),
      (1 + 1 / 2 * Real.cos (2 * Real.pi / 2)) * Real.sin (2 * Real.pi),
      1 / 2 * Real.sin (2 * Real.pi / 2)] : EuclideanSpace ℝ (Fin 3)) ≠
    !₂[(1 + 1 / 2 * Real.cos (0 / 2)) * Real.cos 0, (1 + 1 / 2 * Real.cos (0 / 2)) * Real.sin 0,
      1 / 2 * Real.sin (0 / 2)] := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have e : 2 * Real.pi / 2 = Real.pi := by ring
  simp only [e] at h0
  norm_num at h0

/-! ### Non-examples -/

/-- A constant map is not a band: its differential vanishes. -/
theorem not_isTwistedBandFamily_const (x : M) :
    ¬ IsTwistedBandFamily I (fun (_ : Fin 1) (_ : ℝ × ℝ) => x) := by
  rintro ⟨-, -, h, -⟩
  have h1 := h 0 0 0 (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun _ : ℝ × ℝ => x) (0, 0) = 0 := mfderiv_const
  rw [h2] at h1
  have h3 : ((1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) :=
    @h1 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) rfl
  exact one_ne_zero (congrArg Prod.fst h3)

/-- The bands of a family are pairwise disjoint: a family cannot contain the same band twice. -/
theorem not_isTwistedBandFamily_twice (b : ℝ × ℝ → M) :
    ¬ IsTwistedBandFamily I (fun _ : Fin 2 => b) := by
  rintro ⟨-, -, -, h, -⟩
  have hpi := Real.pi_pos
  have h1 := @h ((0 : Fin 2), (0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, by positivity⟩, by simp⟩
    ((1 : Fin 2), (0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, by positivity⟩, by simp⟩ rfl
  simp at h1

/-- A band closes up after one turn and not before: the flat annulus run through at double speed
is not a family of one band. -/
theorem not_isTwistedBandFamily_double_speed :
    ¬ IsTwistedBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun (_ : Fin 1) (x : ℝ × ℝ) =>
      (!₂[(1 + x.2 / 2) * Real.cos (2 * x.1), (1 + x.2 / 2) * Real.sin (2 * x.1), 0] :
        EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨-, -, -, h, -⟩
  have hpi := Real.pi_pos
  have h1 := @h ((0 : Fin 1), (0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, by positivity⟩, by simp⟩
    ((0 : Fin 1), Real.pi, (0 : ℝ)) ⟨⟨hpi.le, by linarith⟩, by simp⟩ (by simp)
  have h2 : (0 : ℝ) = Real.pi := congrArg (fun x : Fin 1 × ℝ × ℝ => x.2.1) h1
  linarith

/-! ### General properties -/

/-- The core of each band of a family is a closed curve of period `2π`. -/
theorem IsTwistedBandFamily.core_periodic {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) (i : Fin n) :
    Function.Periodic (fun s => b i (s, 0)) (2 * Real.pi) := by
  intro s
  rcases hb.2.1 i with h | h
  · exact h s 0
  · simpa using h s 0

/-- Every band of a family, annulus or Möbius band, closes up after two turns. -/
theorem IsTwistedBandFamily.apply_add_four_pi {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) (i : Fin n) (s u : ℝ) :
    b i (s + 4 * Real.pi, u) = b i (s, u) := by
  have e : s + 4 * Real.pi = s + 2 * Real.pi + 2 * Real.pi := by ring
  rw [e]
  rcases hb.2.1 i with h | h
  · rw [h, h]
  · rw [h, h, neg_neg]

/-- Each point of a band is the image of a point of the part `[0, 2π) × [-1, 1]` of the
strip. -/
theorem IsTwistedBandFamily.exists_mem_Ico {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) (i : Fin n) (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ s' ∈ Set.Ico 0 (2 * Real.pi), ∃ u' ∈ Set.Icc (-1 : ℝ) 1, b i (s', u') = b i (s, u) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have key : ∀ k : ℕ, ∀ t : ℝ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∃ v' ∈ Set.Icc (-1 : ℝ) 1, b i (t, v') = b i (t + k * (2 * Real.pi), v) := by
    intro k
    induction k with
    | zero =>
      intro t v hv
      exact ⟨v, hv, by simp⟩
    | succ k ih =>
      intro t v hv
      have e : t + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = t + k * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [e]
      rcases hb.2.1 i with h | h
      · rw [h]
        exact ih t v hv
      · rw [h]
        exact ih t (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  -- write `s = s₀ + k (2π)` with `s₀ ∈ [0, 2π)`, and treat the two signs of `k`
  have hs := toIcoMod_add_toIcoDiv_zsmul hpi 0 s
  have hmem := toIcoMod_mem_Ico hpi 0 s
  rw [zero_add] at hmem
  set s₀ := toIcoMod hpi 0 s with hs₀
  set k := toIcoDiv hpi 0 s with hk
  have hs' : s = s₀ + (k : ℝ) * (2 * Real.pi) := by
    rw [← hs, zsmul_eq_mul]
  rcases Int.eq_nat_or_neg k with ⟨m, hm | hm⟩
  · obtain ⟨v', hv', h⟩ := key m s₀ u hu
    refine ⟨s₀, hmem, v', hv', ?_⟩
    rw [h, hs', hm]
    norm_cast
  · -- `s₀ = s + m (2π)`
    have e : s₀ = s + (m : ℝ) * (2 * Real.pi) := by
      rw [hs', hm]
      push_cast
      ring
    -- move from `s₀` back to `s`: the point `(s₀, v)` is the point `(s, v')`
    have key2 : ∀ m : ℕ, ∀ t : ℝ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
        ∃ v' ∈ Set.Icc (-1 : ℝ) 1, b i (t + m * (2 * Real.pi), v') = b i (t, v) := by
      intro m
      induction m with
      | zero =>
        intro t v hv
        exact ⟨v, hv, by simp⟩
      | succ m ih =>
        intro t v hv
        have e : t + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            t + m * (2 * Real.pi) + 2 * Real.pi := by
          push_cast
          ring
        rcases hb.2.1 i with h | h
        · obtain ⟨v', hv', h'⟩ := ih t v hv
          exact ⟨v', hv', by rw [e, h, h']⟩
        · obtain ⟨v', hv', h'⟩ := ih t v hv
          exact ⟨-v', ⟨by linarith [hv'.2], by linarith [hv'.1]⟩, by rw [e, h, neg_neg, h']⟩
    obtain ⟨v', hv', h⟩ := key2 m s u hu
    exact ⟨s₀, hmem, v', hv', by rw [e, h]⟩

/-- Different bands of a family are disjoint: two points of the strips with the same image lie
in the same strip. -/
theorem IsTwistedBandFamily.eq_of_apply_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) {i j : Fin n} {s t u v : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) (h : b i (s, u) = b j (t, v)) : i = j := by
  obtain ⟨s', hs', u', hu', h1⟩ := hb.exists_mem_Ico i s hu
  obtain ⟨t', ht', v', hv', h2⟩ := hb.exists_mem_Ico j t hv
  have h3 := @hb.2.2.2.1 (i, s', u') ⟨hs', hu'⟩ (j, t', v') ⟨ht', hv'⟩
    (h1.trans (h.trans h2.symm))
  exact congrArg Prod.fst h3

/-- The union of a family of bands is a compact subset of the manifold. -/
theorem IsTwistedBandFamily.isCompact_bandSet {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) : IsCompact (bandSet b) := by
  have h : bandSet b = ⋃ i, b i '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [bandSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      obtain ⟨s', hs', u', hu', h1⟩ := hb.exists_mem_Ico i s (abs_le.1 ht)
      exact ⟨i, s', u', ⟨⟨hs'.1, hs'.2.le⟩, hu'⟩, h1⟩
    · rintro ⟨i, s, t, ⟨-, ht⟩, rfl⟩
      exact ⟨i, s, t, abs_le.2 ht, rfl⟩
  rw [h]
  exact isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hb.1 i).continuous

/-- The union of a family of bands is a closed subset of the manifold. -/
theorem IsTwistedBandFamily.isClosed_bandSet {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) : IsClosed (bandSet b) :=
  hb.isCompact_bandSet.isClosed

/-- The bands of a family are embedded: on every rectangle `[0, a] × [-1, 1]` of the strip with
`a < 2π` the map `b i` is a closed embedding. -/
theorem IsTwistedBandFamily.isClosedEmbedding_restrict {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) (i : Fin n) {a : ℝ} (ha : a < 2 * Real.pi) :
    Topology.IsClosedEmbedding
      ((Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-1 : ℝ) 1).domRestrict (b i)) := by
  have : CompactSpace (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  refine Continuous.isClosedEmbedding ((hb.1 i).continuous.comp continuous_subtype_val) ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have h := @hb.2.2.2.1 (i, x) ⟨⟨hx.1.1, hx.1.2.trans_lt ha⟩, hx.2⟩ (i, y)
    ⟨⟨hy.1.1, hy.1.2.trans_lt ha⟩, hy.2⟩ hxy
  exact Subtype.ext (congrArg Prod.snd h)

/-! ### Families of annuli -/

omit [T2Space M] [IsManifold I ∞ M] in
/-- Rescaling the first variable of a map of the plane does not affect the injectivity of its
differential. -/
theorem injective_mfderiv_scale_iff {f : ℝ × ℝ → M} {c : ℝ} (hc : c ≠ 0) {s u : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (c * s, u)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun x : ℝ × ℝ => f (c * x.1, x.2)) (s, u)) ↔
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (c * s, u)) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ x : ℝ × ℝ, L x = (c * x.1, x.2) := fun x => rfl
  have hLd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L (s, u) := L.mdifferentiableAt
  have hcomp : (fun x : ℝ × ℝ => f (c * x.1, x.2)) = f ∘ L := rfl
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (L (s, u)) := hf
  have h1 := mfderiv_comp (s, u) hf' hLd
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L (s, u) = L := L.mfderiv_eq
  have hLbij : Function.Bijective L := by
    constructor
    · intro x y hxy
      rw [hL, hL] at hxy
      have h3 := (Prod.mk.inj hxy).1
      have h4 := (Prod.mk.inj hxy).2
      exact Prod.ext (mul_left_cancel₀ hc h3) h4
    · intro y
      exact ⟨(c⁻¹ * y.1, y.2), by rw [hL]; exact Prod.ext (by simp [hc]) rfl⟩
  have key : ∀ v : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun x : ℝ × ℝ => f (c * x.1, x.2)) (s, u) v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I f (c * s, u) (L v) := by
    intro v
    rw [hcomp, h1, h2]
    rfl
  constructor
  · intro h x y hxy
    obtain ⟨x', rfl⟩ := hLbij.2 x
    obtain ⟨y', rfl⟩ := hLbij.2 y
    rw [← key x', ← key y'] at hxy
    rw [h hxy]
  · intro h x y hxy
    rw [key x, key y] at hxy
    exact hLbij.1 (h hxy)


/-- The link with `Skein.IsBandFamily`, whose bands have period `1`: after the change of scale
`s ↦ s / 2π` of the first coordinate, a family of annuli in that sense is the same as a family of
bands in the present sense all of which are annuli. -/
theorem isBandFamily_iff_isTwistedBandFamily {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    IsBandFamily I b ↔
      IsTwistedBandFamily I (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) ∧
        ∀ i s u, b i (s + 1, u) = b i (s, u) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero hpi.ne'
  have hscale : ∀ (i : Fin n), (fun x : ℝ × ℝ => b i (x.1 / (2 * Real.pi), x.2)) =
      fun x : ℝ × ℝ => b i ((2 * Real.pi)⁻¹ * x.1, x.2) := by
    intro i
    funext x
    rw [div_eq_inv_mul]
  have hcancel : ∀ s : ℝ, (2 * Real.pi)⁻¹ * (2 * Real.pi * s) = s := fun s => by
    field_simp
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨fun i => ?_, fun i => Or.inl fun s u => ?_, fun i s u hu => ?_, ?_,
      fun i s u hu => h5 i _ u (abs_le.2 hu)⟩, h2⟩
    · exact (h1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop))
    · have e : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by
        field_simp
      show b i ((s + 2 * Real.pi) / (2 * Real.pi), u) = b i (s / (2 * Real.pi), u)
      rw [e, h2]
    · beta_reduce
      rw [hscale i]
      refine (injective_mfderiv_scale_iff hc ((h1 i).mdifferentiableAt (by simp))).2 ?_
      exact h3 i _ u (abs_le.2 hu)
    · rintro ⟨i, s, u⟩ ⟨hs, hu⟩ ⟨j, s', u'⟩ ⟨hs', hu'⟩ h
      obtain ⟨hij, huu, k, hk⟩ := h4 i j _ u _ u' (abs_le.2 hu) (abs_le.2 hu') h
      have hs1 : s / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hs.2
      have hs0 : 0 ≤ s / (2 * Real.pi) := div_nonneg hs.1 hpi.le
      have hs1' : s' / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hs'.2
      have hs0' : 0 ≤ s' / (2 * Real.pi) := div_nonneg hs'.1 hpi.le
      have hk0 : k = 0 := by
        have h6 : (k : ℝ) < 1 := by linarith
        have h7 : (-1 : ℝ) < k := by linarith
        have h8 : k < 1 := by exact_mod_cast h6
        have h9 : -1 < k := by exact_mod_cast h7
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      have hss : s = s' := by
        have := congrArg (fun x => x * (2 * Real.pi)) hk
        simp only [div_mul_cancel₀ _ hpi.ne'] at this
        exact this.symm
      rw [hij, huu, hss]
  · rintro ⟨⟨h1, -, h3, h4, h5⟩, h2⟩
    have hb : ∀ i, b i = fun x : ℝ × ℝ =>
        (fun y : ℝ × ℝ => b i (y.1 / (2 * Real.pi), y.2)) (2 * Real.pi * x.1, x.2) := by
      intro i
      funext x
      show b i x = b i (2 * Real.pi * x.1 / (2 * Real.pi), x.2)
      rw [mul_div_cancel_left₀ _ hpi.ne']
    have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := by
      intro i
      rw [hb i]
      exact (h1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop))
    have hint : ∀ (k : ℤ) i s u, b i (s + k, u) = b i (s, u) := by
      intro k i s u
      have hp : Function.Periodic (fun s => b i (s, u)) 1 := fun s => h2 i s u
      have := (hp.zsmul k) s
      simpa using this
    refine ⟨hsm, h2, fun i s u hu => ?_, fun i j s u s' u' hu hu' h => ?_,
      fun i s u hu => ?_⟩
    · have h6 := h3 i (2 * Real.pi * s) u (abs_le.1 hu)
      beta_reduce at h6
      rw [hscale i] at h6
      have h7 := (injective_mfderiv_scale_iff hc (s := 2 * Real.pi * s) (u := u)
        (by rw [hcancel]; exact (hsm i).mdifferentiableAt (by simp))).1 h6
      rwa [hcancel] at h7
    · have hu2 := abs_le.1 hu
      have hu2' := abs_le.1 hu'
      have e1 : b i (Int.fract s, u) = b i (s, u) := by
        have := hint ⌊s⌋ i (Int.fract s) u
        rw [Int.fract_add_floor] at this
        exact this.symm
      have e2 : b j (Int.fract s', u') = b j (s', u') := by
        have := hint ⌊s'⌋ j (Int.fract s') u'
        rw [Int.fract_add_floor] at this
        exact this.symm
      have h6 := @h4 (i, 2 * Real.pi * Int.fract s, u)
        ⟨⟨mul_nonneg hpi.le (Int.fract_nonneg s),
          by nlinarith [Int.fract_lt_one s]⟩, hu2⟩
        (j, 2 * Real.pi * Int.fract s', u')
        ⟨⟨mul_nonneg hpi.le (Int.fract_nonneg s'),
          by nlinarith [Int.fract_lt_one s']⟩, hu2'⟩
        (by
          show b i (2 * Real.pi * Int.fract s / (2 * Real.pi), u) =
            b j (2 * Real.pi * Int.fract s' / (2 * Real.pi), u')
          rw [mul_div_cancel_left₀ _ hpi.ne', mul_div_cancel_left₀ _ hpi.ne', e1, e2, h])
      have h7 : i = j := congrArg Prod.fst h6
      have h8 : 2 * Real.pi * Int.fract s = 2 * Real.pi * Int.fract s' :=
        congrArg (fun x : Fin n × ℝ × ℝ => x.2.1) h6
      have h9 : u = u' := congrArg (fun x : Fin n × ℝ × ℝ => x.2.2) h6
      have h10 : Int.fract s = Int.fract s' := mul_left_cancel₀ hpi.ne' h8
      refine ⟨h7, h9, ⌊s'⌋ - ⌊s⌋, ?_⟩
      have a1 := Int.fract_add_floor s
      have a2 := Int.fract_add_floor s'
      push_cast
      linarith
    · have h6 := h5 i (2 * Real.pi * s) u (abs_le.1 hu)
      have e : (2 * Real.pi * s) / (2 * Real.pi) = s := mul_div_cancel_left₀ _ hpi.ne'
      simpa only [e] using h6

end Skein
