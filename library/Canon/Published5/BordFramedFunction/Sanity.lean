import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Published5.ArcFraming
import Canon.Lemmas.Published5.CupIndex
import Canon.Lemmas.Published5.CutHeight
import Canon.Lemmas.Published5.FoldFamily
import Canon.Lemmas.Published5.HeightFunction
import Canon.Lemmas.Published5.IntervalFunction
import Canon.Published5.BordFramedFunction

/-!
# Tests for framed functions on bordisms
-/

namespace Published5.BordFramedFunctionSanity

open Set Filter Topology Manifold
open scoped Manifold ContDiff
open HigherBord HigherTangle

noncomputable section

section Bordism

variable {r m d l : ℕ} {k : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k l} {s : ExtSimplex l}

/-! ### The ends and the sides of a bordism -/

section Ends

variable (F : BordFramedFunction σ s)

/-- The slices at the ends of a bordism are the fibres of a framed function over the levels of these
ends. -/
theorem preimage_singleton {t : ℝ}
    (ht : t = lowerEnd σ s (Fin.last d) ∨ t = upperEnd σ s (Fin.last d)) :
    F.toFun ⁻¹' {t} = {b | height b.1 = t} := by
  ext b
  have h := F.lt_iff_lt b t ht
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, le_antisymm_iff, ← not_lt, h.1, h.2]

/-- A framed function takes the bordism between its ends, and nothing else, to the interval between
their levels. -/
theorem preimage_Icc :
    F.toFun ⁻¹' Icc (lowerEnd σ s (Fin.last d)) (upperEnd σ s (Fin.last d)) =
      {b | height b.1 ∈ Icc (lowerEnd σ s (Fin.last d)) (upperEnd σ s (Fin.last d))} := by
  ext b
  simp only [mem_preimage, mem_ofPred_eq, mem_Icc, ← not_lt, (F.lt_iff_lt b _ (.inl rfl)).1,
    (F.lt_iff_lt b _ (.inr rfl)).2]

variable {i : Fin (d + 1)} {b : fibre σ.M s}
  (hb : b.1 (Sum.inr i) ≤ lowerEnd σ s i ∨ upperEnd σ s i ≤ b.1 (Sum.inr i))

include hb

/-- On the boundary of a bordism and in its collars a framed function has no critical points, in any
local coordinates. -/
theorem isRegularPoint_of_end {v : ℕ → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem F.toFun b v φ G) : IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0 := by
  obtain ⟨φ', G', h', hG'⟩ := F.exists_isRegularPoint b i hb
  exact (h.isRegularPoint_iff h').2 hG'

/-- On the boundary of a bordism and in its collars there are no framing vectors. -/
theorem frame_eq_zero_of_end (n : ℕ) : F.frame b n = 0 := by
  obtain ⟨φ, G, h, hG⟩ := F.exists_isRegularPoint b i hb
  exact (congrFun h.2.2.2.2 n).trans
    ((congrArg _ (G.framingVector_eq_zero fun h' => (h' hG).elim)).trans (map_zero _))

end Ends

/-- If a bordism has only one interval in some direction, then nothing lies between its ends there,
and a framed function has no critical points. -/
theorem isRegularPoint_of_level_eq_zero {i : Fin (d + 1)} (hi : k i = 0)
    (F : BordFramedFunction σ s) {b : fibre σ.M s} {v : ℕ → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))}
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem F.toFun b v φ G) : IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun 0 := by
  refine isRegularPoint_of_end F (i := i) (.inl ?_) h
  have h1 := (σ.subset_box _ b.2 i).2.le
  rwa [show Fin.last (k i) = 0 from Fin.ext hi] at h1

/-! ### The index -/

section Index

variable {F : BordFramedFunction σ s} {c c' : ℤ}

/-- For `c ≥ m` every framed function on an `m`-dimensional bordism is `c`-typical. -/
theorem isTypical_of_le (hc : (m : ℤ) ≤ c) : F.IsTypical c := fun b => by
  obtain ⟨φ, G, h⟩ := F.exists_framedFunction b
  exact ⟨φ, G, G.isKTypical_of_finrank_le (by rwa [finrank_euclideanSpace_fin]), h⟩

/-- A `c`-typical framed function is `c'`-typical for `c ≤ c'`. -/
theorem isTypical_mono (hc : c ≤ c') (h : F.IsTypical c) : F.IsTypical c' := fun b => by
  obtain ⟨φ, G, hG, h'⟩ := h b
  refine ⟨φ, G, fun x hx => ?_, h'⟩
  rcases hG x hx with ⟨h1, h2⟩ | ⟨j, h1, h2⟩
  · exact Or.inl ⟨h1, h2.trans hc⟩
  · exact Or.inr ⟨j, h1.trans_le hc, h2⟩

/-- For `c < 0` a `c`-typical framed function has no framing vectors, since it has no critical
points. -/
theorem frame_eq_zero_of_isTypical (hc : c < 0) (h : F.IsTypical c) (b : fibre σ.M s) (i : ℕ) :
    F.frame b i = 0 := by
  obtain ⟨φ, G, hG, h'⟩ := h b
  refine (congrFun h'.2.2.2.2 i).trans
    ((congrArg _ (G.framingVector_eq_zero fun hr => ?_)).trans (map_zero _))
  rcases hG 0 hr with ⟨-, h2⟩ | ⟨j, h1, -⟩ <;> omega

end Index

/-! ### Bordisms of dimension one -/

/-- The cup, a bordism from the empty set to two points, has a `c`-typical framed function if and
only if `c ≥ 0`: every function has a minimum. -/
theorem exists_cup_iff (s : ExtSimplex 0) (c : ℤ) :
    (∃ F : BordFramedFunction PBordSimplex.cup s, F.IsTypical c) ↔ 0 ≤ c := by
  refine ⟨fun ⟨F, hF⟩ => F.nonneg_of_cup rfl rfl hF, fun hc => ?_⟩
  obtain ⟨F, hF, hF'⟩ := exists_framedFunctionOn_cup s
  exact ⟨.ofHeight F hF, isTypical_mono hc hF'⟩

/-- The cap, a bordism from two points to the empty set, has a `c`-typical framed function if and
only if `c ≥ 1`: every function has a maximum. -/
theorem exists_cap_iff : ∃ σ : PBordSimplex 1 1 1 (fun _ => 3) 0, (∀ s, fibre σ.M s = planeCap) ∧
    ∀ s (c : ℤ), (∃ F : BordFramedFunction σ s, F.IsTypical c) ↔ 1 ≤ c := by
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_cap
  have hS : ∀ s, fibre σ.M s = planeCap := fun s => by
    ext v
    change (_, _, s) ∈ σ.M ↔ _
    rw [hM]
    rfl
  refine ⟨σ, hS, fun s c => ⟨fun ⟨F, hF⟩ => F.le_of_cap hI (by rw [hM]) hF, fun hc => ?_⟩⟩
  obtain ⟨F, hF, hF', -⟩ := exists_framedFunctionOn_cap (hS s) 1 (one_pow 2)
  exact ⟨.ofHeight F hF, isTypical_mono hc hF'⟩

/-- The function `t³` on an interval from `-1` to `1` is a framed function.  It is `c`-typical if
and only if `c > 0`: its only critical point is a birth-death point of index `0`. -/
theorem exists_cubed (s : ExtSimplex l) : ∃ F : BordFramedFunction (intervalBord l) s,
    (∀ b, F.toFun b = height b.1 ^ 3) ∧ ∀ c, F.IsTypical c ↔ 0 < c := exists_heightCubed s

/-! ### Cubes -/

/-- The height is not the only framed function without critical points on a cube. -/
theorem exists_ne_height (d : ℕ) (s : ExtSimplex l) : ∃ F : BordFramedFunction (cubeBord d l) s,
    F.IsTypical (-1) ∧ ∃ b, F.toFun b ≠ height b.1 := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_bump
  obtain ⟨F, hF, hF'⟩ := exists_slideFunction (d := d) (c := fun y => ∏ i, χ (y i)) h1 h2 h4
    (fun y => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => h5 _)
    (fun y i hi => Finset.prod_eq_zero (Finset.mem_univ i) (h4 _ hi))
    (contDiff_prod fun i _ => h1.comp (contDiff_apply ℝ ℝ i)) s
  refine ⟨F, hF', ⟨0, mem_fibre_cubeBord.2 fun i => by simp⟩, ?_⟩
  rw [hF]
  simp [h3]

/-- On the sides of a bordism a framed function is the height.  So a framed function on a square
that depends only on the height is the height. -/
theorem eq_of_square {f : ℝ → ℝ} {F : BordFramedFunction (cubeBord 1 l) s}
    (hF : ∀ b, F.toFun b = f (height b.1)) {t : ℝ} (ht : t ∈ Ioo (-2) 2) : f t = t := by
  have hb : boxEquiv 1 !₂[1, t] ∈ fibre (cubeBord 1 l).M s :=
    mem_fibre_cubeBord.2 (Fin.forall_fin_two.2 ⟨⟨by norm_num [boxEquiv_apply], by
      norm_num [boxEquiv_apply]⟩, ht⟩)
  exact (hF ⟨_, hb⟩).symm.trans (F.eq_height ⟨_, hb⟩ 0 (.inr rfl))

/-! ### Families -/

/-- Over a point all framed functions are smooth families. -/
theorem isFramedFamily_zero {k : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k 0}
    (F : ∀ s, BordFramedFunction σ s) : IsFramedFamily F := by
  refine ⟨fun p => ?_, hasCompatibleFrames_of_discreteTopology _⟩
  obtain ⟨g, hg, h⟩ := (F p.1.1).exists_contDiff ⟨p.1.2, p.2⟩
  refine ⟨fun q => g q.2, hg.comp contDiff_snd, ?_⟩
  filter_upwards [(continuous_snd.comp continuous_subtype_val).continuousAt.eventually h] with q hq
  obtain ⟨⟨s, b⟩, hb⟩ := q
  obtain rfl : s = p.1.1 := Subsingleton.elim _ _
  exact hq hb

/-- In a smooth family the function is continuous in the parameter and the point together. -/
theorem continuous_of_isFramedFamily {F : ∀ s, BordFramedFunction σ s} (hF : IsFramedFamily F) :
    Continuous fun p : {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) //
      p.2 ∈ fibre σ.M p.1} => (F p.1.1).toFun ⟨p.1.2, p.2⟩ :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨g, hg, h⟩ := hF.1 p
    have h1 : Continuous fun q : {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) //
        p.2 ∈ fibre σ.M p.1} => g (q.1.1.1, q.1.2) := hg.continuous.comp (by fun_prop)
    exact h1.continuousAt.congr (h.mono fun _ h => h.symm)

/-- The two framings at a maximum cannot be joined: in a family over the line all members of which
are the cap, with the height as function, the framing is constant. -/
theorem frame_eq_of_fibre_eq_planeCap {σ : PBordSimplex 1 1 (0 + 1) (fun _ => 3) 1}
    (hσ : ∀ s, fibre σ.M s = planeCap) {F : ∀ s, BordFramedFunction σ s}
    (h0 : ∀ s b, (F s).toFun b = height b.1) (hF : IsFramedFamily F) (s s' : ExtSimplex 1)
    (b hb hb') (i : ℕ) : (F s).frame ⟨b, hb⟩ i = (F s').frame ⟨b, hb'⟩ i := by
  have := ExtSimplex.preconnectedSpace 1
  by_cases h : b = capPoint ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hmem : ∀ s, capPoint ∈ fibre σ.M s := fun s => (hσ s).symm ▸ capPoint_mem
    choose v hv hF' using fun s => frame_cap_vertex (hσ s) (h0 s) (hmem s)
    have h1 : Continuous fun s : ExtSimplex 1 => (⟨(s, capPoint), hmem s⟩ :
        {p : ExtSimplex 1 × Plane // p.2 ∈ fibre σ.M p.1}) := by fun_prop
    have h2 : Continuous v := ((EuclideanSpace.proj (𝕜 := ℝ)
      (Sum.inl 0 : Fin 1 ⊕ Fin (0 + 1))).continuous.comp ((hF.2.1 0).comp_continuous h1
        fun s h => by
        simpa [(PiLp.single_eq_zero_iff ..).1 ((hF' s).symm.trans h)] using hv s)).congr
          fun s => (congrArg (· (Sum.inl 0)) (hF' s)).trans (by simp)
    refine (hF' s).trans ((congrArg _ ?_).trans (hF' s').symm)
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq h2.continuousOn
      fun s _ => hv s with h | h
    · exact (h (mem_univ s)).trans (h (mem_univ s')).symm
    · exact (h (mem_univ s)).trans (h (mem_univ s')).symm
  · exact (frame_cap_eq_zero (hσ s) (h0 s) ⟨b, hb⟩ h).trans
      (frame_cap_eq_zero (hσ s') (h0 s') ⟨b, hb'⟩ h).symm

/-- Framings of the heights of the members of a family of bordisms are a smooth family of framed
functions if and only if they are compatible. -/
theorem isFramedFamily_height_iff {F : ∀ s, FramedFunctionOn m (fibre σ.M s)}
    {hF : ∀ s b, (F s).toFun b = height b.1} :
    IsFramedFamily (fun s => BordFramedFunction.ofHeight (F s) (hF s)) ↔ HasCompatibleFrames F :=
  isFramedFamily_ofHeight_iff

/-- There is a function `χ` such that for all functions `c` of the parameter with `|c| ≤ 1` the
functions `t + c(s) χ t` on an interval are framed functions, and they are a smooth family if and
only if `c` is smooth. -/
theorem exists_family_interval : ∃ χ : ℝ → ℝ, ∀ (l : ℕ) (c : ExtSimplex l → ℝ), (∀ s, |c s| ≤ 1) →
    ∃ F : ∀ s, BordFramedFunction (intervalBord l) s,
      (∀ s b, (F s).toFun b = height b.1 + c s * χ (height b.1)) ∧
      (IsFramedFamily F ↔ ExtSimplex.IsSmooth c) := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := exists_bump
  refine ⟨χ, fun l c hc => ?_⟩
  choose F hF hF' using fun s => exists_intervalFunction (l := l) h1 h2 h4 (hc s) s
  exact ⟨F, hF, isFramedFamily_interval_iff h1 h3 hF hF'⟩

end Bordism

section Embedded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

/-! ### Embedded copies of `ℝ^m` -/

section Embedding

variable [FiniteDimensional ℝ V] {γ : EuclideanSpace ℝ (Fin m) → V}
  (hγ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ γ)

include hγ

/-- Every framed function on `ℝ^m` gives a framed function on the image of an embedding `γ` of
`ℝ^m`. -/
theorem exists_framedFunctionOn_range (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))) :
    ∃ F : FramedFunctionOn m (range γ), (∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x) ∧
      ∀ x h i, F.frame ⟨γ x, h⟩ i = fderiv ℝ γ x (G.framingVector x i) :=
  FramedFunctionOn.exists_of_framedFunction hγ G fun _ hb =>
    ⟨hb, Eventually.of_forall fun _ => Iff.rfl⟩

/-- Every framed function on the image of `γ` comes from a framed function on `ℝ^m`. -/
theorem exists_framedFunction_range (F : FramedFunctionOn m (range γ)) :
    ∃ G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)), (∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x) ∧
      ∀ x h i, F.frame ⟨γ x, h⟩ i = fderiv ℝ γ x (G.framingVector x i) :=
  FramedFunctionOn.exists_framedFunction_range hγ F

/-- If the translates of the framed function on `ℝ^m` are of the class `K`, then so is the framed
function on the image of `γ`. -/
theorem isOfClass_range {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    {F : FramedFunctionOn m (range γ)} (h : ∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x)
    (hF : ∀ x h i, F.frame ⟨γ x, h⟩ i = fderiv ℝ γ x (G.framingVector x i))
    {K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))} (hK : ∀ y, G.translate y ∈ K) :
    F.IsOfClass K := by
  rintro ⟨_, y, rfl⟩
  exact ⟨_, _, hK y, FramedFunctionOn.isFramedCoordinateSystem_of_framedFunction hγ h
    (mem_range_self y)
    (Eventually.of_forall fun _ => Iff.rfl) (hF y _)⟩

/-- The framed function on the image of `γ` is `k`-typical if and only if the framed function on
`ℝ^m` is. -/
theorem isKTypical_range_iff {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    {F : FramedFunctionOn m (range γ)} (h : ∀ x h, F.toFun ⟨γ x, h⟩ = G.toFun x)
    (hF : ∀ x h i, F.frame ⟨γ x, h⟩ i = fderiv ℝ γ x (G.framingVector x i)) (k : ℤ) :
    F.IsOfClass {G | G.IsKTypical k} ↔ G.IsKTypical k :=
  ⟨fun hk x => FramedFunctionOn.isKTypicalAt_of_isOfClass hγ (mem_range_self x)
    (Eventually.of_forall fun _ h => h) hk h,
    fun hk => isOfClass_range hγ h hF fun y => hk.translate y⟩

end Embedding

/-! ### Critical points of index `j` -/

/-- The function `-x₁² - ⋯ - x_j² + x_{j+1}² + ⋯ + x_m²` on the manifold `ℝ^m ⊆ ℝ^m` has a framing
by the first `j` coordinate vectors, and it is `k`-typical exactly for `j ≤ k`. -/
theorem exists_framedFunctionOn_diagonal {m j : ℕ} (hj : j ≤ m) :
    ∃ F : FramedFunctionOn m (univ : Set (EuclideanSpace ℝ (Fin m))),
      (∀ x, F.toFun x = ∑ i : Fin m, (if (i : ℕ) < j then -1 else 1) * x.1 i ^ 2) ∧
      (∀ k : ℤ, F.IsOfClass {G | G.IsKTypical k} ↔ (j : ℤ) ≤ k) ∧
        ∀ i : Fin j, F.frame ⟨0, mem_univ 0⟩ i = EuclideanSpace.single (Fin.castLE hj i) 1 := by
  have hγ := isSmoothEmbedding_of_section (π := .id ℝ (EuclideanSpace ℝ (Fin m))) contDiff_id
    fun _ => rfl
  have hS (b : EuclideanSpace ℝ (Fin m)) (_ : b ∈ univ) :
      b ∈ range id ∧ ∀ᶠ u in 𝓝 b, u ∈ univ ↔ u ∈ range id :=
    ⟨⟨b, rfl⟩, Eventually.of_forall fun u => iff_of_true trivial ⟨u, rfl⟩⟩
  obtain ⟨F, h1, h2⟩ :=
    FramedFunctionOn.exists_of_framedFunction hγ (FramedFunction.diagonal m j hj) hS
  refine ⟨F, fun x => (h1 x trivial).trans (Export.Manifold.DiagQuadratic.quad_apply _ _),
    fun k => ?_,
    fun i => ?_⟩
  · rw [← FramedFunction.isKTypical_diagonal_iff hj k]
    exact ⟨fun h x => FramedFunctionOn.isKTypicalAt_of_isOfClass hγ (mem_univ x)
      (Eventually.of_forall fun u _ => ⟨u, rfl⟩) h h1, fun h x => ⟨_, _, h.translate x.1,
        FramedFunctionOn.isFramedCoordinateSystem_of_framedFunction hγ h1 x.2 (hS _ trivial).2
          (h2 _ _)⟩⟩
  · rw [show (0 : EuclideanSpace ℝ (Fin m)) = id 0 from rfl, h2,
      FramedFunction.framingVector_diagonal, fderiv_id]
    rfl

/-- The function `x⁴` on the line is not framed: its critical point is degenerate, and it is not a
birth-death point. -/
theorem toFun_ne_quartic (F : FramedFunctionOn 1 (univ : Set (EuclideanSpace ℝ (Fin 1)))) :
    F.toFun ≠ fun x => x.1 0 ^ 4 := by
  intro hF
  have hγ := isSmoothEmbedding_of_section (π := .id ℝ (EuclideanSpace ℝ (Fin 1))) contDiff_id
    fun _ => rfl
  let g : C^∞⟮𝓡 1, EuclideanSpace ℝ (Fin 1); 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x => FramedFunction.lineCoord x ^ 4, (FramedFunction.lineCoord.contDiff.pow 4).contMDiff⟩
  obtain ⟨G, -, Φ, h0, hΦ, hG, -⟩ := FramedFunctionOn.exists_coordinates hγ (mem_univ 0)
    (Eventually.of_forall fun u _ => ⟨u, rfl⟩) F.isOfClass_univ (g := g) fun x h => congrFun hF _
  have h1 : fderiv ℝ g = fun x => (4 * FramedFunction.lineCoord x ^ 3) • FramedFunction.lineCoord :=
    funext fun x => (FramedFunction.lineCoord.hasFDerivAt (x := x).pow 4).fderiv.trans (by simp)
  have h2 : fderiv ℝ (fderiv ℝ g) 0 = 0 := by
    rw [h1, (((FramedFunction.lineCoord.hasFDerivAt (x := 0).pow 3).const_mul 4).smul_const
      FramedFunction.lineCoord).fderiv]
    ext
    simp
  rcases hΦ ▸ isGeneralizedMorse_of_partialDiffeomorph (g := G.toFun) (f := g) (Φ := Φ.symm)
    (Φ.map_source h0) (eventuallyEq_comp_symm h0 hG) G.isGeneralizedMorse with
      h | ⟨-, h | ⟨j, n, e, ψ, h3, h4, h5, h6⟩⟩
  · rw [isRegularPoint_iff_fderiv_ne_zero (g.contMDiff.contDiff.differentiable (by simp) _),
      h1] at h
    simp at h
  · obtain ⟨v, hv⟩ := ((isNondegenerateCriticalPoint_iff_fderiv_ne _ _).1 h).2
      (EuclideanSpace.single 0 1) (by simp)
    rw [h2] at hv
    exact hv rfl
  · have h7 : Continuous fun t : ℝ => t • e (Fin.last n) := continuous_id.smul continuous_const
    have h8 : ∀ᶠ t : ℝ in 𝓝 0, t • e (Fin.last n) ∈ ψ.target :=
      h7.continuousAt (ψ.open_target.mem_nhds ((zero_smul ℝ (e (Fin.last n))).symm ▸ h4 ▸
        ψ.map_source h3))
    obtain ⟨t, h9, h10⟩ := ((h8.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio 0))).exists
    have h11 := h6 _ (ψ.map_target h9)
    rw [ψ.right_inv h9] at h11
    have h12 : FramedFunction.lineCoord (ψ.symm (t • e (Fin.last n))) ^ 4 = t ^ 3 := by
      simpa [birthDeathNormalForm, morseNormalForm, g] using h11
    exact (Odd.pow_neg (by decide : Odd 3) h10).not_ge (h12 ▸ Even.pow_nonneg (by decide) _)

/-! ### Families with birth-death points -/

/-- The positive cubic direction of the birth-death normal form is the last coordinate vector. -/
theorem isCubicDirection_birthDeathNormalForm {n j : ℕ} (hj : j ≤ n) :
    IsCubicDirection (fun x : EuclideanSpace ℝ (Fin (n + 1)) => birthDeathNormalForm n j x)
      j (EuclideanSpace.single (Fin.last n) 1) := by
  refine ⟨n, (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis, FramedFunction.translation 0,
    mem_univ _, add_zero _, hj, fun y _ => ?_, ?_⟩
  · rw [show FramedFunction.translation 0 y = y from zero_add y]
    have h : birthDeathNormalForm n j (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      simp [birthDeathNormalForm, morseNormalForm]
    beta_reduce
    rw [h, zero_add]
    congr 1
  · rw [FramedFunction.fderiv_translation]
    simp

/-- A change of coordinates that takes `x³` to its normal form takes the positive cubic direction to
the direction in which `x` increases. -/
theorem fderiv_apply_of_isCubicDirection {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {Φ : PartialDiffeomorph (𝓡 1) (𝓡 1) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ∞}
    (h0 : 0 ∈ Φ.source) (hΦ : Φ 0 = 0) (h : g =ᶠ[𝓝 0] (fun x => x 0 ^ 3) ∘ Φ)
    {w : EuclideanSpace ℝ (Fin 1)} (hw : IsCubicDirection g 0 w) :
    fderiv ℝ Φ 0 w 0 = 1 := by
  obtain ⟨n, e, ψ, hs, hψ, -, hg, hw⟩ := hw
  obtain rfl : n = 0 := by
    have h1 := Module.finrank_eq_card_basis e
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h1
    omega
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (e.equivFunL : EuclideanSpace ℝ (Fin 1) →L[ℝ] Fin 1 → ℝ)
  have hg0 : g 0 = 0 := by
    rw [h.self_of_nhds, Function.comp_apply, hΦ]
    simp
  have hev : FramedFunction.lineCoord ∘ Φ =ᶠ[𝓝 0] L ∘ ψ := by
    filter_upwards [h, ψ.open_source.mem_nhds hs] with y hy hys
    have h1 := hg y hys
    rw [hy, hg0, zero_add] at h1
    refine (Odd.strictMono_pow (by decide : Odd 3)).injective (h1.trans ?_)
    simp [birthDeathNormalForm, morseNormalForm, L]
  have h1 := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => T w) hev.fderiv_eq
  rw [fderiv_comp 0 FramedFunction.lineCoord.differentiableAt
      (Φ.mdifferentiableAt (by simp) h0).differentiableAt,
    fderiv_comp 0 L.differentiableAt (ψ.mdifferentiableAt (by simp) hs).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at h1
  refine h1.trans ?_
  change L (fderiv ℝ ψ 0 w) = 1
  rw [hw]
  simp [L]

/-- The graphs of the functions `x³ - t x`, whose two critical points come together for `t = 0`,
have compatible framings of the heights. -/
theorem exists_hasCompatibleFrames_fold (r : ℕ) : ∃ F : ∀ t : ℝ, FramedFunctionOn 1
    (range (graphMap r fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 3 - t * x 0)),
      (∀ t b, (F t).toFun b = b.1 (Sum.inr 1)) ∧ HasCompatibleFrames F := by
  let G := foldFamily (fun _ => 1) fun _ => one_pow 2
  let S (t : ℝ) := range (graphMap r (G t).toFun)
  refine ⟨fun t => graphFramedFunction r (G t), fun _ _ => rfl,
    fun i => continuousOn_frame_foldFamily (S := S) (i := i) (fun _ => rfl) fun _ => rfl, ?_⟩
  rintro t ⟨_, y, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := graph_coordinates (r := r) (G t) y
  refine ⟨_, _, ⟨h1, h2, h3, fun x _ => h4 x, funext h5⟩, fun j hj => ?_⟩
  obtain ⟨rfl, h6, c, hc, h7⟩ := tendsto_frame_foldFamily (S := S) (i := j) (fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (mem_range_self y) hj
  exact ⟨_, c, exists_coordinates_cube h6, hc, h7⟩

/-- In compatible framings for the functions `x³ - t x` the vector at the critical point of index
`1` points to the other critical point: this is how the two cancel in the birth-death point. -/
theorem frame_fold_nonneg {r : ℕ} {F : ∀ t : ℝ, FramedFunctionOn 1
    (range (graphMap r fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 3 - t * x 0))}
    (h0 : ∀ t b, (F t).toFun b = b.1 (Sum.inr 1)) (hF : HasCompatibleFrames F) (t : ℝ) (b) :
    0 ≤ (F t).frame b 0 (Sum.inr 0) := by
  let f (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 ^ 3 - t * x 0
  have hf : ∀ t, ContDiff ℝ ∞ (f t) := FramedFunction.contDiff_fold
  have hγ := fun t => isSmoothEmbedding_graphMap (r := r) (hf t)
  choose G hG hFG using fun t => exists_framedFunction_range (hγ t) (F t)
  have hG' : ∀ t, (G t).toFun = FramedFunction.foldFun t := fun t =>
    DFunLike.coe_injective (funext fun x => (hG t x (mem_range_self x)).symm.trans
      ((h0 t _).trans graphMap_last))
  have hframe : ∀ t y h, (F t).frame ⟨graphMap r (f t) y, h⟩ 0 (Sum.inr 0) =
      FramedFunction.lineCoord ((G t).framingVector y 0) := fun t y h =>
    congrArg FramedFunction.lineCoord ((congrArg (graphProj r 1) (hFG t y h 0)).trans
      (graphProj_fderiv_graphMap ((hf t).differentiable (by simp) y) ((G t).framingVector y 0)))
  have hne' : ∀ t (y : EuclideanSpace ℝ (Fin 1)) h, 3 * y 0 ^ 2 = t → y 0 < 0 →
      (F t).frame ⟨graphMap r (f t) y, h⟩ 0 (Sum.inr 0) ≠ 0 := by
    intro t y h h1 h2 h3
    rw [hframe] at h3
    have h4 : ¬ IsRegularPoint (𝓡 1) 𝓘(ℝ) (G t).toFun y := by
      rw [hG', FramedFunction.isRegularPoint_foldFun_iff, not_not]
      exact h1
    have h5 : 0 < morseIndex (𝓡 1) (G t).toFun y := by
      rw [hG', FramedFunction.morseIndex_foldFun, if_pos h2]
      exact one_pos
    have h6 := (G t).fderiv_fderiv_framingVector h4 h5 h5
    rw [hG', if_pos rfl] at h6
    have h7 : ∀ v : EuclideanSpace ℝ (Fin 1), FramedFunction.lineCoord v = 0 →
        fderiv ℝ (fderiv ℝ (FramedFunction.foldFun t)) y v v ≠ -2 := fun v hv h => by
      rw [FramedFunction.fderiv_fderiv_foldFun, ← FramedFunction.lineCoord_apply v, hv] at h
      norm_num at h
    exact h7 _ h3 h6
  -- the critical point of index `1` and its vector
  let x (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (-√(t / 3)) • EuclideanSpace.single 0 1
  have hx0 : ∀ t, x t 0 = -√(t / 3) := fun t => by simp [x]
  have hx : ∀ t : ℝ, 0 < t → 3 * x t 0 ^ 2 = t ∧ x t 0 < 0 := by
    intro t ht
    have h1 : 0 < t / 3 := by positivity
    rw [hx0, neg_sq, Real.sq_sqrt h1.le]
    exact ⟨by ring, neg_lt_zero.2 (Real.sqrt_pos.2 h1)⟩
  let B (t : ℝ) : {p : ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin 2) // p.2 ∈ range (graphMap r (f p.1))} :=
    ⟨(t, graphMap r (f t) (x t)), mem_range_self _⟩
  let u (t : ℝ) : ℝ := framingField F 0 (B t) (Sum.inr 0)
  have hxc : Continuous x := (Real.continuous_sqrt.comp (continuous_id.div_const 3)).neg.smul
    continuous_const
  have hB : Continuous B := by
    refine Continuous.subtype_mk (continuous_id.prodMk (((graphBase r 1).continuous.comp hxc).add
      (Continuous.fun_smul ?_ continuous_const))) _
    exact ((FramedFunction.lineCoord.continuous.comp hxc).pow 3).sub
      (continuous_id.mul (FramedFunction.lineCoord.continuous.comp hxc))
  have hne : ∀ t : ℝ, 0 < t → u t ≠ 0 := fun t ht => hne' _ _ _ (hx t ht).1 (hx t ht).2
  have hmem : MapsTo B (Ioi 0) {p | framingField F 0 p ≠ 0} := fun t ht h => hne t ht (by
    change framingField F 0 (B t) (Sum.inr 0) = 0
    rw [show framingField F 0 (B t) = 0 from h]
    rfl)
  have hcont : ContinuousOn u (Ioi 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 0 : Fin r ⊕ Fin 2)).continuous.comp_continuousOn
      ((hF.1 0).comp hB.continuousOn hmem)
  have hpos : ∃ t : ℝ, 0 < t ∧ 0 < u t := by
    have hx00 : x 0 = 0 := by simp [x]
    obtain ⟨φ, G', ⟨h1, h2, h3, h4, -⟩, hbd⟩ := hF.2 0 ⟨graphMap r (f 0) (x 0), mem_range_self _⟩
    obtain ⟨Φ, hs, hΦ, hd⟩ := exists_partialDiffeomorph_of_isSmoothEmbedding (hγ 0) h1 h2
      (h3.mono fun u hu => hu.2)
    rw [hx00] at hΦ
    have hG'' : G'.toFun =ᶠ[𝓝 0] FramedFunction.foldFun 0 ∘ Φ := by
      filter_upwards [hd] with y hy
      have hy' : φ y ∈ range (graphMap r (f 0)) := hy ▸ mem_range_self _
      rw [← h4 y hy', h0]
      exact (congrArg (· (Sum.inr (Fin.last 1))) hy).trans graphMap_last
    obtain ⟨w, c, hw, hc, ht⟩ := hbd 0 (isBirthDeathPoint_of_partialDiffeomorph hs hG''
      (hΦ.symm ▸ FramedFunction.isBirthDeathPoint_foldFun_zero))
    have hw1 : fderiv ℝ Φ 0 w 0 = 1 := by
      refine fderiv_apply_of_isCubicDirection hs hΦ
        (hG''.trans (Eventually.of_forall fun y => ?_)) hw
      change Φ y 0 ^ 3 - 0 * Φ y 0 = Φ y 0 ^ 3
      ring
    have hw2 : fderiv ℝ φ 0 w (Sum.inr 0) = 1 := by
      change graphProj r 1 (fderiv ℝ φ 0 w) 0 = 1
      rw [hd.fderiv_eq, fderiv_comp 0 ((hγ 0).contMDiff.contDiff.differentiable (by simp) _)
        (Φ.mdifferentiableAt (by simp) hs).differentiableAt, ContinuousLinearMap.comp_apply,
        graphProj_fderiv_graphMap ((hf 0).differentiable (by simp) _), hw1]
    have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 0 : Fin r ⊕ Fin 2)).continuous.tendsto
      _).comp ht).comp ((hB.continuousWithinAt (x := 0)).tendsto_nhdsWithin hmem)
    have h2 := h1.eventually (lt_mem_nhds (one_pos.trans_eq hw2.symm))
    obtain ⟨t, ht1, ht2⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨t, ht2, pos_of_mul_pos_right ht1 (hc _).le⟩
  have hu : ∀ t : ℝ, 0 < t → 0 < u t := by
    obtain ⟨t₀, ht₀, hu₀⟩ := hpos
    intro t ht
    by_contra h
    obtain ⟨t', ht', h0⟩ := isPreconnected_Ioi.intermediate_value ht ht₀ hcont ⟨not_lt.1 h, hu₀.le⟩
    exact hne t' ht' h0
  obtain ⟨_, y, rfl⟩ := b
  by_contra hlt
  have hcrit : ¬ IsRegularPoint (𝓡 1) 𝓘(ℝ) (FramedFunction.foldFun t) y ∧
      0 < morseIndex (𝓡 1) (FramedFunction.foldFun t) y := by
    rw [← hG']
    by_contra h
    refine hlt ((hframe t y _).trans ?_).ge
    rw [(G t).framingVector_eq_zero fun h1 h2 => h ⟨h1, h2⟩]
    exact map_zero _
  rw [FramedFunction.isRegularPoint_foldFun_iff, not_not,
    FramedFunction.morseIndex_foldFun] at hcrit
  obtain ⟨h1, h2⟩ := hcrit
  have hy : y 0 < 0 := by
    by_contra h3
    rw [if_neg h3] at h2
    exact h2.false
  have ht : 0 < t := by rw [← h1]; exact mul_pos (by norm_num) (sq_pos_of_neg hy)
  obtain rfl : x t = y := by
    ext i
    rw [Subsingleton.elim i 0, hx0, ← h1, mul_div_cancel_left₀ _ three_ne_zero, Real.sqrt_sq_eq_abs,
      abs_of_neg hy, neg_neg]
  exact hlt (hu t ht).le

/-- The framings of opposite sign are not compatible. -/
theorem exists_not_hasCompatibleFrames_fold (r : ℕ) : ∃ F : ∀ t : ℝ, FramedFunctionOn 1
    (range (graphMap r fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 3 - t * x 0)),
      (∀ t b, (F t).toFun b = b.1 (Sum.inr 1)) ∧ ¬ HasCompatibleFrames F := by
  let G := foldFamily (fun _ => -1) fun _ => by norm_num
  refine ⟨fun t => graphFramedFunction r (G t), fun _ _ => rfl, fun h => ?_⟩
  have hb := mem_range_self (f := graphMap r (G 3).toFun) (EuclideanSpace.single 0 (-1))
  exact (div_neg_of_neg_of_pos neg_one_lt_zero (Real.sqrt_pos.2 three_pos)).not_ge
    ((frame_fold_nonneg (fun _ _ => rfl) h 3 ⟨_, hb⟩).trans_eq (frame_foldFamily_three
      (S := fun t => range (graphMap r (G t).toFun)) (fun _ => rfl) rfl hb))

end Embedded

end

end Published5.BordFramedFunctionSanity
