/-
A closed surface cut into discs round marked points, crosscaps and one planar piece.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeBoundaryCollar
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.HoledGluing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cutting a closed surface

A closed surface with marked points is cut by finitely many two-sided circles into discs round
the points, Möbius bands, and one planar piece, which lies in a copy of the punctured plane.

## Main results

* `Surface.exists_surface_cut`
-/

noncomputable section

open Set Function Metric Topology Manifold

namespace Surface

/-- The plane without `n` points of the axis is a sphere with `n + 1` punctures. -/
theorem isOfType_axisComplement (n : ℕ) :
    IsOfType ↥(Canon.AxisPunctures.complement n) 0 0 (n + 1) := by
  classical
  let V : Finset (OnePoint ℂ) :=
    insert OnePoint.infty (Finset.univ.image fun k : Fin n => (((k : ℕ) : ℂ) : OnePoint ℂ))
  have hV : V.card = n + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    · intro i j h
      exact Fin.ext (by simpa using h)
    · simp
  have hmem : ∀ z : ℂ, (z : OnePoint ℂ) ∉ V ↔ z ∈ Canon.AxisPunctures.complement n := fun z => by
    simp [V, Canon.AxisPunctures.complement, eq_comm]
  let e : ↥(Canon.AxisPunctures.complement n) → {x : OnePoint ℂ // x ∉ V} :=
    fun z => ⟨(z.1 : OnePoint ℂ), (hmem _).2 z.2⟩
  have he : IsOpenEmbedding ((Subtype.val : {x : OnePoint ℂ // x ∉ V} → OnePoint ℂ) ∘ e) :=
    OnePoint.isOpenEmbedding_coe.comp
      Canon.AxisPunctures.isOpen_complement.isOpenEmbedding_subtypeVal
  have hes : Surjective e := by
    rintro ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => exact absurd (Finset.mem_insert_self _ _) hx
    | coe z => exact ⟨⟨z, (hmem z).1 hx⟩, rfl⟩
  have he' : IsOpenEmbedding e := IsOpenEmbedding.of_comp _
    V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal he
  have h := isOfType_onePoint_complex.compl_finset_of_closed V
  rw [hV] at h
  exact h.of_homeomorph
    (he'.isEmbedding.toHomeomorphOfSurjective hes).symm

/-- A continuous injective map of finitely many cylinders into a surface is an open embedding. -/
theorem isOpenEmbedding_of_cylinders {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, IsPlanarAt x) {N : ℕ} {w : (Fin N × Circle) × ℝ → X} (hw : Continuous w)
    (hi : Injective w) : IsOpenEmbedding w := by
  refine .of_continuous_injective_isOpenMap hw hi fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨⟨j, u⟩, t⟩, hp, rfl⟩
  let E : ℂ → (Fin N × Circle) × ℝ :=
    fun z => ((j, u * Circle.exp (Real.arctan z.re)), t + z.im)
  have hEc : Continuous E := by fun_prop
  have hEi : Injective E := fun z z' h => by
    obtain ⟨⟨-, h1⟩, h2⟩ : (True ∧ Circle.exp (Real.arctan z.re) = Circle.exp (Real.arctan z'.re)) ∧
        z.im = z'.im := ⟨⟨trivial, mul_left_cancel (congrArg (fun p => p.1.2) h)⟩,
      add_left_cancel (congrArg Prod.snd h)⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    obtain rfl : k = 0 := by
      have b1 := Real.arctan_lt_pi_div_two z.re
      have b2 := Real.neg_pi_div_two_lt_arctan z.re
      have b3 := Real.arctan_lt_pi_div_two z'.re
      have b4 := Real.neg_pi_div_two_lt_arctan z'.re
      have h5 : ((k : ℤ) : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h6 : (-1 : ℝ) < (k : ℤ) := by nlinarith [Real.pi_pos]
      have h5' : k < 1 := by exact_mod_cast h5
      have h6' : -1 < k := by exact_mod_cast h6
      omega
    exact Complex.ext (Real.arctan_injective (by simpa using hk)) h2
  have hE0 : E 0 = ((j, u), t) := by simp [E]
  have hwE := isOpenEmbedding_of_injective_of_isPlanarAt hX (hw.comp hEc) (hi.comp hEi)
  refine Filter.mem_of_superset ((hwE.isOpenMap _ (hU.preimage hEc)).mem_nhds
    ⟨0, show E 0 ∈ U from hE0.symm ▸ hp, congrArg w hE0⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hz, rfl⟩

/-- The reals squeezed onto `(-3, 3)`, the unit interval onto `(-2, 2)`. -/
private def bandParam (x : ℝ) : ℝ := 6 * x / (1 + 2 * |x|)

private theorem continuous_bandParam : Continuous bandParam :=
  (continuous_const.mul continuous_id).div (by fun_prop) fun x => by positivity

private theorem abs_bandParam (x : ℝ) : |bandParam x| = 6 * |x| / (1 + 2 * |x|) := by
  rw [bandParam, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num),
    abs_of_pos (show 0 < 1 + 2 * |x| by positivity)]

private theorem abs_bandParam_lt (x : ℝ) : |bandParam x| < 3 := by
  rw [abs_bandParam, div_lt_iff₀ (by positivity)]
  linarith

private theorem injective_bandParam : Injective bandParam := fun x y h => by
  have hx : 0 < 1 + 2 * |x| := by positivity
  have hy : 0 < 1 + 2 * |y| := by positivity
  rw [bandParam, bandParam, div_eq_div_iff hx.ne' hy.ne'] at h
  rcases le_total 0 x with hx' | hx' <;> rcases le_total 0 y with hy' | hy' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx', hy'] at h <;>
    first
      | nlinarith [mul_nonpos_of_nonneg_of_nonpos hx' hy']
      | nlinarith [mul_nonpos_of_nonneg_of_nonpos hy' hx']
      | nlinarith

private theorem abs_bandParam_lt_two_iff (x : ℝ) : |bandParam x| < 2 ↔ |x| < 1 := by
  rw [abs_bandParam, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private theorem exists_bandParam {t : ℝ} (ht : |t| < 2) : ∃ x, |x| < 1 ∧ bandParam x = t := by
  have h0 : 0 < 6 - 2 * |t| := by linarith
  refine ⟨t / (6 - 2 * |t|), ?_, ?_⟩
  · rw [abs_div, abs_of_pos h0, div_lt_one h0]
    linarith
  · rw [bandParam, abs_div, abs_of_pos h0]
    field_simp
    ring

variable {X : Type} [TopologicalSpace X]

/-- **Cutting a closed surface.**  Circles with collars cut a closed surface with marked points
into discs round the points, Möbius bands with two-sheeted parametrisations, and a compact planar
piece inside a copy of the punctured plane; the collars avoid the points and the middles of the
Möbius bands. -/
theorem exists_surface_cut [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    {m : ℕ} (hm : 0 < m) {ψ : Fin m → ℂ → X} (hψ : ∀ i, IsOpenEmbedding (ψ i))
    (hinj : Injective fun i => ψ i 0) :
    ∃ (N a n : ℕ) (w : (Fin N × Circle) × ℝ → X) (s : Fin m → ℝ) (μ : Fin a → Circle × ℝ → X)
      (g : Canon.AxisPunctures.complement n → X) (K : Set (Canon.AxisPunctures.complement n))
      (k : ℕ),
      IsOpenEmbedding w ∧ (∀ z i, w z ≠ ψ i 0) ∧ (∀ i, 0 < s i) ∧
      (∀ j, Continuous (μ j) ∧ (∀ u t, μ j (-u, -t) = μ j (u, t)) ∧
        (∀ z z', |z.2| < 3 → |z'.2| < 3 → μ j z = μ j z' → z' = z ∨ z' = (-z.1, -z.2)) ∧
        (∀ z i, μ j z ≠ ψ i 0) ∧ ∀ p z, |z.2| < 3 / 4 → w p ≠ μ j z) ∧
      Continuous g ∧ Injective g ∧ (∀ z i, g z ≠ ψ i 0) ∧
      IsCompact K ∧ IsOfType ↥K 0 (k + 1) 0 ∧
      (Pairwise fun c d => Disjoint
        (Sum.elim (fun i => ψ i '' closedBall 0 (s i))
          (Sum.elim (fun j => μ j '' {z | |z.2| ≤ 1}) fun _ : Unit => g '' K) c)
        (Sum.elim (fun i => ψ i '' closedBall 0 (s i))
          (Sum.elim (fun j => μ j '' {z | |z.2| ≤ 1}) fun _ : Unit => g '' K) d)) ∧
      ⋃ c, Sum.elim (fun i => ψ i '' closedBall 0 (s i))
          (Sum.elim (fun j => μ j '' {z | |z.2| ≤ 1}) fun _ : Unit => g '' K) c =
        (w '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  classical
  obtain ⟨a, b, P, _, _, _, γf, γt, γd, q, s, hT, hq, hcov, hs, hsd, hrq, hqd, hqγ⟩ :=
    exists_holed_gluing hψ hinj
  have hX : ∀ x : X, IsPlanarAt x := isPlanarAt_of_chartedSpace_complex
  set γ := gluingCircles γf γt γd
  -- collars
  have hbd : TopManifold.boundary 2 P = ⋃ k, range (γ k) := by
    rw [hT.topManifold_boundary_eq_setOf_not_isPlanarAt]
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨k, u, rfl⟩ := hcov x hx
      exact mem_iUnion.2 ⟨k, u, rfl⟩
    · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hx
      exact hq.not_isPlanarAt k u
  obtain ⟨col, hcol, hcol0⟩ := hT.exists_collar_of_boundary_eq
    (fun k => ⟨γ k, hq.continuous_circle k⟩)
    (fun k => ((hq.continuous_circle k).isClosedEmbedding (hq.injective_circle k)).isEmbedding)
    hq.pairwise_disjoint hbd
  let κ : Fin a ⊕ (Fin b × Bool) ⊕ Fin m → Circle × ℝ → P :=
    fun k z => col (halfLineMk z.2, (k, z.1))
  have hκc : ∀ k, Continuous (κ k) := fun k => hcol.continuous.comp
    ((continuous_halfLineMk.comp continuous_snd).prodMk
      (continuous_const.prodMk continuous_fst))
  have hκ0 : ∀ k u, κ k (u, 0) = γ k u := hcol0
  have hκi : ∀ {k k' u u' t t'}, 0 ≤ t → 0 ≤ t' → κ k (u, t) = κ k' (u', t') →
      k = k' ∧ u = u' ∧ t = t' := fun {k k' u u' t t'} ht ht' h => by
    have h' := hcol.injective h
    simp only [Prod.mk.injEq] at h'
    have h1 := congrArg halfLineCoord h'.1
    rw [halfLineCoord_mk_of_nonneg ht, halfLineCoord_mk_of_nonneg ht'] at h1
    exact ⟨h'.2.1, h'.2.2, h1⟩
  have hκp : ∀ {k u t}, 0 < t → IsPlanarAt (κ k (u, t)) := fun {k u t} ht => by
    by_contra h
    obtain ⟨k', u', h'⟩ := hcov _ h
    rw [← hκ0] at h'
    exact ht.ne' (hκi ht.le le_rfl h').2.2
  have hq1 : ∀ x y, IsPlanarAt x → q x = q y → x = y := by
    intro x y hx hxy
    rcases (hq.eq_iff x y).1 hxy with h | ⟨i, z, rfl, -⟩ | ⟨i, c, z, rfl, -⟩
    · exact h
    · exact absurd hx (hq.not_isPlanarAt (Sum.inl i) z)
    · exact absurd hx (hq.not_isPlanarAt (Sum.inr (Sum.inl (i, c))) z)
  have hglue : ∀ {k k' u u' t t'}, 0 ≤ t → 0 ≤ t' → q (κ k (u, t)) = q (κ k' (u', t')) →
      t = t' ∧ ((k = k' ∧ u = u') ∨ t = 0 ∧ ((∃ i, k = Sum.inl i ∧ k' = Sum.inl i ∧ u' = -u) ∨
        ∃ i c, k = Sum.inr (Sum.inl (i, c)) ∧ k' = Sum.inr (Sum.inl (i, !c)) ∧ u' = u)) := by
    intro k k' u u' t t' ht ht' h
    rcases ht.lt_or_eq with hpos | rfl
    · obtain ⟨h1, h2, h3⟩ := hκi ht ht' (hq1 _ _ (hκp hpos) h)
      exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
    rcases ht'.lt_or_eq with hpos | rfl
    · obtain ⟨h1, h2, h3⟩ := hκi ht ht' (hq1 _ _ (hκp hpos) h.symm).symm
      exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
    refine ⟨rfl, ?_⟩
    rcases (hq.eq_iff _ _).1 h with h | ⟨i, z, h1, h2⟩ | ⟨i, c, z, h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := hκi le_rfl le_rfl h
      exact Or.inl ⟨h1, h2⟩
    · rw [show γf i z = κ (Sum.inl i) (z, 0) from (hκ0 (Sum.inl i) z).symm] at h1
      rw [show γf i (-z) = κ (Sum.inl i) (-z, 0) from (hκ0 (Sum.inl i) (-z)).symm] at h2
      obtain ⟨rfl, rfl, -⟩ := hκi le_rfl le_rfl h1
      obtain ⟨rfl, rfl, -⟩ := hκi le_rfl le_rfl h2
      exact Or.inr ⟨rfl, Or.inl ⟨i, rfl, rfl, rfl⟩⟩
    · rw [show γt i c z = κ (Sum.inr (Sum.inl (i, c))) (z, 0) from
        (hκ0 (Sum.inr (Sum.inl (i, c))) z).symm] at h1
      rw [show γt i (!c) z = κ (Sum.inr (Sum.inl (i, !c))) (z, 0) from
        (hκ0 (Sum.inr (Sum.inl (i, !c))) z).symm] at h2
      obtain ⟨rfl, rfl, -⟩ := hκi le_rfl le_rfl h1
      obtain ⟨rfl, rfl, -⟩ := hκi le_rfl le_rfl h2
      exact Or.inr ⟨rfl, Or.inr ⟨i, c, rfl, rfl, rfl⟩⟩
  have hqball : ∀ x i z, ‖z‖ < s → q x ≠ ψ i z := fun x i z hz h => by
    have : q x ∈ (⋃ i, ψ i '' ball 0 s)ᶜ := hrq ▸ mem_range_self x
    exact this (mem_iUnion.2 ⟨i, z, mem_ball_zero_iff.2 hz, h.symm⟩)
  have hqf : ∀ x i, q x ≠ ψ i 0 := fun x i => hqball x i 0 (by simpa using hs)
  have hψeq : ∀ {i j z z'}, ‖z‖ ≤ s → ‖z'‖ ≤ s → ψ i z = ψ j z' → i = j ∧ z = z' :=
    fun {i j z z'} hz hz' h => by
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hsd hij)
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)) ⟨z', mem_closedBall_zero_iff.2 hz', h.symm⟩
    exact ⟨rfl, (hψ i).injective h⟩
  -- crosscaps
  let μ : Fin a → Circle × ℝ → X := fun j z =>
    if 0 ≤ z.2 then q (κ (Sum.inl j) z) else q (κ (Sum.inl j) (-z.1, -z.2))
  have hfold : ∀ j u, q (κ (Sum.inl j) (u, 0)) = q (κ (Sum.inl j) (-u, 0)) := fun j u => by
    rw [hκ0, hκ0]
    exact (hq.eq_iff _ _).2 (Or.inr (Or.inl ⟨j, u, rfl, rfl⟩))
  have hμc : ∀ j, Continuous (μ j) := fun j => by
    refine Continuous.if_le (hq.continuous.comp (hκc _))
      (hq.continuous.comp ((hκc _).comp (continuous_fst.neg.prodMk continuous_snd.neg)))
      continuous_const continuous_snd ?_
    rintro ⟨u, t⟩ (h : (0 : ℝ) = t)
    subst h
    simpa using hfold j u
  have hμ : ∀ j u t, ∃ u', μ j (u, t) = q (κ (Sum.inl j) (u', |t|)) ∧
      ((0 ≤ t ∧ u' = u) ∨ (t < 0 ∧ u' = -u)) := fun j u t => by
    rcases le_or_gt 0 t with h | h
    · exact ⟨u, by simp [μ, h, abs_of_nonneg], Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-u, by simp [μ, h.not_ge, abs_of_neg h], Or.inr ⟨h, rfl⟩⟩
  have hμflip : ∀ j u t, μ j (-u, -t) = μ j (u, t) := fun j u t => by
    rcases lt_trichotomy t 0 with h | rfl | h
    · simp [μ, h.not_ge, (neg_pos.2 h).le]
    · simpa [μ] using (hfold j u).symm
    · simp [μ, h.le, (neg_lt_zero.2 h).not_ge]
  have hμinj : ∀ j z z', μ j z = μ j z' → z' = z ∨ z' = (-z.1, -z.2) := by
    rintro j ⟨u, t⟩ ⟨v, t'⟩ h
    obtain ⟨u', hu, hu'⟩ := hμ j u t
    obtain ⟨v', hv, hv'⟩ := hμ j v t'
    rw [hu, hv] at h
    obtain ⟨habs, hcase⟩ := hglue (abs_nonneg t) (abs_nonneg t') h
    rcases hcase with ⟨-, huv⟩ | ⟨h0, ⟨i, -, -, huv⟩ | ⟨i, c, h1, -, -⟩⟩
    · rcases hu' with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;> rcases hv' with ⟨ht', rfl⟩ | ⟨ht', rfl⟩
      · rw [abs_of_nonneg ht, abs_of_nonneg ht'] at habs
        exact Or.inl (by rw [huv, habs])
      · rw [abs_of_nonneg ht, abs_of_neg ht'] at habs
        exact Or.inr (Prod.ext (by simp [huv]) (by simp [habs]))
      · rw [abs_of_neg ht, abs_of_nonneg ht'] at habs
        exact Or.inr (Prod.ext huv.symm habs.symm)
      · rw [abs_of_neg ht, abs_of_neg ht', neg_inj] at habs
        exact Or.inl (Prod.ext (neg_injective huv).symm habs.symm)
    · obtain rfl : t = 0 := abs_eq_zero.1 h0
      obtain rfl : t' = 0 := abs_eq_zero.1 (habs.symm.trans h0)
      obtain rfl : u' = u := hu'.elim And.right fun h => absurd h.1 (lt_irrefl _)
      obtain rfl : v' = v := hv'.elim And.right fun h => absurd h.1 (lt_irrefl _)
      exact Or.inr (by simp [huv])
    · exact absurd h1 Sum.inl_ne_inr
  -- bands
  let Wt : Fin b → Circle × ℝ → X := fun i z =>
    if 0 ≤ z.2 then q (κ (Sum.inr (Sum.inl (i, true))) z)
    else q (κ (Sum.inr (Sum.inl (i, false))) (z.1, -z.2))
  let Wd : Fin m → Circle × ℝ → X := fun i z =>
    if 0 ≤ z.2 then q (κ (Sum.inr (Sum.inr i)) z)
    else ψ i (((s * Real.exp z.2 : ℝ) : ℂ) * (z.1 : ℂ))
  let W : Fin a ⊕ Fin b ⊕ Fin m → Circle × ℝ → X :=
    Sum.elim (fun j z => μ j (z.1, 3 / 2 + z.2 / 4)) (Sum.elim Wt Wd)
  have hWc : ∀ j, Continuous (W j) := by
    rintro (j | i | i)
    · exact (hμc j).comp (by fun_prop)
    · refine Continuous.if_le (hq.continuous.comp (hκc _))
        (hq.continuous.comp ((hκc _).comp (continuous_fst.prodMk continuous_snd.neg)))
        continuous_const continuous_snd ?_
      rintro ⟨u, t⟩ (h : (0 : ℝ) = t)
      subst h
      simp only [neg_zero]
      rw [hκ0, hκ0]
      exact (hq.eq_iff _ _).2 (Or.inr (Or.inr ⟨i, true, u, rfl, rfl⟩))
    · refine Continuous.if_le (hq.continuous.comp (hκc _))
        ((hψ i).continuous.comp (by fun_prop)) continuous_const continuous_snd ?_
      rintro ⟨u, t⟩ (h : (0 : ℝ) = t)
      subst h
      simp only [Real.exp_zero, mul_one]
      rw [hκ0]
      exact hqγ i u
  have hWt : ∀ i u t, ∃ c, Wt i (u, t) = q (κ (Sum.inr (Sum.inl (i, c))) (u, |t|)) ∧
      ((0 ≤ t ∧ c = true) ∨ (t < 0 ∧ c = false)) := fun i u t => by
    rcases le_or_gt 0 t with h | h
    · exact ⟨true, by simp [Wt, h, abs_of_nonneg], Or.inl ⟨h, rfl⟩⟩
    · exact ⟨false, by simp [Wt, h.not_ge, abs_of_neg h], Or.inr ⟨h, rfl⟩⟩
  have hWf : ∀ j u t, |t| < 3 → 0 < 3 / 2 + t / 4 ∧
      W (Sum.inl j) (u, t) = q (κ (Sum.inl j) (u, 3 / 2 + t / 4)) := fun j u t ht => by
    have h0 : 0 < 3 / 2 + t / 4 := by linarith [(abs_lt.1 ht).1]
    exact ⟨h0, by simp [W, μ, h0.le]⟩
  have hlt : ∀ {t : ℝ} (u : Circle), t < 0 →
      ‖((s * Real.exp t : ℝ) : ℂ) * (u : ℂ)‖ < s := fun {t} u ht => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_right hs (Real.exp_lt_one_iff.2 ht)
  have hWinj : ∀ j j' u u' t t', |t| < 3 → |t'| < 3 → W j (u, t) = W j' (u', t') →
      j = j' ∧ u = u' ∧ t = t' := by
    rintro (j | i | i) (j' | i' | i') u u' t t' ht ht' h
    · obtain ⟨h0, hf⟩ := hWf j u t ht
      obtain ⟨h0', hf'⟩ := hWf j' u' t' ht'
      rw [hf, hf'] at h
      obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, -⟩⟩ := hglue h0.le h0'.le h
      · exact ⟨by rw [Sum.inl_injective h2], h3, by linarith⟩
      · exact absurd h2 h0.ne'
    · obtain ⟨h0, hf⟩ := hWf j u t ht
      obtain ⟨c, hc, -⟩ := hWt i' u' t'
      rw [hf, show W (Sum.inr (Sum.inl i')) (u', t') = _ from hc] at h
      obtain ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := hglue h0.le (abs_nonneg _) h
      · exact absurd h2 Sum.inl_ne_inr
      · exact absurd h2 h0.ne'
    · obtain ⟨h0, hf⟩ := hWf j u t ht
      rw [hf] at h
      rcases le_or_gt 0 t' with h' | h'
      · rw [show W (Sum.inr (Sum.inr i')) (u', t') = q (κ (Sum.inr (Sum.inr i')) (u', t')) by
          simp [W, Wd, h']] at h
        obtain ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := hglue h0.le h' h
        · exact absurd h2 Sum.inl_ne_inr
        · exact absurd h2 h0.ne'
      · simp only [W, Wd, Sum.elim_inr, if_neg h'.not_ge] at h
        exact absurd h (hqball _ _ _ (hlt u' h'))
    · obtain ⟨h0, hf⟩ := hWf j' u' t' ht'
      obtain ⟨c, hc, -⟩ := hWt i u t
      rw [hf, show W (Sum.inr (Sum.inl i)) (u, t) = _ from hc] at h
      obtain ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := hglue h0.le (abs_nonneg _) h.symm
      · exact absurd h2 Sum.inl_ne_inr
      · exact absurd h2 h0.ne'
    · obtain ⟨c, hc, hct⟩ := hWt i u t
      obtain ⟨c', hc', hct'⟩ := hWt i' u' t'
      rw [show W (Sum.inr (Sum.inl i)) (u, t) = _ from hc,
        show W (Sum.inr (Sum.inl i')) (u', t') = _ from hc'] at h
      obtain ⟨habs, hcase⟩ := hglue (abs_nonneg _) (abs_nonneg _) h
      rcases hcase with ⟨h2, h3⟩ | ⟨h2, ⟨k, h4, -, -⟩ | ⟨k, d, h4, h5, h6⟩⟩
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h2
        refine ⟨by rw [h2.1], h3, ?_⟩
        rcases hct with ⟨ht0, rfl⟩ | ⟨ht0, rfl⟩ <;> rcases hct' with ⟨ht0', rfl⟩ | ⟨ht0', rfl⟩
        · rwa [abs_of_nonneg ht0, abs_of_nonneg ht0'] at habs
        · exact absurd h2.2 (by decide)
        · exact absurd h2.2 (by decide)
        · rwa [abs_of_neg ht0, abs_of_neg ht0', neg_inj] at habs
      · exact absurd h4 (by simp)
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h4 h5
        exact ⟨by rw [h4.1, h5.1], h6.symm,
          (abs_eq_zero.1 h2).trans (abs_eq_zero.1 (habs.symm.trans h2)).symm⟩
    · obtain ⟨c, hc, -⟩ := hWt i u t
      rw [show W (Sum.inr (Sum.inl i)) (u, t) = _ from hc] at h
      rcases le_or_gt 0 t' with h' | h'
      · rw [show W (Sum.inr (Sum.inr i')) (u', t') = q (κ (Sum.inr (Sum.inr i')) (u', t')) by
          simp [W, Wd, h']] at h
        obtain ⟨-, ⟨h2, -⟩ | ⟨-, ⟨k, h4, -, -⟩ | ⟨k, d, -, h5, -⟩⟩⟩ := hglue (abs_nonneg _) h' h
        · simp at h2
        · simp at h4
        · simp at h5
      · simp only [W, Wd, Sum.elim_inr, if_neg h'.not_ge] at h
        exact absurd h (hqball _ _ _ (hlt u' h'))
    · obtain ⟨h0, hf⟩ := hWf j' u' t' ht'
      rw [hf] at h
      rcases le_or_gt 0 t with h' | h'
      · rw [show W (Sum.inr (Sum.inr i)) (u, t) = q (κ (Sum.inr (Sum.inr i)) (u, t)) by
          simp [W, Wd, h']] at h
        obtain ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := hglue h0.le h' h.symm
        · exact absurd h2 Sum.inl_ne_inr
        · exact absurd h2 h0.ne'
      · simp only [W, Wd, Sum.elim_inr, if_neg h'.not_ge] at h
        exact absurd h.symm (hqball _ _ _ (hlt u h'))
    · obtain ⟨c, hc, -⟩ := hWt i' u' t'
      rw [show W (Sum.inr (Sum.inl i')) (u', t') = _ from hc] at h
      rcases le_or_gt 0 t with h' | h'
      · rw [show W (Sum.inr (Sum.inr i)) (u, t) = q (κ (Sum.inr (Sum.inr i)) (u, t)) by
          simp [W, Wd, h']] at h
        obtain ⟨-, ⟨h2, -⟩ | ⟨-, ⟨k, h4, -, -⟩ | ⟨k, d, -, h5, -⟩⟩⟩ :=
          hglue (abs_nonneg _) h' h.symm
        · simp at h2
        · simp at h4
        · simp at h5
      · simp only [W, Wd, Sum.elim_inr, if_neg h'.not_ge] at h
        exact absurd h.symm (hqball _ _ _ (hlt u h'))
    · rcases le_or_gt 0 t with h1 | h1 <;> rcases le_or_gt 0 t' with h2 | h2
      · rw [show W (Sum.inr (Sum.inr i)) (u, t) = q (κ (Sum.inr (Sum.inr i)) (u, t)) by
          simp [W, Wd, h1],
          show W (Sum.inr (Sum.inr i')) (u', t') = q (κ (Sum.inr (Sum.inr i')) (u', t')) by
          simp [W, Wd, h2]] at h
        obtain ⟨h3, ⟨h4, h5⟩ | ⟨-, ⟨k, h4, -, -⟩ | ⟨k, d, -, h5, -⟩⟩⟩ := hglue h1 h2 h
        · exact ⟨by rw [Sum.inr_injective (Sum.inr_injective h4)], h5, h3⟩
        · simp at h4
        · simp at h5
      · simp only [W, Wd, Sum.elim_inr, if_pos h1, if_neg h2.not_ge] at h
        exact absurd h (hqball _ _ _ (hlt u' h2))
      · simp only [W, Wd, Sum.elim_inr, if_neg h1.not_ge, if_pos h2] at h
        exact absurd h.symm (hqball _ _ _ (hlt u h1))
      · simp only [W, Wd, Sum.elim_inr, if_neg h1.not_ge, if_neg h2.not_ge] at h
        obtain ⟨rfl, h3⟩ := hψeq (hlt u h1).le (hlt u' h2).le h
        have h4 := congrArg (fun z : ℂ => ‖z‖) h3
        simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_pos hs (Real.exp_pos _)).le] at h4
        obtain rfl := Real.exp_injective (mul_left_cancel₀ hs.ne' h4)
        exact ⟨rfl, Subtype.ext (mul_left_cancel₀
          (Complex.ofReal_ne_zero.2 (mul_pos hs (Real.exp_pos t)).ne') h3), rfl⟩
  let eJ := Fintype.equivFin (Fin a ⊕ Fin b ⊕ Fin m)
  let w : (Fin (Fintype.card (Fin a ⊕ Fin b ⊕ Fin m)) × Circle) × ℝ → X :=
    fun p => W (eJ.symm p.1.1) (p.1.2, bandParam p.2)
  have hw : IsOpenEmbedding w := by
    refine isOpenEmbedding_of_cylinders hX ?_ ?_
    · rw [((Homeomorph.prodAssoc _ _ _).symm.isQuotientMap).continuous_iff]
      refine continuous_prod_of_discrete_left.2 fun j => ?_
      show Continuous fun z : Circle × ℝ => W (eJ.symm j) (z.1, bandParam z.2)
      exact (hWc _).comp (continuous_fst.prodMk (continuous_bandParam.comp continuous_snd))
    · rintro ⟨⟨j, u⟩, x⟩ ⟨⟨j', u'⟩, x'⟩ h
      obtain ⟨h1, h2, h3⟩ := hWinj _ _ _ _ _ _ (abs_bandParam_lt x) (abs_bandParam_lt x') h
      exact Prod.ext (Prod.ext (eJ.symm.injective h1) h2) (injective_bandParam h3)
  -- the planar piece
  set L : Set P := col '' {p | halfLineCoord p.1 ≤ 4}
  have hLc : IsCompact L := by
    have : {p : EuclideanHalfSpace 1 × ((Fin a ⊕ (Fin b × Bool) ⊕ Fin m) × Circle) |
        halfLineCoord p.1 ≤ 4} = (halfLineMk '' Icc 0 4) ×ˢ univ := by
      ext ⟨x, y⟩
      constructor
      · intro h
        exact ⟨⟨halfLineCoord x, ⟨halfLineCoord_nonneg x, h⟩, halfLineMk_coord x⟩, trivial⟩
      · rintro ⟨⟨t, ht, rfl⟩, -⟩
        show halfLineCoord (halfLineMk t) ≤ 4
        rw [halfLineCoord_mk_of_nonneg ht.1]
        exact ht.2
    simp only [L, this]
    exact ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image hcol.continuous
  set L' : Set P := (col '' {p | halfLineCoord p.1 < 4})ᶜ
  have hL' : IsClosed L' := (hcol.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)).isClosed_compl
  have : Nonempty (EuclideanHalfSpace 1 × ((Fin a ⊕ (Fin b × Bool) ⊕ Fin m) × Circle)) :=
    ⟨(halfLineMk 0, (Sum.inr (Sum.inr ⟨0, hm⟩), 1))⟩
  let push : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
    fun x => halfLineMk (2 + halfLineCoord x / 2)
  let H : P → P := fun x => if x ∈ L then col (Prod.map push id (invFun col x)) else x
  have hHcol : ∀ x k u, halfLineCoord x ≤ 4 →
      H (col (x, (k, u))) = κ k (u, 2 + halfLineCoord x / 2) := fun x k u hx => by
    simp only [H]
    rw [if_pos ⟨_, hx, rfl⟩, leftInverse_invFun hcol.injective]
    rfl
  have hHid : ∀ x ∈ L', H x = x := fun x hx => by
    by_cases h : x ∈ L
    · obtain ⟨⟨y, k, u⟩, hy, rfl⟩ := h
      have h4 : halfLineCoord y = 4 :=
        le_antisymm hy (not_lt.1 fun hlt' => hx ⟨_, hlt', rfl⟩)
      rw [hHcol y k u hy, h4]
      show col (halfLineMk (2 + 4 / 2), (k, u)) = _
      rw [show (2 : ℝ) + 4 / 2 = halfLineCoord y by rw [h4]; norm_num, halfLineMk_coord]
    · simp [H, h]
  have hHc : Continuous H := by
    have hu : L ∪ L' = univ := eq_univ_of_forall fun x => by
      by_cases h : x ∈ col '' {p | halfLineCoord p.1 < 4}
      · obtain ⟨p, hp, rfl⟩ := h
        exact Or.inl ⟨p, le_of_lt (show halfLineCoord p.1 < 4 from hp), rfl⟩
      · exact Or.inr h
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hHid) hLc.isClosed hL'
    have hinv : ContinuousOn (invFun col) (range col) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcol.isEmbedding.toHomeomorph.symm.continuous.congr fun x => ?_
      obtain ⟨x, z, rfl⟩ := x
      rw [Set.domRestrict_apply, leftInverse_invFun hcol.injective z]
      exact hcol.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
    have hpush : Continuous push := continuous_halfLineMk.comp
      (continuous_const.add (continuous_halfLineCoord.div_const 2))
    refine ((hcol.continuous.comp (hpush.prodMap continuous_id)).comp_continuousOn
      (hinv.mono (image_subset_range _ _))).congr fun x hx => ?_
    exact if_pos hx
  have hHi : Injective H := by
    intro x y h
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · obtain ⟨⟨x, k, u⟩, hx', rfl⟩ := hx
      obtain ⟨⟨y, k', u'⟩, hy', rfl⟩ := hy
      rw [hHcol x k u hx', hHcol y k' u' hy'] at h
      obtain ⟨rfl, rfl, h3⟩ := hκi (by linarith [halfLineCoord_nonneg x])
        (by linarith [halfLineCoord_nonneg y]) h
      rw [halfLine_ext (show halfLineCoord x = halfLineCoord y by linarith)]
    · obtain ⟨⟨x, k, u⟩, hx', rfl⟩ := hx
      refine absurd ?_ hy
      rw [show H y = y by simp [H, hy], hHcol x k u hx'] at h
      refine ⟨_, ?_, h⟩
      show halfLineCoord (halfLineMk _) ≤ 4
      rw [halfLineCoord_mk_of_nonneg (by linarith [halfLineCoord_nonneg x])]
      linarith [show halfLineCoord x ≤ 4 from hx']
    · obtain ⟨⟨y, k, u⟩, hy', rfl⟩ := hy
      refine absurd ?_ hx
      rw [show H x = x by simp [H, hx], hHcol y k u hy'] at h
      refine ⟨_, ?_, h.symm⟩
      show halfLineCoord (halfLineMk _) ≤ 4
      rw [halfLineCoord_mk_of_nonneg (by linarith [halfLineCoord_nonneg y])]
      linarith [show halfLineCoord y ≤ 4 from hy']
    · rwa [show H x = x by simp [H, hx], show H y = y by simp [H, hy]] at h
  set R : Set P := (col '' {p | halfLineCoord p.1 < 2})ᶜ
  have hR : range H = R := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ ⟨⟨z, k, u⟩, hz, hzy⟩
      by_cases hy : y ∈ L
      · obtain ⟨⟨y, k', u'⟩, hy', rfl⟩ := hy
        rw [hHcol y k' u' hy'] at hzy
        have h' := congrArg (fun p => halfLineCoord p.1) (hcol.injective hzy)
        rw [halfLineCoord_mk_of_nonneg (by linarith [halfLineCoord_nonneg y])] at h'
        linarith [show halfLineCoord z < 2 from hz, halfLineCoord_nonneg y]
      · rw [show H y = y by simp [H, hy]] at hzy
        exact hy ⟨_, show halfLineCoord z ≤ 4 by linarith [show halfLineCoord z < 2 from hz], hzy⟩
    · intro hx
      by_cases hL : x ∈ L
      · obtain ⟨⟨y, k, u⟩, hy, rfl⟩ := hL
        have h2 : 2 ≤ halfLineCoord y := not_lt.1 fun h => hx ⟨_, h, rfl⟩
        refine ⟨col (halfLineMk (2 * (halfLineCoord y - 2)), (k, u)), ?_⟩
        have hc : halfLineCoord (halfLineMk (2 * (halfLineCoord y - 2))) =
            2 * (halfLineCoord y - 2) := halfLineCoord_mk_of_nonneg (by linarith)
        rw [hHcol _ k u (by rw [hc]; linarith [show halfLineCoord y ≤ 4 from hy]), hc]
        show col (halfLineMk (2 + 2 * (halfLineCoord y - 2) / 2), (k, u)) = _
        rw [show 2 + 2 * (halfLineCoord y - 2) / 2 = halfLineCoord y by ring, halfLineMk_coord]
      · exact ⟨x, by simp [H, hL]⟩
  have hRp : ∀ x ∈ R, IsPlanarAt x := fun x hx => by
    by_contra h
    obtain ⟨k, u, rfl⟩ := hcov x h
    refine hx ⟨(halfLineMk 0, (k, u)), ?_, hκ0 k u⟩
    show halfLineCoord (halfLineMk 0) < 2
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    norm_num
  have htype : IsOfType P 0 (a + 2 * b + m - 1 + 1) 0 := by rwa [Nat.sub_add_cancel (by omega)]
  obtain ⟨e₀⟩ := nonempty_homeomorph_of_isOfType
    (isOfType_axisComplement (a + 2 * b + m - 1))
    (show IsOfType {x : P // IsPlanarAt x} 0 0 (a + 2 * b + m - 1 + 1) from
      htype.setOf_isPlanarAt)
  let v : Canon.AxisPunctures.complement (a + 2 * b + m - 1) → P := fun z => e₀ z
  have hv : IsEmbedding v := IsEmbedding.subtypeVal.comp e₀.isEmbedding
  have hvR : v '' (v ⁻¹' R) = R := image_preimage_eq_of_subset fun x hx =>
    ⟨e₀.symm ⟨x, hRp x hx⟩, by simp [v]⟩
  have hRc : IsCompact R := hR ▸ isCompact_range hHc
  have hKc : IsCompact (v ⁻¹' R) := hv.isCompact_iff.2 (by rwa [hvR])
  have : CompactSpace ↥(v ⁻¹' R) := isCompact_iff_compactSpace.1 hKc
  have hKtype : IsOfType ↥(v ⁻¹' R) 0 (a + 2 * b + m - 1 + 1) 0 := by
    let r : ↥(v ⁻¹' R) → ↥R := fun z => ⟨v z, z.2⟩
    have hrs : Surjective r := fun x => by
      obtain ⟨z, hz, hzx⟩ := hvR.ge x.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
    let er : ↥(v ⁻¹' R) ≃ₜ ↥R := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective r
        ⟨fun x y h => Subtype.ext (hv.injective (congrArg Subtype.val h :)), hrs⟩)
      ((hv.continuous.comp continuous_subtype_val).subtype_mk _)
    exact htype.of_homeomorph (((hHc.isClosedEmbedding hHi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hR)).trans er.symm)
  let g : Canon.AxisPunctures.complement (a + 2 * b + m - 1) → X := q ∘ v
  have hgi : Injective g := fun z z' h =>
    hv.injective (hq1 _ _ (e₀ z).2 h)
  have hgK : g '' (v ⁻¹' R) = q '' R := by rw [image_comp, hvR]
  refine ⟨_, a, _, w, fun _ => s * Real.exp (-2), μ, g, v ⁻¹' R, _, hw, ?_,
    fun _ => by positivity,
    fun j => ⟨hμc j, hμflip j, fun z z' _ _ => hμinj j z z', fun ⟨u, t⟩ i => ?_, ?_⟩,
    hq.continuous.comp hv.continuous, hgi, fun z i => hqf _ i, hKc, hKtype, ?_, ?_⟩
  · rintro ⟨⟨j, u⟩, x⟩ i
    show W (eJ.symm j) (u, bandParam x) ≠ _
    rcases eJ.symm j with j | i' | i'
    · rw [(hWf j u _ (abs_bandParam_lt x)).2]
      exact hqf _ i
    · obtain ⟨c, hc, -⟩ := hWt i' u (bandParam x)
      exact hc.trans_ne (hqf _ i)
    · rcases le_or_gt 0 (bandParam x) with h | h
      · simp only [W, Wd, Sum.elim_inr, if_pos h]
        exact hqf _ i
      · simp only [W, Wd, Sum.elim_inr, if_neg h.not_ge]
        intro h'
        obtain ⟨-, h''⟩ := hψeq (hlt u h).le (by simpa using hs.le) h'
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hs (Real.exp_pos _)).ne')
          (Circle.coe_ne_zero u) h''
  · obtain ⟨u', hu, -⟩ := hμ j u t
    rw [hu]
    exact hqf _ i
  · -- the bands avoid the middles of the crosscaps
    rintro ⟨⟨i, v⟩, x⟩ ⟨u, t⟩ (ht : |t| < 3 / 4)
    show W (eJ.symm i) (v, bandParam x) ≠ _
    obtain ⟨u', hu, -⟩ := hμ j u t
    have hx := abs_bandParam_lt x
    generalize bandParam x = t' at hx
    generalize eJ.symm i = J
    rw [hu]
    intro h
    rcases J with j' | i' | i'
    · obtain ⟨h0, hf⟩ := hWf j' v t' hx
      rw [hf] at h
      linarith [(hglue h0.le (abs_nonneg t) h).1, (abs_lt.1 hx).1]
    · obtain ⟨c, hc, -⟩ := hWt i' v t'
      rw [show W (Sum.inr (Sum.inl i')) (v, t') = _ from hc] at h
      obtain ⟨-, ⟨h2, -⟩ | ⟨-, ⟨k, h4, -, -⟩ | ⟨k, d, -, h5, -⟩⟩⟩ :=
        hglue (abs_nonneg _) (abs_nonneg _) h
      · simp at h2
      · simp at h4
      · simp at h5
    · rcases le_or_gt 0 t' with h' | h'
      · rw [show W (Sum.inr (Sum.inr i')) (v, t') = q (κ (Sum.inr (Sum.inr i')) (v, t')) by
          simp [W, Wd, h']] at h
        obtain ⟨-, ⟨h2, -⟩ | ⟨-, ⟨k, h4, -, -⟩ | ⟨k, d, -, h5, -⟩⟩⟩ :=
          hglue h' (abs_nonneg _) h
        · simp at h2
        · simp at h4
        · simp at h5
      · simp only [W, Wd, Sum.elim_inr, if_neg h'.not_ge] at h
        exact hqball _ _ _ (hlt v h') h.symm
  · -- the pieces are disjoint
    have hsmall : ∀ z : ℂ, ‖z‖ ≤ s * Real.exp (-2) → ‖z‖ < s := fun z hz =>
      hz.trans_lt (mul_lt_of_lt_one_right hs (Real.exp_lt_one_iff.2 (by norm_num)))
    have hDq : ∀ i x, Disjoint (ψ i '' closedBall 0 (s * Real.exp (-2))) {q x} := fun i x => by
      rw [disjoint_singleton_right]
      rintro ⟨z, hz, h⟩
      exact hqball x i z (hsmall z (mem_closedBall_zero_iff.1 hz)) h.symm
    have hμR : ∀ j, Disjoint (μ j '' {z | |z.2| ≤ 1}) (q '' R) := fun j => by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨u, t⟩, ht, rfl⟩ ⟨x, hx, hxe⟩
      obtain ⟨u', hu, -⟩ := hμ j u t
      rw [hu] at hxe
      obtain rfl := hq1 _ _ (hRp x hx) hxe
      refine hx ⟨(halfLineMk |t|, (Sum.inl j, u')), ?_, rfl⟩
      show halfLineCoord (halfLineMk |t|) < 2
      rw [halfLineCoord_mk_of_nonneg (abs_nonneg _)]
      linarith [show |t| ≤ 1 from ht]
    have hDμ : ∀ i j, Disjoint (ψ i '' closedBall 0 (s * Real.exp (-2)))
        (μ j '' {z | |z.2| ≤ 1}) := fun i j => by
      refine disjoint_left.2 ?_
      rintro y hy ⟨⟨u, t⟩, -, rfl⟩
      obtain ⟨u', hu, -⟩ := hμ j u t
      exact disjoint_left.1 (hDq i _) hy hu
    have hDR : ∀ i, Disjoint (ψ i '' closedBall 0 (s * Real.exp (-2))) (q '' R) := fun i => by
      refine disjoint_left.2 ?_
      rintro y hy ⟨x, -, rfl⟩
      exact disjoint_left.1 (hDq i x) hy rfl
    rintro (i | j | u₁) (i' | j' | u₂) hcd <;> simp only [Sum.elim_inl, Sum.elim_inr, hgK]
    · have hle : closedBall (0 : ℂ) (s * Real.exp (-2)) ⊆ closedBall 0 s := fun z hz =>
        mem_closedBall_zero_iff.2 (hsmall z (mem_closedBall_zero_iff.1 hz)).le
      exact (hsd fun h => hcd (by rw [h])).mono (image_mono hle) (image_mono hle)
    · exact hDμ i j'
    · exact hDR i
    · exact (hDμ i' j).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨⟨u, t⟩, -, rfl⟩ ⟨⟨v', t'⟩, -, h⟩
      obtain ⟨u', hu, -⟩ := hμ j u t
      obtain ⟨v'', hv', -⟩ := hμ j' v' t'
      rw [hu, hv'] at h
      obtain ⟨-, ⟨h2, -⟩ | ⟨-, ⟨k, h4, h5, -⟩ | ⟨k, d, -, h5, -⟩⟩⟩ :=
        hglue (abs_nonneg _) (abs_nonneg _) h
      · exact hcd (by rw [Sum.inl_injective h2])
      · exact hcd (by rw [Sum.inl_injective h4, Sum.inl_injective h5])
      · exact Sum.inl_ne_inr h5
    · exact hμR j
    · exact (hDR i').symm
    · exact (hμR j').symm
    · exact absurd rfl hcd
  · -- they make up the complement of the open bands
    have hband : ∀ j u t, |t| < 2 → W j (u, t) ∈ w '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
      intro j u t ht
      obtain ⟨x, hx, rfl⟩ := exists_bandParam ht
      exact ⟨((eJ j, u), x), abs_lt.1 hx, by simp [w]⟩
    apply subset_antisymm
    · rintro y hy ⟨⟨⟨j, u⟩, x⟩, hx, rfl⟩
      have ht : |bandParam x| < 2 := (abs_bandParam_lt_two_iff x).2 (abs_lt.2 hx)
      revert hy
      show W (eJ.symm j) (u, bandParam x) ∈ _ → False
      generalize eJ.symm j = J
      generalize bandParam x = t at ht
      intro hy
      obtain ⟨c, hy⟩ := mem_iUnion.1 hy
      -- a band point is a collar point below height two, or a point of a punctured disc
      have hlow : (∃ k u' t₀, 0 ≤ t₀ ∧ t₀ < 2 ∧ (∀ i, k = Sum.inl i → 1 < t₀) ∧
          W J (u, t) = q (κ k (u', t₀))) ∨
          ∃ i z, s * Real.exp (-2) < ‖z‖ ∧ ‖z‖ < s ∧ W J (u, t) = ψ i z := by
        obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
        rcases J with j | i | i
        · exact Or.inl ⟨_, u, _, by linarith, by linarith, fun _ _ => by linarith,
            (hWf j u t (by linarith)).2⟩
        · obtain ⟨c, hc, -⟩ := hWt i u t
          exact Or.inl ⟨_, u, _, abs_nonneg t, ht, fun _ h => absurd h Sum.inr_ne_inl, hc⟩
        · rcases le_or_gt 0 t with h | h
          · exact Or.inl ⟨Sum.inr (Sum.inr i), u, t, h, ht2, fun _ h => absurd h Sum.inr_ne_inl,
              by simp [W, Wd, h]⟩
          · refine Or.inr ⟨i, _, ?_, hlt u h, by simp only [W, Wd, Sum.elim_inr, if_neg h.not_ge]⟩
            rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ht1) hs
      rcases hlow with ⟨k, u', t₀, h0, h2, hk, hW⟩ | ⟨i, z, hz1, hz2, hW⟩ <;> rw [hW] at hy <;>
        rcases c with i' | j' | u₀
      · obtain ⟨z, hz, h⟩ := hy
        exact hqball _ i' z ((mem_closedBall_zero_iff.1 hz).trans_lt
          (mul_lt_of_lt_one_right hs (Real.exp_lt_one_iff.2 (by norm_num)))) h.symm
      · obtain ⟨⟨v', t'⟩, ht', h⟩ := hy
        obtain ⟨v'', hv', -⟩ := hμ j' v' t'
        rw [hv'] at h
        obtain ⟨h1, ⟨h3, -⟩ | ⟨-, ⟨i₀, -, h5, -⟩ | ⟨i₀, d, h4, -, -⟩⟩⟩ :=
          hglue (abs_nonneg _) h0 h
        · linarith [hk j' h3.symm, show |t'| ≤ 1 from ht']
        · linarith [hk i₀ h5, show |t'| ≤ 1 from ht']
        · exact Sum.inl_ne_inr h4
      · simp only [Sum.elim_inr, hgK] at hy
        obtain ⟨x, hx, hxe⟩ := hy
        obtain rfl := hq1 _ _ (hRp x hx) hxe
        refine hx ⟨(halfLineMk t₀, (k, u')), ?_, rfl⟩
        show halfLineCoord (halfLineMk t₀) < 2
        rwa [halfLineCoord_mk_of_nonneg h0]
      · obtain ⟨z', hz', h⟩ := hy
        have hz'n := mem_closedBall_zero_iff.1 hz'
        obtain ⟨-, rfl⟩ := hψeq hz2.le (hz'n.trans ((hz1.trans hz2).le)) h.symm
        linarith
      · obtain ⟨⟨v', t'⟩, -, h⟩ := hy
        obtain ⟨v'', hv', -⟩ := hμ j' v' t'
        exact hqball _ i z hz2 (hv'.symm.trans h)
      · simp only [Sum.elim_inr, hgK] at hy
        obtain ⟨x, -, hxe⟩ := hy
        exact hqball x i z hz2 hxe
    · intro y hy
      by_cases hyb : y ∈ ⋃ i, ψ i '' ball 0 s
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hyb
        by_cases hz' : ‖z‖ ≤ s * Real.exp (-2)
        · exact mem_iUnion.2 ⟨Sum.inl i, z, mem_closedBall_zero_iff.2 hz', rfl⟩
        · refine absurd ?_ hy
          have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) (not_le.1 hz').le
          set t := Real.log (‖z‖ / s)
          have het : Real.exp t = ‖z‖ / s := Real.exp_log (by positivity)
          have ht0 : t < 0 := Real.log_neg (by positivity)
            ((div_lt_one hs).2 (mem_ball_zero_iff.1 hz))
          have ht2 : -2 < t := Real.exp_lt_exp.1 (by
            rw [het, lt_div_iff₀ hs]; linarith [not_le.1 hz'])
          let u : Circle := ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hz0.ne']⟩
          have hW : W (Sum.inr (Sum.inr i)) (u, t) = ψ i z := by
            simp only [W, Wd, Sum.elim_inr, if_neg ht0.not_ge, het]
            congr 1
            rw [mul_div_cancel₀ _ hs.ne']
            exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hz0.ne')
          exact hW ▸ hband _ u t (abs_lt.2 ⟨ht2, by linarith⟩)
      · obtain ⟨x, rfl⟩ : y ∈ range q := hrq ▸ hyb
        by_cases hx : x ∈ R
        · exact mem_iUnion.2 ⟨Sum.inr (Sum.inr ()), by
            simp only [Sum.elim_inr, hgK]; exact mem_image_of_mem q hx⟩
        · obtain ⟨⟨p, k, u⟩, hp, rfl⟩ : x ∈ col '' {p | halfLineCoord p.1 < 2} := not_not.1 hx
          set t := halfLineCoord p
          have hpk : col (p, (k, u)) = κ k (u, t) := by simp [κ, t]
          have ht0 : 0 ≤ t := halfLineCoord_nonneg p
          rw [hpk] at hy ⊢
          rcases k with j | ⟨i, c⟩ | i
          · by_cases ht1 : t ≤ 1
            · exact mem_iUnion.2 ⟨Sum.inr (Sum.inl j), (u, t),
                show |t| ≤ 1 by rwa [abs_of_nonneg ht0], by simp [μ, ht0]⟩
            · refine absurd ?_ hy
              have ht2 : t < 2 := hp
              have habs : |4 * (t - 3 / 2)| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
              have h := hband (Sum.inl j) u _ habs
              rwa [(hWf j u _ (by linarith)).2,
                show 3 / 2 + 4 * (t - 3 / 2) / 4 = t by ring] at h
          · refine absurd ?_ hy
            cases c
            · rcases ht0.lt_or_eq with h | h
              · have h' := hband (Sum.inr (Sum.inl i)) u (-t) (by rwa [abs_neg, abs_of_nonneg ht0])
                simpa [W, Wt, (neg_lt_zero.2 h).not_ge] using h'
              · have h' := hband (Sum.inr (Sum.inl i)) u 0 (by simp)
                have hg : q (κ (Sum.inr (Sum.inl (i, true))) (u, 0)) =
                    q (κ (Sum.inr (Sum.inl (i, false))) (u, 0)) := by
                  rw [hκ0, hκ0]
                  exact (hq.eq_iff _ _).2 (Or.inr (Or.inr ⟨i, true, u, rfl, rfl⟩))
                rw [← h, ← hg]
                simpa [W, Wt] using h'
            · have h' := hband (Sum.inr (Sum.inl i)) u t (by rwa [abs_of_nonneg ht0])
              simpa [W, Wt, ht0] using h'
          · refine absurd ?_ hy
            have h' := hband (Sum.inr (Sum.inr i)) u t (by rwa [abs_of_nonneg ht0])
            simpa [W, Wd, ht0] using h'

end Surface

end
