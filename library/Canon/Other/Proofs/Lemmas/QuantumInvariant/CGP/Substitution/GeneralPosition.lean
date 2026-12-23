import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlaneMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Moving curves off a graph and a column

A closed set covered by countably many curves is carried off a ribbon graph in a three-manifold
together with a whole column of a chart, when the graph meets the boundary of the column in the
middle plane only: the middle rectangle of the column and the coupons outside are shrunk off the
curves, the strands moved, and the column flattened onto its middle rectangle.

## Main results

* `Canon.exists_isIsotopicToIdIn_disjoint_squares`
* `Canon.EmbeddedRibbonGraph.exists_squares_column`
* `Canon.EmbeddedRibbonGraph.exists_isotopy_off_column_of_disjoint`
* `Canon.EmbeddedRibbonGraph.exists_isotopy_off_column`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.RibbonTangle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : Type*} [Countable ι] {k : ι → ℝ → M} {K : Set M}

/-- Disjoint embedded squares are carried off a closed set covered by countably many curves. -/
theorem exists_isIsotopicToIdIn_disjoint_squares {n : ℕ} (sq : Fin n → ℝ × ℝ → M)
    (hsm : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (sq c))
    (himm : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Injective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sq c) p))
    (hinj : InjOn (fun p : Fin n × (ℝ × ℝ) => sq p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1})
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) (hK : IsClosed K) (hKk : K ⊆ ⋃ j, range (k j)) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
      Disjoint (h '' ⋃ c, sq c '' Icc (0 : ℝ × ℝ) 1) K := by
  let T : EmbeddedRibbonGraph Unit (fun _ _ => Unit) (𝓡 3) M :=
    { numLoops := 0
      numEdges := 0
      numCoupons := n
      numEnds := 0
      loop := fun i => i.elim0
      edge := fun i => i.elim0
      coupon := sq
      loopColour := fun i => i.elim0
      edgeColour := fun i => i.elim0
      label := fun _ => ⟨[], [], ()⟩
      endpoint :=
        { toFun := fun p => p.1.elim0
          invFun := Sum.elim (fun q => q.2.elim (fun j => j.elim0) fun j => j.elim0) fun j =>
            j.elim0
          left_inv := fun p => p.1.elim0
          right_inv := by
            rintro (⟨c, j | j⟩ | j)
            exacts [j.elim0, j.elim0, j.elim0] }
      isFramedLinkBand := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      smooth_edge := fun i => i.elim0
      independent_edge := fun i => i.elim0
      smooth_coupon := hsm
      immersed_coupon := himm
      injOn_edge := fun p => p.1.elim0
      injOn_coupon := hinj
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun i => i.elim0
      end_notMem_coupon := fun i => i.elim0
      attached := fun i => i.elim0 }
  obtain ⟨h, hh, hd⟩ := T.exists_isIsotopicToIdIn_disjoint_image hk hK hKk isOpen_univ
    (subset_univ _)
  exact ⟨h, hh, hd.mono_left (image_mono subset_union_right)⟩

/-- A point near a box is a short way from it. -/
private lemma exists_mem_box {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) {μ : ℝ} (hμ : 0 ≤ μ)
    {x : Space} (hx : ∀ i, |x i| ≤ a i + μ) :
    ∃ y : Space, (∀ i, |y i| ≤ a i) ∧ dist x y ≤ 2 * μ := by
  refine ⟨!₂[max (-a 0) (min (a 0) (x 0)), max (-a 1) (min (a 1) (x 1)),
    max (-a 2) (min (a 2) (x 2))], fun i => ?_, ?_⟩
  · fin_cases i <;> simp [abs_le, ha]
  · have key : ∀ i, |x i - max (-a i) (min (a i) (x i))| ≤ μ := fun i => by
      have := abs_le.1 (hx i)
      rcases le_total (x i) (-a i) with h | h
      · rw [max_eq_left ((min_le_right _ _).trans h), abs_le]
        constructor <;> linarith
      rcases le_total (x i) (a i) with h' | h'
      · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]
        exact hμ
      · rw [min_eq_left h', max_eq_right (by linarith [ha i]), abs_le]
        constructor <;> linarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith),
      Fin.sum_univ_three]
    have h0 := key 0
    have h1 := key 1
    have h2 := key 2
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at *
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    nlinarith [abs_nonneg (x 0 - max (-a 0) (min (a 0) (x 0))),
      abs_nonneg (x 1 - max (-a 1) (min (a 1) (x 1))),
      abs_nonneg (x 2 - max (-a 2) (min (a 2) (x 2)))]

/-- Squeezing the third coordinate does not increase it. -/
private lemma abs_boxSqueeze_two_le {a b : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : Space) : |boxSqueeze 2 0 a b t x 2| ≤ |x 2| := by
  rw [boxSqueeze_apply_self, PiLp.zero_apply, zero_add, sub_zero, sub_zero, Skein.squeezeFun,
    abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
  have h1 := boxCutoff_mem (j := 2) (a := a) (b := b) x
  have h2 := evenCutoff_mem (a 2) (b 2) (x 2)
  have h3 : t * boxCutoff 2 a b x * evenCutoff (a 2) (b 2) (x 2) ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ ht' h1.1 h1.2) h2.1 h2.2
  constructor <;> nlinarith [mul_nonneg (mul_nonneg ht h1.1) h2.1]

/-- The middle rectangle of a column, parametrised by the unit square. -/
private def middle (δ : ℝ) (p : ℝ × ℝ) : Space :=
  !₂[2 * p.1 - 1, (1 + δ) * (2 * p.2 - 1), 0]

private lemma hasFDerivAt_middle (δ : ℝ) (p : ℝ × ℝ) :
    ∃ A : ℝ × ℝ →L[ℝ] Space, HasFDerivAt (middle δ) A p ∧
      ∀ v, A v = !₂[2 * v.1, (1 + δ) * (2 * v.2), 0] := by
  have hsm : ContDiff ℝ ∞ (middle δ) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [middle] <;> fun_prop
  refine ⟨_, (hsm.differentiable (by simp) p).hasFDerivAt, fun v => ?_⟩
  ext i
  rw [← show fderiv ℝ (fun q => middle δ q i) p v = fderiv ℝ (middle δ) p v i from
    DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
      (hsm.differentiable (by simp) p).hasFDerivAt).fderiv v]
  have e0 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.1 - 1) ((2 : ℝ) • .fst ℝ ℝ ℝ) p :=
    ((hasFDerivAt_fst).const_mul 2).sub_const 1
  have e1 : HasFDerivAt (fun q : ℝ × ℝ => (1 + δ) * (2 * q.2 - 1))
      ((1 + δ) • (2 : ℝ) • .snd ℝ ℝ ℝ) p :=
    (((hasFDerivAt_snd).const_mul 2).sub_const 1).const_mul _
  fin_cases i <;> simp [middle, e0.fderiv, e1.fderiv]

namespace EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) {o : ManifoldOrientation (𝓡 3) M}

omit [SigmaCompactSpace M] in
/-- A closed set that misses the graph outside a column and the middle rectangle of the column
is moved off the graph and the column by an isotopy that rests on a given closed set off both. -/
theorem exists_isotopy_off_column_of_disjoint {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    {δ : ℝ} (hδ : 0 < δ)
    (hside : ∀ x ∈ columnBox (-(1 + δ)) (1 + δ), φ x ∈ T.image →
      (|x 0| < 1 ∧ |x 1| < 1 + δ ∧ |x 2| < 1) ∨ x 2 = 0)
    (hK : IsClosed K) (hT : ∀ w ∈ T.image, w ∉ φ '' columnBox (-(1 + δ)) (1 + δ) → w ∉ K)
    (hP : ∀ x ∈ columnBox (-(1 + δ)) (1 + δ), x 2 = 0 → φ x ∉ K) {F : Set M} (hF : IsClosed F)
    (hFT : Disjoint (T.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ)) F) :
    ∃ D, IsIsotopicToIdIn (𝓡 3) Fᶜ D ∧
      Disjoint (T.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ)) (D '' K) := by
  classical
  set C := columnBox (-(1 + δ)) (1 + δ)
  set a : Fin 3 → ℝ := ![1, 1 + δ, 1] with ha_def
  have ha : ∀ i, 0 ≤ a i := fun i => by fin_cases i <;> simp [a] <;> linarith
  have hC : ∀ x : Space, x ∈ C ↔ ∀ i, |x i| ≤ a i := fun x => by
    refine ⟨fun hx i => ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨h0, h2, h1⟩ := hx
      fin_cases i
      exacts [h0, abs_le.2 h1, h2]
    exacts [hx 0, hx 2, abs_le.1 (hx 1)]
  set O : Set Space := φ ⁻¹' Kᶜ
  have hO : IsOpen O := hK.isOpen_compl.preimage hφ.1.continuous
  set P : Set Space := {x | x ∈ C ∧ x 2 = 0}
  have hPO : P ⊆ O := fun x hx => hP x hx.1 hx.2
  have hCc : IsCompact C := by
    rw [show C = {x : Space | ∀ i, |x i| ≤ a i} from Set.ext hC]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := (0 : Space))
      (r := 3 + δ)).subset fun x hx => ?_)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith),
        Fin.sum_univ_three]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp [a] at h0 h1 h2
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), abs_nonneg (x 0), abs_nonneg (x 1),
        abs_nonneg (x 2)]
  have hPc : IsCompact P := hCc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨ρ, hρ, hρO⟩ := hPc.exists_cthickening_subset_open hO hPO
  set η := min (ρ / 4) (1 / 2)
  have hη : 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ρ / 4 :=
    ⟨lt_min (by linarith) one_half_pos, min_le_right _ _, min_le_left _ _⟩
  set U : Set Space := ({x | |x 0| < 1 ∧ |x 1| < 1 + δ ∧ |x 2| < 1} ∪
    (φ ⁻¹' T.image ∩ {x | η ≤ |x 2|})ᶜ) ∩ φ ⁻¹' Fᶜ
  have hU : IsOpen U := by
    have hi : ∀ (i : Fin 3) (c : ℝ), IsOpen {x : Space | |x i| < c} := fun i c =>
      isOpen_lt (by fun_prop) continuous_const
    refine (IsOpen.union ((hi 0 1).inter ((hi 1 (1 + δ)).inter (hi 2 1))) ?_).inter
      (hF.isOpen_compl.preimage hφ.1.continuous)
    exact ((T.isCompact_image.isClosed.preimage hφ.1.continuous).inter
      (isClosed_le continuous_const (by fun_prop))).isOpen_compl
  obtain ⟨ρ', hρ', hρU⟩ := hCc.exists_cthickening_subset_open hU fun x hx => by
    refine ⟨?_, disjoint_left.1 hFT (.inr (mem_image_of_mem φ hx))⟩
    by_cases hm : φ x ∈ T.image
    · rcases hside x hx hm with h | h
      · exact .inl h
      · exact .inr fun h' => by
          have h'' : η ≤ |x 2| := h'.2
          rw [h, abs_zero] at h''
          linarith [hη.1]
    · exact .inr fun h' => hm h'.1
  set μ := min (ρ' / 2) (ρ / 4)
  have hμ : 0 < μ ∧ μ ≤ ρ' / 2 ∧ μ ≤ ρ / 4 :=
    ⟨lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  set b : Fin 3 → ℝ := fun i => a i + μ
  have hab : ∀ i, 0 ≤ a i ∧ a i < b i := fun i => ⟨ha i, by simp [b]; linarith [hμ.1]⟩
  set g := boxSqueeze 2 0 a b (1 - η)
  -- points near the rectangle
  have hflat : ∀ y : Space, |y 0| ≤ 1 + μ → |y 1| ≤ 1 + δ + μ → |y 2| ≤ η → y ∈ O := by
    intro y h0 h1 h2
    obtain ⟨z, hz, hzy⟩ := exists_mem_box (a := ![1, 1 + δ, 0])
      (fun i => by fin_cases i <;> simp <;> linarith) (le_max_left μ η |>.trans' hμ.1.le)
      (x := y) fun i => by
        fin_cases i
        exacts [h0.trans (by simp), h1.trans (by simp),
          h2.trans (by simp)]
    refine hρO (mem_cthickening_of_dist_le y z ρ P ⟨(hC z).2 fun i => (hz i).trans ?_, ?_⟩
      (hzy.trans ?_))
    · fin_cases i <;> simp [a]
    · simpa using hz 2
    · rcases max_cases μ η with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hgC : ∀ x ∈ C, g x ∈ O := fun x hx => by
    have hx' := (hC x).1 hx
    refine hflat _ ?_ ?_ ?_
    · rw [boxSqueeze_apply_ne (by decide)]
      exact le_trans (hx' 0) (by simp [a]; linarith [hμ.1])
    · rw [boxSqueeze_apply_ne (by decide)]
      exact le_trans (hx' 1) (by simp [a]; linarith [hμ.1])
    · rw [boxSqueeze_apply_of_inner hab fun i => by simpa using hx' i]
      simp only [PiLp.zero_apply, zero_add, sub_zero, sub_sub_cancel, abs_mul, abs_of_pos hη.1]
      exact mul_le_of_le_one_right hη.1.le (by simpa [a] using hx' 2)
  have hgT : ∀ x, φ x ∈ T.image → g x ∈ O := fun x hx => by
    by_cases hxC : x ∈ C
    · exact hgC x hxC
    by_cases hb : ∀ i, |x i| < b i
    · have hxU : x ∈ U := by
        obtain ⟨z, hz, hzx⟩ := exists_mem_box ha hμ.1.le (x := x) fun i => (hb i).le
        exact hρU (mem_cthickening_of_dist_le x z ρ' C ((hC z).2 hz)
          (hzx.trans (by linarith [hμ.2.1])))
      rcases hxU.1 with h | h
      · exact absurd ((hC x).2 fun i => by
            fin_cases i <;> simp [a] <;> linarith [h.1, h.2.1, h.2.2])
          hxC
      · have hx2 : |x 2| < η := lt_of_not_ge fun h' => h ⟨hx, h'⟩
        refine hflat _ ?_ ?_ ((abs_boxSqueeze_two_le (by linarith [hη.2.1]) (by linarith [hη.1])
          x).trans hx2.le)
        · rw [boxSqueeze_apply_ne (by decide)]
          exact le_trans (hb 0).le (by simp [b, a])
        · rw [boxSqueeze_apply_ne (by decide)]
          exact le_trans (hb 1).le (by simp [b, a])
    · simp only [not_forall, not_lt] at hb
      obtain ⟨i, hi⟩ := hb
      rw [show g x = x from boxSqueeze_eq_self hab (by simpa using hi)]
      exact hT _ hx fun hm => hxC (hφ.1.injective.mem_set_image.1 hm)
  have hbox : {x : Space | ∀ i, |x i - (0 : Space) i| ≤ b i} ⊆ U := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := exists_mem_box ha hμ.1.le (x := x) fun i => by simpa using hx i
    exact hρU (mem_cthickening_of_dist_le x z ρ' C ((hC z).2 hz)
      (hzx.trans (by linarith [hμ.2.1])))
  obtain ⟨G, hG, hGf⟩ := (isIsotopicToIdIn_boxSqueeze hab (by linarith [hη.2.1])
    (by linarith [hη.1]) hbox : IsIsotopicToIdIn (𝓡 3) U g).exists_push hU
      (fun x _ => isLocalDiffeomorphAt_of_injOn isOpen_univ hφ.2.1.contMDiffOn
        hφ.1.injective.injOn (fun y _ => hφ.bijective_mfderiv y) trivial) (hφ.1.injective.injOn)
  have hGF : IsIsotopicToIdIn (𝓡 3) Fᶜ G := hG.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2)
  have hGg : ∀ x, G (φ x) = φ (g x) := fun x => by
    by_cases hx : x ∈ U
    · exact hGf x hx
    · obtain ⟨i, hi⟩ := not_forall.1 fun hall => hx (hbox hall)
      rw [hG.apply_of_notMem fun hm => hx (hφ.1.injective.mem_set_image.1 hm),
        show g x = x from boxSqueeze_eq_self hab (le_of_not_ge hi)]
  obtain ⟨D, hD, -, hr⟩ := hGF.exists_inverse
  refine ⟨D, hD, disjoint_left.2 ?_⟩
  rintro y hy ⟨z, hz, rfl⟩
  have key : G (D z) ∉ K := by
    by_cases hwr : D z ∈ range φ
    · obtain ⟨x, hx⟩ := hwr
      rw [← hx, hGg x]
      rcases hy with hy | ⟨x', hx', e⟩
      · exact hgT x (hx ▸ hy)
      · exact hgC x (hφ.1.injective (e.trans hx.symm) ▸ hx')
    · rw [hG.apply_of_notMem fun hm => hwr (image_subset_range _ _ hm)]
      rcases hy with hy | ⟨x, -, e⟩
      · exact hT _ hy fun hm => hwr (image_subset_range _ _ hm)
      · exact absurd ⟨x, e⟩ hwr
  exact key ((hr z).symm ▸ hz)

omit [T2Space M] [SigmaCompactSpace M] in
/-- Disjoint embedded squares cover the middle rectangle of a column and, of a graph, the coupons
off the column, and nothing else. -/
theorem exists_squares_column {φ : Space → M} (hφ : IsPositiveEmbedding o φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (sq : Fin n → ℝ × ℝ → M),
      (∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (sq c)) ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        Injective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sq c) p)) ∧
      InjOn (fun p : Fin n × (ℝ × ℝ) => sq p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1} ∧
      (∀ c, Disjoint (T.coupon c '' Icc 0 1) (φ '' columnBox (-(1 + δ)) (1 + δ)) →
        T.coupon c '' Icc 0 1 ⊆ ⋃ i, sq i '' Icc (0 : ℝ × ℝ) 1) ∧
      (∀ x ∈ columnBox (-(1 + δ)) (1 + δ), x 2 = 0 → φ x ∈ ⋃ i, sq i '' Icc (0 : ℝ × ℝ) 1) ∧
      (⋃ i, sq i '' Icc (0 : ℝ × ℝ) 1) ⊆ T.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ) := by
  classical
  set C := columnBox (-(1 + δ)) (1 + δ)
  have hmid : ∀ p, middle δ p ∈ C ↔ p ∈ Icc (0 : ℝ × ℝ) 1 := fun p => by
    have e : ∀ u : ℝ, -(1 + δ) ≤ (1 + δ) * u ∧ (1 + δ) * u ≤ 1 + δ ↔ -1 ≤ u ∧ u ≤ 1 := fun u => by
      constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]
    simp only [C, columnBox, middle, mem_ofPred_eq, mem_Icc, abs_le, e, Prod.le_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Prod.fst_zero,
      Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    constructor <;> intro h
    · obtain ⟨⟨h0, h0'⟩, -, h1, h1'⟩ := h
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨⟨h0, h1⟩, h0', h1'⟩ := h
      exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  -- the squares
  set e := (Fintype.equivFin ({c // Disjoint (T.coupon c '' Icc 0 1) (φ '' C)} ⊕ Unit)).symm
  let sq' : {c // Disjoint (T.coupon c '' Icc 0 1) (φ '' C)} ⊕ Unit → ℝ × ℝ → M :=
    Sum.elim (fun c => T.coupon c.1) fun _ => φ ∘ middle δ
  have hmid' : ContDiff ℝ ∞ (middle δ) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [middle] <;> fun_prop
  refine ⟨_, fun c => sq' (e c),
    fun c => by
      beta_reduce
      rcases e c with c | u
      exacts [T.smooth_coupon c.1, hφ.2.1.comp hmid'.contMDiff],
    fun c p hp => by
      beta_reduce
      rcases e c with c | u
      · exact T.immersed_coupon c.1 p hp
      · obtain ⟨A, hA, hAv⟩ := hasFDerivAt_middle δ p
        show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (φ ∘ middle δ) p)
        rw [mfderiv_comp p (hφ.2.1.mdifferentiable (by simp) _)
          (hA.differentiableAt.mdifferentiableAt)]
        refine (hφ.bijective_mfderiv _).injective.comp ?_
        rw [mfderiv_eq_fderiv, hA.fderiv]
        intro v w hvw
        replace hvw := (hAv v).symm.trans (hvw.trans (hAv w))
        have h0 := congrArg (fun z : Space => z 0) hvw
        have h1 := congrArg (fun z : Space => z 1) hvw
        simp at h0 h1
        exact Prod.ext h0 (h1.resolve_right (by linarith)),
    by
      rintro ⟨c, p⟩ hp ⟨c', p'⟩ hp' hpp
      simp only [mem_ofPred_eq] at hp hp'
      rcases hc : e c with b | u <;> rcases hc' : e c' with b' | u' <;>
        simp only [sq', hc, hc', Sum.elim_inl, Sum.elim_inr, comp_apply] at hpp
      · obtain ⟨hb, rfl⟩ := Prod.mk.inj (T.injOn_coupon (x₁ := (b.1, p)) (x₂ := (b'.1, p'))
          hp hp' hpp)
        exact Prod.ext (e.injective (by rw [hc, hc', Subtype.ext hb])) rfl
      · exact absurd ⟨_, (hmid p').2 hp', hpp.symm⟩
          (disjoint_left.1 b.2 (mem_image_of_mem _ hp))
      · exact absurd ⟨_, (hmid p).2 hp, hpp⟩ (disjoint_left.1 b'.2 (mem_image_of_mem _ hp'))
      · refine Prod.ext (e.injective (by rw [hc, hc'])) ?_
        have h := hφ.1.injective hpp
        have h0 := congrArg (fun z : Space => z 0) h
        have h1 := congrArg (fun z : Space => z 1) h
        simp [middle] at h0 h1
        exact Prod.ext (by linarith) (h1.resolve_right (by linarith)),
    fun c hc => ?_, fun x hx hx2 => ?_, iUnion_subset fun i => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨e.symm (.inl ⟨c, hc⟩), p, hp, by simp [sq']⟩
  · refine mem_iUnion.2 ⟨e.symm (.inr ()), ((x 0 + 1) / 2, (x 1 / (1 + δ) + 1) / 2), ?_⟩
    have e' : middle δ ((x 0 + 1) / 2, (x 1 / (1 + δ) + 1) / 2) = x := by
      ext i
      fin_cases i <;> simp [middle, hx2] <;> field_simp <;> ring
    exact ⟨(hmid _).1 (e'.symm ▸ hx), by simp [sq', e']⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases hc : e i with c | u
    · exact .inl (.inr (mem_iUnion.2 ⟨c.1, p, hp, by simp [sq', hc]⟩))
    · exact .inr ⟨_, (hmid p).2 hp, by simp [sq', hc]⟩

/-- **General position off a column.** If a graph meets the boundary of a column of a chart in the
middle plane only and each of its coupons lies inside or outside the column, then a closed set
covered by countably many curves is moved off the graph and the whole column by an isotopy. -/
theorem exists_isotopy_off_column {φ : Space → M} (hφ : IsPositiveEmbedding o φ) {δ : ℝ}
    (hδ : 0 < δ)
    (hside : ∀ x ∈ columnBox (-(1 + δ)) (1 + δ), φ x ∈ T.image →
      (|x 0| < 1 ∧ |x 1| < 1 + δ ∧ |x 2| < 1) ∨ x 2 = 0)
    (hcoupon : ∀ c, Disjoint (T.coupon c '' Icc 0 1) (φ '' columnBox (-(1 + δ)) (1 + δ)) ∨
      T.coupon c '' Icc 0 1 ⊆ φ '' columnBox (-(1 + δ)) (1 + δ))
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) (hK : IsClosed K) (hKk : K ⊆ ⋃ j, range (k j)) :
    ∃ D, IsIsotopicToIdIn (𝓡 3) univ D ∧
      Disjoint (T.image ∪ φ '' columnBox (-(1 + δ)) (1 + δ)) (D '' K) := by
  classical
  set C := columnBox (-(1 + δ)) (1 + δ)
  obtain ⟨n, sq, hsm, himm, hinj, hout, hmiddle', -⟩ := T.exists_squares_column hφ hδ
  obtain ⟨h₁, hh₁, hd₁⟩ := exists_isIsotopicToIdIn_disjoint_squares sq hsm himm hinj hk hK hKk
  set B := ⋃ c, sq c '' Icc (0 : ℝ × ℝ) 1
  have hBc : IsCompact B := isCompact_iUnion fun c => isCompact_Icc.image (hsm c).continuous
  obtain ⟨h₂, hh₂, hd₂⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hK hKk
    (γ := fun e => h₁ ∘ T.curve e) (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1)
    (fun e => hh₁.contMDiff.comp_contMDiffOn (by
      rcases e with i | i
      · exact (T.isFramedLinkBand.contMDiff_proj i).contMDiffOn
      · exact (Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn (T.smooth_edge i)))
    (hBc.image hh₁.contMDiff.continuous) hd₁ isOpen_univ fun _ => subset_univ _
  set h := h₂ ∘ h₁
  have hh : IsIsotopicToIdIn (𝓡 3) univ h := hh₂.comp hh₁
  have hoff : ∀ w ∈ T.image, w ∉ φ '' C → h w ∉ K := fun w hw hwC hm => by
    refine disjoint_left.1 hd₂ (mem_image_of_mem h₂ ?_) hm
    rcases hw with hw | hw
    · obtain ⟨s, t, ht, hst⟩ := mem_iUnion.1 hw
      obtain ⟨u, hu, htu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, T.curve s t = T.curve s u := by
        rcases s with i | i
        · obtain ⟨u, hu, hts⟩ :=
            Periodic.exists_mem_Ico₀ (T.isFramedLinkBand.periodic i) one_pos t
          exact ⟨u, Ico_subset_Icc_self hu, congrArg (fun q => q.proj) hts⟩
        · exact ⟨t, ht, rfl⟩
      exact .inr (mem_iUnion.2 ⟨s, u, hu, congrArg h₁ (htu.symm.trans hst)⟩)
    · obtain ⟨c, p, hp, hcp⟩ := mem_iUnion.1 hw
      rcases hcoupon c with hc | hc
      · exact .inl ⟨_, hout c hc ⟨p, hp, rfl⟩, congrArg h₁ hcp⟩
      · exact absurd (hcp ▸ hc ⟨p, hp, rfl⟩) hwC
  have hmiddle : ∀ x ∈ C, x 2 = 0 → h (φ x) ∉ K := fun x hxC hx hm =>
    disjoint_left.1 hd₂ (mem_image_of_mem h₂ (.inl ⟨φ x, hmiddle' x hxC hx, rfl⟩)) hm
  obtain ⟨D₀, hD₀, hl, hr⟩ := hh.exists_inverse
  have himg : D₀ '' K = h ⁻¹' K := Set.ext fun y => ⟨fun ⟨z, hz, e⟩ => by
    rw [mem_preimage, ← e, show h (D₀ z) = z from hr z]
    exact hz, fun hy => ⟨h y, hy, hl y⟩⟩
  obtain ⟨D, hD, hd⟩ := T.exists_isotopy_off_column_of_disjoint hφ hδ hside
    (hK.preimage hh.contMDiff.continuous) hoff hmiddle isClosed_empty (disjoint_empty _)
  refine ⟨D ∘ D₀, (hD.mono (subset_univ _)).comp hD₀, ?_⟩
  rwa [image_comp, himg]

end EmbeddedRibbonGraph

end Canon

end
