/-
The pieces of `R(γ)` of the thickened pants and irreducibility.
-/
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Topology.BorsukUlam
import Canon.Sutured.Models.ThickPants.Sutures

/-!
# The faces of the thickened pants

`R(γ)` has five pieces: the two pairs of pants, which project onto a plane domain with two holes,
and the three bands, which are annuli.  So `χ₋(R(γ)) = 2` and no component is a sphere.  The
complement of the interior of the thickened pants in three-space is connected and unbounded, so
the manifold is irreducible.

## Main results

* `Sutured.ThickPants.isIrreducible`
* `Sutured.ThickPants.hasChiMinus_surfaceR`
* `Sutured.ThickPants.not_sphere_component`
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Metric

noncomputable section

namespace Sutured

namespace ThickPants

open Shell (Space)

theorem level_congr {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (i : Fin 3) :
    level i x = level i y := by
  simp [level, distSq, h0, h1]

theorem total_le_total {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 ^ 2 ≤ y 2 ^ 2) : total x ≤ total y := by
  simp only [total, level_congr h0 h1]
  linarith

theorem compl_interior_carrier : (interior carrier)ᶜ = {x : Space | 1 ≤ total x} := by
  ext x
  rw [mem_compl_iff, mem_ofPred_eq]
  constructor
  · intro h
    have : ¬ 0 < gauge x := fun h' => h (mem_interior_of_pos h')
    simpa [gauge] using this
  · intro h hx
    have h' : gauge x = 0 :=
      le_antisymm (by simp only [gauge]; linarith) (interior_subset hx : x ∈ carrier)
    obtain ⟨v, hv⟩ := exists_fderiv_gauge_ne_zero h'
    have hmin : IsLocalMin gauge x := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
      rw [h']
      exact hy
    exact hv (by rw [hmin.fderiv_eq_zero]; rfl)

theorem one_le_total_six (a : ℝ) : 1 ≤ total (!₂[6, 0, a] : Space) := by
  refine le_trans ?_ (sq_add_wall_le_total 0 _)
  have h : 1 ≤ wall (level 0 (!₂[6, 0, a] : Space)) :=
    wall_half ▸ monotone_wall (by norm_num [level_zero_eq])
  have h2 := sq_nonneg ((!₂[6, 0, a] : Space) 2)
  linarith

theorem one_le_total_of_sq {x : Space} (h : 1 ≤ x 2 ^ 2) : 1 ≤ total x :=
  h.trans ((le_add_of_nonneg_right (wall_nonneg _)).trans (sq_add_wall_le_total 0 x))

theorem isPreconnected_one_le_total : IsPreconnected {x : Space | 1 ≤ total x} := by
  refine isPreconnected_of_forall (!₂[6, 0, 0] : Space) fun y hy => ?_
  set a : ℝ := if 0 ≤ y 2 then y 2 + 1 else y 2 - 1 with ha
  set q : Space := !₂[y 0, y 1, a]
  set r : Space := !₂[6, 0, a]
  refine ⟨segment ℝ y q ∪ segment ℝ q r ∪ segment ℝ r !₂[6, 0, 0], ?_,
    Or.inr (right_mem_segment ℝ _ _), Or.inl (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
  · rintro _ ((⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩) | ⟨s, t, hs, ht, hst, rfl⟩)
    · refine hy.trans (total_le_total ?_ ?_ ?_)
      · simp [q, ← add_mul, hst]
      · simp [q, ← add_mul, hst]
      · simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        show _ ≤ (s * y 2 + t * a) ^ 2
        have e : s = 1 - t := by linarith
        rcases le_or_gt 0 (y 2) with h | h
        · rw [ha, if_pos h, e]
          nlinarith
        · rw [ha, if_neg h.not_ge, e]
          nlinarith
    · refine one_le_total_of_sq ?_
      have h1 : 1 ≤ a ^ 2 := by
        rcases le_or_gt 0 (y 2) with h | h
        · rw [ha, if_pos h]; nlinarith
        · rw [ha, if_neg h.not_ge]; nlinarith
      simpa [q, r, ← add_mul, hst] using h1
    · refine le_trans ?_ (total_le_total (x := (!₂[6, 0, 0] : Space)) ?_ ?_ ?_)
      · exact one_le_total_six 0
      · simp [r, ← add_mul, hst]
      · simp [r]
      · simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simpa using sq_nonneg (s * a)
  · exact ((convex_segment y q).isPreconnected.union q (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (convex_segment q r).isPreconnected).union r
      (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _)
      (convex_segment r _).isPreconnected

theorem not_isCompact_one_le_total : ¬ IsCompact {x : Space | 1 ≤ total x} := by
  intro h
  have hi := h.image (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous
  have he : (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) '' {x : Space | 1 ≤ total x} =
      univ :=
    eq_univ_of_forall fun a => ⟨!₂[6, 0, a], one_le_total_six a, by simp⟩
  exact noncompact_univ ℝ (he ▸ hi)

/-- The thickened pants are irreducible. -/
theorem isIrreducible : Manifold3.IsIrreducible ThickPants := fun c hc =>
  Manifold3.forall_bicollar_exists_ball_subset (A := carrier) (F := Space) rfl
    (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩)
    (compl_interior_carrier ▸ isPreconnected_one_le_total)
    (compl_interior_carrier ▸ not_isCompact_one_le_total)
    (fun _ h => Manifold3.exists_ball_of_bicollar_euclidean h) c hc

/-- The horizontal coordinates of a point. -/
def flat (p : ThickPants) : ℂ := ⟨p.val 0, p.val 1⟩

theorem continuous_val_apply (j : Fin 3) : Continuous fun p : ThickPants => p.val j :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp continuous_val

theorem continuous_flat : Continuous flat :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_val_apply 0).prodMk (continuous_val_apply 1))

theorem fromCentre_eq (i : Fin 3) (p : ThickPants) : fromCentre i p.val = flat p - centre i := by
  apply Complex.ext <;> simp [fromCentre, flat]

theorem norm_fromCentre_eq_wallRadius (i : Fin 3) (x : Space) :
    ‖fromCentre i x‖ = wallRadius i (level i x) := by
  rw [norm_fromCentre, distSq_eq, wallRadius]

theorem level_zero_le_iff {x : Space} {l : ℝ} (h0 : 0 ≤ l) :
    level 0 x ≤ l ↔ ‖fromCentre 0 x‖ ≤ wallRadius 0 l := by
  rw [norm_fromCentre, distSq_eq, wallRadius, Real.sqrt_le_sqrt_iff]
  · simp [rate, base]
  · simp [base, rate]; linarith

theorem level_le_iff {i : Fin 3} (hi : i ≠ 0) {x : Space} {l : ℝ} :
    level i x ≤ l ↔ wallRadius i l ≤ ‖fromCentre i x‖ := by
  rw [norm_fromCentre, wallRadius, Real.sqrt_le_sqrt_iff (by unfold distSq; positivity),
    distSq_eq]
  fin_cases i <;> simp [rate, base] at hi ⊢ <;> constructor <;> intro <;> linarith

theorem plusLevel_pos : 0 < plusLevel := by linarith [plusLevel_mem.1]

theorem minusLevel_pos : 0 < minusLevel := by linarith [minusLevel_mem.1]

theorem minusLevel_lt_half : minusLevel < 1 / 2 := by linarith [minusLevel_mem.2]

theorem plusLevel_lt_half : plusLevel < 1 / 2 := by linarith [plusLevel_mem.2]

/-- The outer radius of the pairs of pants. -/
def outer : ℝ := wallRadius 0 plusLevel

/-- The radius of the two holes of the pairs of pants. -/
def inner : ℝ := wallRadius 1 plusLevel

theorem wallRadius_two (l : ℝ) : wallRadius 2 l = wallRadius 1 l := by
  simp [wallRadius, base, rate]

theorem outer_bounds : 4 ≤ outer ∧ outer < 5 := by
  have h := plusLevel_mem
  have e : outer = Real.sqrt (16 + 20 * plusLevel) := by simp [outer, wallRadius, base, rate]
  rw [e]
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [h.1]),
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [h.2])⟩

theorem inner_bounds : 1 ≤ inner ∧ inner < 3 / 2 := by
  have h := plusLevel_mem
  have e : inner = Real.sqrt (9 / 4 + (-2) * plusLevel) := by simp [inner, wallRadius, base, rate]
  rw [e]
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [h.2]),
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [h.1])⟩

/-- The plane domain below the two pairs of pants. -/
def planarPants : Set ℂ := {z | ‖z‖ ≤ outer ∧ inner ≤ ‖z - 2‖ ∧ inner ≤ ‖z + 2‖}

theorem levels_le_iff (x : Space) :
    (∀ i, level i x ≤ plusLevel) ↔ (⟨x 0, x 1⟩ : ℂ) ∈ planarPants := by
  have e0 : fromCentre 0 x = ⟨x 0, x 1⟩ := by apply Complex.ext <;> simp [fromCentre, centre]
  have e1 : fromCentre 1 x = (⟨x 0, x 1⟩ : ℂ) - 2 := by
    apply Complex.ext <;> simp [fromCentre, centre]
  have e2 : fromCentre 2 x = (⟨x 0, x 1⟩ : ℂ) + 2 := by
    apply Complex.ext <;> simp [fromCentre, centre]
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  show level 0 x ≤ _ ∧ level 1 x ≤ _ ∧ level 2 x ≤ _ ↔ _
  rw [level_zero_le_iff plusLevel_pos.le, level_le_iff (by decide), level_le_iff (by decide),
    wallRadius_two, e0, e1, e2]
  rfl

/-- The sign of the height of a pair of pants. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  unfold sign; cases b <;> norm_num

/-- The five pieces of `R(γ)`. -/
def piece : Bool ⊕ Fin 3 → Set ThickPants
  | Sum.inl b => {p | p ∈ (𝓡∂ 3).boundary ThickPants ∧ topLevel p ≤ plusLevel ∧
      0 ≤ sign b * p.val 2}
  | Sum.inr i => {p | p ∈ (𝓡∂ 3).boundary ThickPants ∧ minusLevel ≤ level i p.val}

theorem isClosed_piece : ∀ k, IsClosed (piece k)
  | Sum.inl b => ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).inter
      ((isClosed_le continuous_topLevel continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (continuous_val_apply 2))))
  | Sum.inr i => ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).inter
      (isClosed_le continuous_const ((continuous_level i).comp continuous_val))

theorem wall_sum_lt_one {x : Space} (h : ∀ i, level i x ≤ plusLevel) :
    total x - x 2 ^ 2 < 1 := by
  by_cases hp : ∃ i, 0 < level i x
  · obtain ⟨i, hi⟩ := hp
    rw [total_eq_of_level_pos hi, add_sub_cancel_left]
    exact (monotone_wall (h i)).trans_lt (wall_lt_one plusLevel_lt_half)
  · push Not at hp
    rw [total_eq_of_level_nonpos hp, sub_self]
    exact one_pos

theorem height_ne_zero {p : ThickPants} (hb : p ∈ (𝓡∂ 3).boundary ThickPants)
    (hl : topLevel p ≤ plusLevel) : p.val 2 ≠ 0 := fun h => by
  have := wall_sum_lt_one (topLevel_le_iff.1 hl)
  rw [(mem_boundary_iff p).1 hb, h] at this
  norm_num at this

theorem surfaceR_eq : sutures.surfaceR = ⋃ k, piece k := by
  ext p
  rw [surfaceR_sutures, mem_iUnion]
  constructor
  · rintro (⟨hb, hl⟩ | ⟨hb, hl⟩)
    · rcases le_total 0 (p.val 2) with h | h
      · exact ⟨Sum.inl true, hb, hl, by simpa [sign] using h⟩
      · exact ⟨Sum.inl false, hb, hl, by simpa [sign] using h⟩
    · obtain ⟨i, hi⟩ := le_topLevel_iff.1 hl
      exact ⟨Sum.inr i, hb, hi⟩
  · rintro ⟨b | i, h⟩
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, le_topLevel_iff.2 ⟨i, h.2⟩⟩

theorem piece_subset_surfaceR (k : Bool ⊕ Fin 3) : piece k ⊆ sutures.surfaceR :=
  surfaceR_eq ▸ subset_iUnion piece k

theorem disjoint_piece : Pairwise fun j k => Disjoint (piece j) (piece k) := by
  intro j k hjk
  refine disjoint_left.2 fun p hj hk => hjk ?_
  rcases j with a | i <;> rcases k with b | l
  · have h := height_ne_zero hj.1 hj.2.1
    have h1 : 0 < sign a * p.val 2 :=
      lt_of_le_of_ne hj.2.2 (mul_ne_zero (fun e => by simpa [e] using sign_mul_self a) h).symm
    have h2 := hk.2.2
    cases a <;> cases b <;> first | rfl | (simp [sign] at h1 h2; linarith)
  · exact absurd ((hk.2.trans (level_le_topLevel p l)).trans hj.2.1) plusLevel_lt_minusLevel.not_ge
  · exact absurd ((hj.2.trans (level_le_topLevel p i)).trans hk.2.1) plusLevel_lt_minusLevel.not_ge
  · exact congrArg Sum.inr
      (eq_of_level_pos (minusLevel_pos.trans_le hj.2) (minusLevel_pos.trans_le hk.2))

instance (k : Bool ⊕ Fin 3) : CompactSpace (piece k) :=
  isCompact_iff_compactSpace.1 (isClosed_piece k).isCompact

theorem isOpen_preimage_piece (k : Bool ⊕ Fin 3) :
    IsOpen (Subtype.val ⁻¹' piece k : Set sutures.surfaceR) := by
  have e : (Subtype.val ⁻¹' piece k : Set sutures.surfaceR) =
      (Subtype.val ⁻¹' ⋃ j ∈ ({k}ᶜ : Set (Bool ⊕ Fin 3)), piece j)ᶜ := by
    ext ⟨p, hp⟩
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists]
    constructor
    · exact fun h j hj h' => disjoint_left.1 (disjoint_piece hj) h' h
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 (surfaceR_eq ▸ hp)
      by_cases hjk : j = k
      exacts [hjk ▸ hj, absurd hj (h j hjk)]
  rw [e]
  exact ((Set.toFinite _).isClosed_biUnion fun j _ => isClosed_piece j).preimage
    continuous_subtype_val |>.isOpen_compl

theorem isClopen_preimage_piece (k : Bool ⊕ Fin 3) :
    IsClopen (Subtype.val ⁻¹' piece k : Set sutures.surfaceR) :=
  ⟨(isClosed_piece k).preimage continuous_subtype_val, isOpen_preimage_piece k⟩

/-- A preconnected part of `R(γ)` lies in one piece. -/
theorem exists_subset_piece {T : Set ThickPants} (hT : IsPreconnected T)
    (hne : T.Nonempty) (hsub : T ⊆ sutures.surfaceR) : ∃ k, T ⊆ piece k := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (surfaceR_eq ▸ hsub hx)
  have hT' : IsPreconnected (Subtype.val ⁻¹' T : Set sutures.surfaceR) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
    exact hT
  exact ⟨k, fun y hy => hT'.subset_isClopen (isClopen_preimage_piece k)
    ⟨⟨x, hsub hx⟩, hx, hk⟩ (show (⟨y, hsub hy⟩ : sutures.surfaceR) ∈ Subtype.val ⁻¹' T from hy)⟩

theorem injOn_flat_piece (b : Bool) : InjOn flat (piece (Sum.inl b)) := by
  intro p hp q hq h
  have h0 : p.val 0 = q.val 0 := congrArg Complex.re h
  have h1 : p.val 1 = q.val 1 := congrArg Complex.im h
  have hs : p.val 2 ^ 2 = q.val 2 ^ 2 := by
    have e := ((mem_boundary_iff p).1 hp.1).trans ((mem_boundary_iff q).1 hq.1).symm
    simp only [total, level_congr h0 h1] at e
    linarith
  have h2 : p.val 2 = q.val 2 := by
    have hp2 := hp.2.2
    have hq2 := hq.2.2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with e | e
    · exact e
    · cases b <;> simp [sign, e] at hp2 hq2 <;> linarith
  refine ext ?_
  ext j
  fin_cases j <;> assumption

theorem image_flat_piece (b : Bool) : flat '' piece (Sum.inl b) = planarPants := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (levels_le_iff p.val).1 (topLevel_le_iff.1 hp.2.1)
  · set x₀ : Space := !₂[z.re, z.im, 0]
    have hl : ∀ i, level i x₀ ≤ plusLevel := (levels_le_iff x₀).2 (by simpa [x₀] using hz)
    have hlt : total x₀ < 1 := by simpa [x₀] using wall_sum_lt_one hl
    set x : Space := !₂[z.re, z.im, sign b * Real.sqrt (1 - total x₀)]
    have hx : total x = 1 := by
      have e : ∀ i, level i x = level i x₀ := fun i => level_congr (by simp [x, x₀])
        (by simp [x, x₀]) i
      have h2 : x 2 ^ 2 = 1 - total x₀ := by
        simp [x, mul_pow, sq (sign b), sign_mul_self, Real.sq_sqrt (sub_pos.2 hlt).le]
      have h3 : total x₀ = ∑ i, wall (level i x₀) := by simp [total, x₀]
      simp only [total, e, h2]
      simp [x₀]
    refine ⟨mk x (mem_carrier_iff.2 hx.le), ⟨(mem_boundary_iff _).2 hx, ?_, ?_⟩, ?_⟩
    · exact topLevel_le_iff.2 fun i => (level_congr (by simp [x, x₀]) (by simp [x, x₀]) i).trans_le
        (hl i)
    · show 0 ≤ sign b * x 2
      simp [x, ← mul_assoc, sign_mul_self, Real.sqrt_nonneg]
    · apply Complex.ext <;> simp [flat, x]

theorem isEmbedding_flat_piece (b : Bool) :
    Topology.IsEmbedding fun p : piece (Sum.inl b) => flat p.1 :=
  ((continuous_flat.comp continuous_subtype_val).isClosedEmbedding
    fun p q h => Subtype.ext (injOn_flat_piece b p.2 q.2 h)).isEmbedding

theorem range_flat_piece (b : Bool) :
    (range fun p : piece (Sum.inl b) => flat p.1) = planarPants := by
  rw [← image_flat_piece b, image_eq_range]

theorem image_planarPants : (fun z : ℂ => z / (outer : ℂ)) '' planarPants =
    Skein.discWithHoles ![((2 / outer : ℝ) : ℂ), ((-2 / outer : ℝ) : ℂ)]
      (fun _ => inner / outer) := by
  have ho : 0 < outer := lt_of_lt_of_le four_pos outer_bounds.1
  have ho' : (outer : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ho.ne'
  have key : ∀ z c : ℂ, ‖z / (outer : ℂ) - c / (outer : ℂ)‖ = ‖z - c‖ / outer := fun z c => by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ho.le]
  have hmem : ∀ z : ℂ, z / (outer : ℂ) ∈ Skein.discWithHoles
      ![((2 / outer : ℝ) : ℂ), ((-2 / outer : ℝ) : ℂ)] (fun _ => inner / outer) ↔
      z ∈ planarPants := fun z => by
    have e1 := key z 2
    have e2 := key z (-2)
    simp only [sub_neg_eq_add, neg_div] at e2
    simp [Skein.discWithHoles, planarPants, dist_eq_norm, e1, e2, neg_div, Real.norm_of_nonneg ho.le,
      div_le_one ho, div_le_div_iff_of_pos_right ho]
  refine Subset.antisymm (image_subset_iff.2 fun z hz => (hmem z).2 hz) fun w hw =>
    ⟨w * outer, (hmem _).1 (by rwa [mul_div_cancel_right₀ _ ho']), mul_div_cancel_right₀ _ ho'⟩

theorem isHoleConfiguration :
    Skein.IsHoleConfiguration ![((2 / outer : ℝ) : ℂ), ((-2 / outer : ℝ) : ℂ)]
      (fun _ => inner / outer) := by
  obtain ⟨h4, -⟩ := outer_bounds
  obtain ⟨h1, h2⟩ := inner_bounds
  have ho : 0 < outer := lt_of_lt_of_le four_pos h4
  have hi : 0 < inner / outer := div_pos (lt_of_lt_of_le one_pos h1) ho
  have hsum : 2 / outer + inner / outer < 1 := by
    rw [← add_div, div_lt_one ho]; linarith
  refine ⟨fun i => ⟨hi, closedBall_subset_ball' ?_⟩, ?_⟩
  · fin_cases i <;>
      simp [dist_eq_norm, abs_of_pos ho, neg_div] <;> linarith
  · intro i j hij
    refine closedBall_disjoint_closedBall ?_
    have hd : inner / outer + inner / outer < 4 / outer := by
      rw [← add_div]
      exact div_lt_div_of_pos_right (by linarith) ho
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have e : ((2 / outer : ℝ) : ℂ) - ((-2 / outer : ℝ) : ℂ) = ((4 / outer : ℝ) : ℂ) := by
        push_cast; ring
      simp only [dist_eq_norm]
      show _ < ‖((2 / outer : ℝ) : ℂ) - ((-2 / outer : ℝ) : ℂ)‖
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hd
    · have e : ((-2 / outer : ℝ) : ℂ) - ((2 / outer : ℝ) : ℂ) = ((-(4 / outer) : ℝ) : ℂ) := by
        push_cast; ring
      simp only [dist_eq_norm]
      show _ < ‖((-2 / outer : ℝ) : ℂ) - ((2 / outer : ℝ) : ℂ)‖
      rw [e, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact hd
    · exact absurd rfl hij

theorem isOfType_piece_inl (b : Bool) : Surface.IsOfType (piece (Sum.inl b)) 0 3 0 := by
  have ho : (outer : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le four_pos outer_bounds.1).ne'
  let s : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ (outer : ℂ)⁻¹ (inv_ne_zero ho))
  have h : s '' planarPants = Skein.discWithHoles
      ![((2 / outer : ℝ) : ℂ), ((-2 / outer : ℝ) : ℂ)] (fun _ => inner / outer) := by
    rw [← image_planarPants]
    exact image_congr' fun z => (div_eq_mul_inv _ _).symm
  exact (Skein.isOfType_discWithHoles isHoleConfiguration).of_homeomorph
    (((isEmbedding_flat_piece b).toHomeomorph.trans (Homeomorph.setCongr (range_flat_piece b))).trans
      ((s.image planarPants).trans (Homeomorph.setCongr h))).symm

/-- Half the height of a band. -/
def bandHalf : ℝ := Real.sqrt (1 - wall minusLevel)

theorem bandHalf_pos : 0 < bandHalf := Real.sqrt_pos.2 (sub_pos.2 (wall_lt_one minusLevel_lt_half))

theorem band_height_sq {i : Fin 3} {p : ThickPants} (hp : p ∈ piece (Sum.inr i)) :
    p.val 2 ^ 2 = 1 - wall (level i p.val) := by
  have e := (mem_boundary_iff p).1 hp.1
  rw [total_eq_of_level_pos (minusLevel_pos.trans_le hp.2)] at e
  linarith

theorem band_height_mem {i : Fin 3} {p : ThickPants} (hp : p ∈ piece (Sum.inr i)) :
    p.val 2 ∈ Icc (-bandHalf) bandHalf := by
  refine mem_Icc.2 (abs_le.1 (Real.abs_le_sqrt ?_))
  rw [band_height_sq hp]
  linarith [monotone_wall hp.2]

theorem fromCentre_ne_zero_of_mem {i : Fin 3} (p : piece (Sum.inr i)) :
    fromCentre i p.1.val ≠ 0 :=
  fromCentre_ne_zero (minusLevel_pos.le.trans p.2.2)

/-- The coordinates on a band. -/
def bandCoordinates (i : Fin 3) (p : piece (Sum.inr i)) : Circle × Icc (-bandHalf) bandHalf :=
  (Circle.ofNonzero ⟨fromCentre i p.1.val, fromCentre_ne_zero_of_mem p⟩,
    ⟨p.1.val 2, band_height_mem p.2⟩)

theorem continuous_bandCoordinates (i : Fin 3) : Continuous (bandCoordinates i) :=
  (Circle.ofNonzero.continuous.comp
    (((continuous_fromCentre i).comp (continuous_val.comp continuous_subtype_val)).subtype_mk
      _)).prodMk (((continuous_val_apply 2).comp continuous_subtype_val).subtype_mk _)

theorem bijective_bandCoordinates (i : Fin 3) : Function.Bijective (bandCoordinates i) := by
  constructor
  · intro p q h
    have h2 : p.1.val 2 = q.1.val 2 := congrArg (fun a => (a.2 : ℝ)) h
    have hw : wall (level i p.1.val) = wall (level i q.1.val) := by
      linarith [band_height_sq p.2, band_height_sq q.2, congrArg (· ^ 2) h2]
    have hl : level i p.1.val = level i q.1.val := by
      rcases lt_trichotomy (level i p.1.val) (level i q.1.val) with h' | h' | h'
      · exact absurd hw (wall_lt_wall h' (minusLevel_pos.trans_le q.2.2)).ne
      · exact h'
      · exact absurd hw (wall_lt_wall h' (minusLevel_pos.trans_le p.2.2)).ne'
    have hn : ‖fromCentre i p.1.val‖ = ‖fromCentre i q.1.val‖ := by
      rw [norm_fromCentre_eq_wallRadius, norm_fromCentre_eq_wallRadius, hl]
    have hd : fromCentre i p.1.val / (‖fromCentre i p.1.val‖ : ℂ) =
        fromCentre i q.1.val / (‖fromCentre i q.1.val‖ : ℂ) :=
      congrArg (fun a : Circle × Icc (-bandHalf) bandHalf => (a.1 : ℂ)) h
    rw [hn, div_left_inj' (Complex.ofReal_ne_zero.2
      (norm_ne_zero_iff.2 (fromCentre_ne_zero_of_mem q)))] at hd
    refine Subtype.ext (ext ?_)
    ext j
    fin_cases j
    · simpa [fromCentre] using congrArg Complex.re hd
    · simpa [fromCentre] using congrArg Complex.im hd
    · exact h2
  · rintro ⟨z, u, hu⟩
    have hu2 : u ^ 2 ≤ 1 - wall minusLevel :=
      (sq_le_sq' hu.1 hu.2).trans_eq (Real.sq_sqrt (sub_nonneg.2
        (wall_lt_one minusLevel_lt_half).le))
    obtain ⟨l, ⟨hm, hh⟩, hl⟩ := intermediate_value_Icc minusLevel_lt_half.le
      contDiff_wall.continuous.continuousOn
      (show 1 - u ^ 2 ∈ Icc (wall minusLevel) (wall (1 / 2)) from
        ⟨by linarith, by rw [wall_half]; linarith [sq_nonneg u]⟩)
    have hl0 : 0 < l := minusLevel_pos.trans_le hm
    let x : Space := !₂[centre i + wallRadius i l * (z : ℂ).re, wallRadius i l * (z : ℂ).im, u]
    have hlev : level i x = l := by
      rw [level_congr (y := wallPoint i l z 0) (by simp [x, wallPoint]) (by simp [x, wallPoint]) i,
        level_wallPoint i hl0.le (hh.trans (by norm_num))]
    have hx : total x = 1 := by
      rw [total_eq_of_level_pos (hlev.symm ▸ hl0 : 0 < level i x), hlev, hl]
      simp [x]
    refine ⟨⟨mk x (mem_carrier_iff.2 hx.le), (mem_boundary_iff _).2 hx, hm.trans_eq hlev.symm⟩,
      Prod.ext (Circle.ext ?_) (Subtype.ext (by simp [bandCoordinates, x]))⟩
    show fromCentre i x / (‖fromCentre i x‖ : ℂ) = z
    have e : fromCentre i x = (wallRadius i l : ℂ) * z := by
      apply Complex.ext <;> simp [fromCentre, x]
    have hr := wallRadius_pos i hl0.le (hh.trans (by norm_num))
    rw [e, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- A band is an annulus. -/
def bandHomeo (i : Fin 3) : piece (Sum.inr i) ≃ₜ Circle × Icc (-bandHalf) bandHalf :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_bandCoordinates i)) (continuous_bandCoordinates i)

theorem isOfType_circle_prod_Icc {a b : ℝ} (h : a < b) :
    Surface.IsOfType (Circle × Icc a b) 0 2 0 :=
  Surface.isOfType_cylinder.of_homeomorph
    ((Homeomorph.refl Circle).prodCongr (iccHomeoI a b h).symm)

/-- The complexity of `R(γ)` is two. -/
theorem hasChiMinus_surfaceR : Surface.HasChiMinus sutures.surfaceR 2 := by
  have h := Surface.hasChiMinus_of_fintype (fun k => (Subtype.val ⁻¹' piece k : Set sutures.surfaceR))
    (fun _ => 0) (Sum.elim (fun _ => 3) fun _ => 2) isOpen_preimage_piece
    (fun j k hjk => (disjoint_piece hjk).preimage _)
    (eq_univ_of_forall fun p => by
      rw [← preimage_iUnion, ← surfaceR_eq]
      exact p.2) fun k => ?_
  · simpa [Surface.chiMinusOfType] using h
  · have e := (Topology.IsEmbedding.subtypeVal.homeomorphImage
      (Subtype.val ⁻¹' piece k : Set sutures.surfaceR)).trans (Homeomorph.setCongr
        (by rw [Subtype.image_preimage_coe, inter_eq_right.2 (piece_subset_surfaceR k)]))
    rcases k with b | i
    · exact (isOfType_piece_inl b).of_homeomorph e.symm
    · exact ((isOfType_circle_prod_Icc (neg_lt_self bandHalf_pos)).of_homeomorph
        (bandHomeo i).symm).of_homeomorph e.symm

/-- Each piece embeds in the plane. -/
theorem exists_isEmbedding_piece : ∀ k, ∃ j : piece k → ℂ, Topology.IsEmbedding j
  | Sum.inl b => ⟨_, isEmbedding_flat_piece b⟩
  | Sum.inr i => ⟨_, Topology.IsEmbedding.subtypeVal.comp
      (Manifold3.StandardTorus.polar.isEmbedding.comp
        ((Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal).comp
          (bandHomeo i).isEmbedding))⟩

/-- No component of `R(γ)` is a sphere. -/
theorem not_sphere_component (x : ThickPants) (hx : x ∈ sutures.surfaceR) :
    ¬ Nonempty (connectedComponentIn sutures.surfaceR x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  obtain ⟨k, hk⟩ := exists_subset_piece isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩ (connectedComponentIn_subset _ _)
  obtain ⟨j, hj⟩ := exists_isEmbedding_piece k
  have hf := (Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp hj).comp
    ((Topology.IsEmbedding.inclusion hk).comp e.symm.isEmbedding)
  exact BorsukUlam.not_injective_sphere_to_plane _ hf.continuous hf.injective

end ThickPants

end Sutured
