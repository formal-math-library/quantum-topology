/-
The model of the exterior as the complement of tubes around a fundamental shadow link.
-/
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorInterior
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorManifold
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorTubes
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The complement of the tubes

The blow up of the octahedron cut off at the height `1 - r` fills what the tubes of radius `r`
leave of the space of the link.  For `r = 1/5` this shows that the open tubes are open, and for
`r = 1/6` it is the model of the exterior.

## Main results

* `FundamentalShadowLink.isClosedManifold_space`: the space of the link is a closed 3-manifold.
* `FundamentalShadowLink.isExterior_cellSpace`: the model is an exterior of the link.
-/

noncomputable section

open Set Topology Metric TopManifold
open scoped unitInterval

namespace FundamentalShadowLink

/-- The octahedron cut off at the height `1 - r` at each vertex. -/
def octFar (r : ℝ) : Set (Fin 4 → ℝ) :=
  {q | ((∀ i, 0 ≤ q i ∧ q i ≤ 1 / 2) ∧ ∀ i j, i ≠ j → q i + q j ≤ 1 - r) ∧ ∑ i, q i = 1}

theorem octFar_subset {r : ℝ} (hr : 0 < r) : octFar r ⊆ octBelow 1 := fun _ hq =>
  ⟨⟨hq.1.1, hq.2⟩, fun i j hij => (hq.1.2 i j hij).trans_lt (by linarith)⟩

theorem isCompact_octFar (r : ℝ) : IsCompact (octFar r) := by
  refine (isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).of_isClosed_subset ?_ fun q hq n _ => hq.1.1 n
  simp only [octFar, ofPred_and, ofPred_forall]
  exact ((isClosed_iInter fun n => (isClosed_le continuous_const (continuous_apply n)).inter
    (isClosed_le (continuous_apply n) continuous_const)).inter (isClosed_iInter fun i =>
      isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply i).add (continuous_apply j)) continuous_const)).inter
    (isClosed_eq (continuous_finsetSum _ fun n _ => continuous_apply n) continuous_const)

/-- Permuting the coordinates keeps the octahedron cut off. -/
theorem perm_mem_octFar {r : ℝ} {q : Fin 4 → ℝ} (hq : q ∈ octFar r) (π : Equiv.Perm (Fin 4)) :
    (fun j => q (π.symm j)) ∈ octFar r :=
  ⟨⟨fun _ => hq.1.1 _, fun _ _ h => hq.1.2 _ _ (π.symm.injective.ne h)⟩,
    (Equiv.sum_comp π.symm q).trans hq.2⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The points blown up from the octahedron cut off. -/
def farSet (r : ℝ) : Set D.Space :=
  Quot.mk D.Glued '' {x | x.2.1.1 ∈ blowUp '' octFar r}

theorem mk_mem_farSet_iff {r : ℝ} {x : Fin g × Block × Bool} :
    Quot.mk D.Glued x ∈ D.farSet r ↔ x.2.1.1 ∈ blowUp '' octFar r := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, ⟨q, hq, hqy⟩, hy⟩
  rcases D.mk_eq_mk_iff.1 hy with h | ⟨i, -, h⟩
  · exact ⟨q, hq, h.2.1 ▸ hqy⟩
  · refine ⟨_, perm_mem_octFar hq (D.gluing (y.1, i)), ?_⟩
    rw [← h.2.1]
    funext j
    rw [blowUp_perm, hqy]
    rfl

theorem isClosed_farSet {r : ℝ} (hr : 0 < r) : IsClosed (D.farSet r) := by
  have := D.t2Space_space
  have := isCompact_iff_compactSpace.1 (isCompact_octFar r)
  let f : Fin g × ↥(octFar r) × Bool → D.Space := fun x => Quot.mk D.Glued
    (x.1, ⟨blowUp x.2.1.1, (blowUp_mem (octFar_subset hr x.2.1.2)).1⟩, x.2.2)
  have hq : Continuous fun q : ↥(octFar r) => blowUp q.1 :=
    continuous_subtype_val.comp
      (continuous_blowUpEquiv.comp (continuous_inclusion (octFar_subset hr)))
  have hf : Continuous f := continuous_quot_mk.comp (continuous_fst.prodMk
    (Continuous.prodMk
      ((hq.comp (continuous_fst.comp continuous_snd)).subtype_mk _)
      (continuous_snd.comp continuous_snd)))
  have : D.farSet r = range f := by
    ext y
    constructor
    · rintro ⟨⟨v, p, b⟩, ⟨q, hq, hqp⟩, rfl⟩
      exact ⟨(v, ⟨q, hq⟩, b), congrArg (fun p => Quot.mk D.Glued (v, p, b)) (Subtype.ext hqp)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨_, x.2.1.2, rfl⟩, rfl⟩
  rw [this]
  exact (isCompact_range hf).isClosed

/-- A point of a small disc is not blown up from the octahedron cut off. -/
theorem tubePoint_notMem_farSet {r : ℝ} (hr : 0 < r) (d : Dart g) (s : I) {z : TubeDisc}
    (hz : ‖z.1‖ < r) : D.tubePoint d s z ∉ D.farSet r := by
  intro h
  obtain ⟨q, hq, hqp⟩ := D.mk_mem_farSet_iff.1 h
  have hq' := perm_mem_octFar hq d.2.1.symm
  have hblow : blowUp (fun j => q (d.2.1.symm.symm j)) = (tubeBlock s z).1 := by
    funext j
    rw [blowUp_perm, hqp]
    exact permBlock_apply _ _ j
  by_cases h0 : z.1 = 0
  · rw [tubeBlock_of_eq_zero s h0] at hblow
    have hp := (blowUp_mem (octFar_subset hr hq')).2 2 3
    rw [hblow] at hp
    simp [edgeBase] at hp
  · obtain ⟨e, hm⟩ := tubeBlock_eq_blowUp s h0
    have hqq := blowUp_injOn (octFar_subset hr hq') hm (hblow.trans e)
    have := hq'.1.2 0 1 (by decide)
    rw [show (fun j => q (d.2.1.symm.symm j)) = _ from hqq] at hq'
    have := hq'.1.2 0 1 (by decide)
    simp [octTube] at this
    obtain ⟨-, -, hac, -⟩ := discA_discC z
    nlinarith

/-- A point of the link is not blown up from the octahedron cut off. -/
theorem notMem_link_of_mem_farSet {r : ℝ} (hr : 0 < r) {y : D.Space} (hy : y ∈ D.farSet r) :
    y ∉ D.link := by
  obtain ⟨x, ⟨q, hq, hqx⟩, rfl⟩ := hy
  intro h
  obtain ⟨i, j, hij, hi, hj⟩ := (D.mk_mem_link_iff x).1 h
  have hp := blowUp_mem (octFar_subset hr hq)
  rw [hqx] at hp
  exact hij (hp.2 i j hi hj)

/-- A point at least `r` from the centre of a disc is blown up from the octahedron cut off. -/
theorem tubePoint_mem_farSet {r : ℝ} (hr : 0 < r) (d : Dart g) (s : I) {z : TubeDisc}
    (hz : r ≤ ‖z.1‖) : D.tubePoint d s z ∈ D.farSet r := by
  obtain ⟨e, hm⟩ := tubeBlock_eq_blowUp s (z := z) fun h => by
    rw [h, norm_zero] at hz
    linarith
  obtain ⟨ha, hc, hac, hz'⟩ := discA_discC z
  have hq : octTube s (discA z) (discC z) ∈ octFar r := by
    refine ⟨⟨hm.1.1, fun i j hij => ?_⟩, hm.1.2⟩
    have h1 : 0 ≤ s.1 * (discA z + discC z) := mul_nonneg s.2.1 (by linarith)
    have h2 : 0 ≤ (1 - s.1) * (discA z + discC z) :=
      mul_nonneg (sub_nonneg.2 s.2.2) (by linarith)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [octTube]; linarith)
  refine D.mk_mem_farSet_iff.2 ⟨_, perm_mem_octFar hq d.2.1, ?_⟩
  funext j
  rw [blowUp_perm, ← e]
  rfl

/-- The distance from the centre is determined by the point. -/
theorem norm_eq_of_tubePoint_eq {d d' : Dart g} {s s' : I} {z z' : TubeDisc}
    (h : D.tubePoint d s z = D.tubePoint d' s' z') : ‖z.1‖ = ‖z'.1‖ := by
  have key : ∀ {d d' : Dart g} {s s' : I} {z z' : TubeDisc},
      D.tubePoint d s z = D.tubePoint d' s' z' → ¬‖z'.1‖ < ‖z.1‖ :=
    fun {d d' s s' z z'} h hlt =>
      have h0 := (norm_nonneg z'.1).trans_lt hlt
      D.tubePoint_notMem_farSet h0 d' s' hlt (h ▸ D.tubePoint_mem_farSet h0 d s le_rfl)
  exact le_antisymm (not_lt.1 (key h)) (not_lt.1 (key h.symm))

/-- Every point is blown up from the octahedron cut off or lies in a small disc. -/
theorem mem_farSet_or_exists_tubePoint {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 5) (y : D.Space) :
    y ∈ D.farSet r ∨ ∃ d s z, ‖z.1‖ < r ∧ D.tubePoint d s z = y := by
  obtain ⟨⟨v, p, b⟩, rfl⟩ := Quot.exists_rep y
  have hperm : ∀ {k l : Fin 4}, k ≠ l → ∃ π : {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1},
      π.1 2 = k ∧ π.1 3 = l := fun {k l} h => by revert h; revert k l; decide
  by_cases hp : p.1 ∈ openPiece
  · obtain ⟨q, hq, hqp⟩ := exists_blowUp_eq hp
    by_cases hfar : ∀ i j, i ≠ j → q i + q j ≤ 1 - r
    · exact Or.inl ⟨_, ⟨q, ⟨⟨hq.1.1, hfar⟩, hq.1.2⟩, hqp⟩, rfl⟩
    push Not at hfar
    obtain ⟨i, j, hij, hlt⟩ := hfar
    obtain ⟨π, hi, hj⟩ : ∃ π : {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1},
        π.1 0 = i ∧ π.1 1 = j := by
      clear hlt; revert i j; decide
    subst hi hj
    set a := q (π.1 2) with ha
    set c := q (π.1 3) with hc
    set ρ := a + c with hρ
    have hsum := hq.1.2
    rw [← Equiv.sum_comp π.1, Fin.sum_univ_four] at hsum
    have ha0 := (hq.1.1 (π.1 2)).1
    have hc0 := (hq.1.1 (π.1 3)).1
    have hρ0 : 0 < ρ := by linarith [hq.2 _ _ hij]
    let s : I := ⟨(1 / 2 - q (π.1 0)) / ρ, div_nonneg (by linarith [(hq.1.1 (π.1 0)).2]) hρ0.le,
      (div_le_one hρ0).2 (by linarith [(hq.1.1 (π.1 1)).2])⟩
    let w : ℝ := (if b then -1 else 1) * (2 * Real.sqrt (a * c))
    have hn : ‖(⟨a - c, w⟩ : ℂ)‖ = ρ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      show Real.sqrt ((a - c) ^ 2 + w ^ 2) = ρ
      rw [show (a - c) ^ 2 + w ^ 2 = ρ ^ 2 by
        have := Real.mul_self_sqrt (mul_nonneg ha0 hc0)
        simp only [w]
        split_ifs <;> nlinarith, Real.sqrt_sq hρ0.le]
    let z : TubeDisc := ⟨⟨a - c, w⟩, mem_closedBall_zero_iff.2 (by rw [hn]; linarith)⟩
    refine Or.inr ⟨(v, π), s, z, by rw [show ‖z.1‖ = ρ from hn]; linarith, ?_⟩
    have hz : z.1 ≠ 0 := fun e => hρ0.ne' (by
      rw [← hn]
      exact norm_eq_zero.2 e)
    have hza : discA z = a := by show (‖z.1‖ + (a - c)) / 2 = a; rw [hn]; ring
    have hzc : discC z = c := by show (‖z.1‖ - (a - c)) / 2 = c; rw [hn]; ring
    have hblock : permBlock π.1 (tubeBlock s z) = p := Subtype.ext (funext fun m => by
      obtain ⟨m, rfl⟩ := π.1.surjective m
      rw [permBlock_apply, (tubeBlock_eq_blowUp s hz).1]
      have e : octTube s (discA z) (discC z) = fun n => q (π.1 n) := funext fun n => by
        rw [hza, hzc]
        have es : (s : ℝ) * ρ = 1 / 2 - q (π.1 0) := div_mul_cancel₀ _ hρ0.ne'
        fin_cases n <;> simp [octTube] <;> nlinarith
      rw [e, ← hqp]
      simpa using blowUp_perm π.1.symm q m)
    refine D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, hblock, ?_⟩)
    by_cases hw : a * c = 0
    · refine Or.inr (exists_eq_zero_of_im_eq_zero π.1 s ?_)
      show w = 0
      simp [w, hw]
    · left
      have hpos : 0 < Real.sqrt (a * c) :=
        Real.sqrt_pos.2 (lt_of_le_of_ne (mul_nonneg ha0 hc0) (Ne.symm hw))
      show decide (w < 0) = b
      cases b <;> simp [w, hpos, hpos.le]
  · have hex : ∃ k l, p.1 k = 0 ∧ p.1 l = 0 ∧ k ≠ l := by
      by_contra h
      push Not at h
      exact hp ⟨p.2, fun k l hk hl => h k l hk hl⟩
    obtain ⟨k, l, hk, hl, hkl⟩ := hex
    obtain ⟨π, rfl, rfl⟩ := hperm hkl
    have hsum : p.1 (π.1 0) + p.1 (π.1 1) = 1 := by
      have := p.2.2
      rw [← Equiv.sum_comp π.1, Fin.sum_univ_four, hk, hl] at this
      linarith
    let s : I := ⟨3 * p.1 (π.1 1) - 1, by linarith [(p.2.1 (π.1 0)).2],
      by linarith [(p.2.1 (π.1 1)).2]⟩
    refine Or.inr ⟨(v, π), s, ⟨0, mem_closedBall_self (by norm_num)⟩, by simpa using hr0, ?_⟩
    refine D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, ?_, Or.inr (exists_eq_zero_of_im_eq_zero π.1 s rfl)⟩)
    show permBlock π.1 _ = p
    rw [tubeBlock_of_eq_zero s rfl]
    refine Subtype.ext (funext fun n => ?_)
    obtain ⟨n, rfl⟩ := π.1.surjective n
    rw [permBlock_apply]
    fin_cases n <;> simp [edgeBase, s, hk, hl]
    linarith

/-- The plane shrunk to the disc, the unit circle going to the radius `1/6`. -/
def shrinkPlane : ℂ ≃ₜ ↥(ball (0 : ℂ) (1 / 5)) where
  toFun w := ⟨w / ((5 * ‖w‖ + 1 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg w]⟩
  invFun z := z.1 / ((1 - 5 * ‖z.1‖ : ℝ) : ℂ)
  left_inv w := by
    have h : (5 * ‖w‖ + 1 : ℝ) ≠ 0 := by positivity
    simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show 1 - 5 * (‖w‖ / (5 * ‖w‖ + 1)) = 1 / (5 * ‖w‖ + 1) by field_simp; ring]
    push_cast
    have : (5 * (‖w‖ : ℂ) + 1) ≠ 0 := by exact_mod_cast h
    field_simp
  right_inv z := by
    have hz : 0 < 1 - 5 * ‖z.1‖ := by linarith [mem_ball_zero_iff.1 z.2]
    refine Subtype.ext ?_
    simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le,
      show 5 * (‖z.1‖ / (1 - 5 * ‖z.1‖)) + 1 = 1 / (1 - 5 * ‖z.1‖) by field_simp; ring]
    push_cast
    have : ((1 : ℂ) - 5 * (‖z.1‖ : ℂ)) ≠ 0 := by exact_mod_cast hz.ne'
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_id.div (by fun_prop) fun w => ?_) _
    exact Complex.ofReal_ne_zero.2 (by positivity)
  continuous_invFun := by
    refine continuous_subtype_val.div (by fun_prop) fun z => ?_
    exact Complex.ofReal_ne_zero.2 (by linarith [mem_ball_zero_iff.1 z.2])

theorem norm_shrinkPlane (w : ℂ) : ‖(shrinkPlane w).1‖ = ‖w‖ / (5 * ‖w‖ + 1) := by
  show ‖w / ((5 * ‖w‖ + 1 : ℝ) : ℂ)‖ = _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- An open solid torus around each component of the link. -/
theorem exists_isOpenEmbedding_tubes : ∃ (n : ℕ) (ν : Fin n × (Circle × ℂ) → D.Space),
    IsOpenEmbedding ν ∧ ν '' {p | p.2.2 = 0} = D.link ∧
      (ν '' {p | ‖p.2.2‖ < 1})ᶜ = D.farSet (1 / 6) := by
  have := D.t2Space_space
  let S : Set (Set D.link) := range D.strandCycle
  have : Finite S := (finite_range _).to_subtype
  choose G hGc hGi hG using D.exists_tubeMap
  choose d hd using fun c : S => c.2
  let c : Fin (Nat.card S) → S := (Finite.equivFin S).symm
  let e : ↥(ball (0 : ℂ) (1 / 5)) → TubeDisc := inclusion ball_subset_closedBall
  let ν : Fin (Nat.card S) × (Circle × ℂ) → D.Space := fun p =>
    G (d (c p.1)) (p.2.1, e (shrinkPlane p.2.2))
  have hcyc : ∀ {i y r}, y ∈ D.tubeSet (d (c i)) r →
      ∃ e' s z, D.strandCycle e' = (c i).1 ∧ ‖(z : TubeDisc).1‖ < r ∧ D.tubePoint e' s z = y :=
    fun {i y r} ⟨e', s, z, h, h'⟩ => ⟨e', s, z, h.trans (hd (c i)), h'⟩
  have hdisj : ∀ {i j y r r'}, y ∈ D.tubeSet (d (c i)) r → y ∈ D.tubeSet (d (c j)) r' → i = j := by
    intro i j y r r' hy hy'
    obtain ⟨e₁, s₁, z₁, h₁, -, hy⟩ := hcyc hy
    obtain ⟨e₂, s₂, z₂, h₂, -, hy'⟩ := hcyc hy'
    exact (Finite.equivFin S).symm.injective
      (Subtype.ext (h₁.symm.trans ((D.strandCycle_eq_of_tubePoint_eq (hy.trans hy'.symm)).trans h₂)))
  have hcover : ∀ {e' : Dart g} {s z r}, ‖(z : TubeDisc).1‖ < r →
      ∃ i, D.tubePoint e' s z ∈ D.tubeSet (d (c i)) r := fun {e' s z r} hz =>
    ⟨Finite.equivFin S ⟨_, mem_range_self e'⟩, e', s, z,
      ((hd _).trans (congrArg Subtype.val ((Finite.equivFin S).symm_apply_apply
        (⟨D.strandCycle e', mem_range_self e'⟩ : S)))).symm, hz, rfl⟩
  have himage : ∀ (i : Fin (Nat.card S)) (r : ℝ), r ≤ 1 / 5 →
      (fun p : Circle × ℂ => ν (i, p)) '' {p | ‖p.2‖ / (5 * ‖p.2‖ + 1) < r} =
        D.tubeSet (d (c i)) r := by
    intro i r hr
    rw [← hG]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, e (shrinkPlane p.2)), (norm_shrinkPlane p.2).trans_lt hp, rfl⟩
    · rintro ⟨⟨u, z⟩, hz, rfl⟩
      obtain ⟨w, hw⟩ := shrinkPlane.surjective ⟨z.1, mem_ball_zero_iff.2 (lt_of_lt_of_le hz hr)⟩
      refine ⟨(u, w), ?_, ?_⟩
      · show ‖w‖ / (5 * ‖w‖ + 1) < r
        rw [← norm_shrinkPlane, hw]
        exact hz
      · show G _ (u, e (shrinkPlane w)) = _
        rw [hw]
  have hall : ∀ p : Circle × ℂ, ‖p.2‖ / (5 * ‖p.2‖ + 1) < 1 / 5 := fun p => by
    rw [← norm_shrinkPlane]
    exact mem_ball_zero_iff.1 (shrinkPlane p.2).2
  have hmem : ∀ i p, ν (i, p) ∈ D.tubeSet (d (c i)) (1 / 5) := fun i p =>
    himage i _ le_rfl ▸ ⟨p, hall p, rfl⟩
  have hslice : ∀ i, IsOpenEmbedding fun p : Circle × ℂ => ν (i, p) := by
    intro i
    refine ⟨(((hGc (d (c i))).isClosedEmbedding (hGi (d (c i)))).isEmbedding.comp (IsEmbedding.id.prodMap
      ((IsEmbedding.inclusion ball_subset_closedBall).comp shrinkPlane.isEmbedding))), ?_⟩
    have hr : range (fun p : Circle × ℂ => ν (i, p)) = D.tubeSet (d (c i)) (1 / 5) := by
      rw [← himage i _ le_rfl, ← image_univ]
      exact congrArg _ (eq_univ_of_forall hall).symm
    rw [hr]
    have hC : IsClosed (D.farSet (1 / 5) ∪ ⋃ j : {j // j ≠ i}, range (G (d (c j)))) :=
      (D.isClosed_farSet (by norm_num)).union
        (isClosed_iUnion_of_finite fun j => (isCompact_range (hGc _)).isClosed)
    convert hC.isOpen_compl using 1
    ext y
    constructor
    · rintro hy (hfar | hj)
      · obtain ⟨e', s, z, -, hz, rfl⟩ := hcyc hy
        exact D.tubePoint_notMem_farSet (by norm_num) e' s hz hfar
      · obtain ⟨⟨j, hji⟩, x, rfl⟩ := mem_iUnion.1 hj
        refine hji (hdisj (r := 1) ?_ hy)
        rw [← hG]
        exact ⟨x, lt_of_le_of_lt (mem_closedBall_zero_iff.1 x.2.2) (by norm_num), rfl⟩
    · intro hy
      simp only [mem_compl_iff, mem_union, not_or] at hy
      obtain ⟨e', s, z, hz, rfl⟩ :=
        (D.mem_farSet_or_exists_tubePoint (by norm_num) le_rfl y).resolve_left hy.1
      obtain ⟨j, hj⟩ := hcover (e' := e') (s := s) hz
      by_cases hji : j = i
      · exact hji ▸ hj
      · rw [← hG] at hj
        obtain ⟨x, -, hx⟩ := hj
        exact absurd (mem_iUnion.2 (⟨⟨j, hji⟩, x, hx⟩ :
          ∃ j : {j // j ≠ i}, _ ∈ range (G (d (c j))))) hy.2
  refine ⟨Nat.card S, ν, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i => (hslice i).continuous) ?_ ?_, ?_, ?_⟩
  · rintro ⟨i, p⟩ ⟨j, p'⟩ h
    obtain rfl := hdisj (hmem i p) (h ▸ hmem j p')
    exact congrArg (Prod.mk i) ((hslice i).injective h)
  · intro U hU
    have : ν '' U = ⋃ i, (fun p => ν (i, p)) '' (Prod.mk i ⁻¹' U) := by
      ext y
      simp only [mem_image, mem_iUnion]
      exact ⟨fun ⟨⟨i, p⟩, h, h'⟩ => ⟨i, p, h, h'⟩, fun ⟨i, p, h, h'⟩ => ⟨(i, p), h, h'⟩⟩
    rw [this]
    exact isOpen_iUnion fun i =>
      (hslice i).isOpenMap _ (hU.preimage (continuous_const.prodMk continuous_id))
  · ext y
    constructor
    · rintro ⟨⟨i, u, w⟩, hw, rfl⟩
      obtain rfl : w = 0 := hw
      have hsmall : ∀ r, 0 < r → ν (i, u, 0) ∈ D.tubeSet (d (c i)) r := fun r hr => by
        rw [← hG]
        exact ⟨_, by show ‖(shrinkPlane 0).1‖ < r; simp [norm_shrinkPlane, hr], rfl⟩
      obtain ⟨e', s, z, -, -, hy⟩ := hcyc (hsmall 1 one_pos)
      have hz0 : z.1 = 0 := by
        by_contra h0
        obtain ⟨e₂, s₂, z₂, -, hz₂, hy₂⟩ := hcyc (hsmall _ (norm_pos_iff.2 h0))
        exact hz₂.ne (D.norm_eq_of_tubePoint_eq (hy₂.trans hy.symm))
      rw [← hy, D.tubePoint_of_eq_zero e' s hz0]
      exact (D.strandPoint e' s).2
    · intro hy
      rcases D.mem_farSet_or_exists_tubePoint (r := 1 / 5) (by norm_num) le_rfl y with
        hfar | ⟨e', s, z, hz, rfl⟩
      · exact absurd hy (D.notMem_link_of_mem_farSet (by norm_num) hfar)
      have hz0 : z.1 = 0 := by
        by_contra h0
        exact D.notMem_link_of_mem_farSet (norm_pos_iff.2 h0)
          (D.tubePoint_mem_farSet (norm_pos_iff.2 h0) e' s le_rfl) hy
      obtain ⟨i, hi⟩ := hcover (e' := e') (s := s) hz
      rw [← himage i _ le_rfl] at hi
      obtain ⟨⟨u, w⟩, -, hw⟩ := hi
      refine ⟨(i, u, w), ?_, hw⟩
      show w = 0
      by_contra hw0
      set r := ‖w‖ / (5 * ‖w‖ + 1) with hr
      have hr0 : 0 < r := div_pos (norm_pos_iff.2 hw0) (by positivity)
      obtain ⟨j, hj⟩ := hcover (e' := e') (s := s) (z := z) (r := r) (by simpa [hz0] using hr0)
      simp only at hw
      obtain rfl := hdisj hj (by rw [← hw]; exact hmem i (u, w))
      rw [← himage j _ (hall (u, w)).le] at hj
      obtain ⟨p, hp, hpy⟩ := hj
      rw [(hslice j).injective (hpy.trans hw.symm)] at hp
      exact lt_irrefl _ (show r < r from hp)
  · ext y
    constructor
    · intro hy
      rcases D.mem_farSet_or_exists_tubePoint (r := 1 / 6) (by norm_num) (by norm_num) y with
        hfar | ⟨e', s, z, hz, rfl⟩
      · exact hfar
      obtain ⟨i, hi⟩ := hcover (e' := e') (s := s) hz
      rw [← himage i _ (by norm_num)] at hi
      obtain ⟨p, hp, hpy⟩ := hi
      refine absurd ⟨(i, p), ?_, hpy⟩ hy
      have hp' : ‖p.2‖ / (5 * ‖p.2‖ + 1) < 1 / 6 := hp
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hp'
      show ‖p.2‖ < 1
      linarith
    · rintro hy ⟨⟨i, p⟩, hp, rfl⟩
      have hm : ν (i, p) ∈ D.tubeSet (d (c i)) (1 / 6) := by
        rw [← himage i _ (by norm_num)]
        refine ⟨p, ?_, rfl⟩
        show ‖p.2‖ / (5 * ‖p.2‖ + 1) < 1 / 6
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith [show ‖p.2‖ < 1 from hp]
      obtain ⟨e', s, z, -, hz, he⟩ := hcyc hm
      exact D.tubePoint_notMem_farSet (by norm_num) e' s hz (he ▸ hy)

/-- **The space of a fundamental shadow link is a closed 3-manifold.** -/
theorem isClosedManifold_space : IsClosedManifold 3 D.Space := by
  have := D.t2Space_space
  have : CompactSpace D.Space := inferInstanceAs (CompactSpace (Quot D.Glued))
  have := D.t2Space_cellSpace
  have := D.compactSpace_cellSpace
  refine isClosedManifold_of_compactSpace fun y => ?_
  by_cases hy : y ∈ D.link
  · obtain ⟨n, ν, hν, hcore, -⟩ := D.exists_isOpenEmbedding_tubes
    obtain ⟨⟨i, u, w⟩, -, rfl⟩ := hcore.symm ▸ hy
    have hj : IsOpenEmbedding fun p : Circle × ℂ => ν (i, p) :=
      Manifold3.LinkTube.isOpenEmbedding_slice hν i
    let L : (EuclideanSpace ℝ (Fin 1) × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex, Module.finrank_prod])
    have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
    refine ⟨((hj.toOpenPartialHomeomorph _).symm.trans
      ((chartAt (EuclideanSpace ℝ (Fin 1)) u).prod (OpenPartialHomeomorph.refl ℂ))).trans
        L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    refine ⟨⟨(u, w), trivial, rfl⟩, ?_⟩
    rw [mem_preimage, show (hj.toOpenPartialHomeomorph _).symm (ν (i, u, w)) = (u, w) from
      hj.toOpenPartialHomeomorph_left_inv]
    exact ⟨mem_chart_source _ u, trivial⟩
  · let e₀ : ↥(TopManifold.boundary 3 D.CellSpace)ᶜ ≃ₜ ↥D.linkᶜ :=
      (Homeomorph.setCongr (congrArg compl D.boundary_cellSpace)).trans D.interiorHomeomorph
    have hopen : IsOpen (TopManifold.boundary 3 D.CellSpace)ᶜ := by
      have hc : IsClosed {x : Fin g × OctCell × Bool |
          ∃ i j, i ≠ j ∧ x.2.1.1 i + x.2.1.1 j = 5 / 6} := by
        simp only [ofPred_exists, ofPred_and]
        exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
          (isClosed_const).inter (isClosed_eq
            (((OctCell.continuous_coord i).comp (continuous_fst.comp continuous_snd)).add
              ((OctCell.continuous_coord j).comp (continuous_fst.comp continuous_snd)))
            continuous_const)
      rw [D.boundary_cellSpace]
      exact (hc.isCompact.image D.continuous_cellMk).isClosed.isOpen_compl
    have : Nonempty ↥(TopManifold.boundary 3 D.CellSpace)ᶜ := ⟨e₀.symm ⟨y, hy⟩⟩
    have : Nonempty ↥D.linkᶜ := ⟨⟨y, hy⟩⟩
    obtain ⟨Φ, hΦ⟩ | ⟨_, hb⟩ := D.isTopologicalManifold_cellSpace.2.2 (e₀.symm ⟨y, hy⟩).1
    swap
    · exact absurd hb (e₀.symm ⟨y, hy⟩).2
    let f := fun z => (e₀.symm z).1
    have hf : IsOpenEmbedding f :=
      hopen.isOpenEmbedding_subtypeVal.comp e₀.symm.isOpenEmbedding
    have hv : IsOpenEmbedding (Subtype.val : ↥D.linkᶜ → D.Space) :=
      D.isClosed_link.isOpen_compl.isOpenEmbedding_subtypeVal
    refine ⟨(hv.toOpenPartialHomeomorph _).symm.trans ((hf.toOpenPartialHomeomorph f).trans Φ), ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨⟨⟨y, hy⟩, trivial, rfl⟩, ?_⟩
    rw [mem_preimage, show (hv.toOpenPartialHomeomorph _).symm y = ⟨y, hy⟩ from
      hv.toOpenPartialHomeomorph_left_inv (x := ⟨y, hy⟩)]
    exact ⟨trivial, hΦ⟩

theorem octCell_mem_octFar (q : OctCell) : q.1 ∈ octFar (1 / 6) :=
  ⟨⟨q.2.1.1, fun i j h => (q.2.1.2 i j h).trans (by norm_num)⟩, q.2.2⟩

/-- A point of the cell in the block, by the blow up. -/
def cellBlock (q : OctCell) : Block :=
  ⟨blowUp q.1, (blowUp_mem (octFar_subset (by norm_num) (octCell_mem_octFar q))).1⟩

theorem cellBlock_permCell (π : Equiv.Perm (Fin 4)) (q : OctCell) :
    cellBlock (permCell π q) = permBlock π (cellBlock q) :=
  Subtype.ext (funext fun j => blowUp_perm π q.1 j)

theorem cellBlock_injective : Function.Injective cellBlock := fun q r h =>
  Subtype.ext (blowUp_injOn (octFar_subset (by norm_num) (octCell_mem_octFar q))
    (octFar_subset (by norm_num) (octCell_mem_octFar r)) (congrArg Subtype.val h))

theorem exists_cellBlock_eq_zero_iff (q : OctCell) :
    (∃ k, (cellBlock q).1 k = 0) ↔ ∃ k, q.1 k = 0 :=
  exists_congr fun k =>
    blowUp_eq_zero_iff (octFar_subset (by norm_num) (octCell_mem_octFar q)) k

/-- **The model of the exterior is an exterior of the link.** -/
theorem isExterior_cellSpace : Manifold3.IsExterior D.link D.CellSpace := by
  have := D.t2Space_space
  have := D.compactSpace_cellSpace
  obtain ⟨n, ν, hν, hcore, hfar⟩ := D.exists_isOpenEmbedding_tubes
  refine ⟨(isClosedManifold_iff_isTopologicalManifold.1 D.isClosedManifold_space).1,
    n, ν, hν, hcore, ?_⟩
  rw [hfar]
  let h : Fin g × OctCell × Bool → D.Space := fun x =>
    Quot.mk D.Glued (x.1, cellBlock x.2.1, x.2.2)
  have hiff : ∀ {x y}, D.cellMk x = D.cellMk y ↔ h x = h y := by
    rintro ⟨v, q, b⟩ ⟨w, r, c⟩
    rw [D.mk_cell_eq_iff]
    refine Iff.trans ?_ D.mk_eq_mk_iff.symm
    refine or_congr (and_congr Iff.rfl (and_congr cellBlock_injective.eq_iff.symm
      (or_congr Iff.rfl (exists_cellBlock_eq_zero_iff q).symm))) (exists_congr fun i =>
        and_congr (blowUp_eq_two_thirds_iff
          (octFar_subset (by norm_num) (octCell_mem_octFar q)) i).symm
          (and_congr Iff.rfl (and_congr ?_ (or_congr Iff.rfl ?_))))
    · refine cellBlock_injective.eq_iff.symm.trans ?_
      show cellBlock (permCell (D.gluing (v, i)) q) = cellBlock r ↔ _
      rw [cellBlock_permCell]
      rfl
    · refine (exists_cellBlock_eq_zero_iff _).symm.trans ?_
      show (∃ k, (cellBlock (permCell (D.gluing (v, i)) q)).1 k = 0) ↔ _
      rw [cellBlock_permCell]
      rfl
  have hmem : ∀ x, h x ∈ D.farSet (1 / 6) := fun x => ⟨_, ⟨_, octCell_mem_octFar x.2.1, rfl⟩, rfl⟩
  let Φ : D.CellSpace → ↥(D.farSet (1 / 6)) :=
    Quot.lift (fun x => ⟨h x, hmem x⟩) fun x y e => Subtype.ext (hiff.1 (Quot.sound e))
  have hh : Continuous h := continuous_quot_mk.comp (continuous_fst.prodMk
    (Continuous.prodMk (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_blowUpEquiv.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        fun x : Fin g × OctCell × Bool =>
          octFar_subset (by norm_num) (octCell_mem_octFar x.2.1)))) _)
      (continuous_snd.comp continuous_snd)))
  have hc : Continuous Φ := continuous_quot_lift _ (hh.subtype_mk hmem)
  have hi : Function.Injective Φ := by
    intro a b e
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact hiff.2 (congrArg Subtype.val e)
  have hs : Function.Surjective Φ := by
    rintro ⟨_, ⟨v, p, b⟩, ⟨q, hq, hqp⟩, rfl⟩
    refine ⟨D.cellMk (v, ⟨q, ⟨hq.1.1, fun i j hij => (hq.1.2 i j hij).trans (by norm_num)⟩,
      hq.2⟩, b), Subtype.ext ?_⟩
    exact congrArg (fun p => Quot.mk D.Glued (v, p, b)) (Subtype.ext hqp)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hi, hs⟩) hc⟩

end FundamentalShadowLink

end
