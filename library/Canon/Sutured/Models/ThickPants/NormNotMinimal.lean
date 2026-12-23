/-
The six vertical annuli in the class of `R(γ)` of the thickened pants.
-/
import Canon.Surface.ChiMinus.Sanity
import Canon.Sutured.Models.BallSurface
import Canon.Sutured.Models.ThickPants.Incompressible

/-!
# Six annuli in the class of `R(γ)`

A turn that falls from two rounds to none as the level rises from the end of `R₊` to the start of
`R₋` is dual to `R(γ)`.  Its fibre over `-1` is two vertical annuli at each wall, so the class of
`R(γ)`, whose complexity is two, has a representative of complexity zero: the thickened pants are
irreducible, `R(γ)` is incompressible and has no sphere, and still they are not taut.

## Main results

* `Sutured.ThickPants.not_isTaut_sutures`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured

namespace ThickPants

open Test (fraction fraction_exp exp_fraction fraction_mem continuousOn_fraction)

/-- The position of a level between the ends of `R₊` and `R₋`. -/
def blend (l : ℝ) : ℝ := max 0 (min 1 ((l - plusLevel) / (minusLevel - plusLevel)))

/-- The number of rounds left at a level. -/
def rounds (p : ThickPants) : ℝ := 2 * (1 - blend (topLevel p))

theorem continuous_rounds : Continuous rounds := by
  unfold rounds blend
  exact continuous_const.mul (continuous_const.sub
    (continuous_const.max (continuous_const.min
      ((continuous_topLevel.sub continuous_const).div_const _))))

theorem rounds_mem (p : ThickPants) : rounds p ∈ Icc (0 : ℝ) 2 := by
  have h0 : 0 ≤ blend (topLevel p) := le_max_left _ _
  have h1 : blend (topLevel p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact ⟨by unfold rounds; linarith, by unfold rounds; linarith⟩

theorem rounds_of_mem_rPlus {p : ThickPants} (hp : p ∈ sutures.rPlus) : rounds p = 2 := by
  have h : (topLevel p - plusLevel) / (minusLevel - plusLevel) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hp.2) (sub_nonneg.2 plusLevel_lt_minusLevel.le)
  rw [rounds, blend, max_eq_left ((min_le_right _ _).trans h)]
  norm_num

theorem rounds_of_mem_rMinus {p : ThickPants} (hp : p ∈ sutures.rMinus) : rounds p = 0 := by
  have h : 1 ≤ (topLevel p - plusLevel) / (minusLevel - plusLevel) :=
    (one_le_div (sub_pos.2 plusLevel_lt_minusLevel)).2 (by linarith [hp.2])
  rw [rounds, blend, min_eq_left h, max_eq_right zero_le_one]
  norm_num

/-- The level with a given number of rounds left. -/
def levelAt (s : ℝ) : ℝ := plusLevel + (1 - s / 2) * (minusLevel - plusLevel)

theorem levelAt_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 2) : levelAt s ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hd := sub_pos.2 plusLevel_lt_minusLevel
  have h1 : 0 < (1 - s / 2) * (minusLevel - plusLevel) := mul_pos (by linarith [hs.2]) hd
  have h2 : (1 - s / 2) * (minusLevel - plusLevel) < 1 * (minusLevel - plusLevel) :=
    mul_lt_mul_of_pos_right (by linarith [hs.1]) hd
  unfold levelAt
  constructor <;> linarith [plusLevel_pos, minusLevel_lt_half]

theorem blend_levelAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 2) : 2 * (1 - blend (levelAt s)) = s := by
  rw [blend, levelAt, add_sub_cancel_left, mul_div_assoc,
    div_self (sub_pos.2 plusLevel_lt_minusLevel).ne', mul_one,
    min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
  ring

theorem topLevel_eq_levelAt {p : ThickPants} (hp : rounds p ∈ Ioo (0 : ℝ) 2) :
    topLevel p = levelAt (rounds p) := by
  set a := (topLevel p - plusLevel) / (minusLevel - plusLevel) with ha
  have hb : blend (topLevel p) = a := by
    rcases le_or_gt a 0 with h | h
    · exfalso
      have : blend (topLevel p) = 0 := max_eq_left ((min_le_right _ _).trans h)
      simp [rounds, this] at hp
    rcases le_or_gt 1 a with h' | h'
    · exfalso
      have : blend (topLevel p) = 1 := by
        rw [blend, min_eq_left h', max_eq_right zero_le_one]
      simp [rounds, this] at hp
    · rw [blend, min_eq_right h'.le, max_eq_right h.le]
  have hd := (sub_pos.2 plusLevel_lt_minusLevel).ne'
  rw [levelAt, rounds, hb, ha]
  field_simp
  ring

theorem mem_wallRegion_of_rounds {p : ThickPants} (hp : rounds p ∈ Ioo (0 : ℝ) 2) :
    p ∈ wallRegion :=
  show topLevel p ∈ Ioo (0 : ℝ) (1 / 2) from topLevel_eq_levelAt hp ▸ levelAt_mem hp

/-- The turn as a map to the circle. -/
def turnMap : C(ThickPants, Circle) :=
  ⟨fun p => Circle.exp (2 * Real.pi * rounds p),
    Circle.exp.continuous.comp (continuous_const.mul continuous_rounds)⟩

/-- The number of whole rounds below a slab. -/
def below (b : Bool) : ℝ := if b then 1 else 0

theorem exp_add_below (b : Bool) (x : ℝ) :
    Circle.exp (2 * Real.pi * (x + below b)) = Circle.exp (2 * Real.pi * x) := by
  cases b
  · simp [below]
  · simp [below, mul_add]

/-- The points with a number of rounds left strictly between two integers. -/
def slab (b : Bool) : Set ThickPants := {p | rounds p ∈ Ioo (below b) (below b + 1)}

theorem rounds_mem_of_mem_slab {b : Bool} {p : ThickPants} (hp : p ∈ slab b) :
    rounds p ∈ Ioo (0 : ℝ) 2 := by
  have h : rounds p ∈ Ioo (below b) (below b + 1) := hp
  cases b <;> simp [below] at h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem turnMap_ne_one_of_mem {b : Bool} {p : ThickPants} (hp : p ∈ slab b) :
    turnMap p ≠ 1 := by
  have h : rounds p ∈ Ioo (below b) (below b + 1) := hp
  intro e
  have e' : Circle.exp (2 * Real.pi * (rounds p - below b)) = 1 := by
    rw [← exp_add_below b, sub_add_cancel]
    exact e
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e'
  have hn' : rounds p - below b = n := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  have h0 : (0 : ℤ) < n := by exact_mod_cast (hn' ▸ sub_pos.2 h.1 : (0 : ℝ) < n)
  have h1 : n < (1 : ℤ) := by exact_mod_cast (hn' ▸ sub_lt_iff_lt_add'.2 h.2 : (n : ℝ) < 1)
  omega

theorem fraction_turnMap {b : Bool} {p : ThickPants} (hp : p ∈ slab b) :
    fraction (turnMap p) + below b = rounds p := by
  have h : rounds p ∈ Ioo (below b) (below b + 1) := hp
  show fraction (Circle.exp (2 * Real.pi * rounds p)) + below b = _
  rw [← sub_add_cancel (rounds p) (below b), exp_add_below,
    fraction_exp (sub_pos.2 h.1) (by linarith [h.2])]

theorem fraction_add_below_mem (b : Bool) {w : Circle} (hw : w ≠ 1) :
    fraction w + below b ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := fraction_mem hw
  cases b <;> simp [below] <;> constructor <;> linarith

/-- The point of a slab over a point of the circle with given wall, direction and height. -/
def slabPoint (b : Bool) (q : ↥{w : Circle | w ≠ 1} × (Fin 3 × Circle × Icc (-1 : ℝ) 1)) :
    ThickPants :=
  ofWall (q.2.1, ⟨levelAt (fraction q.1.1 + below b),
    levelAt_mem (fraction_add_below_mem b q.1.2)⟩, q.2.2.1, q.2.2.2)

theorem rounds_slabPoint (b : Bool)
    (q : ↥{w : Circle | w ≠ 1} × (Fin 3 × Circle × Icc (-1 : ℝ) 1)) :
    rounds (slabPoint b q) = fraction q.1.1 + below b := by
  rw [rounds, slabPoint, topLevel_ofWall]
  exact blend_levelAt (fraction_add_below_mem b q.1.2)

theorem slabPoint_mem (b : Bool)
    (q : ↥{w : Circle | w ≠ 1} × (Fin 3 × Circle × Icc (-1 : ℝ) 1)) :
    slabPoint b q ∈ slab b := by
  obtain ⟨h0, h1⟩ := fraction_mem q.1.2
  show rounds (slabPoint b q) ∈ Ioo (below b) (below b + 1)
  rw [rounds_slabPoint]
  constructor <;> linarith

/-- A slab is a product over the circle without the point one. -/
def slabHomeo (b : Bool) :
    ↥(slab b) ≃ₜ ↥{w : Circle | w ≠ 1} × (Fin 3 × Circle × Icc (-1 : ℝ) 1) where
  toFun p := (⟨turnMap p.1, turnMap_ne_one_of_mem p.2⟩,
    let a := toWall ⟨p.1, mem_wallRegion_of_rounds (rounds_mem_of_mem_slab p.2)⟩
    (a.1, a.2.2))
  invFun q := ⟨slabPoint b q, slabPoint_mem b q⟩
  left_inv p := by
    refine Subtype.ext ?_
    let y : wallRegion := ⟨p.1, mem_wallRegion_of_rounds (rounds_mem_of_mem_slab p.2)⟩
    refine Eq.trans ?_ (ofWall_toWall y)
    refine congrArg ofWall (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
    show levelAt (fraction (turnMap p.1) + below b) = topLevel p.1
    rw [fraction_turnMap p.2, topLevel_eq_levelAt (rounds_mem_of_mem_slab p.2)]
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · show Circle.exp (2 * Real.pi * rounds (slabPoint b q)) = _
      rw [rounds_slabPoint, exp_add_below, exp_fraction]
    · exact congrArg (fun a : WallSpace => (a.1, a.2.2)) (wallHomeo.symm_apply_apply
        (q.2.1, ⟨levelAt (fraction q.1.1 + below b),
          levelAt_mem (fraction_add_below_mem b q.1.2)⟩, q.2.2))
  continuous_toFun := by
    have h : Continuous fun p : slab b =>
        toWall ⟨p.1, mem_wallRegion_of_rounds (rounds_mem_of_mem_slab p.2)⟩ :=
      continuous_toWall.comp (continuous_subtype_val.subtype_mk _)
    exact ((turnMap.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_fst.comp h).prodMk (continuous_snd.comp (continuous_snd.comp h)))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_ofWall.comp ?_) _
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.prodMk ?_
      (continuous_snd.comp continuous_snd))
    refine Continuous.subtype_mk ?_ _
    have hf : Continuous fun q : ↥{w : Circle | w ≠ 1} × (Fin 3 × Circle × Icc (-1 : ℝ) 1) =>
        fraction q.1.1 := continuousOn_fraction.domRestrict.comp continuous_fst
    unfold levelAt
    exact continuous_const.add ((continuous_const.sub ((hf.add continuous_const).div_const _)).mul
      continuous_const)

theorem union_slab : slab false ∪ slab true = turnMap ⁻¹' {w | w ≠ 1} := by
  refine Subset.antisymm (union_subset (fun p => turnMap_ne_one_of_mem)
    fun p => turnMap_ne_one_of_mem) fun p hp => ?_
  obtain ⟨h0, h2⟩ := rounds_mem p
  have hne : ∀ n : ℤ, rounds p ≠ n := fun n e => hp (by
    show Circle.exp (2 * Real.pi * rounds p) = 1
    rw [e, Circle.exp_eq_one]
    exact ⟨n, mul_comm _ _⟩)
  have a0 := hne 0
  have a1 := hne 1
  have a2 := hne 2
  push_cast at a0 a1 a2
  rcases lt_or_gt_of_ne a1 with h | h
  · exact Or.inl ⟨by simpa [below] using lt_of_le_of_ne h0 (Ne.symm a0), by simpa [below] using h⟩
  · exact Or.inr ⟨by simpa [below] using h,
      by simpa [below, one_add_one_eq_two] using lt_of_le_of_ne h2 a2⟩

theorem disjoint_slab : Disjoint (slab false) (slab true) :=
  disjoint_left.2 fun p (h : rounds p ∈ Ioo _ _) (h' : rounds p ∈ Ioo _ _) => by
    simp [below] at h h'
    linarith [h.2, h'.1]

/-- The fibre of the turn over `-1`. -/
def annuliFibre : Set ThickPants := turnMap ⁻¹' {Circle.exp Real.pi}

theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp [Circle.coe_exp] at this
  norm_num at this

theorem exists_product : ∃ (h : ↥(turnMap ⁻¹' {w | w ≠ 1}) ≃ₜ ↥{w : Circle | w ≠ 1} × ↥annuliFibre)
    (_ : ∀ x, ((h x).1 : Circle) = turnMap x),
    Nonempty ((Fin 3 × Circle × Icc (-1 : ℝ) 1) ⊕ (Fin 3 × Circle × Icc (-1 : ℝ) 1) ≃ₜ
      ↥annuliFibre) := by
  have ho : ∀ b, IsOpen (slab b) := fun b => isOpen_Ioo.preimage continuous_rounds
  obtain ⟨k, hk⟩ := Test.exists_homeomorph_prod_union (f := turnMap) (ho false) (ho true)
    disjoint_slab union_slab (slabHomeo false) (fun _ => rfl) (slabHomeo true) fun _ => rfl
  obtain ⟨e, he⟩ := Test.nonempty_homeomorph_prod_fibre k hk exp_pi_ne_one
  exact ⟨_, he, ⟨e⟩⟩

/-- A turn on the lift of a path is the change of the number of rounds. -/
theorem lift_sub (c : C(unitInterval, ThickPants)) (θ : C(unitInterval, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = turnMap (c t)) :
    θ 1 - θ 0 = 2 * Real.pi * (rounds (c 1) - rounds (c 0)) := by
  have hint : ∀ t, ∃ n : ℤ, (n : ℝ) = (θ t - 2 * Real.pi * rounds (c t)) / (2 * Real.pi) := by
    intro t
    have h : Circle.exp (θ t - 2 * Real.pi * rounds (c t)) = 1 := by
      rw [Circle.exp_sub, hθ]
      exact div_self' _
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  choose n hn using hint
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff,
      show ((↑) : ℤ → ℝ) ∘ n = fun t => (θ t - 2 * Real.pi * rounds (c t)) / (2 * Real.pi) from
        funext hn]
    exact (θ.continuous.sub (continuous_const.mul (continuous_rounds.comp c.continuous))).div_const _
  have e := congrArg (fun m : ℤ => (m : ℝ)) (PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0))
  simp only [hn] at e
  rw [div_left_inj' Real.two_pi_pos.ne'] at e
  linarith

theorem isHomologousToR_annuliFibre : sutures.IsHomologousToR annuliFibre := by
  obtain ⟨h, hh, -⟩ := exists_product
  refine ⟨turnMap, Circle.exp Real.pi, {w | w ≠ 1}, h, ?_, exp_pi_ne_one,
    isOpen_compl_singleton, exp_pi_ne_one, rfl, hh, ?_⟩
  · rintro p (hp | hp)
    · show Circle.exp _ = 1
      rw [rounds_of_mem_rPlus hp, mul_comm, Circle.exp_eq_one]
      exact ⟨2, by push_cast; ring⟩
    · show Circle.exp _ = 1
      rw [rounds_of_mem_rMinus hp, mul_zero, Circle.exp_zero]
  · intro c θ hθ
    have e := lift_sub c θ hθ
    constructor
    · intro hcc
      rw [hcc, sub_self, mul_zero] at e
      linarith
    · intro h0 h1
      have key : ∀ p ∈ sutures.surfaceR,
          rounds p = 2 * (@ite ℝ (p ∈ sutures.rPlus) (Classical.propDecidable _) 1 0) := by
        rintro p (hp | hp)
        · rw [rounds_of_mem_rPlus hp, if_pos hp, mul_one]
        · rw [rounds_of_mem_rMinus hp,
            if_neg fun h => disjoint_left.1 sutures.disjoint_rPlus_rMinus h hp, mul_zero]
      rw [e, key _ h0, key _ h1]
      ring

theorem hasChiMinus_annuliFibre : Surface.HasChiMinus annuliFibre 0 := by
  obtain ⟨-, -, ⟨e⟩⟩ := exists_product
  let e' : (Fin 3 ⊕ Fin 3) × (Circle × Icc (-1 : ℝ) 1) ≃ₜ ↥annuliFibre :=
    Homeomorph.sumProdDistrib.trans e
  refine Surface.HasChiMinus.of_homeomorph ?_ e'
  have h := Surface.hasChiMinus_of_fintype
    (fun k : Fin 3 ⊕ Fin 3 => {q : (Fin 3 ⊕ Fin 3) × (Circle × Icc (-1 : ℝ) 1) | q.1 = k})
    (fun _ => 0) (fun _ => 2) (fun k => (isOpen_discrete {k}).preimage continuous_fst)
    (fun j k hjk => disjoint_left.2 fun q hj hk => hjk (hj.symm.trans hk))
    (eq_univ_of_forall fun q => mem_iUnion.2 ⟨q.1, rfl⟩) fun k => ?_
  · simpa [Surface.chiMinusOfType] using h
  · refine (isOfType_circle_prod_Icc (show (-1 : ℝ) < 1 by norm_num)).of_homeomorph
      { toFun := fun x => ⟨(k, x), rfl⟩
        invFun := fun q => q.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl
        continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
        continuous_invFun := continuous_snd.comp continuous_subtype_val }

/-- The thickened pants are not taut: six annuli have less complexity than `R(γ)`. -/
theorem not_isTaut_sutures : ¬ sutures.IsTaut := fun ⟨_, _, _, c, hc, hmin⟩ => by
  have h2 : c = 2 := Surface.ChiMinusSanity.hasChiMinus_unique hc hasChiMinus_surfaceR
  have h0 := hmin _ _ isHomologousToR_annuliFibre hasChiMinus_annuliFibre
  omega

end ThickPants

end Sutured
