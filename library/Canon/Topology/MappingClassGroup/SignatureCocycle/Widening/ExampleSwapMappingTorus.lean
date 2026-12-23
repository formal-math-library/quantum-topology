import Canon.Topology.MappingClassGroup.SignatureCocycle
import Mathlib.Topology.Instances.AddCircle.Real

open Set Topology

noncomputable section

namespace MappingClassGroup.SignatureCocycleWidening.SwapMappingTorus

/-- The swap of the two points of `Bool` (discrete), `b ↦ ¬ b`, as a self-homeomorphism.
See more: ours (the monodromy of the example). BDSV §7.5.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def swap : Bool ≃ₜ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The swap is not the identity: it moves `true` to `false`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem swap_true : swap true = false := rfl

/-- In the mapping torus of the swap, `(b, 0)` is glued to `(¬ b, 1)`: the end of one sheet is
the start of the other.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§7.5; the instance at the swap is ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem mk_zero_eq (b : Bool) :
    (Quot.mk _ (b, 0) : swap.MappingTorus) = Quot.mk _ (!b, 1) :=
  Quot.sound ⟨rfl, rfl, rfl⟩

/-- The circle coordinate on `Bool × [0, 1]`: `(b, t) ↦ t + [b = true]` in `ℝ / 2ℤ`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def coord (p : Bool × unitInterval) : AddCircle (2 : ℝ) :=
  ((p.2 : ℝ) + if p.1 then 1 else 0 : ℝ)

/-- The circle coordinate is continuous (`Bool` is discrete).
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem continuous_coord : Continuous coord :=
  (AddCircle.continuous_mk' (2 : ℝ)).comp ((continuous_subtype_val.comp continuous_snd).add
    ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
      continuous_fst))

/-- The circle coordinate respects the gluing `(b, 0) ∼ (¬ b, 1)` of the swap's mapping torus.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem coord_glue (p q : Bool × unitInterval) (h : p.2 = 0 ∧ q.2 = 1 ∧ q.1 = swap p.1) :
    coord p = coord q := by
  obtain ⟨b, t⟩ := p
  obtain ⟨c, s⟩ := q
  obtain ⟨ht, hs, hc⟩ := h
  change t = 0 at ht
  change s = 1 at hs
  change c = !b at hc
  subst ht hs hc
  cases b
  · show (((0 : ℝ) + 0 : ℝ) : AddCircle (2 : ℝ)) = (((1 : ℝ) + 1 : ℝ) : AddCircle (2 : ℝ))
    norm_num [AddCircle.coe_period]
  · show (((0 : ℝ) + 1 : ℝ) : AddCircle (2 : ℝ)) = (((1 : ℝ) + 0 : ℝ) : AddCircle (2 : ℝ))
    norm_num

/-- The circle coordinate `M_swap → ℝ / 2ℤ`, `[(b, t)] ↦ t + [b = true]`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def toCircle : swap.MappingTorus → AddCircle (2 : ℝ) :=
  Quot.lift coord coord_glue

/-- The circle coordinate on `M_swap` is continuous for the quotient topology.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem continuous_toCircle : Continuous toCircle :=
  continuous_quot_lift _ continuous_coord

/-- In `ℝ / 2ℤ` the class of `1` is not zero (`1` is not an even integer).
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem one_ne_zero_addCircle : ((1 : ℝ) : AddCircle (2 : ℝ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul] at hn
  have h2 : n * 2 = 1 := by exact_mod_cast hn
  omega

/-- Non-degenerate: in the mapping torus of the swap, the two ends `(true, 0)` and `(true, 1)`
of the sheet `true` are NOT glued (the circle coordinate takes the values `1` and `0`), whereas
for the identity of the same two points they are.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem swap_ends_ne_refl_ends_eq :
    (Quot.mk _ (true, 0) : swap.MappingTorus) ≠ Quot.mk _ (true, 1) ∧
      (Quot.mk _ (true, 0) : (Homeomorph.refl Bool).MappingTorus) = Quot.mk _ (true, 1) := by
  refine ⟨fun h => one_ne_zero_addCircle ?_, Quot.sound ⟨rfl, rfl, rfl⟩⟩
  have := congrArg toCircle h
  change (((0 : ℝ) + 1 : ℝ) : AddCircle (2 : ℝ)) = (((1 : ℝ) + 1 : ℝ) : AddCircle (2 : ℝ))
    at this
  rwa [zero_add, one_add_one_eq_two, AddCircle.coe_period] at this

/-- A point of `[0, 1]` whose real value is `0` is the point `0`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem eq_zero_of_coe {t : unitInterval} (h : (t : ℝ) = 0) : t = 0 := Subtype.ext h

/-- A point of `[0, 1]` whose real value is `1` is the point `1`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem eq_one_of_coe {t : unitInterval} (h : (t : ℝ) = 1) : t = 1 := Subtype.ext h

/-- The sheet offset `[b = true]` lies in `[0, 1]`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem ite_bounds (b : Bool) :
    (0 : ℝ) ≤ (if b then 1 else 0) ∧ (if b then (1 : ℝ) else 0) ≤ 1 := by
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> norm_num

/-- The circle coordinate is injective on the swap's mapping torus: the only points of
`Bool × [0, 1]` with the same coordinate mod 2 are those that the gluing identifies.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem toCircle_injective : Function.Injective toCircle := by
  intro x y hxy
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  obtain ⟨b, t⟩ := p
  obtain ⟨c, s⟩ := q
  change coord (b, t) = coord (c, s) at hxy
  have h0 : ((((t : ℝ) + if b then 1 else 0) - ((s : ℝ) + if c then 1 else 0) : ℝ) :
      AddCircle (2 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.2 hxy
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 : ℝ)).1 h0
  rw [zsmul_eq_mul] at hn
  have ht := t.2
  have hs := s.2
  have hb := ite_bounds b
  have hc := ite_bounds c
  simp only [Set.mem_Icc] at ht hs
  have hn1 : (n : ℝ) ≤ 1 := by linarith
  have hn2 : (-1 : ℝ) ≤ n := by linarith
  have hn1' : n ≤ 1 := by exact_mod_cast hn1
  have hn2' : -1 ≤ n := by exact_mod_cast hn2
  have hn3 : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hn3 with rfl | rfl | rfl <;> cases b <;> cases c <;>
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Bool.false_eq_true, if_true,
      if_false] at hn <;>
    first
    | (have hts : t = s := Subtype.ext (by linarith)
       subst hts
       rfl)
    | (have h1 : t = 0 := eq_zero_of_coe (by linarith)
       have h2 : s = 1 := eq_one_of_coe (by linarith)
       subst h1 h2
       exact mk_zero_eq _)
    | (have h1 : t = 1 := eq_one_of_coe (by linarith)
       have h2 : s = 0 := eq_zero_of_coe (by linarith)
       subst h1 h2
       first
       | exact (mk_zero_eq true).symm
       | exact (mk_zero_eq false).symm)

/-- Every point of `ℝ / 2ℤ` is the circle coordinate of a point of the swap's mapping torus:
a representative `r ∈ [0, 2)` comes from `(false, r)` if `r ≤ 1`, from `(true, r - 1)` else.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem toCircle_surjective : Function.Surjective toCircle := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hr := toIcoMod_mem_Ico (two_pos : (0 : ℝ) < 2) 0 x
  have hx : ((toIcoMod (two_pos : (0 : ℝ) < 2) 0 x : ℝ) : AddCircle (2 : ℝ)) =
      (x : AddCircle (2 : ℝ)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨-toIcoDiv (two_pos : (0 : ℝ) < 2) 0 x, by rw [toIcoMod_sub_self, neg_smul]⟩
  simp only [Set.mem_Ico, zero_add] at hr
  rw [← hx]
  by_cases h1 : toIcoMod (two_pos : (0 : ℝ) < 2) 0 x ≤ 1
  · refine ⟨Quot.mk _ (false, ⟨toIcoMod (two_pos : (0 : ℝ) < 2) 0 x, hr.1, h1⟩), ?_⟩
    simp [toCircle, coord]
  · refine ⟨Quot.mk _ (true, ⟨toIcoMod (two_pos : (0 : ℝ) < 2) 0 x - 1, by linarith,
      by linarith⟩), ?_⟩
    simp [toCircle, coord]

/-- The circle coordinate as a bijection `M_swap ≃ ℝ / 2ℤ`.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def equivCircle : swap.MappingTorus ≃ AddCircle (2 : ℝ) :=
  Equiv.ofBijective toCircle ⟨toCircle_injective, toCircle_surjective⟩

/-- The mapping torus of the swap of two points is a circle: `M_swap ≃ₜ ℝ / 2ℤ` (a continuous
bijection from a compact space onto a Hausdorff one).
See more: ours (the standard computation: the mapping torus of a cyclic permutation of `n` points
is one circle).
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
def homeomorphCircle : swap.MappingTorus ≃ₜ AddCircle (2 : ℝ) :=
  haveI : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  Continuous.homeoOfEquivCompactToT2 (f := equivCircle) continuous_toCircle

/-- Non-degenerate, by a count of components: the mapping torus of the swap of two points is
connected (one circle), that of the identity of the same two points is not.
See more: ours.
Catalogue: qt-def-mapping-torus-of-a-surface-diffeomorphism. -/
theorem connected_swap_not_connected_refl :
    ConnectedSpace swap.MappingTorus ∧
      ¬ ConnectedSpace (Homeomorph.refl Bool).MappingTorus := by
  refine ⟨?_, fun h => ?_⟩
  · have : ConnectedSpace (AddCircle (2 : ℝ)) :=
      (QuotientAddGroup.mk'_surjective _).connectedSpace (AddCircle.continuous_mk' (2 : ℝ))
    exact homeomorphCircle.symm.surjective.connectedSpace homeomorphCircle.symm.continuous
  · have hπ : Continuous (Quot.lift (fun p : Bool × unitInterval => p.1)
        (fun _ _ hpq => hpq.2.2.symm) : (Homeomorph.refl Bool).MappingTorus → Bool) :=
      continuous_quot_lift _ continuous_fst
    have := PreconnectedSpace.constant h.toPreconnectedSpace hπ
      (x := Quot.mk _ (true, 0)) (y := Quot.mk _ (false, 0))
    exact Bool.noConfusion (this : true = false)

end MappingClassGroup.SignatureCocycleWidening.SwapMappingTorus
