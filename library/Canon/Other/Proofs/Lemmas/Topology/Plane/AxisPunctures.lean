import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PuncturedPlane
import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Mathlib.Analysis.Complex.Basic

/-!
# The fundamental group of the plane without the first points of the axis

The plane without the points `0, …, n - 1` is covered by two simply connected slit planes, which
miss the vertical rays up, respectively down, from these points. Hence its fundamental group at a
point below the axis is free on the counterclockwise lassos round the points.

## Main definitions

* `Canon.AxisPunctures.slit`: the slit planes;
* `Canon.AxisPunctures.lasso`: the lassos.

## Main results

* `Canon.AxisPunctures.mk_eq_mk`: paths in one slit plane with the same ends are homotopic;
* `Canon.AxisPunctures.bijective_lift_lasso`: the lassos generate freely.
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon.AxisPunctures

variable {n : ℕ} {ε : ℝ}

/-- The plane without the first `n` points of the axis. -/
def complement (n : ℕ) : Set ℂ := {z | ∀ k : Fin n, z ≠ ((k : ℕ) : ℂ)}

theorem isOpen_complement : IsOpen (complement n) := by
  simp only [complement, ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_ne

theorem mem_complement_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ∈ complement n := fun k hk => h
  (by rw [hk, Complex.natCast_im])

/-- The points off the vertical rays from the punctures on the side away from `ε`. -/
def slit (n : ℕ) (ε : ℝ) : Set (complement n) :=
  {z | ∀ k : Fin n, z.1.re = (k : ℕ) → 0 < ε * z.1.im}

theorem isOpen_slit : IsOpen (slit n ε) := by
  simp only [slit, ofPred_forall]
  refine isOpen_iInter_of_finite fun k => ?_
  rw [show {z : complement n | z.1.re = (k : ℕ) → 0 < ε * z.1.im} =
      {z : complement n | z.1.re ≠ ((k : ℕ) : ℝ)} ∪ {z : complement n | 0 < ε * z.1.im} by
    ext z; simp [imp_iff_not_or]]
  exact (isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
    (isOpen_lt continuous_const
      (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)))

/-- A point of the closed half plane on a side lies in the slit plane of that side. -/
theorem mem_slit_of_im (hε : ε ≠ 0) {z : complement n} (h : 0 ≤ ε * z.1.im) : z ∈ slit n ε :=
  fun k hk => h.lt_of_ne fun h0 => z.2 k (Complex.ext (by rw [hk, Complex.natCast_re])
    (by rw [(mul_eq_zero.1 h0.symm).resolve_left hε, Complex.natCast_im]))

/-- A point on no vertical line through a puncture lies in both slit planes. -/
theorem mem_slit_of_re {z : complement n} (h : ∀ k : Fin n, z.1.re ≠ (k : ℕ)) : z ∈ slit n ε :=
  fun k hk => absurd hk (h k)

/-- The plane without the first points of the axis as the plane without the centres of the holes
of the standard surface, turned upside down. -/
def equivPuncturedPlane (n : ℕ) : complement n ≃ₜ StandardSurface.PuncturedPlane n where
  toFun z := ⟨(3 * (z.1.re + 1), -z.1.im), fun k h => z.2 k <| by
    have h' := Prod.ext_iff.1 h
    exact Complex.ext (by rw [Complex.natCast_re]; linarith [h'.1])
      (by rw [Complex.natCast_im]; linarith [h'.2])⟩
  invFun w := ⟨⟨w.1.1 / 3 - 1, -w.1.2⟩, fun k h => w.2 k <| by
    have h' := Complex.ext_iff.1 h
    rw [Complex.natCast_re, Complex.natCast_im] at h'
    exact Prod.ext (show w.1.1 = _ by linarith [h'.1]) (show w.1.2 = 0 by linarith [h'.2])⟩
  left_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv w := Subtype.ext (Prod.ext (by simp; ring) (by simp))
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).div_const 3).sub continuous_const |>.prodMk
        (continuous_snd.comp continuous_subtype_val).neg)

theorem re_equivPuncturedPlane {z : complement n} {k : Fin n}
    (h : (equivPuncturedPlane n z).1.1 = 3 * (((k : ℕ) : ℝ) + 1)) : z.1.re = (k : ℕ) := by
  change 3 * (z.1.re + 1) = _ at h
  linarith

/-- Paths in one slit plane with the same ends are homotopic. -/
theorem mk_eq_mk (hε : ε = 1 ∨ ε = -1) {a b : complement n} (p q : Path a b)
    (hp : ∀ t, p t ∈ slit n ε) (hq : ∀ t, q t ∈ slit n ε) : mk p = mk q := by
  let e := equivPuncturedPlane n
  have hS : ∀ z ∈ slit n ε, ∀ i : Fin n, (e z).1.1 = 3 * (((i : ℕ) : ℝ) + 1) →
      0 < -ε * (e z).1.2 := fun z hz i hi => by
    show 0 < -ε * -z.1.im
    linarith [hz i (re_equivPuncturedPlane hi)]
  let c : StandardSurface.SlitPlane n (-ε) := ⟨e a, hS a (p.source ▸ hp 0)⟩
  let d : StandardSurface.SlitPlane n (-ε) := ⟨e b, hS b (p.target ▸ hp 1)⟩
  let lift : ∀ r : Path a b, (∀ t, r t ∈ slit n ε) → Path c d := fun r hr =>
    { toFun := fun t => ⟨e (r t), hS _ (hr t)⟩
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp r.continuous) _
      source' := Subtype.ext (congrArg e r.source)
      target' := Subtype.ext (congrArg e r.target) }
  let back : C(StandardSurface.SlitPlane n (-ε), complement n) :=
    ⟨fun w => e.symm w.1, e.symm.continuous.comp continuous_subtype_val⟩
  have hback : ∀ (r : Path a b) (hr : ∀ t, r t ∈ slit n ε), (mk (lift r hr)).map back =
      (mk r).cast (e.symm_apply_apply a) (e.symm_apply_apply b) := fun r hr => by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg mk (Path.ext (funext fun t => e.symm_apply_apply (r t)))
  have h := StandardSurface.loop_homotopic_refl (-ε)
    (hε.elim (fun h => .inr (by rw [h])) fun h => .inl (by rw [h, neg_neg]))
    ((lift p hp).trans (lift q hq).symm)
  have h2 : mk (lift p hp) = mk (lift q hq) := by
    have h1 := Path.Homotopic.Quotient.eq.2 h
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1
    calc mk (lift p hp) = ((mk (lift p hp)).trans (mk (lift q hq)).symm).trans
          (mk (lift q hq)) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
      _ = _ := by rw [h1, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  have h3 := congrArg (fun r : Quotient c d => r.map back) h2
  rw [hback p hp, hback q hq] at h3
  simpa using congrArg (fun r : Quotient _ _ =>
    r.cast (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm) h3

/-- The straight path between two points of the slit plane is in it when its points are. -/
theorem joinedIn_segment {a b : complement n}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ hz : AffineMap.lineMap a.1 b.1 t ∈ complement n,
      (⟨_, hz⟩ : complement n) ∈ slit n ε) : JoinedIn (slit n ε) a b :=
  ⟨{ toFun := fun t => ⟨AffineMap.lineMap a.1 b.1 (t : ℝ), (h t t.2).1⟩
     continuous_toFun :=
      (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
     source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
     target' := Subtype.ext (AffineMap.lineMap_apply_one _ _) }, fun t => (h t t.2).2⟩

/-- A point on the side of a slit plane, vertically below or above a point of it. -/
theorem joinedIn_vertical {a b : complement n} (hre : a.1.re = b.1.re)
    (ha : a ∈ slit n ε) (hb : 0 < ε * b.1.im) : JoinedIn (slit n ε) a b := by
  refine joinedIn_segment fun t ht => ?_
  set z : ℂ := AffineMap.lineMap a.1 b.1 t with hz
  have hzre : z.re = a.1.re := by simp [hz, AffineMap.lineMap_apply_module, hre]; ring
  have him : z.im = (1 - t) * a.1.im + t * b.1.im := by
    simp [hz, AffineMap.lineMap_apply_module]
  have key : ∀ k : Fin n, z.re = (k : ℕ) → 0 < ε * z.im := fun k hk => by
    have h1 := ha k (hzre ▸ hk)
    rw [him, mul_add, mul_left_comm, mul_left_comm ε t]
    rcases ht.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) h1.le) (mul_pos h0 hb)
    · subst h0; simpa using h1
  exact ⟨fun k hk => absurd (key k (by rw [hk, Complex.natCast_re])) (by
    rw [hk, Complex.natCast_im]; simp), key⟩

/-- Two points on the side of a slit plane are joined in it. -/
theorem joinedIn_of_im {a b : complement n} (ha : 0 < ε * a.1.im) (hb : 0 < ε * b.1.im) :
    JoinedIn (slit n ε) a b := by
  refine joinedIn_segment fun t ht => ?_
  have h : 0 < ε * (AffineMap.lineMap a.1 b.1 t : ℂ).im := by
    rw [show (AffineMap.lineMap a.1 b.1 t : ℂ).im = (1 - t) * a.1.im + t * b.1.im by
      simp [AffineMap.lineMap_apply_module], mul_add, mul_left_comm, mul_left_comm ε t]
    rcases ht.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) ha.le) (mul_pos h0 hb)
    · subst h0; simpa using ha
  exact ⟨mem_complement_of_im_ne_zero (right_ne_zero_of_mul h.ne'), fun _ _ => h⟩

variable (n)

/-- The base point below the axis. -/
def base : complement n := ⟨-Complex.I, mem_complement_of_im_ne_zero (by simp)⟩

/-- The point of the axis in the gap to the left of the puncture `j`. -/
def gap (j : ℕ) : complement n := ⟨((j : ℝ) - 1 / 2 : ℝ), fun k hk => by
  have h := congrArg Complex.re hk
  rw [Complex.ofReal_re, Complex.natCast_re] at h
  have h2 : ((2 * j : ℕ) : ℝ) = ((2 * (k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective (R := ℝ) h2
  omega⟩

variable {n}

theorem gap_re (j : ℕ) : (gap n j).1.re = (j : ℝ) - 1 / 2 := Complex.ofReal_re _

theorem gap_mem_slit (j : ℕ) : gap n j ∈ slit n ε := mem_slit_of_re fun k h => by
  rw [gap_re] at h
  have h2 : ((2 * j : ℕ) : ℝ) = ((2 * (k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective (R := ℝ) h2
  omega

/-- The base point is joined to every gap below the axis. -/
theorem joinedIn_base (j : ℕ) : JoinedIn (slit n (-1)) (base n) (gap n j) := by
  let v : complement n := ⟨⟨(j : ℝ) - 1 / 2, -1⟩, mem_complement_of_im_ne_zero (by simp)⟩
  exact (joinedIn_of_im (a := base n) (b := v) (by simp [base]) (by simp [v])).trans
    (joinedIn_vertical (b := v) (gap_re j) (gap_mem_slit j) (by simp [v])).symm

/-- Two gaps are joined above the axis. -/
theorem joinedIn_gaps (i j : ℕ) : JoinedIn (slit n 1) (gap n i) (gap n j) := by
  let v : ℕ → complement n := fun j =>
    ⟨⟨(j : ℝ) - 1 / 2, 1⟩, mem_complement_of_im_ne_zero (by simp)⟩
  exact ((joinedIn_vertical (b := v i) (gap_re i) (gap_mem_slit i) (by simp [v])).trans
    (joinedIn_of_im (by simp [v]) (by simp [v]))).trans
      (joinedIn_vertical (b := v j) (gap_re j) (gap_mem_slit j) (by simp [v])).symm

/-- The class of the paths from the base point to a gap below the axis. -/
def below (n j : ℕ) : Quotient (base n) (gap n j) := mk (joinedIn_base j).somePath

/-- The class of the paths between two gaps above the axis. -/
def above (n i j : ℕ) : Quotient (gap n i) (gap n j) := mk (joinedIn_gaps i j).somePath

theorem mk_eq_below {j : ℕ} (p : Path (base n) (gap n j)) (hp : ∀ t, p t ∈ slit n (-1)) :
    mk p = below n j :=
  mk_eq_mk (.inr rfl) _ _ hp (joinedIn_base j).somePath_mem

theorem mk_eq_above {i j : ℕ} (p : Path (gap n i) (gap n j)) (hp : ∀ t, p t ∈ slit n 1) :
    mk p = above n i j :=
  mk_eq_mk (.inl rfl) _ _ hp (joinedIn_gaps i j).somePath_mem

theorem mk_eq_symm_trans_below {i j : ℕ} (p : Path (gap n i) (gap n j))
    (hp : ∀ t, p t ∈ slit n (-1)) : mk p = (below n i).symm.trans (below n j) := by
  rw [below, below, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_mk (.inr rfl) _ _ hp fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.symm_apply]; exact (joinedIn_base i).somePath_mem _
  · exact (joinedIn_base j).somePath_mem _

theorem above_trans (i j l : ℕ) : (above n i j).trans (above n j l) = above n i l := by
  conv_lhs => rw [above, above, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_above _ fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  exacts [(joinedIn_gaps i j).somePath_mem _, (joinedIn_gaps j l).somePath_mem _]

theorem above_self (i : ℕ) : above n i i = Quotient.refl (gap n i) := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact (mk_eq_above _ fun _ => gap_mem_slit i).symm

/-- The loop that goes up below the gap `i` and comes down below the gap `j`. -/
def span (n i j : ℕ) : FundamentalGroup (complement n) (base n) :=
  FundamentalGroup.fromPath (((below n i).trans (above n i j)).trans (below n j).symm)

theorem span_trans (i j l : ℕ) : span n j l * span n i j = span n i l := by
  rw [FundamentalGroup.mul_def]
  simp only [span, FundamentalGroup.fromPath]
  rw [Path.Homotopic.Quotient.trans_assoc (below n i) (above n i l), ← above_trans i j l]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc ((below n j).symm) (below n j),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem span_self (i : ℕ) : span n i i = 1 := by
  rw [span, above_self, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- The counterclockwise lasso round the puncture `k`. -/
def lasso (n : ℕ) (k : Fin n) : FundamentalGroup (complement n) (base n) :=
  span n (k + 1) k

/-- The lassos generate freely. -/
theorem bijective_lift_lasso (n : ℕ) :
    Function.Bijective (FreeGroup.lift (lasso n)) := by
  constructor
  · -- values in the free group
    let K : ℕ → FreeGroup (Fin n) := fun j => Nat.rec 1
      (fun j K => (if h : j < n then (FreeGroup.of (⟨j, h⟩ : Fin n))⁻¹ else 1) * K) j
    obtain ⟨Ψ, hΨ, hΨA, hΨB⟩ := StandardSurface.exists_planeValue (g := n) K
    let e : C(complement n, StandardSurface.PuncturedPlane n) := equivPuncturedPlane n
    let V : ∀ a b : complement n, Quotient a b → FreeGroup (Fin n) := fun a b q =>
      Ψ (e a) (e b) (q.map e)
    have hV : ∀ (a b c : complement n) (γ : Quotient a b) (δ : Quotient b c),
        V a c (γ.trans δ) = V b c δ * V a b γ := fun a b c γ δ => by
      induction γ, δ using Path.Homotopic.Quotient.ind₂ with | _ p q => ?_
      show Ψ _ _ ((mk p).trans (mk q) |>.map e) = _
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.Homotopic.Quotient.mk_trans]
      exact hΨ _ _ _ _ _
    have hVs : ∀ (a b : complement n) (γ : Quotient a b), V b a γ.symm = (V a b γ)⁻¹ :=
      fun a b γ => by
        have h1 := hV _ _ _ γ γ.symm
        have h2 := hV a a a (.refl a) (.refl a)
        rw [Path.Homotopic.Quotient.refl_trans] at h2
        rw [Path.Homotopic.Quotient.trans_symm, mul_eq_left.1 h2.symm] at h1
        exact eq_inv_of_mul_eq_one_left h1.symm
    have hbelow : ∀ j, V _ _ (below n j) = 1 := fun j => by
      refine hΨA _ _ _ fun t i hi => ?_
      have h := (joinedIn_base (n := n) j).somePath_mem t i (re_equivPuncturedPlane hi)
      show 0 < -((joinedIn_base (n := n) j).somePath t).1.im
      linarith
    have habove : ∀ i j, i ≤ n → j ≤ n → V _ _ (above n i j) = K j * (K i)⁻¹ := by
      intro i j hi hj
      refine (hΨB _ _ _ fun t l hl => ?_).trans ?_
      · have h := (joinedIn_gaps (n := n) i j).somePath_mem t l (re_equivPuncturedPlane hl)
        show -((joinedIn_gaps (n := n) i j).somePath t).1.im < 0
        linarith
      have hc : ∀ j ≤ n, StandardSurface.leftCount n (e (gap n j)).1.1 = j := fun j hj => by
        rw [StandardSurface.leftCount, show (Finset.univ.filter fun l : Fin n =>
            3 * (((l : ℕ) : ℝ) + 1) < (e (gap n j)).1.1) =
            Finset.univ.filter fun l : Fin n => (l : ℕ) < j from ?_]
        · simp [Fin.card_filter_val_lt, hj]
        refine Finset.filter_congr fun l _ => ?_
        show 3 * (((l : ℕ) : ℝ) + 1) < 3 * ((gap n j).1.re + 1) ↔ _
        rw [gap_re]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_contra hle
          have : (j : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hle
          linarith
        · have : ((l : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith
      rw [hc i hi, hc j hj]
    let f : FundamentalGroup (complement n) (base n) →* FreeGroup (Fin n) :=
      MonoidHom.mk' (fun γ => V _ _ γ) fun γ δ => hV _ _ _ δ γ
    refine Function.LeftInverse.injective (g := f) fun w => ?_
    refine DFunLike.congr_fun (f := f.comp (FreeGroup.lift (lasso n))) (g := MonoidHom.id _)
      (FreeGroup.ext_hom _ _ fun k => ?_) w
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, lasso, span]
    show V _ _ (((below n (k + 1)).trans (above n (k + 1) k)).trans (below n k).symm) = _
    rw [hV, hV, hVs, hbelow, hbelow, habove _ _ k.2 k.2.le]
    simp [K, k.2]
  · -- the lassos generate
    set H := (FreeGroup.lift (lasso n)).range
    have hspan : ∀ i ≤ n, span n i 0 ∈ H := fun i hi => by
      induction i with
      | zero => rw [span_self]; exact one_mem H
      | succ i ih =>
        rw [← span_trans (i + 1) i 0]
        exact mul_mem (ih (by omega)) ⟨FreeGroup.of (⟨i, hi⟩ : Fin n), by simp [lasso]⟩
    intro γ
    suffices h : ∀ (g : Fin (n + 1)) (w : Quotient (gap n 0) (gap n g)),
        FundamentalGroup.fromPath (((below n 0).trans w).trans (below n g).symm) ∈ H by
      have h0 := h 0 (((below n 0).symm.trans γ.toPath).trans (below n 0))
      simp only [Fin.val_zero, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h0
      rw [← Path.Homotopic.Quotient.trans_assoc (below n 0) (below n 0).symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans] at h0
      exact h0
    let U : Bool → Set (complement n) := fun s => slit n (bif s then 1 else -1)
    let M : Fin (n + 1) → Set (complement n) := fun g =>
      {z | ∀ k : Fin n, ((k : ℕ) < g → ((k : ℕ) : ℝ) < z.1.re) ∧
        ((g : ℕ) ≤ k → z.1.re < (k : ℕ))}
    have hgapM : ∀ g, gap n g ∈ M g := fun g k => by
      rw [gap_re]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : ((k : ℕ) : ℝ) + 1 ≤ (g : ℕ) := by exact_mod_cast h
        linarith
      · have : ((g : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
        linarith
    intro g w
    refine induction_on_gates (X := complement n) (ι := Bool) (U := U)
      (m := fun g : Fin (n + 1) => gap n g) (M := M) (g₀ := 0) (P := fun g w =>
        FundamentalGroup.fromPath (((below n 0).trans w).trans (below n g).symm) ∈ H)
      (fun s => isOpen_slit) (fun z => ?_) hgapM (fun g => ?_) ?_ ?_ ?_ w
    · rcases le_total 0 z.1.im with h | h
      · exact ⟨true, mem_slit_of_im one_ne_zero (by simpa using h)⟩
      · exact ⟨false, mem_slit_of_im (ε := -1) (by simp) (by linarith)⟩
    · refine ⟨gap n g, hgapM g, fun {z} hz => ?_⟩
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ hc : AffineMap.lineMap (gap n g).1 z.1 t ∈ complement n,
          (⟨_, hc⟩ : complement n) ∈ M g := fun t ht => by
        have key : ∀ k : Fin n, ((k : ℕ) < g → ((k : ℕ) : ℝ) <
            (AffineMap.lineMap (gap n g).1 z.1 t : ℂ).re) ∧ ((g : ℕ) ≤ k →
            (AffineMap.lineMap (gap n g).1 z.1 t : ℂ).re < (k : ℕ)) := fun k => by
          have e : (AffineMap.lineMap (gap n g).1 z.1 t : ℂ).re =
              (1 - t) * (gap n g).1.re + t * z.1.re := by
            simp [AffineMap.lineMap_apply_module]
          rw [e]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · exact (convex_Ioi ((k : ℕ) : ℝ)) ((hgapM g k).1 h) ((hz k).1 h)
              (by linarith [ht.2]) ht.1 (by ring)
          · exact (convex_Iio ((k : ℕ) : ℝ)) ((hgapM g k).2 h) ((hz k).2 h)
              (by linarith [ht.2]) ht.1 (by ring)
        refine ⟨fun k hk => ?_, key⟩
        have h := congrArg Complex.re hk
        rw [Complex.natCast_re] at h
        rcases lt_or_ge (k : ℕ) g with hl | hl
        · exact ((key k).1 hl).ne' h
        · exact ((key k).2 hl).ne h
      exact ⟨{ toFun := fun t => ⟨AffineMap.lineMap (gap n g).1 z.1 (t : ℝ), (hseg t t.2).1⟩
               continuous_toFun :=
                (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
               source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
               target' := Subtype.ext (AffineMap.lineMap_apply_one _ _) },
        fun t => (hseg t t.2).2⟩
    · intro s s' z hs hz hz'
      have hre : ∀ k : Fin n, z.1.re ≠ (k : ℕ) := fun k hk => by
        have h1 := hz k hk
        have h2 := hz' k hk
        cases s <;> cases s' <;> simp_all <;> linarith
      refine ⟨⟨(Finset.univ.filter fun k : Fin n => ((k : ℕ) : ℝ) < z.1.re).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩, fun k => ?_,
        fun x hx => ?_⟩
      · -- the punctures left of a point are the first ones
        constructor
        · intro h
          by_contra hle
          refine absurd h (not_lt.2 ?_)
          dsimp only
          refine (Finset.card_le_card (t := Finset.Iio k) fun l hl => ?_).trans (Fin.card_Iio k).le
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp only [Finset.mem_Iio]
          by_contra hkl
          have : ((k : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hkl
          exact hle (this.trans_lt hl)
        · intro h
          refine lt_of_le_of_ne ?_ (hre k)
          by_contra hlt
          rw [not_le] at hlt
          refine absurd h (not_le.2 ?_)
          dsimp only
          refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := Finset.Iic k) fun l hl => ?_)
          · simp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have : ((l : ℕ) : ℝ) ≤ (k : ℕ) := by
              exact_mod_cast Finset.mem_Iic.1 hl
            exact this.trans_lt hlt
      · have hne : ∀ k : Fin n, x.1.re ≠ (k : ℕ) := fun k hk => by
          rcases lt_or_ge (k : ℕ) (Finset.univ.filter fun k : Fin n =>
            ((k : ℕ) : ℝ) < z.1.re).card with hl | hl
          · exact ((hx k).1 hl).ne' hk
          · exact ((hx k).2 hl).ne hk
        exact ⟨mem_slit_of_re hne, mem_slit_of_re hne⟩
    · simp only [Fin.val_zero, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm]
      exact one_mem H
    · intro s g g' p hp _ _ v hv
      have hstep : FundamentalGroup.fromPath
          (((below n g).trans (mk p)).trans (below n g').symm) ∈ H := by
        cases s
        · rw [mk_eq_symm_trans_below p fun t => hp (mem_range_self t)]
          simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.refl_trans]
          exact one_mem H
        · rw [mk_eq_above p fun t => hp (mem_range_self t)]
          show span n g g' ∈ H
          rw [← span_trans (g : ℕ) 0 g']
          refine mul_mem ?_ (hspan _ (Nat.le_of_lt_succ g.2))
          rw [show span n 0 g' = (span n g' 0)⁻¹ from eq_inv_of_mul_eq_one_left
            (by rw [span_trans, span_self])]
          exact inv_mem (hspan _ (Nat.le_of_lt_succ g'.2))
      convert mul_mem hstep hv using 1
      rw [FundamentalGroup.mul_def]
      simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc ((below n g).symm) (below n g),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      exact (congrArg (·.trans (below n g').symm)
        (Path.Homotopic.Quotient.trans_assoc (below n 0) v (mk p)).symm).trans
          (Path.Homotopic.Quotient.trans_assoc _ _ _)

end Canon.AxisPunctures

end
