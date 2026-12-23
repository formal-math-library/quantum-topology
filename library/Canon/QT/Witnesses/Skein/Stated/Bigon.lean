import Canon.Skein.Stated.Bigon

noncomputable section

open Set unitInterval
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace QT.Witnesses.Skein.Stated.Bigon

/-- The square `[-1,1]²`. -/
abbrev Square : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

/-- The model of the square. -/
abbrev sqModel := (𝓡∂ 1).prod (𝓡∂ 1)

/-- `-1`. -/
def lo : Icc (-1 : ℝ) 1 := ⟨-1, le_rfl, by norm_num⟩
/-- `1`. -/
def hi : Icc (-1 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

theorem mem_boundary_Icc_iff (p : Icc (-1 : ℝ) 1) :
    p ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) ↔ (p : ℝ) = -1 ∨ (p : ℝ) = 1 := by
  rw [boundary_Icc]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rw [mem_singleton_iff] at h
      subst h
      exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

theorem mem_boundary_square {p : Square} : p ∈ sqModel.boundary Square ↔
    ((p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1) ∨ ((p.1 : ℝ) = -1 ∨ (p.1 : ℝ) = 1) := by
  rw [ModelWithCorners.boundary_prod]
  change (_ ∧ p.2 ∈ (𝓡∂ 1).boundary _) ∨ (p.1 ∈ (𝓡∂ 1).boundary _ ∧ _) ↔ _
  rw [mem_boundary_Icc_iff, mem_boundary_Icc_iff]
  simp

theorem mem_interior_Icc {x : Icc (-1 : ℝ) 1} (h1 : -1 < (x : ℝ)) (h2 : (x : ℝ) < 1) :
    x ∈ (𝓡∂ 1).interior (Icc (-1 : ℝ) 1) :=
  Icc_isInteriorPoint_interior ⟨h1, h2⟩

/-- The bottom side, left to right. -/
def bottom : C(I, Square) :=
  ⟨fun t => (⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩, lo),
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

/-- The top side, right to left. -/
def top : C(I, Square) :=
  ⟨fun t => (⟨1 - 2 * t, by linarith [t.2.2], by linarith [t.2.1]⟩, hi),
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

/-- The two edges of the bigon: `false` the bottom side `e_l`, `true` the top side `e_r`. -/
def sqEdge : Bool → C(I, Square)
  | false => bottom
  | true => top

/-- The bigon `B`: the square `[-1,1]²` with its bottom and top sides as edges. -/
def squareBigon : ArcMarkedSurface sqModel Square where
  Edge := Bool
  edge := sqEdge
  injective := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    have h1 := congrArg (fun p : Square => (p.1 : ℝ)) h
    have h2 := congrArg (fun p : Square => (p.2 : ℝ)) h
    cases b <;> cases b' <;> simp [sqEdge, bottom, top, lo, hi] at h1 h2 <;>
      first | (exfalso; linarith) | exact Subtype.ext h1 | (congr 1; exact Subtype.ext h1)
  edge_mem b t := by
    cases b
    · exact mem_boundary_square.2 (Or.inl (Or.inl rfl))
    · exact mem_boundary_square.2 (Or.inl (Or.inr rfl))
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

theorem natCast_fin_two_le (i : Fin 2) : ((i : ℕ) : ℝ) ≤ 1 := by
  exact_mod_cast Nat.lt_succ_iff.mp i.2

/-- The square bigon is `B₀` with its bottom side as `e_l` and its top side as `e_r`. -/
theorem squareBigon_isBigon :
    squareBigon.IsBigon ∧ false ≠ true := by
  have hD : ∀ p : Square, ((p.1 : ℝ), (p.2 : ℝ)) ∈ diskWithHoles 0 := by
    intro p
    refine ⟨?_, fun hp => ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact ⟨abs_le.2 ⟨p.1.2.1, p.1.2.2⟩, abs_le.2 ⟨p.2.2.1, p.2.2.2⟩⟩
    · obtain ⟨k, -⟩ := mem_iUnion.1 hp
      exact k.elim0
  have hB : ∀ q : diskWithHoles 0, |(q : ℝ × ℝ).1| ≤ 1 ∧ |(q : ℝ × ℝ).2| ≤ 1 := by
    intro q
    have := mem_closedBall_zero_iff.mp q.2.1
    rwa [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at this
  let h : Square ≃ₜ diskWithHoles 0 :=
    { toFun := fun p => ⟨((p.1 : ℝ), (p.2 : ℝ)), hD p⟩
      invFun := fun q => (⟨q.1.1, (abs_le.1 (hB q).1).1, (abs_le.1 (hB q).1).2⟩,
        ⟨q.1.2, (abs_le.1 (hB q).2).1, (abs_le.1 (hB q).2).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (by fun_prop) hD
      continuous_invFun := by
        apply Continuous.prodMk <;> exact Continuous.subtype_mk (by fun_prop) _ }
  refine ⟨⟨?_, h, ?_⟩, Bool.false_ne_true⟩
  · change Nat.card Bool = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  · rintro (_ | _) t
    · change ‖((2 * (t : ℝ) - 1, -1) : ℝ × ℝ)‖ = 1
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_one]
      exact max_eq_right (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
    · change ‖((1 - 2 * (t : ℝ), 1) : ℝ × ℝ)‖ = 1
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
      exact max_eq_right (abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩)

/-- The thickened arc `i` (`i = 0, 1`), over the vertical line `x = 1/2 - i`:
`(s, t, u) ↦ ((1/2 - i + (u - ½)/8, 2t - 1), (s - ½)/8 + (t - ½)/8 + (i - ½)/2)`. -/
def twoArc (i : Fin 2) : C(I × I × I, Square × Icc (-1 : ℝ) 1) where
  toFun p :=
    ((⟨1 / 2 - ((i : ℕ) : ℝ) + ((p.2.2 : ℝ) - 1 / 2) / 8, by
        constructor <;> nlinarith [p.2.2.2.1, p.2.2.2.2, natCast_fin_two_le i,
          (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]⟩,
      ⟨2 * (p.2.1 : ℝ) - 1, by
        constructor <;> nlinarith [p.2.1.2.1, p.2.1.2.2]⟩),
      ⟨((p.1 : ℝ) - 1 / 2) / 8 + ((p.2.1 : ℝ) - 1 / 2) / 8 + (((i : ℕ) : ℝ) - 1 / 2) / 2, by
        constructor <;> nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2, natCast_fin_two_le i,
          (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]⟩)
  continuous_toFun := by fun_prop

/-- `1/4`. -/
def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
/-- `3/4`. -/
def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The position of the end of arc `i` along `e_r`: arc `0` comes first. -/
def rightParam : Fin 2 → I := ![quarter, threeQuarters]

/-- The position of the end of arc `i` along `e_l`. -/
def leftParam : Fin 2 → I := ![threeQuarters, quarter]

theorem twoArc_start (i : Fin 2) :
    (twoArc i (½, 0, ½)).1 = squareBigon.edge false (leftParam i) := by
  change _ = bottom _
  fin_cases i <;> ext <;> norm_num [twoArc, bottom, lo, leftParam, quarter, threeQuarters]

theorem twoArc_end (i : Fin 2) :
    (twoArc i (½, 1, ½)).1 = squareBigon.edge true (rightParam i) := by
  change _ = top _
  fin_cases i <;> ext <;> norm_num [twoArc, top, hi, rightParam, quarter, threeQuarters]

/-- The two-arc tangle of the bigon: the vertically framed arcs `x = 1/2` (arc `0`, lower) and
`x = -1/2` (arc `1`, upper) from `e_l` to `e_r`. -/
def twoArcTangle : squareBigon.Tangle where
  link := FramedLink.empty _
  κ := Fin 2
  arc := twoArc
  injective := by
    rintro ⟨i, s, t, u⟩ ⟨i', s', t', u'⟩ h
    simp only [twoArc, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    replace h1 := congrArg Subtype.val h1
    replace h2 := congrArg Subtype.val h2
    replace h3 := congrArg Subtype.val h3
    dsimp only at h1 h2 h3
    have hu := u.2
    have hu' := u'.2
    have hi : i = i' := by
      fin_cases i <;> fin_cases i' <;> norm_num at h1 ⊢ <;> nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    subst hi
    have ht : t = t' := Subtype.ext (by linarith)
    have hu : u = u' := Subtype.ext (by linarith)
    subst ht hu
    have hs : s = s' := Subtype.ext (by linarith)
    subst hs
    rfl
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem i y h0 h1 := by
    obtain ⟨s, t, u⟩ := y
    have hs := s.2
    have hu := u.2
    have hi := natCast_fin_two_le i
    have hi' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    change (0 : ℝ) < t at h0
    change (t : ℝ) < 1 at h1
    rw [ModelWithCorners.interior_prod, ModelWithCorners.interior_prod]
    refine ⟨⟨mem_interior_Icc ?_ ?_, mem_interior_Icc ?_ ?_⟩, mem_interior_Icc ?_ ?_⟩ <;>
      simp only [twoArc, ContinuousMap.coe_mk] <;> nlinarith [hs.1, hs.2, hu.1, hu.2]
  end_mem i e s := by
    have hs := s.2
    have hi := natCast_fin_two_le i
    have hi' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    refine ⟨⟨e, ?_⟩, ?_⟩
    · cases e
      · exact ⟨leftParam i, (twoArc_start i).symm⟩
      · exact ⟨rightParam i, (twoArc_end i).symm⟩
    · rw [abs_lt]
      cases e <;> simp [twoArc] <;> constructor <;> nlinarith [hs.1, hs.2]
  end_vertical _ _ _ := rfl
  end_up _ e := by
    intro s s' h
    change (s : ℝ) < s' at h
    simp only [twoArc, ContinuousMap.coe_mk]
    linarith
  heights_ne := by
    rintro i e i' e' _ h _ _ s s' he
    replace he := congrArg Subtype.val he
    have hb : ((FramedLink.band s : I) : ℝ) = (1 + 2 * (s : ℝ)) / 4 := rfl
    have hb' : ((FramedLink.band s' : I) : ℝ) = (1 + 2 * (s' : ℝ)) / 4 := rfl
    simp only [twoArc, ContinuousMap.coe_mk, hb, hb'] at he
    have := s.2.1
    have := s.2.2
    have := s'.2.1
    have := s'.2.2
    fin_cases i <;> fin_cases i' <;> cases e <;> cases e' <;> simp at h <;> norm_num at he <;>
      linarith

/-- Costantino–Lê's horizontal arcs `α_η^μ` of the bigon `B` for `k = 2`: the square `[-1,1]²`
with edges `e_l` (bottom) and `e_r` (top) and two disjoint vertically framed arcs crossing it
from `e_l` to `e_r` (over `x = 1/2` and `x = -1/2`), arc `0` the first along `e_r` and the lower
one on both edges (`upL = upR = true`); stated by `η, μ : Fin 2 → {±1}` it gives `α_η^μ ∈ S(B)`
(costantino-le-stated-skein, §3.1, unnumbered). -/
def alphaHorizontalArcs : squareBigon.HorizontalArcs false true 2 true true where
  tangle := twoArcTangle
  index := Equiv.refl _
  isBigon := squareBigon_isBigon
  isEmpty_link := inferInstanceAs (IsEmpty Empty)
  vertical _ _ _ := rfl
  injective := by
    rintro ⟨i, t⟩ ⟨i', t'⟩ h
    have h1 := congrArg (fun p : Square => (p.1 : ℝ)) h
    have h2 := congrArg (fun p : Square => (p.2 : ℝ)) h
    simp only [twoArcTangle, twoArc, ContinuousMap.coe_mk] at h1 h2
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    fin_cases i <;> fin_cases i' <;> first | rfl | norm_num at h1
  ends i := ⟨⟨leftParam i, (twoArc_start i).symm⟩, ⟨rightParam i, (twoArc_end i).symm⟩⟩
  along := ⟨rightParam, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h
    change (1 / 4 : ℝ) < 3 / 4
    norm_num, fun i => twoArc_end i⟩
  heightL i j h := by
    fin_cases i <;> fin_cases j <;> simp at h
    simp only [twoArcTangle, twoArc, ContinuousMap.coe_mk, iff_true]
    have e0 : ((((Equiv.refl (Fin 2)) 0 : Fin 2) : ℕ) : ℝ) = 0 := by simp
    have e1 : ((((Equiv.refl (Fin 2)) 1 : Fin 2) : ℕ) : ℝ) = 1 := by simp
    erw [e0, e1]
    norm_num
  heightR i j h := by
    fin_cases i <;> fin_cases j <;> simp at h
    simp only [twoArcTangle, twoArc, ContinuousMap.coe_mk, iff_true]
    have e0 : ((((Equiv.refl (Fin 2)) 0 : Fin 2) : ℕ) : ℝ) = 0 := by simp
    have e1 : ((((Equiv.refl (Fin 2)) 1 : Fin 2) : ℕ) : ℝ) = 1 := by simp
    erw [e0, e1]
    norm_num

end QT.Witnesses.Skein.Stated.Bigon
