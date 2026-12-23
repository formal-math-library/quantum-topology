import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton


noncomputable section

namespace UniTrivalentGraph

variable {α : Type*}

theorem six_mul_degree (D : UniTrivalentGraph α) : 6 * D.degree =
    3 * (Finset.univ.filter fun h => D.rot h = h).card +
      (Finset.univ.filter fun h => D.rot h ≠ h).card := by
  have hsum : (Finset.univ.filter fun h => D.rot h = h).card +
      (Finset.univ.filter fun h => D.rot h ≠ h).card = Fintype.card D.HalfEdge := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have h3 : Fintype.card D.HalfEdge ≡
      Fintype.card ↑(Function.fixedPoints (D.rot : Function.End D.HalfEdge)) [MOD 3] :=
    Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) (by
      funext h
      exact D.rot_rot_rot h)
  have h2 : Fintype.card D.HalfEdge ≡
      Fintype.card ↑(Function.fixedPoints (D.pair : Function.End D.HalfEdge)) [MOD 2] :=
    Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (by
      funext h
      exact D.pair_pair h)
  have hf3 : Fintype.card ↑(Function.fixedPoints (D.rot : Function.End D.HalfEdge)) =
      (Finset.univ.filter fun h => D.rot h = h).card := by
    rw [Fintype.card_subtype]
    rfl
  have hf2 : Fintype.card ↑(Function.fixedPoints (D.pair : Function.End D.HalfEdge)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun h => D.pair_ne h.1 h.2⟩
  rw [hf3] at h3
  rw [hf2] at h2
  unfold Nat.ModEq at h3 h2
  unfold degree
  omega

end UniTrivalentGraph

namespace SkeletonReparam

open Set Real

variable {X : TangleSkeleton}

theorem add_int_mul {f : ℝ → ℝ} (hf : ∀ t, f (t + 2 * π) = f t + 2 * π) (m : ℤ) :
    ∀ t, f (t + m * (2 * π)) = f t + m * (2 * π) := by
  refine Int.induction_on m (fun t => by simp) (fun n ih t => ?_) (fun n ih t => ?_)
  · have h1 := hf (t + ((n : ℤ) : ℝ) * (2 * π))
    rw [ih] at h1
    push_cast at h1 ⊢
    rw [show t + (n + 1) * (2 * π) = t + n * (2 * π) + 2 * π by ring, h1]
    ring
  · have h1 := hf (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π =
      t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring, ih] at h1
    push_cast at h1 ⊢
    linarith

theorem exp_arg_exp {f : ℝ → ℝ} (hf : ∀ t, f (t + 2 * π) = f t + 2 * π) (x : ℝ) :
    Circle.exp (f (Complex.arg (Circle.exp x))) = Circle.exp (f x) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
  rw [hm, add_int_mul hf, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem arc_mem (σ : X.Reparam) (j : Fin X.arcs) (s : unitInterval) :
    σ.arc j s ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [← σ.arc_zero j]; exact (σ.arc_strictMono j).monotone s.2.1,
    by rw [← σ.arc_one j]; exact (σ.arc_strictMono j).monotone s.2.2⟩

def refl (X : TangleSkeleton) : X.Reparam where
  circ _ := id
  arc _ := id
  circ_continuous _ := continuous_id
  circ_strictMono _ := strictMono_id
  circ_add _ _ := rfl
  arc_continuous _ := continuous_id
  arc_strictMono _ := strictMono_id
  arc_zero _ := rfl
  arc_one _ := rfl

theorem refl_toFun (p : X.Point) : (refl X).toFun p = p := by
  rcases p with ⟨i, z⟩ | ⟨k, s⟩
  · show Sum.inl (i, Circle.exp (id (Complex.arg z))) = _
    rw [id_eq, Circle.exp_arg]
  · show Sum.inr (k, projIcc 0 1 zero_le_one (id (s : ℝ))) = Sum.inr (k, s)
    rw [id_eq, projIcc_val]

def trans (φ ψ : X.Reparam) : X.Reparam where
  circ i := ψ.circ i ∘ φ.circ i
  arc j := ψ.arc j ∘ φ.arc j
  circ_continuous i := (ψ.circ_continuous i).comp (φ.circ_continuous i)
  circ_strictMono i := (ψ.circ_strictMono i).comp (φ.circ_strictMono i)
  circ_add i t := by simp only [Function.comp_apply, φ.circ_add, ψ.circ_add]
  arc_continuous j := (ψ.arc_continuous j).comp (φ.arc_continuous j)
  arc_strictMono j := (ψ.arc_strictMono j).comp (φ.arc_strictMono j)
  arc_zero j := by simp only [Function.comp_apply, φ.arc_zero, ψ.arc_zero]
  arc_one j := by simp only [Function.comp_apply, φ.arc_one, ψ.arc_one]

theorem trans_toFun (φ ψ : X.Reparam) (p : X.Point) :
    (trans φ ψ).toFun p = ψ.toFun (φ.toFun p) := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · show Sum.inl (i, Circle.exp (ψ.circ i (φ.circ i (Complex.arg z)))) =
      Sum.inl (i, Circle.exp (ψ.circ i (Complex.arg (Circle.exp (φ.circ i (Complex.arg z))))))
    rw [exp_arg_exp (ψ.circ_add i)]
  · show Sum.inr (j, projIcc 0 1 zero_le_one (ψ.arc j (φ.arc j s))) =
      Sum.inr (j, projIcc 0 1 zero_le_one (ψ.arc j (projIcc 0 1 zero_le_one (φ.arc j s))))
    rw [projIcc_of_mem _ (arc_mem φ j s)]

theorem circ_surjective (σ : X.Reparam) (i : Fin X.circles) :
    Function.Surjective (σ.circ i) := by
  intro y
  have hπ := Real.pi_pos
  set m := ⌊(y - σ.circ i 0) / (2 * π)⌋
  have h0 := add_int_mul (σ.circ_add i) m 0
  have h1 := add_int_mul (σ.circ_add i) (m + 1) 0
  rw [zero_add] at h0 h1
  have hle : (m : ℝ) * (2 * π) ≤ y - σ.circ i 0 := by
    have := Int.floor_le ((y - σ.circ i 0) / (2 * π))
    rwa [le_div_iff₀ (by positivity)] at this
  have hlt : y - σ.circ i 0 < ((m + 1 : ℤ) : ℝ) * (2 * π) := by
    have := Int.lt_floor_add_one ((y - σ.circ i 0) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast
    exact this
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc
    (a := (m : ℝ) * (2 * π)) (b := ((m + 1 : ℤ) : ℝ) * (2 * π))
    (by push_cast; nlinarith) (σ.circ_continuous i).continuousOn
    (⟨by rw [h0]; linarith, by rw [h1]; linarith⟩ : y ∈ Icc _ _)
  exact ⟨x, hx⟩

def circInv (σ : X.Reparam) (i : Fin X.circles) : ℝ ≃o ℝ :=
  (StrictMono.orderIsoOfSurjective (σ.circ i) (σ.circ_strictMono i) (circ_surjective σ i)).symm

theorem circ_circInv (σ : X.Reparam) (i : Fin X.circles) (t : ℝ) :
    σ.circ i (circInv σ i t) = t := by
  have := (StrictMono.orderIsoOfSurjective (σ.circ i) (σ.circ_strictMono i)
    (circ_surjective σ i)).apply_symm_apply t
  rwa [StrictMono.coe_orderIsoOfSurjective] at this

theorem circInv_circ (σ : X.Reparam) (i : Fin X.circles) (t : ℝ) :
    circInv σ i (σ.circ i t) = t := by
  have := (StrictMono.orderIsoOfSurjective (σ.circ i) (σ.circ_strictMono i)
    (circ_surjective σ i)).symm_apply_apply t
  rwa [StrictMono.coe_orderIsoOfSurjective] at this

theorem circInv_add (σ : X.Reparam) (i : Fin X.circles) (t : ℝ) :
    circInv σ i (t + 2 * π) = circInv σ i t + 2 * π :=
  (σ.circ_strictMono i).injective (by rw [circ_circInv, σ.circ_add, circ_circInv])

def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  unfold clamp
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

def arcExt (σ : X.Reparam) (j : Fin X.arcs) (t : ℝ) : ℝ :=
  σ.arc j (clamp t) + (t - clamp t)

theorem arcExt_strictMono (σ : X.Reparam) (j : Fin X.arcs) : StrictMono (arcExt σ j) := by
  intro t s hts
  have hc : clamp t ≤ clamp s := max_le_max le_rfl (min_le_min le_rfl hts.le)
  have hd : t - clamp t ≤ s - clamp s := by
    unfold clamp
    simp only [max_def, min_def]
    split_ifs <;> linarith
  unfold arcExt
  rcases hc.lt_or_eq with h | h
  · linarith [σ.arc_strictMono j h]
  · rw [h]
    linarith

theorem arcExt_continuous (σ : X.Reparam) (j : Fin X.arcs) : Continuous (arcExt σ j) :=
  ((σ.arc_continuous j).comp continuous_clamp).add (continuous_id.sub continuous_clamp)

theorem arcExt_surjective (σ : X.Reparam) (j : Fin X.arcs) :
    Function.Surjective (arcExt σ j) := by
  intro y
  have b₁ := arc_mem σ j ⟨clamp (y - 1), clamp_mem _⟩
  have b₂ := arc_mem σ j ⟨clamp (y + 1), clamp_mem _⟩
  have c₁ := clamp_mem (y - 1)
  have c₂ := clamp_mem (y + 1)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := y - 1) (b := y + 1) (by linarith)
    (arcExt_continuous σ j).continuousOn
    (⟨by unfold arcExt; simp only at b₁; linarith [b₁.2, c₁.1],
      by unfold arcExt; simp only at b₂; linarith [b₂.1, c₂.2]⟩ : y ∈ Icc _ _)
  exact ⟨x, hx⟩

theorem arcExt_of_mem (σ : X.Reparam) (j : Fin X.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcExt σ j t = σ.arc j t := by
  unfold arcExt
  rw [clamp_of_mem ht, sub_self, add_zero]

def arcInv (σ : X.Reparam) (j : Fin X.arcs) : ℝ ≃o ℝ :=
  (StrictMono.orderIsoOfSurjective (arcExt σ j) (arcExt_strictMono σ j)
    (arcExt_surjective σ j)).symm

theorem arcInv_arc (σ : X.Reparam) (j : Fin X.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcInv σ j (σ.arc j t) = t := by
  have := (StrictMono.orderIsoOfSurjective (arcExt σ j) (arcExt_strictMono σ j)
    (arcExt_surjective σ j)).symm_apply_apply t
  rw [StrictMono.coe_orderIsoOfSurjective, arcExt_of_mem σ j ht] at this
  exact this

def inv (σ : X.Reparam) : X.Reparam where
  circ i := circInv σ i
  arc j := arcInv σ j
  circ_continuous i := (circInv σ i).continuous
  circ_strictMono i := (circInv σ i).strictMono
  circ_add i t := circInv_add σ i t
  arc_continuous j := (arcInv σ j).continuous
  arc_strictMono j := (arcInv σ j).strictMono
  arc_zero j := by
    have := arcInv_arc σ j (t := 0) ⟨le_rfl, zero_le_one⟩
    rwa [σ.arc_zero] at this
  arc_one j := by
    have := arcInv_arc σ j (t := 1) ⟨zero_le_one, le_rfl⟩
    rwa [σ.arc_one] at this

theorem inv_toFun (σ : X.Reparam) (p : X.Point) : (inv σ).toFun (σ.toFun p) = p := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · show Sum.inl (i, Circle.exp (circInv σ i
      (Complex.arg (Circle.exp (σ.circ i (Complex.arg z)))))) = Sum.inl (i, z)
    rw [exp_arg_exp (circInv_add σ i), circInv_circ, Circle.exp_arg]
  · show Sum.inr (j, projIcc 0 1 zero_le_one
      (arcInv σ j (projIcc 0 1 zero_le_one (σ.arc j s)))) = Sum.inr (j, s)
    rw [projIcc_of_mem _ (arc_mem σ j s)]
    dsimp only
    rw [arcInv_arc σ j s.2, projIcc_val]

end SkeletonReparam

namespace UniTrivalentGraph

variable {X : TangleSkeleton}

theorem skeletonClass_rel_equivalence (X : TangleSkeleton) (k : ℕ) :
    Equivalence fun D D' : SkeletonGenerator X k =>
      ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam),
        ∀ h, D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
          D'.1.foot (e h) = (D.1.foot h).map φ.toFun := by
  refine ⟨fun D => ?_, fun {D D'} hDD' => ?_, fun {D D' D''} h₁ h₂ => ?_⟩
  · refine ⟨Equiv.refl _, SkeletonReparam.refl X, fun h => ⟨rfl, rfl, ?_⟩⟩
    rw [Equiv.refl_apply,
      show (SkeletonReparam.refl X).toFun = id from funext SkeletonReparam.refl_toFun]
    simp
  · obtain ⟨e, φ, hr⟩ := hDD'
    refine ⟨e.symm, SkeletonReparam.inv φ, fun h => ?_⟩
    obtain ⟨a₁, a₂, a₃⟩ := hr (e.symm h)
    rw [e.apply_symm_apply] at a₁ a₂ a₃
    refine ⟨?_, ?_, ?_⟩
    · rw [a₁, e.symm_apply_apply]
    · rw [a₂, e.symm_apply_apply]
    · rw [a₃, Option.map_map, show (SkeletonReparam.inv φ).toFun ∘ φ.toFun = id from
        funext (SkeletonReparam.inv_toFun φ)]
      simp
  · obtain ⟨e₁, φ₁, r₁⟩ := h₁
    obtain ⟨e₂, φ₂, r₂⟩ := h₂
    refine ⟨e₁.trans e₂, SkeletonReparam.trans φ₁ φ₂, fun h => ?_⟩
    obtain ⟨a₁, a₂, a₃⟩ := r₁ h
    obtain ⟨b₁, b₂, b₃⟩ := r₂ (e₁ h)
    simp only [Equiv.trans_apply]
    refine ⟨by rw [b₁, a₁], by rw [b₂, a₂], ?_⟩
    rw [b₃, a₃, Option.map_map, show φ₂.toFun ∘ φ₁.toFun = (SkeletonReparam.trans φ₁ φ₂).toFun
      from funext fun p => (SkeletonReparam.trans_toFun φ₁ φ₂ p).symm]

theorem SkeletonClass.mk_eq_iff {k : ℕ} (D D' : SkeletonGenerator X k) :
    (Quot.mk _ D : SkeletonClass X k) = Quot.mk _ D' ↔
      ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam),
        ∀ h, D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
          D'.1.foot (e h) = (D.1.foot h).map φ.toFun :=
  Quot.eq.trans (Equivalence.eqvGen_iff (skeletonClass_rel_equivalence X k))

end UniTrivalentGraph

end
