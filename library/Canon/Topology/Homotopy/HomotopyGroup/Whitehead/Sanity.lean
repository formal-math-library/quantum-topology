import Canon.Topology.Homotopy.HomotopyGroup.Whitehead
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

universe u

open CategoryTheory unitInterval Topology
open scoped Topology.Homotopy

namespace Cube.whiteheadAttachingMap.Sanity

/-- A point of `∂Iᵏ × Iˡ` goes to the `Sˡ` summand of the wedge.
Catalogue: ht-con-whitehead-product-attaching-map. -/
theorem fst_eq_base {M N : Type*} (y : Cube.prodBoundary M N) (h : y.1.1 ∈ Cube.boundary M) :
    (Cube.whiteheadAttachingMap M N y).1.1 = Cube.BoundaryQuot.base M :=
  Quot.sound ⟨h, let ⟨i, _⟩ := h; ⟨i, Or.inl rfl⟩⟩

open scoped Classical in
/-- The attaching map of the `2`-cell of `S¹ × S¹` is not constant: `(1/2, 0)` goes off the
wedge point. Catalogue: ht-con-whitehead-product-attaching-map. -/
theorem exists_ne_base : ∃ y, Cube.whiteheadAttachingMap (Fin 1) (Fin 1) y ≠
    ⟨(Cube.BoundaryQuot.base _, Cube.BoundaryQuot.base _), Or.inl rfl⟩ := by
  refine ⟨⟨(fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, fun _ => 0), Or.inr ⟨0, Or.inl rfl⟩⟩,
    fun h => ?_⟩
  have h1 := congrArg (fun p => Quot.lift (fun u : I^(Fin 1) => if u ∈ Cube.boundary (Fin 1)
    then 0 else 1) (fun a b hab => by simp only [if_pos hab.1, if_pos hab.2]) p.1.1) h
  have hb : (fun _ => 0 : I^(Fin 1)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
  have hh : (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩ : I^(Fin 1)) ∉ Cube.boundary (Fin 1) := by
    rintro ⟨i, h | h⟩ <;> have := congrArg Subtype.val h <;> norm_num at this
  simp only [Cube.whiteheadAttachingMap, ContinuousMap.coe_mk, Cube.BoundaryQuot.mk,
    Cube.BoundaryQuot.base] at h1
  rw [if_neg hh, if_pos hb] at h1
  exact one_ne_zero h1

/-- Degenerate case: `I⁰/∂I⁰` is a point (the boundary of `I⁰` is empty).
Catalogue: ht-con-whitehead-product-attaching-map. -/
theorem subsingleton_fin_zero : Subsingleton (Cube.BoundaryQuot (Fin 0)) :=
  ⟨fun a b => Quot.inductionOn a fun u => Quot.inductionOn b fun v =>
    congrArg (Quot.mk _) (Subsingleton.elim u v)⟩

end Cube.whiteheadAttachingMap.Sanity

namespace HomotopyGroup.IsWhiteheadProduct.Sanity

variable {X : Type*} [TopologicalSpace X] {x : X} {p q : ℕ}

/-- `[0, b] = 0`: the wedge map `const ∨ g` contracts (shrink the `Iˡ` coordinates to `0`).
Catalogue: ht-def-whitehead-product. -/
theorem const_left (b : HomotopyGroup (Fin (q + 1)) X x) :
    HomotopyGroup.IsWhiteheadProduct (⟦GenLoop.const⟧ : HomotopyGroup (Fin (p + 1)) X x) b
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin (p + 1 + q)) X x) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  unfold HomotopyGroup.IsWhiteheadProduct
  refine ⟨GenLoop.const, g, GenLoop.const, rfl, rfl, rfl,
    ⟨fun z => g (fun j => min (σ z.1) (z.2.1.2 j)), ?_⟩, ?_, ?_, ?_⟩
  · exact g.1.continuous.comp (continuous_pi fun j => (continuous_symm.comp continuous_fst).min
      ((continuous_apply j).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  · intro y
    have hv : (fun j => min (σ 0) (y.1.2 j)) = y.1.2 :=
      funext fun j => by rw [symm_zero]; exact min_eq_right le_one'
    show g (fun j => min (σ 0) (y.1.2 j)) = _
    rw [hv]
    unfold GenLoop.wedgeLift
    split_ifs with h
    · rfl
    · have hu : y.1.1 ∉ Cube.boundary _ := fun hu => h (Quot.sound ⟨hu, ⟨0, Or.inl rfl⟩⟩)
      exact GenLoop.boundary g _ (Or.resolve_left y.2 hu)
  · intro y
    have hv : (fun j => min (σ 1) (y.1.2 j)) = fun _ => 0 :=
      funext fun j => by rw [symm_one]; exact min_eq_left nonneg'
    show g (fun j => min (σ 1) (y.1.2 j)) = _
    rw [hv, GenLoop.boundary g _ ⟨0, Or.inl rfl⟩]
    split_ifs <;> rfl
  · intro t y hy
    show g (fun j => min (σ t) (y.1.2 j)) = x
    refine GenLoop.boundary g _ ⟨0, Or.inl ?_⟩
    rw [hy]
    exact min_eq_right nonneg'

/-- `[a, 0] = 0`: the wedge map `f ∨ const` contracts (shrink the `Iᵏ` coordinates to `0`).
Catalogue: ht-def-whitehead-product. -/
theorem const_right (a : HomotopyGroup (Fin (p + 1)) X x) :
    HomotopyGroup.IsWhiteheadProduct a (⟦GenLoop.const⟧ : HomotopyGroup (Fin (q + 1)) X x)
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin (p + 1 + q)) X x) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  unfold HomotopyGroup.IsWhiteheadProduct
  refine ⟨f, GenLoop.const, GenLoop.const, rfl, rfl, rfl,
    ⟨fun z => f (fun i => min (σ z.1) (z.2.1.1 i)), ?_⟩, ?_, ?_, ?_⟩
  · exact f.1.continuous.comp (continuous_pi fun i => (continuous_symm.comp continuous_fst).min
      ((continuous_apply i).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
  · intro y
    have hu : (fun i => min (σ 0) (y.1.1 i)) = y.1.1 :=
      funext fun i => by rw [symm_zero]; exact min_eq_right le_one'
    show f (fun i => min (σ 0) (y.1.1 i)) = _
    rw [hu]
    unfold GenLoop.wedgeLift
    split_ifs with h
    · have h' := congrArg (Quot.lift (⇑f) fun a b h =>
        (GenLoop.boundary f a h.1).trans (GenLoop.boundary f b h.2).symm) h
      exact h'.trans (GenLoop.boundary f _ ⟨0, Or.inl rfl⟩)
    · rfl
  · intro y
    have hu : (fun i => min (σ 1) (y.1.1 i)) = fun _ => 0 :=
      funext fun i => by rw [symm_one]; exact min_eq_left nonneg'
    show f (fun i => min (σ 1) (y.1.1 i)) = _
    rw [hu, GenLoop.boundary f _ ⟨0, Or.inl rfl⟩]
    split_ifs <;> rfl
  · intro t y hy
    show f (fun i => min (σ t) (y.1.1 i)) = x
    refine GenLoop.boundary f _ ⟨0, Or.inl ?_⟩
    rw [hy]
    exact min_eq_right nonneg'

/-- A real number clamped into `I`. -/
noncomputable def clampI (z : ℝ) : I := Set.projIcc 0 1 zero_le_one z

theorem coe_clampI (z : ℝ) : (clampI z : ℝ) = max 0 (min 1 z) := rfl

theorem clampI_of_mem {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : (clampI z : ℝ) = z := by
  rw [coe_clampI, min_eq_right h1, max_eq_right h0]

theorem clampI_of_one_le {z : ℝ} (h : 1 ≤ z) : clampI z = 1 :=
  Subtype.ext (by rw [coe_clampI, min_eq_left h, max_eq_right zero_le_one]; rfl)

/-- The loop `(f g)(f⁻¹ g⁻¹)` of two loops, `f` first (the field's order). -/
noncomputable def commLoop (f g : Path x x) : Path x x :=
  (f.trans g).trans (f.symm.trans g.symm)

theorem path_symm_eval (f : Path x x) (t : I) : f.symm t = f (σ t) := rfl

theorem commLoop_eval {f g : Path x x} {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    commLoop f g (clampI w) =
      if w ≤ 1 / 4 then f (clampI (4 * w)) else if w ≤ 1 / 2 then g (clampI (4 * w - 1))
      else if w ≤ 3 / 4 then f (clampI (3 - 4 * w)) else g (clampI (4 - 4 * w)) := by
  have hc := clampI_of_mem h0 h1
  simp only [commLoop, Path.trans_apply, path_symm_eval, hc]
  split_ifs <;> first
    | (exfalso; linarith)
    | exact congrArg _ (Subtype.ext (by
        simp only [coe_clampI]
        try simp only [coe_symm_eq]
        simp only [min_def, max_def]
        split_ifs <;> linarith))

/-- On `∂Iᴹ × Iᴺ`-side points the wedge map reads `g`. -/
theorem wedgeLift_of_fst {M N : Type*} {f : Ω^ M X x} {g : Ω^ N X x}
    (y : Cube.prodBoundary M N) (h : y.1.1 ∈ Cube.boundary M) :
    GenLoop.wedgeLift f g (Cube.whiteheadAttachingMap M N y) = g y.1.2 := by
  unfold GenLoop.wedgeLift
  split_ifs with h'
  · rfl
  · exact absurd (Quot.sound ⟨h, let ⟨i, _⟩ := h; ⟨i, Or.inl rfl⟩⟩) h'

/-- On `Iᴹ × ∂Iᴺ`-side points the wedge map reads `f`. -/
theorem wedgeLift_of_snd {M N : Type*} [Nonempty M] {f : Ω^ M X x} {g : Ω^ N X x}
    (y : Cube.prodBoundary M N) (h : y.1.2 ∈ Cube.boundary N) :
    GenLoop.wedgeLift f g (Cube.whiteheadAttachingMap M N y) = f y.1.1 := by
  unfold GenLoop.wedgeLift
  split_ifs with h'
  · have h'' := congrArg (Quot.lift (⇑f) fun a b h =>
      (GenLoop.boundary f a h.1).trans (GenLoop.boundary f b h.2).symm) h'
    exact (GenLoop.boundary g _ h).trans ((GenLoop.boundary f (fun _ => 0) ⟨Classical.arbitrary _,
      Or.inl rfl⟩).symm.trans h''.symm)
  · rfl

/-- A point of `∂(I × I)` lies on one of the four edges. -/
theorem prodBoundary_edges (y : Cube.prodBoundary (Fin 1) (Fin 1)) :
    ((y.1.1 0 : ℝ) = 0 ∨ (y.1.1 0 : ℝ) = 1) ∨ ((y.1.2 0 : ℝ) = 0 ∨ (y.1.2 0 : ℝ) = 1) := by
  rcases y.2 with ⟨i, h | h⟩ | ⟨i, h | h⟩ <;> rw [Subsingleton.elim i 0] at h <;> simp [h]

theorem mem_boundary_of {u : I^(Fin 1)} (h : (u 0 : ℝ) = 0 ∨ (u 0 : ℝ) = 1) :
    u ∈ Cube.boundary (Fin 1) :=
  ⟨0, h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h⟩

/-- The position of `(s, t) ∈ ∂(I × I)` on the loop round the square from `(0, 0)`
(counterclockwise, one quarter per edge: bottom, right, top, left). -/
noncomputable def squareParam (y : Cube.prodBoundary (Fin 1) (Fin 1)) : ℝ :=
  if (y.1.2 0 : ℝ) ≤ 0 then y.1.1 0 / 4 else if 1 ≤ (y.1.1 0 : ℝ) then (1 + y.1.2 0) / 4
  else if 1 ≤ (y.1.2 0 : ℝ) then (3 - y.1.1 0) / 4 else (4 - y.1.2 0) / 4

theorem squareParam_mem (y : Cube.prodBoundary (Fin 1) (Fin 1)) :
    0 ≤ squareParam y ∧ squareParam y ≤ 1 := by
  have := (y.1.1 0).2; have := (y.1.2 0).2
  simp only [Set.mem_Icc] at *
  unfold squareParam
  split_ifs <;> constructor <;> linarith

theorem commLoop_squareParam (f g : Ω^ (Fin 1) X x) (y : Cube.prodBoundary (Fin 1) (Fin 1)) :
    commLoop (genLoopEquivOfUnique _ f) (genLoopEquivOfUnique _ g) (clampI (squareParam y)) =
      GenLoop.wedgeLift f g (Cube.whiteheadAttachingMap _ _ y) := by
  obtain ⟨hw0, hw1⟩ := squareParam_mem y
  have hs := (y.1.1 0).2; have ht := (y.1.2 0).2
  simp only [Set.mem_Icc] at hs ht
  have hy := prodBoundary_edges y
  have hu : y.1.1 = fun _ => y.1.1 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hv : y.1.2 = fun _ => y.1.2 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [commLoop_eval hw0 hw1]
  unfold squareParam
  split_ifs <;>
    first
    | (exfalso; linarith)
    | (rw [wedgeLift_of_snd y (mem_boundary_of (by rcases hy with h | h <;> rcases h with h | h <;>
          first | (left; linarith) | (right; linarith) | (exfalso; linarith)))]
       conv_rhs => rw [hu]
       exact congrArg f (funext fun _ => Subtype.ext (by
         simp only [coe_clampI, min_def, max_def]; split_ifs <;> linarith)))
    | (rw [wedgeLift_of_fst y (mem_boundary_of (by rcases hy with h | h <;> rcases h with h | h <;>
          first | (left; linarith) | (right; linarith) | (exfalso; linarith)))]
       conv_rhs => rw [hv]
       exact congrArg g (funext fun _ => Subtype.ext (by
         simp only [coe_clampI, min_def, max_def]; split_ifs <;> linarith)))

theorem clampI_zero : clampI 0 = 0 := Subtype.ext (by simp [coe_clampI])

/-- The homotopy `(τ, y) ↦ P(clamp((1 + 3τ) θ(y)))` of maps `∂(I × I) → X`, `θ` the
position on the square's boundary; it is continuous since `P(0) = P(1)` at the corner. -/
theorem continuous_squareHomotopy (P : Path x x) :
    Continuous fun p : I × Cube.prodBoundary (Fin 1) (Fin 1) =>
      P (clampI ((1 + 3 * (p.1 : ℝ)) * squareParam p.2)) := by
  set s : I × Cube.prodBoundary (Fin 1) (Fin 1) → ℝ := fun p => (p.2.1.1 0 : ℝ) with hs_def
  set t : I × Cube.prodBoundary (Fin 1) (Fin 1) → ℝ := fun p => (p.2.1.2 0 : ℝ) with ht_def
  have hs : Continuous s := by fun_prop
  have ht : Continuous t := by fun_prop
  have hτ : Continuous fun p : I × Cube.prodBoundary (Fin 1) (Fin 1) => (p.1 : ℝ) := by fun_prop
  have hg : ∀ L : I × Cube.prodBoundary (Fin 1) (Fin 1) → ℝ, Continuous L →
      Continuous fun p => P (clampI ((1 + 3 * (p.1 : ℝ)) * L p)) := fun L hL =>
    P.continuous.comp (continuous_projIcc.comp ((continuous_const.add
      (continuous_const.mul hτ)).mul hL))
  have hbd := fun p : I × Cube.prodBoundary (Fin 1) (Fin 1) =>
    And.intro (p.2.1.1 0).2 (p.2.1.2 0).2
  have hτ1 := fun p : I × Cube.prodBoundary (Fin 1) (Fin 1) => p.1.2
  simp only [Set.mem_Icc] at hbd hτ1
  have hend : ∀ (p : I × Cube.prodBoundary (Fin 1) (Fin 1)) (w : ℝ), 1 ≤ w →
      P (clampI ((1 + 3 * (p.1 : ℝ)) * w)) = x := fun p w hw => by
    rw [clampI_of_one_le (by nlinarith [hτ1 p])]; exact P.target
  have key : ∀ (p : I × Cube.prodBoundary (Fin 1) (Fin 1)) (A B : ℝ), A = B →
      P (clampI ((1 + 3 * (p.1 : ℝ)) * A)) = P (clampI ((1 + 3 * (p.1 : ℝ)) * B)) := by
    rintro p A B rfl; rfl
  rw [← continuousOn_univ]
  have hcov : (Set.univ : Set (I × Cube.prodBoundary (Fin 1) (Fin 1))) =
      (({p | t p = 0} ∪ {p | s p = 1}) ∪ {p | t p = 1}) ∪ {p | s p = 0} := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    rcases prodBoundary_edges p.2 with (h | h) | (h | h) <;> simp [hs_def, ht_def, h]
  rw [hcov]
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq ht continuous_const)
      (isClosed_eq hs continuous_const)) ?_
    ((isClosed_eq ht continuous_const).union (isClosed_eq hs continuous_const))
    (isClosed_eq ht continuous_const)) ?_
    (((isClosed_eq ht continuous_const).union (isClosed_eq hs continuous_const)).union
      (isClosed_eq ht continuous_const)) (isClosed_eq hs continuous_const)
  · refine (hg (fun p => s p / 4) (by fun_prop)).continuousOn.congr fun p hp => ?_
    simp only [Set.mem_ofPred_eq, ht_def] at hp
    obtain ⟨⟨_, _⟩, _, _⟩ := hbd p
    refine key p _ _ ?_
    simp only [squareParam, hs_def]
    split_ifs <;> linarith
  · refine (hg (fun p => (1 + t p) / 4) (by fun_prop)).continuousOn.congr fun p hp => ?_
    simp only [Set.mem_ofPred_eq, hs_def] at hp
    obtain ⟨⟨_, _⟩, _, _⟩ := hbd p
    refine key p _ _ ?_
    simp only [squareParam, ht_def]
    split_ifs <;> linarith
  · refine (hg (fun p => (3 - s p) / 4) (by fun_prop)).continuousOn.congr fun p hp => ?_
    simp only [Set.mem_ofPred_eq, ht_def] at hp
    obtain ⟨⟨_, _⟩, _, _⟩ := hbd p
    refine key p _ _ ?_
    simp only [squareParam, hs_def]
    split_ifs <;> linarith
  · refine (hg (fun p => (4 - t p) / 4) (by fun_prop)).continuousOn.congr fun p hp => ?_
    simp only [Set.mem_ofPred_eq, hs_def] at hp
    obtain ⟨⟨_, _⟩, _, _⟩ := hbd p
    by_cases h0 : (p.2.1.2 0 : ℝ) ≤ 0
    · refine Eq.trans ?_ (hend p _ (by simp only [ht_def]; linarith)).symm
      simp only [squareParam, if_pos h0, hp, zero_div, mul_zero, clampI_zero]
      exact P.source
    · refine key p _ _ ?_
      simp only [squareParam, ht_def, if_neg h0]
      split_ifs <;> linarith

/-- The commutator for `k = l = 1`: `[a, b]` is the class of the loop read round
`∂(I × I)` from `(0, 0)`, the path word `f g f⁻¹ g⁻¹` (the field's first-then-second `π₁`),
which in Mathlib's product on `HomotopyGroup` (`⟦p⟧ * ⟦q⟧ = ⟦transAt i q p⟧`, second factor
first) is `b⁻¹ * a⁻¹ * b * a`. Catalogue: ht-def-whitehead-product. -/
theorem commutator (a b : HomotopyGroup (Fin (0 + 1)) X x) :
    HomotopyGroup.IsWhiteheadProduct (p := 0) (q := 0) a b (b⁻¹ * a⁻¹ * b * a) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  set P := commLoop (genLoopEquivOfUnique (Fin 1) f) (genLoopEquivOfUnique (Fin 1) g) with hP
  refine ⟨f, g, (genLoopEquivOfUnique (Fin 1)).symm P, rfl, rfl, ?_,
    ⟨fun p => P (clampI ((1 + 3 * (p.1 : ℝ)) * squareParam p.2)),
      continuous_squareHomotopy P⟩, ?_, ?_, ?_⟩
  · refine HomotopyGroup.pi1MulEquivFundamentalGroup.injective ?_
    show HomotopyGroup.pi1MulEquivFundamentalGroup _ = HomotopyGroup.pi1MulEquivFundamentalGroup
      ((show π_ 1 X x from ⟦g⟧)⁻¹ * (show π_ 1 X x from ⟦f⟧)⁻¹ * (show π_ 1 X x from ⟦g⟧) *
        (show π_ 1 X x from ⟦f⟧))
    erw [map_mul, map_mul, map_mul, map_inv, map_inv]
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (genLoopEquivOfUnique (Fin 1) ((genLoopEquivOfUnique (Fin 1)).symm P))) = _
    rw [Equiv.apply_symm_apply]
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (genLoopEquivOfUnique (Fin 1) g)))⁻¹ *
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (genLoopEquivOfUnique (Fin 1) f)))⁻¹ *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (genLoopEquivOfUnique (Fin 1) g)) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (genLoopEquivOfUnique (Fin 1) f))
    simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, hP, commLoop]
    exact Quotient.sound ⟨Path.Homotopy.transAssoc _ _ _⟩
  · intro y
    refine Eq.trans ?_ (commLoop_squareParam f g y)
    show P (clampI ((1 + 3 * ((0 : I) : ℝ)) * squareParam y)) = P _
    simp only [Set.Icc.coe_zero, mul_zero, add_zero, one_mul]
  · intro y
    obtain ⟨⟨hs0, hs1⟩, ht0, ht1⟩ := And.intro (y.1.1 0).2 (y.1.2 0).2
    show P (clampI ((1 + 3 * ((1 : I) : ℝ)) * squareParam y)) = _
    norm_num only [Set.Icc.coe_one]
    split_ifs with h
    · have ht : (y.1.2 0 : ℝ) = 0 := congrArg Subtype.val h
      simp only [squareParam, if_pos ht.le]
      show P _ = P (y.1.1 0)
      congr 1
      exact Subtype.ext (by rw [clampI_of_mem (by linarith) (by linarith)]; ring)
    · have ht : ¬ (y.1.2 0 : ℝ) ≤ 0 := fun h' => h (Subtype.ext (le_antisymm h' ht0))
      rw [clampI_of_one_le]
      · exact P.target
      · unfold squareParam
        split_ifs <;> linarith
  · intro τ y hy
    have h0 : (y.1.2 0 : ℝ) = 0 := by rw [hy]; rfl
    have h1 : (y.1.1 0 : ℝ) = 0 := by rw [hy]; rfl
    show P _ = x
    simp only [squareParam, if_pos h0.le, h1, zero_div, mul_zero, clampI_zero]
    exact P.source

end HomotopyGroup.IsWhiteheadProduct.Sanity

namespace PointedTopCat.IsWhiteheadProduct.Sanity

/-- A homotopy rel `S` from a continuous family. -/
theorem homotopicRel_of_family {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (Φ : I × Y → Z) (hΦ : Continuous Φ) (f₀ f₁ : C(Y, Z)) (S : Set Y)
    (h₀ : ∀ y, Φ (0, y) = f₀ y) (h₁ : ∀ y, Φ (1, y) = f₁ y)
    (hS : ∀ t, ∀ y ∈ S, Φ (t, y) = f₀ y) : f₀.HomotopicRel f₁ S :=
  ⟨{ toFun := Φ, continuous_toFun := hΦ, map_zero_left := h₀, map_one_left := h₁, prop' := hS }⟩

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Mathlib's null-homotopy `1 ≃ γ γ⁻¹` of a loop, at time `θ`. -/
noncomputable def loopNull (θ : I) (γ : Path x x) : Path x x where
  toFun s := γ ⟨Path.Homotopy.reflTransSymmAux (θ, s), Path.Homotopy.reflTransSymmAux_mem_I _⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
    (Path.Homotopy.continuous_reflTransSymmAux.comp (continuous_const.prodMk continuous_id)) _)
  source' := Path.Homotopy.source (Path.Homotopy.reflTransSymm γ) θ
  target' := Path.Homotopy.target (Path.Homotopy.reflTransSymm γ) θ

/-- `γ γ⁻¹ ≃ 1` continuously in `γ`, rel a point where `γ = 1`. -/
theorem transSymm_null {Y : Type*} [TopologicalSpace Y] (c : C(Y, Path x x)) (y₀ : Y)
    (hc : c y₀ = Path.refl x) :
    (ContinuousMap.mk (fun y => (c y).trans (c y).symm)
      (c.continuous.path_trans (Path.continuous_symm.comp c.continuous))).HomotopicRel
      (ContinuousMap.const _ (Path.refl x)) {y₀} := by
  refine homotopicRel_of_family (fun z => loopNull (σ z.1) (c z.2)) ?_ _ _ _ ?_ ?_ ?_
  · exact Path.continuous_uncurry_iff.1 ((Path.continuous_uncurry_iff.2 c.continuous).comp
      ((continuous_snd.comp continuous_fst).prodMk (Continuous.subtype_mk
        (Path.Homotopy.continuous_reflTransSymmAux.comp
          ((continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)) _)))
  · intro y
    show loopNull (σ 0) (c y) = (c y).trans (c y).symm
    rw [symm_zero]
    exact Path.ext (funext fun s =>
      ContinuousMap.HomotopyWith.apply_one (Path.Homotopy.reflTransSymm (c y)) s)
  · intro y
    show loopNull (σ 1) (c y) = Path.refl x
    rw [symm_one]
    exact Path.ext (funext fun s =>
      ContinuousMap.HomotopyWith.apply_zero (Path.Homotopy.reflTransSymm (c y)) s)
  · intro t y hy
    rw [Set.mem_singleton_iff.1 hy]
    show loopNull (σ t) (c y₀) = (c y₀).trans (c y₀).symm
    rw [hc, Path.refl_symm, Path.refl_trans_refl]
    exact Path.ext (funext fun _ => rfl)

/-- The Samelson map of `f ≡ 1` and `g` is null rel the basepoint.
Catalogue: ht-def-whitehead-product-2. -/
theorem samelson_null_left {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (j₀ : J)
    (k₀ : K) (f' : C(J, Path x x)) (g' : C(K, Path x x)) (hg : g' k₀ = Path.refl x)
    (hf : ∀ j, f' j = Path.refl x) :
    (HSpace.samelsonMap (Path.loopInverse x) f' g').HomotopicRel
      (ContinuousMap.const _ (Path.refl x)) {(j₀, k₀)} := by
  have hd : ∀ t : I, Path.delayReflLeft t (Path.refl x) = Path.refl x :=
    fun t => Path.ext (funext fun _ => rfl)
  refine ContinuousMap.HomotopicRel.trans ?_ (transSymm_null (g'.comp ContinuousMap.snd) _ hg)
  refine homotopicRel_of_family (fun z : I × (J × K) => (Path.delayReflLeft z.1 (g' z.2.2)).trans
    (Path.delayReflLeft z.1 (g' z.2.2).symm)) ?_ _ _ _ ?_ ?_ ?_
  · exact (Path.continuous_delayReflLeft.comp (continuous_fst.prodMk
      (g'.continuous.comp (continuous_snd.comp continuous_snd)))).path_trans
      (Path.continuous_delayReflLeft.comp (continuous_fst.prodMk (Path.continuous_symm.comp
        (g'.continuous.comp (continuous_snd.comp continuous_snd)))))
  · intro y
    show (Path.delayReflLeft 0 (g' y.2)).trans (Path.delayReflLeft 0 (g' y.2).symm) =
      ((f' y.1).trans (g' y.2)).trans ((f' y.1).symm.trans (g' y.2).symm)
    rw [hf, Path.delayReflLeft_zero, Path.delayReflLeft_zero, Path.refl_symm]
  · intro y
    show (Path.delayReflLeft 1 (g' y.2)).trans (Path.delayReflLeft 1 (g' y.2).symm) =
      (g' y.2).trans (g' y.2).symm
    rw [Path.delayReflLeft_one, Path.delayReflLeft_one]
  · rintro t _ rfl
    show (Path.delayReflLeft t (g' k₀)).trans (Path.delayReflLeft t (g' k₀).symm) =
      ((f' j₀).trans (g' k₀)).trans ((f' j₀).symm.trans (g' k₀).symm)
    simp only [hf, hg, Path.refl_symm, hd, Path.refl_trans_refl]

/-- The Samelson map of `f` and `g ≡ 1` is null rel the basepoint.
Catalogue: ht-def-whitehead-product-2. -/
theorem samelson_null_right {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (j₀ : J)
    (k₀ : K) (f' : C(J, Path x x)) (g' : C(K, Path x x)) (hf : f' j₀ = Path.refl x)
    (hg : ∀ k, g' k = Path.refl x) :
    (HSpace.samelsonMap (Path.loopInverse x) f' g').HomotopicRel
      (ContinuousMap.const _ (Path.refl x)) {(j₀, k₀)} := by
  have hd : ∀ t : I, Path.delayReflRight t (Path.refl x) = Path.refl x :=
    fun t => Path.ext (funext fun _ => rfl)
  refine ContinuousMap.HomotopicRel.trans ?_ (transSymm_null (f'.comp ContinuousMap.fst) _ hf)
  refine homotopicRel_of_family (fun z : I × (J × K) => (Path.delayReflRight z.1 (f' z.2.1)).trans
    (Path.delayReflRight z.1 (f' z.2.1).symm)) ?_ _ _ _ ?_ ?_ ?_
  · exact (Path.continuous_delayReflRight.comp (continuous_fst.prodMk
      (f'.continuous.comp (continuous_fst.comp continuous_snd)))).path_trans
      (Path.continuous_delayReflRight.comp (continuous_fst.prodMk (Path.continuous_symm.comp
        (f'.continuous.comp (continuous_fst.comp continuous_snd)))))
  · intro y
    show (Path.delayReflRight 0 (f' y.1)).trans (Path.delayReflRight 0 (f' y.1).symm) =
      ((f' y.1).trans (g' y.2)).trans ((f' y.1).symm.trans (g' y.2).symm)
    rw [hg, Path.delayReflRight_zero, Path.delayReflRight_zero, Path.refl_symm]
  · intro y
    show (Path.delayReflRight 1 (f' y.1)).trans (Path.delayReflRight 1 (f' y.1).symm) =
      (f' y.1).trans (f' y.1).symm
    rw [Path.delayReflRight_one, Path.delayReflRight_one]
  · rintro t _ rfl
    show (Path.delayReflRight t (f' j₀)).trans (Path.delayReflRight t (f' j₀).symm) =
      ((f' j₀).trans (g' k₀)).trans ((f' j₀).symm.trans (g' k₀).symm)
    simp only [hf, hg, Path.refl_symm, hd, Path.refl_trans_refl]

/-- The constant based map `A → B`. -/
def constHom (A B : PointedTopCat.{u}) : A ⟶ B :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ B.pt)) (by ext ⟨⟩; rfl)

/-- `[0, g] = 0` in `[Σ(J ∧ K), X]`: the constant map is a Whitehead product of the constant
map and any `g`. Catalogue: ht-def-whitehead-product-2. -/
theorem const_left {J K X : PointedTopCat.{u}} (g : suspension.obj K ⟶ X) :
    IsWhiteheadProduct (constHom (suspension.obj J) X) g (constHom _ X) := by
  have hg : (suspensionLoopAdjunction.homEquiv _ _ g).right.hom K.pt = Path.refl X.pt :=
    ConcreteCategory.congr_hom (Under.w (suspensionLoopAdjunction.homEquiv _ _ g)) PUnit.unit
  unfold IsWhiteheadProduct Path.IsSamelsonProduct HSpace.IsSamelsonProduct
  refine ⟨rfl, hg, rfl, ContinuousMap.HomotopicRel.symm ?_⟩
  refine (samelson_null_left J.pt K.pt _ _ hg fun _ => rfl).trans ?_
  convert ContinuousMap.HomotopicRel.refl _ using 2
  all_goals exact ContinuousMap.ext fun _ => rfl

/-- `[f, 0] = 0` in `[Σ(J ∧ K), X]`. Catalogue: ht-def-whitehead-product-2. -/
theorem const_right {J K X : PointedTopCat.{u}} (f : suspension.obj J ⟶ X) :
    IsWhiteheadProduct f (constHom (suspension.obj K) X) (constHom _ X) := by
  have hf : (suspensionLoopAdjunction.homEquiv _ _ f).right.hom J.pt = Path.refl X.pt :=
    ConcreteCategory.congr_hom (Under.w (suspensionLoopAdjunction.homEquiv _ _ f)) PUnit.unit
  unfold IsWhiteheadProduct Path.IsSamelsonProduct HSpace.IsSamelsonProduct
  refine ⟨hf, rfl, rfl, ContinuousMap.HomotopicRel.symm ?_⟩
  refine (samelson_null_right J.pt K.pt _ _ hf fun _ => rfl).trans ?_
  convert ContinuousMap.HomotopicRel.refl _ using 2
  all_goals exact ContinuousMap.ext fun _ => rfl

end PointedTopCat.IsWhiteheadProduct.Sanity

namespace PointedTopCat.EHPSequence.Sanity

variable {X : PointedTopCat.{u}} {n : ℕ} (D : PointedTopCat.EHPSequence X n)

/-- `H ∘ E = 0` in the metastable range. Catalogue:
ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
theorem H_E (m : ℕ) (hm : m + 1 ≤ 3 * n - 2) (a : HomotopyGroup (Fin (m + 1)) X.right X.pt) :
    D.H m (D.E m a) = 1 := by
  have h : D.E m a ∈ (D.E m).range := ⟨a, rfl⟩
  rw [D.range_E m hm] at h
  exact (MonoidHom.mem_ker).1 h

/-- `P ∘ H = 0` in the metastable range. Catalogue:
ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
theorem P_H (m : ℕ) (hm : m + 2 ≤ 3 * n - 2)
    (b : HomotopyGroup (Fin (m + 3)) (suspension.obj X).right (suspension.obj X).pt) :
    D.P m (D.H (m + 1) b) = 1 := by
  have h : D.H (m + 1) b ∈ (D.H (m + 1)).range := ⟨b, rfl⟩
  rw [D.range_H m hm] at h
  exact (MonoidHom.mem_ker).1 h

/-- `E ∘ P = 0` in the metastable range. Catalogue:
ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
theorem E_P (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) (c : HomotopyGroup (Fin (m + 3))
    (smashProduct (suspension.obj X) X).right (smashProduct (suspension.obj X) X).pt) :
    D.E m (D.P m c) = 1 := by
  have h : D.P m c ∈ (D.P m).range := ⟨c, rfl⟩
  rw [D.range_P m hm] at h
  exact (MonoidHom.mem_ker).1 h

/-- The homotopy groups of a subsingleton space are trivial. -/
theorem homotopyGroup_subsingleton {N X : Type*} [TopologicalSpace X] [Subsingleton X] (x : X) :
    Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g =>
    congrArg _ (GenLoop.ext f g fun _ => Subsingleton.elim _ _)⟩

/-- In a trivial group any two subgroups agree. -/
theorem subgroup_eq {G : Type*} [Group G] [Subsingleton G] (A B : Subgroup G) : A = B :=
  Subgroup.ext fun x => by rw [Subsingleton.elim x 1]; simp [A.one_mem, B.one_mem]

/-- The one-point based space. -/
def onePoint : PointedTopCat.{u} := of PUnit.{u + 1} PUnit.unit

instance : Subsingleton onePoint.{u}.right := inferInstanceAs (Subsingleton PUnit)

/-- `Σ∗` is a point: every `(∗, s)` is collapsed. -/
instance : Subsingleton (suspension.obj onePoint.{u}).right :=
  ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
    Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩

/-- The smash product with a point is a point: every `(∗, a)` is collapsed. -/
instance (Y Z : PointedTopCat.{u}) [Subsingleton Y.right] : Subsingleton (smashProduct Y Z).right :=
  ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
    Quot.sound ⟨Or.inl (Subsingleton.elim _ _), Or.inl (Subsingleton.elim _ _)⟩⟩

/-- The EHP maps of the one-point space, all trivial, for any `n`. -/
noncomputable def onePointEHP (n : ℕ) : EHPSequence onePoint.{u} n where
  E _ := 1
  H _ := 1
  P _ := 1
  E_mk _ _ _ _ := (homotopyGroup_subsingleton _).elim _ _
  range_E _ _ := @subgroup_eq _ _ (homotopyGroup_subsingleton _) _ _
  range_H _ _ := @subgroup_eq _ _ (homotopyGroup_subsingleton _) _ _
  range_P _ _ := @subgroup_eq _ _ (homotopyGroup_subsingleton _) _ _
  H_eq_iff _ _ _ _ := iff_of_true ((homotopyGroup_subsingleton _).elim _ _)
    ⟨GenLoop.const, GenLoop.const, (homotopyGroup_subsingleton _).elim _ _,
      (homotopyGroup_subsingleton _).elim _ _, by
        convert ContinuousMap.HomotopicRel.refl _
        exact Subsingleton.elim _ _⟩
  P_eq_iff _ _ _ _ := iff_of_true ((homotopyGroup_subsingleton _).elim _ _)
    ⟨GenLoop.const, GenLoop.const, .const _ (suspension.obj onePoint).pt,
      .const _ (smashProduct _ _).pt, (homotopyGroup_subsingleton _).elim _ _,
      (homotopyGroup_subsingleton _).elim _ _, fun _ _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
      fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- Degenerate witness: the EHP maps of the one-point space with `n = 1` (every homotopy group
trivial, `E = H = P = 0`); the fields are jointly satisfiable, nothing more.
Catalogue: ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
noncomputable def degenerate : EHPSequence onePoint.{0} 1 := onePointEHP 1

end PointedTopCat.EHPSequence.Sanity

namespace PointedTopCat.EHPSequence.Sanity

section Map

variable {N Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

/-- The generalized loop `φ ∘ f` of a based map `φ`. -/
def genLoopMap (φ : C(Y, Z)) (hφ : φ y = z) (f : Ω^ N Y y) : Ω^ N Z z :=
  ⟨φ.comp f.1, fun t ht => show φ (f t) = z by rw [GenLoop.boundary f t ht, hφ]⟩

theorem genLoopMap_homotopic (φ : C(Y, Z)) (hφ : φ y = z) {f g : Ω^ N Y y}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (genLoopMap φ hφ f) (genLoopMap φ hφ g) :=
  h.map fun F => F.compContinuousMap φ

/-- The homomorphism `φ_* : π_N(Y, y) → π_N(Z, z)` induced by a based map `φ`. -/
noncomputable def homotopyGroupMap [DecidableEq N] [Nonempty N] (φ : C(Y, Z)) (hφ : φ y = z) :
    HomotopyGroup N Y y →* HomotopyGroup N Z z where
  toFun := Quotient.map (genLoopMap φ hφ) fun _ _ => genLoopMap_homotopic φ hφ
  map_one' := by
    show Quotient.mk _ _ = Quotient.mk _ _
    exact congrArg _ (GenLoop.ext _ _ fun _ => hφ)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have i : N := Classical.arbitrary N
    have h1 := @HomotopyGroup.mul_spec N Y _ y _ _ i p q
    have h2 := @HomotopyGroup.mul_spec N Z _ z _ _ i (genLoopMap φ hφ p) (genLoopMap φ hφ q)
    refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    change φ (GenLoop.transAt i q p t) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl

theorem homotopyGroupMap_mk [DecidableEq N] [Nonempty N] (φ : C(Y, Z)) (hφ : φ y = z)
    (f : Ω^ N Y y) : homotopyGroupMap φ hφ (⟦f⟧ : HomotopyGroup N Y y) = ⟦genLoopMap φ hφ f⟧ :=
  rfl

end Map

section Suspension

variable (X : PointedTopCat.{u}) {m : ℕ}

theorem continuous_init (m : ℕ) : Continuous fun t : I^(Fin (m + 2)) => Fin.init t :=
  continuous_pi fun i => continuous_apply i.castSucc

/-- The suspension `Σf(t) = [f(t₀, …, t_m), t_{m+1}]` of `f : (I^{m+1}, ∂) → (X, x₀)`. -/
def suspLoop (f : Ω^ (Fin (m + 1)) X.right X.pt) :
    Ω^ (Fin (m + 2)) (suspension.obj X).right (suspension.obj X).pt :=
  ⟨⟨fun t => Quot.mk _ (f (Fin.init t), t (Fin.last _)),
    continuous_quot_mk.comp (((map_continuous f.1).comp (continuous_init m)).prodMk
      (continuous_apply _))⟩,
    fun t ⟨i, hi⟩ => Quot.sound ⟨by
      induction i using Fin.lastCases with
      | last => exact .inr hi
      | cast j => exact .inl (GenLoop.boundary f _ ⟨j, hi⟩), .inl rfl⟩⟩

theorem suspLoop_apply (f : Ω^ (Fin (m + 1)) X.right X.pt) (t : I^(Fin (m + 2))) :
    suspLoop X f t = Quot.mk _ (f (Fin.init t), t (Fin.last _)) :=
  rfl

/-- The suspension of a homotopy rel `∂`. -/
def suspHomotopy {f g : Ω^ (Fin (m + 1)) X.right X.pt}
    (F : f.1.HomotopyRel g.1 (Cube.boundary _)) :
    (suspLoop X f).1.HomotopyRel (suspLoop X g).1 (Cube.boundary _) where
  toFun p := Quot.mk _ (F (p.1, Fin.init p.2), p.2 (Fin.last _))
  continuous_toFun := continuous_quot_mk.comp (((map_continuous F).comp
    (continuous_fst.prodMk ((continuous_init m).comp continuous_snd))).prodMk
      ((continuous_apply _).comp continuous_snd))
  map_zero_left t := by
    simp only [ContinuousMap.HomotopyWith.apply_zero, GenLoop.coe_coe, suspLoop_apply]; rfl
  map_one_left t := by
    simp only [ContinuousMap.HomotopyWith.apply_one, GenLoop.coe_coe, suspLoop_apply]; rfl
  prop' s t := fun ⟨i, hi⟩ => by
    change Quot.mk _ _ = Quot.mk _ _
    induction i using Fin.lastCases with
    | last => exact Quot.sound ⟨.inr hi, .inr hi⟩
    | cast j => rw [F.eq_fst s ⟨j, hi⟩]; rfl

/-- The suspension homomorphism `E : π_{m+1}(X) → π_{m+2}(ΣX)`, `E[f] = [Σf]`. -/
noncomputable def suspHom (m : ℕ) : HomotopyGroup (Fin (m + 1)) X.right X.pt →*
    HomotopyGroup (Fin (m + 2)) (suspension.obj X).right (suspension.obj X).pt where
  toFun := Quotient.map (suspLoop X) fun _ _ h => h.map (suspHomotopy X)
  map_one' := by
    show Quotient.mk _ _ = Quotient.mk _ _
    exact congrArg _ (GenLoop.ext _ _ fun _ => Quot.sound ⟨.inl rfl, .inl rfl⟩)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have h1 := @HomotopyGroup.mul_spec _ X.right _ X.pt _ _ 0 p q
    have h2 := @HomotopyGroup.mul_spec _ (suspension.obj X).right _ (suspension.obj X).pt _ _
      (Fin.castSucc 0) (suspLoop X p) (suspLoop X q)
    refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    change Quot.mk _ (GenLoop.transAt 0 q p (Fin.init t), t (Fin.last _)) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy, suspLoop_apply, Fin.init_update_castSucc]
    rw [Function.update_of_ne (Fin.castSucc_ne_last 0).symm,
      Function.update_of_ne (Fin.castSucc_ne_last 0).symm]
    simp only [show Fin.init t 0 = t (Fin.castSucc 0) from rfl]
    split_ifs with h
    exacts [(if_pos h).symm, (if_neg h).symm]

theorem suspHom_mk (m : ℕ) (f : Ω^ (Fin (m + 1)) X.right X.pt) :
    suspHom X m ⟦f⟧ = ⟦suspLoop X f⟧ :=
  rfl

end Suspension

section SphereZero

/-- The `0`-sphere `S⁰ = {false, true}`, discrete, based at `false`. -/
def sphereZero : PointedTopCat.{0} := PointedTopCat.of Bool false

instance : DiscreteTopology sphereZero.right := ⟨rfl⟩

/-- Every generalized loop in the discrete space `S⁰` is constant, so `π_{m+1}(S⁰)` is trivial. -/
instance subsingleton_homotopyGroup_sphereZero (m : ℕ) :
    Subsingleton (HomotopyGroup (Fin (m + 1)) sphereZero.right sphereZero.pt) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g => congrArg _ (GenLoop.ext f g fun t => by
    have hc : ∀ h : Ω^ (Fin (m + 1)) sphereZero.right sphereZero.pt, h t = h (fun _ => 0) :=
      fun h => PreconnectedSpace.constant (Y := sphereZero.right) inferInstance (map_continuous h.1)
    rw [hc f, hc g, GenLoop.boundary f _ ⟨0, .inl rfl⟩, GenLoop.boundary g _ ⟨0, .inl rfl⟩])⟩

/-- `ι : ΣS⁰ → ΣS⁰ ∧ S⁰`, `y ↦ y ∧ true`. -/
def smashIncl : C((suspension.obj sphereZero).right,
    (smashProduct (suspension.obj sphereZero) sphereZero).right) :=
  ⟨fun y => SmashProduct.mk _ _ y true, continuous_quot_mk.comp (by fun_prop)⟩

theorem smashIncl_pt : smashIncl (suspension.obj sphereZero).pt =
    (smashProduct (suspension.obj sphereZero) sphereZero).pt :=
  Quot.sound ⟨.inl rfl, .inl rfl⟩

/-- The retraction `ΣS⁰ ∧ S⁰ → ΣS⁰`, `y ∧ true ↦ y`, `y ∧ false ↦ ∗`. -/
def smashRetr : C((smashProduct (suspension.obj sphereZero) sphereZero).right,
    (suspension.obj sphereZero).right) :=
  ⟨Quot.lift (fun p : (suspension.obj sphereZero).right × sphereZero.right =>
      if (show Bool from p.2) = true then p.1 else (suspension.obj sphereZero).pt)
    (fun p q hpq => by
      have key : ∀ r : (suspension.obj sphereZero).right × sphereZero.right,
          (r.1 = (suspension.obj sphereZero).pt ∨ r.2 = sphereZero.pt) →
          (if (show Bool from r.2) = true then r.1 else (suspension.obj sphereZero).pt) =
            (suspension.obj sphereZero).pt := by
        rintro ⟨r1, (_ | _)⟩ (h | h) <;> first | rfl | exact h | exact absurd h Bool.noConfusion
      exact (key p hpq.1).trans (key q hpq.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun b => by
      cases b
      exacts [continuous_const, continuous_id])⟩

theorem smashRetr_pt : smashRetr (smashProduct (suspension.obj sphereZero) sphereZero).pt =
    (suspension.obj sphereZero).pt :=
  if_neg (t := (suspension.obj sphereZero).pt) Bool.false_ne_true

theorem smashIncl_injective (m : ℕ) : Function.Injective
    (homotopyGroupMap (N := Fin (m + 2)) smashIncl smashIncl_pt) := by
  refine Function.LeftInverse.injective (g := homotopyGroupMap smashRetr smashRetr_pt) ?_
  intro a
  induction a using Quotient.inductionOn with | h f => ?_
  exact congrArg _ (GenLoop.ext _ _ fun t =>
    show (if (true : Bool) = true then f t else (suspension.obj sphereZero).pt) = f t
      from if_pos rfl)

/-- Degenerate example: the EHP maps of `S⁰ = {false, true}` for `n = 1`. Here `E` is the genuine
suspension homomorphism `π_{m+1}(S⁰) → π_{m+2}(ΣS⁰)`, `H = ι_*` for `ι : ΣS⁰ → ΣS⁰ ∧ S⁰`,
`y ↦ y ∧ true`, and `P = 0` (into the trivial `π_{m+1}(S⁰)`). The sequence is exact at
`π₂(ΣS⁰)`, the one spot of the range `k ≤ 3n - 2 = 1`, since `π₁(S⁰) = 0` and `ι_*` is split
injective. -/
noncomputable def sphereZeroEHP : EHPSequence sphereZero 1 where
  E := suspHom sphereZero
  H _ := homotopyGroupMap smashIncl smashIncl_pt
  P _ := 1
  E_mk m f g hg := congrArg _ (GenLoop.ext _ _ fun t => (hg t).symm)
  range_E m hm := by
    obtain rfl : m = 0 := by omega
    rw [(MonoidHom.ker_eq_bot_iff _).2 (smashIncl_injective 0)]
    ext a
    refine ⟨?_, fun h => (Subgroup.mem_bot.1 h) ▸ Subgroup.one_mem _⟩
    rintro ⟨b, rfl⟩
    rw [Subsingleton.elim b 1, map_one]
    exact Subgroup.one_mem _
  range_H m hm := absurd hm (by omega)
  range_P m hm := absurd hm (by omega)

end SphereZero

section Genuine

/-- Catalogue: ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
theorem E_eq_suspHom {X : PointedTopCat.{u}} {n : ℕ} (D : EHPSequence X n) (m : ℕ) :
    D.E m = suspHom X m := by
  ext a
  induction a using Quotient.inductionOn with | h f => ?_
  exact D.E_mk m f (suspLoop X f) fun _ => rfl

/-- Degenerate case of the truncated `3n - 2`: for `n = 0` no exactness law applies, so every
based space carries EHP maps (`E` the suspension homomorphism, `H` and `P` trivial).
Catalogue: ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
theorem nonempty_zero (X : PointedTopCat.{u}) : Nonempty (EHPSequence X 0) :=
  ⟨{ E := suspHom X
     H := fun _ => 1
     P := fun _ => 1
     E_mk := fun _ _ _ hg => congrArg _ (GenLoop.ext _ _ fun t => (hg t).symm)
     range_E := fun _ hm => absurd hm (by omega)
     range_H := fun _ hm => absurd hm (by omega)
     range_P := fun _ hm => absurd hm (by omega) }⟩

end Genuine

section Hopf

variable {X : PointedTopCat.{u}} {m : ℕ}

theorem diagonalContraction_one (y : (suspension.obj X).right) :
    diagonalContraction X (1, y) = (smashProduct (suspension.obj X) (suspension.obj X)).pt := by
  induction y using Quot.ind with | mk q => ?_
  obtain ⟨x, t⟩ := q
  exact Quot.sound ⟨.inl (Quot.sound ⟨.inr (.inl (by simp)), .inl rfl⟩), .inl rfl⟩

theorem diagonalContraction_pt (s : I) : diagonalContraction X (s, (suspension.obj X).pt) =
    (smashProduct (suspension.obj X) (suspension.obj X)).pt :=
  Quot.sound ⟨.inl (Quot.sound ⟨.inl rfl, .inl rfl⟩), .inl rfl⟩

theorem suspendRight_pt (Y : PointedTopCat.{u}) (s : I) :
    suspendRight Y X (s, (smashProduct Y X).pt) = (smashProduct Y (suspension.obj X)).pt :=
  Quot.sound ⟨.inl rfl, .inl rfl⟩

theorem hopfMap_of_le (f : C(I^Fin (m + 1), (suspension.obj X).right)) {s : I}
    (hs : (s : ℝ) ≤ 1 / 2) (t : I^Fin (m + 1)) : hopfMap f (s, t) =
      diagonalContraction X (Set.projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ)), f t) :=
  if_pos hs

theorem hopfMap_of_lt (f : C(I^Fin (m + 1), (suspension.obj X).right)) {s : I}
    (hs : 1 / 2 < (s : ℝ)) (t : I^Fin (m + 1)) {r : I}
    (hr : Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) = r) : hopfMap f (s, t) =
      SmashProduct.mk _ _ (f (Function.update t (Fin.last m) (σ r * t (Fin.last m))))
        (f (Function.update t (Fin.last m) (σ (σ r * σ (t (Fin.last m)))))) := by
  subst hr
  exact if_neg (not_le.2 hs)

/-- The Hopf map of a suspension runs through one contraction backwards and then forwards. -/
theorem hopfMap_suspension (f : C(I^Fin (m + 1), (suspension.obj X).right))
    (x : (I^Fin m) → X.right) (s : I) (t : I^Fin (m + 1)) (hf : ∀ t', Fin.init t' = Fin.init t →
      f t' = Quot.mk _ (x (Fin.init t'), t' (Fin.last _))) :
    hopfMap f (s, t) = diagonalContraction X
      (Set.projIcc 0 1 zero_le_one |1 - 2 * (s : ℝ)|, f t) := by
  obtain hs | hs := le_or_gt (s : ℝ) (1 / 2)
  · rw [hopfMap_of_le f hs, abs_of_nonneg (by linarith)]
  · have hi : ∀ r, Fin.init (Function.update t (Fin.last m) r) = Fin.init t := fun r => by simp
    rw [hopfMap_of_lt f hs t rfl, hf _ (hi _), hf _ (hi _), hf t rfl, abs_of_neg (by linarith),
      neg_sub, hi, hi]
    simp only [Function.update_self]
    rfl

/-- The Hopf map of a loop is the base point on the boundary. -/
theorem hopfMap_boundary (f : Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt)
    {s : I} {t : I^Fin (m + 1)} (h : s = 0 ∨ s = 1 ∨ t ∈ Cube.boundary _) :
    hopfMap f.1 (s, t) = (smashProduct (suspension.obj X) (suspension.obj X)).pt := by
  have hb : ∀ {y z : (suspension.obj X).right}, y = (suspension.obj X).pt ∨
      z = (suspension.obj X).pt → SmashProduct.mk (suspension.obj X).pt (suspension.obj X).pt y z =
        (smashProduct (suspension.obj X) (suspension.obj X)).pt := fun h => Quot.sound ⟨h, .inl rfl⟩
  obtain hs | hs := le_or_gt (s : ℝ) (1 / 2)
  · rw [hopfMap_of_le f.1 hs]
    obtain rfl | rfl | h := h
    · simp [diagonalContraction_one]
    · norm_num at hs
    · rw [show f.1 t = _ from GenLoop.boundary f t h, diagonalContraction_pt]
  · rw [hopfMap_of_lt f.1 hs t rfl]
    obtain rfl | rfl | ⟨i, hi⟩ := h
    · norm_num at hs
    · refine hb (.inl (GenLoop.boundary f _ ⟨Fin.last m, .inl ?_⟩))
      simp only [Function.update_self]
      norm_num
    · obtain rfl | hne := eq_or_ne i (Fin.last m)
      · obtain h0 | h1 := hi
        · exact hb (.inl (GenLoop.boundary f _ ⟨Fin.last m, .inl (by simp [h0])⟩))
        · exact hb (.inr (GenLoop.boundary f _ ⟨Fin.last m, .inr (by simp [h1])⟩))
      · exact hb (.inl (GenLoop.boundary f _ ⟨i, by rwa [Function.update_of_ne hne]⟩))

/-- The suspension of a loop in the second factor is the base point on the boundary. -/
theorem suspendRight_boundary (Y : PointedTopCat.{u})
    (g : Ω^ (Fin (m + 1)) (smashProduct Y X).right (smashProduct Y X).pt)
    {s : I} {t : I^Fin (m + 1)} (h : s = 0 ∨ s = 1 ∨ t ∈ Cube.boundary _) :
    suspendRight Y X (s, g t) = (smashProduct Y (suspension.obj X)).pt := by
  obtain rfl | rfl | h := h
  · generalize g t = y
    induction y using Quot.ind with | mk q => ?_
    exact Quot.sound ⟨.inr (Quot.sound ⟨.inr (.inl rfl), .inl rfl⟩), .inl rfl⟩
  · generalize g t = y
    induction y using Quot.ind with | mk q => ?_
    exact Quot.sound ⟨.inr (Quot.sound ⟨.inr (.inr rfl), .inl rfl⟩), .inl rfl⟩
  · rw [GenLoop.boundary g t h, suspendRight_pt]

/-- The contraction that cancels the Hopf map of a suspension is constant on the boundary. -/
theorem diagonalContraction_boundary
    (f : Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt) (r : I) {s : I}
    {t : I^Fin (m + 1)} (h : s = 0 ∨ s = 1 ∨ t ∈ Cube.boundary _) :
    diagonalContraction X (r ⊔ Set.projIcc 0 1 zero_le_one |1 - 2 * (s : ℝ)|, f t) =
      (smashProduct (suspension.obj X) (suspension.obj X)).pt := by
  have key : Set.projIcc (0 : ℝ) 1 zero_le_one |1 - 2 * (s : ℝ)| = 1 → 
      diagonalContraction X (r ⊔ Set.projIcc 0 1 zero_le_one |1 - 2 * (s : ℝ)|, f t) =
        (smashProduct (suspension.obj X) (suspension.obj X)).pt := fun h => by
    rw [h, max_eq_right le_one', diagonalContraction_one]
  obtain rfl | rfl | h := h
  · exact key (by norm_num)
  · exact key (by norm_num)
  · rw [GenLoop.boundary _ _ h, diagonalContraction_pt]

/-- **A suspension has Hopf invariant zero.** -/
theorem isHopfInvariant_suspHom (c : HomotopyGroup (Fin (m + 1)) X.right X.pt) :
    IsHopfInvariant (suspHom X m c) 1 := by
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
  refine ⟨suspLoop X γ, GenLoop.const, rfl, rfl, ⟨?_⟩⟩
  have hD : Continuous fun p : I × I × (I^Fin (m + 2)) => diagonalContraction X
      (p.1 ⊔ Set.projIcc 0 1 zero_le_one |1 - 2 * (p.2.1 : ℝ)|, suspLoop X γ p.2.2) :=
    (diagonalContraction X).continuous.comp ((continuous_fst.max (continuous_projIcc.comp
      (by fun_prop))).prodMk ((suspLoop X γ).1.continuous.comp (by fun_prop)))
  have h₀ : ∀ p, hopfMap (suspLoop X γ).1 p = diagonalContraction X
      (Set.projIcc 0 1 zero_le_one |1 - 2 * (p.1 : ℝ)|, suspLoop X γ p.2) := fun p =>
    hopfMap_suspension (suspLoop X γ).1 γ p.1 p.2 fun _ _ => rfl
  exact
    { toFun := fun p => diagonalContraction X
        (p.1 ⊔ Set.projIcc 0 1 zero_le_one |1 - 2 * (p.2.1 : ℝ)|, suspLoop X γ p.2.2)
      continuous_toFun := hD
      map_zero_left := fun p => by rw [h₀]; simp
      map_one_left := fun p => by
        rw [max_eq_left le_one', diagonalContraction_one]
        exact (suspendRight_pt _ _).symm
      prop' := fun r p hp => by
        refine Eq.trans (?_ : diagonalContraction X (r ⊔ Set.projIcc 0 1 zero_le_one
          |1 - 2 * (p.1 : ℝ)|, suspLoop X γ p.2) = _) (hopfMap_boundary (suspLoop X γ) hp).symm
        exact diagonalContraction_boundary (suspLoop X γ) r hp }

/-- **The boundary of a Hopf invariant is zero.** -/
theorem IsHopfInvariant.isHopfBoundary_one
    {a : HomotopyGroup (Fin (m + 3)) (suspension.obj X).right (suspension.obj X).pt}
    {b : HomotopyGroup (Fin (m + 3)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt} (h : IsHopfInvariant a b) :
    IsHopfBoundary b (1 : HomotopyGroup (Fin (m + 1)) X.right X.pt) := by
  obtain ⟨f, g, -, rfl, ⟨G⟩⟩ := h
  refine ⟨g, GenLoop.const, f.1, G.toContinuousMap, rfl, rfl, fun t ht => ?_,
    fun p => G.map_zero_left p, fun p => G.map_one_left p, fun r s t h => ?_⟩
  · refine (GenLoop.boundary f t ht).trans ?_
    by_cases h0 : Fin.init t (Fin.last (m + 1)) = 0
    · exact (Quot.sound ⟨.inl rfl, .inl rfl⟩ : (suspension.obj X).pt = Quot.mk _ _).trans
        (if_pos h0).symm
    · exact (if_neg h0).symm
  · refine (G.prop' r (s, t) h).trans ((hopfMap_boundary f h).trans ?_)
    by_cases h0 : Fin.init t (Fin.last (m + 1)) = 0
    · refine Eq.trans ?_ (if_pos h0).symm
      rw [show f.1 t = _ from GenLoop.boundary f t ⟨_, .inl h0⟩, diagonalContraction_pt]
    · exact (if_neg h0).symm

/-- **A boundary has suspension zero.** -/
theorem IsHopfBoundary.suspHom_eq_one {b : HomotopyGroup (Fin (m + 3))
      (smashProduct (suspension.obj X) X).right (smashProduct (suspension.obj X) X).pt}
    {c : HomotopyGroup (Fin (m + 1)) X.right X.pt} (h : IsHopfBoundary b c) :
    suspHom X m c = 1 := by
  obtain ⟨-, γ, f, -, -, rfl, hf, -⟩ := h
  let j : I × (I^Fin (m + 2)) → I^Fin (m + 3) := fun p =>
    Fin.snoc (α := fun _ => I) (Fin.snoc (α := fun _ => I) (Fin.init p.2) p.1) (p.2 (Fin.last _))
  have hj : Continuous j := by
    refine Continuous.finSnoc (A := fun _ => I) (Continuous.finSnoc (A := fun _ => I)
      (Continuous.finInit continuous_snd) continuous_fst) ?_
    exact (continuous_apply _).comp continuous_snd
  have hj₁ : ∀ p, Fin.init (j p) (Fin.last (m + 1)) = p.1 := fun p => by simp [j]
  have hj₀ : ∀ v, f (j (0, v)) = suspLoop X γ v := fun v => by
    refine (hf _ ⟨_, .inl (hj₁ (0, v))⟩).trans ((if_pos (hj₁ (0, v))).trans ?_)
    rw [suspLoop_apply]
    simp only [j, Fin.init_snoc, Fin.snoc_last]
    rfl
  exact Quotient.sound ⟨{
    toFun := f ∘ j
    continuous_toFun := f.continuous.comp hj
    map_zero_left := hj₀
    map_one_left := fun v => (hf _ ⟨_, .inr (hj₁ (1, v))⟩).trans
      (if_neg (by rw [hj₁]; exact one_ne_zero))
    prop' := fun r v hv => by
      obtain rfl | hr := eq_or_ne r 0
      · exact hj₀ v
      · refine ((hf _ ?_).trans (if_neg (by rwa [hj₁]))).trans
          (GenLoop.boundary (suspLoop X γ) v hv).symm
        obtain ⟨i, hi⟩ := hv
        induction i using Fin.lastCases with
        | last => exact ⟨Fin.last _, by simpa [j] using hi⟩
        | cast i => exact ⟨i.castSucc.castSucc, by simpa [j, Fin.init] using hi⟩ }⟩

/-- Homotopic loops have homotopic Hopf maps. -/
theorem hopfMap_homotopicRel
    {f f' : Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt}
    (h : GenLoop.Homotopic f f') : (hopfMap f.1).HomotopicRel (hopfMap f'.1)
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary _} := by
  obtain ⟨F⟩ := h
  let F' : C(I^Fin (m + 2), (suspension.obj X).right) :=
    ⟨fun t => F (t 0, Fin.tail t), by
      refine F.continuous.comp ((continuous_apply 0).prodMk (Continuous.finTail continuous_id))⟩
  let L (r : I) : Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt :=
    ⟨⟨fun t => F (r, t), F.continuous.comp (by fun_prop)⟩, fun t ht =>
      (F.prop' r t ht).trans (GenLoop.boundary f t ht)⟩
  have hF : ∀ r t, F' (Fin.cons r t) = (L r).1 t := fun _ _ => rfl
  have hu : ∀ (r x : I) (t : I^Fin (m + 1)), Function.update (Fin.cons r t : I^Fin (m + 2))
      (Fin.last (m + 1)) x = Fin.cons r (Function.update t (Fin.last m) x) := fun r x t => by
    rw [← Fin.succ_last, Fin.cons_update]
  have hL : ∀ r p, hopfMap F' (p.1, Fin.cons r p.2) = hopfMap (L r).1 p := fun r p => by
    obtain hs | hs := le_or_gt (p.1 : ℝ) (1 / 2)
    · exact (hopfMap_of_le F' hs _).trans (hopfMap_of_le (L r).1 hs p.2).symm
    · rw [hopfMap_of_lt F' hs _ rfl, hu, hu, hF, hF]
      exact (hopfMap_of_lt (L r).1 hs p.2 rfl).symm
  have h₀ : (L 0).1 = f.1 := ContinuousMap.ext fun t => F.map_zero_left t
  have h₁ : (L 1).1 = f'.1 := ContinuousMap.ext fun t => F.map_one_left t
  exact ⟨{
    toFun := fun p => hopfMap F' (p.2.1, Fin.cons p.1 p.2.2)
    continuous_toFun := (hopfMap F').continuous.comp <| Continuous.prodMk (by fun_prop)
      (Continuous.finCons (A := fun _ => I) continuous_fst (by fun_prop))
    map_zero_left := fun p => (hL 0 p).trans (by rw [h₀])
    map_one_left := fun p => (hL 1 p).trans (by rw [h₁])
    prop' := fun r p hp => (hL r p).trans
      ((hopfMap_boundary (L r) hp).trans (hopfMap_boundary f hp).symm) }⟩

/-- The Hopf invariant is a relation of homotopy classes: it may be tested on any loops. -/
theorem isHopfInvariant_mk_iff (f : Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt)
    (g : Ω^ (Fin (m + 1)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt) :
    IsHopfInvariant (⟦f⟧ : HomotopyGroup _ _ _) (⟦g⟧ : HomotopyGroup _ _ _) ↔
      (hopfMap f.1).HomotopicRel ((suspendRight (suspension.obj X) X).comp
        ((ContinuousMap.id I).prodMap g.1)) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary _} := by
  refine ⟨?_, fun h => ⟨f, g, rfl, rfl, h⟩⟩
  rintro ⟨f', g', hf, hg, h⟩
  refine (hopfMap_homotopicRel (Quotient.exact hf.symm)).trans (h.trans ?_)
  obtain ⟨G⟩ := Quotient.exact hg
  refine ⟨{
    toFun := fun p => suspendRight _ _ (p.2.1, G (p.1, p.2.2))
    continuous_toFun := (suspendRight _ _).continuous.comp
      ((by fun_prop : Continuous fun p : I × I × (I^Fin (m + 1)) => p.2.1).prodMk
        (G.continuous.comp (by fun_prop)))
    map_zero_left := fun p => congrArg (fun y => suspendRight _ _ (p.1, y)) (G.map_zero_left p.2)
    map_one_left := fun p => congrArg (fun y => suspendRight _ _ (p.1, y)) (G.map_one_left p.2)
    prop' := fun r p hp => ?_ }⟩
  let L : Ω^ (Fin (m + 1)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt :=
    ⟨⟨fun t => G (r, t), G.continuous.comp (by fun_prop)⟩, fun t ht =>
      (G.prop' r t ht).trans (GenLoop.boundary g' t ht)⟩
  exact (suspendRight_boundary _ L hp).trans (suspendRight_boundary _ g' hp).symm

section Unique

variable {n : ℕ} (D D' : EHPSequence X n)

/-- `H` is determined by `X`. -/
theorem H_unique (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) : D.H (m + 1) = D'.H (m + 1) :=
  MonoidHom.ext fun a => (D.H_eq_iff m hm a _).2 ((D'.H_eq_iff m hm a _).1 rfl)

/-- `P` is determined by `X`. -/
theorem P_unique (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) : D.P m = D'.P m :=
  MonoidHom.ext fun b => (D.P_eq_iff m hm b _).2 ((D'.P_eq_iff m hm b _).1 rfl)

end Unique

section James

/-- The point `[x, a] ∧ [y, b]` of `ΣX ∧ ΣX`. -/
def cell (w : (X.right × I) × X.right × I) :
    (smashProduct (suspension.obj X) (suspension.obj X)).right :=
  SmashProduct.mk (suspension.obj X).pt (suspension.obj X).pt (Quot.mk _ w.1) (Quot.mk _ w.2)

theorem continuous_cell : Continuous (cell (X := X)) :=
  continuous_quot_mk.comp ((continuous_quot_mk.comp continuous_fst).prodMk
    (continuous_quot_mk.comp continuous_snd))

theorem cell_eq {x y : X.right} {a b : I}
    (h : x = X.pt ∨ a = 0 ∨ a = 1 ∨ y = X.pt ∨ b = 0 ∨ b = 1) :
    cell ((x, a), (y, b)) = (smashProduct (suspension.obj X) (suspension.obj X)).pt := by
  obtain h | h | h | h | h | h := h
  · exact Quot.sound ⟨.inl (Quot.sound ⟨.inl h, .inl rfl⟩), .inl rfl⟩
  · exact Quot.sound ⟨.inl (Quot.sound ⟨.inr (.inl h), .inl rfl⟩), .inl rfl⟩
  · exact Quot.sound ⟨.inl (Quot.sound ⟨.inr (.inr h), .inl rfl⟩), .inl rfl⟩
  · exact Quot.sound ⟨.inr (Quot.sound ⟨.inl h, .inl rfl⟩), .inl rfl⟩
  · exact Quot.sound ⟨.inr (Quot.sound ⟨.inr (.inl h), .inl rfl⟩), .inl rfl⟩
  · exact Quot.sound ⟨.inr (Quot.sound ⟨.inr (.inr h), .inl rfl⟩), .inl rfl⟩

variable (p q : C(I^Fin m, X.right))

/-- The map `(s, (u, t)) ↦ [p u, A(s, t)] ∧ [q u, B(s, t)]`. -/
def cellMap (A B : C(I × I, I)) :
    C(I × (I^Fin (m + 1)), (smashProduct (suspension.obj X) (suspension.obj X)).right) where
  toFun w := cell ((p (Fin.init w.2), A (w.1, w.2 (Fin.last m))),
    (q (Fin.init w.2), B (w.1, w.2 (Fin.last m))))
  continuous_toFun := by
    have hi : Continuous fun w : I × (I^Fin (m + 1)) => (Fin.init w.2 : I^Fin m) :=
      Continuous.finInit (A := fun _ => I) continuous_snd
    refine continuous_cell.comp ?_
    fun_prop

/-- The part of the boundary on which a word of two suspended maps is constant. -/
def wordBoundary : Set (I × (I^Fin (m + 1))) :=
  {w | w.1 = 0 ∨ w.1 = 1 ∨ w.2 (Fin.last m) = 0 ∨ w.2 (Fin.last m) = 1 ∨
    p (Fin.init w.2) = X.pt ∧ q (Fin.init w.2) = X.pt}

open Set.Icc in
theorem cellMap_homotopicRel {A A' B B' : C(I × I, I)}
    (h : ∀ s x : I, (s = 0 ∨ s = 1 ∨ x = 0 ∨ x = 1) → ∀ κ,
      convexComb (A (s, x)) (A' (s, x)) κ = 0 ∨ convexComb (A (s, x)) (A' (s, x)) κ = 1 ∨
      convexComb (B (s, x)) (B' (s, x)) κ = 0 ∨ convexComb (B (s, x)) (B' (s, x)) κ = 1) :
    (cellMap p q A B).HomotopicRel (cellMap p q A' B') (wordBoundary p q) := by
  let e (w : I × (I^Fin (m + 1))) : I × I := (w.1, w.2 (Fin.last m))
  have he : Continuous e := by fun_prop
  have hb : ∀ κ, ∀ w ∈ wordBoundary p q,
      cell ((p (Fin.init w.2), convexComb (A (e w)) (A' (e w)) κ),
        (q (Fin.init w.2), convexComb (B (e w)) (B' (e w)) κ)) =
      (smashProduct (suspension.obj X) (suspension.obj X)).pt := fun κ w hw => by
    refine cell_eq ?_
    by_cases hp : p (Fin.init w.2) = X.pt
    · exact .inl hp
    · have := h w.1 (w.2 (Fin.last m)) (by
        obtain h | h | h | h | h := hw
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h)), absurd h.1 hp]) κ
      tauto
  refine ⟨{
    toFun := fun w => cell
      ((p (Fin.init w.2.2), convexComb (A (e w.2)) (A' (e w.2)) w.1),
        (q (Fin.init w.2.2), convexComb (B (e w.2)) (B' (e w.2)) w.1))
    continuous_toFun := by
      have hi : Continuous fun w : I × I × (I^Fin (m + 1)) => (Fin.init w.2.2 : I^Fin m) :=
        Continuous.finInit (A := fun _ => I) (by fun_prop)
      have hc : ∀ {a b : I × I × (I^Fin (m + 1)) → I}, Continuous a → Continuous b →
          Continuous fun w => convexComb (a w) (b w) w.1 := fun ha hb =>
        continuous_convexComb_prod.comp (ha.prodMk (hb.prodMk continuous_fst))
      refine continuous_cell.comp (Continuous.prodMk (Continuous.prodMk (by fun_prop) (hc ?_ ?_))
        (Continuous.prodMk (by fun_prop) (hc ?_ ?_))) <;> fun_prop
    map_zero_left := fun w => by simp only [convexComb_zero]; rfl
    map_one_left := fun w => by simp only [convexComb_one]; rfl
    prop' := fun κ w hw => (hb κ w hw).trans ?_ }⟩
  have := hb 0 w hw
  simp only [convexComb_zero] at this
  exact this.symm

/-- The first half of `I`, stretched to `I`. -/
noncomputable def firstHalf (x : I) : I := Set.projIcc 0 1 zero_le_one (2 * (x : ℝ))

/-- The second half of `I`, stretched to `I`. -/
noncomputable def secondHalf (x : I) : I := Set.projIcc 0 1 zero_le_one (2 * (x : ℝ) - 1)

theorem firstHalf_eq_one {x : I} (h : 1 / 2 ≤ (x : ℝ)) : firstHalf x = 1 :=
  Set.projIcc_of_right_le _ (by linarith)

theorem secondHalf_eq_zero {x : I} (h : (x : ℝ) ≤ 1 / 2) : secondHalf x = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

theorem firstHalf_zero : firstHalf 0 = 0 := Set.projIcc_of_le_left _ (by simp)

theorem secondHalf_one : secondHalf 1 = 1 := Set.projIcc_of_right_le _ (by norm_num)

theorem continuous_firstHalf : Continuous firstHalf := continuous_projIcc.comp (by fun_prop)

theorem continuous_secondHalf : Continuous secondHalf := continuous_projIcc.comp (by fun_prop)

open scoped Classical in
/-- For the word `w = [x, -][y, -]` this is `w(lo) ∧ w(hi)` at `ν = 1`; as `ν` goes to `0` the parts
where both points lie in the same letter are contracted. -/
noncomputable def wordCell (x y : X.right) (ν lo hi : I) :
    (smashProduct (suspension.obj X) (suspension.obj X)).right :=
  if (hi : ℝ) ≤ 1 / 2 then cell ((x, ν * firstHalf lo), (x, σ (ν * σ (firstHalf hi))))
  else if 1 / 2 ≤ (lo : ℝ) then cell ((y, ν * secondHalf lo), (y, σ (ν * σ (secondHalf hi))))
  else cell ((x, firstHalf lo), (y, secondHalf hi))

theorem continuous_wordCell {Y : Type*} [TopologicalSpace Y] {x y : Y → X.right} {ν lo hi : Y → I}
    (hx : Continuous x) (hy : Continuous y) (hν : Continuous ν) (hlo : Continuous lo)
    (hhi : Continuous hi) (h : ∀ w, lo w ≤ hi w) :
    Continuous fun w => wordCell (x w) (y w) (ν w) (lo w) (hi w) := by
  have h₁ := continuous_firstHalf
  have h₂ := continuous_secondHalf
  refine Continuous.if_le (continuous_cell.comp (by fun_prop)) (Continuous.if_le
    (continuous_cell.comp (by fun_prop)) (continuous_cell.comp (by fun_prop)) continuous_const
    (by fun_prop) fun w hw => ?_) (by fun_prop) continuous_const fun w hw => ?_
  · rw [cell_eq (.inr (.inl (by rw [secondHalf_eq_zero hw.ge, mul_zero]))),
      cell_eq (.inr (.inr (.inl (firstHalf_eq_one hw.le))))]
  · rw [cell_eq (.inr (.inr (.inr (.inr (.inr (by rw [firstHalf_eq_one hw.ge]; simp))))))]
    have hlo : (lo w : ℝ) ≤ 1 / 2 := (Subtype.coe_le_coe.2 (h w)).trans hw.le
    split_ifs
    · rw [cell_eq (.inr (.inl (by rw [secondHalf_eq_zero hlo, mul_zero])))]
    · rw [cell_eq (.inr (.inr (.inr (.inr (.inl (secondHalf_eq_zero hw.le))))))]

theorem wordCell_zero (x y : X.right) (lo hi : I) :
    wordCell x y 0 lo hi = cell ((x, firstHalf lo), (y, secondHalf hi)) := by
  unfold wordCell
  split_ifs with h h'
  · rw [cell_eq (.inr (.inl (zero_mul _))),
      cell_eq (.inr (.inr (.inr (.inr (.inl (secondHalf_eq_zero h))))))]
  · rw [cell_eq (.inr (.inl (zero_mul _))), cell_eq (.inr (.inr (.inl (firstHalf_eq_one h'))))]
  · rfl

theorem wordCell_eq {x y : X.right} {ν lo hi : I}
    (h : lo = 0 ∨ hi = 1 ∨ (x = X.pt ∧ y = X.pt) ∨ (ν = 0 ∧ lo = hi)) :
    wordCell x y ν lo hi = (smashProduct (suspension.obj X) (suspension.obj X)).pt := by
  have h0 : secondHalf 0 = 0 := secondHalf_eq_zero (by norm_num)
  have h1 : firstHalf 1 = 1 := firstHalf_eq_one (by norm_num)
  unfold wordCell
  obtain rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · rw [firstHalf_zero, h0, mul_zero]
    split_ifs <;> exact cell_eq (.inr (.inl rfl))
  · rw [h1, secondHalf_one, symm_one, mul_zero, symm_zero]
    split_ifs <;> exact cell_eq (.inr (.inr (.inr (.inr (.inr rfl)))))
  · split_ifs <;> exact cell_eq (.inl rfl)
  · simp only [zero_mul]
    split_ifs with h h'
    exacts [cell_eq (.inr (.inl rfl)), cell_eq (.inr (.inl rfl)),
      absurd (lt_of_not_ge h).le h']


/-- The map `(s, (u, t)) ↦ [p u, t] ∧ [q u, s]`: the suspension of `(u, t) ↦ [p u, t] ∧ q u`. -/
def wordInvariant :
    C(I × (I^Fin (m + 1)), (smashProduct (suspension.obj X) (suspension.obj X)).right) :=
  cellMap p q ⟨Prod.snd, continuous_snd⟩ ⟨Prod.fst, continuous_fst⟩

theorem symm_mul_le (r x : I) : σ r * x ≤ σ (σ r * σ x) := by
  rw [← Subtype.coe_le_coe]
  simp only [Set.Icc.coe_mul, coe_symm_eq]
  nlinarith [r.2.1]

/-- The Hopf map of the word `[p u, -][q u, -]`. -/
theorem hopfMap_eq_wordCell (f : C(I^Fin (m + 1), (suspension.obj X).right))
    (hp : ∀ t, (t (Fin.last m) : ℝ) ≤ 1 / 2 →
      f t = Quot.mk _ (p (Fin.init t), firstHalf (t (Fin.last m))))
    (hq : ∀ t, 1 / 2 ≤ (t (Fin.last m) : ℝ) →
      f t = Quot.mk _ (q (Fin.init t), secondHalf (t (Fin.last m))))
    (s : I) (t : I^Fin (m + 1)) : hopfMap f (s, t) =
      wordCell (p (Fin.init t)) (q (Fin.init t)) (firstHalf s)
        (σ (secondHalf s) * t (Fin.last m)) (σ (σ (secondHalf s) * σ (t (Fin.last m)))) := by
  obtain hs | hs := le_or_gt (s : ℝ) (1 / 2)
  · have hμ : Set.projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ)) = σ (firstHalf s) :=
      (symm_projIcc _).symm
    rw [hopfMap_of_le f hs, hμ, secondHalf_eq_zero hs, symm_zero, one_mul, one_mul, symm_symm]
    unfold wordCell
    split_ifs with h h'
    · rw [hp t h]
      change cell ((_, σ (σ (firstHalf s)) * _), (_, σ (σ (σ (firstHalf s)) * σ _))) = _
      rw [symm_symm]
    · rw [hq t h']
      change cell ((_, σ (σ (firstHalf s)) * _), (_, σ (σ (σ (firstHalf s)) * σ _))) = _
      rw [symm_symm]
    · exact absurd (lt_of_not_ge h).le h'
  · have hi : ∀ r, Fin.init (Function.update t (Fin.last m) r) = Fin.init t := fun r => by simp
    have hle : ((σ (secondHalf s) * t (Fin.last m) : I) : ℝ) ≤
        (σ (σ (secondHalf s) * σ (t (Fin.last m))) : I) := symm_mul_le _ _
    rw [hopfMap_of_lt f hs t rfl, firstHalf_eq_one hs.le]
    change SmashProduct.mk _ _ (f (Function.update t (Fin.last m) (σ (secondHalf s) * _)))
      (f (Function.update t (Fin.last m) (σ (σ (secondHalf s) * _)))) = _
    unfold wordCell
    split_ifs with h h'
    · rw [hp _ (by rw [Function.update_self]; exact hle.trans h),
        hp _ (by rwa [Function.update_self]), hi, hi, Function.update_self, Function.update_self,
        one_mul, one_mul, symm_symm]
      rfl
    · rw [hq _ (by rwa [Function.update_self]),
        hq _ (by rw [Function.update_self]; exact h'.trans hle), hi, hi, Function.update_self,
        Function.update_self, one_mul, one_mul, symm_symm]
      rfl
    · rw [hp _ (by rw [Function.update_self]; exact (lt_of_not_ge h').le),
        hq _ (by rw [Function.update_self]; exact (lt_of_not_ge h).le), hi, hi,
        Function.update_self, Function.update_self]
      rfl

/-- **James's formula.** On the product of two suspended maps `p` and `q` the Hopf map is, up to a
homotopy, the suspension of `(u, t) ↦ [p u, t] ∧ q u`. -/
theorem hopfMap_homotopicRel_wordInvariant (f : C(I^Fin (m + 1), (suspension.obj X).right))
    (hp : ∀ t, (t (Fin.last m) : ℝ) ≤ 1 / 2 →
      f t = Quot.mk _ (p (Fin.init t), firstHalf (t (Fin.last m))))
    (hq : ∀ t, 1 / 2 ≤ (t (Fin.last m) : ℝ) →
      f t = Quot.mk _ (q (Fin.init t), secondHalf (t (Fin.last m)))) :
    (hopfMap f).HomotopicRel (wordInvariant p q) (wordBoundary p q) := by
  have hc₁ := continuous_firstHalf
  have hc₂ := continuous_secondHalf
  let lo : C(I × I, I) := ⟨fun w => σ (secondHalf w.1) * w.2, by fun_prop⟩
  let hi : C(I × I, I) := ⟨fun w => σ (σ (secondHalf w.1) * σ w.2), by fun_prop⟩
  let α : C(I, I) := ⟨firstHalf, hc₁⟩
  let β : C(I, I) := ⟨secondHalf, hc₂⟩
  let snd : C(I × I, I) := ⟨Prod.snd, continuous_snd⟩
  let fst : C(I × I, I) := ⟨Prod.fst, continuous_fst⟩
  have hlo₀ : ∀ x, lo (0, x) = x := fun x => by
    change σ (secondHalf 0) * x = x
    rw [secondHalf_eq_zero (by norm_num), symm_zero, one_mul]
  have hlo : ∀ s, lo (s, 0) = 0 := fun s => mul_zero _
  have hhi₀ : ∀ x, hi (0, x) = x := fun x => by
    change σ (σ (secondHalf 0) * σ x) = x
    rw [secondHalf_eq_zero (by norm_num), symm_zero, one_mul, symm_symm]
  have hhi₁ : ∀ x, hi (1, x) = 1 := fun x => by
    change σ (σ (secondHalf 1) * σ x) = 1
    rw [secondHalf_one, symm_one, zero_mul, symm_zero]
  have hhi : ∀ s, hi (s, 1) = 1 := fun s => by
    change σ (σ (secondHalf s) * σ 1) = 1
    rw [symm_one, mul_zero, symm_zero]
  have hα₀ : α 0 = 0 := firstHalf_zero
  have hα : ∀ x : I, 1 / 2 ≤ (x : ℝ) → α x = 1 := fun x => firstHalf_eq_one
  have hα₁ : α 1 = 1 := hα 1 (by norm_num)
  have hβ : ∀ x : I, (x : ℝ) ≤ 1 / 2 → β x = 0 := fun x => secondHalf_eq_zero
  have hβ₁ : β 1 = 1 := secondHalf_one
  have h₁ : (hopfMap f).HomotopicRel (cellMap p q (α.comp lo) (β.comp hi)) (wordBoundary p q) := by
    have hb : ∀ κ, ∀ w ∈ wordBoundary p q, wordCell (p (Fin.init w.2)) (q (Fin.init w.2))
        (σ κ * firstHalf w.1) (lo (w.1, w.2 (Fin.last m))) (hi (w.1, w.2 (Fin.last m))) =
        (smashProduct (suspension.obj X) (suspension.obj X)).pt := fun κ w hw => by
      obtain ⟨s, t⟩ := w
      refine wordCell_eq ?_
      obtain h | h | h | h | h := hw
      · obtain rfl : s = 0 := h
        exact .inr (.inr (.inr ⟨by rw [firstHalf_zero, mul_zero], by rw [hlo₀, hhi₀]⟩))
      · obtain rfl : s = 1 := h
        exact .inr (.inl (hhi₁ _))
      · exact .inl (by rw [h, hlo])
      · exact .inr (.inl (by rw [h, hhi]))
      · exact .inr (.inr (.inl h))
    refine ⟨{
      toFun := fun w => wordCell (p (Fin.init w.2.2)) (q (Fin.init w.2.2))
        (σ w.1 * firstHalf w.2.1) (lo (w.2.1, w.2.2 (Fin.last m))) (hi (w.2.1, w.2.2 (Fin.last m)))
      continuous_toFun := by
        have hi : Continuous fun w : I × I × (I^Fin (m + 1)) => (Fin.init w.2.2 : I^Fin m) :=
          Continuous.finInit (A := fun _ => I) (by fun_prop)
        refine continuous_wordCell (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) fun w => symm_mul_le _ _
      map_zero_left := fun w => by
        rw [symm_zero, one_mul]
        exact (hopfMap_eq_wordCell p q f hp hq w.1 w.2).symm
      map_one_left := fun w => by
        rw [symm_one, zero_mul, wordCell_zero]
        rfl
      prop' := fun κ w hw => (hb κ w hw).trans ?_ }⟩
    have := hb 0 w hw
    rw [symm_zero, one_mul] at this
    exact this.symm.trans (hopfMap_eq_wordCell p q f hp hq w.1 w.2).symm
  have h₂ : (cellMap p q (α.comp lo) (β.comp hi)).HomotopicRel
      (cellMap p q (α.comp snd) (β.comp hi)) (wordBoundary p q) := by
    refine cellMap_homotopicRel p q fun s x h κ => ?_
    rw [Set.Icc.convexComb_eq]
    change Set.Icc.convexComb (α (lo (s, x))) (α x) κ = 0 ∨
      Set.Icc.convexComb (α (lo (s, x))) (α x) κ = 1 ∨ β (hi (s, x)) = 0 ∨ β (hi (s, x)) = 1
    obtain rfl | rfl | rfl | rfl := h
    · rw [hlo₀, hhi₀, Set.Icc.convexComb_eq]
      obtain h | h := le_total (x : ℝ) (1 / 2)
      exacts [.inr (.inr (.inl (hβ x h))), .inr (.inl (hα x h))]
    · exact .inr (.inr (.inr (by rw [hhi₁, hβ₁])))
    · exact .inl (by rw [hlo, Set.Icc.convexComb_eq, hα₀])
    · exact .inr (.inr (.inr (by rw [hhi, hβ₁])))
  have h₃ : (cellMap p q (α.comp snd) (β.comp hi)).HomotopicRel (cellMap p q (α.comp snd) fst)
      (wordBoundary p q) := by
    refine cellMap_homotopicRel p q fun s x h κ => ?_
    rw [Set.Icc.convexComb_eq]
    change α x = 0 ∨ α x = 1 ∨ Set.Icc.convexComb (β (hi (s, x))) s κ = 0 ∨
      Set.Icc.convexComb (β (hi (s, x))) s κ = 1
    obtain rfl | rfl | rfl | rfl := h
    · obtain h | h := le_total (x : ℝ) (1 / 2)
      exacts [.inr (.inr (.inl (by rw [hhi₀, hβ x h, Set.Icc.convexComb_eq]))),
        .inr (.inl (hα x h))]
    · exact .inr (.inr (.inr (by rw [hhi₁, hβ₁, Set.Icc.convexComb_eq])))
    · exact .inl hα₀
    · exact .inr (.inl hα₁)
  have h₄ : (cellMap p q (α.comp snd) fst).HomotopicRel (cellMap p q snd fst)
      (wordBoundary p q) := by
    refine cellMap_homotopicRel p q fun s x h κ => ?_
    rw [Set.Icc.convexComb_eq (fst (s, x))]
    change Set.Icc.convexComb (α x) x κ = 0 ∨ Set.Icc.convexComb (α x) x κ = 1 ∨ s = 0 ∨ s = 1
    obtain rfl | rfl | rfl | rfl := h
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl (by rw [hα₀, Set.Icc.convexComb_eq])
    · exact .inr (.inl (by rw [hα₁, Set.Icc.convexComb_eq]))
  exact h₁.trans (h₂.trans (h₃.trans h₄))


/-- The product of the suspensions of two loops, along the last coordinate of the cube. -/
noncomputable def wordLoop (p q : Ω^ (Fin m) X.right X.pt) :
    Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt :=
  ⟨⟨fun t => if (t (Fin.last m) : ℝ) ≤ 1 / 2 then
      Quot.mk _ (p (Fin.init t), firstHalf (t (Fin.last m)))
    else Quot.mk _ (q (Fin.init t), secondHalf (t (Fin.last m))), by
      have h₁ := continuous_firstHalf
      have h₂ := continuous_secondHalf
      have hi : Continuous fun t : I^Fin (m + 1) => (Fin.init t : I^Fin m) :=
        Continuous.finInit (A := fun _ => I) continuous_id
      refine Continuous.if_le
        (continuous_quot_mk.comp ((p.1.continuous.comp hi).prodMk (by fun_prop)))
        (continuous_quot_mk.comp ((q.1.continuous.comp hi).prodMk (by fun_prop))) (by fun_prop)
        continuous_const fun t ht => ?_
      exact Quot.sound ⟨.inr (.inr (firstHalf_eq_one ht.ge)),
        .inr (.inl (secondHalf_eq_zero ht.le))⟩⟩,
    fun t ⟨i, hi⟩ => by
      by_cases h : (t (Fin.last m) : ℝ) ≤ 1 / 2
      · refine (if_pos h).trans (Quot.sound ⟨?_, .inl rfl⟩)
        induction i using Fin.lastCases with
        | last =>
          obtain hi | hi := hi
          · exact .inr (.inl (by rw [hi, firstHalf_zero]))
          · norm_num [hi] at h
        | cast j => exact .inl (GenLoop.boundary p _ ⟨j, hi⟩)
      · refine (if_neg h).trans (Quot.sound ⟨?_, .inl rfl⟩)
        induction i using Fin.lastCases with
        | last =>
          obtain hi | hi := hi
          · norm_num [hi] at h
          · exact .inr (.inr (by rw [hi, secondHalf_one]))
        | cast j => exact .inl (GenLoop.boundary q _ ⟨j, hi⟩)⟩

/-- The loop `(u, t) ↦ [p u, t] ∧ q u`. -/
def smashLoop (p q : Ω^ (Fin m) X.right X.pt) :
    Ω^ (Fin (m + 1)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt :=
  ⟨⟨fun t => SmashProduct.mk _ _ (Quot.mk _ (p (Fin.init t), t (Fin.last m))) (q (Fin.init t)), by
      have hi : Continuous fun t : I^Fin (m + 1) => (Fin.init t : I^Fin m) :=
        Continuous.finInit (A := fun _ => I) continuous_id
      exact continuous_quot_mk.comp ((continuous_quot_mk.comp ((p.1.continuous.comp hi).prodMk
        (continuous_apply _))).prodMk (q.1.continuous.comp hi))⟩,
    fun t ⟨i, hi⟩ => Quot.sound ⟨by
      induction i using Fin.lastCases with
      | last => exact .inl (Quot.sound ⟨.inr hi, .inl rfl⟩)
      | cast j => exact .inr (GenLoop.boundary q _ ⟨j, hi⟩), .inl rfl⟩⟩

/-- **James's formula** for the Hopf invariant: a product of the suspensions of `p` and `q` has the
Hopf invariant `(u, t) ↦ [p u, t] ∧ q u`. -/
theorem isHopfInvariant_wordLoop (p q : Ω^ (Fin m) X.right X.pt) :
    IsHopfInvariant (⟦wordLoop p q⟧ : HomotopyGroup _ _ _)
      (⟦smashLoop p q⟧ : HomotopyGroup _ _ _) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  obtain ⟨h⟩ := hopfMap_homotopicRel_wordInvariant p.1 q.1 (wordLoop p q).1 (fun t ht => if_pos ht)
    fun t ht => by
      obtain h | h := ht.eq_or_lt
      · refine (if_pos h.ge).trans (Quot.sound ⟨.inr (.inr (firstHalf_eq_one ht)), .inr (.inl ?_)⟩)
        exact secondHalf_eq_zero h.ge
      · exact if_neg h.not_ge
  exact ⟨{ h with
    prop' := fun r w hw => h.prop' r w (by
      obtain hw | hw | ⟨i, hi⟩ := hw
      · exact .inl hw
      · exact .inr (.inl hw)
      · induction i using Fin.lastCases with
        | last => exact .inr (.inr (hi.imp id .inl))
        | cast j => exact .inr (.inr (.inr (.inr ⟨GenLoop.boundary p _ ⟨j, hi⟩,
            GenLoop.boundary q _ ⟨j, hi⟩⟩)))) }⟩

/-- The map `ΣS⁰ → ℝ/ℤ`, `[true, t] ↦ t`. -/
noncomputable def sphereZeroCircle : C((suspension.obj sphereZero).right, AddCircle (1 : ℝ)) :=
  ⟨Quot.lift (fun p : sphereZero.right × I =>
      if (show Bool from p.1) = true then ((p.2 : ℝ) : AddCircle (1 : ℝ)) else 0)
    (fun p p' h => by
      have key : ∀ r : sphereZero.right × I, SuspensionCollapsed sphereZero.pt r →
          (if (show Bool from r.1) = true then ((r.2 : ℝ) : AddCircle (1 : ℝ)) else 0) = 0 := by
        rintro ⟨x, t⟩ (h | h | h)
        · exact if_neg (by rw [show (x : Bool) = false from h]; exact Bool.false_ne_true)
        · split_ifs
          · rw [show t = 0 from h]
            exact AddCircle.coe_zero _
          · rfl
        · split_ifs
          · rw [show t = 1 from h]
            exact AddCircle.coe_period 1
          · rfl
      exact (key p h.1).trans (key p' h.2).symm), by
    refine continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun b => ?_)
    cases b
    · exact continuous_const
    · exact (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

/-- **A nontrivial Hopf invariant**: on `ΣS⁰ = S¹` the loop that runs around twice has the Hopf
invariant `t ↦ [true, t] ∧ true`, which is not null-homotopic. -/
theorem exists_isHopfInvariant_ne_one : ∃ a b, IsHopfInvariant (X := sphereZero) (m := 0) a b ∧
    b ≠ 1 := by
  let p : Ω^ (Fin 0) sphereZero.right sphereZero.pt := ⟨.const _ true, fun _ ⟨i, _⟩ => i.elim0⟩
  refine ⟨_, _, isHopfInvariant_wordLoop p p, fun h => ?_⟩
  obtain ⟨H⟩ := Quotient.exact h
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  let c : C(I, ℝ) := ⟨fun t => t, by fun_prop⟩
  let k : C(I, AddCircle (1 : ℝ)) := ⟨fun t => (c t : ℝ), cov.continuous.comp c.continuous⟩
  have hk : k.HomotopicRel (.const I 0) {0, 1} := ⟨{
    toFun := fun w => sphereZeroCircle (smashRetr (H (w.1, fun _ => w.2)))
    continuous_toFun := sphereZeroCircle.continuous.comp
      (smashRetr.continuous.comp (H.continuous.comp (by fun_prop)))
    map_zero_left := fun t => congrArg (fun y => sphereZeroCircle (smashRetr y)) (H.map_zero_left _)
    map_one_left := fun t => congrArg (fun y => sphereZeroCircle (smashRetr y)) (H.map_one_left _)
    prop' := fun r t ht =>
      congrArg (fun y => sphereZeroCircle (smashRetr y)) (H.prop' r (fun _ => t) ⟨0, ht⟩) }⟩
  have h₀ : k 0 = (0 : ℝ) := rfl
  have h₁ : ContinuousMap.const I (0 : AddCircle (1 : ℝ)) 0 = (0 : ℝ) := rfl
  have hc : c = cov.liftPath k 0 h₀ := (cov.eq_liftPath_iff' _).2 ⟨rfl, rfl⟩
  have h0 : .const I 0 = cov.liftPath _ 0 h₁ := (cov.eq_liftPath_iff' _).2 ⟨rfl, rfl⟩
  have h := cov.liftPath_apply_one_eq_of_homotopicRel hk 0 h₀ h₁
  rw [← hc, ← h0] at h
  exact one_ne_zero h

end James

end Hopf

end PointedTopCat.EHPSequence.Sanity

namespace PointedTopCat.HopfInvariantData.Sanity

variable {r : ℕ} (D : PointedTopCat.HopfInvariantData r)

/-- The Hopf invariant vanishes exactly on suspensions, for every `n = r + 1 ≥ 1`, `n = 1`
included, where the metastable range gives nothing (exactness `range_E_hopf`).
Catalogue: ht-def-hopf-invariant. -/
theorem hopfInvariant_eq_zero_iff (a : HomotopyGroup (Fin (2 * r + 1 + 2))
    (suspension.obj (cubeSphere (r + 1))).right (suspension.obj (cubeSphere (r + 1))).pt) :
    D.hopfInvariant a = 0 ↔ a ∈ (D.E (2 * r + 1)).range := by
  rw [D.range_E_hopf, MonoidHom.mem_ker, PointedTopCat.HopfInvariantData.hopfInvariant,
    toAdd_eq_zero, MulEquiv.map_eq_one_iff]

/-- The Hopf invariant is determined by the degree, for every `n`, its sign included. -/
theorem hopfInvariant_unique {D D' : PointedTopCat.HopfInvariantData r} (h : D.deg = D'.deg) :
    D.hopfInvariant = D'.hopfInvariant := by
  funext a
  unfold PointedTopCat.HopfInvariantData.hopfInvariant
  rw [h, (D.H_hopf_eq_iff a _).2 ((D'.H_hopf_eq_iff a _).1 rfl)]

/-- If `E` is zero into the Hopf degree (as `π₂(S¹) = 0` makes it at `n = 1`), the Hopf invariant
is injective (exactness `range_E_hopf`). Catalogue: ht-def-hopf-invariant. -/
theorem hopfInvariant_injective (hE : D.E (2 * r + 1) = 1) : Function.Injective D.hopfInvariant :=
  fun _ _ h => (MonoidHom.ker_eq_bot_iff _).1
    (by rw [← D.range_E_hopf, hE, MonoidHom.range_one])
    (D.deg.injective (Multiplicative.toAdd.injective h))

/-- Normalisation: if `P` vanishes on `π_{2n+1}(ΣSⁿ ∧ Sⁿ)` (as at
`n = 1`, where `E : π₁(S¹) → π₂(S²)` is injective), some class is sent by `H` to the fundamental
class of `ΣSⁿ ∧ Sⁿ`, and it has Hopf invariant `1`, not `-1` (exactness `range_H_hopf` and
`deg_fundamental`). Catalogue: ht-def-hopf-invariant. -/
theorem exists_hopfInvariant_eq_one (hP : D.P (2 * r) = 1)
    (ι : Ω^ (Fin (2 * r + 1 + 2)) (smashProduct (suspension.obj (cubeSphere (r + 1)))
      (cubeSphere (r + 1))).right (smashProduct (suspension.obj (cubeSphere (r + 1)))
      (cubeSphere (r + 1))).pt)
    (hι : ∀ t, ι t = SmashProduct.mk (suspension.obj (cubeSphere (r + 1))).pt
      (cubeSphere (r + 1)).pt (Quot.mk _ (Cube.BoundaryQuot.mk fun i => t ⟨i, by
        have := i.2; omega⟩, t ⟨r + 1, by omega⟩))
      (Cube.BoundaryQuot.mk fun j => t ⟨r + 2 + j, by have := j.2; omega⟩)) :
    ∃ a, D.H (2 * r + 1) a = ⟦ι⟧ ∧ D.hopfInvariant a = 1 := by
  have htop : (D.H (2 * r + 1)).range = ⊤ := by rw [D.range_H_hopf, hP, MonoidHom.ker_one]
  obtain ⟨a, ha⟩ := MonoidHom.range_eq_top.1 htop ⟦ι⟧
  refine ⟨a, ha, ?_⟩
  unfold PointedTopCat.HopfInvariantData.hopfInvariant
  rw [ha, D.deg_fundamental ι hι]
  rfl

/-- For `n = 1` (`r = 0`), the Hopf map's case, outside the metastable range: when `E` is zero
on `π₂(S¹)` and `P` is zero on `π₃(ΣS¹ ∧ S¹)`, the Hopf invariant `π₃(S²) → ℤ` is a bijection
(both exactness laws). Catalogue: ht-def-hopf-invariant. -/
theorem hopfInvariant_bijective_zero (D : PointedTopCat.HopfInvariantData 0) (hE : D.E 1 = 1)
    (hP : D.P 0 = 1) : Function.Bijective D.hopfInvariant := by
  refine ⟨hopfInvariant_injective D hE, fun z => ?_⟩
  have hm : D.deg.symm (Multiplicative.ofAdd z) ∈ (D.H 1).range := by
    rw [D.range_H_hopf, hP, MonoidHom.ker_one]
    exact Subgroup.mem_top _
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, ?_⟩
  unfold PointedTopCat.HopfInvariantData.hopfInvariant
  rw [ha, MulEquiv.apply_symm_apply]
  rfl

end PointedTopCat.HopfInvariantData.Sanity

