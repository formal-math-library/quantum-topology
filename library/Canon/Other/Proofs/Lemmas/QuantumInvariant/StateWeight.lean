import Canon.Other.Proofs.Lemmas.QuantumInvariant.ModuleEvaluation

/-!
# The number of a state of beads in a module

A vector and a functional for every name and colour, and a colour for every name, give a state of
beads a number: each arc applies the functional at its end to the product of its beads acting on
the vector at its start, in the colour of its start. Putting beads, starting an arc, joining two
arcs and closing one to a circle change this number as the elementary tangles change the pure
tensor of the names, turned upside down; a circle gives the trace of its product.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open FinDimModule BeadState

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {κ : Type*}
  {F : κ → FinDimModule k H} {col : ℕ → κ}

/-- The points of a line at which arcs start. -/
def starts (L : NamedLine) : Finset ℕ :=
  ((L.filter fun p => !p.2).map Prod.fst).toFinset

/-- Arcs start at the points that point down. -/
theorem mem_starts {L : NamedLine} {z : ℕ} : z ∈ starts L ↔ (z, false) ∈ L := by
  simp [starts]

/-- The starts do not depend on the order of the line. -/
theorem starts_perm {L L' : NamedLine} (h : L.Perm L') : starts L = starts L' :=
  Finset.ext fun z => by simp only [mem_starts, h.mem_iff]

/-- The number of a state: on each arc the functional at its end is applied to the product of the
beads acting on the vector at its start. -/
def BeadState.weight (L : NamedLine) (col : ℕ → κ) (P : ℕ → ∀ c, F c × Module.Dual k (F c))
    (st : BeadState k H) : k :=
  st.scalar * ∏ z ∈ starts L,
    (P (st.partner z) (col z)).2 ((F (col z)).action (st.word z) (P z (col z)).1)

variable {L : NamedLine} {st : BeadState k H}

/-- Only the colours of the starts matter. -/
theorem weight_congr_colour {col' : ℕ → κ} (h : ∀ z ∈ starts L, col z = col' z)
    {P : ℕ → ∀ c, F c × Module.Dual k (F c)} : st.weight L col P = st.weight L col' P :=
  congrArg (st.scalar * ·) (Finset.prod_congr rfl fun z hz =>
    congrArg (fun d => (P (st.partner z) d).2 ((F d).action (st.word z) (P z d).1)) (h z hz))

/-- A bead acts on the point where it is put, by the antipode if that point points up. -/
theorem weight_bead (hw : IsWellFormed L st) {p : ℕ × Bool} (hp : p ∈ L) (h : H)
    (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    (st.bead p (leg (k := k) p.2 h)).weight L col P =
      st.weight L col (update P p.1 fun c => pairAct h (P p.1 c)) := by
  refine congrArg (st.scalar * ·) (Finset.prod_congr rfl fun z hz => ?_)
  have hz' := mem_starts.1 hz
  show (P (st.partner z) (col z)).2 ((F (col z)).action (update st.word (st.start p) _ z)
    (P z (col z)).1) = _
  rcases p with ⟨x, _ | _⟩
  · have hne : st.partner z ≠ x := fun e => by
      simpa using congrArg Prod.snd (hw.eq_of_fst (hw.mem _ hz') hp e)
    by_cases e : z = x
    · subst e
      simp [start, hne, pairAct]
    · simp [start, e, hne]
  · have hne : z ≠ x := fun e => by
      simpa using congrArg Prod.snd (hw.eq_of_fst hz' hp e)
    by_cases e : st.partner z = x
    · subst e
      have := hw.partner_partner _ hz'
      simp only at this
      simp [start, this, hne, pairAct]
    · have e' : z ≠ st.partner x := fun e' => e (e' ▸ hw.partner_partner _ hp)
      simp [start, e, e', hne]

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- A crossing of the points `x` and `y` acts as the crossing whose left strand has the name of
`y`. -/
theorem weight_crossState (hw : IsWellFormed L st) {x y : ℕ × Bool} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : x.1 ≠ y.1) (o : Bool) (e : H × H) (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    (crossState o x y e st).weight L col P = st.weight L col (crossPairs o y.1 x.1 e P) := by
  cases o <;> simp only [crossState, crossPairs, Bool.false_eq_true, if_false, if_true]
  · rw [weight_bead (hw.bead _ _) hx, weight_bead hw hy, update_of_ne hxy.symm,
      update_comm hxy]
  · rw [weight_bead (hw.bead _ _) hy, weight_bead hw hx, update_of_ne hxy]

/-- A new arc multiplies the number by its own factor. -/
theorem weight_cup {x y : ℕ} (hx : x ∉ L.map Prod.fst) (hy : y ∉ L.map Prod.fst) (c : H)
    (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    (st.cup x y c).weight ((x, true) :: (y, false) :: L) col P =
      (P x (col y)).2 ((F (col y)).action c (P y (col y)).1) * st.weight L col P := by
  have hs : starts ((x, true) :: (y, false) :: L) = insert y (starts L) :=
    Finset.ext fun z => by simp [mem_starts]
  have hyn : y ∉ starts L := fun h => hy (fst_mem (mem_starts.1 h))
  unfold BeadState.weight
  rw [hs, Finset.prod_insert hyn, show (st.cup x y c).scalar = st.scalar from rfl,
    mul_left_comm]
  refine congrArg₂ (· * ·) (by simp [BeadState.cup])
    (congrArg _ (Finset.prod_congr rfl fun z hz => ?_))
  have h₁ : z ≠ y := fun e => hyn (e ▸ hz)
  have h₂ : z ≠ x := fun e => hx (e ▸ fst_mem (mem_starts.1 hz))
  simp [BeadState.cup, h₁, h₂]

/-- A minimum multiplies the number by the factor of its new arc. -/
theorem weight_cupState {A B : NamedLine} {p q : ℕ}
    (hp : p ∉ (A ++ B).map Prod.fst) (hq : q ∉ (A ++ B).map Prod.fst) (up : Bool)
    {c : κ} (hc : col (if up then q else p) = c) (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    (cupState hv up p q st).weight (A ++ (p, up) :: (q, !up) :: B) col P =
      (P (if up then p else q) c).2 ((F c).action (cupValue hv up)
        (P (if up then q else p) c).1) * st.weight (A ++ B) col P := by
  subst hc
  have hs : starts (A ++ (p, up) :: (q, !up) :: B) = starts ((p, up) :: (q, !up) :: (A ++ B)) :=
    starts_perm (List.perm_middle.trans (List.perm_middle.cons _))
  cases up
  · refine Eq.trans ?_ (weight_cup hq hp (cupValue hv false) P)
    unfold BeadState.weight
    rw [hs, Bool.not_false, starts_perm (List.Perm.swap (q, true) (p, false) (A ++ B))]
    rfl
  · refine Eq.trans ?_ (weight_cup hp hq (cupValue hv true) P)
    unfold BeadState.weight
    rw [hs]
    rfl

/-- Joining two arcs through a bead sums over a basis put at the joined points. -/
theorem weight_join [DecidableEq κ] {κc : κ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F κc)) (μ : H →ₗ[k] k)
    {L₀ : NamedLine} {x y : ℕ} (hw : IsWellFormed ((x, true) :: (y, false) :: L₀) st)
    (hπ : st.partner x ≠ y) (hy : col y = κc) (hx : col (st.partner x) = κc) (c : H)
    (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    ∑ i, st.weight ((x, true) :: (y, false) :: L₀) col
        (update (update P x (update (P x) κc ((F κc).action c (b i), b.coord i))) y
          (update (P y) κc ((F κc).action c (b i), b.coord i))) =
      (st.join μ x y c).weight L₀ col P := by
  subst hy
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons, List.mem_cons] at hn
  obtain ⟨hxy, hxL⟩ := not_or.1 hn.1
  have hne : ∀ p ∈ L₀, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hxL (e ▸ fst_mem (b := p.2) hp), fun e => hn.2.1 (e ▸ fst_mem (b := p.2) hp)⟩
  have hxx : st.partner (st.partner x) = x := hw.partner_partner (x, true) (by simp)
  have hyy : st.partner (st.partner y) = y := hw.partner_partner (y, false) (by simp)
  have hyx : st.partner y ≠ x := fun e => hπ (by rw [← e, hyy])
  have ha : (st.partner x, false) ∈ L₀ := by simpa [hπ] using hw.mem (x, true) (by simp)
  have hb : (st.partner y, true) ∈ L₀ := by simpa [hyx] using hw.mem (y, false) (by simp)
  set a := st.partner x with ha'
  have hs : starts ((x, true) :: (y, false) :: L₀) = insert y (starts L₀) :=
    Finset.ext fun z => by simp [mem_starts]
  have hyn : y ∉ starts L₀ := fun h => hn.2.1 (fst_mem (mem_starts.1 h))
  have hrest : ∀ z ∈ (starts L₀).erase a,
      z ≠ x ∧ z ≠ y ∧ st.partner z ≠ x ∧ st.partner z ≠ y ∧ z ≠ st.partner y := fun z hz => by
    obtain ⟨hza, hz⟩ := Finset.mem_erase.1 hz
    have hz' := mem_starts.1 hz
    have hzm : (z, false) ∈ (x, true) :: (y, false) :: L₀ := by simp [hz']
    have hzz := hw.partner_partner _ hzm
    refine ⟨(hne _ hz').1, (hne _ hz').2, fun e => hza (hzz.symm.trans (congrArg st.partner e)),
        fun e => ?_,
      fun e => ?_⟩
    · exact Bool.noConfusion (congrArg Prod.snd
        (hw.eq_of_fst (hw.mem _ hzm) (q := (y, false)) (by simp) e))
    · exact Bool.noConfusion (congrArg Prod.snd
        (hw.eq_of_fst hzm (q := (st.partner y, true)) (by simp [hb]) e))
  set C : k := ∏ z ∈ (starts L₀).erase a,
    (P (st.partner z) (col z)).2 ((F (col z)).action (st.word z) (P z (col z)).1) with hC
  have key : ∀ i, st.weight ((x, true) :: (y, false) :: L₀) col
      (update (update P x (update (P x) (col y) ((F (col y)).action c (b i), b.coord i))) y
        (update (P y) (col y) ((F (col y)).action c (b i), b.coord i))) =
      st.scalar * C * ((P (st.partner y) (col y)).2 ((F (col y)).action (st.word y * c) (b i)) *
        b.coord i ((F (col y)).action (st.word a) (P a (col y)).1)) := fun i => by
    unfold BeadState.weight
    rw [hs, Finset.prod_insert hyn, ← Finset.mul_prod_erase _ _ (mem_starts.2 ha)]
    rw [Finset.prod_congr rfl fun z hz => ?_, ← hC]
    · rw [congrArg (fun d => (update (update P x _) y _ (st.partner a) d).2
          ((F d).action (st.word a)
        (update (update P x _) y _ a d).1)) hx]
      simp [hxy, hxx, (hne _ ha).1, (hne _ ha).2, (hne _ hb).1, (hne _ hb).2,
        Module.End.mul_apply, map_mul]
      ring
    · obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hrest z hz
      simp [h₁, h₂, h₃, h₄]
  simp only [key, ← Finset.mul_sum]
  unfold BeadState.weight BeadState.join
  rw [if_neg hπ, ← Finset.mul_prod_erase _ _ (mem_starts.2 ha),
    Finset.prod_congr rfl fun z hz => ?_, ← hC]
  · have hab : a ≠ st.partner y := fun e => hxy (by rw [← hxx, e, hyy])
    simp only [← ha', update_self, update_of_ne hab]
    rw [mul_assoc, mul_comm C]
    refine congrArg (fun w => st.scalar * (w * C)) ?_
    rw [congrArg (fun d => (P (st.partner y) d).2
      ((F d).action (st.word y * c * st.word a) (P a d).1)) hx]
    conv_rhs =>
      rw [map_mul, Module.End.mul_apply, ← b.sum_repr ((F (col y)).action (st.word a)
          (P a (col y)).1)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, map_mul,
      Module.End.mul_apply, mul_comm]
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hrest z hz
    simp [← ha', h₅, Finset.ne_of_mem_erase hz]

/-- A maximum sums over a basis put at its two points. -/
theorem weight_capState [DecidableEq κ] {κc : κ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F κc)) (μ : H →ₗ[k] k)
    {A B : NamedLine} {x y : ℕ × Bool} (hw : IsWellFormed (A ++ x :: y :: B) st)
    (hxy : y.2 = !x.2) (hπ : st.partner x.1 ≠ y.1) (hx : col x.1 = κc) (hy : col y.1 = κc)
    (hx' : col (st.partner x.1) = κc) (hy' : col (st.partner y.1) = κc)
    (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    ∑ i, st.weight (A ++ x :: y :: B) col
        (update (update P x.1 (update (P x.1) κc ((F κc).action (capValue hv x.2) (b i),
            b.coord i)))
          y.1 (update (P y.1) κc ((F κc).action (capValue hv x.2) (b i), b.coord i))) =
      (capState hv μ x y st).weight (A ++ B) col P := by
  have e : (A ++ x :: y :: B).Perm (x :: y :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hw' := hw.of_perm e
  have hne : x.1 ≠ y.1 := fun h => by
    have := hw'.nodup
    simp [h] at this
  rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp at hxy
  · have hw'' := hw'.of_perm (List.Perm.swap _ _ _)
    refine Eq.trans ?_ (weight_join b μ hw''
      (fun h => hπ (h ▸ hw''.partner_partner (y, true) (by simp))) hx hy' (capValue hv false) P)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [update_comm hne]
    unfold BeadState.weight
    rw [starts_perm (e.trans (List.Perm.swap _ _ _))]
  · refine Eq.trans ?_ (weight_join b μ hw' hπ hy hx' (capValue hv true) P)
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold BeadState.weight
    rw [starts_perm e]

/-- A maximum on the two ends of one arc multiplies the number of the arcs left by the trace of
the product on the circle. -/
theorem weight_circle [DecidableEq κ] {κc : κ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F κc)) {L₀ : NamedLine} {x y : ℕ}
    (hw : IsWellFormed ((x, true) :: (y, false) :: L₀) st) (hπ : st.partner x = y)
    (hy : col y = κc) (c : H) (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    ∑ i, st.weight ((x, true) :: (y, false) :: L₀) col
        (update (update P x (update (P x) κc ((F κc).action c (b i), b.coord i))) y
          (update (P y) κc ((F κc).action c (b i), b.coord i))) =
      LinearMap.trace k (F κc) ((F κc).action (st.word y * c)) * st.weight L₀ col P := by
  classical
  subst hy
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons, List.mem_cons] at hn
  obtain ⟨hxy, hxL⟩ := not_or.1 hn.1
  have hyx : st.partner y = x := hπ ▸ hw.partner_partner (x, true) (by simp)
  have hs : starts ((x, true) :: (y, false) :: L₀) = insert y (starts L₀) :=
    Finset.ext fun z => by simp [mem_starts]
  have hyn : y ∉ starts L₀ := fun h => hn.2.1 (fst_mem (mem_starts.1 h))
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold BeadState.weight
  rw [hs, Finset.prod_insert hyn, mul_left_comm]
  refine congrArg₂ (· * ·) ?_ (congrArg (st.scalar * ·) (Finset.prod_congr rfl fun z hz => ?_))
  · rw [Matrix.diag, LinearMap.toMatrix_apply, map_mul, Module.End.mul_apply]
    simp [hyx, hxy]
  · have hz' := mem_starts.1 hz
    have h₁ : z ≠ x := fun e => hxL (e ▸ fst_mem hz')
    have h₂ : z ≠ y := fun e => hyn (e ▸ hz)
    have hzm : (z, false) ∈ (x, true) :: (y, false) :: L₀ := by simp [hz']
    have hzz := hw.partner_partner _ hzm
    have h₃ : st.partner z ≠ x := fun e => h₂ (hzz.symm.trans ((congrArg st.partner e).trans hπ))
    have h₄ : st.partner z ≠ y := fun e => h₁ (hzz.symm.trans ((congrArg st.partner e).trans hyx))
    simp [h₁, h₂, h₃, h₄]

/-- A maximum that closes an arc, in either direction, gives the trace of the circle. -/
theorem weight_capState_circle [DecidableEq κ] {κc : κ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F κc)) {A B : NamedLine} {x y : ℕ × Bool}
    (hw : IsWellFormed (A ++ x :: y :: B) st) (hxy : y.2 = !x.2) (hπ : st.partner x.1 = y.1)
    (hx : col x.1 = κc) (hy : col y.1 = κc) (P : ℕ → ∀ c, F c × Module.Dual k (F c)) :
    ∑ i, st.weight (A ++ x :: y :: B) col
        (update (update P x.1 (update (P x.1) κc ((F κc).action (capValue hv x.2) (b i),
            b.coord i)))
          y.1 (update (P y.1) κc ((F κc).action (capValue hv x.2) (b i), b.coord i))) =
      LinearMap.trace k (F κc)
          ((F κc).action (st.word (if x.2 then y.1 else x.1) * capValue hv x.2)) *
        st.weight (A ++ B) col P := by
  have e : (A ++ x :: y :: B).Perm (x :: y :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hw' := hw.of_perm e
  have hne : x.1 ≠ y.1 := fun h => by
    have := hw'.nodup
    simp [h] at this
  rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp at hxy
  · have hw'' := hw'.of_perm (List.Perm.swap _ _ _)
    have hyx : st.partner y = x := by
      simpa [show st.partner x = y from hπ] using hw'.partner_partner (x, false) (by simp)
    refine Eq.trans ?_ (weight_circle b hw'' hyx hx (capValue hv false) P)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [update_comm hne]
    unfold BeadState.weight
    rw [starts_perm (e.trans (List.Perm.swap _ _ _))]
  · refine Eq.trans ?_ (weight_circle b hw' hπ hy (capValue hv true) P)
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold BeadState.weight
    rw [starts_perm e]

end Canon.BeadCalculus

end
