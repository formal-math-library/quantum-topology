/-
The contraction of a diagram of genus one which is a block.
-/
import Canon.Trisection.Proofs.Move.Stabilising
import Canon.Trisection.Proofs.Move.SumBlock

/-!
# The value of one block

A diagram of genus one whose three curves form a block of colour `b` has a value depending only
on `b`.  The product of the three values is the contraction of the stabilising datum.

## Main definitions and results

* `HandleCalculus.blockMarking`, `HandleCalculus.blockFactor`.
* `HandleCalculus.prod_blockFactor`, `HandleCalculus.contraction_eq_blockFactor`.
-/

open Set Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

universe u

/-- The position of the second crossing on the middle curve of a block, the first being at `0`. -/
def blockLate (b : Fin 3) : ℝ :=
  if b = 0 then 1 / 2 else -(1 / 2)

/-- The positions are in the order of the stabilising datum. -/
theorem blockLate_order (b : Fin 3) :
    if b = 0 then (0 : ℝ) < blockLate b else blockLate b < 0 := by
  unfold blockLate
  split_ifs <;> norm_num

/-- The marking of one block of colour `b`. -/
def blockMarking (b : Fin 3) : Marking (id : Fin 3 → Fin 3) Bool where
  miss x := cond x (b + 1) (b + 2)
  curve _ d := d
  time x d := if d = b then cond x (blockLate b) 0 else 0
  sign x := cond x (-1) 1
  col_curve _ _ _ := rfl
  time_inj := by
    have hne : blockLate b ≠ 0 := by unfold blockLate; split_ifs <;> norm_num
    have hd : ∀ b d : Fin 3, d ≠ b + 2 → d ≠ b + 1 → d = b := by decide
    intro i i' d hx hy _ ht
    cases i <;> cases i'
    · rfl
    · simp only [if_pos (hd b d hx hy), cond_false, cond_true] at ht
      exact absurd ht hne.symm
    · simp only [if_pos (hd b d hy hx), cond_false, cond_true] at ht
      exact absurd ht hne
    · rfl

/-- A crossing of a block lies on the two curves of the colours that it does not miss. -/
theorem on_blockMarking {b : Fin 3} {x : Bool} {i : Fin 3} :
    (blockMarking b).On x i ↔ i ≠ cond x (b + 1) (b + 2) := by
  simp [Marking.On, blockMarking]

/-- Positions in a block. -/
theorem pos_blockMarking {b : Fin 3} {x : Bool} {i : Fin 3} :
    (blockMarking b).pos x i = if i = b then cond x (blockLate b) 0 else 0 :=
  rfl

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The numbers of the three blocks: in the block `b` the curve of the colour `b` crosses the two
others. -/
def blockFactor (b : Fin 3) : k :=
  (blockMarking b).value P Q R ΛA ΛB ΛC

/-- The product of the numbers of the blocks is the contraction of the stabilising datum. -/
theorem prod_blockFactor :
    ∏ b, blockFactor P Q R ΛA ΛB ΛC b =
      Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC := by
  rw [Fin.prod_univ_three, ← value_stabilisingMarking (t := fun _ => 0) (t' := blockLate)
    (h := blockLate_order) P Q R ΛA ΛB ΛC]
  simp only [blockFactor, ← Marking.value_sum]
  let σ : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 ≃ Σ _ : Fin 3, Fin 3 :=
    { toFun := Sum.elim (Sum.elim (fun d => ⟨d, 0⟩) fun d => ⟨d, 1⟩) fun d => ⟨d, 2⟩
      invFun := fun p => ![.inl (.inl p.1), .inl (.inr p.1), .inr p.1] p.2
      left_inv := by rintro ((d | d) | d) <;> rfl
      right_inv := by rintro ⟨d, b⟩; fin_cases b <;> rfl }
  let e : (Bool ⊕ Bool) ⊕ Bool ≃ Fin 3 × Bool :=
    { toFun := Sum.elim (Sum.elim (fun i => (0, i)) fun i => (1, i)) fun i => (2, i)
      invFun := fun p => ![.inl (.inl p.2), .inl (.inr p.2), .inr p.2] p.1
      left_inv := by rintro ((i | i) | i) <;> rfl
      right_inv := by rintro ⟨b, i⟩; fin_cases b <;> rfl }
  refine (Marking.value_eq_of_equiv P Q R ΛA ΛB ΛC σ ?_ e ?_ ?_ ?_ ?_).symm
  · rintro ((d | d) | d) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) c _ <;> rfl
  · rintro ((d | d) | d) ((i | i) | i) ((i' | i') | i') hx hy hlt <;>
      first
        | (simp [Marking.on_sum_inl, Marking.on_sum_inr] at hx; done)
        | (simp [Marking.on_sum_inl, Marking.on_sum_inr] at hy; done)
        | exact hlt

variable {P Q R ΛA ΛB ΛC}

/-- **A diagram which is one block has its number.** -/
theorem contraction_eq_blockFactor (hb : IsBracketInput P Q R ΛA ΛB ΛC) {b : Fin 3}
    {T : Trisection.Diagram} (hg : T.genus = 1) {Ann : Circle × ℝ → T.surface.carrier}
    (hA : IsBlock b T.system Ann) {D : Trisection.Code T.genus} (hD : Trisection.IsCode T D) :
    D.stateSum P Q R ΛA ΛB ΛC = blockFactor P Q R ΛA ΛB ΛC b := by
  have : Subsingleton (Fin T.genus) := hg ▸ inferInstance
  let i₀ : Fin T.genus := ⟨0, by omega⟩
  have hsys : ∀ c, T.system c = range (T.curve c i₀) := fun c => by
    refine subset_antisymm (iUnion_subset fun i => ?_)
      (subset_iUnion (fun i => range (T.curve c i)) i₀)
    rw [Subsingleton.elim i i₀]
  set m := diagramCurve T ⟨b, i₀⟩
  obtain ⟨p, q, t, t', hp, hq, htt, hp0, hq0, ht, ht', hs, hs'⟩ :=
    exists_blockCurves T.surface.orientation.toOther hA.smooth hA.injOn m
      (by rw [range_diagramCurve]; exact hsys b ▸ hA.cross)
  rw [hA.low, hsys, ← range_diagramCurve T ⟨b + 1, i₀⟩] at hp
  rw [hA.high, hsys, ← range_diagramCurve T ⟨b + 2, i₀⟩] at hq
  have hne : t ≠ t' := fun e' => by
    have := hA.injOn ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
      ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ (ht.symm.trans (e' ▸ ht'))
    exact zero_ne_one (congrArg Prod.snd this)
  -- the second crossing in the period on the side that the datum takes
  obtain ⟨t'', ht'', hvel, hord, hwin⟩ : ∃ t'', m t'' = Ann (1, 1) ∧
      m.velocity t'' = m.velocity t' ∧ (if b = 0 then t < t'' else t'' < t) ∧
        |t - t''| < 1 := by
    have hvel : ∀ (n : ℤ), m.velocity (t' + n) = m.velocity t' := fun n => by
      have h := velocity_of_comp (c := m) (c' := m) (differentiable_id.add_const (n : ℝ))
        (fun u => by simpa using (m.periodic.int_mul n) u) t'
      simp only [deriv_add_const', id_eq, deriv_id'', one_smul] at h
      exact h.symm
    have hm : ∀ (n : ℤ), m (t' + n) = Ann (1, 1) := fun n => by
      simpa using ((m.periodic.int_mul n) t').trans ht'
    rw [abs_lt] at htt
    rcases hne.lt_or_gt with hlt | hgt <;> by_cases hb0 : b = 0
    · exact ⟨t', ht', rfl, by simp [hb0, hlt], by rw [abs_lt]; exact htt⟩
    · exact ⟨t' + (-1 : ℤ), hm _, hvel _, by simp [hb0]; linarith,
        by rw [abs_lt]; push_cast; constructor <;> linarith⟩
    · exact ⟨t' + (1 : ℤ), hm _, hvel _, by simp [hb0]; linarith,
        by rw [abs_lt]; push_cast; constructor <;> linarith⟩
    · exact ⟨t', ht', rfl, by simp [hb0, hgt], by rw [abs_lt]; exact htt⟩
  let M : Marking (id : Fin 3 → Fin 3) Bool :=
    { blockMarking b with
      time := fun x d => if d = b then cond x t'' t else 0
      time_inj := by
        have hd : ∀ b d : Fin 3, d ≠ b + 2 → d ≠ b + 1 → d = b := by decide
        have hne' : t ≠ t'' := by split_ifs at hord <;> linarith
        intro i i' d hx hy _ h
        cases i <;> cases i' <;> simp only [blockMarking, cond_false, cond_true] at hx hy
        · rfl
        · simp only [if_pos (hd b d hx hy), cond_false, cond_true] at h
          exact absurd h hne'
        · simp only [if_pos (hd b d hy hx), cond_false, cond_true] at h
          exact absurd h.symm hne'
        · rfl }
  have hon : ∀ {x i}, M.On x i ↔ i ≠ cond x (b + 1) (b + 2) := fun {x i} => on_blockMarking
  have hpos : ∀ {x i}, M.pos x i = if i = b then cond x t'' t else 0 := fun {x i} => rfl
  have hM : M.value P Q R ΛA ΛB ΛC = blockFactor P Q R ΛA ΛB ΛC b := by
    refine Marking.value_eq_of_equiv P Q R ΛA ΛB ΛC (M := blockMarking b) (Equiv.refl _)
      (fun _ => rfl) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) ?_
    intro i x y _ _ h
    have := blockLate_order b
    rw [pos_blockMarking, pos_blockMarking] at h
    simp only [Equiv.refl_apply, hpos]
    split_ifs at h this hord ⊢ <;> cases x <;> cases y <;> simp at h ⊢ <;> linarith
  let δ : Fin 3 → SimpleClosedCurve (𝓡 2) T.surface.carrier := fun d =>
    if d = b + 1 then p else if d = b + 2 then q else m
  have e1 : ∀ b : Fin 3, b + 1 ≠ b ∧ b + 2 ≠ b ∧ b + 2 ≠ b + 1 ∧ b + 2 + 1 = b ∧
      b + 2 + 2 = b + 1 ∧ b + 1 + 1 = b + 2 ∧ b + 1 + 2 = b := by decide
  have hcase : ∀ c b : Fin 3, c = b ∨ c = b + 1 ∨ c = b + 2 := by decide
  have hδb : δ b = m ∧ δ (b + 1) = p ∧ δ (b + 2) = q := by
    obtain ⟨h1, h2, h3, -⟩ := e1 b
    simp [δ, h1.symm, h2.symm, h3]
  have hr : ∀ d, (δ d).range = (diagramCurve T ⟨d, i₀⟩).range := fun d => by
    rcases hcase d b with rfl | rfl | rfl
    · rw [hδb.1]
    · rw [hδb.2.1, hp]
    · rw [hδb.2.2, hq]
  let E : Fin 3 ≃ Σ _ : Fin 3, Fin T.genus :=
    { toFun := fun d => ⟨d, i₀⟩
      invFun := Sigma.fst
      left_inv := fun _ => rfl
      right_inv := fun p => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)) }
  have hl : IsLooseSystem (id : Fin 3 → Fin 3) δ := ((isLooseSystem_diagramCurve T).comp
    (δ := diagramCurve T ∘ E) E.injective (fun _ => rfl) fun _ => rfl).of_range_eq hr
  have hA0 : Ann (1, 0) ∈ (δ b).range ∧ Ann (1, 0) ∈ (δ (b + 1)).range ∧
      Ann (1, 0) ∉ (δ (b + 2)).range := by
    rw [hδb.1, hδb.2.1]
    refine ⟨⟨t, ht⟩, ⟨0, hp0⟩, ?_⟩
    rw [hr, range_diagramCurve]
    intro h
    rw [← hsys, ← hA.high] at h
    obtain ⟨w, hw⟩ := h
    exact one_ne_zero (congrArg Prod.snd (hA.injOn ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩
      ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ hw))
  have hA1 : Ann (1, 1) ∈ (δ b).range ∧ Ann (1, 1) ∈ (δ (b + 2)).range ∧
      Ann (1, 1) ∉ (δ (b + 1)).range := by
    rw [hδb.1, hδb.2.2]
    refine ⟨⟨t', ht'⟩, ⟨0, hq0⟩, ?_⟩
    rw [hr, range_diagramCurve]
    intro h
    rw [← hsys, ← hA.low] at h
    obtain ⟨w, hw⟩ := h
    exact zero_ne_one (congrArg Prod.snd (hA.injOn ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
      ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ hw))
  have hpt : IsMarkingOf T.surface.orientation.toOther δ M
      fun x => cond x (Ann (1, 1)) (Ann (1, 0)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i i' h
      cases i <;> cases i'
      · rfl
      · exact absurd ((show Ann (1, 0) = Ann (1, 1) from h) ▸ hA1.2.1) hA0.2.2
      · exact absurd ((show Ann (1, 1) = Ann (1, 0) from h) ▸ hA0.2.1) hA1.2.2
      · rfl
    · intro x c hx
      rw [hon] at hx
      rw [hpos]
      obtain ⟨h1, h2, -⟩ := e1 b
      rcases hcase c b with rfl | rfl | rfl <;> cases x <;>
        simp [hδb.1, hδb.2.1, hδb.2.2, ht, ht'', hp0, hq0, h1, h2] at hx ⊢
    · intro x c hx
      rw [hon]
      rintro rfl
      cases x
      exacts [hA0.2.2 hx, hA1.2.2 hx]
    · intro c c' z hne hz hz'
      have hcirc : ∀ s : ℝ, (s = 0 ∨ s = 1) → z ∈ range (fun w => Ann (w, s)) →
          z ∈ (δ b).range → z = Ann (1, s) := fun s hs hz hz' => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
        rw [hr, range_diagramCurve, ← hsys] at hz'
        obtain ⟨w, rfl⟩ := hz
        obtain ⟨⟨w', s'⟩, ⟨(hw : w' = 1), hs''⟩, he⟩ :=
          hA.cross.le ⟨mem_image_of_mem _ ⟨mem_univ w, hs'⟩, hz'⟩
        obtain ⟨rfl, -⟩ := Prod.ext_iff.1
          (hA.injOn ⟨mem_univ _, hs''⟩ ⟨mem_univ _, hs'⟩ he)
        rw [← hw]
      have hlo : z ∈ (δ (b + 1)).range → z ∈ range (fun w => Ann (w, (0 : ℝ))) := fun h => by
        rwa [hA.low, hsys, ← range_diagramCurve T ⟨b + 1, i₀⟩, ← hr]
      have hhi : z ∈ (δ (b + 2)).range → z ∈ range (fun w => Ann (w, (1 : ℝ))) := fun h => by
        rwa [hA.high, hsys, ← range_diagramCurve T ⟨b + 2, i₀⟩, ← hr]
      have hpq : z ∈ (δ (b + 1)).range → z ∉ (δ (b + 2)).range := fun h₁ h₂ => by
        obtain ⟨w, rfl⟩ := hlo h₁
        obtain ⟨w', hw⟩ := hhi h₂
        exact one_ne_zero (congrArg Prod.snd (hA.injOn ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩
          ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ hw))
      have hmp : z ∈ (δ b).range → z ∈ (δ (b + 1)).range → z = Ann (1, 0) := fun h₁ h₂ =>
        hcirc 0 (.inl rfl) (hlo h₂) h₁
      have hmq : z ∈ (δ b).range → z ∈ (δ (b + 2)).range → z = Ann (1, 1) := fun h₁ h₂ =>
        hcirc 1 (.inr rfl) (hhi h₂) h₁
      rcases hcase c b with e₁ | e₁ | e₁ <;> rcases hcase c' b with e₂ | e₂ | e₂ <;> subst c c'
      exacts [absurd rfl hne, ⟨false, (hmp hz hz').symm⟩, ⟨true, (hmq hz hz').symm⟩,
        ⟨false, (hmp hz' hz).symm⟩, absurd rfl hne, absurd hz' (hpq hz),
        ⟨true, (hmq hz' hz).symm⟩, absurd hz (hpq hz'), absurd rfl hne]
    · intro c x y _ _
      rw [hpos, hpos]
      split_ifs <;> cases x <;> cases y <;> simp [hwin, abs_sub_comm t'' t]
    · intro x
      obtain ⟨h1, h2, -, e21, e22, e11, e12⟩ := e1 b
      cases x
      · simp only [M, blockMarking, cond_false, e21, e22, hδb.1, hδb.2.1, if_true, if_neg h1]
        exact iff_of_true trivial hs
      · simp only [M, blockMarking, cond_true, e11, e12, hδb.1, hδb.2.2, if_true, if_neg h2]
        rw [hvel]
        exact iff_of_false (by decide) hs'
  have hz : HasLooseValue P Q R ΛA ΛB ΛC T.surface.orientation.toOther id δ
      (blockFactor P Q R ΛA ΛB ΛC b) := ⟨_, inferInstance, _, _, hpt, hM⟩
  refine (HasLooseValue.unique hb (isLooseSystem_diagramCurve T) ?_
    (hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC)).symm
  exact (hz.congr_range hb hl fun i => (hr i).symm).comp_equiv (γ := diagramCurve T ∘ E) E
    (fun _ => rfl) fun _ => rfl

end HandleCalculus

end
