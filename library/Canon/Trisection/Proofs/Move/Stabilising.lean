/-
The contraction of a standard stabilising diagram.
-/
import Canon.Trisection.Proofs.Loose.Diagram
import Canon.Trisection.Proofs.Move.BlockCurves

/-!
# Standard stabilising diagrams

In each block the crossing curve and the two parallel ones are numbered and oriented as in the
standard stabilising datum, so every standard stabilising diagram has its contraction.

## Main results

* `HandleCalculus.stabilisingMarking`: the crossings of three blocks.
* `HandleCalculus.contraction_eq_stabilising`.
-/

open Set Function Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The marking of three blocks: in the block `b` the colour `b` crosses the colour `b + 1` at
`(b, false)`, at the time `t b`, and the colour `b + 2` at `(b, true)`, at the time `t' b`, in the
order of the standard stabilising datum. -/
def stabilisingMarking (t t' : Fin 3 → ℝ) (h : ∀ b, if b = 0 then t b < t' b else t' b < t b) :
    Marking (Sigma.fst : (Σ _ : Fin 3, Fin 3) → Fin 3) (Fin 3 × Bool) where
  miss x := cond x.2 (x.1 + 1) (x.1 + 2)
  curve x d := ⟨d, x.1⟩
  time x d := if d = x.1 then cond x.2 (t' x.1) (t x.1) else 0
  sign x := cond x.2 (-1) 1
  col_curve _ _ _ := rfl
  time_inj := by
    have hne : ∀ b, t b ≠ t' b := fun b => by
      have := h b
      split_ifs at this
      exacts [this.ne, this.ne']
    have hd : ∀ b d : Fin 3, d ≠ b + 2 → d ≠ b + 1 → d = b := by decide
    rintro ⟨b, i⟩ ⟨b', i'⟩ d hx hy hc ht
    obtain rfl : b = b' := congrArg Sigma.snd hc
    cases i <;> cases i'
    · rfl
    · simp only [if_pos (hd b d hx hy), cond_false, cond_true] at ht
      exact absurd ht (hne b)
    · simp only [if_pos (hd b d hy hx), cond_false, cond_true] at ht
      exact absurd ht (hne b).symm
    · rfl

variable {t t' : Fin 3 → ℝ} {h : ∀ b, if b = 0 then t b < t' b else t' b < t b}

/-- A crossing lies on the curves of its block of the two colours that it does not miss. -/
theorem on_stabilisingMarking {x : Fin 3 × Bool} {i : Σ _ : Fin 3, Fin 3} :
    (stabilisingMarking t t' h).On x i ↔ i.1 ≠ cond x.2 (x.1 + 1) (x.1 + 2) ∧ i.2 = x.1 := by
  obtain ⟨c, b⟩ := i
  simp only [Marking.On, stabilisingMarking, Sigma.mk.injEq, heq_eq_eq, true_and]
  exact and_congr_right fun _ => eq_comm

/-- Positions in one block. -/
theorem pos_stabilisingMarking {x : Fin 3 × Bool} {i : Σ _ : Fin 3, Fin 3} :
    (stabilisingMarking t t' h).pos x i =
      if i.1 = x.1 then cond x.2 (t' x.1) (t x.1) else 0 :=
  rfl

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

open Trisection in
/-- The value of three blocks is the contraction of the stabilising datum. -/
theorem value_stabilisingMarking :
    (stabilisingMarking t t' h).value P Q R ΛA ΛB ΛC =
      Code.stabilising.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨eAB, heAB⟩ : ∃ e : Fin 2 ≃ {x // (stabilisingMarking t t' h).miss x = 2},
      ∀ i, (e i).1 = ![(0, false), (1, true)] i :=
    ⟨{  toFun := ![⟨(0, false), rfl⟩, ⟨(1, true), rfl⟩]
        invFun := fun x => if x.1.1 = 0 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := by
          rintro ⟨⟨b, _ | _⟩, hx⟩ <;> fin_cases b <;>
            first | rfl | simp [stabilisingMarking] at hx }, fun i => by fin_cases i <;> rfl⟩
  obtain ⟨eBC, heBC⟩ : ∃ e : Fin 2 ≃ {x // (stabilisingMarking t t' h).miss x = 0},
      ∀ i, (e i).1 = ![(1, false), (2, true)] i :=
    ⟨{  toFun := ![⟨(1, false), rfl⟩, ⟨(2, true), rfl⟩]
        invFun := fun x => if x.1.1 = 1 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := by
          rintro ⟨⟨b, _ | _⟩, hx⟩ <;> fin_cases b <;>
            first | rfl | simp [stabilisingMarking] at hx }, fun i => by fin_cases i <;> rfl⟩
  obtain ⟨eCA, heCA⟩ : ∃ e : Fin 2 ≃ {x // (stabilisingMarking t t' h).miss x = 1},
      ∀ i, (e i).1 = ![(0, true), (2, false)] i :=
    ⟨{  toFun := ![⟨(0, true), rfl⟩, ⟨(2, false), rfl⟩]
        invFun := fun x => if x.1.1 = 0 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := by
          rintro ⟨⟨b, _ | _⟩, hx⟩ <;> fin_cases b <;>
            first | rfl | simp [stabilisingMarking] at hx }, fun i => by fin_cases i <;> rfl⟩
  have h0 : t 0 < t' 0 := h 0
  have h1 : t' 1 < t 1 := h 1
  have h2 : t' 2 < t 2 := h 2
  refine (stabilisingMarking t t' h).value_eq_contraction P Q R ΛA ΛB ΛC Code.stabilising
    eAB eBC eCA ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro i
  all_goals try erw [funext heAB]
  all_goals try erw [funext heBC]
  all_goals try erw [funext heCA]
  all_goals fin_cases i
  all_goals first
    | rfl
    | (erw [heAB]; rfl)
    | (erw [heBC]; rfl)
    | (erw [heCA]; rfl)
    | (refine Marking.eq_curveList ?_ fun x => ?_
       · simp [Code.stabilising, pos_stabilisingMarking, h0, h1, h2]
       · obtain ⟨b, _ | _⟩ := x <;> fin_cases b <;>
           simp [Code.stabilising, on_stabilisingMarking])

/-- A standard stabilising diagram has the contraction of the standard stabilising datum. -/
theorem contraction_eq_stabilising {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} {ΛA : A} {ΛB : B} {ΛC : C} (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    {T : Trisection.Diagram} (hT : Trisection.IsStandardStabilising T)
    {D : Trisection.Code T.genus} (hD : Trisection.IsCode T D) :
    D.stateSum P Q R ΛA ΛB ΛC =
      Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨-, e, hsep, hblock⟩ := hT
  choose Ann hloc hinj h0 h1 harc hfar using hblock
  have hblk : ∀ b, ∃ (p q : SimpleClosedCurve (𝓡 2) T.surface.carrier) (t t' : ℝ),
      t < t' ∧ t' < t + 1 ∧ p.range = (diagramCurve T ⟨b + 1, e (b + 1) b⟩).range ∧
      q.range = (diagramCurve T ⟨b + 2, e (b + 2) b⟩).range ∧
      p 0 = Ann b (1, 0) ∧ q 0 = Ann b (1, 1) ∧ diagramCurve T ⟨b, e b b⟩ t = Ann b (1, 0) ∧
      diagramCurve T ⟨b, e b b⟩ t' = Ann b (1, 1) ∧
      IsPositivePair T.surface.orientation.toOther (Ann b (1, 0))
        ((diagramCurve T ⟨b, e b b⟩).velocity t) (p.velocity 0) ∧
      ¬IsPositivePair T.surface.orientation.toOther (Ann b (1, 1)) (q.velocity 0)
        ((diagramCurve T ⟨b, e b b⟩).velocity t') := fun b => by
    obtain ⟨p, q, t, t', hp, hq, htt, hp0, hq0, ht, ht', hs, hs'⟩ :=
      exists_blockCurves T.surface.orientation.toOther (hloc b) (hinj b)
        (diagramCurve T ⟨b, e b b⟩) (by rw [range_diagramCurve]; exact harc b)
    refine ⟨p, q, t, ?_⟩
    have hne : t ≠ t' := fun e' => by
      have := (hinj b) ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
        ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ (ht.symm.trans (e' ▸ ht'))
      exact zero_ne_one (congrArg Prod.snd this)
    have hpr := hp.trans ((h0 b).trans (range_diagramCurve T ⟨b + 1, e (b + 1) b⟩).symm)
    have hqr := hq.trans ((h1 b).trans (range_diagramCurve T ⟨b + 2, e (b + 2) b⟩).symm)
    rw [abs_lt] at htt
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨t', hlt, by linarith, hpr, hqr, hp0, hq0, ht, ht', hs, hs'⟩
    · refine ⟨t' + 1, by linarith, by linarith, hpr, hqr, hp0, hq0, ht,
        ((diagramCurve T ⟨b, e b b⟩).periodic t').trans ht', hs, ?_⟩
      have hvel := velocity_of_comp (c := diagramCurve T ⟨b, e b b⟩)
        (c' := diagramCurve T ⟨b, e b b⟩) (differentiable_id.add_const (1 : ℝ))
        (fun u => (diagramCurve T ⟨b, e b b⟩).periodic u) t'
      simp only [deriv_add_const', id_eq, deriv_id'', one_smul] at hvel
      rwa [← hvel]
  choose p q t t' hlt hlt' hp hq hp0 hq0 ht ht' hs hs' using hblk
  -- the second crossing one period earlier in the blocks after the first
  obtain ⟨t'', ht'', hvel, hord, hwin⟩ : ∃ t'' : Fin 3 → ℝ,
      (∀ b, diagramCurve T ⟨b, e b b⟩ (t'' b) = Ann b (1, 1)) ∧
      (∀ b, (diagramCurve T ⟨b, e b b⟩).velocity (t'' b) =
        (diagramCurve T ⟨b, e b b⟩).velocity (t' b)) ∧
      (∀ b, if b = 0 then t b < t'' b else t'' b < t b) ∧
      ∀ b, -1 < t b - t'' b ∧ t b - t'' b < 1 := by
    refine ⟨fun b => if b = 0 then t' b else t' b - 1, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_⟩
    · dsimp only
      split_ifs
      · exact ht' b
      · refine Eq.trans ?_ (ht' b)
        rw [← (diagramCurve T ⟨b, e b b⟩).periodic (t' b - 1), sub_add_cancel]
    · dsimp only
      split_ifs
      · rfl
      · have h := velocity_of_comp (c := diagramCurve T ⟨b, e b b⟩)
          (c' := diagramCurve T ⟨b, e b b⟩) (differentiable_id.add_const (1 : ℝ))
          (fun u => (diagramCurve T ⟨b, e b b⟩).periodic u) (t' b - 1)
        simp only [deriv_add_const', id_eq, deriv_id'', one_smul, sub_add_cancel] at h
        exact h
    · have := hlt b
      have := hlt' b
      dsimp only
      split_ifs <;> linarith
    · have := hlt b
      have := hlt' b
      dsimp only
      split_ifs <;> constructor <;> linarith
  let δ : (Σ _ : Fin 3, Fin 3) → SimpleClosedCurve (𝓡 2) T.surface.carrier := fun i =>
    if i.1 = i.2 + 1 then p i.2 else if i.1 = i.2 + 2 then q i.2 else
      diagramCurve T ⟨i.2, e i.2 i.2⟩
  have hδb : ∀ b, δ ⟨b, b⟩ = diagramCurve T ⟨b, e b b⟩ ∧ δ ⟨b + 1, b⟩ = p b ∧
      δ ⟨b + 2, b⟩ = q b := fun b => by
    fin_cases b <;> exact ⟨rfl, rfl, rfl⟩
  have hcase : ∀ c b : Fin 3, c = b ∨ c = b + 1 ∨ c = b + 2 := by decide
  let E : (Σ _ : Fin 3, Fin 3) ≃ Σ _ : Fin 3, Fin T.genus := Equiv.sigmaCongrRight e
  have hr : ∀ i, (δ i).range = (diagramCurve T (E i)).range := by
    rintro ⟨c, b⟩
    rcases hcase c b with rfl | rfl | rfl
    · rw [(hδb c).1]; rfl
    · rw [(hδb b).2.1]; exact hp b
    · rw [(hδb b).2.2]; exact hq b
  have hl : IsLooseSystem Sigma.fst δ := ((isLooseSystem_diagramCurve T).comp
    (δ := diagramCurve T ∘ E) E.injective (fun _ => rfl) fun _ => rfl).of_range_eq hr
  -- the crossings of a block
  have hcircle : ∀ {b z} (s : ℝ), s = 0 ∨ s = 1 →
      z ∈ range (fun w => Ann b (w, s)) → z ∈ range (T.curve b (e b b)) →
      z = Ann b (1, s) := fun {b z} s hs hz hz' => by
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨⟨w', s'⟩, ⟨(hw : w' = 1), hs''⟩, he⟩ :=
      (harc b).le ⟨mem_image_of_mem _ ⟨mem_univ w, hs'⟩, hz'⟩
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1
      (hinj b ⟨mem_univ _, hs''⟩ ⟨mem_univ _, hs'⟩ he)
    rw [← hw]
  have hM : IsMarkingOf T.surface.orientation.toOther δ (stabilisingMarking t t'' hord)
      fun x => cond x.2 (Ann x.1 (1, 1)) (Ann x.1 (1, 0)) := by
    have hrange : ∀ c b, (δ ⟨c, b⟩).range = range (T.curve c (e c b)) := fun c b => by
      rw [hr, range_diagramCurve]
      rfl
    have hblockeq : ∀ {z c c' b b'}, z ∈ (δ ⟨c, b⟩).range → z ∈ (δ ⟨c', b'⟩).range → b = b' :=
      fun {z c c' b b'} hz hz' => by
        by_contra hne
        rw [hrange] at hz hz'
        exact disjoint_left.1 (hsep b b' c c' hne) hz hz'
    have hpt : ∀ b, (Ann b (1, 0) ∈ (δ ⟨b, b⟩).range ∧ Ann b (1, 0) ∈ (δ ⟨b + 1, b⟩).range) ∧
        Ann b (1, 1) ∈ (δ ⟨b, b⟩).range ∧ Ann b (1, 1) ∈ (δ ⟨b + 2, b⟩).range := fun b => by
      rw [(hδb b).1, (hδb b).2.1, (hδb b).2.2]
      exact ⟨⟨⟨t b, ht b⟩, ⟨0, hp0 b⟩⟩, ⟨t'' b, ht'' b⟩, ⟨0, hq0 b⟩⟩
    have hoff : ∀ {b}, Ann b (1, 0) ∉ (δ ⟨b + 2, b⟩).range ∧
        Ann b (1, 1) ∉ (δ ⟨b + 1, b⟩).range := fun {b} => by
      rw [hrange, hrange, ← h1, ← h0]
      constructor <;> rintro ⟨w, hw⟩
      · exact one_ne_zero (congrArg Prod.snd (hinj b ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩
          ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ hw))
      · exact zero_ne_one (congrArg Prod.snd (hinj b ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
          ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ hw))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨b, i⟩ ⟨b', i'⟩ he
      cases i <;> cases i'
      · obtain rfl := hblockeq (hpt b).1.1 ((show Ann b (1, 0) = Ann b' (1, 0) from he) ▸
          (hpt b').1.1)
        rfl
      · have he : Ann b (1, 0) = Ann b' (1, 1) := he
        obtain rfl := hblockeq (hpt b).1.1 (he ▸ (hpt b').2.1)
        exact absurd (he ▸ (hpt b).2.2) hoff.1
      · have he : Ann b (1, 1) = Ann b' (1, 0) := he
        obtain rfl := hblockeq (hpt b).2.1 (he ▸ (hpt b').1.1)
        exact absurd (he ▸ (hpt b).1.2) hoff.2
      · obtain rfl := hblockeq (hpt b).2.1 ((show Ann b (1, 1) = Ann b' (1, 1) from he) ▸
          (hpt b').2.1)
        rfl
    · rintro ⟨b, i⟩ ⟨c, b'⟩ hx
      obtain ⟨hc, rfl : b' = b⟩ := on_stabilisingMarking.1 hx
      rw [pos_stabilisingMarking]
      rcases hcase c b' with rfl | rfl | rfl <;> cases i <;>
        simp [(hδb _).1, (hδb _).2.1, (hδb _).2.2, ht, ht'', hp0, hq0] at hc ⊢
    · rintro ⟨b, i⟩ ⟨c, b'⟩ hx
      rw [on_stabilisingMarking]
      cases i
      · obtain rfl : b' = b := (hblockeq (hpt b).1.1 hx).symm
        exact ⟨fun (hc : c = b' + 2) => hoff.1 (hc ▸ hx), rfl⟩
      · obtain rfl : b' = b := (hblockeq (hpt b).2.1 hx).symm
        exact ⟨fun (hc : c = b' + 1) => hoff.2 (hc ▸ hx), rfl⟩
    · rintro ⟨c, b⟩ ⟨c', b'⟩ z hne hz hz'
      obtain rfl := hblockeq hz hz'
      have hpq : ∀ {z}, z ∈ (δ ⟨b + 1, b⟩).range → z ∉ (δ ⟨b + 2, b⟩).range := fun {z} h₁ h₂ => by
        rw [hrange] at h₁ h₂
        rw [← h0] at h₁
        rw [← h1] at h₂
        obtain ⟨w, rfl⟩ := h₁
        obtain ⟨w', hw⟩ := h₂
        exact one_ne_zero (congrArg Prod.snd (hinj b ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩
          ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ hw))
      have hmp : z ∈ (δ ⟨b, b⟩).range → z ∈ (δ ⟨b + 1, b⟩).range → z = Ann b (1, 0) :=
        fun h₁ h₂ => by
        rw [hrange] at h₁ h₂
        exact hcircle 0 (.inl rfl) (h0 b ▸ h₂) h₁
      have hmq : z ∈ (δ ⟨b, b⟩).range → z ∈ (δ ⟨b + 2, b⟩).range → z = Ann b (1, 1) :=
        fun h₁ h₂ => by
        rw [hrange] at h₁ h₂
        exact hcircle 1 (.inr rfl) (h1 b ▸ h₂) h₁
      rcases hcase c b with e₁ | e₁ | e₁ <;> rcases hcase c' b with e₂ | e₂ | e₂ <;> subst c c'
      exacts [absurd rfl hne, ⟨(_, false), (hmp hz hz').symm⟩, ⟨(_, true), (hmq hz hz').symm⟩,
        ⟨(_, false), (hmp hz' hz).symm⟩, absurd rfl hne, absurd hz' (hpq hz),
        ⟨(_, true), (hmq hz' hz).symm⟩, absurd hz (hpq hz'), absurd rfl hne]
    · rintro ⟨c, b⟩ ⟨b₁, i⟩ ⟨b₂, i'⟩ hx hy
      obtain ⟨-, rfl : b = b₁⟩ := on_stabilisingMarking.1 hx
      obtain ⟨-, rfl : b = b₂⟩ := on_stabilisingMarking.1 hy
      rw [pos_stabilisingMarking, pos_stabilisingMarking, abs_lt]
      obtain ⟨h₁, h₂⟩ := hwin b
      split_ifs <;> cases i <;> cases i' <;> constructor <;> dsimp at * <;> linarith
    · rintro ⟨b, i⟩
      have e1 : ∀ b : Fin 3, b + 2 + 1 = b ∧ b + 2 + 2 = b + 1 ∧ b + 1 + 1 = b + 2 ∧
          b + 1 + 2 = b ∧ b + 1 ≠ b ∧ b + 2 ≠ b := by decide
      cases i
      · simp only [stabilisingMarking, cond_false, (e1 b).1, (e1 b).2.1, (hδb b).1, (hδb b).2.1,
          if_true, if_neg (e1 b).2.2.2.2.1]
        exact iff_of_true trivial (hs b)
      · simp only [stabilisingMarking, cond_true, (e1 b).2.2.1, (e1 b).2.2.2.1, (hδb b).1,
          (hδb b).2.2, if_true, if_neg (e1 b).2.2.2.2.2]
        rw [hvel b]
        exact iff_of_false (by decide) (hs' b)
  have hz : HasLooseValue P Q R ΛA ΛB ΛC T.surface.orientation.toOther Sigma.fst δ
      (Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC) :=
    ⟨_, inferInstance, _, _, hM, value_stabilisingMarking P Q R ΛA ΛB ΛC⟩
  refine (HasLooseValue.unique hb (isLooseSystem_diagramCurve T) ?_
    (hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC)).symm
  exact (hz.congr_range hb hl fun i => (hr i).symm).comp_equiv (γ := diagramCurve T ∘ E) E
    (fun _ => rfl) fun _ => rfl

end HandleCalculus

end
