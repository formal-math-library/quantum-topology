import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlanePerturbation

/-!
# A small push in general position

Each way in which the pushed projection can fail to be generic at moved parameters poses more
equations on its jets than there are parameters and unknowns, so some push as small as wanted
avoids all of them.
-/

noncomputable section

open Set Function Module
open scoped ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The projection of a strand to the plane of the drawing. -/
def planeCurve (p : G.Strand → ℝ → Space) (a : G.Strand × ℝ) : ℝ × ℝ := planePart (p a.1 a.2)

/-- The velocity of the projection of a strand. -/
def planeVelocity (p : G.Strand → ℝ → Space) (a : G.Strand × ℝ) : ℝ × ℝ :=
  deriv (fun u => planePart (p a.1 u)) a.2

/-- The acceleration of the projection of a strand. -/
def planeAcceleration (p : G.Strand → ℝ → Space) (a : G.Strand × ℝ) : ℝ × ℝ :=
  deriv (deriv fun u => planePart (p a.1 u)) a.2

/-- Two parameters are apart: they are no shift of one another on one strand. -/
def IsApart (G : Tangle κ Coupon) (a b : G.Strand × ℝ) : Prop :=
  a.1 = b.1 → ∀ n : ℤ, b.2 ≠ a.2 + n

/-- Being apart is symmetric. -/
lemma IsApart.symm {a b : G.Strand × ℝ} (h : IsApart G a b) : IsApart G b a :=
  fun he n hn => h he.symm (-n) (by push_cast; linarith)

/-- At moved parameters the projection is immersed, its critical points are simple, its double
points transversal, events are at different heights, and it avoids given points and heights. -/
structure IsGenericMoving (G : Tangle κ Coupon) (η : ℝ) (p : G.Strand → ℝ → Space)
    (Q : Set (ℝ × ℝ)) (H : Set ℝ) : Prop where
  regular : ∀ a : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → planeVelocity p a ≠ 0
  simple : ∀ a : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → (planeVelocity p a).2 = 0 →
    (planeAcceleration p a).2 ≠ 0
  transversal : ∀ a b : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
    IsApart G a b → planeCurve p a = planeCurve p b → ∀ μ : ℝ,
      planeVelocity p a ≠ μ • planeVelocity p b
  two_critical : ∀ a b : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
    IsApart G a b → (planeVelocity p a).2 = 0 → (planeVelocity p b).2 = 0 →
      (planeCurve p a).2 ≠ (planeCurve p b).2
  critical_double : ∀ a b : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
    IsApart G a b → planeCurve p a = planeCurve p b → (planeVelocity p a).2 ≠ 0
  critical_beside_double : ∀ a b c : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 →
    b.2 ∈ movingSet G η b.1 → c.2 ∈ movingSet G η c.1 → IsApart G a b → IsApart G a c →
      IsApart G b c → (planeVelocity p a).2 = 0 → planeCurve p b = planeCurve p c →
        (planeCurve p a).2 ≠ (planeCurve p b).2
  no_triple : ∀ a b c : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
    c.2 ∈ movingSet G η c.1 → IsApart G a b → IsApart G a c → IsApart G b c →
      planeCurve p a = planeCurve p b → planeCurve p a ≠ planeCurve p c
  two_doubles : ∀ a b c d : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
    c.2 ∈ movingSet G η c.1 → d.2 ∈ movingSet G η d.1 → IsApart G a b → IsApart G a c →
      IsApart G a d → IsApart G b c → IsApart G b d → IsApart G c d →
        planeCurve p a = planeCurve p b → planeCurve p c = planeCurve p d →
          (planeCurve p a).2 ≠ (planeCurve p c).2
  critical_notMem : ∀ a : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → (planeVelocity p a).2 = 0 →
    (planeCurve p a).2 ∉ H
  double_notMem : ∀ a b : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
    IsApart G a b → planeCurve p a = planeCurve p b → (planeCurve p a).2 ∉ H
  avoids : ∀ a : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → planeCurve p a ∉ Q

/-- The entry of order `r` of the jet at the point `l`. -/
def entry {k : ℕ} (l : Fin k) (r : Fin 3) : (Fin k → Fin 3 → ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj r).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin 3 → ℝ × ℝ) l)

/-- The height part of an entry. -/
def entryHeight {k : ℕ} (l : Fin k) (r : Fin 3) : (Fin k → Fin 3 → ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (entry l r)

/-- An entry applied to jets. -/
@[simp] lemma entry_apply {k : ℕ} (l : Fin k) (r : Fin 3) (J : Fin k → Fin 3 → ℝ × ℝ) :
    entry l r J = J l r := rfl

/-- The height part of an entry applied to jets. -/
@[simp] lemma entryHeight_apply {k : ℕ} (l : Fin k) (r : Fin 3) (J : Fin k → Fin 3 → ℝ × ℝ) :
    entryHeight l r J = (J l r).2 := rfl

/-- A finite union of sets of small dimension has small dimension. -/
lemma dimH_iUnion_lt {X : Type*} [EMetricSpace X] {ι : Type*} [Finite ι] {S : ι → Set X}
    {d : ENNReal} (hd : 0 < d) (h : ∀ i, dimH (S i) < d) : dimH (⋃ i, S i) < d := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hd
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => dimH (S i)
  exact ((dimH_iUnion _).trans_le (iSup_le hi₀)).trans_lt (h i₀)

/-- The pushes that solve given equations on some choice of strands are few. -/
lemma dimH_setOf_solves_lt [Nonempty G.Strand] (η : ℝ) {k q : ℕ} (hk₀ : 0 < k) (hk : k ≤ 6)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : (Fin q → ℝ) → (Fin k → Fin 3 → ℝ × ℝ) →L[ℝ] V)
    (hL : ContDiff ℝ 1 L) (hsurj : ∀ μ, Surjective (L μ)) {C : Set V} (hC : C.Finite)
    (hdim : k + q < finrank ℝ V) :
    dimH {a : PushCoefficients G | ∃ (x : Fin k → G.Strand × ℝ) (μ : Fin q → ℝ),
      (∀ l, (x l).2 ∈ movingSet G η (x l).1) ∧ (∀ l l', l ≠ l' → IsApart G (x l) (x l')) ∧
        L μ (planeJets (pushCurve G η a) (fun l => (x l).1) fun l => (x l).2) ∈ C} <
      finrank ℝ (PushCoefficients G) := by
  have hP : (0 : ENNReal) < finrank ℝ (PushCoefficients G) := by
    have : Nonempty (Fin (Fintype.card G.Strand)) := ⟨strandIndex G (Classical.arbitrary _)⟩
    exact_mod_cast finrank_pos
  have := hC.to_subtype
  refine lt_of_le_of_lt (dimH_mono ?_) (dimH_iUnion_lt hP
    fun i : (Fin k → G.Strand) × C => dimH_setOf_pushJets_lt η hk₀ hk i.1 hL hsurj (i.2 : V) hdim)
  rintro a ⟨x, μ, hm, hne, hC'⟩
  exact mem_iUnion.2 ⟨(fun l => (x l).1, ⟨_, hC'⟩), fun l => (x l).2, μ, hm,
    fun l l' h h' => hne l l' h h', rfl⟩

/-- There are pushes as small as wanted in general position. -/
theorem exists_norm_lt_isGenericMoving (η : ℝ) {Q : Set (ℝ × ℝ)} (hQ : Q.Finite) {H : Set ℝ}
    (hH : H.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : PushCoefficients G, ‖a‖ < ε ∧ IsGenericMoving G η (pushCurve G η a) Q H := by
  rcases isEmpty_or_nonempty G.Strand with hS | hS
  · refine ⟨0, by simpa using hε, ?_⟩
    constructor <;> intro a <;> exact (IsEmpty.false a.1).elim
  let D : ENNReal := finrank ℝ (PushCoefficients G)
  have h1 := dimH_setOf_solves_lt (G := G) η (k := 1) (q := 0) one_pos (by norm_num)
    (fun _ => entry 0 1) contDiff_const
    (fun _ y => ⟨fun _ _ => y, rfl⟩) (finite_singleton 0) (by simp [Module.finrank_prod])
  have h2 := dimH_setOf_solves_lt (G := G) η (k := 1) (q := 0) one_pos (by norm_num)
    (fun _ => (entryHeight 0 1).prod (entryHeight 0 2)) contDiff_const
    (fun _ y => ⟨fun _ => ![0, (0, y.1), (0, y.2)], rfl⟩) (finite_singleton 0)
    (by simp [Module.finrank_prod])
  have h3 := dimH_setOf_solves_lt (G := G) η (k := 2) (q := 1) two_pos (by norm_num)
    (fun μ => (entry 0 0 - entry 1 0).prod (entry 0 1 - μ 0 • entry 1 1))
    (contDiff_clm_apply_iff.2 fun J => by
      simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply,
        _root_.smul_apply, entry_apply]
      fun_prop)
    (fun μ y => ⟨![![y.1, y.2, 0], 0], by ext <;> simp⟩) (finite_singleton 0)
    (by simp [Module.finrank_prod])
  have h4 := dimH_setOf_solves_lt (G := G) η (k := 2) (q := 0) two_pos (by norm_num)
    (fun _ => ((entryHeight 0 1).prod (entryHeight 1 1)).prod (entryHeight 0 0 - entryHeight 1 0))
    contDiff_const
    (fun _ y => ⟨![![(0, y.2), (0, y.1.1), 0], ![0, (0, y.1.2), 0]], by ext <;> simp⟩)
    (finite_singleton 0) (by simp [Module.finrank_prod])
  have h5 := dimH_setOf_solves_lt (G := G) η (k := 2) (q := 0) two_pos (by norm_num)
    (fun _ => (entry 0 0 - entry 1 0).prod (entryHeight 0 1)) contDiff_const
    (fun _ y => ⟨![![y.1, (0, y.2), 0], 0], by ext <;> simp⟩)
    (finite_singleton 0) (by simp [Module.finrank_prod])
  have h6 := dimH_setOf_solves_lt (G := G) η (k := 3) (q := 0) three_pos (by norm_num)
    (fun _ => ((entry 1 0 - entry 2 0).prod (entryHeight 0 1)).prod
      (entryHeight 0 0 - entryHeight 1 0)) contDiff_const
    (fun _ y => ⟨![![(0, y.2), (0, y.1.2), 0], ![0, 0, 0], ![-y.1.1, 0, 0]], by ext <;> simp⟩)
    (finite_singleton 0) (by simp [Module.finrank_prod])
  have h7 := dimH_setOf_solves_lt (G := G) η (k := 3) (q := 0) three_pos (by norm_num)
    (fun _ => (entry 0 0 - entry 1 0).prod (entry 0 0 - entry 2 0)) contDiff_const
    (fun _ y => ⟨![0, ![-y.1, 0, 0], ![-y.2, 0, 0]], by ext <;> simp⟩)
    (finite_singleton 0) (by simp [Module.finrank_prod])
  have h8 := dimH_setOf_solves_lt (G := G) η (k := 4) (q := 0) four_pos (by norm_num)
    (fun _ => ((entry 0 0 - entry 1 0).prod (entry 2 0 - entry 3 0)).prod
      (entryHeight 0 0 - entryHeight 2 0)) contDiff_const
    (fun _ y => ⟨![![(0, y.2), 0, 0], ![(0, y.2) - y.1.1, 0, 0], 0, ![-y.1.2, 0, 0]],
      by ext <;> simp⟩) (finite_singleton 0) (by simp [Module.finrank_prod])
  have h9 := dimH_setOf_solves_lt (G := G) η (k := 1) (q := 0) one_pos (by norm_num)
    (fun _ => (entryHeight 0 0).prod (entryHeight 0 1)) contDiff_const
    (fun _ y => ⟨fun _ => ![(0, y.1), (0, y.2), 0], rfl⟩) (hH.prod (finite_singleton 0))
    (by simp [Module.finrank_prod])
  have h10 := dimH_setOf_solves_lt (G := G) η (k := 2) (q := 0) two_pos (by norm_num)
    (fun _ => (entry 0 0 - entry 1 0).prod (entryHeight 0 0)) contDiff_const
    (fun _ y => ⟨![![(0, y.2), 0, 0], ![(0, y.2) - y.1, 0, 0]], by ext <;> simp⟩)
    ((finite_singleton 0).prod hH) (by simp [Module.finrank_prod])
  have h11 := dimH_setOf_solves_lt (G := G) η (k := 1) (q := 0) one_pos (by norm_num)
    (fun _ => entry 0 0) contDiff_const
    (fun _ y => ⟨fun _ _ => y, rfl⟩) hQ (by simp [Module.finrank_prod])
  have hall : ∀ {s t : Set (PushCoefficients G)}, dimH s < D → dimH t < D → dimH (s ∪ t) < D :=
    fun hs ht => by rw [dimH_union]; exact max_lt hs ht
  obtain ⟨a, ha, hna⟩ := (dense_compl_of_dimH_lt_finrank (hall h1 (hall h2 (hall h3 (hall h4
    (hall h5 (hall h6 (hall h7 (hall h8 (hall h9 (hall h10 h11))))))))))).exists_mem_open
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
  simp only [mem_compl_iff, mem_union, not_or, mem_ofPred_eq, not_exists, not_and] at ha
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := ha
  have hd : ∀ {a b : G.Strand × ℝ}, IsApart G a b → ∀ l l' : Fin 2, l ≠ l' →
      IsApart G (![a, b] l) (![a, b] l') := fun h l l' hl => by
    fin_cases l <;> fin_cases l' <;> first | exact absurd rfl hl | exact h | exact h.symm
  have ht : ∀ {a b c : G.Strand × ℝ}, IsApart G a b → IsApart G a c → IsApart G b c →
      ∀ l l' : Fin 3, l ≠ l' → IsApart G (![a, b, c] l) (![a, b, c] l') := fun h1 h2 h3 l l' hl =>
          by
    fin_cases l <;> fin_cases l' <;> first
      | exact absurd rfl hl | exact h1 | exact h2 | exact h3
      | exact h1.symm | exact h2.symm | exact h3.symm
  have hone : ∀ (a : G.Strand × ℝ) (l l' : Fin 1), l ≠ l' → IsApart G a a :=
    fun a l l' hl => absurd (Subsingleton.elim l l') hl
  refine ⟨a, by simpa using hna, ⟨fun x hx h => ?_, fun x hx h h' => ?_,
    fun x y hx hy hxy h μ h' => ?_, fun x y hx hy hxy h h' h'' => ?_,
    fun x y hx hy hxy h h' => ?_, fun x y z hx hy hz hxy hxz hyz h h' h'' => ?_,
    fun x y z hx hy hz hxy hxz hyz h h' => ?_,
    fun x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw h h' h'' => ?_, fun x hx h h' => ?_,
    fun x y hx hy hxy h h' => ?_, fun x hx h => ?_⟩⟩
  · exact n1 (fun _ => x) 0 (fun _ => hx) (hone x) h
  · exact n2 (fun _ => x) 0 (fun _ => hx) (hone x) (Prod.ext h h')
  · exact n3 ![x, y] (fun _ => μ) (Fin.forall_fin_two.2 ⟨hx, hy⟩) (hd hxy)
      (Prod.ext (sub_eq_zero.2 h) (sub_eq_zero.2 h'))
  · exact n4 ![x, y] 0 (Fin.forall_fin_two.2 ⟨hx, hy⟩) (hd hxy)
      (Prod.ext (Prod.ext h h') (sub_eq_zero.2 h''))
  · exact n5 ![x, y] 0 (Fin.forall_fin_two.2 ⟨hx, hy⟩) (hd hxy) (Prod.ext (sub_eq_zero.2 h) h')
  · exact n6 ![x, y, z] 0 (fun l => by fin_cases l <;> assumption) (ht hxy hxz hyz)
      (Prod.ext (Prod.ext (sub_eq_zero.2 h') h) (sub_eq_zero.2 h''))
  · exact n7 ![x, y, z] 0 (fun l => by fin_cases l <;> assumption) (ht hxy hxz hyz)
      (Prod.ext (sub_eq_zero.2 h) (sub_eq_zero.2 h'))
  · refine n8 ![x, y, z, w] 0 (fun l => by fin_cases l <;> assumption) (fun l l' hl => ?_)
      (Prod.ext (Prod.ext (sub_eq_zero.2 h) (sub_eq_zero.2 h')) (sub_eq_zero.2 h''))
    fin_cases l <;> fin_cases l' <;> first
      | exact absurd rfl hl | exact hxy | exact hxz | exact hxw | exact hyz | exact hyw
      | exact hzw | exact hxy.symm | exact hxz.symm | exact hxw.symm | exact hyz.symm
      | exact hyw.symm | exact hzw.symm
  · exact n9 (fun _ => x) 0 (fun _ => hx) (hone x) ⟨h', h⟩
  · exact n10 ![x, y] 0 (Fin.forall_fin_two.2 ⟨hx, hy⟩) (hd hxy) ⟨sub_eq_zero.2 h, h'⟩
  · exact n11 (fun _ => x) 0 (fun _ => hx) (hone x) h

end Canon.Skein.RibbonTangle
