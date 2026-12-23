import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Chains of squares

A connected space made of finitely many squares, each upright side of which is glued to one upright
side of another square, is the cylinder over a circle or has a strip twisted with period one above
it.

## Main results

* `Canon.exists_cylinder_or_twistedStrip`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- A connected space covered by finitely many squares that meet only along upright sides, glued in
pairs, is the cylinder or is covered by the twisted strip, upright segments going to upright
segments. -/
theorem exists_cylinder_or_twistedStrip {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [Finite ι] (φ : ι → C(I × I, X)) (hinj : ∀ i, Injective (φ i))
    (hcover : ∀ x, ∃ i z, φ i z = x) (π : Equiv.Perm (ι × Bool)) (hπ : ∀ p, π (π p) = p)
    (hne : ∀ p, π p ≠ p)
    (hglue : ∀ p : ι × Bool, ∃ d : Bool, ∀ s : I,
      φ p.1 (cond p.2 1 0, s) = φ (π p).1 (cond (π p).2 1 0, cond d (unitInterval.symm s) s))
    (hmeet : ∀ i j z w, φ i z = φ j w → (i = j ∧ z = w) ∨
      ∃ b b' : Bool, z.1 = cond b 1 0 ∧ π (i, b) = (j, b') ∧ w.1 = cond b' 1 0) :
    (∃ Φ : Circle × I ≃ₜ X, ∀ i x, ∃ (θ : Circle) (d : Bool), ∀ s,
        φ i (x, s) = Φ (θ, cond d (unitInterval.symm s) s)) ∨
      ∃ T : C(ℝ × I, X), Surjective T ∧ IsLocalHomeomorph T ∧
        (∀ p q, T p = T q ↔
          ∃ k : ℤ, q.1 = p.1 + k ∧ q.2 = if Even k then p.2 else unitInterval.symm p.2) ∧
        ∀ i x, ∃ (θ : ℝ) (d : Bool), ∀ s, φ i (x, s) = T (θ, cond d (unitInterval.symm s) s) := by
  classical
  choose e he using hglue
  -- the walk through the squares
  let nx : Equiv.Perm (ι × Bool × Bool) :=
    { toFun := fun q => ((π (q.1, q.2.1)).1, !(π (q.1, q.2.1)).2, xor (e (q.1, q.2.1)) q.2.2)
      invFun := fun q => ((π (q.1, !q.2.1)).1, (π (q.1, !q.2.1)).2,
        xor (e (π (q.1, !q.2.1))) q.2.2)
      left_inv := fun ⟨i, b, d⟩ => by simp [hπ]
      right_inv := fun ⟨i, b, d⟩ => by simp [hπ] }
  obtain ⟨i₀⟩ : Nonempty ι := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact ⟨(hcover x).choose⟩
  let st : ℤ → ι × Bool × Bool := fun k => (nx ^ k) (i₀, true, false)
  let p : ℤ → ι × Bool := fun k => ((st k).1, (st k).2.1)
  have hst : ∀ k, st (k + 1) = nx (st k) := fun k => by
    simp only [st, zpow_add, zpow_one, ← Equiv.Perm.mul_apply]
    rw [(Commute.refl nx).zpow_left k]
  have hnext : ∀ k, π (p k) = ((p (k + 1)).1, !(p (k + 1)).2) := fun k => by
    simp [p, hst, nx]
  have hprev : ∀ k, π ((p k).1, !(p k).2) = p (k - 1) := fun k => by
    rw [← hπ (p (k - 1)), hnext, sub_add_cancel]
  have hstep : ∀ {a c}, p a = p c → p (a + 1) = p (c + 1) ∧ p (a - 1) = p (c - 1) := by
    intro a c h
    refine ⟨?_, by rw [← hprev a, ← hprev c, h]⟩
    have h' := (hnext a).symm.trans ((congrArg π h).trans (hnext c))
    exact Prod.ext (Prod.mk.inj h').1 (by simpa using (Prod.mk.inj h').2)
  have hshift : ∀ {a c}, p a = p c → ∀ n : ℤ, p (a + n) = p (c + n) := by
    intro a c h n
    induction n using Int.induction_on with
    | zero => simpa using h
    | succ n ih => simpa [add_assoc] using (hstep ih).1
    | pred n ih => simpa [add_sub] using (hstep ih).2
  -- it never comes back in the other direction
  have hrev : ∀ a c, p a ≠ ((p c).1, !(p c).2) := by
    intro a c h
    have hshift' : ∀ n : ℕ, p (a + n) = ((p (c - n)).1, !(p (c - n)).2) ∧
        p (a - n) = ((p (c + n)).1, !(p (c + n)).2) := by
      intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        constructor
        · have h1 := hnext (a + n)
          rw [ih.1, hprev] at h1
          push_cast
          rw [← add_assoc, ← sub_sub, h1]
          simp
        · have h1 := hprev (a - n)
          rw [ih.2, Bool.not_not, hnext] at h1
          push_cast
          rw [← sub_sub, ← add_assoc, ← h1]
    obtain ⟨q, hq⟩ : ∃ q, p q = ((p q).1, !(p q).2) ∨ p q = ((p (q + 1)).1, !(p (q + 1)).2) := by
      rcases le_total a c with hac | hac
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hac)
        obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
        · refine ⟨a + m, .inl ?_⟩
          have := (hshift' m).1
          rwa [show c - (m : ℤ) = a + m by push_cast at hn; omega] at this
        · refine ⟨a + m, .inr ?_⟩
          have := (hshift' m).1
          rwa [show c - (m : ℤ) = a + m + 1 by push_cast at hn; omega] at this
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hac)
        obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
        · refine ⟨a - m, .inl ?_⟩
          have := (hshift' m).2
          rwa [show c + (m : ℤ) = a - m by push_cast at hn; omega] at this
        · refine ⟨a - (m + 1 : ℕ), .inr ?_⟩
          have := (hshift' (m + 1)).2
          rwa [show c + ((m + 1 : ℕ) : ℤ) = a - (m + 1 : ℕ) + 1 by push_cast at hn ⊢; omega] at this
    rcases hq with hq | hq
    · simpa using congrArg Prod.snd hq
    · exact hne (p q) ((hnext q).trans hq.symm)
  have hsame : ∀ {a c}, (p a).1 = (p c).1 → p a = p c := by
    intro a c h
    by_contra hcon
    refine hrev a c (Prod.ext h ?_)
    cases ha : (p a).2 <;> cases hc : (p c).2 <;> simp_all [Prod.ext_iff]
  -- its period
  have hex : ∃ n : ℕ, 0 < n ∧ p n = p 0 :=
    ⟨orderOf nx, orderOf_pos nx, by simp [p, st, zpow_natCast, pow_orderOf_eq_one]⟩
  set N := Nat.find hex
  obtain ⟨hN, hpN⟩ : 0 < N ∧ p N = p 0 := Nat.find_spec hex
  have hperiod : ∀ {a c}, p a = p c → ∃ m : ℤ, c = a + m * N := by
    intro a c h
    have h0 : p (c - a) = p 0 := by
      have := hshift h.symm (-a)
      rwa [add_neg_cancel, ← sub_eq_add_neg] at this
    have hN' : ∀ n : ℤ, p (n + N) = p n := fun n => by
      have := hshift hpN n
      rwa [add_comm, zero_add] at this
    have hmul : ∀ (m : ℤ) r, p (r + m * N) = p r := fun m r =>
      (show Periodic p (N : ℤ) from hN').int_mul m r
    have hN0 : (N : ℤ) ≠ 0 := by omega
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (c - a) hN0)
    have hr0 : r = 0 := by
      by_contra hr0
      refine Nat.find_min hex (show r < N by
        have := Int.emod_lt_of_pos (c - a) (show (0 : ℤ) < N by omega); omega)
        ⟨Nat.pos_of_ne_zero hr0, ?_⟩
      rw [← hmul ((c - a) / N) r, ← hr, mul_comm ((c - a) / (N : ℤ)), Int.emod_add_mul_ediv, h0]
    refine ⟨(c - a) / N, ?_⟩
    have := Int.emod_add_mul_ediv (c - a) N
    rw [hr, hr0, mul_comm] at this
    push_cast at this
    linarith
  -- it visits every square
  have hall : ∀ i, ∃ k, (p k).1 = i := by
    set S : Set ι := range fun k => (p k).1
    have hnb : ∀ i ∈ S, ∀ j z w, φ i z = φ j w → j ∈ S := by
      rintro _ ⟨k, rfl⟩ j z w h
      rcases hmeet _ _ _ _ h with ⟨rfl, -⟩ | ⟨b, b', -, hb, -⟩
      · exact ⟨k, rfl⟩
      rcases Bool.eq_or_eq_not b (p k).2 with rfl | rfl
      · exact ⟨k + 1, congrArg Prod.fst ((hnext k).symm.trans hb)⟩
      · exact ⟨k - 1, congrArg Prod.fst ((hprev k).symm.trans hb)⟩
    have hcl : ∀ T : Set ι, IsClosed (⋃ i ∈ T, range (φ i)) := fun T =>
      (Set.toFinite T).isClosed_biUnion fun i _ => (isCompact_range (φ i).continuous).isClosed
    have hU : IsClopen (⋃ i ∈ S, range (φ i)) := by
      refine ⟨hcl S, ?_⟩
      rw [show (⋃ i ∈ S, range (φ i)) = (⋃ i ∈ Sᶜ, range (φ i))ᶜ from ?_]
      · exact (hcl Sᶜ).isOpen_compl
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
      constructor
      · rintro ⟨i, hi, z, rfl⟩ j hj w hw
        exact hj (hnb i hi j z w hw.symm)
      · intro h
        obtain ⟨i, z, rfl⟩ := hcover x
        exact ⟨i, not_not.1 fun hi => h i hi z rfl, z, rfl⟩
    have huniv := hU.eq_univ ⟨φ (p 0).1 (0, 0),
      mem_biUnion (mem_range_self 0) (mem_range_self _)⟩
    intro i
    obtain ⟨j, hj, w, hw⟩ : ∃ j ∈ S, ∃ w, φ j w = φ i (0, 0) := by
      simpa using huniv.ge (mem_univ (φ i (0, 0)))
    exact hnb j hj i w _ hw
  -- the strip along the walk
  let fl : Bool → I → I := fun d s => cond d (unitInterval.symm s) s
  have hflfl : ∀ d d' s, fl d (fl d' s) = fl (xor d d') s := fun d d' s => by
    cases d <;> cases d' <;> simp [fl]
  have hflc : ∀ d, Continuous (fl d) := fun d => by
    cases d
    exacts [continuous_id, unitInterval.continuous_symm]
  have hflinj : ∀ d, Injective (fl d) := fun d => by
    cases d
    exacts [injective_id, unitInterval.symm_bijective.injective]
  let ψ : ℤ → I × I → X := fun k z => φ (p k).1
    (cond (p k).2 z.1 (unitInterval.symm z.1), fl (st k).2.2 z.2)
  have hψc : ∀ k, Continuous (ψ k) := fun k => by
    refine (φ _).continuous.comp (Continuous.prodMk ?_ ((hflc _).comp continuous_snd))
    cases (p k).2
    exacts [unitInterval.continuous_symm.comp continuous_fst, continuous_fst]
  have hψstep : ∀ k s, ψ k (1, s) = ψ (k + 1) (0, s) := fun k s => by
    show φ _ (cond (p k).2 1 (unitInterval.symm 1), fl (st k).2.2 s) =
      φ _ (cond (p (k + 1)).2 0 (unitInterval.symm 0), fl (st (k + 1)).2.2 s)
    rw [show (st (k + 1)).2.2 = xor (e (p k)) (st k).2.2 by rw [hst]; rfl, ← hflfl,
      unitInterval.symm_one, unitInterval.symm_zero, he (p k), hnext k]
    congr 2
    cases (p (k + 1)).2 <;> rfl
  set t := (st N).2.2
  have hψN : ∀ k u s, ψ (k + N) (u, s) = ψ k (u, fl t s) := fun k u s => by
    have htog : ∀ k, st (k + N) = ((st k).1, (st k).2.1, xor (st k).2.2 t) := fun k => by
      induction k using Int.induction_on with
      | zero =>
        have h1 := hpN
        simp only [p, Prod.mk.injEq] at h1
        simp only [zero_add]
        refine Prod.ext h1.1 (Prod.ext h1.2 ?_)
        simp [t, st]
      | succ n ih =>
        rw [add_right_comm, hst, ih, hst]
        simp [nx]
      | pred n ih =>
        apply nx.injective
        rw [← hst, sub_add_eq_add_sub, sub_add_cancel, ih]
        have := hst (-(n : ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [this]
        simp [nx]
    simp only [ψ, p, htog, hflfl]
  let T₀ : ℝ × I → X := fun q =>
    ψ ⌊(N : ℝ) * q.1⌋
      (⟨Int.fract ((N : ℝ) * q.1), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, q.2)
  have hcell : ∀ (k : ℤ) (x : ℝ) (s : I) (hx : (N : ℝ) * x - k ∈ Icc (0 : ℝ) 1),
      T₀ (x, s) = ψ k (⟨_, hx⟩, s) := by
    intro k x s hx
    rcases hx.2.lt_or_eq with hlt | heq
    · have hk : ⌊(N : ℝ) * x⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith⟩
      show ψ ⌊(N : ℝ) * x⌋ (_, s) = _
      simp only [hk, Int.fract]
    · have hk : ⌊(N : ℝ) * x⌋ = k + 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      show ψ ⌊(N : ℝ) * x⌋ (_, s) = _
      rw [show (⟨(N : ℝ) * x - k, hx⟩ : I) = 1 from Subtype.ext heq, hψstep, hk]
      congr 2
      refine Subtype.ext ?_
      show Int.fract ((N : ℝ) * x) = 0
      rw [Int.fract, hk]; push_cast; linarith
  have hTc : Continuous T₀ := continuous_iff_continuousAt.2 fun q => by
    set k := ⌊(N : ℝ) * q.1⌋
    let C : ℤ → Set (ℝ × I) := fun k => {z | (N : ℝ) * z.1 - k ∈ Icc (0 : ℝ) 1}
    have hC : ∀ k, IsClosed (C k) := fun k => isClosed_Icc.preimage (by fun_prop)
    have hTC : ∀ k, ContinuousOn T₀ (C k) := fun k => by
      have h : ContinuousOn (fun z : ℝ × I =>
          ψ k (projIcc (0 : ℝ) 1 zero_le_one ((N : ℝ) * z.1 - k),
          z.2)) (C k) := ((hψc k).comp ((continuous_projIcc.comp (by fun_prop)).prodMk
            continuous_snd)).continuousOn
      exact h.congr fun z hz => by
        show T₀ z = ψ k (projIcc 0 1 _ _, z.2)
        rw [projIcc_of_mem _ hz]
        exact hcell k z.1 z.2 hz
    refine ((hTC (k - 1)).union_of_isClosed (hTC k) (hC _) (hC _)).continuousAt ?_
    have hk : (k : ℝ) ≤ (N : ℝ) * q.1 ∧ (N : ℝ) * q.1 < k + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    filter_upwards [(isOpen_Ioo.preimage
        (show Continuous fun z : ℝ × I => (N : ℝ) * z.1 by fun_prop)
      ).mem_nhds (show (N : ℝ) * q.1 ∈ Ioo ((k : ℝ) - 1) (k + 1) from ⟨by linarith, hk.2⟩)]
      with z hz
    rcases le_total ((N : ℝ) * z.1) k with h | h
    · exact .inl ⟨by push_cast; linarith [hz.1], by push_cast; linarith⟩
    · exact .inr ⟨by linarith, by linarith [hz.2]⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdeck : ∀ (m : ℤ) x s, T₀ (x + m, s) = T₀ (x, if Even m then s else fl t s) := by
    have hone : ∀ x s, T₀ (x + 1, s) = T₀ (x, fl t s) := fun x s => by
      show ψ ⌊(N : ℝ) * (x + 1)⌋ (_, s) = _
      simp only [show (N : ℝ) * (x + 1) = (N : ℝ) * x + ((N : ℕ) : ℤ) by push_cast; ring,
        Int.floor_add_intCast, Int.fract_add_intCast, hψN]
      rfl
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x s
      rw [show x + ((n + 1 : ℤ) : ℝ) = x + (n : ℤ) + 1 by push_cast; ring, hone, ih]
      by_cases hn : Even (n : ℤ)
      · rw [if_pos hn, if_neg (by rw [Int.even_add_one]; exact not_not.2 hn)]
      · rw [if_neg hn, if_pos (Int.even_add_one.2 hn), hflfl, Bool.xor_self]
        rfl
    | pred n ih =>
      intro x s
      have h := hone (x + ((-(n : ℤ) - 1 : ℤ) : ℝ)) (fl t s)
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring, ih,
        hflfl, Bool.xor_self] at h
      rw [show fl false s = s from rfl] at h
      rw [← h]
      have hpar : Even (-(n : ℤ) - 1) ↔ ¬ Even (-(n : ℤ)) := by simp
      by_cases hn : Even (-(n : ℤ))
      · rw [if_pos hn, if_neg (hpar.not.2 (not_not.2 hn))]
      · rw [if_neg hn, if_pos (hpar.2 hn)]
  have hTeq : ∀ a b, T₀ a = T₀ b →
      ∃ m : ℤ, b.1 = a.1 + m ∧ b.2 = if Even m then a.2 else fl t a.2 := by
    rintro ⟨x, s⟩ ⟨y, s'⟩ h
    set k := ⌊(N : ℝ) * x⌋
    set l := ⌊(N : ℝ) * y⌋
    rcases hmeet _ _ _ _ h with ⟨hkl, hzw⟩ | ⟨b, b', hz, hb, hw⟩
    · have hp := hsame hkl
      obtain ⟨m, hm⟩ := hperiod hp
      obtain ⟨hu, hs⟩ := Prod.mk.inj hzw
      rw [← show (p k).2 = (p l).2 from congrArg Prod.snd hp] at hu
      have hu' : Int.fract ((N : ℝ) * x) = Int.fract ((N : ℝ) * y) := by
        have := (show Injective (fun u : I => cond (p k).2 u (unitInterval.symm u)) by
          cases (p k).2
          exacts [unitInterval.symm_bijective.injective, injective_id]) hu
        exact congrArg Subtype.val this
      have hy : y = x + m := by
        have hm' : (l : ℝ) = k + m * N := by exact_mod_cast hm
        simp only [Int.fract] at hu'
        refine mul_left_cancel₀ hN'.ne' ?_
        rw [mul_add, mul_comm (N : ℝ) (m : ℝ)]
        linarith
      subst hy
      refine ⟨m, rfl, ?_⟩
      have h' : T₀ (x, s) = T₀ (x, if Even m then s' else fl t s') := h.trans (hdeck m x s')
      have hs' : s = if Even m then s' else fl t s' := hflinj _ (congrArg Prod.snd (hinj _ h'))
      rw [hs']
      by_cases hm' : Even m <;> simp [hm', hflfl, fl]
    · exfalso
      have hlt : ∀ x : ℝ, (⟨Int.fract ((N : ℝ) * x), Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩ : I) ≠ 1 := fun x hx =>
        (Int.fract_lt_one ((N : ℝ) * x)).ne (congrArg Subtype.val hx)
      have hexit : ∀ (c b : Bool) (u : I), u ≠ 1 →
          cond c u (unitInterval.symm u) = cond b 1 0 → b = !c := by
        rintro (_ | _) (_ | _) u hu h <;> first | rfl | exact absurd h hu | skip
        exact absurd (unitInterval.symm_bijective.injective (h.trans unitInterval.symm_one.symm)) hu
      obtain rfl : b = !(p k).2 := hexit _ _ _ (hlt x) hz
      have hpl : p (k - 1) = ((p l).1, b') := (hprev k).symm.trans hb
      have hpl' : p (k - 1) = p l := hsame (by rw [hpl])
      obtain rfl : b' = (p l).2 := (Prod.mk.inj (hpl.symm.trans hpl')).2
      exact absurd (hexit (p l).2 (p l).2 _ (hlt y) hw).symm (Bool.not_ne_self _)
  have hfibre : ∀ i x, ∃ (θ : ℝ) (d : Bool), ∀ s, φ i (x, s) = T₀ (θ, fl d s) := by
    intro i x
    obtain ⟨k, rfl⟩ := hall i
    set u := cond (p k).2 x (unitInterval.symm x) with hu
    refine ⟨((k : ℝ) + u) / N, (st k).2.2, fun s => ?_⟩
    have hθ : (N : ℝ) * (((k : ℝ) + u) / N) - k = u := by
      rw [mul_div_cancel₀ _ hN'.ne', add_sub_cancel_left]
    rw [hcell k _ _ (by rw [hθ]; exact u.2)]
    show φ (p k).1 (x, s) = φ _ (_, fl _ (fl _ s))
    rw [hflfl, Bool.xor_self]
    refine congrArg (φ _) (Prod.ext ?_ rfl)
    have hcc : ∀ c : Bool, cond c (cond c x (unitInterval.symm x))
        (unitInterval.symm (cond c x (unitInterval.symm x))) = x := by rintro (_ | _) <;> simp
    have hv : ∀ v : I, v = u → x = cond (p k).2 v (unitInterval.symm v) := by
      rintro v rfl
      exact (hcc _).symm
    exact hv _ (Subtype.ext hθ)
  have hsurj : Surjective T₀ := fun y => by
    obtain ⟨i, ⟨x, s⟩, rfl⟩ := hcover y
    obtain ⟨θ, d, h⟩ := hfibre i x
    exact ⟨_, (h s).symm⟩
  cases ht : t
  · -- no twist
    left
    have hper : ∀ (m : ℤ) x s, T₀ (x + m, s) = T₀ (x, s) := fun m x s => by
      rw [hdeck]; split_ifs <;> simp [fl, ht]
    let F : Circle × I → X := fun q => T₀ (Complex.arg (q.1 : ℂ) / (2 * Real.pi), q.2)
    have hF : ∀ x s, F (Circle.exp (2 * Real.pi * x), s) = T₀ (x, s) := fun x s => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * x)))
      show T₀ (Complex.arg (Circle.exp (2 * Real.pi * x) : ℂ) / (2 * Real.pi), s) = _
      rw [hm, show (2 * Real.pi * x + m * (2 * Real.pi)) / (2 * Real.pi) = x + m by field_simp,
        hper]
    have hlift : ∀ u : Circle, ∃ x : ℝ, Circle.exp (2 * Real.pi * x) = u := fun u => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      exact ⟨x / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
    have hFc : Continuous F := by
      have hq : IsQuotientMap (Prod.map (fun x => Circle.exp (2 * Real.pi * x)) id :
          ℝ × I → Circle × I) :=
        ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
          (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap).prodMap
            IsOpenMap.id).isQuotientMap (by fun_prop)
          (Surjective.prodMap hlift surjective_id)
      rw [hq.continuous_iff]
      exact hTc.congr fun q => (hF q.1 q.2).symm
    have hFb : Bijective F := by
      refine ⟨fun a b h => ?_, fun y => ?_⟩
      · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := And.intro (hlift a.1) (hlift b.1)
        rw [show a = (_, a.2) from Prod.ext hx.symm rfl,
          show b = (_, b.2) from Prod.ext hy.symm rfl,
          hF, hF] at h
        obtain ⟨m, hm, hs⟩ := hTeq _ _ h
        refine Prod.ext ?_ ?_
        · rw [← hx, ← hy, show y = x + m from hm]
          exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩
        · rw [show b.2 = _ from hs]; split_ifs <;> simp [fl, ht]
      · obtain ⟨⟨x, s⟩, rfl⟩ := hsurj y
        exact ⟨_, hF x s⟩
    refine ⟨(show Continuous (Equiv.ofBijective F hFb) from hFc).homeoOfEquivCompactToT2,
      fun i x => ?_⟩
    obtain ⟨θ, d, h⟩ := hfibre i x
    exact ⟨Circle.exp (2 * Real.pi * θ), d, fun s => (h s).trans (hF θ _).symm⟩
  · -- one twist
    right
    have hiff : ∀ a b, T₀ a = T₀ b ↔
        ∃ m : ℤ, b.1 = a.1 + m ∧ b.2 = if Even m then a.2 else unitInterval.symm a.2 := by
      refine fun a b => ⟨fun h => ?_, fun ⟨m, h1, h2⟩ => ?_⟩
      · simpa only [fl, ht, cond_true] using hTeq a b h
      · rw [show b = (a.1 + m, b.2) from Prod.ext h1 rfl, hdeck, h2]
        by_cases hm : Even m <;> simp [hm, fl, ht]
    have hopen : IsOpenMap T₀ := fun U hU => by
      have hpre : IsOpen (T₀ ⁻¹' (T₀ '' U)) := by
        have : T₀ ⁻¹' (T₀ '' U) = ⋃ m : ℤ, (fun a : ℝ × I =>
            (a.1 + (m : ℝ), if Even m then a.2 else unitInterval.symm a.2)) ⁻¹' U := by
          ext a
          simp only [mem_preimage, mem_image, mem_iUnion]
          constructor
          · rintro ⟨b, hb, hba⟩
            obtain ⟨m, h1, h2⟩ := (hiff a b).1 hba.symm
            exact ⟨m, by rwa [← h1, ← h2]⟩
          · rintro ⟨m, hm⟩
            exact ⟨_, hm, ((hiff _ _).2 ⟨m, rfl, rfl⟩).symm⟩
        rw [this]
        refine isOpen_iUnion fun m => hU.preimage ?_
        split_ifs <;> fun_prop
      have : CompactSpace (Icc (0 : ℝ) 1 ×ˢ (univ : Set I) : Set (ℝ × I)) :=
        isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_univ)
      let r : (Icc (0 : ℝ) 1 ×ˢ (univ : Set I) : Set (ℝ × I)) → X := fun a => T₀ a
      have hrc : Continuous r := hTc.comp continuous_subtype_val
      have hrs : Surjective r := fun y => by
        obtain ⟨⟨x, s⟩, rfl⟩ := hsurj y
        refine ⟨⟨(Int.fract x, if Even ⌊x⌋ then s else fl t s),
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_univ _⟩, ?_⟩
        show T₀ (Int.fract x, _) = T₀ (x, s)
        rw [← hdeck, Int.fract_add_floor]
      rw [← (hrc.isClosedMap.isQuotientMap hrc hrs).isOpen_preimage]
      exact hpre.preimage continuous_subtype_val
    refine ⟨⟨T₀, hTc⟩, hsurj, ?_, hiff, hfibre⟩
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
    have hV : IsOpen {b : ℝ × I | b.1 ∈ Ioo (a.1 - 1 / 4) (a.1 + 1 / 4)} :=
      isOpen_Ioo.preimage continuous_fst
    refine ⟨_, hV.mem_nhds (by simp), IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hTc.comp continuous_subtype_val) (fun b c h => ?_)
      (hopen.comp hV.isOpenMap_subtype_val)⟩
    obtain ⟨m, h1, h2⟩ := (hiff _ _).1 h
    have hb := b.2; have hc := c.2
    simp only [mem_ofPred_eq, mem_Ioo] at hb hc
    have hm : m = 0 := by
      have h3 : ((m : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
      have h4 : ((-1 : ℤ) : ℝ) < (m : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 h3; have := Int.cast_lt.1 h4; omega
    subst hm
    simp only [Int.cast_zero, add_zero, Even.zero, if_true] at h1 h2
    exact Subtype.ext (Prod.ext h1.symm h2.symm)

end Canon
