import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Loops that pass every gate twice

A periodic path that stays in simply connected pieces, changing from one to another only at
isolated times, each time through a path connected gate between the two, gives a loop. If each
gate is passed twice in a period, every homomorphism of the fundamental group to an abelian group
of exponent two kills the loop.

## Main results

* `Canon.map_loop_eq_one_of_twice`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

/-- Away from the whole numbers the floor is locally constant. -/
theorem eventually_floor_sub_eq {t a : ℝ} (h : ∀ k : ℤ, t ≠ a + k) :
    ∀ᶠ s in 𝓝 t, ⌊s - a⌋ = ⌊t - a⌋ := by
  have hne : (⌊t - a⌋ : ℝ) < t - a :=
    (Int.floor_le _).lt_of_ne fun e => h ⌊t - a⌋ (by linarith)
  filter_upwards [(continuous_sub_right a).continuousAt.eventually
    (Ioo_mem_nhds hne (Int.lt_floor_add_one _))] with s hs
  exact Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩

variable {X E G : Type*} [TopologicalSpace X] [PathConnectedSpace X] [CommGroup G] [Fintype E]

/-- A loop through pieces and gates that passes every gate twice is killed by homomorphisms to
abelian groups of exponent two. -/
theorem map_loop_eq_one_of_twice {γ : C(ℝ, X)} {τ : E × Bool → ℝ}
    (hτ : ∀ x y (k l : ℤ), τ x + k = τ y + l → x = y) {v : ℝ → Set X}
    (hv : ∀ t, IsSimplyConnected (v t)) (hmem : ∀ t, γ t ∈ v t) (hper : Function.Periodic v 1)
    {side : E → Bool → Set X} (hside : ∀ e b, IsSimplyConnected (side e b)) {gate : E → Set X}
    (hgate : ∀ e, IsPathConnected (gate e)) (hsub : ∀ e b, gate e ⊆ side e b)
    (hstay : ∀ t, (∀ x (k : ℤ), t ≠ τ x + k) → ∀ᶠ s in 𝓝 t, v s = v t)
    (hpass : ∀ x (k : ℤ), γ (τ x + k) ∈ gate x.1 ∧ ∃ b,
      (∀ᶠ s in 𝓝[<] (τ x + k), v s = side x.1 b) ∧
        ∀ᶠ s in 𝓝[≥] (τ x + k), v s = side x.1 (!b))
    {z : X} (ℓ : Path z z) (hℓ : ∀ t : I, ℓ t = γ t) (hG : ∀ g : G, g * g = 1)
    (φ : FundamentalGroup X z →* G) : φ (FundamentalGroup.fromPath (mk ℓ)) = 1 := by
  classical
  obtain ⟨Φ, hΦ, hval⟩ :=
    exists_pathValue_of_hom φ (fun x => PathConnectedSpace.somePath z x) fun _ => 1
  have hsq : ∀ a b c : G, a * b * (a * c) = b * c := fun a b c => by
    rw [mul_mul_mul_comm, hG, one_mul]
  -- the value of a stretch of the path
  let seg : ∀ a b : ℝ, Path (γ a) (γ b) := fun a b => (Path.segment a b).map γ.continuous
  have hseg : ∀ a b, range (seg a b) ⊆ γ '' uIcc a b := fun a b => by
    rintro _ ⟨t, rfl⟩
    refine ⟨Path.segment a b t, ?_, rfl⟩
    rw [← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self t
  have htrans : ∀ a b c, Φ _ _ (mk (seg a c)) = Φ _ _ (mk (seg b c)) * Φ _ _ (mk (seg a b)) := by
    intro a b c
    rw [← hΦ, ← Path.Homotopic.Quotient.mk_trans]
    congr 1
    refine Path.Homotopic.Quotient.eq.2 ?_
    show ((Path.segment a c).map γ.continuous).Homotopic _
    rw [← Path.map_trans]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨γ, γ.continuous⟩
  -- the value from the chosen point of a piece
  let F : Set X → X → G := fun S x =>
    if h : IsSimplyConnected S ∧ x ∈ S then
      Φ _ _ (mk (h.1.isPathConnected.joinedIn _ h.1.isPathConnected.nonempty.some_mem _
        h.2).somePath)
    else 1
  have hF : ∀ {S : Set X}, IsSimplyConnected S → ∀ {a b : X} (p : Path a b), range p ⊆ S →
      F S b = Φ a b (mk p) * F S a := by
    intro S hS a b p hp
    have ha : a ∈ S := hp ⟨0, p.source⟩
    have hb : b ∈ S := hp ⟨1, p.target⟩
    simp only [F, dif_pos (And.intro hS ha), dif_pos (And.intro hS hb)]
    rw [← hΦ, ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg (Φ _ _) (IsSimplyConnected.mk_eq_mk hS _ _
      (range_subset_iff.2 (JoinedIn.somePath_mem _)) (by
        rw [Path.trans_range]
        exact union_subset (range_subset_iff.2 (JoinedIn.somePath_mem _)) hp))
  -- the value of a gate
  let g : E → G := fun e =>
    F (side e true) (hgate e).nonempty.some * F (side e false) (hgate e).nonempty.some
  have hg : ∀ e b, ∀ q ∈ gate e, F (side e b) q = g e * F (side e (!b)) q := by
    intro e b q hq
    let r := ((hgate e).joinedIn _ (hgate e).nonempty.some_mem _ hq).somePath
    have hr : ∀ b, range r ⊆ side e b := fun b =>
      (range_subset_iff.2 (JoinedIn.somePath_mem _)).trans (hsub e b)
    cases b <;> simp only [g, hF (hside e _) r (hr _), Bool.not_true, Bool.not_false]
    · rw [show ∀ u A B : G, A * B * (u * A) = u * B * (A * A) by intros; ac_rfl, hG, mul_one]
    · rw [show ∀ u A B : G, A * B * (u * B) = u * A * (B * B) by intros; ac_rfl, hG, mul_one]
  -- a function of the time that does not change
  let P : ℝ → G := fun t => ∏ x : E × Bool, g x.1 ^ ⌊t - τ x⌋
  let H : ℝ → G := fun t => Φ _ _ (mk (seg 0 t)) * F (v t) (γ t) * P t
  have hstep : ∀ t s (S : Set X), IsSimplyConnected S → γ '' uIcc t s ⊆ S →
      Φ _ _ (mk (seg 0 s)) * F S (γ s) = Φ _ _ (mk (seg 0 t)) * F S (γ t) := fun t s S hS h => by
    rw [htrans 0 t s, hF hS (seg t s) ((hseg t s).trans h), hsq]
  have hP : ∀ t (y : E × Bool), (∀ k : ℤ, t ≠ τ y + k) →
      ∀ᶠ s in 𝓝 t, ⌊s - τ y⌋ = ⌊t - τ y⌋ := fun t y h => eventually_floor_sub_eq h
  have hH : IsLocallyConstant H := by
    refine (IsLocallyConstant.iff_eventually_eq H).2 fun t => ?_
    by_cases h : ∀ x (k : ℤ), t ≠ τ x + k
    · obtain ⟨ε, hε, hball⟩ :=
        Metric.eventually_nhds_iff_ball.1 ((hstay t h).and (eventually_all.2 fun y => hP t y (h y)))
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      have hsub' : uIcc t s ⊆ Metric.ball t ε :=
        (convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hs
      have e := hstep t s (v t) (hv t)
        (image_subset_iff.2 fun u hu => (hball u (hsub' hu)).1 ▸ hmem u)
      simp only [H, P, (hball s hs).1, (hball s hs).2, e]
    · push Not at h
      obtain ⟨x, k, rfl⟩ := h
      obtain ⟨hq, b, hl, hr⟩ := hpass x k
      have hbig : ∀ᶠ s in 𝓝 (τ x + k), ∀ y, y ≠ x → ⌊s - τ y⌋ = ⌊τ x + k - τ y⌋ := by
        refine eventually_all.2 fun y => ?_
        rcases eq_or_ne y x with rfl | hy
        · exact Eventually.of_forall fun _ h => absurd rfl h
        · exact (hP _ y fun l e => hy (hτ x y k l e).symm).mono fun _ e _ => e
      have ht : v (τ x + k) = side x.1 (!b) := hr.self_of_nhdsWithin self_mem_Ici
      rw [eventually_nhdsWithin_iff] at hl hr
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hl.and hr).and hbig)
      filter_upwards [Metric.ball_mem_nhds _ (lt_min hε zero_lt_one)] with s hs'
      have hs : s ∈ Metric.ball (τ x + k) ε := Metric.ball_subset_ball (min_le_left _ _) hs'
      have hs1 : |s - (τ x + k)| < 1 :=
        Real.dist_eq s _ ▸ (Metric.mem_ball.1 hs').trans_le (min_le_right _ _)
      have hsub' : uIcc (τ x + k) s ⊆ Metric.ball (τ x + k) ε :=
        (convex_ball _ ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hs
      obtain ⟨h1, h2⟩ := abs_lt.1 hs1
      rcases lt_or_ge s (τ x + k) with hlt | hge
      · have e := hstep (τ x + k) s (side x.1 b) (hside _ _) (image_subset_iff.2 fun u hu => by
          rw [uIcc_of_ge hlt.le] at hu
          rcases hu.2.lt_or_eq with h' | rfl
          · exact ((hball u (hsub' (uIcc_of_ge hlt.le ▸ hu))).1.1 h') ▸ hmem u
          · exact hsub _ _ hq)
        have hfl : ⌊s - τ x⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
          push_cast; linarith⟩
        have hfl' : ⌊τ x + (k : ℝ) - τ x⌋ = k := by simp
        simp only [H, (hball s hs).1.1 hlt, e, ht, hg _ b _ hq]
        simp only [P, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), hfl, hfl',
          zpow_sub_one]
        rw [Finset.prod_congr rfl fun y hy => by rw [(hball s hs).2 y (Finset.ne_of_mem_erase hy)]]
        rw [show (g x.1)⁻¹ = g x.1 from inv_eq_of_mul_eq_one_left (hG _)]
        ac_nf
        rw [← mul_assoc, hG, one_mul]
      · have e := hstep (τ x + k) s (side x.1 (!b)) (hside _ _) (image_subset_iff.2 fun u hu => by
          rw [uIcc_of_le hge] at hu
          exact ((hball u (hsub' (uIcc_of_le hge ▸ hu))).1.2 hu.1) ▸ hmem u)
        have hfl : ⌊s - τ x⌋ = ⌊τ x + (k : ℝ) - τ x⌋ := by
          rw [add_sub_cancel_left, Int.floor_intCast]
          exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        simp only [H, (hball s hs).1.2 hge, ht, e]
        congr 1
        refine Finset.prod_congr rfl fun y _ => ?_
        rcases eq_or_ne y x with rfl | hy
        · rw [hfl]
        · rw [(hball s hs).2 y hy]
  -- a period
  have h10 : H 1 = H 0 := hH.apply_eq_of_preconnectedSpace 1 0
  have hz0 : γ 0 = z := by simpa using (hℓ 0).symm
  have hz1 : γ 1 = z := by simpa using (hℓ 1).symm
  have hP1 : P 1 = P 0 := by
    have : ∀ x : E × Bool, g x.1 ^ ⌊(1 : ℝ) - τ x⌋ = g x.1 * g x.1 ^ ⌊(0 : ℝ) - τ x⌋ := fun x => by
      rw [show (1 : ℝ) - τ x = 0 - τ x + 1 by ring, Int.floor_add_one, zpow_add_one, mul_comm]
    simp only [P, this]
    simp only [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_bool, hG,
      Finset.prod_const_one, one_mul]
  have hF1 : F (v 1) (γ 1) = F (v 0) (γ 0) := by
    have h1 := hper 0
    rw [zero_add] at h1
    rw [h1, hz1, hz0]
  have h00 : Φ _ _ (mk (seg 0 0)) = 1 := by
    have := htrans 0 0 0
    exact left_eq_mul.1 this
  simp only [H, hP1, hF1, h00] at h10
  replace h10 := mul_right_cancel (mul_right_cancel h10)
  have hcast : ∀ {a b : X} (p : Path a b) (ha : a = z) (hb : b = z),
      Φ a b (mk p) = Φ z z (mk (p.cast ha.symm hb.symm)) := by
    rintro a b p rfl rfl; rfl
  rw [hcast (seg 0 1) hz0 hz1, show (seg 0 1).cast hz0.symm hz1.symm = ℓ from
    Path.ext (funext fun t => by simp [seg, hℓ, AffineMap.lineMap_apply_ring]), hval] at h10
  rw [← h10, one_mul, inv_one, mul_one]
  have hconj : ∀ p q : FundamentalGroup X z,
      φ q = φ (FundamentalGroup.fromPath ((p.toPath.trans q.toPath).trans p.toPath.symm)) :=
    fun p q => by
      rw [show FundamentalGroup.fromPath ((p.toPath.trans q.toPath).trans p.toPath.symm) =
        p⁻¹ * (q * p) from rfl]
      simp only [map_mul, map_inv, inv_mul_cancel_left, mul_comm (φ q)]
  exact hconj (FundamentalGroup.fromPath (mk (PathConnectedSpace.somePath z z))) _

end Canon

end
