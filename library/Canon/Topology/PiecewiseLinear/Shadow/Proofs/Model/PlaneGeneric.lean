/-
Points of the plane in general position for drawing a graph.
-/
import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# General position in the plane

Finitely many points of the plane, each to be chosen in a given open set, may be chosen so that no
three lie on a line and no three of the lines through disjoint pairs of them pass through one
point.

## Main definitions and results

* `HandleCalculus.Shadow.OnPlaneLine`: points on a line.
* `HandleCalculus.Shadow.IsGenericPlane`: general position.
* `HandleCalculus.Shadow.exists_isGenericPlane`: general position can be reached.
-/

noncomputable section

open Set Function Topology Filter
open Canon.Link (planeCross)

namespace HandleCalculus.Shadow

/-- The point `x` is on the line through `a` and `b`. -/
def OnPlaneLine (a b x : ℝ × ℝ) : Prop := planeCross (b - a) (x - a) = 0

variable {a b c d x y : ℝ × ℝ}

/-- The determinant is antisymmetric. -/
theorem planeCross_comm (u v : ℝ × ℝ) : planeCross u v = -planeCross v u := by
  simp only [planeCross]
  ring

/-- Vectors with vanishing determinant are proportional. -/
theorem exists_smul_of_planeCross_eq_zero {u v : ℝ × ℝ} (hu : u ≠ 0) (h : planeCross u v = 0) :
    ∃ s : ℝ, v = s • u := by
  obtain ⟨p, q⟩ := u
  obtain ⟨p', q'⟩ := v
  simp only [planeCross] at h
  by_cases hp : p = 0
  · subst hp
    have hq : q ≠ 0 := fun hq => hu (by simp [hq])
    refine ⟨q' / q, Prod.ext ?_ ?_⟩ <;> simp_all
  · refine ⟨p' / p, Prod.ext ?_ ?_⟩ <;> simp <;> field_simp
    linarith

/-- A line is given by its points in either order. -/
theorem onPlaneLine_swap : OnPlaneLine a b x ↔ OnPlaneLine b a x := by
  simp only [OnPlaneLine, planeCross, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

/-- The third point and the second may be exchanged. -/
theorem onPlaneLine_rotate : OnPlaneLine a b x ↔ OnPlaneLine a x b := by
  rw [OnPlaneLine, OnPlaneLine, planeCross_comm, neg_eq_zero]

/-- The line through two points of a line is that line. -/
theorem OnPlaneLine.trans (hxy : x ≠ y) (hx : OnPlaneLine a b x) (hy : OnPlaneLine a b y)
    (hc : OnPlaneLine x y c) : OnPlaneLine a b c := by
  by_cases hab : b - a = 0
  · simp [OnPlaneLine, planeCross, hab]
  obtain ⟨s, hs⟩ := exists_smul_of_planeCross_eq_zero hab hx
  obtain ⟨t, ht⟩ := exists_smul_of_planeCross_eq_zero hab hy
  obtain ⟨r, hr⟩ := exists_smul_of_planeCross_eq_zero (sub_ne_zero.2 (Ne.symm hxy)) hc
  rw [OnPlaneLine, show c - a = ((s : ℝ) + r * (t - s)) • (b - a) by
    linear_combination (norm := module) hr + r • ht + (1 - r) • hs]
  simp [planeCross]
  ring

/-- An open set is not covered by a line. -/
theorem exists_notMem_planeLine {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hab : a ≠ b) : ∃ z ∈ U, ¬ OnPlaneLine a b z := by
  obtain ⟨z, hz⟩ := hne
  by_contra h
  push Not at h
  set u := b - a with hu
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • (-u.2, u.1) ∈ U :=
    ((Continuous.tendsto' (by fun_prop) 0 z (by simp)).eventually (hU.mem_nhds hz)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, htU, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := h _ hz
  have h2 := h _ htU
  simp only [OnPlaneLine, ← hu, planeCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have h3 : t * (u.1 * u.1 + u.2 * u.2) = 0 := by linarith
  have h4 : u.1 * u.1 + u.2 * u.2 = 0 := (mul_eq_zero.1 h3).resolve_left (ne_of_gt ht)
  exact hab.symm (sub_eq_zero.1 (show u = 0 by
    refine Prod.ext ?_ ?_ <;> simp <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]))

/-- The lines are closed. -/
theorem isClosed_planeLine (a b : ℝ × ℝ) : IsClosed {z | OnPlaneLine a b z} :=
  isClosed_eq (by unfold planeCross; fun_prop) continuous_const

/-- An open set is not covered by finitely many lines. -/
theorem exists_notMem_planeLines {L : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hL : L.Finite)
    (hne' : ∀ l ∈ L, l.1 ≠ l.2) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ l ∈ L, ¬ OnPlaneLine l.1 l.2 z := by
  induction L, hL using Set.Finite.induction_on generalizing U with
  | empty => exact hne.imp fun z hz => ⟨hz, by simp⟩
  | @insert l L hl hL ih =>
    obtain ⟨z, hz, hzl⟩ := exists_notMem_planeLine hU hne (hne' l (mem_insert _ _))
    obtain ⟨w, ⟨hw, hwl⟩, hwL⟩ := ih (fun m hm => hne' m (mem_insert_of_mem _ hm))
      (hU.sdiff (isClosed_planeLine l.1 l.2)) ⟨z, hz, hzl⟩
    exact ⟨w, hw, forall_mem_insert.2 ⟨hwl, hwL⟩⟩

/-- No two of the points coincide, no three are on a line and no three lines through disjoint
pairs of them meet in one point. -/
structure IsGenericPlane {α : Type*} (V : Finset α) (q : α → ℝ × ℝ) : Prop where
  injOn : InjOn q V
  no_three : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c →
    ¬ OnPlaneLine (q a) (q b) (q c)
  no_triple : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, ∀ e ∈ V, ∀ f ∈ V,
    [a, b, c, d, e, f].Nodup → ∀ x, OnPlaneLine (q a) (q b) x → OnPlaneLine (q c) (q d) x →
      ¬ OnPlaneLine (q e) (q f) x

/-- Finitely many points may be chosen in general position in given open sets. -/
theorem exists_isGenericPlane {α : Type*} (V : Finset α) (U : α → Set (ℝ × ℝ))
    (hU : ∀ a ∈ V, IsOpen (U a)) (hne : ∀ a ∈ V, (U a).Nonempty) :
    ∃ q : α → ℝ × ℝ, (∀ a ∈ V, q a ∈ U a) ∧ IsGenericPlane V q := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, ⟨by simp, by simp, by simp⟩⟩
  | @insert n V hn ih =>
    obtain ⟨q, hqU, hq⟩ := ih (fun a ha => hU a (Finset.mem_insert_of_mem ha))
      fun a ha => hne a (Finset.mem_insert_of_mem ha)
    let L₁ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (fun b => (q b, q b + (1, 0))) '' V
    let L₂ : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      {l | ∃ b ∈ V, ∃ c ∈ V, b ≠ c ∧ l = (q b, q c)}
    let L₃ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {l | ∃ b ∈ V, ∃ c ∈ V, ∃ d ∈ V, ∃ e ∈ V, ∃ g ∈ V,
      [b, c, d, e, g].Nodup ∧ l.1 = q g ∧ OnPlaneLine (q b) (q c) l.2 ∧
        OnPlaneLine (q d) (q e) l.2}
    have hL₂ : L₂.Finite := (((V.finite_toSet.prod V.finite_toSet).image
      fun p : α × α => (q p.1, q p.2))).subset fun l ⟨b, hb, c, hc, _, hl⟩ =>
        ⟨(b, c), ⟨hb, hc⟩, hl.symm⟩
    have hL₃ : L₃.Finite := by
      let T := V ×ˢ V ×ˢ V ×ˢ V ×ˢ V
      refine ((T.finite_toSet.biUnion (t := fun p => {l : (ℝ × ℝ) × (ℝ × ℝ) |
        [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2].Nodup ∧ l.1 = q p.2.2.2.2 ∧
          OnPlaneLine (q p.1) (q p.2.1) l.2 ∧ OnPlaneLine (q p.2.2.1) (q p.2.2.2.1) l.2})
        fun p hp => ?_)).subset fun l ⟨b, hb, c, hc, d, hd, e, he, g, hg, hl⟩ =>
          mem_iUnion₂.2 ⟨(b, c, d, e, g), by simp [T, hb, hc, hd, he, hg], hl⟩
      refine (Set.Subsingleton.finite fun l hl m hm => Prod.ext (hl.2.1.trans hm.2.1.symm) ?_)
      by_contra hlm
      obtain ⟨b, c, d, e, g⟩ := p
      simp only [T, Finset.coe_product, mem_prod, Finset.mem_coe] at hp
      obtain ⟨hnd, -, h1, h2⟩ := hl
      obtain ⟨-, -, h3, h4⟩ := hm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      -- otherwise `d` would be on the line through `b` and `c`
      have hde : q e - q d ≠ 0 := sub_ne_zero.2 fun h =>
        hnd.2.2.1.1 (hq.injOn hp.2.2.1 hp.2.2.2.1 h.symm)
      obtain ⟨s, hs⟩ := exists_smul_of_planeCross_eq_zero hde h2
      obtain ⟨t, ht⟩ := exists_smul_of_planeCross_eq_zero hde h4
      have hd : OnPlaneLine l.2 m.2 (q d) := by
        rw [OnPlaneLine, show m.2 - l.2 = (t - s) • (q e - q d) by
          linear_combination (norm := module) ht - hs,
          show q d - l.2 = (-s) • (q e - q d) by linear_combination (norm := module) -hs]
        simp [planeCross]
        ring
      exact hq.no_three b hp.1 c hp.2.1 d hp.2.2.1 hnd.1.1 hnd.1.2.1 hnd.2.1.1
        (OnPlaneLine.trans hlm h1 h3 hd)
    obtain ⟨z, hzU, hz⟩ := exists_notMem_planeLines
      (((V.finite_toSet.image fun b => (q b, q b + (1, 0))).union hL₂).union hL₃)
      (L := L₁ ∪ L₂ ∪ L₃)
      (by
        rintro l ((⟨b, -, rfl⟩ | ⟨b, hb, c, hc, hbc, rfl⟩) |
          ⟨b, hb, c, hc, d, -, e, -, g, hg, hnd, hl, h1, -⟩)
        · simp
        · exact fun h => hbc (hq.injOn hb hc h)
        · intro h
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          exact hq.no_three b hb c hc g hg hnd.1.1 hnd.1.2.2.2 hnd.2.1.2.2 (hl ▸ h ▸ h1))
      (hU n (Finset.mem_insert_self _ _)) (hne n (Finset.mem_insert_self _ _))
    set q' := update q n z with hq'
    have hold : ∀ b ∈ V, q' b = q b := fun b hb => update_of_ne (fun h : b = n => hn (h ▸ hb)) _ _
    have hnew : q' n = z := update_self _ _ _
    have hpt : ∀ b ∈ V, q' b ≠ z := fun b hb h => by
      rw [hold b hb] at h
      exact hz _ (Or.inl (Or.inl ⟨b, hb, rfl⟩)) (by simp [OnPlaneLine, planeCross, h])
    have hline : ∀ b ∈ V, ∀ c ∈ V, b ≠ c → ¬ OnPlaneLine (q' b) (q' c) z := fun b hb c hc hbc =>
      by
        rw [hold b hb, hold c hc]
        exact hz _ (Or.inl (Or.inr ⟨b, hb, c, hc, hbc, rfl⟩))
    have htri : ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, ∀ e ∈ V, ∀ g ∈ V, [b, c, d, e, g].Nodup → ∀ x,
        OnPlaneLine (q' b) (q' c) x → OnPlaneLine (q' d) (q' e) x →
          ¬ OnPlaneLine (q' g) z x := fun b hb c hc d hd e he g hg hnd x h1 h2 h3 => by
      rw [hold b hb, hold c hc] at h1
      rw [hold d hd, hold e he] at h2
      rw [hold g hg] at h3
      exact hz (q g, x) (Or.inr ⟨b, hb, c, hc, d, hd, e, he, g, hg, hnd, rfl, h1, h2⟩)
        (onPlaneLine_rotate.1 h3)
    refine ⟨q', fun a ha => ?_, ⟨?_, ?_, ?_⟩⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · rwa [hnew]
      · rw [hold a ha]
        exact hqU a ha
    · intro a ha b hb h
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact absurd (h.symm.trans hnew) (hpt b hb)
      · exact absurd (h.trans hnew) (hpt a ha)
      · exact hq.injOn ha hb (by rw [← hold a ha, ← hold b hb, h])
    · intro a ha b hb c hc hab hac hbc h
      rcases Finset.mem_insert.1 hc with rfl | hc'
      · rw [hnew] at h
        exact hline a (Finset.mem_of_mem_insert_of_ne ha hac) b
          (Finset.mem_of_mem_insert_of_ne hb hbc) hab h
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · rw [hnew, onPlaneLine_rotate] at h
        exact hline a (Finset.mem_of_mem_insert_of_ne ha hab) c hc' hac h
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · rw [hnew, onPlaneLine_swap, onPlaneLine_rotate] at h
        exact hline b hb' c hc' hbc h
      · rw [hold a ha', hold b hb', hold c hc'] at h
        exact hq.no_three a ha' b hb' c hc' hab hac hbc h
    · intro a ha b hb c hc d hd e he f hf hnd x h1 h2 h3
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      simp only [Finset.mem_insert] at ha hb hc hd he hf
      rcases hf with rfl | hf
      · rw [hnew] at h3
        exact htri a (by grind) b (by grind) c (by grind) d (by grind) e (by grind) (by simp; grind)
          x h1 h2 h3
      rcases he with rfl | he
      · rw [hnew, onPlaneLine_swap] at h3
        exact htri a (by grind) b (by grind) c (by grind) d (by grind) f hf (by simp; grind)
          x h1 h2 h3
      rcases hd with rfl | hd
      · rw [hnew] at h2
        exact htri a (by grind) b (by grind) e he f hf c (by grind) (by simp; grind) x h1 h3 h2
      rcases hc with rfl | hc
      · rw [hnew, onPlaneLine_swap] at h2
        exact htri a (by grind) b (by grind) e he f hf d hd (by simp; grind) x h1 h3 h2
      rcases hb with rfl | hb
      · rw [hnew] at h1
        exact htri c hc d hd e he f hf a (by grind) (by simp; grind) x h2 h3 h1
      rcases ha with rfl | ha
      · rw [hnew, onPlaneLine_swap] at h1
        exact htri c hc d hd e he f hf b hb (by simp; grind) x h2 h3 h1
      rw [hold a ha, hold b hb] at h1
      rw [hold c hc, hold d hd] at h2
      rw [hold e he, hold f hf] at h3
      exact hq.no_triple a ha b hb c hc d hd e he f hf (by simp; grind) x h1 h2 h3

end HandleCalculus.Shadow
