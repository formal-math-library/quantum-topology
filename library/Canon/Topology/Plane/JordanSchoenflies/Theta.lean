import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Glue

lemma arc_ne {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : a ≠ b := by
  obtain ⟨γ, -, hi, -, h0, h1⟩ := h
  intro hab
  have : (0 : unitInterval) = 1 := hi (by rw [h0, h1, hab])
  exact absurd (congrArg Subtype.val this) (by norm_num)

lemma arc_mem {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : a ∈ P ∧ b ∈ P := by
  obtain ⟨γ, -, -, rfl, h0, h1⟩ := h
  exact ⟨⟨0, h0⟩, ⟨1, h1⟩⟩

lemma arc_compact {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : IsCompact P := by
  obtain ⟨γ, hc, -, rfl, -⟩ := h
  exact isCompact_range hc

lemma arc_connected {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : IsConnected P := by
  obtain ⟨γ, hc, -, rfl, -⟩ := h
  exact isConnected_range hc

lemma arc_other {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : ∃ z ∈ P, z ≠ a ∧ z ≠ b := by
  obtain ⟨γ, -, hi, rfl, h0, h1⟩ := h
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨γ m, ⟨m, rfl⟩, ?_, ?_⟩
  · rw [← h0]; intro e
    exact absurd (congrArg Subtype.val (hi e)) (by norm_num [m])
  · rw [← h1]; intro e
    exact absurd (congrArg Subtype.val (hi e)) (by norm_num [m])

lemma jordan_compact {J : Set ℂ} (h : IsJordan J) : IsCompact J := by
  obtain ⟨γ, hc, -, rfl⟩ := h
  exact isCompact_range hc

lemma circ_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.norm_coe u
  have h2 : ‖(u : ℂ)‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  nlinarith

/-- parameter of a point of the circle along the upper or lower half -/
def par (u : Circle) : unitInterval := Set.projIcc 0 1 zero_le_one ((1 - (u : ℂ).re) / 2)

lemma par_coe (u : Circle) : (par u : ℝ) = (1 - (u : ℂ).re) / 2 := by
  have h := circ_sq u
  have h1 : (u : ℂ).re ≤ 1 := by nlinarith [sq_nonneg ((u : ℂ).im), sq_nonneg ((u : ℂ).re - 1)]
  have h2 : -1 ≤ (u : ℂ).re := by nlinarith [sq_nonneg ((u : ℂ).im), sq_nonneg ((u : ℂ).re + 1)]
  unfold par
  rw [Set.projIcc_of_mem]
  constructor <;> linarith

lemma par_cont : Continuous par :=
  continuous_projIcc.comp (by fun_prop)

lemma par_01 (u : Circle) (h : par u = 0 ∨ par u = 1) : (u : ℂ).im = 0 := by
  have hc := par_coe u
  have h2 := circ_sq u
  rcases h with h | h <;> rw [h] at hc <;> simp at hc <;> nlinarith [sq_nonneg ((u : ℂ).im)]

lemma circ_eq {u v : Circle} (hre : (u : ℂ).re = (v : ℂ).re)
    (him : (0 ≤ (u : ℂ).im ∧ 0 ≤ (v : ℂ).im) ∨ ((u : ℂ).im < 0 ∧ (v : ℂ).im < 0)) : u = v := by
  have hu := circ_sq u
  have hv := circ_sq v
  have hi : (u : ℂ).im = (v : ℂ).im := by
    have hsq : (u : ℂ).im ^ 2 = (v : ℂ).im ^ 2 := by rw [hre] at hu; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  exact Circle.coe_inj.mp (Complex.ext hre hi)

lemma par_inj {u v : Circle} (h : par u = par v) : (u : ℂ).re = (v : ℂ).re := by
  have := congrArg Subtype.val h
  rw [par_coe, par_coe] at this
  linarith

lemma circ_exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  simp [Circle.coe_exp, Complex.exp_re]

lemma circ_exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  simp [Circle.coe_exp, Complex.exp_im]

lemma par_exp (t : unitInterval) (θ : ℝ) (h : θ = Real.arccos (1 - 2 * (t : ℝ)) ∨
    θ = -Real.arccos (1 - 2 * (t : ℝ))) : par (Circle.exp θ) = t := by
  have h0 := t.2.1
  have h1 := t.2.2
  apply Subtype.ext
  rw [par_coe, circ_exp_re]
  rcases h with rfl | rfl
  · rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  · rw [Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]; ring

lemma par_of_im {u : Circle} (h : (u : ℂ).im = 0) : par u = 0 ∨ par u = 1 := by
  have h2 := circ_sq u
  have hp := par_coe u
  rw [h] at h2
  have : ((u : ℂ).re - 1) * ((u : ℂ).re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left; exact Subtype.ext (by rw [hp]; simp; linarith)
  · right; exact Subtype.ext (by rw [hp]; simp; linarith)

/-- two arcs with the same ends meeting only there form a Jordan curve -/
lemma glue {A B : Set ℂ} {a b : ℂ} (hA : IsArc A a b) (hB : IsArc B a b)
    (hi : A ∩ B = {a, b}) : IsJordan (A ∪ B) := by
  obtain ⟨α, hαc, hαi, rfl, hα0, hα1⟩ := hA
  obtain ⟨β, hβc, hβi, rfl, hβ0, hβ1⟩ := hB
  have key : ∀ s t, α s = β t → t = 0 ∨ t = 1 := by
    intro s t e
    have : β t ∈ range α ∩ range β := ⟨⟨s, e⟩, ⟨t, rfl⟩⟩
    rw [hi] at this
    rcases this with h | h
    · left; exact hβi (h.trans hβ0.symm)
    · right; exact hβi ((h : β t = b).trans hβ1.symm)
  refine ⟨fun u => if (fun _ => (0 : ℝ)) u ≤ (fun u : Circle => (u : ℂ).im) u then α (par u)
    else β (par u), ?_, ?_, ?_⟩
  · refine continuous_if_le continuous_const (by fun_prop) (hαc.comp par_cont).continuousOn
      (hβc.comp par_cont).continuousOn ?_
    intro u hu
    have h2 := circ_sq u
    have hre : (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := by
      have : ((u : ℂ).re - 1) * ((u : ℂ).re + 1) = 0 := by
        have hu' : 0 = (u : ℂ).im := hu
        nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hp := par_coe u
    rcases hre with h | h
    · have : par u = 0 := Subtype.ext (by rw [hp, h]; simp)
      simp only [this, hα0, hβ0]
    · have : par u = 1 := Subtype.ext (by rw [hp, h]; norm_num)
      simp only [this, hα1, hβ1]
  · intro u v e
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact circ_eq (par_inj (hαi e)) (Or.inl ⟨h1, h2⟩)
    · exact absurd (par_01 v (key _ _ e)) (by linarith [not_le.mp h2])
    · exact absurd (par_01 u (key _ _ e.symm)) (by linarith [not_le.mp h1])
    · exact circ_eq (par_inj (hβi e)) (Or.inr ⟨not_le.mp h1, not_le.mp h2⟩)
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      simp only
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨Circle.exp (Real.arccos (1 - 2 * (t : ℝ))), ?_⟩
        have him : 0 ≤ ((Circle.exp (Real.arccos (1 - 2 * (t : ℝ))) : Circle) : ℂ).im := by
          rw [circ_exp_im, Real.sin_arccos]; exact Real.sqrt_nonneg _
        simp only [him, if_true, par_exp t _ (Or.inl rfl)]
      · refine ⟨Circle.exp (-Real.arccos (1 - 2 * (t : ℝ))), ?_⟩
        simp only [par_exp t _ (Or.inr rfl)]
        split_ifs with h
        · have h0 : ((Circle.exp (-Real.arccos (1 - 2 * (t : ℝ))) : Circle) : ℂ).im = 0 := by
            rw [circ_exp_im, Real.sin_neg, Real.sin_arccos] at h ⊢
            linarith [Real.sqrt_nonneg (1 - (1 - 2 * (t : ℝ)) ^ 2)]
          rcases par_of_im h0 with h1 | h1 <;> rw [par_exp t _ (Or.inr rfl)] at h1 <;>
            subst h1 <;> simp [hα0, hβ0, hα1, hβ1]
        · rfl

/-- splitting a Jordan curve at two of its points -/
lemma split {J : Set ℂ} {a b : ℂ} (hJ : IsJordan J) (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b) :
    ∃ A B, IsSplit J A B a b := by
  obtain ⟨γ, hc, hi, rfl⟩ := hJ
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  have hpq : p ≠ q := fun h => hab (by rw [h])
  have hrr : range (Circle.path p q) ∩ range (Circle.path q p) = {p, q} := by
    ext u
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      by_cases hs : s = 0
      · left; rw [hs]; exact (Circle.path p q).source
      by_cases htt : t = 0
      · right; rw [← ht, htt]; exact (Circle.path q p).source
      exfalso
      have hs' : s ∈ Ioc (0 : unitInterval) 1 := ⟨lt_of_le_of_ne unitInterval.nonneg'
        (Ne.symm hs), unitInterval.le_one' ⟩
      have ht' : t ∈ Ioc (0 : unitInterval) 1 := ⟨lt_of_le_of_ne unitInterval.nonneg'
        (Ne.symm htt), unitInterval.le_one'⟩
      exact Set.disjoint_left.mp (Circle.disjoint_path_image_Ioc hpq) ⟨s, hs', rfl⟩
        ⟨t, ht', ht⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨0, (Circle.path u q).source⟩, ⟨1, (Circle.path q u).target⟩⟩
      · exact ⟨⟨1, (Circle.path p u).target⟩, ⟨0, (Circle.path u p).source⟩⟩
  refine ⟨range (γ ∘ Circle.path p q), range (γ ∘ (Circle.path q p).symm), ⟨_, hc.comp
    (Circle.path p q).continuous, hi.comp (Circle.path_injective_of_ne hpq), rfl, ?_, ?_⟩,
    ⟨_, hc.comp (Circle.path q p).symm.continuous, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp
  · simp
  · refine hi.comp ?_
    intro s t h
    have := Circle.path_injective_of_ne hpq.symm h
    simpa using this
  · simp
  · simp
  · rw [range_comp, range_comp, Path.symm_range, ← image_union,
      Circle.range_path_union_range_path hpq, image_univ]
  · rw [range_comp, range_comp, Path.symm_range, ← image_inter hi, hrr, image_pair]

lemma out_lemma {K U : Set ℂ} (hU : IsPreconnected U) (hUb : ¬ Bornology.IsBounded U)
    (hd : Disjoint U K) : Disjoint U (ins K) := by
  rw [Set.disjoint_left]
  intro z hzU hz
  exact hUb (hz.2.subset (hU.subset_connectedComponentIn hzU
    (fun y hy => Set.disjoint_left.mp hd hy)))

lemma same_lemma {K U : Set ℂ} (hU : IsPreconnected U) (hd : Disjoint U K) {z : ℂ}
    (hzU : z ∈ U) (hz : z ∈ ins K) : U ⊆ ins K := by
  intro y hy
  have hsub : U ⊆ connectedComponentIn Kᶜ z :=
    hU.subset_connectedComponentIn hzU (fun y hy => Set.disjoint_left.mp hd hy)
  refine ⟨Set.disjoint_left.mp hd hy, ?_⟩
  rw [← connectedComponentIn_eq (hsub hy)]
  exact hz.2

lemma ins_bounded {K : Set ℂ} (hc : IsPreconnected (ins K)) : Bornology.IsBounded (ins K) := by
  rcases (ins K).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; exact Bornology.isBounded_empty
  · exact hz.2.subset (hc.subset_connectedComponentIn hz (fun y hy => hy.1))

lemma key {J A B P : Set ℂ} {a b : ℂ} (hj : JCT) (hJ : IsJordan J) (hJ1 : IsJordan (A ∪ P))
    (hAB : A ∪ B = J) (hPJ : P \ {a, b} ⊆ ins J) (haA : a ∈ A) (hbA : b ∈ A) :
    ins (A ∪ P) ⊆ ins J ∧ Disjoint (ins (A ∪ P)) (B ∪ P) := by
  obtain ⟨-, hJc, hOc, -, hOf⟩ := hj J hJ
  obtain ⟨h1o, -, -, -, -⟩ := hj _ hJ1
  have hinsb := ins_bounded hJc.isPreconnected
  have hOu : ¬ Bornology.IsBounded (Jᶜ \ ins J) := by
    intro h
    apply NormedSpace.unbounded_univ ℝ ℂ
    refine ((h.union hinsb).union (jordan_compact hJ).isBounded).subset ?_
    intro z _
    by_cases h1 : z ∈ J
    · exact Or.inr h1
    by_cases h2 : z ∈ ins J
    · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
  have hOd : Disjoint (Jᶜ \ ins J) (A ∪ P) := by
    rw [Set.disjoint_left]
    rintro w ⟨hw1, hw2⟩ (h | h)
    · exact hw1 (hAB ▸ Or.inl h)
    · by_cases hw : w ∈ ({a, b} : Set ℂ)
      · rcases hw with rfl | rfl
        · exact hw1 (hAB ▸ Or.inl haA)
        · exact hw1 (hAB ▸ Or.inl hbA)
      · exact hw2 (hPJ ⟨h, hw⟩)
  have c1 := out_lemma hOc.isPreconnected hOu hOd
  have c2 : ∀ x ∈ J, x ∉ ins (A ∪ P) := by
    intro x hx hx'
    have : x ∈ closure (Jᶜ \ ins J) := frontier_subset_closure (hOf.symm ▸ hx)
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp this _ h1o hx'
    exact Set.disjoint_left.mp c1 hy2 hy1
  have hB : Disjoint (ins (A ∪ P)) (B ∪ P) := by
    rw [Set.disjoint_left]
    rintro z hz (h | h)
    · exact c2 z (hAB ▸ Or.inr h) hz
    · exact hz.1 (Or.inr h)
  refine ⟨fun z hz => ?_, hB⟩
  have hzJ : z ∉ J := fun h => c2 z h hz
  by_contra hzi
  exact Set.disjoint_left.mp c1 ⟨hzJ, hzi⟩ hz

lemma log_const {P : Set ℂ} (hP : IsPreconnected P) {f : ℂ → ℂ} (hf : ContinuousOn f P)
    (h1 : ∀ w ∈ P, Complex.exp (f w) = 1) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) : f x = f y := by
  have hre : ∀ w ∈ P, (f w).re = 0 := by
    intro w hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h1 w hw)
    rw [hn]; simp
  have him : (f x).im = (f y).im := by
    refine hP.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ))
      (isDiscrete_iff_discreteTopology.mpr
        (inferInstance : DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi))))
      (Complex.continuous_im.comp_continuousOn hf) (fun w hw => ?_) hx hy
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h1 w hw)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
    simp [hn, zsmul_eq_mul]
  exact Complex.ext (by rw [hre x hx, hre y hy]) him

end Glue

theorem theta : LogCrit → JCT → Theta := by
  intro hl hj
  refine ⟨fun J a b hJ ha hb hab => Glue.split hJ ha hb hab, ?_⟩
  intro J P A B a b hJ hP hS
  obtain ⟨hPa, haJ, hbJ, hPJ⟩ := hP
  obtain ⟨hA, hB, hAB, hABi⟩ := hS
  have hab := Glue.arc_ne hA
  obtain ⟨haP, hbP⟩ := Glue.arc_mem hPa
  obtain ⟨haA, hbA⟩ := Glue.arc_mem hA
  obtain ⟨haB, hbB⟩ := Glue.arc_mem hB
  have hJP : ∀ w ∈ J, w ∈ P → w = a ∨ w = b := by
    intro w hw hwP
    by_contra h
    simp only [not_or] at h
    exact (hPJ ⟨hwP, by simp [h.1, h.2]⟩).1 hw
  have hXP : ∀ X : Set ℂ, X ⊆ J → a ∈ X → b ∈ X → X ∩ P = {a, b} := by
    intro X hX ha hb
    ext w
    constructor
    · rintro ⟨h1, h2⟩; exact hJP w (hX h1) h2
    · rintro (rfl | rfl)
      · exact ⟨ha, haP⟩
      · exact ⟨hb, hbP⟩
  have hAJ : A ⊆ J := hAB ▸ subset_union_left
  have hBJ : B ⊆ J := hAB ▸ subset_union_right
  have hJ1 : IsJordan (A ∪ P) := Glue.glue hA hPa (hXP A hAJ haA hbA)
  have hJ2 : IsJordan (B ∪ P) := Glue.glue hB hPa (hXP B hBJ haB hbB)
  have k1 := Glue.key hj hJ hJ1 hAB hPJ haA hbA
  have k2 := Glue.key hj hJ hJ2 (by rw [union_comm]; exact hAB) hPJ haB hbB
  obtain ⟨-, hc1, -, hf1, -⟩ := hj _ hJ1
  obtain ⟨-, hc2, -, hf2, -⟩ := hj _ hJ2
  have hdisj : Disjoint (ins (A ∪ P)) (ins (B ∪ P)) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have e1 := Glue.same_lemma hc1.isPreconnected k1.2 hz1 hz2
    have e2 := Glue.same_lemma hc2.isPreconnected k2.2 hz2 hz1
    have he : A ∪ P = B ∪ P := by rw [← hf1, ← hf2, e1.antisymm e2]
    obtain ⟨w, hwA, hwa, hwb⟩ := Glue.arc_other hA
    have : w ∈ B ∪ P := he ▸ Or.inl hwA
    rcases this with h | h
    · have : w ∈ A ∩ B := ⟨hwA, h⟩
      rw [hABi] at this
      rcases this with h | h
      · exact hwa h
      · exact hwb h
    · rcases hJP w (hAJ hwA) h with h | h
      · exact hwa h
      · exact hwb h
  have heq : ins J = ins (A ∪ P) ∪ ins (B ∪ P) ∪ (P \ {a, b}) := by
    ext z
    constructor
    · intro hz
      by_cases hzP : z ∈ P
      · right
        refine ⟨hzP, ?_⟩
        rintro (rfl | rfl)
        · exact hz.1 haJ
        · exact hz.1 hbJ
      by_contra hn
      simp only [mem_union, not_or] at hn
      obtain ⟨⟨n1, n2⟩, -⟩ := hn
      have hzA : z ∉ A ∪ P := by
        rintro (h | h)
        · exact hz.1 (hAJ h)
        · exact hzP h
      have hzB : z ∉ B ∪ P := by
        rintro (h | h)
        · exact hz.1 (hBJ h)
        · exact hzP h
      obtain ⟨g1, hg1c, hg1⟩ := (hl _ z (Glue.jordan_compact hJ1) hzA).mp n1
      obtain ⟨g2, hg2c, hg2⟩ := (hl _ z (Glue.jordan_compact hJ2) hzB).mp n2
      have hne : ∀ w ∈ P, w - z ≠ 0 := fun w hw h => hzP (by rw [sub_eq_zero] at h; rwa [← h])
      have hconst : g1 a - g2 a = g1 b - g2 b := by
        refine Glue.log_const (Glue.arc_connected hPa).isPreconnected
          ((hg1c.mono subset_union_right).sub (hg2c.mono subset_union_right)) ?_ haP hbP
        intro w hw
        rw [Pi.sub_apply, Complex.exp_sub, hg1 w (Or.inr hw), hg2 w (Or.inr hw),
          div_self (hne w hw)]
      have hc : Complex.exp (g1 a - g2 a) = 1 := by
        rw [Complex.exp_sub, hg1 a (Or.inr haP), hg2 a (Or.inr haP), div_self (hne a haP)]
      classical
      refine (hl J z (Glue.jordan_compact hJ) hz.1).mpr ⟨fun w => if w ∈ A then g1 w else
        g2 w + (g1 a - g2 a), ?_, ?_⟩ hz
      · rw [← hAB]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (Glue.arc_compact hA).isClosed
          (Glue.arc_compact hB).isClosed
        · exact (hg1c.mono subset_union_left).congr (fun w hw => if_pos hw)
        · refine (show ContinuousOn (fun w => g2 w + (g1 a - g2 a)) B from
            (hg2c.mono subset_union_left).add continuousOn_const).congr (fun w hw => ?_)
          by_cases hwA : w ∈ A
          · have : w ∈ A ∩ B := ⟨hwA, hw⟩
            rw [hABi] at this
            simp only [hwA, if_true]
            rcases this with rfl | rfl
            · ring
            · rw [hconst]; ring
          · simp only [hwA, if_false]
      · intro w hw
        by_cases hwA : w ∈ A
        · simp only [hwA, if_true]; exact hg1 w (Or.inl hwA)
        · have hwB : w ∈ B := by
            rw [← hAB] at hw
            exact hw.resolve_left hwA
          simp only [hwA, if_false]
          rw [Complex.exp_add, hc, mul_one]
          exact hg2 w (Or.inl hwB)
    · rintro ((h | h) | h)
      · exact k1.1 h
      · exact k2.1 h
      · exact hPJ h
  refine ⟨hJ1, hJ2, hdisj, heq, ?_⟩
  intro z hzA hza hzb ⟨w, hwz, hseg⟩
  have hzJ : z ∈ J := hAJ hzA
  have hzP : z ∉ P := fun h => (hJP z hzJ h).elim hza hzb
  have hzB : z ∉ B := by
    intro h
    have : z ∈ A ∩ B := ⟨hzA, h⟩
    rw [hABi] at this
    exact this.elim hza hzb
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.mp (Glue.arc_compact hPa).isClosed.isOpen_compl z hzP
  have hwz' : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
  set s : ℝ := min 1 (r / (2 * ‖w - z‖)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s * ‖w - z‖ ≤ r / 2 := by
    have := min_le_right 1 (r / (2 * ‖w - z‖))
    rw [← hs] at this
    calc s * ‖w - z‖ ≤ r / (2 * ‖w - z‖) * ‖w - z‖ := by gcongr
      _ = r / 2 := by field_simp
  set w' : ℂ := z + (s : ℂ) * (w - z) with hw'
  have hw'z : w' ≠ z := by
    intro h
    rw [hw', add_eq_left, mul_eq_zero] at h
    rcases h with h | h
    · exact hs0.ne' (by exact_mod_cast h)
    · exact hwz (sub_eq_zero.mp h)
  have hw'seg : w' ∈ segment ℝ w z := by
    refine ⟨s, 1 - s, hs0.le, by linarith, by ring, ?_⟩
    rw [hw']
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hw'ball : w' ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, hw', add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs0]
    linarith
  set T : Set ℂ := insert w' (openSegment ℝ w' z) with hT
  have hTseg : T ⊆ segment ℝ w' z := insert_subset (left_mem_segment ℝ w' z)
    (openSegment_subset_segment ℝ w' z)
  have hzT : z ∉ T := by
    rintro (h | h)
    · exact hw'z h.symm
    · exact hw'z ((right_mem_openSegment_iff).mp h)
  have hTJ : T ⊆ ins J := by
    intro x hx
    refine hseg ⟨(convex_segment w z).segment_subset hw'seg (right_mem_segment ℝ w z)
      (hTseg hx), ?_⟩
    rintro rfl
    exact hzT hx
  have hTP : ∀ x ∈ T, x ∉ P := fun x hx =>
    hrP ((convex_ball z r).segment_subset hw'ball (mem_ball_self hr) (hTseg hx))
  have hTc : IsPreconnected T := by
    refine (convex_openSegment w' z).isPreconnected.subset_closure (subset_insert _ _) ?_
    rw [closure_openSegment]
    exact hTseg
  have hzcl : z ∈ closure T := by
    refine closure_mono (subset_insert _ _) ?_
    rw [closure_openSegment]
    exact right_mem_segment ℝ w' z
  have hTd : ∀ X : Set ℂ, X ⊆ J → Disjoint T (X ∪ P) := by
    intro X hX
    rw [Set.disjoint_left]
    rintro x hx (h | h)
    · exact (hTJ hx).1 (hX h)
    · exact hTP x hx h
  have hw'T : w' ∈ T := mem_insert _ _
  have key : T ⊆ ins (A ∪ P) := by
    have := hTJ hw'T
    rw [heq] at this
    rcases this with (h | h) | h
    · exact Glue.same_lemma hTc (hTd A hAJ) hw'T h
    · exfalso
      have h2 := Glue.same_lemma hTc (hTd B hBJ) hw'T h
      have := closure_mono h2 hzcl
      rw [closure_eq_self_union_frontier, hf2] at this
      rcases this with h | h | h
      · exact (k2.1 h).1 hzJ
      · exact hzB h
      · exact hzP h
    · exact absurd h.1 (hTP _ hw'T)
  refine ⟨w', hw'z, fun x hx => key ?_⟩
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with ⟨h | h | h, hx⟩
  · exact Or.inl h
  · exact absurd h hx
  · exact Or.inr h

end Schoenflies
