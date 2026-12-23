import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Cells

/-- the square gauge -/
def m (z : ℂ) : ℝ := max |z.re| |z.im|

lemma m_cont : Continuous m := by
  unfold m; fun_prop

lemma m_smul (c : ℝ) (hc : 0 ≤ c) (z : ℂ) : m ((c : ℂ) * z) = c * m z := by
  simp only [m, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hc]
  exact (mul_max_of_nonneg _ _ hc).symm

lemma m_pos {z : ℂ} (hz : z ≠ 0) : 0 < m z := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold m
  by_contra hc
  push Not at hc
  have h1 := le_max_left |z.re| |z.im|
  have h2 := le_max_right |z.re| |z.im|
  have := abs_nonneg z.re
  have := abs_nonneg z.im
  linarith

lemma norm_le_m (z : ℂ) : ‖z‖ ≤ 2 * m z := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  have h1 := le_max_left |z.re| |z.im|
  have h2 := le_max_right |z.re| |z.im|
  unfold m; linarith

lemma Sq_eq : Sq = {z | m z = 1} := rfl

lemma sq_jordan : IsJordan Sq := by
  refine ⟨fun u => ((m u)⁻¹ : ℝ) * (u : ℂ), ?_, ?_, ?_⟩
  · have hne : ∀ u : Circle, m (u : ℂ) ≠ 0 := fun u => (m_pos u.coe_ne_zero).ne'
    have : Continuous fun u : Circle => m (u : ℂ) := m_cont.comp continuous_subtype_val
    have h2 : Continuous fun u : Circle => (m u)⁻¹ := this.inv₀ hne
    fun_prop
  · intro u v huv
    simp only at huv
    have hn := congrArg norm huv
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one] at hn
    have hu := m_pos u.coe_ne_zero
    have hv := m_pos v.coe_ne_zero
    rw [abs_of_pos (inv_pos.2 hu), abs_of_pos (inv_pos.2 hv)] at hn
    rw [hn] at huv
    apply Circle.ext
    exact mul_left_cancel₀ (by exact_mod_cast (inv_pos.2 hv).ne') huv
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      show m _ = 1
      rw [m_smul _ (inv_pos.2 (m_pos u.coe_ne_zero)).le, inv_mul_cancel₀]
      exact (m_pos u.coe_ne_zero).ne'
    · intro hz
      have hz' : m z = 1 := hz
      have z0 : z ≠ 0 := by rintro rfl; simp [m] at hz'
      have hn : 0 < ‖z‖ := norm_pos_iff.2 z0
      let u : Circle := ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, by
        show _ ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm]
        simp [hn.ne']⟩
      refine ⟨u, ?_⟩
      have : m (u : ℂ) = ‖z‖⁻¹ := by
        show m (((‖z‖⁻¹ : ℝ) : ℂ) * z) = _
        rw [m_smul _ (inv_pos.2 hn).le, hz', mul_one]
      simp only [this, inv_inv, u]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne']
      simp

lemma ins_sq : ins Sq = {z | max |z.re| |z.im| < 1} := by
  ext z
  simp only [ins, mem_ofPred_eq]
  change (z ∉ {w | m w = 1} ∧ _) ↔ m z < 1
  constructor
  · rintro ⟨hz, hb⟩
    by_contra hlt
    have hgt : 1 < m z := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hz)
    let R := (fun t : ℝ => (t : ℂ) * z) '' Ici 1
    have hR : R ⊆ connectedComponentIn {w | m w = 1}ᶜ z := by
      apply IsPreconnected.subset_connectedComponentIn
      · exact (isConnected_Ici.image _ (by fun_prop)).isPreconnected
      · exact ⟨1, mem_Ici.2 le_rfl, by simp⟩
      · rintro _ ⟨t, ht, rfl⟩
        simp only [mem_compl_iff, mem_ofPred_eq]
        rw [m_smul _ (le_trans zero_le_one ht)]
        have : m z ≤ t * m z := le_mul_of_one_le_left (by linarith) ht
        linarith
    obtain ⟨r, hr⟩ := (hb.subset hR).exists_norm_le
    have z0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; norm_num [m] at hgt)
    have ht : (1 : ℝ) ≤ |r| / ‖z‖ + 1 := by
      have := div_nonneg (abs_nonneg r) z0.le; linarith
    have := hr _ ⟨_, ht, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), add_mul,
      div_mul_cancel₀ _ z0.ne', one_mul] at this
    have := le_abs_self r
    linarith
  · intro hz
    refine ⟨fun h => by simp only [mem_ofPred_eq] at h; linarith, ?_⟩
    have hsub : connectedComponentIn {w | m w = 1}ᶜ z ⊆ {w | m w < 1} := by
      intro w hw
      by_contra hw'
      have hpre := isPreconnected_connectedComponentIn (F := {w | m w = 1}ᶜ) (x := z)
      have hzc := mem_connectedComponentIn (F := {w | m w = 1}ᶜ) (x := z)
        (by simp only [mem_compl_iff, mem_ofPred_eq]; linarith)
      have := hpre.intermediate_value hzc hw m_cont.continuousOn
      obtain ⟨v, hv, hv1⟩ := this ⟨hz.le, not_lt.1 hw'⟩
      exact connectedComponentIn_subset _ _ hv hv1
    refine Bornology.IsBounded.subset ?_ hsub
    refine (isBounded_iff_forall_norm_le).2 ⟨2, fun w hw => ?_⟩
    have := norm_le_m w
    simp only [mem_ofPred_eq] at hw
    linarith

lemma seg_h (c : ℝ) : segment ℝ (⟨-1, c⟩ : ℂ) ⟨1, c⟩ = {z | z.im = c ∧ |z.re| ≤ 1} := by
  ext z
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
    refine ⟨by ring, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] <;>
    [ring; simp [h1]]

lemma seg_v (c : ℝ) : segment ℝ (⟨c, -1⟩ : ℂ) ⟨c, 1⟩ = {z | z.re = c ∧ |z.im| ≤ 1} := by
  ext z
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
    refine ⟨by ring, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨(z.im + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] <;>
    [simp [h1]; ring]

lemma sq_poly : IsPoly Sq := by
  classical
  refine ⟨{((⟨-1, 1⟩ : ℂ), ⟨1, 1⟩), (⟨-1, -1⟩, ⟨1, -1⟩), (⟨1, -1⟩, ⟨1, 1⟩),
    (⟨-1, -1⟩, ⟨-1, 1⟩)}, ?_⟩
  simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, seg_h, seg_v]
  ext z
  simp only [Sq, mem_ofPred_eq, mem_union]
  constructor
  · intro h
    have h1 := le_max_left |z.re| |z.im|
    have h2 := le_max_right |z.re| |z.im|
    rcases max_choice |z.re| |z.im| with e | e <;> rw [e] at h
    · rcases (abs_eq zero_le_one).1 h with h' | h'
      · exact Or.inr (Or.inr (Or.inl ⟨h', by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h', by linarith⟩))
    · rcases (abs_eq zero_le_one).1 h with h' | h'
      · exact Or.inl ⟨h', by linarith⟩
      · exact Or.inr (Or.inl ⟨h', by linarith⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1] <;>
      simp only [abs_one, abs_neg] <;> first | exact max_eq_right h2 | exact max_eq_left h2

end Cells

theorem sqFacts : SqFacts := ⟨Cells.sq_jordan, Cells.sq_poly, Cells.ins_sq⟩

namespace Cells

lemma jordan_closed {J : Set ℂ} (h : IsJordan J) : IsClosed J := by
  obtain ⟨γ, hc, -, rfl⟩ := h
  exact (isCompact_range hc).isClosed

lemma ins_disj (J : Set ℂ) : Disjoint (ins J) J := disjoint_left.2 fun _ hz => hz.1

lemma arc_left {A : Set ℂ} {a b : ℂ} (h : IsArc A a b) : a ∈ A := by
  obtain ⟨γ, -, -, rfl, rfl, -⟩ := h; exact mem_range_self _

lemma arc_right {A : Set ℂ} {a b : ℂ} (h : IsArc A a b) : b ∈ A := by
  obtain ⟨γ, -, -, rfl, -, rfl⟩ := h; exact mem_range_self _

lemma arc_image {A : Set ℂ} {a b : ℂ} {h : ℂ → ℂ} (hA : IsArc A a b) (hc : ContinuousOn h A)
    (hi : InjOn h A) : IsArc (h '' A) (h a) (h b) := by
  obtain ⟨γ, gc, gi, rfl, rfl, rfl⟩ := hA
  refine ⟨h ∘ γ, hc.comp_continuous gc (fun t => mem_range_self t), ?_, range_comp _ _, rfl,
    rfl⟩
  intro s t hst
  exact gi (hi (mem_range_self s) (mem_range_self t) hst)

lemma poly_union {Q R : Set ℂ} (hQ : IsPoly Q) (hR : IsPoly R) : IsPoly (Q ∪ R) := by
  classical
  obtain ⟨s, rfl⟩ := hQ
  obtain ⟨t, rfl⟩ := hR
  exact ⟨s ∪ t, by rw [Finset.set_biUnion_union]⟩

lemma invFun_contOn {γ : unitInterval → ℂ} (gc : Continuous γ) (gi : Function.Injective γ) :
    ContinuousOn (Function.invFun γ) (range γ) := by
  have he := (gc.isClosedEmbedding gi).isEmbedding
  rw [continuousOn_iff_continuous_domRestrict]
  convert he.toHomeomorph.symm.continuous using 1
  funext ⟨z, hz⟩
  apply gi
  simp only [domRestrict_apply]
  rw [Function.invFun_eq hz]
  have := congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨z, hz⟩)
  rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at this
  exact this.symm

lemma bU_old {α : Type*} {s : Set α} {F : α} (hF : F ∈ s) (f : α → Set ℂ) :
    ⋃ G ∈ s, f G = f F ∪ ⋃ G ∈ s \ {F}, f G := by
  conv_lhs => rw [← insert_eq_of_mem hF, ← insert_sdiff_singleton]
  rw [biUnion_insert]

lemma bU_new {α : Type*} (s : Set α) (F X Y : α) (f : α → Set ℂ) :
    ⋃ G ∈ (s \ {F}) ∪ {X, Y}, f G = (⋃ G ∈ s \ {F}, f G) ∪ (f X ∪ f Y) := by
  rw [biUnion_union, biUnion_pair]

lemma cover_key {J A B P : Set ℂ} {a b : ℂ}
    (e : ins J = ins (A ∪ P) ∪ ins (B ∪ P) ∪ (P \ {a, b})) (hJ : A ∪ B = J) (ha : a ∈ A)
    (hb : b ∈ A) : ins J ∪ J = (ins (A ∪ P) ∪ (A ∪ P)) ∪ (ins (B ∪ P) ∪ (B ∪ P)) := by
  rw [e, ← hJ]
  ext z
  have h1 : z = a → z ∈ A := fun h => h ▸ ha
  have h2 : z = b → z ∈ A := fun h => h ▸ hb
  simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
  tauto

lemma new_disj {J A B P : Set ℂ} {a b : ℂ}
    (e : ins J = ins (A ∪ P) ∪ ins (B ∪ P) ∪ (P \ {a, b})) (hJ : A ∪ B = J)
    (d : Disjoint (ins (A ∪ P)) (ins (B ∪ P))) :
    Disjoint (ins (A ∪ P)) (ins (B ∪ P) ∪ (B ∪ P)) ∧
      Disjoint (ins (B ∪ P)) (ins (A ∪ P) ∪ (A ∪ P)) := by
  have sA : ins (A ∪ P) ⊆ ins J := e ▸ subset_union_left.trans subset_union_left
  have sB : ins (B ∪ P) ⊆ ins J := e ▸ subset_union_right.trans subset_union_left
  have dJ := ins_disj J
  have dA := ins_disj (A ∪ P)
  have dB := ins_disj (B ∪ P)
  have hAJ : A ⊆ J := hJ ▸ subset_union_left
  have hBJ : B ⊆ J := hJ ▸ subset_union_right
  refine ⟨disjoint_union_right.2 ⟨d, disjoint_union_right.2 ⟨?_, ?_⟩⟩,
    disjoint_union_right.2 ⟨d.symm, disjoint_union_right.2 ⟨?_, ?_⟩⟩⟩
  · exact (dJ.mono_left sA).mono_right hBJ
  · exact dA.mono_right subset_union_right
  · exact (dJ.mono_left sB).mono_right hAJ
  · exact dB.mono_right subset_union_right

theorem step2 (hT : Theta) {C : Set ℂ} (K : Cx C) (F : Set ℂ × Set ℂ) (hF : F ∈ K.faces)
    (P P' A B : Set ℂ) (a b : ℂ) (hP : IsPoly P) (hP' : IsPoly P') (hc : IsCrosscut F.1 P a b)
    (hc' : IsCrosscut F.2 P' (K.h a) (K.h b)) (hs : IsSplit F.1 A B a b) :
    IsSplit F.2 (K.h '' A) (K.h '' B) (K.h a) (K.h b) ∧ ∃ K' : Cx C, K'.Refines K ∧
      K'.faces = (K.faces \ {F}) ∪ {(A ∪ P, K.h '' A ∪ P'), (B ∪ P, K.h '' B ∪ P')} := by
  classical
  set S := ⋃ G ∈ K.faces, G.1 with hSdef
  set S2 := ⋃ G ∈ K.faces, G.2 with hS2def
  obtain ⟨hJ1, hJ2⟩ := K.jordan F hF
  have hF1S : F.1 ⊆ S := subset_biUnion_of_mem (u := fun G : Set ℂ × Set ℂ => G.1) hF
  have hF2S : F.2 ⊆ S2 := subset_biUnion_of_mem (u := fun G : Set ℂ × Set ℂ => G.2) hF
  obtain ⟨hA, hB, hAB, hAB'⟩ := hs
  have hAF : A ⊆ F.1 := hAB ▸ subset_union_left
  have hBF : B ⊆ F.1 := hAB ▸ subset_union_right
  have hci : ContinuousOn K.h F.1 := K.cont.mono hF1S
  have hii : InjOn K.h F.1 := K.inj.mono hF1S
  have hsplit2 : IsSplit F.2 (K.h '' A) (K.h '' B) (K.h a) (K.h b) := by
    refine ⟨arc_image hA (hci.mono hAF) (hii.mono hAF), arc_image hB (hci.mono hBF)
      (hii.mono hBF), by rw [← image_union, hAB, K.image F hF], ?_⟩
    rw [← hii.image_inter hAF hBF, hAB', image_insert_eq, image_singleton]
  refine ⟨hsplit2, ?_⟩
  obtain ⟨j1, j2, d12, e12, -⟩ := hT.2 F.1 P A B a b hJ1 hc ⟨hA, hB, hAB, hAB'⟩
  obtain ⟨j1', j2', d12', e12', -⟩ :=
    hT.2 F.2 P' (K.h '' A) (K.h '' B) (K.h a) (K.h b) hJ2 hc' hsplit2
  obtain ⟨γ, gc, gi, gr, g0, g1⟩ := hc.1
  obtain ⟨γ', gc', gi', gr', g0', g1'⟩ := hc'.1
  have miss1 : Disjoint (ins F.1) S := by
    rw [hSdef, disjoint_iUnion₂_right]
    intro G hG
    by_cases h : F = G
    · subst h; exact ins_disj _
    · exact (K.disj F hF G hG h).1.mono_right subset_union_right
  have miss2 : Disjoint (ins F.2) S2 := by
    rw [hS2def, disjoint_iUnion₂_right]
    intro G hG
    by_cases h : F = G
    · subst h; exact ins_disj _
    · exact (K.disj F hF G hG h).2.mono_right subset_union_right
  have hPS : ∀ z ∈ P, z ∈ S → z = a ∨ z = b := by
    intro z hzP hzS
    by_contra hn
    push Not at hn
    have : z ∈ ins F.1 := hc.2.2.2 ⟨hzP, by simp [hn.1, hn.2]⟩
    exact disjoint_left.1 miss1 this hzS
  have hKS : K.h '' S ⊆ S2 := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [hSdef, mem_iUnion₂] at hx
    obtain ⟨G, hG, hxG⟩ := hx
    exact subset_biUnion_of_mem (u := fun G : Set ℂ × Set ℂ => G.2) hG
      (K.image G hG ▸ mem_image_of_mem _ hxG)
  set φ : ℂ → ℂ := fun z => γ' (Function.invFun γ z) with hφ
  have φγ : ∀ t, φ (γ t) = γ' t := fun t => by
    simp only [hφ, Function.leftInverse_invFun gi t]
  have φa : φ a = K.h a := by rw [← g0', ← φγ, g0]
  have φb : φ b = K.h b := by rw [← g1', ← φγ, g1]
  have φc : ContinuousOn φ P := gr ▸ gc'.comp_continuousOn (invFun_contOn gc gi)
  have φP : φ '' P = P' := by
    rw [← gr, ← gr', ← range_comp]; congr 1; funext t; exact φγ t
  have φi : InjOn φ P := by
    intro x hx y hy hxy
    rw [← gr] at hx hy
    have := gi' hxy
    rw [← Function.invFun_eq hx, ← Function.invFun_eq hy, this]
  have φins : ∀ z ∈ P, z ≠ a → z ≠ b → φ z ∈ ins F.2 := by
    intro z hz ha hb
    rw [← gr] at hz
    obtain ⟨t, rfl⟩ := hz
    rw [φγ]
    apply hc'.2.2.2
    refine ⟨gr' ▸ mem_range_self t, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h; apply ha; rw [← g0'] at h; rw [gi' h, g0]
    · intro h; apply hb; rw [← g1'] at h; rw [gi' h, g1]
  set h' : ℂ → ℂ := fun z => if z ∈ P then φ z else K.h z with hh'
  have eqS : EqOn h' K.h S := by
    intro z hz
    simp only [hh']
    split_ifs with hzP
    · rcases hPS z hzP hz with rfl | rfl
      · exact φa
      · exact φb
    · rfl
  have eqP : EqOn h' φ P := fun z hz => by simp only [hh', if_pos hz]
  have hSc : IsClosed S := K.finite.isClosed_biUnion fun G hG => jordan_closed (K.jordan G hG).1
  have hPc : IsClosed P := gr ▸ (isCompact_range gc).isClosed
  set X : Set ℂ × Set ℂ := (A ∪ P, K.h '' A ∪ P') with hX
  set Y : Set ℂ × Set ℂ := (B ∪ P, K.h '' B ∪ P') with hY
  set NF := (K.faces \ {F}) ∪ {X, Y} with hNF
  have hS' : ⋃ G ∈ NF, G.1 = S ∪ P := by
    rw [hNF, bU_new, hSdef, bU_old hF (fun G : Set ℂ × Set ℂ => G.1), ← hAB]
    ext z; simp only [hX, hY, mem_union]; tauto
  have hS2' : ⋃ G ∈ NF, G.2 ⊆ S2 ∪ P' := by
    rw [hNF, bU_new, hS2def, bU_old hF (fun G : Set ℂ × Set ℂ => G.2)]
    have h1 : K.h '' A ⊆ F.2 := K.image F hF ▸ image_mono hAF
    have h2 : K.h '' B ⊆ F.2 := K.image F hF ▸ image_mono hBF
    intro z hz
    simp only [hX, hY, mem_union] at hz ⊢
    rcases hz with hz | ((hz | hz) | (hz | hz))
    · exact Or.inl (Or.inr hz)
    · exact Or.inl (Or.inl (h1 hz))
    · exact Or.inr hz
    · exact Or.inl (Or.inl (h2 hz))
    · exact Or.inr hz
  have ha : a ∈ A := arc_left hA
  have hb : b ∈ A := arc_right hA
  have ck1 := cover_key e12 hAB ha hb
  have ck2 := cover_key e12' (by rw [← image_union, hAB, K.image F hF])
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  have nd1 := new_disj e12 hAB d12
  have nd2 := new_disj e12' (by rw [← image_union, hAB, K.image F hF]) d12'
  have iX1 : ins X.1 ⊆ ins F.1 := e12 ▸ subset_union_left.trans subset_union_left
  have iY1 : ins Y.1 ⊆ ins F.1 := e12 ▸ subset_union_right.trans subset_union_left
  have iX2 : ins X.2 ⊆ ins F.2 := e12' ▸ subset_union_left.trans subset_union_left
  have iY2 : ins Y.2 ⊆ ins F.2 := e12' ▸ subset_union_right.trans subset_union_left
  have cX1 : ins X.1 ∪ X.1 ⊆ ins F.1 ∪ F.1 := ck1 ▸ subset_union_left
  have cY1 : ins Y.1 ∪ Y.1 ⊆ ins F.1 ∪ F.1 := ck1 ▸ subset_union_right
  have cX2 : ins X.2 ∪ X.2 ⊆ ins F.2 ∪ F.2 := ck2 ▸ subset_union_left
  have cY2 : ins Y.2 ∪ Y.2 ⊆ ins F.2 ∪ F.2 := ck2 ▸ subset_union_right
  have memNF : ∀ G, G ∈ NF ↔ (G ∈ K.faces ∧ G ≠ F) ∨ G = X ∨ G = Y := by
    intro G; simp only [hNF, mem_union, mem_sdiff, mem_singleton_iff, mem_insert_iff]
  have hXimg : h' '' X.1 = X.2 := by
    simp only [hX]
    rw [image_union, (eqS.mono (hAF.trans hF1S)).image_eq, eqP.image_eq, φP]
  have hYimg : h' '' Y.1 = Y.2 := by
    simp only [hY]
    rw [image_union, (eqS.mono (hBF.trans hF1S)).image_eq, eqP.image_eq, φP]
  obtain ⟨Q, hQ, hQC, hQS⟩ := K.poly
  obtain ⟨Q', hQ', hQS'⟩ := K.poly'
  let K' : Cx C :=
    { faces := NF
      finite := (K.finite.sdiff).union (toFinite _)
      h := h'
      jordan := by
        intro G hG
        rcases (memNF G).1 hG with ⟨hG, -⟩ | rfl | rfl
        · exact K.jordan G hG
        · exact ⟨j1, j1'⟩
        · exact ⟨j2, j2'⟩
      cover := by
        rw [K.cover, bU_old hF (fun G : Set ℂ × Set ℂ => ins G.1 ∪ G.1), hNF, bU_new, ck1,
          union_comm]
      cover' := by
        rw [K.cover', bU_old hF (fun G : Set ℂ × Set ℂ => ins G.2 ∪ G.2), hNF, bU_new, ck2,
          union_comm]
      disj := by
        intro F' hF' G' hG' hne
        rcases (memNF F').1 hF' with ⟨hF', hF'F⟩ | rfl | rfl <;>
          rcases (memNF G').1 hG' with ⟨hG', hG'F⟩ | rfl | rfl
        · exact K.disj F' hF' G' hG' hne
        · have := K.disj F' hF' F hF hF'F
          exact ⟨this.1.mono_right cX1, this.2.mono_right cX2⟩
        · have := K.disj F' hF' F hF hF'F
          exact ⟨this.1.mono_right cY1, this.2.mono_right cY2⟩
        · have := K.disj F hF G' hG' (Ne.symm hG'F)
          exact ⟨this.1.mono_left iX1, this.2.mono_left iX2⟩
        · exact absurd rfl hne
        · exact ⟨nd1.1, nd2.1⟩
        · have := K.disj F hF G' hG' (Ne.symm hG'F)
          exact ⟨this.1.mono_left iY1, this.2.mono_left iY2⟩
        · exact ⟨nd1.2, nd2.2⟩
        · exact absurd rfl hne
      cont := by
        rw [hS']
        exact (K.cont.congr eqS).union_of_isClosed (φc.congr eqP) hSc hPc
      inj := by
        rw [hS']
        have cross : ∀ x ∈ S, ∀ y ∈ P, h' x = h' y → x = y := by
          intro x hx y hy hxy
          by_cases hyab : y = a ∨ y = b
          · have hyS : y ∈ S := by
              rcases hyab with rfl | rfl
              · exact hF1S (hAF ha)
              · exact hF1S (hAF hb)
            rw [eqS hx, eqS hyS] at hxy
            exact K.inj hx hyS hxy
          · push Not at hyab
            rw [eqS hx, eqP hy] at hxy
            exact absurd (hKS (mem_image_of_mem _ hx))
              (disjoint_left.1 miss2 (hxy ▸ φins y hy hyab.1 hyab.2))
        intro x hx y hy hxy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rw [eqS hx, eqS hy] at hxy; exact K.inj hx hy hxy
        · exact cross x hx y hy hxy
        · exact (cross y hy x hx hxy.symm).symm
        · rw [eqP hx, eqP hy] at hxy; exact φi hx hy hxy
      image := by
        intro G hG
        rcases (memNF G).1 hG with ⟨hG, -⟩ | rfl | rfl
        · rw [(eqS.mono (subset_biUnion_of_mem (u := fun G : Set ℂ × Set ℂ => G.1) hG)).image_eq]
          exact K.image G hG
        · exact hXimg
        · exact hYimg
      bdry := by
        rw [hS']
        refine ⟨K.bdry.1.trans subset_union_left, ?_⟩
        rw [(eqS.mono K.bdry.1).image_eq]
        exact K.bdry.2
      poly := by
        refine ⟨Q ∪ P, poly_union hQ hP, ?_, ?_⟩
        · rw [union_inter_distrib_right]
          refine hQC.union ((toFinite ({a, b} : Set ℂ)).subset ?_)
          rintro z ⟨hzP, hzC⟩
          rcases hPS z hzP (K.bdry.1 hzC) with rfl | rfl <;> simp
        · rw [hS']
          intro z hz
          rcases hz with hz | hz
          · rcases hQS hz with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr hz)
      poly' := by
        refine ⟨Q' ∪ P', poly_union hQ' hP', hS2'.trans (union_subset_union_left _ hQS')⟩ }
  refine ⟨K', ⟨?_, ?_, ?_⟩, rfl⟩
  · show S ⊆ ⋃ G ∈ NF, G.1
    rw [hS']; exact subset_union_left
  · exact eqS
  · intro G hG
    rcases (memNF G).1 hG with ⟨hG, -⟩ | rfl | rfl
    · exact ⟨G, hG, subset_rfl, subset_rfl⟩
    · exact ⟨F, hF, iX1, iX2⟩
    · exact ⟨F, hF, iY1, iY2⟩

lemma step1 {C : Set ℂ} (hC : IsJordan C) (h : ℂ → ℂ) (hc : ContinuousOn h C)
    (hb : BijOn h C Sq) : ∃ K : Cx C, EqOn K.h h C := by
  refine ⟨{ faces := {(C, Sq)}
            finite := finite_singleton _
            h := h
            jordan := ?_
            cover := by simp
            cover' := by simp
            disj := ?_
            cont := by simpa using hc
            inj := by simpa using hb.injOn
            image := ?_
            bdry := by simpa using hb.image_eq
            poly := ⟨∅, ⟨∅, by simp⟩, by simp, by simp⟩
            poly' := ⟨Sq, sq_poly, by simp⟩ }, fun _ _ => rfl⟩
  · intro F hF; rw [mem_singleton_iff.1 hF]; exact ⟨hC, sq_jordan⟩
  · intro F hF G hG hne
    exact absurd ((mem_singleton_iff.1 hF).trans (mem_singleton_iff.1 hG).symm) hne
  · intro F hF; rw [mem_singleton_iff.1 hF]; exact hb.image_eq

end Cells

theorem splitStep : JCT → Theta → SplitStep := fun _ hT _ hC =>
  ⟨fun h hc hb => Cells.step1 hC h hc hb, fun K F hF P P' A B a b hP hP' hc hc' hs =>
    Cells.step2 hT K F hF P P' A B a b hP hP' hc hc' hs⟩

end Schoenflies
