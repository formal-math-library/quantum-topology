import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Grid

theorem refines_refl {C : Set ℂ} (K : Cx C) : K.Refines K :=
  ⟨subset_rfl, fun _ _ => rfl, fun F hF => ⟨F, hF, subset_rfl, subset_rfl⟩⟩

theorem refines_trans {C : Set ℂ} {K₁ K₂ K₃ : Cx C} (h₁ : K₁.Refines K₂) (h₂ : K₂.Refines K₃) :
    K₁.Refines K₃ := by
  refine ⟨h₂.1.trans h₁.1, fun z hz => (h₁.2.1 (h₂.1 hz)).trans (h₂.2.1 hz), fun F hF => ?_⟩
  obtain ⟨G, hG, h1, h2⟩ := h₁.2.2 F hF
  obtain ⟨H, hH, h3, h4⟩ := h₂.2.2 G hG
  exact ⟨H, hH, h1.trans h3, h2.trans h4⟩

theorem oneSided_mono {J J' : Set ℂ} {f : ℂ → ℝ} {δ : ℝ} (h : ins J' ⊆ ins J)
    (hJ : OneSided J f δ) : OneSided J' f δ := by
  rcases hJ with hJ | hJ
  · exact Or.inl fun z hz => hJ z (h hz)
  · exact Or.inr fun z hz => hJ z (h hz)

theorem arc_ne {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : a ≠ b := by
  obtain ⟨γ, -, hi, -, h0, h1⟩ := h
  intro hab
  have : (0 : unitInterval) = 1 := hi (by rw [h0, h1, hab])
  have h2 := congrArg Subtype.val this
  norm_num at h2

theorem acc_target (hA : Access) {C : Set ℂ} (K : Cx C) {F : Set ℂ × Set ℂ} (hF : F ∈ K.faces)
    {z : ℂ} (hz : z ∈ F.2) : Accessible F.2 z := by
  obtain ⟨Q, hQ, hsub⟩ := K.poly'
  refine (hA F.2 (K.jordan F hF).2).2.2 z hz ⟨1, one_pos, Q, hQ, fun w hw => hsub ?_⟩
  exact mem_biUnion hF hw.1

theorem mem_skel1 {C : Set ℂ} (K : Cx C) {F : Set ℂ × Set ℂ} (hF : F ∈ K.faces) {z : ℂ}
    (hz : z ∈ F.1) : z ∈ ⋃ G ∈ K.faces, G.1 := mem_biUnion hF hz

theorem segment_poly (a b : ℂ) : IsPoly (segment ℝ a b) :=
  ⟨{(a, b)}, by simp⟩

/-- one split of a face along a polygonal crosscut of its source curve -/
theorem source_step (hT : Theta) (hA : Access) (hS : SplitStep) {C : Set ℂ} (hC : IsJordan C)
    (K : Cx C) {F : Set ℂ × Set ℂ} (hF : F ∈ K.faces) {P : Set ℂ} {a b : ℂ} (hP : IsPoly P)
    (hcut : IsCrosscut F.1 P a b) : ∃ A B P', IsSplit F.1 A B a b ∧ ∃ K' : Cx C, K'.Refines K ∧
      K'.faces = (K.faces \ {F}) ∪ {(A ∪ P, K.h '' A ∪ P'), (B ∪ P, K.h '' B ∪ P')} := by
  have hab := arc_ne hcut.1
  obtain ⟨A, B, hAB⟩ := hT.1 F.1 a b (K.jordan F hF).1 hcut.2.1 hcut.2.2.1 hab
  have ha2 : K.h a ∈ F.2 := K.image F hF ▸ mem_image_of_mem _ hcut.2.1
  have hb2 : K.h b ∈ F.2 := K.image F hF ▸ mem_image_of_mem _ hcut.2.2.1
  have hne : K.h a ≠ K.h b := fun e =>
    hab (K.inj (mem_skel1 K hF hcut.2.1) (mem_skel1 K hF hcut.2.2.1) e)
  obtain ⟨P', hP', hcut'⟩ := (hA F.2 (K.jordan F hF).2).2.1 _ ha2 _ hb2 hne
    (acc_target hA K hF ha2) (acc_target hA K hF hb2)
  obtain ⟨-, K', hK', hfaces⟩ := (hS C hC).2 K F hF P P' A B a b hP hP' hcut hcut' hAB
  exact ⟨A, B, P', hAB, K', hK', hfaces⟩

theorem sum_lt {s t : Set (Set ℂ × Set ℂ)} (hs : s.Finite) (ht : t.Finite)
    (g : Set ℂ × Set ℂ → ℕ) {F X Y : Set ℂ × Set ℂ} (hF : F ∈ s) (heq : t = (s \ {F}) ∪ {X, Y})
    (hlt : g X + g Y < g F) : ht.toFinset.sum g < hs.toFinset.sum g := by
  classical
  have e : ht.toFinset = hs.toFinset.erase F ∪ {X, Y} := by
    ext x; simp [heq, and_comm]
  have h1 : (hs.toFinset.erase F ∪ {X, Y}).sum g ≤ (hs.toFinset.erase F).sum g +
      ({X, Y} : Finset _).sum g := by
    rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
  have h2 : ({X, Y} : Finset _).sum g ≤ g X + g Y := by
    by_cases hXY : X = Y
    · subst hXY; simp
    · rw [Finset.sum_pair hXY]
  have h3 : (hs.toFinset.erase F).sum g + g F = hs.toFinset.sum g :=
    Finset.sum_erase_add hs.toFinset g (hs.mem_toFinset.2 hF)
  rw [e]
  show (hs.toFinset.erase F ∪ {X, Y}).sum g < hs.toFinset.sum g
  omega

/-- SOURCE LINE: all source curves become one-sided for a given line -/
theorem source_line (hT : Theta) (hA : Access) (hCut : CutInd) (hS : SplitStep) {C : Set ℂ}
    (hC : IsJordan C) (u : ℂ) (c δ : ℝ) (hu : ‖u‖ = 1) (hδ : 0 < δ) (K : Cx C) :
    ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.1 (fun z => (u * z).re + c) δ := by
  obtain ⟨μ, hμ⟩ := hCut u c δ hu hδ
  suffices H : ∀ n, ∀ K : Cx C, K.finite.toFinset.sum (fun F => μ F.1) ≤ n →
      ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.1 (fun z => (u * z).re + c) δ from
    H _ K le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hK
  by_cases hall : ∀ F ∈ K.faces, OneSided F.1 (fun z => (u * z).re + c) δ
  · exact ⟨K, refines_refl K, hall⟩
  push Not at hall
  obtain ⟨F, hF, hns⟩ := hall
  obtain ⟨a, b, hcut, -, -, hdec⟩ := hμ F.1 (K.jordan F hF).1 hns
  obtain ⟨A, B, P', hAB, K1, hK1, hfaces⟩ :=
    source_step hT hA hS hC K hF (segment_poly a b) hcut
  have hlt := sum_lt K.finite K1.finite (fun F => μ F.1) hF hfaces (hdec A B hAB)
  obtain ⟨K', h', hgood⟩ := ih _ (hlt.trans_le hK) K1 le_rfl
  exact ⟨K', refines_trans h' hK1, hgood⟩

/-- one split of a face along a polygonal crosscut of its target curve -/
theorem target_step (hT : Theta) (hA : Access) (hS : SplitStep) {C : Set ℂ} (hC : IsJordan C)
    (K : Cx C) {F : Set ℂ × Set ℂ} (hF : F ∈ K.faces) {P' : Set ℂ} {a b : ℂ} (ha : a ∈ F.1)
    (hb : b ∈ F.1) (hP' : IsPoly P') (hcut : IsCrosscut F.2 P' (K.h a) (K.h b))
    (haA : Accessible F.1 a) (hbA : Accessible F.1 b) : ∃ A B P, IsCrosscut F.1 P a b ∧ IsSplit F.1 A B a b ∧
      IsSplit F.2 (K.h '' A) (K.h '' B) (K.h a) (K.h b) ∧ ∃ K' : Cx C, K'.Refines K ∧
      K'.faces = (K.faces \ {F}) ∪ {(A ∪ P, K.h '' A ∪ P'), (B ∪ P, K.h '' B ∪ P')} := by
  have hab : a ≠ b := fun e => arc_ne hcut.1 (by rw [e])
  obtain ⟨A, B, hAB⟩ := hT.1 F.1 a b (K.jordan F hF).1 ha hb hab
  obtain ⟨P, hP, hcutP⟩ := (hA F.1 (K.jordan F hF).1).2.1 a ha b hb hab haA hbA
  obtain ⟨hAB', K', hK', hfaces⟩ := (hS C hC).2 K F hF P P' A B a b hP hP' hcutP hcut hAB
  exact ⟨A, B, P, hcutP, hAB, hAB', K', hK', hfaces⟩

/-- TARGET LINE induction, for any invariant that makes chord ends accessible and survives
the splits along chords of the line -/
theorem target_line_inv (hT : Theta) (hA : Access) (hCut : CutInd) (hS : SplitStep)
    {C : Set ℂ} (hC : IsJordan C) (u : ℂ) (c δ : ℝ) (hu : ‖u‖ = 1) (hδ : 0 < δ)
    (I : Cx C → Prop)
    (hacc : ∀ K : Cx C, I K → ∀ F ∈ K.faces, ∀ a ∈ F.1, ∀ b ∈ F.1,
      IsCrosscut F.2 (segment ℝ (K.h a) (K.h b)) (K.h a) (K.h b) →
      (u * K.h a).re + c = 0 → (u * K.h b).re + c = 0 → Accessible F.1 a ∧ Accessible F.1 b)
    (hpres : ∀ K K' : Cx C, I K → ∀ F ∈ K.faces, ∀ a ∈ F.1, ∀ b ∈ F.1, ∀ A B P,
      IsCrosscut F.2 (segment ℝ (K.h a) (K.h b)) (K.h a) (K.h b) →
      (u * K.h a).re + c = 0 → (u * K.h b).re + c = 0 → IsCrosscut F.1 P a b →
      IsSplit F.1 A B a b → K'.Refines K → K'.faces = (K.faces \ {F}) ∪
        {(A ∪ P, K.h '' A ∪ segment ℝ (K.h a) (K.h b)),
          (B ∪ P, K.h '' B ∪ segment ℝ (K.h a) (K.h b))} → I K')
    (K : Cx C) (hK : I K) :
    ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.2 (fun z => (u * z).re + c) δ := by
  obtain ⟨μ, hμ⟩ := hCut u c δ hu hδ
  suffices H : ∀ n, ∀ K : Cx C, I K → K.finite.toFinset.sum (fun F => μ F.2) ≤ n →
      ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.2 (fun z => (u * z).re + c) δ from
    H _ K hK le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hK hn
  by_cases hall : ∀ F ∈ K.faces, OneSided F.2 (fun z => (u * z).re + c) δ
  · exact ⟨K, refines_refl K, hall⟩
  push Not at hall
  obtain ⟨F, hF, hns⟩ := hall
  obtain ⟨a', b', hcut, ha0, hb0, hdec⟩ := hμ F.2 (K.jordan F hF).2 hns
  have ha2 : a' ∈ K.h '' F.1 := K.image F hF ▸ hcut.2.1
  have hb2 : b' ∈ K.h '' F.1 := K.image F hF ▸ hcut.2.2.1
  obtain ⟨a, ha, rfl⟩ := ha2
  obtain ⟨b, hb, rfl⟩ := hb2
  obtain ⟨haA, hbA⟩ := hacc K hK F hF a ha b hb hcut ha0 hb0
  obtain ⟨A, B, P, hcutP, hAB, hAB', K1, hK1, hfaces⟩ :=
    target_step hT hA hS hC K hF ha hb (segment_poly _ _) hcut haA hbA
  have hI1 := hpres K K1 hK F hF a ha b hb A B P hcut ha0 hb0 hcutP hAB hK1 hfaces
  have hlt := sum_lt K.finite K1.finite (fun F => μ F.2) hF hfaces (hdec _ _ hAB')
  obtain ⟨K', h', hgood⟩ := ih _ (hlt.trans_le hn) K1 hI1 le_rfl
  exact ⟨K', refines_trans h' hK1, hgood⟩

theorem split_swap {J A B : Set ℂ} {a b : ℂ} (h : IsSplit J A B a b) : IsSplit J B A a b :=
  ⟨h.2.1, h.1, by rw [union_comm, h.2.2.1], by rw [inter_comm, h.2.2.2]⟩

theorem not_mem_ins_self {J : Set ℂ} {z : ℂ} (hz : z ∈ J) : z ∉ ins J := fun h => h.1 hz

/-- accessibility of a point other than the chord ends survives the split, on both sides -/
theorem acc_after_split (hT : Theta) {J P A B : Set ℂ} {a b z : ℂ} (hJ : IsJordan J)
    (hcut : IsCrosscut J P a b) (hAB : IsSplit J A B a b) (hz : z ∈ J) (hza : z ≠ a)
    (hzb : z ≠ b) (hacc : Accessible J z) :
    (z ∈ A ∪ P → Accessible (A ∪ P) z) ∧ (z ∈ B ∪ P → Accessible (B ∪ P) z) := by
  have hP : z ∉ P := fun h => not_mem_ins_self hz (hcut.2.2.2 ⟨h, by simp [hza, hzb]⟩)
  constructor
  · rintro (h | h)
    · exact (hT.2 J P A B a b hJ hcut hAB).2.2.2.2 z h hza hzb hacc
    · exact absurd h hP
  · rintro (h | h)
    · exact (hT.2 J P B A a b hJ hcut (split_swap hAB)).2.2.2.2 z h hza hzb hacc
    · exact absurd h hP

/-- chord ends off C are accessible in the source curve -/
theorem acc_off_C (hA : Access) {C : Set ℂ} (hC : IsJordan C) (K : Cx C)
    {F : Set ℂ × Set ℂ} (hF : F ∈ K.faces) {a : ℂ} (ha : a ∈ F.1) (haC : a ∉ C) : Accessible F.1 a := by
  obtain ⟨γ, hγ, -, hγC⟩ := hC
  have hcl : IsClosed C := hγC ▸ (isCompact_range hγ).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a haC
  obtain ⟨Q, hQ, -, hsub⟩ := K.poly
  refine (hA F.1 (K.jordan F hF).1).2.2 a ha ⟨r, hr, Q, hQ, fun w hw => ?_⟩
  rcases hsub (mem_skel1 K hF hw.1) with h | h
  · exact absurd h (hball hw.2)
  · exact h

theorem arc_symm {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : IsArc P b a := by
  obtain ⟨γ, hc, hi, hr, h0, h1⟩ := h
  refine ⟨γ ∘ unitInterval.symm, hc.comp unitInterval.continuous_symm,
    hi.comp unitInterval.symm_bijective.injective, ?_, by simp [h1], by simp [h0]⟩
  rw [range_comp, unitInterval.symm_bijective.surjective.range_eq, image_univ, hr]

theorem cut_symm {J : Set ℂ} {x y : ℂ} (h : IsCrosscut J (segment ℝ x y) x y) :
    IsCrosscut J (segment ℝ y x) y x := by
  rw [segment_symm]
  refine ⟨arc_symm h.1, h.2.2.1, h.2.1, ?_⟩
  rw [pair_comm]; exact h.2.2.2

theorem ins_skel {C : Set ℂ} (K : Cx C) {F G : Set ℂ × Set ℂ} (hF : F ∈ K.faces)
    (hG : G ∈ K.faces) {y : ℂ} (h1 : y ∈ ins F.2) (h2 : y ∈ G.2) : False := by
  by_cases e : F = G
  · subst e; exact h1.1 h2
  · exact ((K.disj F hF G hG e).2).le_bot ⟨h1, Or.inr h2⟩

theorem ins_skel1 {C : Set ℂ} (K : Cx C) {F G : Set ℂ × Set ℂ} (hF : F ∈ K.faces)
    (hG : G ∈ K.faces) {y : ℂ} (h1 : y ∈ ins F.1) (h2 : y ∈ G.1) : False := by
  by_cases e : F = G
  · subst e; exact h1.1 h2
  · exact ((K.disj F hF G hG e).1).le_bot ⟨h1, Or.inr h2⟩

theorem skel2_mono {C : Set ℂ} {K0 K1 : Cx C} {F : Set ℂ × Set ℂ} (hF : F ∈ K0.faces)
    {A B P S : Set ℂ} {a b : ℂ} (hAB : IsSplit F.1 A B a b)
    (hfaces : K1.faces = (K0.faces \ {F}) ∪ {(A ∪ P, K0.h '' A ∪ S), (B ∪ P, K0.h '' B ∪ S)}) :
    ⋃ G ∈ K0.faces, G.2 ⊆ ⋃ G ∈ K1.faces, G.2 := by
  intro y hy
  obtain ⟨G, hG, hyG⟩ := mem_iUnion₂.1 hy
  by_cases e : G = F
  · subst e
    rw [← K0.image G hG, ← hAB.2.2.1, image_union] at hyG
    rcases hyG with h | h
    · exact mem_biUnion (x := (A ∪ P, K0.h '' A ∪ S)) (by rw [hfaces]; simp) (Or.inl h)
    · exact mem_biUnion (x := (B ∪ P, K0.h '' B ∪ S)) (by rw [hfaces]; simp) (Or.inl h)
  · exact mem_biUnion (s := K1.faces) (by rw [hfaces]; exact Or.inl ⟨hG, e⟩) hyG

/-- TARGET LINE for a line meeting the curves over C only at the images of two points
that are accessible in every face containing them -/
theorem target_line_nice (hT : Theta) (hA : Access) (hCut : CutInd) (hS : SplitStep)
    {C : Set ℂ} (hC : IsJordan C) (u : ℂ) (c δ : ℝ) (hu : ‖u‖ = 1) (hδ : 0 < δ) (K : Cx C)
    (z : Bool → ℂ) (hzC : ∀ i, z i ∈ C)
    (hz : ∀ F ∈ K.faces, ∀ i, z i ∈ F.1 → Accessible F.1 (z i))
    (hon : ∀ a ∈ C, (u * K.h a).re + c = 0 → ∃ i, a = z i)
    (hdir : ∀ i x y, x ≠ K.h (z i) → y ≠ K.h (z i) → (u * x).re + c = 0 →
      (u * y).re + c = 0 → x ∈ ins Sq ∪ Sq → y ∈ ins Sq ∪ Sq →
      ∃ y', y' ∈ segment ℝ (K.h (z i)) x ∧ y' ∈ segment ℝ (K.h (z i)) y ∧
        y' ≠ K.h (z i) ∧ y' ≠ y) :
    ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.2 (fun z => (u * z).re + c) δ := by
  have hskel : ∀ K' : Cx C, K'.Refines K → ∀ a ∈ C, K'.h a = K.h a :=
    fun K' h a ha => h.2.1 (K.bdry.1 ha)
  have hsq : ∀ K' : Cx C, ∀ F ∈ K'.faces, ∀ y ∈ F.2, y ∈ ins Sq ∪ Sq := fun K' F hF y hy => by
    rw [K'.cover']; exact mem_biUnion hF (Or.inr hy)
  refine target_line_inv hT hA hCut hS hC u c δ hu hδ
    (fun K' => K'.Refines K ∧ ∀ i, (∀ F ∈ K'.faces, z i ∈ F.1 → Accessible F.1 (z i)) ∨
      ∃ w, w ≠ K.h (z i) ∧ (u * w).re + c = 0 ∧ w ∈ ins Sq ∪ Sq ∧
        segment ℝ (K.h (z i)) w ⊆ ⋃ G ∈ K'.faces, G.2) ?_ ?_ K
    ⟨refines_refl K, fun i => Or.inl fun F hF h => hz F hF i h⟩
  · rintro K' ⟨hK', hI⟩ F hF a ha b hb hcut ha0 hb0
    have key : ∀ x ∈ F.1, ∀ y ∈ F.1,
        IsCrosscut F.2 (segment ℝ (K'.h x) (K'.h y)) (K'.h x) (K'.h y) →
        (u * K'.h x).re + c = 0 → (u * K'.h y).re + c = 0 → Accessible F.1 x := by
      intro x hx y hy hc hx0 hy0
      by_cases hxC : x ∈ C
      · obtain ⟨i, rfl⟩ := hon _ hxC (by rwa [← hskel K' hK' _ hxC])
        rcases hI i with h | ⟨w, hw, hwl, hwsq, hseg⟩
        · exact h F hF hx
        · exfalso
          have hp := hskel K' hK' _ hxC
          have hyne : K'.h y ≠ K.h (z i) := fun e => arc_ne hc.1 (by rw [e, hp])
          have hy2 : K'.h y ∈ F.2 := K'.image F hF ▸ mem_image_of_mem _ hy
          obtain ⟨y', h1, h2, h3, h4⟩ :=
            hdir i w (K'.h y) hw hyne hwl hy0 hwsq (hsq K' F hF _ hy2)
          have hin : y' ∈ ins F.2 := by
            refine hc.2.2.2 ⟨by rwa [hp], ?_⟩
            simp only [mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨by rwa [hp], h4⟩
          obtain ⟨G, hG, hyG⟩ := mem_iUnion₂.1 (hseg h1)
          exact ins_skel K' hF hG hin hyG
      · exact acc_off_C hA hC K' hF hx hxC
    exact ⟨key a ha b hb hcut ha0 hb0, key b hb a ha (cut_symm hcut) hb0 ha0⟩
  · rintro K0 K1 ⟨hK0, hI⟩ F hF a ha b hb A B P hcut ha0 hb0 hcutP hAB hK1 hfaces
    refine ⟨refines_trans hK1 hK0, fun i => ?_⟩
    have hsk := skel2_mono hF hAB hfaces
    have hp := hskel K0 hK0 _ (hzC i)
    have hnew : segment ℝ (K0.h a) (K0.h b) ⊆ ⋃ G ∈ K1.faces, G.2 := fun y hy =>
      mem_biUnion (x := (A ∪ P, K0.h '' A ∪ segment ℝ (K0.h a) (K0.h b)))
        (by rw [hfaces]; simp) (Or.inr hy)
    have hne : K0.h a ≠ K0.h b := arc_ne hcut.1
    have ha2 : K0.h a ∈ F.2 := K0.image F hF ▸ mem_image_of_mem _ ha
    have hb2 : K0.h b ∈ F.2 := K0.image F hF ▸ mem_image_of_mem _ hb
    rcases hI i with h | ⟨w, hw, hwl, hwsq, hseg⟩
    · by_cases hia : z i = a
      · subst hia
        exact Or.inr ⟨K0.h b, by rw [← hp]; exact hne.symm, hb0, hsq K0 F hF _ hb2,
          by rw [← hp]; exact hnew⟩
      by_cases hib : z i = b
      · subst hib
        refine Or.inr ⟨K0.h a, by rw [← hp]; exact hne, ha0, hsq K0 F hF _ ha2, ?_⟩
        rw [← hp, segment_symm]; exact hnew
      left
      intro G hG hzG
      rw [hfaces] at hG
      rcases hG with ⟨hG, -⟩ | hG
      · exact h G hG hzG
      have hzF : ∀ {X : Set ℂ}, z i ∈ X ∪ P → X ⊆ F.1 → z i ∈ F.1 := by
        intro X hX hXF
        rcases hX with hX | hX
        · exact hXF hX
        · exfalso
          have hin := hcutP.2.2.2 ⟨hX, by simp [hia, hib]⟩
          obtain ⟨G', hG', hzG'⟩ := mem_iUnion₂.1 (K0.bdry.1 (hzC i))
          exact ins_skel1 K0 hF hG' hin hzG'
      have hA' : A ⊆ F.1 := hAB.2.2.1 ▸ subset_union_left
      have hB' : B ⊆ F.1 := hAB.2.2.1 ▸ subset_union_right
      simp only [mem_insert_iff, mem_singleton_iff] at hG
      rcases hG with rfl | rfl
      · have hzF' := hzF hzG hA'
        exact (acc_after_split hT (K0.jordan F hF).1 hcutP hAB hzF' hia hib
          (h F hF hzF')).1 hzG
      · have hzF' := hzF hzG hB'
        exact (acc_after_split hT (K0.jordan F hF).1 hcutP hAB hzF' hia hib
          (h F hF hzF')).2 hzG
    · exact Or.inr ⟨w, hw, hwl, hwsq, hseg.trans hsk⟩

theorem poly_closed {Q : Set ℂ} (hQ : IsPoly Q) : IsClosed Q := by
  obtain ⟨s, rfl⟩ := hQ
  refine isClosed_biUnion_finset fun p _ => ?_
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- near a point off the polygonal part, every source curve lies in C -/
theorem local_in_C {C Q : Set ℂ} (K : Cx C) (hQ : IsPoly Q)
    (hsub : (⋃ F ∈ K.faces, F.1) ⊆ C ∪ Q) {z : ℂ} (hz : z ∉ Q) :
    ∃ r > 0, ∀ F ∈ K.faces, F.1 ∩ ball z r ⊆ C := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (poly_closed hQ).isOpen_compl z hz
  refine ⟨r, hr, fun F hF w hw => ?_⟩
  rcases hsub (mem_skel1 K hF hw.1) with h | h
  · exact h
  · exact absurd h (hball hw.2)

/-- a preconnected set inside the union of the open faces lies in one face -/
theorem conn_one_face (hJ : JCT) {C : Set ℂ} (K : Cx C) {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ ⋃ G ∈ K.faces, ins G.1) {y : ℂ} (hy : y ∈ S) :
    ∃ F ∈ K.faces, S ⊆ ins F.1 := by
  obtain ⟨F, hF, hyF⟩ := mem_iUnion₂.1 (hsub hy)
  refine ⟨F, hF, hS.subset_left_of_subset_union (u := ins F.1)
    (v := ⋃ G ∈ K.faces \ {F}, ins G.1) (hJ _ (K.jordan F hF).1).1
    (isOpen_biUnion fun G hG => (hJ _ (K.jordan G hG.1).1).1) ?_ ?_ ⟨y, hy, hyF⟩⟩
  · rw [disjoint_iUnion₂_right]
    intro G hG
    exact ((K.disj F hF G hG.1 (Ne.symm hG.2)).1).mono_right subset_union_left
  · intro x hx
    obtain ⟨G, hG, hxG⟩ := mem_iUnion₂.1 (hsub hx)
    by_cases e : G = F
    · subst e; exact Or.inl hxG
    · exact Or.inr (mem_biUnion ⟨hG, e⟩ hxG)

/-- one-sidedness for lines at spacing d bounds the width in one direction -/
theorem width {S : Set ℂ} {φ : ℂ → ℝ} {δ d R : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (hgood : ∀ k : ℤ, |k * d| ≤ R →
      (∀ z ∈ S, φ z + -(k * d) ≤ δ) ∨ ∀ z ∈ S, -δ ≤ φ z + -(k * d))
    (hR : ∀ z ∈ S, |φ z| ≤ R - d - δ) : ∀ z ∈ S, ∀ w ∈ S, φ w - φ z ≤ d + 2 * δ := by
  intro z hz w hw
  by_contra hlt
  push Not at hlt
  set k : ℤ := ⌊(φ z + δ) / d⌋ + 1
  have e1 : (φ z + δ) / d < k := by simp only [k]; push_cast; exact Int.lt_floor_add_one _
  have e2 : (k : ℝ) ≤ (φ z + δ) / d + 1 := by
    simp only [k]; push_cast; linarith [Int.floor_le ((φ z + δ) / d)]
  have e1' : φ z + δ < k * d := by rwa [div_lt_iff₀ hd] at e1
  have e2' : (k : ℝ) * d ≤ φ z + δ + d := by
    have := mul_le_mul_of_nonneg_right e2 hd.le
    rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
  have hzR := hR z hz
  have hk : |k * d| ≤ R := by
    rw [abs_le] at hzR ⊢; constructor <;> linarith
  rcases hgood k hk with h | h
  · have := h w hw; linarith
  · have := h z hz; linarith

/-- iterating refinements for finitely many monotone properties -/
theorem iterate {C : Set ℂ} {ι : Type*} (P : ι → Set ℂ × Set ℂ → Prop)
    (hmono : ∀ i F G, ins F.1 ⊆ ins G.1 → ins F.2 ⊆ ins G.2 → P i G → P i F)
    (L : List ι) (hstep : ∀ i ∈ L, ∀ K : Cx C, ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, P i F)
    (K : Cx C) : ∃ K' : Cx C, K'.Refines K ∧ ∀ i ∈ L, ∀ F ∈ K'.faces, P i F := by
  induction L generalizing K with
  | nil => exact ⟨K, refines_refl K, by simp⟩
  | cons p L ih =>
    obtain ⟨K1, h1, g1⟩ := hstep p (by simp) K
    obtain ⟨K2, h2, g2⟩ := ih (fun q hq => hstep q (by simp [hq])) K1
    refine ⟨K2, refines_trans h2 h1, fun q hq F hF => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨G, hG, hs1, hs2⟩ := h2.2.2 F hF
      exact hmono q F G hs1 hs2 (g1 G hG)
    · exact g2 q hq F hF

theorem ins_bounded (hJ : JCT) {C : Set ℂ} (hC : IsJordan C) :
    Bornology.IsBounded (ins C ∪ C) := by
  have hC' := hC
  obtain ⟨γ, hγ, -, rfl⟩ := hC
  refine Bornology.IsBounded.union ?_ (isCompact_range hγ).isBounded
  rcases (ins (range γ)).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; exact Bornology.isBounded_empty
  refine hz.2.subset ?_
  exact (hJ _ hC').2.1.isPreconnected.subset_connectedComponentIn hz (fun w hw => hw.1)

theorem diam_le (hJ : JCT) {J : Set ℂ} (hJJ : IsJordan J) {ε : ℝ} (hε : 0 ≤ ε)
    (hre : ∀ z ∈ ins J, ∀ w ∈ ins J, w.re - z.re ≤ ε / 4)
    (him : ∀ z ∈ ins J, ∀ w ∈ ins J, w.im - z.im ≤ ε / 4) : diam (ins J ∪ J) ≤ ε := by
  have e : ins J ∪ J = closure (ins J) := by
    rw [closure_eq_self_union_frontier, (hJ J hJJ).2.2.2.1]
  rw [e, Metric.diam_closure]
  refine diam_le_of_forall_dist_le hε fun z hz w hw => ?_
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have h1 := hre z hz w hw
  have h2 := hre w hw z hz
  have h3 := him z hz w hw
  have h4 := him w hw z hz
  have h5 : |z.re - w.re| ≤ ε / 4 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h6 : |z.im - w.im| ≤ ε / 4 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  linarith

theorem k_mem {k : ℤ} {d R : ℝ} (hd : 0 < d) (h : |k * d| ≤ R) :
    k ∈ Finset.Icc (-⌈R / d⌉) ⌈R / d⌉ := by
  rw [abs_mul, abs_of_pos hd, ← le_div_iff₀ hd] at h
  have h2 := h.trans (Int.le_ceil _)
  rw [← Int.cast_abs] at h2
  have h3 := abs_le.1 (Int.cast_le.mp h2)
  exact Finset.mem_Icc.2 h3

/-- the two line directions -/
def uu (v : Bool) : ℂ := if v then 1 else -Complex.I

theorem norm_uu (v : Bool) : ‖uu v‖ = 1 := by cases v <;> simp [uu]

theorem uu_true (z : ℂ) : (uu true * z).re = z.re := by simp [uu]

theorem uu_false (z : ℂ) : (uu false * z).re = z.im := by simp [uu]

/-- one-sidedness of the source (first flag) or target curve for the k-th line -/
def PP (d δ : ℝ) (i : ℤ × Bool × Bool) (F : Set ℂ × Set ℂ) : Prop :=
  OneSided (if i.2.1 then F.1 else F.2) (fun z => (uu i.2.2 * z).re + -(i.1 * d)) δ

/-- TARGET LINE for exact vertical and horizontal lines, with slack δ -/
def TargetLine : Prop := ∀ (C : Set ℂ), IsJordan C → ∀ (K : Cx C) (u : ℂ) (c δ : ℝ),
  (u = 1 ∨ u = -Complex.I) → 0 < δ →
    ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.2 (fun z => (u * z).re + c) δ

theorem bound_sq (hSq : SqFacts) {z : ℂ} (hz : z ∈ ins Sq ∪ Sq) : |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  have : max |z.re| |z.im| ≤ 1 := by
    rcases hz with hz | hz
    · rw [hSq.2.2] at hz; exact le_of_lt hz
    · exact le_of_eq hz
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

theorem dir_gen {p q x y : ℂ} {tx ty : ℝ} (hpq : p ≠ q) (htx : 0 < tx) (hty : 0 < ty)
    (hx : x = p + tx • (q - p)) (hy : y = p + ty • (q - p)) :
    ∃ y', y' ∈ segment ℝ p x ∧ y' ∈ segment ℝ p y ∧ y' ≠ p ∧ y' ≠ y := by
  set m := min tx ty
  have hm : 0 < m := lt_min htx hty
  have hmx : m ≤ tx := min_le_left _ _
  have hmy : m ≤ ty := min_le_right _ _
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  refine ⟨p + (m / 2) • (q - p), ?_, ?_, ?_, ?_⟩
  · rw [segment_eq_image']
    refine ⟨m / 2 / tx, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one htx]; linarith
    · rw [hx, add_sub_cancel_left]; dsimp only; rw [smul_smul, div_mul_cancel₀ _ htx.ne']
  · rw [segment_eq_image']
    refine ⟨m / 2 / ty, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hty]; linarith
    · rw [hy, add_sub_cancel_left]; dsimp only; rw [smul_smul, div_mul_cancel₀ _ hty.ne']
  · intro e
    have : (m / 2) • (q - p) = 0 := by
      have := congrArg (· - p) e; simpa using this
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact hqp h
  · intro e
    rw [hy] at e
    have : (m / 2 - ty) • (q - p) = 0 := by
      rw [sub_smul]; have := congrArg (· - p) e; simp only [add_sub_cancel_left] at this
      rw [this, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact hqp h

/-- vertical nice points: preimages of points of the top and bottom sides near a given
abscissa that are accessible in every face containing them -/
def NiceV : Prop := ∀ (C : Set ℂ), IsJordan C → ∀ (K : Cx C) (x₀ η : ℝ), |x₀| < 1 → 0 < η →
  ∃ z₁ ∈ C, ∃ z₂ ∈ C, (K.h z₁).im = 1 ∧ (K.h z₂).im = -1 ∧ |(K.h z₁).re| < 1 ∧
    |(K.h z₂).re| < 1 ∧ |(K.h z₁).re - x₀| < η ∧ |(K.h z₂).re - x₀| < η ∧
    ∀ F ∈ K.faces, (z₁ ∈ F.1 → Accessible F.1 z₁) ∧ (z₂ ∈ F.1 → Accessible F.1 z₂)

theorem sqrt_bounds (e : ℝ) : 0 < √(e ^ 2 + 4) ∧ √(e ^ 2 + 4) ≤ |e| + 2 ∧
    √(e ^ 2 + 4) ^ 2 = e ^ 2 + 4 := by
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_, Real.sq_sqrt (by positivity)⟩
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg e, sq_abs e]

/-- TARGET LINE for vertical lines, from nice points -/
theorem targetV (hT : Theta) (hA : Access) (hCut : CutInd) (hS : SplitStep) (hSq : SqFacts)
    (hN : NiceV) {C : Set ℂ} (hC : IsJordan C) (K : Cx C) (c δ : ℝ) (hδ : 0 < δ) :
    ∃ K' : Cx C, K'.Refines K ∧ ∀ F ∈ K'.faces, OneSided F.2 (fun z => ((1 : ℂ) * z).re + c) δ := by
  have hbd : ∀ K' : Cx C, ∀ F ∈ K'.faces, ∀ z ∈ ins F.2, |z.re| ≤ 1 ∧ |z.im| ≤ 1 :=
    fun K' F hF z hz => bound_sq hSq (by rw [K'.cover']; exact mem_biUnion hF (Or.inl hz))
  by_cases hc : |c| < 1
  swap
  · refine ⟨K, refines_refl K, fun F hF => ?_⟩
    push Not at hc
    rcases le_or_gt 0 c with h0 | h0
    · right; intro z hz
      have := abs_le.1 (hbd K F hF z hz).1
      rw [abs_of_nonneg h0] at hc; simp only [one_mul]; linarith
    · left; intro z hz
      have := abs_le.1 (hbd K F hF z hz).1
      rw [abs_of_neg h0] at hc; simp only [one_mul]; linarith
  obtain ⟨z₁, hz₁, z₂, hz₂, hi₁, hi₂, hr₁, hr₂, hd₁, hd₂, hacc⟩ :=
    hN C hC K (-c) (min (δ / 8) 1) (by rwa [abs_neg]) (by positivity)
  have hη : min (δ / 8) 1 ≤ δ / 8 := min_le_left _ _
  have hη1 : min (δ / 8) 1 ≤ 1 := min_le_right _ _
  set η := min (δ / 8) 1
  set x₁ := (K.h z₁).re
  set x₂ := (K.h z₂).re
  obtain ⟨hn0, hn1, hn2⟩ := sqrt_bounds (x₁ - x₂)
  set n := √((x₁ - x₂) ^ 2 + 4)
  set u : ℂ := ⟨2 / n, (x₁ - x₂) / n⟩
  set c' : ℝ := -(2 * x₁ - (x₁ - x₂)) / n
  have hf : ∀ q : ℂ, (u * q).re + c' = (2 * (q.re - x₁) - (x₁ - x₂) * (q.im - 1)) / n := by
    intro q; simp only [u, c', Complex.mul_re]; field_simp; ring
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    field_simp; nlinarith [hn2]
  have hp₁ : K.h z₁ = ⟨x₁, 1⟩ := Complex.ext rfl hi₁
  have hp₂ : K.h z₂ = ⟨x₂, -1⟩ := Complex.ext rfl hi₂
  have hline : ∀ q : ℂ, (u * q).re + c' = 0 ↔ 2 * (q.re - x₁) = (x₁ - x₂) * (q.im - 1) := by
    intro q; rw [hf, div_eq_zero_iff, sub_eq_zero]; simp [hn0.ne']
  have he : |x₁ - x₂| ≤ 2 * η := by
    rw [abs_lt] at hd₁ hd₂; rw [abs_le]; constructor <;> linarith
  have hinj : ∀ a ∈ C, ∀ b ∈ C, K.h a = K.h b → a = b :=
    fun a ha b hb h => K.inj (K.bdry.1 ha) (K.bdry.1 hb) h
  have hx₁ := abs_lt.1 hr₁
  have hx₂ := abs_lt.1 hr₂
  refine (fun key => ?_) (target_line_nice hT hA hCut hS hC u c' (δ / 4) hu (by positivity) K
    (fun b => if b then z₁ else z₂) (by intro i; cases i <;> simpa)
    (by intro F hF i; cases i; exacts [(hacc F hF).2, (hacc F hF).1]) ?_ ?_)
  · obtain ⟨K', hK', hgood⟩ := key
    refine ⟨K', hK', fun F hF => ?_⟩
    have hE : ∀ z ∈ ins F.2, |(x₁ - x₂) * (z.im - 1)| ≤ 2 * |x₁ - x₂| := by
      intro z hz
      have h2 : |z.im - 1| ≤ 2 := by
        have := abs_le.1 (hbd K' F hF z hz).2; rw [abs_le]; constructor <;> linarith
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hnd : δ / 4 * n ≤ δ := by
      have := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ δ / 4)
      nlinarith
    rcases hgood F hF with h | h
    · left; intro z hz
      have h1 : (u * z).re + c' ≤ δ / 4 := h z hz
      rw [hf, div_le_iff₀ hn0] at h1
      have := abs_le.1 (hE z hz)
      have := abs_lt.1 hd₁
      simp only [one_mul]; linarith
    · right; intro z hz
      have h1 : -(δ / 4) ≤ (u * z).re + c' := h z hz
      rw [hf, le_div_iff₀ hn0] at h1
      have := abs_le.1 (hE z hz)
      have := abs_lt.1 hd₁
      simp only [one_mul]; nlinarith
  · intro a ha h0
    have hq : K.h a ∈ Sq := K.bdry.2 ▸ mem_image_of_mem _ ha
    rw [hline] at h0
    have hq' : max |(K.h a).re| |(K.h a).im| = 1 := hq
    by_cases him1 : (K.h a).im = 1
    · refine ⟨true, hinj _ ha _ hz₁ ?_⟩
      show K.h a = K.h z₁
      rw [hp₁]; apply Complex.ext
      · show (K.h a).re = x₁
        rw [him1] at h0; linarith
      · exact him1
    by_cases him2 : (K.h a).im = -1
    · refine ⟨false, hinj _ ha _ hz₂ ?_⟩
      show K.h a = K.h z₂
      rw [hp₂]; apply Complex.ext
      · show (K.h a).re = x₂
        rw [him2] at h0; linarith
      · exact him2
    exfalso
    have hle : |(K.h a).im| ≤ 1 := hq' ▸ le_max_right _ _
    have hlt : |(K.h a).im| < 1 := by
      rcases (abs_le.1 hle) with ⟨l, r⟩
      rw [abs_lt]; constructor
      · exact lt_of_le_of_ne l (fun e => him2 e.symm)
      · exact lt_of_le_of_ne r him1
    have hre : |(K.h a).re| = 1 := by
      rcases max_choice |(K.h a).re| |(K.h a).im| with e | e <;> rw [e] at hq'
      · exact hq'
      · linarith
    have t1 := abs_lt.1 hlt
    have hr : (K.h a).re = x₁ * ((1 + (K.h a).im) / 2) + x₂ * ((1 - (K.h a).im) / 2) := by
      linear_combination h0 / 2
    have a1 : 0 < (1 + (K.h a).im) / 2 := by linarith
    have a2 : 0 < (1 - (K.h a).im) / 2 := by linarith
    have b1 := mul_lt_mul_of_pos_right hx₁.2 a1
    have b2 := mul_lt_mul_of_pos_right hx₂.2 a2
    have b3 := mul_lt_mul_of_pos_right hx₁.1 a1
    have b4 := mul_lt_mul_of_pos_right hx₂.1 a2
    rcases abs_eq (zero_le_one) |>.1 hre with e | e <;> linarith
  · intro i x y hx hy hxl hyl hxs hys
    rw [hline] at hxl hyl
    have bx := abs_le.1 (bound_sq hSq hxs).2
    have byy := abs_le.1 (bound_sq hSq hys).2
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      have hxi : -1 < x.im := by
        rcases lt_or_eq_of_le bx.1 with h | h
        · exact h
        · exfalso; apply hx; rw [hp₂]; apply Complex.ext <;> simp only [← h]
          rw [← h] at hxl; linarith
      have hyi : -1 < y.im := by
        rcases lt_or_eq_of_le byy.1 with h | h
        · exact h
        · exfalso; apply hy; rw [hp₂]; apply Complex.ext <;> simp only [← h]
          rw [← h] at hyl; linarith
      refine dir_gen (q := K.h z₁) (tx := (1 + x.im) / 2) (ty := (1 + y.im) / 2) ?_
        (by linarith) (by linarith) ?_ ?_
      · intro e; have := congrArg Complex.im e; rw [hi₁, hi₂] at this; norm_num at this
      · have e1 : x.re = x₂ + (1 + x.im) / 2 * (x₁ - x₂) := by linear_combination (1 / 2 : ℝ) * hxl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]
      · have e1 : y.re = x₂ + (1 + y.im) / 2 * (x₁ - x₂) := by linear_combination (1 / 2 : ℝ) * hyl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]
    · simp only [↓reduceIte] at hx hy ⊢
      have hxi : x.im < 1 := by
        rcases lt_or_eq_of_le bx.2 with h | h
        · exact h
        · exfalso; apply hx; rw [hp₁]; apply Complex.ext <;> simp only [h]
          rw [h] at hxl; linarith
      have hyi : y.im < 1 := by
        rcases lt_or_eq_of_le byy.2 with h | h
        · exact h
        · exfalso; apply hy; rw [hp₁]; apply Complex.ext <;> simp only [h]
          rw [h] at hyl; linarith
      refine dir_gen (q := K.h z₂) (tx := (1 - x.im) / 2) (ty := (1 - y.im) / 2) ?_
        (by linarith) (by linarith) ?_ ?_
      · intro e; have := congrArg Complex.im e; rw [hi₁, hi₂] at this; norm_num at this
      · have e1 : x.re = x₁ + (1 - x.im) / 2 * (x₂ - x₁) := by linear_combination (1 / 2 : ℝ) * hxl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]
      · have e1 : y.re = x₁ + (1 - y.im) / 2 * (x₂ - x₁) := by linear_combination (1 / 2 : ℝ) * hyl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]

/-- horizontal nice points: preimages of points of the right and left sides near a given
ordinate that are accessible in every face containing them -/
def NiceH : Prop := ∀ (C : Set ℂ), IsJordan C → ∀ (K : Cx C) (x₀ η : ℝ), |x₀| < 1 → 0 < η →
  ∃ z₁ ∈ C, ∃ z₂ ∈ C, (K.h z₁).re = 1 ∧ (K.h z₂).re = -1 ∧ |(K.h z₁).im| < 1 ∧
    |(K.h z₂).im| < 1 ∧ |(K.h z₁).im - x₀| < η ∧ |(K.h z₂).im - x₀| < η ∧
    ∀ F ∈ K.faces, (z₁ ∈ F.1 → Accessible F.1 z₁) ∧ (z₂ ∈ F.1 → Accessible F.1 z₂)

theorem negI_re (z : ℂ) : (-Complex.I * z).re = z.im := by simp

/-- TARGET LINE for horizontal lines, from nice points -/
theorem targetH (hT : Theta) (hA : Access) (hCut : CutInd) (hS : SplitStep) (hSq : SqFacts)
    (hN : NiceH) {C : Set ℂ} (hC : IsJordan C) (K : Cx C) (c δ : ℝ) (hδ : 0 < δ) :
    ∃ K' : Cx C, K'.Refines K ∧
      ∀ F ∈ K'.faces, OneSided F.2 (fun z => (-Complex.I * z).re + c) δ := by
  have hbd : ∀ K' : Cx C, ∀ F ∈ K'.faces, ∀ z ∈ ins F.2, |z.re| ≤ 1 ∧ |z.im| ≤ 1 :=
    fun K' F hF z hz => bound_sq hSq (by rw [K'.cover']; exact mem_biUnion hF (Or.inl hz))
  by_cases hc : |c| < 1
  swap
  · refine ⟨K, refines_refl K, fun F hF => ?_⟩
    push Not at hc
    rcases le_or_gt 0 c with h0 | h0
    · right; intro z hz
      have := abs_le.1 (hbd K F hF z hz).2
      rw [abs_of_nonneg h0] at hc; simp only [negI_re]; linarith
    · left; intro z hz
      have := abs_le.1 (hbd K F hF z hz).2
      rw [abs_of_neg h0] at hc; simp only [negI_re]; linarith
  obtain ⟨z₁, hz₁, z₂, hz₂, hi₁, hi₂, hr₁, hr₂, hd₁, hd₂, hacc⟩ :=
    hN C hC K (-c) (min (δ / 8) 1) (by rwa [abs_neg]) (by positivity)
  have hη : min (δ / 8) 1 ≤ δ / 8 := min_le_left _ _
  have hη1 : min (δ / 8) 1 ≤ 1 := min_le_right _ _
  set η := min (δ / 8) 1
  set x₁ := (K.h z₁).im
  set x₂ := (K.h z₂).im
  obtain ⟨hn0, hn1, hn2⟩ := sqrt_bounds (x₁ - x₂)
  set n := √((x₁ - x₂) ^ 2 + 4)
  set u : ℂ := ⟨-(x₁ - x₂) / n, -2 / n⟩
  set c' : ℝ := -(2 * x₁ - (x₁ - x₂)) / n
  have hf : ∀ q : ℂ, (u * q).re + c' = (2 * (q.im - x₁) - (x₁ - x₂) * (q.re - 1)) / n := by
    intro q; simp only [u, c', Complex.mul_re]; field_simp; ring
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    field_simp; nlinarith [hn2]
  have hp₁ : K.h z₁ = ⟨1, x₁⟩ := Complex.ext hi₁ rfl
  have hp₂ : K.h z₂ = ⟨-1, x₂⟩ := Complex.ext hi₂ rfl
  have hline : ∀ q : ℂ, (u * q).re + c' = 0 ↔ 2 * (q.im - x₁) = (x₁ - x₂) * (q.re - 1) := by
    intro q; rw [hf, div_eq_zero_iff, sub_eq_zero]; simp [hn0.ne']
  have he : |x₁ - x₂| ≤ 2 * η := by
    rw [abs_lt] at hd₁ hd₂; rw [abs_le]; constructor <;> linarith
  have hinj : ∀ a ∈ C, ∀ b ∈ C, K.h a = K.h b → a = b :=
    fun a ha b hb h => K.inj (K.bdry.1 ha) (K.bdry.1 hb) h
  have hx₁ := abs_lt.1 hr₁
  have hx₂ := abs_lt.1 hr₂
  refine (fun key => ?_) (target_line_nice hT hA hCut hS hC u c' (δ / 4) hu (by positivity) K
    (fun b => if b then z₁ else z₂) (by intro i; cases i <;> simpa)
    (by intro F hF i; cases i; exacts [(hacc F hF).2, (hacc F hF).1]) ?_ ?_)
  · obtain ⟨K', hK', hgood⟩ := key
    refine ⟨K', hK', fun F hF => ?_⟩
    have hE : ∀ z ∈ ins F.2, |(x₁ - x₂) * (z.re - 1)| ≤ 2 * |x₁ - x₂| := by
      intro z hz
      have h2 : |z.re - 1| ≤ 2 := by
        have := abs_le.1 (hbd K' F hF z hz).1; rw [abs_le]; constructor <;> linarith
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hnd : δ / 4 * n ≤ δ := by
      have := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ δ / 4)
      nlinarith
    rcases hgood F hF with h | h
    · left; intro z hz
      have h1 : (u * z).re + c' ≤ δ / 4 := h z hz
      rw [hf, div_le_iff₀ hn0] at h1
      have := abs_le.1 (hE z hz)
      have := abs_lt.1 hd₁
      simp only [negI_re]; linarith
    · right; intro z hz
      have h1 : -(δ / 4) ≤ (u * z).re + c' := h z hz
      rw [hf, le_div_iff₀ hn0] at h1
      have := abs_le.1 (hE z hz)
      have := abs_lt.1 hd₁
      simp only [negI_re]; nlinarith
  · intro a ha h0
    have hq : K.h a ∈ Sq := K.bdry.2 ▸ mem_image_of_mem _ ha
    rw [hline] at h0
    have hq' : max |(K.h a).re| |(K.h a).im| = 1 := hq
    by_cases him1 : (K.h a).re = 1
    · refine ⟨true, hinj _ ha _ hz₁ ?_⟩
      show K.h a = K.h z₁
      rw [hp₁]; apply Complex.ext
      · exact him1
      · show (K.h a).im = x₁
        rw [him1] at h0; linarith
    by_cases him2 : (K.h a).re = -1
    · refine ⟨false, hinj _ ha _ hz₂ ?_⟩
      show K.h a = K.h z₂
      rw [hp₂]; apply Complex.ext
      · exact him2
      · show (K.h a).im = x₂
        rw [him2] at h0; linarith
    exfalso
    have hle : |(K.h a).re| ≤ 1 := hq' ▸ le_max_left _ _
    have hlt : |(K.h a).re| < 1 := by
      rcases (abs_le.1 hle) with ⟨l, r⟩
      rw [abs_lt]; constructor
      · exact lt_of_le_of_ne l (fun e => him2 e.symm)
      · exact lt_of_le_of_ne r him1
    have hre : |(K.h a).im| = 1 := by
      rcases max_choice |(K.h a).re| |(K.h a).im| with e | e <;> rw [e] at hq'
      · linarith
      · exact hq'
    have t1 := abs_lt.1 hlt
    have hr : (K.h a).im = x₁ * ((1 + (K.h a).re) / 2) + x₂ * ((1 - (K.h a).re) / 2) := by
      linear_combination h0 / 2
    have a1 : 0 < (1 + (K.h a).re) / 2 := by linarith
    have a2 : 0 < (1 - (K.h a).re) / 2 := by linarith
    have b1 := mul_lt_mul_of_pos_right hx₁.2 a1
    have b2 := mul_lt_mul_of_pos_right hx₂.2 a2
    have b3 := mul_lt_mul_of_pos_right hx₁.1 a1
    have b4 := mul_lt_mul_of_pos_right hx₂.1 a2
    rcases abs_eq (zero_le_one) |>.1 hre with e | e <;> linarith
  · intro i x y hx hy hxl hyl hxs hys
    rw [hline] at hxl hyl
    have bx := abs_le.1 (bound_sq hSq hxs).1
    have byy := abs_le.1 (bound_sq hSq hys).1
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      have hxi : -1 < x.re := by
        rcases lt_or_eq_of_le bx.1 with h | h
        · exact h
        · exfalso; apply hx; rw [hp₂]; apply Complex.ext <;> simp only [← h]
          rw [← h] at hxl; linarith
      have hyi : -1 < y.re := by
        rcases lt_or_eq_of_le byy.1 with h | h
        · exact h
        · exfalso; apply hy; rw [hp₂]; apply Complex.ext <;> simp only [← h]
          rw [← h] at hyl; linarith
      refine dir_gen (q := K.h z₁) (tx := (1 + x.re) / 2) (ty := (1 + y.re) / 2) ?_
        (by linarith) (by linarith) ?_ ?_
      · intro e; have := congrArg Complex.re e; rw [hi₁, hi₂] at this; norm_num at this
      · have e1 : x.im = x₂ + (1 + x.re) / 2 * (x₁ - x₂) := by linear_combination (1 / 2 : ℝ) * hxl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]
      · have e1 : y.im = x₂ + (1 + y.re) / 2 * (x₁ - x₂) := by linear_combination (1 / 2 : ℝ) * hyl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]
    · simp only [↓reduceIte] at hx hy ⊢
      have hxi : x.re < 1 := by
        rcases lt_or_eq_of_le bx.2 with h | h
        · exact h
        · exfalso; apply hx; rw [hp₁]; apply Complex.ext <;> simp only [h]
          rw [h] at hxl; linarith
      have hyi : y.re < 1 := by
        rcases lt_or_eq_of_le byy.2 with h | h
        · exact h
        · exfalso; apply hy; rw [hp₁]; apply Complex.ext <;> simp only [h]
          rw [h] at hyl; linarith
      refine dir_gen (q := K.h z₂) (tx := (1 - x.re) / 2) (ty := (1 - y.re) / 2) ?_
        (by linarith) (by linarith) ?_ ?_
      · intro e; have := congrArg Complex.re e; rw [hi₁, hi₂] at this; norm_num at this
      · have e1 : x.im = x₁ + (1 - x.re) / 2 * (x₂ - x₁) := by linear_combination (1 / 2 : ℝ) * hxl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]
      · have e1 : y.im = x₁ + (1 - y.re) / 2 * (x₂ - x₁) := by linear_combination (1 / 2 : ℝ) * hyl
        apply Complex.ext <;> simp [hp₁, hp₂] <;> linarith [e1]

/-- TARGET LINE from nice points -/
theorem targetLine_of_nice (hT : Theta) (hA : Access) (hCut : CutInd) (hS : SplitStep)
    (hSq : SqFacts) (hV : NiceV) (hH : NiceH) : TargetLine := by
  intro C hC K u c δ hu hδ
  rcases hu with rfl | rfl
  · exact targetV hT hA hCut hS hSq hV hC K c δ hδ
  · exact targetH hT hA hCut hS hSq hH hC K c δ hδ

theorem mesh_of_target (hJ : JCT) (hT : Theta) (hA : Access) (hCut : CutInd) (hSq : SqFacts)
    (hS : SplitStep) (hTL : TargetLine) : Mesh := by
  intro C hC K ε hε
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 (ins_bounded hJ hC)
  set d := ε / 8 with hd_def
  set δ := ε / 16 with hδ_def
  have hd : 0 < d := by positivity
  have hδ : 0 < δ := by positivity
  set R := max R₁ 1 + d + δ with hR_def
  set L := (Finset.Icc (-⌈R / d⌉) ⌈R / d⌉ ×ˢ (Finset.univ : Finset (Bool × Bool))).toList
  have hmem : ∀ k : ℤ, |k * d| ≤ R → ∀ s v, ((k, s, v) : ℤ × Bool × Bool) ∈ L := by
    intro k hk s v
    simp only [L, Finset.mem_toList, Finset.mem_product, Finset.mem_univ, and_true]
    exact k_mem hd hk
  have hmono : ∀ i F G, ins F.1 ⊆ ins G.1 → ins F.2 ⊆ ins G.2 → PP d δ i G →
      PP d δ i F := by
    rintro ⟨k, s, v⟩ F G h1 h2 hG
    cases s
    · exact oneSided_mono h2 hG
    · exact oneSided_mono h1 hG
  have hstep : ∀ i ∈ L, ∀ K : Cx C, ∃ K' : Cx C, K'.Refines K ∧
      ∀ F ∈ K'.faces, PP d δ i F := by
    rintro ⟨k, s, v⟩ - K0
    cases s
    · obtain ⟨K1, h1, g1⟩ := hTL C hC K0 (uu v) (-(k * d)) δ
        (by cases v <;> simp [uu]) hδ
      exact ⟨K1, h1, fun F hF => g1 F hF⟩
    · obtain ⟨K1, h1, g1⟩ := source_line hT hA hCut hS hC (uu v) (-(k * d)) δ (norm_uu v) hδ K0
      exact ⟨K1, h1, fun F hF => g1 F hF⟩
  obtain ⟨K', hK', hgood⟩ := iterate (C := C) (PP d δ) hmono L hstep K
  refine ⟨K', hK', fun F hF => ⟨?_, ?_⟩⟩
  · have hb : ∀ z ∈ ins F.1, |z.re| ≤ max R₁ 1 ∧ |z.im| ≤ max R₁ 1 := by
      intro z hz
      have hzC : z ∈ ins C ∪ C := by
        rw [K'.cover]; exact mem_biUnion hF (Or.inl hz)
      have := hR₁ z hzC
      exact ⟨(Complex.abs_re_le_norm z).trans (this.trans (le_max_left _ _)),
        (Complex.abs_im_le_norm z).trans (this.trans (le_max_left _ _))⟩
    refine diam_le hJ (K'.jordan F hF).1 hε.le ?_ ?_
    · intro z hz w hw
      have := width (S := ins F.1) (φ := fun z => (uu true * z).re) (R := R) hd hδ.le
        (fun k hk => hgood (k, true, true) (hmem k hk true true) F hF)
        (fun z hz => by simp only [uu_true, hR_def]; linarith [(hb z hz).1]) z hz w hw
      simp only [uu_true] at this; linarith
    · intro z hz w hw
      have := width (S := ins F.1) (φ := fun z => (uu false * z).re) (R := R) hd hδ.le
        (fun k hk => hgood (k, true, false) (hmem k hk true false) F hF)
        (fun z hz => by simp only [uu_false, hR_def]; linarith [(hb z hz).2]) z hz w hw
      simp only [uu_false] at this; linarith
  · have hb : ∀ z ∈ ins F.2, |z.re| ≤ max R₁ 1 ∧ |z.im| ≤ max R₁ 1 := by
      intro z hz
      have hzC : z ∈ ins Sq ∪ Sq := by
        rw [K'.cover']; exact mem_biUnion hF (Or.inl hz)
      have := bound_sq hSq hzC
      exact ⟨this.1.trans (le_max_right _ _), this.2.trans (le_max_right _ _)⟩
    refine diam_le hJ (K'.jordan F hF).2 hε.le ?_ ?_
    · intro z hz w hw
      have := width (S := ins F.2) (φ := fun z => (uu true * z).re) (R := R) hd hδ.le
        (fun k hk => hgood (k, false, true) (hmem k hk false true) F hF)
        (fun z hz => by simp only [uu_true, hR_def]; linarith [(hb z hz).1]) z hz w hw
      simp only [uu_true] at this; linarith
    · intro z hz w hw
      have := width (S := ins F.2) (φ := fun z => (uu false * z).re) (R := R) hd hδ.le
        (fun k hk => hgood (k, false, false) (hmem k hk false false) F hF)
        (fun z hz => by simp only [uu_false, hR_def]; linarith [(hb z hz).2]) z hz w hw
      simp only [uu_false] at this; linarith

/-- `Mesh`, given the two nice-point statements. -/
theorem mesh_of_nice (hJ : JCT) (hT : Theta) (hA : Access) (hCut : CutInd) (hSq : SqFacts)
    (hS : SplitStep) (hV : NiceV) (hH : NiceH) : Mesh :=
  mesh_of_target hJ hT hA hCut hSq hS (targetLine_of_nice hT hA hCut hS hSq hV hH)

/-- near a point of `C` off the polygonal part, the inside of `C` lies in each face through it -/
def nice_Key : Prop := ∀ C, IsJordan C → ∀ (K : Cx C) (Q : Set ℂ), IsPoly Q →
  (⋃ F ∈ K.faces, F.1) ⊆ C ∪ Q → ∀ z ∈ C, z ∉ Q → ∀ G ∈ K.faces, z ∈ G.1 →
    ∃ r > 0, ins C ∩ ball z r ⊆ ins G.1

theorem nice_acc_shrink {J J' : Set ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r) (h : Accessible J z)
    (hsub : ins J ∩ ball z r ⊆ ins J') : Accessible J' z := by
  obtain ⟨w, hwz, hseg⟩ := h
  have hd : 0 < dist z w := dist_pos.2 (Ne.symm hwz)
  set s : ℝ := min 1 (r / (2 * dist z w)) with hs
  have hs0 : 0 < s := lt_min one_pos (div_pos hr (by linarith))
  have hs1 : s ≤ 1 := min_le_left _ _
  set w' := AffineMap.lineMap z w s with hw'
  have hdw : dist w' z = s * dist z w := by
    rw [hw', dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hs0]
  have hlt : dist w' z < r := by
    rw [hdw]
    have : s ≤ r / (2 * dist z w) := min_le_right _ _
    calc s * dist z w ≤ r / (2 * dist z w) * dist z w := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hwmem : w' ∈ segment ℝ w z := by
    rw [segment_symm, segment_eq_image_lineMap]; exact ⟨s, ⟨hs0.le, hs1⟩, rfl⟩
  refine ⟨w', fun e => ?_, fun y hy => ?_⟩
  · rw [e, dist_self] at hdw
    exact (mul_pos hs0 hd).ne' hdw.symm
  · have hy1 : y ∈ segment ℝ w z :=
      (convex_segment w z).segment_subset hwmem (right_mem_segment ℝ w z) hy.1
    have hy2 : y ∈ ball z r :=
      (convex_ball z r).segment_subset (mem_ball.2 hlt) (mem_ball_self hr) hy.1
    exact hsub ⟨hseg ⟨hy1, hy.2⟩, hy2⟩

/-- points of `C` off `Q` near a given image point, accessible in every face through them -/
theorem nice_pt (hA : Access) (hKey : nice_Key) {C : Set ℂ} (hC : IsJordan C) (K : Cx C)
    {p : ℂ} (hp : p ∈ Sq) {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ C, dist (K.h z) p < ε ∧
      ∀ F ∈ K.faces, z ∈ F.1 → Accessible F.1 z := by
  obtain ⟨Q, hQ, hQfin, hsub⟩ := K.poly
  obtain ⟨z₀, hz₀, hpz⟩ := K.bdry.2.symm ▸ hp
  have hcont : ContinuousOn K.h C := K.cont.mono K.bdry.1
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hcont z₀ hz₀) ε hε
  obtain ⟨z, hz, hzd, hzs, hacc⟩ := (hA C hC).1 z₀ hz₀ δ hδ hQfin.toFinset
  have hzQ : z ∉ Q := fun h => hzs (hQfin.mem_toFinset.2 ⟨h, hz⟩)
  refine ⟨z, hz, hpz ▸ hball hz hzd, fun F hF hzF => ?_⟩
  obtain ⟨r, hr, hsubr⟩ := hKey C hC K Q hQ hsub z hz hzQ F hF hzF
  exact nice_acc_shrink hr hacc hsubr

theorem nice_side {a b x₀ η : ℝ} {s : ℝ} (hs : |s| = 1) (hsq : max |a| |b| = 1)
    (h1 : |a - x₀| < min η (1 - |x₀|)) (h2 : |b - s| < min η (1 - |x₀|)) :
    b = s ∧ |a| < 1 ∧ |a - x₀| < η := by
  have h3 := min_le_left η (1 - |x₀|)
  have h4 := min_le_right η (1 - |x₀|)
  have hre : |a| < 1 := by
    have := abs_sub_abs_le_abs_sub a x₀; linarith
  refine ⟨?_, hre, h1.trans_le h3⟩
  rcases max_choice |a| |b| with e | e
  · rw [e] at hsq; linarith
  · rw [e] at hsq
    have := abs_sub_lt_iff.1 (h2.trans_le h4)
    have := abs_nonneg x₀
    rcases abs_eq zero_le_one |>.1 hsq with e' | e' <;>
      rcases abs_eq zero_le_one |>.1 hs with e'' | e'' <;>
      (subst e' e''; first | rfl | (exfalso; linarith))

theorem nice_re_le (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  rw [Complex.dist_eq, ← Complex.sub_re]; exact Complex.abs_re_le_norm _

theorem nice_im_le (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  rw [Complex.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _

theorem nice_niceV_of_key (hA : Access) (hKey : nice_Key) : NiceV := by
  intro C hC K x₀ η hx hη
  have hε : 0 < min η (1 - |x₀|) := lt_min hη (by linarith)
  have hp1 : (⟨x₀, 1⟩ : ℂ) ∈ Sq := by
    show max |x₀| |(1 : ℝ)| = 1; rw [abs_one]; exact max_eq_right hx.le
  have hp2 : (⟨x₀, -1⟩ : ℂ) ∈ Sq := by
    show max |x₀| |(-1 : ℝ)| = 1; rw [abs_neg, abs_one]; exact max_eq_right hx.le
  obtain ⟨z₁, hz₁, hd₁, hacc₁⟩ := nice_pt hA hKey hC K hp1 hε
  obtain ⟨z₂, hz₂, hd₂, hacc₂⟩ := nice_pt hA hKey hC K hp2 hε
  have hs₁ : K.h z₁ ∈ Sq := K.bdry.2 ▸ mem_image_of_mem _ hz₁
  have hs₂ : K.h z₂ ∈ Sq := K.bdry.2 ▸ mem_image_of_mem _ hz₂
  obtain ⟨e₁, r₁, d₁⟩ := nice_side (s := 1) (by simp) hs₁
    ((nice_re_le _ _).trans_lt hd₁) ((nice_im_le _ _).trans_lt hd₁)
  obtain ⟨e₂, r₂, d₂⟩ := nice_side (s := -1) (by simp) hs₂
    ((nice_re_le _ _).trans_lt hd₂) ((nice_im_le _ _).trans_lt hd₂)
  exact ⟨z₁, hz₁, z₂, hz₂, e₁, e₂, r₁, r₂, d₁, d₂, fun F hF => ⟨hacc₁ F hF, hacc₂ F hF⟩⟩

theorem nice_niceH_of_key (hA : Access) (hKey : nice_Key) : NiceH := by
  intro C hC K x₀ η hx hη
  have hε : 0 < min η (1 - |x₀|) := lt_min hη (by linarith)
  have hp1 : (⟨1, x₀⟩ : ℂ) ∈ Sq := by
    show max |(1 : ℝ)| |x₀| = 1; rw [abs_one]; exact max_eq_left hx.le
  have hp2 : (⟨-1, x₀⟩ : ℂ) ∈ Sq := by
    show max |(-1 : ℝ)| |x₀| = 1; rw [abs_neg, abs_one]; exact max_eq_left hx.le
  obtain ⟨z₁, hz₁, hd₁, hacc₁⟩ := nice_pt hA hKey hC K hp1 hε
  obtain ⟨z₂, hz₂, hd₂, hacc₂⟩ := nice_pt hA hKey hC K hp2 hε
  have hs₁ : K.h z₁ ∈ Sq := K.bdry.2 ▸ mem_image_of_mem _ hz₁
  have hs₂ : K.h z₂ ∈ Sq := K.bdry.2 ▸ mem_image_of_mem _ hz₂
  have hs₁' : max |(K.h z₁).im| |(K.h z₁).re| = 1 := by rw [max_comm]; exact hs₁
  have hs₂' : max |(K.h z₂).im| |(K.h z₂).re| = 1 := by rw [max_comm]; exact hs₂
  obtain ⟨e₁, r₁, d₁⟩ := nice_side (s := 1) (by simp) hs₁'
    ((nice_im_le _ _).trans_lt hd₁) ((nice_re_le _ _).trans_lt hd₁)
  obtain ⟨e₂, r₂, d₂⟩ := nice_side (s := -1) (by simp) hs₂'
    ((nice_im_le _ _).trans_lt hd₂) ((nice_re_le _ _).trans_lt hd₂)
  exact ⟨z₁, hz₁, z₂, hz₂, e₁, e₂, r₁, r₂, d₁, d₂, fun F hF => ⟨hacc₁ F hF, hacc₂ F hF⟩⟩

theorem nice_arc_cpt {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : IsCompact P := by
  obtain ⟨γ, hγ, -, rfl, -⟩ := h; exact isCompact_range hγ

theorem nice_arc_conn {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : IsConnected P := by
  obtain ⟨γ, hγ, -, rfl, -⟩ := h; exact isConnected_range hγ

theorem nice_arc_left {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : a ∈ P := by
  obtain ⟨γ, -, -, rfl, h0, -⟩ := h; exact ⟨0, h0⟩

theorem nice_arc_right {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : b ∈ P := by
  obtain ⟨γ, -, -, rfl, -, h1⟩ := h; exact ⟨1, h1⟩

theorem nice_jordan_cpt {J : Set ℂ} (h : IsJordan J) : IsCompact J := by
  obtain ⟨γ, hγ, -, rfl⟩ := h; exact isCompact_range hγ

/-- two logarithms on a connected set differ by the same constant at any two points -/
theorem nice_log_const {S : Set ℂ} (hS : IsPreconnected S) {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn g₁ S) (h₂ : ContinuousOn g₂ S)
    (he : ∀ w ∈ S, Complex.exp (g₁ w - g₂ w) = 1) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    g₁ a - g₂ a = g₁ b - g₂ b := by
  have hint : ∀ w ∈ S, ∃ n : ℤ, g₁ w - g₂ w = n * (2 * Real.pi * Complex.I) :=
    fun w hw => Complex.exp_eq_one_iff.1 (he w hw)
  set φ : ℂ → ℝ := fun w => ((g₁ w - g₂ w) / (2 * Real.pi * Complex.I)).re
  have hne : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hφ : ∀ w ∈ S, ∃ n : ℤ, φ w = n ∧ g₁ w - g₂ w = n * (2 * Real.pi * Complex.I) := by
    intro w hw
    obtain ⟨n, hn⟩ := hint w hw
    refine ⟨n, ?_, hn⟩
    simp only [φ, hn, mul_div_assoc, div_self hne, mul_one]
    simp
  have hc : ContinuousOn φ S :=
    Complex.continuous_re.comp_continuousOn ((h₁.sub h₂).div_const _)
  obtain ⟨m, hma, ha'⟩ := hφ a ha
  obtain ⟨n, hnb, hb'⟩ := hφ b hb
  rw [ha', hb']
  suffices m = n by rw [this]
  by_contra hmn
  have key : ∀ {p q : ℤ} {u v : ℂ}, u ∈ S → v ∈ S → φ u = p → φ v = q → p < q → False := by
    intro p q u v hu hv hp hq hpq
    have hmem : (p : ℝ) + 1 / 2 ∈ Icc (φ u) (φ v) := by
      rw [hp, hq]
      have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
      constructor <;> linarith
    obtain ⟨w, hw, hwv⟩ := hS.intermediate_value hu hv hc hmem
    obtain ⟨k, hk, -⟩ := hφ w hw
    rw [hk] at hwv
    have : ((2 * k - 2 * p : ℤ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * k - 2 * p = 1 := by exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key ha hb hma hnb h
  · exact key hb ha hnb hma h

theorem nice_unbdd (hJ : JCT) {C : Set ℂ} (hC : IsJordan C) :
    ¬ Bornology.IsBounded (Cᶜ \ ins C) := by
  intro h
  apply NormedSpace.unbounded_univ ℝ ℂ
  refine ((ins_bounded hJ hC).union h).subset fun w _ => ?_
  by_cases h1 : w ∈ C
  · exact Or.inl (Or.inr h1)
  · by_cases h2 : w ∈ ins C
    · exact Or.inl (Or.inl h2)
    · exact Or.inr ⟨h1, h2⟩

/-- the inside of `C` near an interior point of a common sub-arc lies inside the face -/
theorem nice_key_split (hL : LogCrit) (hJ : JCT) {C G α β γ : Set ℂ} {a b z : ℂ}
    (hC : IsJordan C) (hG : IsJordan G) (hsC : IsSplit C α γ a b) (hsG : IsSplit G α β a b)
    (hGC : G ⊆ ins C ∪ C) (hzα : z ∈ α) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ r > 0, ins C ∩ ball z r ⊆ ins G := by
  have hKc : IsCompact (β ∪ γ) := (nice_arc_cpt hsG.2.1).union (nice_arc_cpt hsC.2.1)
  have hzK : z ∉ β ∪ γ := by
    rintro (h | h)
    · have : z ∈ α ∩ β := ⟨hzα, h⟩
      rw [hsG.2.2.2] at this; rcases this with e | e <;> contradiction
    · have : z ∈ α ∩ γ := ⟨hzα, h⟩
      rw [hsC.2.2.2] at this; rcases this with e | e <;> contradiction
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl z hzK
  refine ⟨r, hr, fun x hx => ?_⟩
  have hxC : x ∉ C := hx.1.1
  have hxK : x ∉ β ∪ γ := hball hx.2
  have hxG : x ∉ G := by
    intro h
    rw [← hsG.2.2.1] at h
    rcases h with h | h
    · exact hxC (hsC.2.2.1 ▸ Or.inl h)
    · exact hxK (Or.inl h)
  by_contra hxi
  obtain ⟨g₁, hg₁c, hg₁⟩ := (hL G x (nice_jordan_cpt hG) hxG).1 hxi
  have hKsub : β ∪ γ ⊆ ins C ∪ C := by
    rintro w (h | h)
    · exact hGC (hsG.2.2.1 ▸ Or.inr h)
    · exact Or.inr (hsC.2.2.1 ▸ Or.inr h)
  have hzfr : z ∈ frontier (Cᶜ \ ins C) := by
    rw [(hJ C hC).2.2.2.2]; exact hsC.2.2.1 ▸ Or.inl hzα
  obtain ⟨y, hyo, hyb⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hzfr) r hr
  have hxK' : x ∉ ins (β ∪ γ) := by
    rintro ⟨-, hbdd⟩
    have hsub1 : ball z r ⊆ connectedComponentIn (β ∪ γ)ᶜ x :=
      (isPreconnected_ball).subset_connectedComponentIn hx.2 (fun w hw => hball hw)
    have hyc : y ∈ connectedComponentIn (β ∪ γ)ᶜ x := hsub1 (mem_ball_comm.1 hyb)
    have hsub2 : Cᶜ \ ins C ⊆ connectedComponentIn (β ∪ γ)ᶜ x := by
      rw [connectedComponentIn_eq hyc]
      refine (hJ C hC).2.2.1.isPreconnected.subset_connectedComponentIn hyo ?_
      intro w hw hwK
      rcases hKsub hwK with h | h
      · exact hw.2 h
      · exact hw.1 h
    exact nice_unbdd hJ hC (hbdd.subset hsub2)
  obtain ⟨g₂, hg₂c, hg₂⟩ := (hL (β ∪ γ) x hKc hxK).1 hxK'
  have hβG : β ⊆ G := hsG.2.2.1 ▸ subset_union_right
  have hαG : α ⊆ G := hsG.2.2.1 ▸ subset_union_left
  have hβK : β ⊆ β ∪ γ := subset_union_left
  have he : ∀ w ∈ β, Complex.exp (g₁ w - g₂ w) = 1 := by
    intro w hw
    rw [Complex.exp_sub, hg₁ w (hβG hw), hg₂ w (hβK hw)]
    refine div_self (sub_ne_zero.2 fun e => hxG (e ▸ hβG hw))
  have haβ := nice_arc_left hsG.2.1
  have hbβ := nice_arc_right hsG.2.1
  have hconst := nice_log_const (nice_arc_conn hsG.2.1).isPreconnected (hg₁c.mono hβG)
    (hg₂c.mono hβK) he haβ hbβ
  set c := g₁ a - g₂ a
  classical
  set g : ℂ → ℂ := fun w => if w ∈ α then g₁ w else g₂ w + c
  have hγ : ∀ w ∈ γ, g w = g₂ w + c := by
    intro w hw
    by_cases h : w ∈ α
    · have : w ∈ α ∩ γ := ⟨h, hw⟩
      rw [hsC.2.2.2] at this
      simp only [g, if_pos h]
      rcases this with e | e <;> subst e
      · simp [c]
      · rw [hconst]; ring
    · simp only [g, if_neg h]
  have hgc : ContinuousOn g C := by
    rw [← hsC.2.2.1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (nice_arc_cpt hsC.1).isClosed
      (nice_arc_cpt hsC.2.1).isClosed
    · exact (hg₁c.mono hαG).congr fun w hw => by simp only [g, if_pos hw]
    · exact ((hg₂c.mono subset_union_right).add continuousOn_const).congr hγ
  have hg : ∀ w ∈ C, Complex.exp (g w) = w - x := by
    intro w hw
    rw [← hsC.2.2.1] at hw
    by_cases h : w ∈ α
    · simp only [g, if_pos h]; exact hg₁ w (hαG h)
    · have hw' : w ∈ γ := hw.resolve_left h
      rw [hγ w hw', Complex.exp_add, hg₂ w (Or.inr hw'), show c = g₁ a - g₂ a from rfl,
        he a haβ, mul_one]
  exact (hL C x (nice_jordan_cpt hC) hxC).2 ⟨g, hgc, hg⟩ hx.1

/-- an arc inside an arc with the same ends is all of it -/
theorem nice_arc_sub {α A : Set ℂ} {a b : ℂ} (hα : IsArc α a b) (hA : IsArc A a b)
    (hsub : α ⊆ A) : α = A := by
  refine hsub.antisymm fun p hp => ?_
  by_contra hpα
  obtain ⟨γ, hγ, hinj, rfl, h0, h1⟩ := hA
  obtain ⟨s, rfl⟩ := hp
  set X := γ '' {t | t ≤ s}
  set Y := γ '' {t | s ≤ t}
  have hX : IsClosed X :=
    ((isClosed_le continuous_id continuous_const).isCompact.image hγ).isClosed
  have hY : IsClosed Y :=
    ((isClosed_le continuous_const continuous_id).isCompact.image hγ).isClosed
  have haα := nice_arc_left hα
  have hbα := nice_arc_right hα
  have hcover : α ⊆ X ∪ Y := by
    intro w hw
    obtain ⟨t, rfl⟩ := hsub hw
    rcases le_total t s with h | h
    · exact Or.inl ⟨t, h, rfl⟩
    · exact Or.inr ⟨t, h, rfl⟩
  have hdisj : α ∩ (X ∩ Y) = ∅ := by
    ext w
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro hw ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, e⟩
    have e' := hinj e
    have : t₁ = s := le_antisymm ht₁ (e' ▸ ht₂)
    subst this
    exact hpα hw
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 (nice_arc_conn hα).isPreconnected)
    X Y hX hY hcover hdisj with h | h
  · obtain ⟨t, ht, e⟩ := h hbα
    rw [← h1] at e
    have := hinj e
    subst this
    have : s = 1 := le_antisymm unitInterval.le_one' ht
    subst this
    exact hpα (h1 ▸ hbα)
  · obtain ⟨t, ht, e⟩ := h haα
    rw [← h0] at e
    have := hinj e
    subst this
    have : s = 0 := le_antisymm ht unitInterval.nonneg'
    subst this
    exact hpα (h0 ▸ haα)

/-- an arc between the split points inside a Jordan curve is one of the two pieces -/
theorem nice_arc_split {J A B α : Set ℂ} {a b : ℂ} (hs : IsSplit J A B a b) (hα : IsArc α a b)
    (hsub : α ⊆ J) : α = A ∨ α = B := by
  obtain ⟨γ, hγ, hinj, hr, h0, h1⟩ := hα
  have hα' : IsArc α a b := ⟨γ, hγ, hinj, hr, h0, h1⟩
  set f : ℝ → ℂ := fun t => γ (Set.projIcc 0 1 zero_le_one t)
  have hf : Continuous f := hγ.comp continuous_projIcc
  have hS : IsPreconnected (f '' Ioo 0 1) := isPreconnected_Ioo.image f hf.continuousOn
  have hSsub : f '' Ioo 0 1 ⊆ α \ {a, b} := by
    rintro w ⟨t, ht, rfl⟩
    refine ⟨hr ▸ mem_range_self _, ?_⟩
    rintro (e | e)
    · rw [← h0] at e
      have := congrArg Subtype.val (hinj e)
      rw [Set.projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩] at this
      simp at this; linarith [ht.1]
    · rw [← h1] at e
      have := congrArg Subtype.val (hinj e)
      rw [Set.projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩] at this
      simp at this; linarith [ht.2]
  have hSeq : α \ {a, b} ⊆ f '' Ioo 0 1 := by
    rintro w ⟨hw, hwab⟩
    rw [← hr] at hw
    obtain ⟨t, rfl⟩ := hw
    refine ⟨t, ⟨lt_of_le_of_ne t.2.1 fun e => hwab (Or.inl ?_),
      lt_of_le_of_ne t.2.2 fun e => hwab (Or.inr ?_)⟩, ?_⟩
    · rw [← h0]; congr 1; exact Subtype.ext e.symm
    · rw [← h1]; congr 1; exact Subtype.ext e
    · simp [f, Set.projIcc_val]
  have hA := nice_arc_cpt hs.1
  have hB := nice_arc_cpt hs.2.1
  have hcov : f '' Ioo 0 1 ⊆ Bᶜ ∪ Aᶜ := by
    intro w hw
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
    have : w ∈ A ∩ B := ⟨hc.2, hc.1⟩
    rw [hs.2.2.2] at this
    exact (hSsub hw).2 this
  have hdis : f '' Ioo 0 1 ∩ (Bᶜ ∩ Aᶜ) = ∅ := by
    ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hw hB' hA'
    have := hsub (hSsub hw).1
    rw [← hs.2.2.1] at this
    rcases this with h | h <;> contradiction
  have hJ : ∀ w ∈ α, w ∈ A ∪ B := fun w hw => hs.2.2.1.symm ▸ hsub hw
  rcases (isPreconnected_iff_subset_of_disjoint.1 hS) _ _ hB.isClosed.isOpen_compl
    hA.isClosed.isOpen_compl hcov hdis with h | h
  · left
    refine nice_arc_sub hα' hs.1 fun w hw => ?_
    by_cases hab : w ∈ ({a, b} : Set ℂ)
    · rcases hab with rfl | rfl
      · exact nice_arc_left hs.1
      · exact nice_arc_right hs.1
    · exact (hJ w hw).resolve_right (h (hSeq ⟨hw, hab⟩))
  · right
    refine nice_arc_sub hα' hs.2.1 fun w hw => ?_
    by_cases hab : w ∈ ({a, b} : Set ℂ)
    · rcases hab with rfl | rfl
      · exact nice_arc_left hs.2.1
      · exact nice_arc_right hs.2.1
    · exact (hJ w hw).resolve_left (h (hSeq ⟨hw, hab⟩))

/-- a short arc of a Jordan curve through a given point of it -/
theorem nice_subarc {G : Set ℂ} (hG : IsJordan G) {z : ℂ} (hz : z ∈ G) {r : ℝ} (hr : 0 < r) :
    ∃ α a b, IsArc α a b ∧ α ⊆ G ∩ ball z r ∧ z ∈ α ∧ z ≠ a ∧ z ≠ b := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hG
  obtain ⟨θ₀, rfl⟩ := hz
  set e : ℝ → ℂ := fun t => γ (θ₀ * Circle.exp t)
  have he : Continuous e := hγ.comp (continuous_const.mul Circle.exp.continuous)
  have he0 : e 0 = γ θ₀ := by simp [e]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 he 0 r hr
  set d : ℝ := min (δ / 2) 1
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
  have hd1 : d ≤ 1 := min_le_right _ _
  have hinjOn : InjOn e (Icc (-d) d) := by
    intro s hs t ht hst
    have h1 : θ₀ * Circle.exp s = θ₀ * Circle.exp t := hinj hst
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) hs ht (mul_left_cancel h1)
  set g : unitInterval → ℂ := fun u => e (d * (2 * (u : ℝ) - 1))
  have hg : Continuous g :=
    he.comp (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub
      continuous_const))
  have hmem : ∀ u : unitInterval, d * (2 * (u : ℝ) - 1) ∈ Icc (-d) d := by
    intro u
    have := u.2.1; have := u.2.2
    constructor <;> nlinarith
  have hginj : Function.Injective g := by
    intro u v huv
    have := hinjOn (hmem u) (hmem v) huv
    have : (u : ℝ) = v := by
      have h2 : d * (2 * (u : ℝ) - 1 - (2 * v - 1)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · linarith
    exact Subtype.ext this
  set h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hgh : g h = γ θ₀ := by simp [g, h, ← he0]
  refine ⟨range g, g 0, g 1, ⟨g, hg, hginj, rfl, rfl, rfl⟩, ?_, ⟨h, hgh⟩, ?_, ?_⟩
  · rintro w ⟨u, rfl⟩
    refine ⟨⟨θ₀ * Circle.exp (d * (2 * (u : ℝ) - 1)), rfl⟩, ?_⟩
    rw [mem_ball, ← he0]
    refine hball _ ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 ⟨(hmem u).1, (hmem u).2⟩).trans_lt hdδ
  · rw [← hgh]; intro e'
    have := congrArg Subtype.val (hginj e')
    norm_num [h] at this
  · rw [← hgh]; intro e'
    have := congrArg Subtype.val (hginj e')
    norm_num [h] at this

theorem nice_swap {J A B : Set ℂ} {a b : ℂ} (h : IsSplit J A B a b) : IsSplit J B A a b :=
  ⟨h.2.1, h.1, union_comm A B ▸ h.2.2.1, inter_comm A B ▸ h.2.2.2⟩

theorem nice_arc_ne {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : a ≠ b := by
  obtain ⟨γ, -, hi, -, h0, h1⟩ := h
  intro hab
  have : (0 : unitInterval) = 1 := hi (by rw [h0, h1, hab])
  have h2 := congrArg Subtype.val this
  norm_num at h2

theorem nice_key (hL : LogCrit) (hJ : JCT) (hT : Theta) : nice_Key := by
  intro C hC K Q hQ hsub z hz hzQ G hG hzG
  obtain ⟨r, hr, hloc⟩ := local_in_C K hQ hsub hzQ
  obtain ⟨α, a, b, hα, hαsub, hzα, hza, hzb⟩ := nice_subarc (K.jordan G hG).1 hzG hr
  have hαC : α ⊆ C := fun w hw => hloc G hG (hαsub hw)
  have hαG : α ⊆ G.1 := fun w hw => (hαsub hw).1
  have hab := nice_arc_ne hα
  have ha := nice_arc_left hα
  have hb := nice_arc_right hα
  obtain ⟨A, B, hAB⟩ := hT.1 C a b hC (hαC ha) (hαC hb) hab
  obtain ⟨A', B', hAB'⟩ := hT.1 G.1 a b (K.jordan G hG).1 (hαG ha) (hαG hb) hab
  have hsC : ∃ γ, IsSplit C α γ a b := by
    rcases nice_arc_split hAB hα hαC with rfl | rfl
    · exact ⟨B, hAB⟩
    · exact ⟨A, nice_swap hAB⟩
  have hsG : ∃ β, IsSplit G.1 α β a b := by
    rcases nice_arc_split hAB' hα hαG with rfl | rfl
    · exact ⟨B', hAB'⟩
    · exact ⟨A', nice_swap hAB'⟩
  obtain ⟨γ, hγ⟩ := hsC
  obtain ⟨β, hβ⟩ := hsG
  have hGC : G.1 ⊆ ins C ∪ C := fun w hw => K.cover ▸ mem_biUnion hG (Or.inr hw)
  exact nice_key_split hL hJ hC (K.jordan G hG).1 hγ hβ hGC hzα hza hzb

theorem nice_niceV (hL : LogCrit) (hJ : JCT) (hT : Theta) (hA : Access) : NiceV :=
  nice_niceV_of_key hA (nice_key hL hJ hT)

theorem nice_niceH (hL : LogCrit) (hJ : JCT) (hT : Theta) (hA : Access) : NiceH :=
  nice_niceH_of_key hA (nice_key hL hJ hT)

end Grid

end Schoenflies
