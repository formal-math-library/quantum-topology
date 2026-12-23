import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Separation.Hausdorff

/-!
# Sets whose two-valued functions are determined by marked points

For a set `K` with marked points `P` we ask whether the continuous functions from `K` to a field
of two elements are in bijection with the functions on `P`, or with pairs of a function on `P`
and the values of some linear functionals. If finitely many segments are attached to `K`, the
functionals are the jumps between their ends. For two segments the count modulo two of the three
ways to pair four points sums to zero.
-/

noncomputable section

open Set Function

namespace Canon.Skein.StatedCharacter

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- Every function on `P` extends uniquely to a continuous two-valued function on `K`. -/
def Determines (K P : Set M) : Prop :=
  (∀ f : M → ZMod 2, ContinuousOn f K → EqOn f 0 P → EqOn f 0 K) ∧
    ∀ φ : M → ZMod 2, ∃ f, ContinuousOn f K ∧ EqOn f φ P

/-- A continuous two-valued function on `K` is determined, and arbitrarily so, by its values on
`P` and the values of `F`. -/
def IsDetermined (K P : Set M) (F : (M → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : Prop :=
  (∀ f : M → ZMod 2, ContinuousOn f K → EqOn f 0 P → F f = 0 → EqOn f 0 K) ∧
    ∀ (φ : M → ZMod 2) t, ∃ f, ContinuousOn f K ∧ EqOn f φ P ∧ F f = t

/-- The jumps between the points `a j` and `b j`. -/
def jumps (a b : Fin n → M) : (M → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.pi fun j => LinearMap.proj (R := ZMod 2) (φ := fun _ : M => ZMod 2) (a j) +
    LinearMap.proj (R := ZMod 2) (φ := fun _ : M => ZMod 2) (b j)

omit [TopologicalSpace M] in
lemma jumps_apply (a b : Fin n → M) (f : M → ZMod 2) (j : Fin n) :
    jumps a b f j = f (a j) + f (b j) := rfl

omit [TopologicalSpace M] in
lemma jumps_congr {K : Set M} {a b : Fin n → M} (ha : ∀ j, a j ∈ K) (hb : ∀ j, b j ∈ K)
    {f g : M → ZMod 2} (h : EqOn f g K) : jumps a b f = jumps a b g :=
  funext fun j => by rw [jumps_apply, jumps_apply, h (ha j), h (hb j)]

section Pieces

variable [T2Space M]

lemma isClosed_segment {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) :
    IsClosed (γ '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn hγ).isClosed

omit [T2Space M] in
/-- Two-valued functions continuous on a segment are constant there. -/
lemma eq_of_segment {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {f : M → ZMod 2}
    (hf : ContinuousOn f (γ '' Icc 0 1)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : f (γ s) = f (γ t) :=
  (isPreconnected_Icc.image γ hγ).constant hf (mem_image_of_mem γ hs) (mem_image_of_mem γ ht)

omit [T2Space M] in
/-- Values may be prescribed on finitely many disjoint closed sets. -/
lemma exists_continuousOn_eqOn_const {ι : Type*} [Finite ι] (C : ι → Set M)
    (hC : ∀ i, IsClosed (C i)) (hd : Pairwise (Disjoint on C)) (c : ι → ZMod 2) :
    ∃ f : M → ZMod 2, ContinuousOn f (⋃ i, C i) ∧ ∀ i, EqOn f (fun _ => c i) (C i) := by
  classical
  let f : M → ZMod 2 := fun x => if h : ∃ i, x ∈ C i then c h.choose else 0
  have hf : ∀ i, EqOn f (fun _ => c i) (C i) := fun i x hx => by
    have h : ∃ i, x ∈ C i := ⟨i, hx⟩
    simp only [f, dif_pos h]
    by_contra hne
    exact Set.disjoint_left.1 (hd (fun e : h.choose = i => hne (by rw [e]))) h.choose_spec hx
  exact ⟨f, (locallyFinite_of_finite C).continuousOn_iUnion hC
    fun i => continuousOn_const.congr (hf i), hf⟩

/-- Attaching segments at both ends: the marked points determine the functions on the union if
and only if, with the jumps across the segments, they determine those on the remaining set. The
segments must be separated by functions whenever the marked points determine. -/
theorem determines_union_segments {K P X : Set M} (hK : IsClosed K) (γ : Fin n → ℝ → M)
    (hγ : ∀ j, ContinuousOn (γ j) (Icc 0 1)) (h0 : ∀ j, γ j 0 ∈ K) (h1 : ∀ j, γ j 1 ∈ K)
    (hout : ∀ j, Disjoint K (γ j '' Ioo 0 1))
    (hpair : Pairwise (Disjoint on fun j => γ j '' Ioo 0 1))
    (hX : X = K ∪ ⋃ j, γ j '' Ioo 0 1) (hP : P ⊆ K)
    (hsep : Determines X P → ∀ j, ∃ f : M → ZMod 2,
      ContinuousOn f (X \ γ j '' Ioo 0 1) ∧ f (γ j 0) + f (γ j 1) = 1) :
    Determines X P ↔ IsDetermined K P (jumps (fun j => γ j 0) fun j => γ j 1) := by
  classical
  set J := jumps (fun j => γ j 0) fun j => γ j 1 with hJ
  have hKX : K ⊆ X := hX ▸ subset_union_left
  have hseg : ∀ j, γ j '' Icc 0 1 ⊆ X := by
    rintro j _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hKX (h0 j)
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hKX (h1 j)
    exact hX ▸ .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨ht0, ht1⟩⟩)
  have hX' : X = K ∪ ⋃ j, γ j '' Icc 0 1 := by
    refine subset_antisymm ?_ (union_subset hKX (iUnion_subset hseg))
    rw [hX]
    exact union_subset_union_right _ (iUnion_mono fun j => image_mono Ioo_subset_Icc_self)
  have hzero : ∀ f : M → ZMod 2, ContinuousOn f X → J f = 0 := fun f hf => funext fun j => by
    rw [hJ, jumps_apply, eq_of_segment (hγ j) (hf.mono (hseg j)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)]
    exact CharTwo.add_self_eq_zero _
  have hext : ∀ f : M → ZMod 2, ContinuousOn f K → J f = 0 →
      ∃ g, ContinuousOn g X ∧ EqOn g f K := by
    intro f hf hJf
    let g : M → ZMod 2 := fun x =>
      if x ∈ K then f x else if h : ∃ j, x ∈ γ j '' Ioo 0 1 then f (γ h.choose 0) else 0
    have hgK : EqOn g f K := fun x hx => if_pos hx
    have hgs : ∀ j, EqOn g (fun _ => f (γ j 0)) (γ j '' Icc 0 1) := by
      rintro j _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact hgK (h0 j)
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [hgK (h1 j)]
        have e := congrFun hJf j
        rw [hJ, jumps_apply] at e
        exact (CharTwo.add_eq_zero.1 e).symm
      have hm : γ j t ∈ γ j '' Ioo 0 1 := mem_image_of_mem _ ⟨ht0, ht1⟩
      have hne : γ j t ∉ K := fun h => Set.disjoint_left.1 (hout j) h hm
      have h : ∃ i, γ j t ∈ γ i '' Ioo 0 1 := ⟨j, hm⟩
      simp only [g, if_neg hne, dif_pos h]
      by_contra hne'
      exact Set.disjoint_left.1 (hpair (fun e : h.choose = j => hne' (by rw [e])))
        h.choose_spec hm
    refine ⟨g, ?_, hgK⟩
    rw [hX']
    exact (hf.congr hgK).union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun j => isClosed_segment (hγ j))
        fun j => continuousOn_const.congr (hgs j))
      hK (isClosed_iUnion_of_finite fun j => isClosed_segment (hγ j))
  constructor
  · rintro h
    obtain ⟨hu, he⟩ := h
    refine ⟨fun f hf hfP hfJ => ?_, fun φ t => ?_⟩
    · obtain ⟨g, hg, hgf⟩ := hext f hf hfJ
      exact fun x hx => (hgf hx).symm.trans
        (hu g hg (fun y hy => (hgf (hP hy)).trans (hfP hy)) (hKX hx))
    choose s hs hs' using hsep ⟨hu, he⟩
    have hsK : ∀ j, ContinuousOn (s j) K := fun j => (hs j).mono fun x hx =>
      ⟨hKX hx, fun h => Set.disjoint_left.1 (hout j) hx h⟩
    have hsJ : ∀ i j, J (s j) i = (Pi.single j 1 : Fin n → ZMod 2) i := fun i j => by
      rw [hJ, jumps_apply]
      rcases eq_or_ne i j with rfl | hij
      · rw [hs', Pi.single_eq_same]
      rw [Pi.single_eq_of_ne hij]
      have hsub : γ i '' Icc 0 1 ⊆ X \ γ j '' Ioo 0 1 := by
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨hseg i (mem_image_of_mem _ hu), ?_⟩
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exact fun h => Set.disjoint_left.1 (hout j) (h0 i) h
        rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · exact fun h => Set.disjoint_left.1 (hout j) (h1 i) h
        exact fun h => Set.disjoint_left.1 (hpair hij) (mem_image_of_mem _ ⟨hu0, hu1⟩) h
      rw [eq_of_segment (hγ i) ((hs j).mono hsub) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one)]
      exact CharTwo.add_self_eq_zero _
    let f₁ : M → ZMod 2 := ∑ j, t j • s j
    obtain ⟨g, hg, hgP⟩ := he (φ - f₁)
    refine ⟨g + f₁, (hg.mono hKX).add ?_, fun x hx => ?_, ?_⟩
    · have : f₁ = fun x => ∑ j, t j • s j x := funext fun x => by simp [f₁, Finset.sum_apply]
      rw [this]
      exact continuousOn_finsetSum _ fun j _ => (hsK j).const_smul (t j)
    · simp [hgP hx]
    · rw [map_add, hzero g hg, zero_add, map_sum]
      simp_rw [map_smul]
      funext i
      simp [Finset.sum_apply, hsJ, Pi.single_apply]
  · rintro ⟨hu, he⟩
    refine ⟨fun f hf hfP => ?_, fun φ => ?_⟩
    · have hK0 := hu f (hf.mono hKX) hfP (hzero f hf)
      intro x hx
      rw [hX'] at hx
      rcases hx with hx | hx
      · exact hK0 hx
      obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      rw [eq_of_segment (hγ j) (hf.mono (hseg j)) ht (left_mem_Icc.2 zero_le_one)]
      exact hK0 (h0 j)
    · obtain ⟨f, hf, hfP, hfJ⟩ := he φ 0
      obtain ⟨g, hg, hgf⟩ := hext f hf hfJ
      exact ⟨g, hg, fun x hx => (hgf (hP hx)).trans (hfP hx)⟩

end Pieces

section Linear

variable {K P : Set M} {F₀ F : (M → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}

/-- The functional depends only on the values on `K`. -/
def IsOn (K : Set M) (F : (M → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : Prop :=
  ∀ f g, EqOn f g K → F f = F g

omit [TopologicalSpace M] in
lemma isOn_jumps {a b : Fin n → M} (ha : ∀ j, a j ∈ K) (hb : ∀ j, b j ∈ K) :
    IsOn K (jumps a b) := fun _ _ => jumps_congr ha hb

/-- A determined set has a linear section of its functionals which vanishes on the marked
points. -/
lemma IsDetermined.exists_section (h : IsDetermined K P F₀) :
    ∃ sec : (Fin n → ZMod 2) →ₗ[ZMod 2] (M → ZMod 2),
      ∀ t, ContinuousOn (sec t) K ∧ EqOn (sec t) 0 P ∧ F₀ (sec t) = t := by
  choose s hs hsP hsF using fun j => h.2 0 (Pi.single j 1)
  refine ⟨Fintype.linearCombination (ZMod 2) s, fun t => ⟨?_, fun x hx => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, show (∑ j, t j • s j) = fun x => ∑ j, t j • s j x from
      funext fun x => by simp [Finset.sum_apply]]
    exact continuousOn_finsetSum _ fun j _ => (hs j).const_smul (t j)
  · simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [hsP j hx]
  · simp only [Fintype.linearCombination_apply, map_sum, map_smul, hsF]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]

/-- Other functionals determine exactly when their matrix on the section is invertible. -/
theorem IsDetermined.iff_bijective (h : IsDetermined K P F₀) (h₀ : IsOn K F₀) (hF : IsOn K F)
    {sec : (Fin n → ZMod 2) →ₗ[ZMod 2] (M → ZMod 2)}
    (hsec : ∀ t, ContinuousOn (sec t) K ∧ EqOn (sec t) 0 P ∧ F₀ (sec t) = t) :
    IsDetermined K P F ↔ Bijective (F ∘ₗ sec) := by
  have key : ∀ f, ContinuousOn f K → EqOn f 0 P → EqOn f (sec (F₀ f)) K := by
    intro f hf hfP x hx
    obtain ⟨hc, hp, he⟩ := hsec (F₀ f)
    have := h.1 (f - sec (F₀ f)) (hf.sub hc) (fun y hy => by simp [hfP hy, hp hy])
      (by rw [map_sub, he, sub_self]) hx
    simpa [sub_eq_zero] using this
  constructor
  · intro hd
    have hi : Injective (F ∘ₗ sec) := (injective_iff_map_eq_zero _).2 fun t ht => by
      obtain ⟨hc, hp, he⟩ := hsec t
      rw [← he, h₀ _ 0 (hd.1 (sec t) hc hp ht), map_zero]
    exact ⟨hi, Finite.injective_iff_surjective.1 hi⟩
  · intro hb
    refine ⟨fun f hf hfP hfF => ?_, fun φ t => ?_⟩
    · have e : (F ∘ₗ sec) (F₀ f) = 0 := by
        rw [LinearMap.comp_apply, ← hF _ _ (key f hf hfP), hfF]
      refine h.1 f hf hfP (hb.1 (e.trans (map_zero _).symm))
    · obtain ⟨g, hg, hgP, -⟩ := h.2 φ 0
      obtain ⟨u, hu⟩ := hb.2 (t - F g)
      obtain ⟨hc, hp, -⟩ := hsec u
      refine ⟨g + sec u, hg.add hc, fun x hx => by simp [hgP hx, hp hx], ?_⟩
      rw [LinearMap.comp_apply] at hu
      rw [map_add, hu, add_sub_cancel]

/-- The indicator of being determined. -/
def weight (K P : Set M) (F : (M → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : ZMod 2 :=
  open scoped Classical in if IsDetermined K P F then 1 else 0

lemma weight_eq_zero (h : ¬IsDetermined K P F) : weight K P F = 0 := if_neg h

lemma weight_eq_ite (h : IsDetermined K P F₀) (h₀ : IsOn K F₀) (hF : IsOn K F)
    {sec : (Fin n → ZMod 2) →ₗ[ZMod 2] (M → ZMod 2)}
    (hsec : ∀ t, ContinuousOn (sec t) K ∧ EqOn (sec t) 0 P ∧ F₀ (sec t) = t)
    [Decidable (Bijective (F ∘ₗ sec))] :
    weight K P F = if Bijective (F ∘ₗ sec) then 1 else 0 := by
  classical
  exact if_congr (h.iff_bijective h₀ hF hsec) rfl rfl

/-- The determinant modulo two decides the bijectivity of a two by two matrix. -/
lemma ite_bijective_two (u v : Fin 2 → ZMod 2) :
    (if Bijective (fun t : Fin 2 → ZMod 2 => t 0 • u + t 1 • v) then (1 : ZMod 2) else 0) =
      u 0 * v 1 + u 1 * v 0 := by
  revert u v
  decide

/-- The determinant modulo two decides the bijectivity of a one by one matrix. -/
lemma ite_bijective_one (u : Fin 1 → ZMod 2) :
    (if Bijective (fun t : Fin 1 → ZMod 2 => t 0 • u) then (1 : ZMod 2) else 0) = u 0 := by
  revert u
  decide

lemma weight_two {F₀ F : (M → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2)} (h : IsDetermined K P F₀)
    (h₀ : IsOn K F₀) (hF : IsOn K F) {sec : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (M → ZMod 2)}
    (hsec : ∀ t, ContinuousOn (sec t) K ∧ EqOn (sec t) 0 P ∧ F₀ (sec t) = t) :
    weight K P F = F (sec ![1, 0]) 0 * F (sec ![0, 1]) 1 + F (sec ![1, 0]) 1 * F
      (sec ![0, 1]) 0 := by
  classical
  have e : ⇑(F ∘ₗ sec) = fun t => t 0 • F (sec ![1, 0]) + t 1 • F (sec ![0, 1]) :=
      funext fun t => by
    conv_lhs => rw [show t = t 0 • ![1, 0] + t 1 • ![0, 1] by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [weight_eq_ite h h₀ hF hsec, ← ite_bijective_two]
  simp only [e]

lemma weight_one {F₀ F : (M → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2)} (h : IsDetermined K P F₀)
    (h₀ : IsOn K F₀) (hF : IsOn K F) {sec : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (M → ZMod 2)}
    (hsec : ∀ t, ContinuousOn (sec t) K ∧ EqOn (sec t) 0 P ∧ F₀ (sec t) = t) :
    weight K P F = F (sec ![1]) 0 := by
  classical
  have e : ⇑(F ∘ₗ sec) = fun t => t 0 • F (sec ![1]) := funext fun t => by
    conv_lhs => rw [show t = t 0 • ![1] by ext i; fin_cases i; simp]
    rw [map_smul]
    rfl
  rw [weight_eq_ite h h₀ hF hsec, ← ite_bijective_one (F (sec ![1]))]
  simp only [e]

/-- Of the three pairings of four points an even number determines. -/
theorem weight_pairings {a b c d : M} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    weight K P (jumps ![a, b] ![c, d]) =
      weight K P (jumps ![a, d] ![b, c]) + weight K P (jumps ![a, b] ![d, c]) := by
  classical
  have key : ∀ a b c d a' b' c' d' : ZMod 2,
      (a + c) * (b' + d') + (b + d) * (a' + c') =
        ((a + b) * (d' + c') + (d + c) * (a' + b')) +
        ((a + d) * (b' + c') + (b + c) * (a' + d')) := by decide
  have h₁ : IsOn K (jumps ![a, b] ![c, d]) :=
    isOn_jumps (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨hc, hd⟩)
  have h₂ : IsOn K (jumps ![a, d] ![b, c]) :=
    isOn_jumps (Fin.forall_fin_two.2 ⟨ha, hd⟩) (Fin.forall_fin_two.2 ⟨hb, hc⟩)
  have h₃ : IsOn K (jumps ![a, b] ![d, c]) :=
    isOn_jumps (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨hd, hc⟩)
  by_cases hex : ∃ F₀ : (M → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2),
      IsOn K F₀ ∧ IsDetermined K P F₀
  · obtain ⟨F₀, h₀, h⟩ := hex
    obtain ⟨sec, hsec⟩ := h.exists_section
    rw [weight_two h h₀ h₁ hsec, weight_two h h₀ h₂ hsec, weight_two h h₀ h₃ hsec]
    simp only [jumps_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact key _ _ _ _ _ _ _ _
  · push Not at hex
    rw [weight_eq_zero (hex _ h₁), weight_eq_zero (hex _ h₂), weight_eq_zero (hex _ h₃), add_zero]

/-- Moving a single free end. -/
theorem weight_single {a b : M} (ha : a ∈ K) (hb : b ∈ K) :
    weight K P (LinearMap.pi fun _ : Fin 1 => LinearMap.proj b) =
      weight K P (LinearMap.pi fun _ : Fin 1 => LinearMap.proj a) +
        weight K P (jumps ![a] ![b]) := by
  classical
  have key : ∀ a b : ZMod 2, b = a + (a + b) := by decide
  have h₁ : IsOn K (LinearMap.pi fun _ : Fin 1 => LinearMap.proj (φ := fun _ => ZMod 2) b) :=
    fun f g h => funext fun _ => h hb
  have h₂ : IsOn K (LinearMap.pi fun _ : Fin 1 => LinearMap.proj (φ := fun _ => ZMod 2) a) :=
    fun f g h => funext fun _ => h ha
  have h₃ : IsOn K (jumps ![a] ![b]) := isOn_jumps (fun _ => by simpa) fun _ => by simpa
  by_cases hex : ∃ F₀ : (M → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2),
      IsOn K F₀ ∧ IsDetermined K P F₀
  · obtain ⟨F₀, h₀, h⟩ := hex
    obtain ⟨sec, hsec⟩ := h.exists_section
    rw [weight_one h h₀ h₁ hsec, weight_one h h₀ h₂ hsec, weight_one h h₀ h₃ hsec]
    simp only [jumps_apply, LinearMap.pi_apply, LinearMap.proj_apply, Matrix.cons_val_fin_one]
    exact key _ _
  · push Not at hex
    rw [weight_eq_zero (hex _ h₁), weight_eq_zero (hex _ h₂), weight_eq_zero (hex _ h₃), add_zero]

end Linear

section Adjoined

variable {A B P : Set M}

/-- A connected piece with one marked point changes nothing. -/
lemma determines_union_insert (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hBc : IsPreconnected B) (hP : P ⊆ A) {h : M} (hh : h ∈ B) :
    Determines (A ∪ B) (insert h P) ↔ Determines A P := by
  classical
  have glue : ∀ (f : M → ZMod 2) (c : ZMod 2), ContinuousOn f A →
      ∃ g, ContinuousOn g (A ∪ B) ∧ EqOn g f A ∧ EqOn g (fun _ => c) B := fun f c hf => by
    have hgA : EqOn (B.piecewise (fun _ => c) f) f A := fun x hx =>
      Set.piecewise_eq_of_notMem _ _ _ fun h' => Set.disjoint_left.1 hd hx h'
    have hgB : EqOn (B.piecewise (fun _ => c) f) (fun _ => c) B :=
      fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
    exact ⟨_, (hf.congr hgA).union_of_isClosed (continuousOn_const.congr hgB) hA hB, hgA, hgB⟩
  constructor
  · rintro ⟨hu, he⟩
    refine ⟨fun f hf hfP x hx => ?_, fun φ => ?_⟩
    · obtain ⟨g, hg, hgA, hgB⟩ := glue f 0 hf
      rw [← hgA hx]
      refine hu g hg ?_ (.inl hx)
      rintro y (rfl | hy)
      exacts [hgB hh, (hgA (hP hy)).trans (hfP hy)]
    · obtain ⟨g, hg, hgP⟩ := he φ
      exact ⟨g, hg.mono subset_union_left, hgP.mono (subset_insert h P)⟩
  · rintro ⟨hu, he⟩
    refine ⟨fun f hf hfP => ?_, fun φ => ?_⟩
    · rintro x (hx | hx)
      · exact hu f (hf.mono subset_union_left) (hfP.mono (subset_insert h P)) hx
      · rw [hBc.constant (hf.mono subset_union_right) hx hh]
        exact hfP (mem_insert h P)
    · obtain ⟨f, hf, hfP⟩ := he φ
      obtain ⟨g, hg, hgA, hgB⟩ := glue f (φ h) hf
      refine ⟨g, hg, ?_⟩
      rintro y (rfl | hy)
      exacts [hgB hh, (hgA (hP hy)).trans (hfP hy)]

/-- A piece without marked points prevents uniqueness. -/
lemma not_determines_union (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hBne : B.Nonempty) (hP : P ⊆ A) : ¬Determines (A ∪ B) P := by
  classical
  rintro ⟨hu, -⟩
  obtain ⟨x, hx⟩ := hBne
  have hA' : EqOn (B.piecewise (1 : M → ZMod 2) 0) (fun _ => 0) A := fun y hy =>
    Set.piecewise_eq_of_notMem _ _ _ fun h => Set.disjoint_left.1 hd hy h
  have hB' : EqOn (B.piecewise (1 : M → ZMod 2) 0) (fun _ => 1) B :=
    fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have := hu _ ((continuousOn_const.congr hA').union_of_isClosed
    (continuousOn_const.congr hB') hA hB) (fun y hy => hA' (hP hy)) (.inr hx)
  exact one_ne_zero ((hB' hx).symm.trans this)

/-- Two marked points in one connected piece prevent existence. -/
lemma not_determines_of_preconnected {K : Set M} (hBK : B ⊆ K) (hBc : IsPreconnected B) {h l : M}
    (hh : h ∈ B) (hl : l ∈ B) (hne : h ≠ l) (hhP : h ∈ P) (hlP : l ∈ P) : ¬Determines K P := by
  classical
  rintro ⟨-, he⟩
  obtain ⟨f, hf, hfP⟩ := he fun x => if x = h then 1 else 0
  have := hBc.constant (hf.mono hBK) hh hl
  rw [hfP hhP, hfP hlP] at this
  simp [hne.symm] at this

/-- Two strands with free ends `h` and `l`, of which the second is marked, act as the single
value at the far end of the second. -/
theorem isDetermined_union_ends [T2Space M] {K : Set M} (hK : IsClosed K) (hP : P ⊆ K) {a b h l : M}
    (ha : a ∈ K) (hb : b ∈ K) (hh : h ∉ K) (hl : l ∉ K) (hne : h ≠ l) :
    IsDetermined (K ∪ {h, l}) (insert l P) (jumps ![h, l] ![a, b]) ↔
      IsDetermined K P (LinearMap.pi fun _ : Fin 1 => LinearMap.proj b) := by
  classical
  have glue : ∀ (f : M → ZMod 2) (x y : ZMod 2), ContinuousOn f K →
      ∃ g, ContinuousOn g (K ∪ {h, l}) ∧ EqOn g f K ∧ g h = x ∧ g l = y := fun f x y hf => by
    have hgK : EqOn (update (update f h x) l y) f K := fun z hz => by
      rw [update_of_ne (by rintro rfl; exact hl hz), update_of_ne (by rintro rfl; exact hh hz)]
    refine ⟨update (update f h x) l y, (hf.congr hgK).union_of_isClosed ?_ hK
      (Set.toFinite _).isClosed, hgK, by rw [update_of_ne hne, update_self], update_self ..⟩
    rw [Set.insert_eq]
    exact (continuousOn_singleton _ _).union_of_isClosed (continuousOn_singleton _ _)
      isClosed_singleton isClosed_singleton
  constructor
  · rintro ⟨hu, he⟩
    refine ⟨fun f hf hfP hfF x hx => ?_, fun φ t => ?_⟩
    · obtain ⟨g, hg, hgK, gh, gl⟩ := glue f (f a) 0 hf
      rw [← hgK hx]
      refine hu g hg ?_ ?_ (.inl hx)
      · rintro y (rfl | hy)
        exacts [gl, (hgK (hP hy)).trans (hfP hy)]
      · funext j
        fin_cases j
        · show g h + g a = 0
          rw [gh, hgK ha, CharTwo.add_self_eq_zero]
        · show g l + g b = 0
          rw [gl, hgK hb, zero_add]
          exact congrFun hfF 0
    · obtain ⟨g, hg, hgP, hgF⟩ := he (update φ l (t 0)) 0
      refine ⟨g, hg.mono subset_union_left, fun y hy => ?_, funext fun j => ?_⟩
      · rw [hgP (.inr hy), update_of_ne (by rintro rfl; exact hl (hP hy))]
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        have e : g l + g b = 0 := congrFun hgF 1
        show g b = t 0
        rw [← CharTwo.add_eq_zero.1 e, hgP (mem_insert l P), update_self]
  · rintro ⟨hu, he⟩
    refine ⟨fun g hg hgP hgF => ?_, fun φ t => ?_⟩
    · have e₀ : g h + g a = 0 := congrFun hgF 0
      have e₁ : g l + g b = 0 := congrFun hgF 1
      have gl : g l = 0 := hgP (mem_insert l P)
      have gK := hu g (hg.mono subset_union_left) (hgP.mono (subset_insert l P))
        (funext fun _ => show g b = 0 by rwa [gl, zero_add] at e₁)
      rintro x (hx | rfl | rfl)
      exacts [gK hx, (CharTwo.add_eq_zero.1 e₀).trans (gK ha), gl]
    · obtain ⟨f, hf, hfP, hfF⟩ := he φ fun _ => t 1 + φ l
      obtain ⟨g, hg, hgK, gh, gl⟩ := glue f (t 0 + f a) (φ l) hf
      refine ⟨g, hg, ?_, funext fun j => ?_⟩
      · rintro y (rfl | hy)
        exacts [gl, (hgK (hP hy)).trans (hfP hy)]
      have e : f b = t 1 + φ l := congrFun hfF 0
      fin_cases j
      · show g h + g a = t 0
        rw [gh, hgK ha, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · show g l + g b = t 1
        rw [gl, hgK hb, e, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

end Adjoined

end Canon.Skein.StatedCharacter

end
