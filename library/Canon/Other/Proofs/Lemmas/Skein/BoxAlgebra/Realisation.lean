import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SubWindow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.TensorTangle
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StateExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Every matching is realised at a flat row

At a flat row every planar matching is realised by a link. Two adjacent strands make a flat row of
a narrow window, where a state with a turn of a winding is a cap over a cup; and a flat row in the
lower half of the box followed by one in the upper half stacks the matchings.

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_stack_halves`
* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_stack_above`, `exists_stack_below`
* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_beside`
* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_realises`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

/-- An increasing chart of an interval moves given points of it near zero. -/
theorem exists_squeeze {a b η : ℝ} (hab : a < b) (hη : 0 < η) {m : ℕ} (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Ioo a b) :
    ∃ (f : ℝ → ℝ) (x' : Fin m → ℝ), ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∀ t, f t ∈ Ioo a b) ∧ (∀ i, |x' i| < η) ∧ ∀ i, f (x' i) = x i := by
  set ρ := (b - a) / Real.pi
  have hρ : 0 < ρ := div_pos (sub_pos.2 hab) Real.pi_pos
  set v : Fin m → ℝ := fun i => (x i - (a + b) / 2) / ρ
  set K := (∑ i, |Real.tan (v i)| + 1) / η
  have hsum : 0 ≤ ∑ i, |Real.tan (v i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hK : 0 < K := div_pos (by linarith) hη
  have hv : ∀ i, v i ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun i => by
    obtain ⟨h1, h2⟩ := hx i
    have hπ : Real.pi / 2 * ρ = (b - a) / 2 := by simp only [ρ]; field_simp
    constructor
    · rw [lt_div_iff₀ hρ]; linarith
    · rw [div_lt_iff₀ hρ]; linarith
  have hd : ∀ t, HasDerivAt (fun u => (a + b) / 2 + ρ * Real.arctan (K * u))
      (ρ * (1 / (1 + (K * t) ^ 2) * (K * 1))) t := fun t =>
    (((Real.hasDerivAt_arctan _).comp t ((hasDerivAt_id t).const_mul K)).const_mul ρ).const_add _
  refine ⟨fun u => (a + b) / 2 + ρ * Real.arctan (K * u), fun i => Real.tan (v i) / K,
    contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
      (contDiff_const.mul contDiff_id))), fun t => ?_, fun t => ?_, fun i => ?_, fun i => ?_⟩
  · rw [(hd t).deriv]
    positivity
  · obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (K * t)
    have h3 := mul_lt_mul_of_pos_left h1 hρ
    have h4 := mul_lt_mul_of_pos_left h2 hρ
    have hπ : ρ * (Real.pi / 2) = (b - a) / 2 := by simp only [ρ]; field_simp
    rw [mul_neg] at h3
    constructor <;> linarith
  · rw [abs_div, abs_of_pos hK, div_lt_iff₀ hK, show η * K = ∑ i, |Real.tan (v i)| + 1 by
      simp [K]; field_simp]
    linarith [Finset.single_le_sum (f := fun i => |Real.tan (v i)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)]
  · show (a + b) / 2 + ρ * Real.arctan (K * (Real.tan (v i) / K)) = x i
    rw [mul_div_cancel₀ _ hK.ne', Real.arctan_tan (hv i).1 (hv i).2]
    simp only [v]
    field_simp
    ring

/-- The straight segments at the positions `x` over the levels of the box. -/
lemma isPlanarTangle_segments {m : ℕ} {x : Fin m → ℝ} (hx : Injective x) {a b : ℝ} (hab : a < b) :
    IsPlanarTangle x x a b (⋃ i, graphPiece (fun _ => x i) a b) (PlanarMatching.id m) 0 :=
  isPlanarTangle_graphs hab (fun _ => continuousOn_const) fun _ _ => hx

lemma mem_segments {m : ℕ} {x : Fin m → ℝ} {a b : ℝ} {z : ℝ × ℝ} :
    z ∈ ⋃ i, graphPiece (fun _ => x i) a b ↔ z.2 ∈ Icc a b ∧ ∃ i, z.1 = x i := by
  simp [mem_iUnion, mem_graphPiece]

lemma eq_of_partner_ne {α : Type*} {f g : α → α} (h : ∀ x y z : α, y ≠ x → z ≠ x → y = z)
    (hf : ∀ x, f x ≠ x) (hg : ∀ x, g x ≠ x) : f = g :=
  funext fun x => h x _ _ (hf x) (hg x)

/-- There is one matching of two points to none. -/
lemma eq_of_two_zero (D D' : PlanarMatching 2 0) : D = D' := by
  refine PlanarMatching.ext (eq_of_partner_ne ?_ D.partner_ne D'.partner_ne)
  decide

/-- There is one matching of no points to two. -/
lemma eq_of_zero_two (D D' : PlanarMatching 0 2) : D = D' := by
  refine PlanarMatching.ext (eq_of_partner_ne ?_ D.partner_ne D'.partner_ne)
  decide

/-! ### The two halves of the square -/

/-- The change of levels onto those of the lower half. -/
def lowerLevel (u : ℝ) : ℝ := -Real.exp (-u - 1)

/-- The change of levels onto those of the upper half. -/
def upperLevel (u : ℝ) : ℝ := Real.exp (u - 1)

lemma contDiff_lowerLevel : ContDiff ℝ ∞ lowerLevel := by unfold lowerLevel; fun_prop

lemma contDiff_upperLevel : ContDiff ℝ ∞ upperLevel := by unfold upperLevel; fun_prop

lemma lowerLevel_neg (u : ℝ) : lowerLevel u < 0 := neg_neg_of_pos (Real.exp_pos _)

lemma upperLevel_pos (u : ℝ) : 0 < upperLevel u := Real.exp_pos _

lemma lowerLevel_neg_one : lowerLevel (-1) = -1 := by simp [lowerLevel]

lemma upperLevel_one : upperLevel 1 = 1 := by simp [upperLevel]

lemma deriv_lowerLevel_pos (t : ℝ) : 0 < deriv lowerLevel t := by
  have h : HasDerivAt lowerLevel (-(Real.exp (-t - 1) * (-1))) t :=
    ((((hasDerivAt_id t).neg).sub_const 1).exp).neg
  rw [h.deriv, mul_neg_one, neg_neg]
  exact Real.exp_pos _

lemma deriv_upperLevel_pos (t : ℝ) : 0 < deriv upperLevel t := by
  have h : HasDerivAt upperLevel (Real.exp (t - 1) * 1) t :=
    (((hasDerivAt_id t).sub_const 1).exp)
  rw [h.deriv, mul_one]
  exact Real.exp_pos _

lemma image_lowerLevel_subset : Prod.map (id : ℝ → ℝ) lowerLevel '' square ⊆ square := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨hu.1, abs_lt.2 ⟨?_, (lowerLevel_neg _).trans one_pos⟩⟩
  rw [← lowerLevel_neg_one]
  exact strictMono_of_deriv_pos deriv_lowerLevel_pos (abs_lt.1 hu.2).1

lemma image_upperLevel_subset : Prod.map (id : ℝ → ℝ) upperLevel '' square ⊆ square := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨hu.1, abs_lt.2 ⟨(neg_one_lt_zero).trans (upperLevel_pos _), ?_⟩⟩
  rw [← upperLevel_one]
  exact strictMono_of_deriv_pos deriv_upperLevel_pos (abs_lt.1 hu.2).2

/-- The lines of a row with a tangle in each half of the square. -/
def stackSet {m : ℕ} (x : Fin m → ℝ) (T₁ T₂ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  rowLines x \ (Prod.map id lowerLevel '' square ∪ Prod.map id upperLevel '' square) ∪
      Prod.map id lowerLevel '' ((T₁ ∪ rowTails x) ∩ square) ∪
    Prod.map id upperLevel '' ((T₂ ∪ rowTails x) ∩ square)

lemma snd_of_mem_lower {A : Set (ℝ × ℝ)} {z : ℝ × ℝ} (h : z ∈ Prod.map id lowerLevel '' A) :
    z.2 < 0 := by
  obtain ⟨u, -, rfl⟩ := h
  exact lowerLevel_neg _

lemma snd_of_mem_upper {A : Set (ℝ × ℝ)} {z : ℝ × ℝ} (h : z ∈ Prod.map id upperLevel '' A) :
    0 < z.2 := by
  obtain ⟨u, -, rfl⟩ := h
  exact upperLevel_pos _

lemma preimage_half_upperLevel {m : ℕ} (x : Fin m → ℝ) (A : Set (ℝ × ℝ)) :
    Prod.map id upperLevel ⁻¹' (rowLines x \ Prod.map id lowerLevel '' square ∪
      Prod.map id lowerLevel '' A) = rowLines x := by
  ext z
  have hz := fun B (h : Prod.map id upperLevel z ∈ Prod.map id lowerLevel '' B) =>
    (snd_of_mem_lower h).not_gt (upperLevel_pos z.2)
  exact ⟨fun h => h.elim (fun h => h.1) fun h => (hz A h).elim,
    fun h => .inl ⟨h, hz square⟩⟩

lemma preimage_half_lowerLevel {m : ℕ} (x : Fin m → ℝ) (A : Set (ℝ × ℝ)) :
    Prod.map id lowerLevel ⁻¹' (rowLines x \ Prod.map id upperLevel '' square ∪
      Prod.map id upperLevel '' A) = rowLines x := by
  ext z
  have hz := fun B (h : Prod.map id lowerLevel z ∈ Prod.map id upperLevel '' B) =>
    (snd_of_mem_upper h).not_gt (lowerLevel_neg z.2)
  exact ⟨fun h => h.elim (fun h => h.1) fun h => (hz A h).elim,
    fun h => .inl ⟨h, hz square⟩⟩

lemma glue_halves {m : ℕ} (x : Fin m → ℝ) (T₁ T₂ : Set (ℝ × ℝ)) :
    (rowLines x \ Prod.map id lowerLevel '' square ∪
        Prod.map id lowerLevel '' ((T₁ ∪ rowTails x) ∩ square)) \
          Prod.map id upperLevel '' square ∪
      Prod.map id upperLevel '' ((T₂ ∪ rowTails x) ∩ square) = stackSet x T₁ T₂ := by
  rw [stackSet, union_sdiff_distrib, sdiff_sdiff,
    (Set.disjoint_left.2 fun z hl hu =>
      (snd_of_mem_lower hl).not_gt (snd_of_mem_upper hu)).sdiff_eq_left]

lemma glue_halves' {m : ℕ} (x : Fin m → ℝ) (T₁ T₂ : Set (ℝ × ℝ)) :
    (rowLines x \ Prod.map id upperLevel '' square ∪
        Prod.map id upperLevel '' ((T₂ ∪ rowTails x) ∩ square)) \
          Prod.map id lowerLevel '' square ∪
      Prod.map id lowerLevel '' ((T₁ ∪ rowTails x) ∩ square) = stackSet x T₁ T₂ := by
  rw [stackSet, union_sdiff_distrib, sdiff_sdiff,
    (Set.disjoint_left.2 fun z hu hl =>
      (snd_of_mem_lower hl).not_gt (snd_of_mem_upper hu)).sdiff_eq_left,
    union_comm (Prod.map id upperLevel '' square) _, union_right_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p}
  {C : Set (TangentBundle J M)} {N : ℕ} {x : Fin N → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A flat row is that of a link straight over the window. -/
theorem IsFlatRow.exists_isFlatOver (hp : IsLineFibred I J p) (h : IsFlatRow W C x) :
    ∃ L, L.IsRegularShadow I p ∧ IsFlatOver W L (rowLines x) ∧ outsideBox W L = C := by
  obtain ⟨L, hr, hL⟩ := h.exists_link
  have hT := isPlanarTangle_segments h.strictMono.injective (show (-1 : ℝ) < 1 by norm_num)
  have hT1 : ∀ z ∈ ⋃ i, graphPiece (fun _ => x i) (-1) 1, |z.1| < 1 := fun z hz => by
    obtain ⟨-, i, hi⟩ := mem_segments.1 hz
    exact hi ▸ h.abs_lt i
  have hL' : HoldsInBox W.space C
      (planarLift (⋃ i, graphPiece (fun _ => x i) (-1) 1)) L := hL.congr (by
    rw [show lineSet (Finset.univ.image x) = planarLift (rowLines x) by
      ext q; simp [lineSet, planarLift, rowLines, eq_comm]]
    exact inBox_planarLift_congr fun z _ hz =>
      ⟨fun hm => mem_segments.2 ⟨abs_le.1 hz.le, hm⟩, fun hm => (mem_segments.1 hm).2⟩)
  obtain ⟨_, -, -, hover, hC⟩ := Realises.exists_isFlatOver hp h ⟨_, hT, hT1, hL'⟩
  refine ⟨L, hr, ⟨hover.fibred, ?_⟩, hC⟩
  rw [Realises.over_eq hT hT1 hL' h]
  congr 2
  ext z
  simp only [mem_union, mem_segments, rowTails, rowLines, mem_ofPred_eq]
  constructor
  · rintro (⟨-, hi⟩ | ⟨-, hi⟩) <;> exact hi
  · intro hi
    rcases le_total |z.2| 1 with h1 | h1
    exacts [.inl ⟨abs_le.1 h1, hi⟩, .inr ⟨h1, hi⟩]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- At the standard row of two strands a cap over a cup is realised by a cap below some level and a
cup above it. -/
theorem IsFlatRow.exists_turnTangles
    (h : IsFlatRow W C (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)) :
    ∃ (l w : ℝ) (lower upper : Set (ℝ × ℝ)) (c₁ c₂ : ℕ) (L : FramedLink J M),
      0 < w ∧ |l| + w < 1 / 2 ∧
      IsPlanarTangle (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ) Fin.elim0
        (-1) (l - w) lower (PlanarMatching.capAt (n := 0) 0) c₁ ∧
      IsPlanarTangle Fin.elim0 (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)
        (l + w) 1 upper (PlanarMatching.cupAt (n := 0) 0) c₂ ∧
      (∀ z ∈ lower ∪ upper, |z.1| < 1) ∧ HoldsInBox W.space C (planarLift (lower ∪ upper)) L := by
  set x₀ : Fin 1 → ℝ := fun _ => -(1 / 32)
  have hrow : IsRow (1 / 1000) x₀ := by
    refine ⟨by norm_num, le_rfl, fun _ => by norm_num [x₀], fun i j hij => ?_,
      fun _ => by norm_num [x₀]⟩
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  obtain ⟨L₀, -, hL₀⟩ := h.exists_link
  rw [image_snoc_zero] at hL₀
  have hφ := W.isPositiveEmbedding
  have hS := isStrand_of_holds hφ (fun u hu => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact (hrow.mem j).2) hL₀
  obtain ⟨V, hV⟩ := hS.exists_holds_path (hrow.isWinding_excursion true).isPath isFrame_vertical
    (fun _ => by simp) (by simpa using (hrow.isWinding_excursion true).notMem)
  rw [framedGraph_vertical] at hV
  obtain ⟨L', hL', -⟩ := hrow.exists_winding_states (R := ℤ) hφ 1 true hL₀ hV
  obtain ⟨l, i, lower, upper, D₁, D₂, c₁, c₂, hl, hlow, hup, hwidth, hset⟩ :=
    hrow.exists_narrow_state true ∅ ⟨(0, true), by simp [IsGraphState]⟩
  obtain ⟨hl1, hl2⟩ := _root_.abs_lt.1 (show |l| < 1 / 4 - 1 / 8000 by linarith)
  rw [eq_of_two_zero D₁ (PlanarMatching.capAt 0)] at hlow
  rw [eq_of_zero_two D₂ (PlanarMatching.cupAt 0)] at hup
  refine ⟨l, 1 / 1000 / 8, lower, upper, c₁, c₂, L' ∅, by norm_num, by linarith, ?_, ?_,
    fun z hz => (hwidth z hz).trans_lt (by norm_num), (hL' ∅).congr ?_⟩
  · convert hlow using 1
  · convert hup using 1
  refine inBox_planarLift_congr fun z _ hz => ⟨fun hm => ?_, fun hm => ?_⟩
  · have := hset.subset ⟨hm, abs_le.1 hz.le⟩
    simpa using this
  · refine (hset.symm.subset (show z ∈ lower ∪ _ ∪ upper from ?_)).1
    rcases hm with hm | hm
    exacts [.inl (.inl hm), .inr hm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- At the standard row of two strands a cap over a cup is realised by a tangle that misses some
level. -/
theorem IsFlatRow.exists_realises_turn
    (h : IsFlatRow W C (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)) :
    ∃ c T l w L, 0 < w ∧ |l| + w < 1 ∧
      IsPlanarTangle (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)
        (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ) (-1) 1 T
        (PlanarMatching.capCup 0) c ∧
      (∀ z ∈ T, |z.1| < 1) ∧ (∀ z ∈ T, w ≤ |z.2 - l|) ∧
      HoldsInBox W.space C (planarLift T) L := by
  obtain ⟨l, w, lower, upper, c₁, c₂, L, hw, hlw, hlow, hup, hwidth, hL⟩ := h.exists_turnTangles
  obtain ⟨hl1, hl2⟩ : -1 < l - w ∧ l + w < 1 :=
    ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
  have hmid := (hlow.stack hl1 (show l - w < l + w by linarith) (fun j => j.elim0)
    (isPlanarTangle_empty _ _ _ _ (PlanarMatching.id 0))).stack (by linarith) hl2
      (fun j => j.elim0) hup
  rw [PlanarMatching.comp_id, (PlanarMatching.capAt_comp_cupAt (0 : Fin 1)).1, union_empty] at hmid
  refine ⟨_, _, l, w, L, hw, by linarith, hmid, hwidth, fun z hz => ?_, hL⟩
  rcases hz with hz | hz
  · exact le_abs.2 (.inr (by linarith [(hlow.level_mem hz).2]))
  · exact le_abs.2 (.inl (by linarith [(hup.level_mem hz).1]))

variable (hp : IsLineFibred I J p)
include hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A flat row is cut into a lower and an upper half. -/
theorem IsFlatRow.exists_halves (h : IsFlatRow W C x) :
    ∃ (L₀ : FramedLink J M) (W₁ W₂ : FibreWindow I o p), L₀.IsRegularShadow I p ∧
      IsFlatOver W L₀ (rowLines x) ∧ outsideBox W L₀ = C ∧
      IsSubWindow W W₁ (Prod.map id lowerLevel) ∧ IsSubWindow W W₂ (Prod.map id upperLevel) := by
  obtain ⟨L₀, hr₀, h₀, hC₀⟩ := h.exists_isFlatOver hp
  have hid : ∀ t, (0 : ℝ) < deriv id t := fun t => by simp
  obtain ⟨W₁, hW₁⟩ := exists_isSubWindow W contDiff_id contDiff_lowerLevel hid deriv_lowerLevel_pos
  obtain ⟨W₂, hW₂⟩ := exists_isSubWindow W contDiff_id contDiff_upperLevel hid deriv_upperLevel_pos
  exact ⟨L₀, W₁, W₂, hr₀, h₀, hC₀, hW₁, hW₂⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] hp in
/-- A link flat along one tangle in each half realises the stack. -/
theorem IsFlatRow.realises_stack (h : IsFlatRow W C x) {D₁ D₂ : PlanarMatching N N} {c₁ c₂ : ℕ}
    {T₁ T₂ : Set (ℝ × ℝ)} (hT₁ : IsPlanarTangle x x (-1) 1 T₁ D₁ c₁)
    (hT₁w : ∀ z ∈ T₁, |z.1| < 1) (hT₂ : IsPlanarTangle x x (-1) 1 T₂ D₂ c₂)
    (hT₂w : ∀ z ∈ T₂, |z.1| < 1) {L : FramedLink J M}
    (hL : IsFlatOver W L (stackSet x T₁ T₂)) (hout : outsideBox W L = C) :
    Realises W C x (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L := by
  have hxi := h.strictMono.injective
  have himg : ∀ {f : ℝ → ℝ} {D : PlanarMatching N N} {c : ℕ} {T : Set (ℝ × ℝ)},
      StrictMono f → Continuous f → IsPlanarTangle x x (-1) 1 T D c →
      IsPlanarTangle x x (f (-1)) (f 1) (Prod.map id f '' T) D c := fun {f D c T} hf hfc hT =>
    hT.image (continuous_id.prodMap hfc) (injective_id.prodMap hf.injective)
      (fun _ => rfl) (fun _ => rfl) fun z hz =>
        ⟨⟨hf.monotone hz.1, hf.monotone hz.2⟩, fun e => hf.injective e,
          fun e => hf.injective e⟩
  have hg := strictMono_of_deriv_pos deriv_lowerLevel_pos
  have hk := strictMono_of_deriv_pos deriv_upperLevel_pos
  set g := lowerLevel
  set k := upperLevel
  have hneg : g 1 < k (-1) := (lowerLevel_neg 1).trans (upperLevel_pos (-1))
  have hall := ((himg hg contDiff_lowerLevel.continuous hT₁).stack (hg (by norm_num)) hneg hxi
    (isPlanarTangle_segments hxi hneg)).stack ((hg (by norm_num)).trans hneg) (hk (by norm_num))
      hxi (himg hk contDiff_upperLevel.continuous hT₂)
  rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, add_zero, add_zero] at hall
  have hg1 : g (-1) = -1 := lowerLevel_neg_one
  have hk1 : k 1 = 1 := upperLevel_one
  rw [hg1, hk1] at hall
  refine hL.realises hall ?_ (fun z hz => ?_) hout
  · rintro z ((⟨u, hu, rfl⟩ | hz) | ⟨u, hu, rfl⟩)
    · exact hT₁w u hu
    · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
      exact hi ▸ h.abs_lt i
    · exact hT₂w u hu
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨hza, hzb⟩ := _root_.abs_lt.1 hz1
  constructor
  · rintro ((⟨hzl, hn⟩ | ⟨u, ⟨hu, hus⟩, rfl⟩) | ⟨u, ⟨hu, hus⟩, rfl⟩)
    · simp only [mem_union, not_or] at hn
      refine .inl (.inr (mem_segments.2 ⟨⟨not_lt.1 fun hlt => hn.1 ?_,
        not_lt.1 fun hgt => hn.2 ?_⟩, hzl⟩))
      · obtain ⟨s, hs⟩ : ∃ s, g s = z.2 :=
          mem_range_of_exists_le_of_exists_ge contDiff_lowerLevel.continuous
            ⟨-1, hg1.trans_le hza.le⟩ ⟨1, hlt.le⟩
        exact ⟨(z.1, s), ⟨hz0, _root_.abs_lt.2 ⟨hg.lt_iff_lt.1 (by rw [hs, hg1]; exact hza),
          hg.lt_iff_lt.1 (by rw [hs]; exact hlt)⟩⟩, Prod.ext rfl hs⟩
      · obtain ⟨s, hs⟩ : ∃ s, k s = z.2 :=
          mem_range_of_exists_le_of_exists_ge contDiff_upperLevel.continuous
            ⟨-1, hgt.le⟩ ⟨1, hzb.le.trans_eq hk1.symm⟩
        exact ⟨(z.1, s), ⟨hz0, _root_.abs_lt.2 ⟨hk.lt_iff_lt.1 (by rw [hs]; exact hgt),
          hk.lt_iff_lt.1 (by rw [hs, hk1]; exact hzb)⟩⟩, Prod.ext rfl hs⟩
    · exact .inl (.inl ⟨u, hu.resolve_right fun ht => hus.2.not_ge ht.1, rfl⟩)
    · exact .inr ⟨u, hu.resolve_right fun ht => hus.2.not_ge ht.1, rfl⟩
  · have hout₁ : ∀ {w : ℝ × ℝ}, g 1 ≤ w.2 → w ∉ Prod.map id g '' square := by
      rintro w hw ⟨u, hu, rfl⟩
      exact hw.not_gt (hg (_root_.abs_lt.1 hu.2).2)
    have hout₂ : ∀ {w : ℝ × ℝ}, w.2 ≤ k (-1) → w ∉ Prod.map id k '' square := by
      rintro w hw ⟨u, hu, rfl⟩
      exact hw.not_gt (hk (_root_.abs_lt.1 hu.2).1)
    rintro ((⟨u, hu, rfl⟩ | hzs) | ⟨u, hu, rfl⟩)
    · obtain ⟨l0, l1⟩ := hT₁.level_mem hu
      rcases l1.lt_or_eq with l1 | l1
      · refine .inl (.inr ⟨u, ⟨.inl hu, hT₁w u hu, _root_.abs_lt.2 ⟨?_, l1⟩⟩, rfl⟩)
        exact hg.lt_iff_lt.1 (hg1.trans_lt hza)
      · obtain ⟨i, hi⟩ := hT₁.eq_high (by norm_num) hu l1
        subst hi
        exact .inl (.inl ⟨⟨i, rfl⟩, not_or.2 ⟨hout₁ le_rfl, hout₂ hneg.le⟩⟩)
    · obtain ⟨⟨s0, s1⟩, hzl⟩ := mem_segments.1 hzs
      exact .inl (.inl ⟨hzl, not_or.2 ⟨hout₁ s0, hout₂ s1⟩⟩)
    · obtain ⟨l0, l1⟩ := hT₂.level_mem hu
      rcases l0.lt_or_eq with l0 | l0
      · refine .inr ⟨u, ⟨.inl hu, hT₂w u hu, _root_.abs_lt.2 ⟨l0, ?_⟩⟩, rfl⟩
        exact hk.lt_iff_lt.1 (hzb.trans_eq hk1.symm)
      · obtain ⟨i, hi⟩ := hT₂.eq_low (by norm_num) hu l0.symm
        subst hi
        exact .inl (.inl ⟨⟨i, rfl⟩, not_or.2 ⟨hout₁ hneg.le, hout₂ le_rfl⟩⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- **Flat stacking in halves of the box.** A straight link holds the row in the box and in its
lower half; a link realised there is flat over the window along its set there and straight lines,
it holds a row in the upper half, and what is realised in both halves is stacked. -/
theorem IsFlatRow.exists_stack_halves_flat (h : IsFlatRow W C x) :
    ∃ (W₁ : FibreWindow I o p) (C₁ : Set (TangentBundle J M)) (L₀ : FramedLink J M),
      IsSubWindow W W₁ (Prod.map id lowerLevel) ∧ IsFlatRow W₁ C₁ x ∧
      HoldsInBox W.space C (planarLift (rowLines x)) L₀ ∧
      HoldsInBox W₁.space C₁ (planarLift (rowLines x)) L₀ ∧
      ∀ D₁ c₁ L₁, Realises W₁ C₁ x D₁ c₁ L₁ →
        ∃ (W₂ : FibreWindow I o p) (C₂ : Set (TangentBundle J M)),
          IsSubWindow W W₂ (Prod.map id upperLevel) ∧ IsFlatRow W₂ C₂ x ∧
          HoldsInBox W₂.space C₂ (planarLift (rowLines x)) L₁ ∧
          outsideBox W L₁ = C ∧
          (∀ S₁, IsFlatOver W₁ L₁ S₁ → IsFlatOver W L₁
            (rowLines x \ Prod.map id lowerLevel '' square ∪
              Prod.map id lowerLevel '' (S₁ ∩ square))) ∧
          ∀ D₂ c₂ L₂, Realises W₂ C₂ x D₂ c₂ L₂ →
            Realises W C x (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₂ := by
  obtain ⟨L₀, W₁, W₂, hr₀, h₀, hC₀, hW₁, hW₂⟩ := h.exists_halves hp
  have hflat₁ := h₀.sub hW₁
  rw [show Prod.map id lowerLevel ⁻¹' rowLines x = rowLines x from rfl] at hflat₁
  have hrow₁ := hflat₁.isFlatRow hr₀ h.abs_lt h.strictMono
  refine ⟨W₁, _, L₀, hW₁, hrow₁, hC₀ ▸ h₀.holdsInBox, hflat₁.holdsInBox,
    fun D₁ c₁ L₁ hL₁ => ?_⟩
  obtain ⟨T₁, hT₁, hT₁w, hS₁, hout₁⟩ := hL₁.exists_isFlatOver hp hrow₁
  have hflat := h₀.glue hW₁ hS₁ hout₁
  have hflat₂ := hflat.sub hW₂
  rw [preimage_half_upperLevel] at hflat₂
  have hrow₂ := hflat₂.isFlatRow (hL₁.isRegularShadow hrow₁ hp) h.abs_lt h.strictMono
  refine ⟨W₂, _, hW₂, hrow₂, hflat₂.holdsInBox,
    by rw [outsideBox_eq_of_sub hW₁ image_lowerLevel_subset hout₁, hC₀],
    fun S₁ hS => h₀.glue hW₁ hS hout₁, fun D₂ c₂ L₂ hL₂ => ?_⟩
  obtain ⟨T₂, hT₂, hT₂w, hS₂, hout₂⟩ := hL₂.exists_isFlatOver hp hrow₂
  have hfinal := hflat.glue hW₂ hS₂ hout₂
  rw [glue_halves] at hfinal
  exact h.realises_stack hT₁ hT₁w hT₂ hT₂w hfinal (by
    rw [outsideBox_eq_of_sub hW₂ image_upperLevel_subset hout₂,
      outsideBox_eq_of_sub hW₁ image_lowerLevel_subset hout₁, hC₀])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- **Stacking in halves of the box.** A straight link holds the row in the box and in its lower
half, a link realised there holds a row in the upper half, and what is realised in both halves is
stacked. -/
theorem IsFlatRow.exists_stack_halves (h : IsFlatRow W C x) :
    ∃ (W₁ : FibreWindow I o p) (C₁ : Set (TangentBundle J M)) (L₀ : FramedLink J M),
      IsSubWindow W W₁ (Prod.map id lowerLevel) ∧ IsFlatRow W₁ C₁ x ∧
      HoldsInBox W.space C (planarLift (rowLines x)) L₀ ∧
      HoldsInBox W₁.space C₁ (planarLift (rowLines x)) L₀ ∧
      ∀ D₁ c₁ L₁, Realises W₁ C₁ x D₁ c₁ L₁ →
        ∃ (W₂ : FibreWindow I o p) (C₂ : Set (TangentBundle J M)),
          IsSubWindow W W₂ (Prod.map id upperLevel) ∧ IsFlatRow W₂ C₂ x ∧
          HoldsInBox W₂.space C₂ (planarLift (rowLines x)) L₁ ∧
          ∀ D₂ c₂ L₂, Realises W₂ C₂ x D₂ c₂ L₂ →
            Realises W C x (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₂ := by
  obtain ⟨W₁, C₁, L₀, hW₁, h₁, hL₀, hL₀', H⟩ := h.exists_stack_halves_flat hp
  exact ⟨W₁, C₁, L₀, hW₁, h₁, hL₀, hL₀', fun D₁ c₁ L₁ hL₁ =>
    let ⟨W₂, C₂, hW₂, h₂, hL₁', _, _, H₂⟩ := H D₁ c₁ L₁ hL₁
    ⟨W₂, C₂, hW₂, h₂, hL₁', H₂⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- **Stacking from below.** There is a flat row of the lower half, above each link realised
there a flat row of the upper half, and what is realised in both is stacked. -/
theorem IsFlatRow.exists_stack_above (h : IsFlatRow W C x) :
    ∃ (W₁ : FibreWindow I o p) (C₁ : Set (TangentBundle J M)), IsFlatRow W₁ C₁ x ∧
      ∀ D₁ c₁ L₁, Realises W₁ C₁ x D₁ c₁ L₁ →
        ∃ (W₂ : FibreWindow I o p) (C₂ : Set (TangentBundle J M)), IsFlatRow W₂ C₂ x ∧
          ∀ D₂ c₂ L₂, Realises W₂ C₂ x D₂ c₂ L₂ →
            Realises W C x (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₂ := by
  obtain ⟨W₁, C₁, -, -, h₁, -, -, H⟩ := h.exists_stack_halves hp
  exact ⟨W₁, C₁, h₁, fun D₁ c₁ L₁ hL₁ =>
    let ⟨W₂, C₂, _, h₂, _, H₂⟩ := H D₁ c₁ L₁ hL₁
    ⟨W₂, C₂, h₂, H₂⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- **Stacking from above.** There is a flat row of the upper half, below each link realised
there a flat row of the lower half, and what is realised in both is stacked. -/
theorem IsFlatRow.exists_stack_below (h : IsFlatRow W C x) :
    ∃ (W₂ : FibreWindow I o p) (C₂ : Set (TangentBundle J M)), IsFlatRow W₂ C₂ x ∧
      ∀ D₂ c₂ L₂, Realises W₂ C₂ x D₂ c₂ L₂ →
        ∃ (W₁ : FibreWindow I o p) (C₁ : Set (TangentBundle J M)), IsFlatRow W₁ C₁ x ∧
          ∀ D₁ c₁ L₁, Realises W₁ C₁ x D₁ c₁ L₁ →
            Realises W C x (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₁ := by
  obtain ⟨L₀, W₁, W₂, hr₀, h₀, hC₀, hW₁, hW₂⟩ := h.exists_halves hp
  have hflat₂ := h₀.sub hW₂
  rw [show Prod.map id upperLevel ⁻¹' rowLines x = rowLines x from rfl] at hflat₂
  have hrow₂ := hflat₂.isFlatRow hr₀ h.abs_lt h.strictMono
  refine ⟨W₂, _, hrow₂, fun D₂ c₂ L₂ hL₂ => ?_⟩
  obtain ⟨T₂, hT₂, hT₂w, hS₂, hout₂⟩ := hL₂.exists_isFlatOver hp hrow₂
  have hflat := h₀.glue hW₂ hS₂ hout₂
  have hflat₁ := hflat.sub hW₁
  rw [preimage_half_lowerLevel] at hflat₁
  have hrow₁ := hflat₁.isFlatRow (hL₂.isRegularShadow hrow₂ hp) h.abs_lt h.strictMono
  refine ⟨W₁, _, hrow₁, fun D₁ c₁ L₁ hL₁ => ?_⟩
  obtain ⟨T₁, hT₁, hT₁w, hS₁, hout₁⟩ := hL₁.exists_isFlatOver hp hrow₁
  have hfinal := hflat.glue hW₁ hS₁ hout₁
  rw [glue_halves'] at hfinal
  exact h.realises_stack hT₁ hT₁w hT₂ hT₂w hfinal (by
    rw [outsideBox_eq_of_sub hW₁ image_lowerLevel_subset hout₁,
      outsideBox_eq_of_sub hW₂ image_upperLevel_subset hout₂, hC₀])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] hp in
/-- An increasing chart of an interval that holds just the middle strands of a row takes
positions near zero to them. -/
theorem IsFlatRow.exists_middle_chart {k n l : ℕ} {x : Fin (k + n + l) → ℝ} (h : IsFlatRow W C x)
    {η : ℝ} (hη : 0 < η) :
    ∃ (f : ℝ → ℝ) (y : Fin n → ℝ), ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ j, |y j| < η) ∧
      StrictMono y ∧ (∀ j, f (y j) = x (Fin.castAdd l (Fin.natAdd k j))) ∧ ∀ t, |f t| < 1 ∧
        (∀ j, x (Fin.castAdd l (Fin.castAdd n j)) < f t) ∧ ∀ j, f t < x (Fin.natAdd (k + n) j) := by
  classical
  have hsm := h.strictMono
  set S₁ : Finset ℝ :=
    insert (-1) (Finset.univ.image fun j => x (Fin.castAdd l (Fin.castAdd n j)))
  set S₃ : Finset ℝ := insert 1 (Finset.univ.image fun j => x (Fin.natAdd (k + n) j))
  have hS₁ : S₁.Nonempty := Finset.insert_nonempty _ _
  have hS₃ : S₃.Nonempty := Finset.insert_nonempty _ _
  have hlt : S₁.max' hS₁ < S₃.min' hS₃ := by
    refine (Finset.max'_lt_iff S₁ hS₁).2 fun u hu => (Finset.lt_min'_iff S₃ hS₃).2 fun v hv => ?_
    rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hv with rfl | hv
    · norm_num
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hv
      exact (_root_.abs_lt.1 (h.abs_lt _)).1
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
      exact (_root_.abs_lt.1 (h.abs_lt _)).2
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hv
      exact hsm (Fin.lt_def.2 (by simp; omega))
  have h2 : ∀ j : Fin n,
      x (Fin.castAdd l (Fin.natAdd k j)) ∈ Ioo (S₁.max' hS₁) (S₃.min' hS₃) := fun j => by
    refine ⟨(Finset.max'_lt_iff S₁ hS₁).2 fun u hu => ?_,
      (Finset.lt_min'_iff S₃ hS₃).2 fun u hu => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact (_root_.abs_lt.1 (h.abs_lt _)).1
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
        exact hsm (Fin.lt_def.2 (by simp; omega))
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact (_root_.abs_lt.1 (h.abs_lt _)).2
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
        exact hsm (Fin.lt_def.2 (by simp; omega))
  obtain ⟨f, y, hf, hf', hfr, hy, hfy⟩ := exists_squeeze hlt hη _ h2
  refine ⟨f, y, hf, hf', hy, fun i j hij => ?_, hfy, fun t => ⟨?_, fun j => ?_, fun j => ?_⟩⟩
  · refine (strictMono_of_deriv_pos hf').lt_iff_lt.1 ?_
    rw [hfy, hfy]
    exact hsm (Fin.lt_def.2 (by simpa using hij))
  · exact _root_.abs_lt.2 ⟨(Finset.le_max' S₁ _ (Finset.mem_insert_self _ _)).trans_lt (hfr t).1,
      (hfr t).2.trans_le (Finset.min'_le S₃ _ (Finset.mem_insert_self _ _))⟩
  · exact (Finset.le_max' S₁ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).trans_lt (hfr t).1
  · exact (hfr t).2.trans_le (Finset.min'_le S₃ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- **Juxtaposition.** The middle strands of a row make a flat row of the window over an interval
that holds no other, and what is realised there stands beside straight strands. -/
theorem IsFlatRow.exists_beside {k n l : ℕ} {x : Fin (k + n + l) → ℝ} (h : IsFlatRow W C x)
    {f : ℝ → ℝ} {y : Fin n → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    (hy : ∀ j, |y j| < 1) (hy' : StrictMono y)
    (hfy : ∀ j, f (y j) = x (Fin.castAdd l (Fin.natAdd k j)))
    (hrange : ∀ t, |f t| < 1 ∧ (∀ j, x (Fin.castAdd l (Fin.castAdd n j)) < f t) ∧
      ∀ j, f t < x (Fin.natAdd (k + n) j)) :
    ∃ (W' : FibreWindow I o p) (C' : Set (TangentBundle J M)), IsFlatRow W' C' y ∧
      IsSubWindow W W' (Prod.map f id) ∧
      (∀ L S, IsFlatOver W' L S → outsideBox W' L = C' → IsFlatOver W L
        (rowLines x \ Prod.map f id '' square ∪ Prod.map f id '' (S ∩ square))) ∧
      ∀ D c L, Realises W' C' y D c L →
        Realises W C x (((PlanarMatching.id k).tensor D).tensor (PlanarMatching.id l)) c L := by
  set x₁ : Fin k → ℝ := fun j => x (Fin.castAdd l (Fin.castAdd n j))
  set x₂ : Fin n → ℝ := fun j => x (Fin.castAdd l (Fin.natAdd k j))
  set x₃ : Fin l → ℝ := fun j => x (Fin.natAdd (k + n) j)
  have hx : Fin.append (Fin.append x₁ x₂) x₃ = x := funext fun j =>
    Fin.addCases (fun j => Fin.addCases (fun j => by simp [x₁]) (fun j => by simp [x₂]) j)
      (fun j => by simp [x₃]) j
  obtain ⟨L₀, hr₀, h₀, hC₀⟩ := h.exists_isFlatOver hp
  obtain ⟨W', hW'⟩ := exists_isSubWindow W (f := f) (g := id) hf contDiff_id hf' fun t => by simp
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  have hcases : ∀ s, (∃ j, s = x j) → (∃ j, s = x₁ j) ∨ (∃ j, s = x₂ j) ∨ ∃ j, s = x₃ j := by
    rintro s ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j => exact .inl ⟨j, rfl⟩
      | right j => exact .inr (.inl ⟨j, rfl⟩)
    | right j => exact .inr (.inr ⟨j, rfl⟩)
  have hsub := h₀.sub hW'
  rw [show Prod.map f id ⁻¹' rowLines x = rowLines y by
    ext z
    constructor
    · intro hz
      rcases hcases (f z.1) hz with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd hj ((hrange z.1).2.1 j).ne'
      · exact ⟨j, hfm.injective (hj.trans (hfy j).symm)⟩
      · exact absurd hj ((hrange z.1).2.2 j).ne
    · rintro ⟨j, hj⟩
      exact ⟨Fin.castAdd l (Fin.natAdd k j), (congrArg f hj).trans (hfy j)⟩] at hsub
  have hrow := hsub.isFlatRow hr₀ hy hy'
  refine ⟨W', _, hrow, hW', fun L S hS hout => h₀.glue hW' hS hout, fun D c L hL => ?_⟩
  obtain ⟨T, hT, hTw, hS, hout⟩ := hL.exists_isFlatOver hp hrow
  have hfinal := h₀.glue hW' hS hout
  have hmid : IsPlanarTangle x₂ x₂ (-1) 1 (Prod.map f id '' T) D c :=
    hT.image (hf.continuous.prodMap continuous_id) (hfm.injective.prodMap injective_id)
      (fun j => Prod.ext (hfy j) rfl) (fun j => Prod.ext (hfy j) rfl) fun z hz => ⟨hz, id, id⟩
  have hinj : ∀ {m : ℕ} (e : Fin m → Fin (k + n + l)), Injective e → Injective fun j => x (e j) :=
    fun e he => h.strictMono.injective.comp he
  have h12 := (isPlanarTangle_segments (hinj (fun j => Fin.castAdd l (Fin.castAdd n j))
    ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)))
      (show (-1 : ℝ) < 1 by norm_num)).tensor hmid (disjoint_left.2 fun z hz hz' => by
        obtain ⟨-, j, hj⟩ := mem_segments.1 hz
        obtain ⟨v, -, rfl⟩ := hz'
        exact ((hrange v.1).2.1 j).ne' hj)
  have hall := h12.tensor (isPlanarTangle_segments (hinj (Fin.natAdd (k + n))
    (Fin.natAdd_injective _ _)) (show (-1 : ℝ) < 1 by norm_num)) (disjoint_left.2 fun z hz hz' => by
        obtain ⟨-, j, hj⟩ := mem_segments.1 hz'
        rcases hz with hz | ⟨v, -, rfl⟩
        · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
          exact (h.strictMono (show Fin.castAdd l (Fin.castAdd n i) < Fin.natAdd (k + n) j from
            Fin.lt_def.2 (by simp; omega))).ne (hi.symm.trans hj)
        · exact ((hrange v.1).2.2 j).ne hj)
  rw [hx, zero_add, add_zero] at hall
  refine hfinal.realises hall ?_ (fun z hz => ?_) ?_
  · rintro z ((hz | ⟨v, -, rfl⟩) | hz)
    · obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact hj ▸ h.abs_lt _
    · exact (hrange v.1).1
    · obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact hj ▸ h.abs_lt _
  · obtain ⟨hz0, hz1⟩ := hz
    constructor
    · rintro (⟨hzl, hn⟩ | ⟨v, ⟨hv, hvs⟩, rfl⟩)
      · rcases hcases z.1 hzl with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · exact .inl (.inl (mem_segments.2 ⟨abs_le.1 hz1.le, j, hj⟩))
        · exact absurd ⟨(y j, z.2), ⟨hy j, hz1⟩, Prod.ext ((hfy j).trans hj.symm) rfl⟩ hn
        · exact .inr (mem_segments.2 ⟨abs_le.1 hz1.le, j, hj⟩)
      · exact .inl (.inr ⟨v, hv.resolve_right fun ht => hvs.2.not_ge ht.1, rfl⟩)
    · rintro ((hzs | ⟨v, hv, rfl⟩) | hzs)
      · obtain ⟨-, j, hj⟩ := mem_segments.1 hzs
        exact .inl ⟨⟨_, hj⟩, fun ⟨v, _, e⟩ =>
          ((hrange v.1).2.1 j).ne' ((congrArg Prod.fst e).trans hj)⟩
      · exact .inr ⟨v, ⟨.inl hv, hTw v hv, hz1⟩, rfl⟩
      · obtain ⟨-, j, hj⟩ := mem_segments.1 hzs
        exact .inl ⟨⟨_, hj⟩, fun ⟨v, _, e⟩ =>
          ((hrange v.1).2.2 j).ne ((congrArg Prod.fst e).trans hj)⟩
  · rw [outsideBox_eq_of_sub hW' ?_ hout, hC₀]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hrange v.1).1, hv.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A cap over a cup at two neighbours is realised by a link that runs straight at two strands
fewer on some level of the box. -/
theorem IsFlatRow.exists_realises_capCup_narrow (h : IsFlatRow W C x) (i : Fin (N - 1)) :
    ∃ (c : ℕ) (L : FramedLink J M) (S : Set (ℝ × ℝ)) (l w : ℝ) (m : ℕ) (y : Fin m → ℝ),
      m + 2 = N ∧ Injective y ∧ (∀ j, |y j| < 1) ∧ 0 < w ∧ |l| + w < 1 ∧
        Realises W C x (PlanarMatching.capCup i) c L ∧ IsFlatOver W L S ∧
        ∀ z : ℝ × ℝ, |z.2 - l| < w → (z ∈ S ↔ ∃ j, z.1 = y j) := by
  obtain ⟨k, hk⟩ := i
  obtain ⟨n, rfl⟩ : ∃ n, N = k + 2 + n := ⟨N - (k + 2), by omega⟩
  obtain ⟨f₀, u, hf₀, hf₀', -, hu, hfu, hrange⟩ := h.exists_middle_chart one_pos
  set α := 32 * (u 1 - u 0)
  have hα : 0 < α := by linarith [hu (show (0 : Fin 2) < 1 by decide)]
  set f : ℝ → ℝ := fun t => f₀ (α * t + u 1)
  have hfd : ∀ t, HasDerivAt f (deriv f₀ (α * t + u 1) * α) t := fun t => by
    have := ((hf₀.differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).const_mul α).add_const (u 1))
    simp only [mul_one, id] at this
    exact this
  set y₀ : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0
  have hy₀ : ∀ j, |y₀ j| < 1 := fun j => by fin_cases j <;> norm_num [y₀, Fin.snoc]
  have hfy : ∀ j, f (y₀ j) = x (Fin.castAdd n (Fin.natAdd k j)) := by
    intro j
    rw [← hfu]
    fin_cases j
    · show f₀ (α * -(1 / 32) + u 1) = f₀ (u 0)
      congr 1; simp only [α]; ring
    · show f₀ (α * 0 + u 1) = f₀ (u 1)
      congr 1; ring
  obtain ⟨W', C', hrow, -, hglue, hbeside⟩ := h.exists_beside hp (f := f) (hf₀.comp (by fun_prop))
    (fun t => by rw [(hfd t).deriv]; exact mul_pos (hf₀' _) hα) hy₀
    (Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j; norm_num [y₀, Fin.snoc])
    hfy fun t => hrange _
  obtain ⟨c, T, l, w, L', hw, hlw, hT, hT1, hTl, hL'⟩ := hrow.exists_realises_turn
  have hR : Realises W' C' y₀ (PlanarMatching.capCup 0) c L' := ⟨T, hT, hT1, hL'⟩
  obtain ⟨-, -, -, -, hout⟩ := hR.exists_isFlatOver hp hrow
  have hreal := hbeside _ c L' hR
  rw [PlanarMatching.id_tensor_capCup, PlanarMatching.capCup_tensor_id] at hreal
  set y : Fin (k + n) → ℝ := Fin.append (fun j => x (Fin.castAdd n (Fin.castAdd 2 j)))
    (fun j => x (Fin.natAdd (k + 2) j))
  have hy : ∀ j, ∃ i, x i = y j ∧ ∀ j', Fin.castAdd n (Fin.natAdd k j') ≠ i := fun j => by
    induction j using Fin.addCases with
    | left j =>
      exact ⟨Fin.castAdd n (Fin.castAdd 2 j), by simp [y],
        fun j' e => absurd (congrArg Fin.val e) (by simp; omega)⟩
    | right j =>
      exact ⟨Fin.natAdd (k + 2) j, by simp [y],
        fun j' e => absurd (congrArg Fin.val e) (by simp; omega)⟩
  have hyi : Injective y := fun a b e => by
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [y, Fin.append_left, Fin.append_right] at e <;>
      have e' := congrArg Fin.val (h.strictMono.injective e) <;>
      refine Fin.ext ?_ <;> simp at e' ⊢ <;> omega
  refine ⟨c, L', _, l, w, k + n, y, by omega, hyi, fun j => ?_, hw, hlw, hreal,
    hglue L' _ ⟨hR.differential_support hrow hp, Realises.over_eq hT hT1 hL' hrow⟩ hout,
    fun z hz => ?_⟩
  · obtain ⟨i, hi, -⟩ := hy j
    exact hi ▸ h.abs_lt i
  have hz1 : |z.2| < 1 := by
    obtain ⟨h1, h2⟩ := _root_.abs_lt.1 hz
    rw [_root_.abs_lt]
    constructor <;> linarith [le_abs_self l, neg_abs_le l]
  constructor
  · rintro (⟨⟨i, hi⟩, hn⟩ | ⟨v, ⟨hv, hvs⟩, rfl⟩)
    · induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left j => exact ⟨Fin.castAdd n j, by simpa [y] using hi⟩
        | right j =>
          exact absurd ⟨(y₀ j, z.2), ⟨hy₀ j, hz1⟩, Prod.ext ((hfy j).trans hi.symm) rfl⟩ hn
      | right j => exact ⟨Fin.natAdd k j, by simpa [y] using hi⟩
    · rcases hv with hv | hv
      · exact absurd (hTl v hv) (not_le.2 hz)
      · exact absurd hv.1 (not_le.2 hvs.2)
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi, hne⟩ := hy j
    refine .inl ⟨⟨i, hj.trans hi.symm⟩, ?_⟩
    rintro ⟨v, -, e⟩
    have e1 : f v.1 = x i := (congrArg Prod.fst e).trans (hj.trans hi.symm)
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => exact ((hrange _).2.1 i).ne' e1
      | right i => exact hne i rfl
    | right i => exact ((hrange _).2.2 i).ne e1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A cap over a cup at two neighbours is realised. -/
theorem IsFlatRow.exists_realises_capCup (h : IsFlatRow W C x) (i : Fin (N - 1)) :
    ∃ c L, Realises W C x (PlanarMatching.capCup i) c L :=
  let ⟨c, L, _, _, _, _, _, _, _, _, _, _, hR, _⟩ := h.exists_realises_capCup_narrow hp i
  ⟨c, L, hR⟩

open TL in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- **Every planar matching is realised at a flat row.** -/
theorem IsFlatRow.exists_realises (h : IsFlatRow W C x) (D : PlanarMatching N N) :
    ∃ c L, Realises W C x D c L := by
  suffices H : ∀ z ∈ Submonoid.closure (range (e (1 : ℤ) (n := N))), ∃ D : PlanarMatching N N,
      z = diagram (1 : ℤ) D ∧ ∀ W C, IsFlatRow (I := I) (o := o) W C x →
        ∃ c L, Realises W C x D c L by
    obtain ⟨D', hD', hreal⟩ := H _ (diagram_mem_closure_range_e (1 : ℤ) D)
    obtain rfl : D = D' := (basis (1 : ℤ) N N).injective (by simpa using hD')
    exact hreal W C h
  intro z hz
  induction hz using Submonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨_, rfl, fun W C h => h.exists_realises_capCup hp i⟩
  | one =>
    refine ⟨_, (diagram_id (1 : ℤ) N).symm, fun W C h => ?_⟩
    obtain ⟨L, -, hL⟩ := h.exists_realises_id
    exact ⟨_, L, hL⟩
  | mul a b _ _ ha hb =>
    obtain ⟨Da, rfl, hDa⟩ := ha
    obtain ⟨Db, rfl, hDb⟩ := hb
    refine ⟨Db.comp Da, by rw [diagram_mul, one_pow, one_smul], fun W C h => ?_⟩
    obtain ⟨W₁, C₁, hrow₁, H⟩ := h.exists_stack_above hp
    obtain ⟨c₁, L₁, hL₁⟩ := hDb W₁ C₁ hrow₁
    obtain ⟨W₂, C₂, hrow₂, H₂⟩ := H Db c₁ L₁ hL₁
    obtain ⟨c₂, L₂, hL₂⟩ := hDa W₂ C₂ hrow₂
    exact ⟨_, L₂, H₂ Da c₂ L₂ hL₂⟩

end Canon.Skein.BoxAlgebra
