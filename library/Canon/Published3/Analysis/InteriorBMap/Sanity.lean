/-
Tests for interior b-maps.
-/
import Canon.Published3.Analysis.InteriorBMap
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for interior b-maps

* In a half space one coordinate defines the boundary, and a b-map has one exponent.
* A smooth map of half spaces that sends boundary to boundary and interior to interior, with
  positive normal derivative along the boundary, is a b-map of exponent one; so are the identity and
  every diffeomorphism of half spaces.
* The map `(x, y) ↦ (x, y²)` has the exponent two, and a boundary point determines the exponent.
* The product `(x, y) ↦ x y` and the blow-down map `(r, s) ↦ (r, r s)` of the corner are b-maps on
  the quadrant; the sum `(x, y) ↦ x + y` is none.
* The map `(x, y) ↦ (x, exp (-1 / y))` is smooth and respects boundary and interior, but it is no
  b-map of any exponent; neither is the projection `(x, y) ↦ (x, 0)` to the boundary.
* Under composition the matrices of exponents multiply; a boundary hypersurface of the target has
  the hypersurfaces with positive exponents as its preimage.
-/

noncomputable section

namespace Published3.InteriorBMapSanity

open Set Filter
open scoped ContDiff Topology

variable {ι κ l : Type*} [Fintype ι] [Fintype κ] [Fintype l] {B : Finset ι} {B' : Finset κ}
  {B'' : Finset l} {m n : ℕ}

/-! ### Boundary, interior and composition -/

/-- **Boundary and interior**: the points that go to the boundary hypersurface `j` are those of the
boundary hypersurfaces with a positive exponent. -/
theorem apply_eq_zero_iff {e : ι → κ → ℕ} {S : Set (ι → ℝ)} {F : (ι → ℝ) → κ → ℝ}
    (h : IsInteriorBMap B B' e S F) {z : ι → ℝ} (hz : z ∈ S) {j : κ} (hj : j ∈ B') :
    F z j = 0 ↔ ∃ i ∈ B, e i j ≠ 0 ∧ z i = 0 := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨a, -, ha⟩ := h j hj
  rw [(ha z hz).2, mul_eq_zero, or_iff_right (ha z hz).1.ne', Finset.prod_eq_zero_iff]
  exact exists_congr fun i => and_congr_right fun _ => pow_eq_zero_iff'.trans and_comm

/-- A b-map takes values in the quadrant. -/
theorem apply_nonneg {e : ι → κ → ℕ} {S : Set (ι → ℝ)} {F : (ι → ℝ) → κ → ℝ}
    (h : IsInteriorBMap B B' e S F) {z : ι → ℝ} (hz : z ∈ S) {j : κ} (hj : j ∈ B') :
    0 ≤ F z j := by
  obtain ⟨⟨U, -, rfl⟩, -, h⟩ := h
  obtain ⟨a, -, ha⟩ := h j hj
  rw [(ha z hz).2]
  exact mul_nonneg (ha z hz).1.le (Finset.prod_nonneg fun i hi => pow_nonneg (hz.2 i hi) _)

/-- The maps into the interior are the b-maps of exponents zero. -/
theorem isInteriorBMap_zero_iff {F : (ι → ℝ) → κ → ℝ} :
    IsInteriorBMap B B' 0 {z | ∀ i ∈ B, 0 ≤ z i} F ↔
      ContDiffOn ℝ ∞ F {z | ∀ i ∈ B, 0 ≤ z i} ∧
        ∀ z : ι → ℝ, (∀ i ∈ B, 0 ≤ z i) → ∀ j ∈ B', 0 < F z j := by
  constructor
  · rintro ⟨-, hF, h⟩
    refine ⟨hF, fun z hz j hj => ?_⟩
    obtain ⟨a, -, ha⟩ := h j hj
    simpa [(ha z hz).2] using (ha z hz).1
  · rintro ⟨hF, h0⟩
    exact ⟨⟨univ, isOpen_univ, (univ_inter _).symm⟩, hF, fun j hj => ⟨fun z => F z j,
      contDiffOn_pi.1 hF _, fun z hz => ⟨h0 z hz j hj, by simp⟩⟩⟩

/-- **Composition**: the matrices of exponents of b-maps multiply. -/
theorem isInteriorBMap_comp {e : ι → κ → ℕ} {e' : κ → l → ℕ} {S : Set (ι → ℝ)} {T : Set (κ → ℝ)}
    {F : (ι → ℝ) → κ → ℝ} {G : (κ → ℝ) → l → ℝ} (hG : IsInteriorBMap B' B'' e' T G)
    (hF : IsInteriorBMap B B' e S F) (h : MapsTo F S T) :
    IsInteriorBMap B B'' (fun i k => ∑ j ∈ B', e i j * e' j k) S (G ∘ F) := by
  obtain ⟨hS, hF, h1⟩ := hF
  obtain ⟨-, hG, h2⟩ := hG
  refine ⟨hS, hG.comp hF h, fun k hk => ?_⟩
  choose! a ha ha' using h1
  obtain ⟨b, hb, hb'⟩ := h2 k hk
  refine ⟨fun z => b (F z) * ∏ j ∈ B', a j z ^ e' j k,
    (hb.comp hF h).mul (contDiffOn_prod fun j hj => (ha j hj).pow _), fun z hz =>
      ⟨mul_pos (hb' _ (h hz)).1 (Finset.prod_pos fun j hj => pow_pos (ha' j hj z hz).1 _), ?_⟩⟩
  rw [Function.comp_apply, (hb' _ (h hz)).2, mul_assoc]
  congr 1
  simp only [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [(ha' j hj z hz).2, mul_pow, Finset.prod_pow]

/-! ### Half spaces -/

/-- **Half spaces**: if one coordinate defines the boundary on each side, then a b-map pulls it back
to a positive smooth multiple of one power. -/
theorem isInteriorBMap_singleton_iff {i : ι} {j : κ} {e : ι → κ → ℕ} {S : Set (ι → ℝ)}
    {F : (ι → ℝ) → κ → ℝ} : IsInteriorBMap {i} {j} e S F ↔
      (∃ U : Set (ι → ℝ), IsOpen U ∧ S = U ∩ {z | 0 ≤ z i}) ∧ ContDiffOn ℝ ∞ F S ∧
        ∃ a : (ι → ℝ) → ℝ, ContDiffOn ℝ ∞ a S ∧ ∀ z ∈ S, 0 < a z ∧ F z j = a z * z i ^ e i j := by
  simp [IsInteriorBMap]

/-- The half space `y ≥ 0` for the last coordinate `y`. -/
def halfSpace (m : ℕ) : Set (Fin (m + 1) → ℝ) := {z | 0 ≤ z (Fin.last m)}

/-- It is open in itself. -/
theorem halfSpace_eq (m : ℕ) : ∃ U : Set (Fin (m + 1) → ℝ),
    IsOpen U ∧ halfSpace m = U ∩ {z | 0 ≤ z (Fin.last m)} :=
  ⟨univ, isOpen_univ, (univ_inter _).symm⟩

/-- The interior b-maps of the exponent `e` between half spaces. -/
abbrev IsHalfSpaceBMap (e : ℕ) (S : Set (Fin (m + 1) → ℝ))
    (F : (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ) : Prop :=
  IsInteriorBMap {Fin.last m} {Fin.last n} (fun _ _ => e) S F

/-- **Smooth maps with positive normal derivative**: a smooth map that sends boundary to boundary
and interior to interior, and whose normal derivative along the boundary is positive, is a b-map of
exponent one. -/
theorem isInteriorBMap_one {F : (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ z : Fin (m + 1) → ℝ, z (Fin.last m) = 0 → F z (Fin.last n) = 0)
    (h1 : ∀ z : Fin (m + 1) → ℝ, 0 < z (Fin.last m) → 0 < F z (Fin.last n))
    (hd : ∀ z : Fin (m + 1) → ℝ, z (Fin.last m) = 0 →
      0 < fderiv ℝ F z (Pi.single (Fin.last m) 1) (Fin.last n)) :
    IsHalfSpaceBMap 1 (halfSpace m) F := by
  set f : (Fin (m + 1) → ℝ) → ℝ := fun z => F z (Fin.last n) with hf
  have hfc : ContDiff ℝ ∞ f := contDiff_pi.1 hF _
  -- the segment from the foot of the perpendicular to the point
  set c : (Fin (m + 1) → ℝ) → ℝ → Fin (m + 1) → ℝ :=
    fun z s => Function.update z (Fin.last m) (s * z (Fin.last m)) with hc
  have hcs : ContDiff ℝ ∞ (Function.uncurry c) := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = Fin.last m
    · subst hi
      simpa [hc, Function.uncurry_def, Function.comp_def] using
        contDiff_snd.mul ((contDiff_apply ℝ ℝ (Fin.last m)).comp contDiff_fst)
    · simpa [hc, Function.uncurry_def, hi, Function.comp_def] using
        (contDiff_apply ℝ ℝ i).comp contDiff_fst
  set D : (Fin (m + 1) → ℝ) → ℝ := fun z => fderiv ℝ f z (Pi.single (Fin.last m) 1) with hD
  have hDc : ContDiff ℝ ∞ D := (hfc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hint : ∀ z, f z - f (Function.update z (Fin.last m) 0) =
      (∫ s in (0 : ℝ)..1, D (c z s)) * z (Fin.last m) := by
    intro z
    have hderiv : ∀ s : ℝ, HasDerivAt (fun s => f (c z s)) (D (c z s) * z (Fin.last m)) s := by
      intro s
      have h2 : HasDerivAt (c z)
        (z (Fin.last m) • (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℝ)) s := by
        have := (hasDerivAt_update z (Fin.last m) (s * z (Fin.last m))).scomp s
          ((hasDerivAt_id s).mul_const (z (Fin.last m)))
        simpa [Function.comp_def, hc] using this
      refine ((hfc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2).congr_deriv ?_
      simp [hD, mul_comm]
    have hcont : Continuous fun s => D (c z s) * z (Fin.last m) :=
      (hDc.continuous.comp (hcs.continuous.comp (Continuous.prodMk_right z))).mul continuous_const
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_mul_const] at this
    rw [this]
    simp [hc]
  refine isInteriorBMap_singleton_iff.2 ⟨halfSpace_eq m, hF.contDiffOn,
    fun z => ∫ s in (0 : ℝ)..1, D (c z s),
    (contDiff_intervalIntegral_of_contDiff (ψ := fun z s => D (c z s))
      (hDc.comp hcs)).contDiffOn, fun z hz => ?_⟩
  have key : F z (Fin.last n) = (∫ s in (0 : ℝ)..1, D (c z s)) * z (Fin.last m) ^ 1 := by
    have := hint z
    rw [show f (Function.update z (Fin.last m) 0) = 0 from h0 _ (by simp), sub_zero] at this
    rw [pow_one]
    exact this
  refine ⟨?_, key⟩
  rcases (show 0 ≤ z (Fin.last m) from hz).eq_or_lt with hz0 | hz0
  · have hcz : ∀ s, c z s = z := fun s => by
      rw [hc]
      simp only [← hz0, mul_zero]
      rw [hz0, Function.update_eq_self]
    have hDz : D z = fderiv ℝ F z (Pi.single (Fin.last m) 1) (Fin.last n) := by
      have := (hasFDerivAt_pi'.1 (hF.differentiable (by simp) z).hasFDerivAt (Fin.last n)).fderiv
      rw [hD]
      simp only [hf]
      rw [this]
      rfl
    simpa [hcz, hDz] using hd z hz0.symm
  · have := h1 z hz0
    rw [key, pow_one] at this
    exact pos_of_mul_pos_left this hz0.le

/-- The map `(x, y) ↦ (x, y²)`. -/
def square (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 0, z 1 ^ 2]

/-- It has the exponent two. -/
theorem isInteriorBMap_square : IsHalfSpaceBMap 2 (halfSpace 1) square := by
  refine isInteriorBMap_singleton_iff.2 ⟨halfSpace_eq 1,
    ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_), fun _ => 1, contDiffOn_const,
    fun z _ => ⟨one_pos, (one_mul _).symm⟩⟩
  fin_cases i
  · exact contDiff_apply ℝ ℝ (0 : Fin 2)
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2

/-- **A boundary point determines the exponents** of the boundary hypersurface on which it lies. -/
theorem exponent_unique {e e' : ι → κ → ℕ} {S : Set (ι → ℝ)} {F : (ι → ℝ) → κ → ℝ}
    (h : IsInteriorBMap B B' e S F) (h' : IsInteriorBMap B B' e' S F) {z₀ : ι → ℝ} (hz₀ : z₀ ∈ S)
    {i : ι} (hi : i ∈ B) (h0 : z₀ i = 0) {j : κ} (hj : j ∈ B') : e i j = e' i j := by
  classical
  wlog hlt : e i j < e' i j generalizing e e'
  · rcases (not_lt.1 hlt).eq_or_lt with h1 | h1
    · exact h1.symm
    · exact (this h' h h1).symm
  obtain ⟨⟨U, hU, rfl⟩, -, h⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  obtain ⟨a, ha, h⟩ := h j hj
  obtain ⟨b, hb, h'⟩ := h' j hj
  -- a point of the same hypersurface and of no other one
  obtain ⟨z₁, hz₁, h1, hpos⟩ : ∃ z₁ ∈ U, z₁ i = 0 ∧ ∀ k ∈ B, k ≠ i → 0 < z₁ k := by
    have hd : Tendsto (fun s : ℝ => z₀ + s • Function.update (1 : ι → ℝ) i 0) (𝓝[>] 0) (𝓝 z₀) :=
      (Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hsU, hs⟩ := ((hd.eventually_mem (hU.mem_nhds hz₀.1)).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0)).exists
    refine ⟨_, hsU, by simp [h0], fun k hk hki => ?_⟩
    simpa [hki] using add_pos_of_nonneg_of_pos (hz₀.2 k hk) hs
  -- the path straight down to this point
  set c : ℝ → ι → ℝ := fun s => Function.update z₁ i s with hc
  have hcc : Continuous c := continuous_const.update _ continuous_id
  have hc0 : c 0 = z₁ := by rw [hc, ← h1]; exact Function.update_eq_self _ _
  have hnonneg : ∀ s, 0 ≤ s → ∀ k ∈ B, 0 ≤ c s k := fun s hs k hk => by
    by_cases hki : k = i
    · subst hki; simpa [hc] using hs
    · simpa [hc, hki] using (hpos k hk hki).le
  have hz₁S : z₁ ∈ U ∩ {z | ∀ i ∈ B, 0 ≤ z i} := ⟨hz₁, hc0 ▸ hnonneg 0 le_rfl⟩
  have hpath : Tendsto c (𝓝[>] 0) (𝓝[U ∩ {z | ∀ i ∈ B, 0 ≤ z i}] z₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hcc.tendsto' 0 z₁ hc0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (hcc.continuousAt.preimage_mem_nhds (hc0 ▸ hU.mem_nhds hz₁))] with s (hs : 0 < s) hsU
    exact ⟨hsU, hnonneg s hs.le⟩
  have hprod : ∀ (f : ι → ℕ) (s : ℝ),
      ∏ k ∈ B, c s k ^ f k = s ^ f i * ∏ k ∈ B.erase i, z₁ k ^ f k := fun f s => by
    rw [← Finset.mul_prod_erase B _ hi]
    congr 1
    · simp [hc]
    · exact Finset.prod_congr rfl fun k hk => by simp [hc, Finset.ne_of_mem_erase hk]
  have hposp : ∀ f : ι → ℕ, 0 < ∏ k ∈ B.erase i, z₁ k ^ f k := fun f =>
    Finset.prod_pos fun k hk =>
      pow_pos (hpos k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)) _
  have hlim : Tendsto (fun s => b (c s) * (∏ k ∈ B.erase i, z₁ k ^ e' k j) * s ^ (e' i j - e i j))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ (e' i j - e i j)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow _).tendsto' 0 0 (zero_pow (by omega))).mono_left nhdsWithin_le_nhds
    simpa using (((hb.continuousOn z₁ hz₁S).tendsto.comp hpath).mul_const _).mul h1
  refine absurd (tendsto_nhds_unique ?_ hlim)
    (mul_pos (h z₁ hz₁S).1 (hposp fun k => e k j)).ne'
  refine (((ha.continuousOn z₁ hz₁S).tendsto.comp hpath).mul_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpath self_mem_nhdsWithin] with s (hs : 0 < s) hsS
  have h2 := (h _ hsS).2.symm.trans (h' _ hsS).2
  rw [hprod fun k => e k j, hprod fun k => e' k j,
    show s ^ e' i j = s ^ (e' i j - e i j) * s ^ e i j by rw [← pow_add]; congr 1; omega] at h2
  refine mul_right_cancel₀ (pow_ne_zero (e i j) hs.ne') ?_
  rw [Function.comp_apply]
  linear_combination h2

/-- The map `(x, y) ↦ (x, y²)` does not have the exponent one. -/
theorem not_isInteriorBMap_square : ¬ IsHalfSpaceBMap 1 (halfSpace 1) square := fun h =>
  absurd (exponent_unique h isInteriorBMap_square (z₀ := 0) (le_refl (0 : ℝ))
    (Finset.mem_singleton_self _) rfl (Finset.mem_singleton_self _)) (by norm_num)

/-! ### Corners -/

/-- The quadrant of two nonnegative coordinates. -/
def quadrant : Set (Fin 2 → ℝ) := {z | ∀ i ∈ Finset.univ, 0 ≤ z i}

/-- It is open in itself. -/
theorem quadrant_eq : ∃ U : Set (Fin 2 → ℝ),
    IsOpen U ∧ quadrant = U ∩ {z | ∀ i ∈ Finset.univ, 0 ≤ z i} :=
  ⟨univ, isOpen_univ, (univ_inter _).symm⟩

/-- **Identity**: its exponents are one for a hypersurface and itself, and zero otherwise. -/
theorem isInteriorBMap_id [DecidableEq ι] :
    IsInteriorBMap B B (fun i j => if i = j then 1 else 0) {z : ι → ℝ | ∀ i ∈ B, 0 ≤ z i} id := by
  refine ⟨⟨univ, isOpen_univ, (univ_inter _).symm⟩, contDiffOn_id, fun j hj =>
    ⟨fun _ => 1, contDiffOn_const, fun z _ => ⟨one_pos, ?_⟩⟩⟩
  rw [one_mul, Finset.prod_eq_single j (fun i _ hi => by simp [hi]) fun h => (h hj).elim]
  simp

/-- **Blow-down**: the map `(r, s) ↦ (r, r s)` from a chart of the blow-up of the corner has the
exponents one, but for the hypersurface `s = 0` and the first coordinate. -/
theorem isInteriorBMap_blowDown :
    IsInteriorBMap .univ .univ (fun i j => !![1, 1; 0, 1] i j) quadrant
      fun z : Fin 2 → ℝ => ![z 0, z 0 * z 1] := by
  refine ⟨quadrant_eq, ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_), fun j _ =>
    ⟨fun _ => 1, contDiffOn_const, fun z _ => ⟨one_pos, ?_⟩⟩⟩
  · fin_cases i
    · exact contDiff_apply ℝ ℝ (0 : Fin 2)
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_apply ℝ ℝ (1 : Fin 2))
  · fin_cases j <;> simp [Fin.prod_univ_two]

/-- **Product**: the map `(x, y) ↦ x y` has the exponents one. -/
theorem isInteriorBMap_mul : IsInteriorBMap .univ .univ 1 quadrant
    fun (z : Fin 2 → ℝ) (_ : Fin 1) => z 0 * z 1 := by
  refine ⟨quadrant_eq, ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_), fun j _ =>
    ⟨fun _ => 1, contDiffOn_const, fun z _ => ⟨one_pos, ?_⟩⟩⟩
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_apply ℝ ℝ (1 : Fin 2))
  · simp [Fin.prod_univ_two]

/-- **Sum**: the map `(x, y) ↦ x + y` vanishes at the corner alone, so it is no b-map. -/
theorem not_isInteriorBMap_add (e : Fin 2 → Fin 1 → ℕ) : ¬ IsInteriorBMap .univ .univ e quadrant
    fun (z : Fin 2 → ℝ) (_ : Fin 1) => z 0 + z 1 := by
  intro h
  have h0 : (0 : Fin 2 → ℝ) ∈ quadrant := fun _ _ => le_rfl
  obtain ⟨i, -, hi, -⟩ := (apply_eq_zero_iff h h0 (Finset.mem_univ 0)).1 (by simp)
  have h1 : (fun j => if j = i then 0 else 1 : Fin 2 → ℝ) ∈ quadrant := fun j _ => by
    dsimp only; split_ifs <;> norm_num
  have h2 := (apply_eq_zero_iff h h1 (Finset.mem_univ 0)).2 ⟨i, Finset.mem_univ i, hi, if_pos rfl⟩
  fin_cases i <;> simp at h2

/-! ### Smooth maps that are no b-maps -/

/-- The map `(x, y) ↦ (x, exp (-1 / y))`. -/
def flat (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 0, expNegInvGlue (z 1)]

/-- It is smooth, sends boundary to boundary and interior to interior. -/
theorem flat_smooth : ContDiff ℝ ∞ flat ∧ (∀ z : Fin 2 → ℝ, z 1 = 0 → flat z 1 = 0) ∧
    ∀ z : Fin 2 → ℝ, 0 < z 1 → 0 < flat z 1 := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun z hz => ?_, fun z hz => expNegInvGlue.pos_of_pos hz⟩
  · fin_cases i
    · exact contDiff_apply ℝ ℝ (0 : Fin 2)
    · exact expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
  · simp [flat, hz]

/-- **It is no b-map, of any exponent.** -/
theorem not_isInteriorBMap_flat (e : ℕ) : ¬ IsHalfSpaceBMap e (halfSpace 1) flat := by
  intro h
  obtain ⟨-, -, a, hac, ha⟩ := isInteriorBMap_singleton_iff.1 h
  have h0 : (0 : Fin 2 → ℝ) ∈ halfSpace 1 := le_refl (0 : ℝ)
  have hpath : Tendsto (fun s : ℝ => (Pi.single 1 s : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝[halfSpace 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_single (A := fun _ : Fin 2 => ℝ) 1).tendsto' 0 0
      (Pi.single_zero 1)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact show 0 ≤ (Pi.single 1 s : Fin 2 → ℝ) 1 by simpa using hs.le
  have hlim := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ e)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine (ha 0 h0).1.ne' (tendsto_nhds_unique
    (((hac.continuousOn 0 h0).tendsto.comp hpath).congr' ?_)
    hlim)
  filter_upwards [self_mem_nhdsWithin, hpath self_mem_nhdsWithin] with s (hs : 0 < s) hsS
  have h1 : expNegInvGlue s = a (Pi.single 1 s) * s ^ e := by
    simpa [flat] using (ha _ hsS).2
  rw [Function.comp_apply, h1]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
  field_simp

/-- The projection to the boundary, a b-map in the wider sense, is not an interior one. -/
theorem not_isInteriorBMap_projection (e : ℕ) :
    ¬ IsHalfSpaceBMap e (halfSpace 1) fun z : Fin 2 → ℝ => ![z 0, 0] := by
  intro h
  obtain ⟨-, -, a, -, ha⟩ := isInteriorBMap_singleton_iff.1 h
  obtain ⟨h1, h2⟩ := ha ![0, 1] (show (0 : ℝ) ≤ 1 from zero_le_one)
  exact h1.ne' (by simpa using h2.symm)

end Published3.InteriorBMapSanity

end
