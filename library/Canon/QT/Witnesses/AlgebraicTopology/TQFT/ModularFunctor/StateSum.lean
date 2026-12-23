import Canon.AlgebraicTopology.TQFT.ModularFunctor.StateSum
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.CWComplex.Classical.Finite


open Set Topology Metric StateSum

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.StateSum

def sphereSet : Set (Fin 5 → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧ ∃ j, x j = 0}

abbrev S3 : Type := sphereSet

def mx (z : Fin 5 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty z

theorem le_mx (z : Fin 5 → ℝ) (j : Fin 5) : z j ≤ mx z :=
  Finset.le_sup' z (Finset.mem_univ j)

theorem mx_le {z : Fin 5 → ℝ} {c : ℝ} (h : ∀ j, z j ≤ c) : mx z ≤ c :=
  Finset.sup'_le _ _ fun j _ => h j

theorem exists_eq_mx (z : Fin 5 → ℝ) : ∃ j, z j = mx z := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  exact ⟨j, hj.symm⟩

theorem lt_mx_iff {z : Fin 5 → ℝ} {a : ℝ} : a < mx z ↔ ∃ j, a < z j := by
  simp [mx, Finset.lt_sup'_iff]

theorem continuous_mx : Continuous mx := by
  have : mx = fun z => Finset.univ.sup' Finset.univ_nonempty fun j => z j := rfl
  rw [this]
  exact Continuous.finset_sup'_apply _ fun j _ => continuous_apply j

def psi (z : Fin 5 → ℝ) : Fin 5 → ℝ := fun j => (mx z - z j) / ∑ i, (mx z - z i)

theorem sum_sub_mx_pos {z : Fin 5 → ℝ} (hs : ∑ j, z j = 1) (h0 : ∃ j, z j = 0) :
    0 < ∑ i, (mx z - z i) := by
  rw [Finset.sum_sub_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_contra hle
  obtain ⟨k, hk⟩ := h0
  have hm : mx z ≤ 1 / 5 := by push_cast at hle; linarith [not_lt.1 hle]
  have : ∑ j, z j < ∑ _j : Fin 5, (1 / 5 : ℝ) := by
    apply Finset.sum_lt_sum (fun j _ => (le_mx z j).trans hm)
    exact ⟨k, Finset.mem_univ _, by rw [hk]; norm_num⟩
  simp [hs] at this

theorem psi_mem {z : Fin 5 → ℝ} (hs : ∑ j, z j = 1) (h0 : ∃ j, z j = 0) : psi z ∈ sphereSet := by
  have hD := sum_sub_mx_pos hs h0
  refine ⟨fun j => div_nonneg (sub_nonneg.2 (le_mx z j)) hD.le, ?_, ?_⟩
  · simp only [psi, ← Finset.sum_div]; exact div_self hD.ne'
  · obtain ⟨j, hj⟩ := exists_eq_mx z
    exact ⟨j, by simp [psi, hj]⟩

theorem mx_psi {z : Fin 5 → ℝ} (hz : z ∈ sphereSet) :
    mx (psi z) = mx z / ∑ i, (mx z - z i) := by
  obtain ⟨hn, hs, k, hk⟩ := hz
  have hD := sum_sub_mx_pos hs ⟨k, hk⟩
  refine le_antisymm (mx_le fun j => ?_) ?_
  · exact div_le_div_of_nonneg_right (by linarith [hn j]) hD.le
  · have := le_mx (psi z) k; simpa [psi, hk] using this

theorem psi_psi {z : Fin 5 → ℝ} (hz : z ∈ sphereSet) : psi (psi z) = z := by
  have hD := sum_sub_mx_pos hz.2.1 hz.2.2
  have hm := mx_psi hz
  funext j
  have hsum : ∑ i, (mx (psi z) - psi z i) = 1 / ∑ i, (mx z - z i) := by
    rw [hm]; simp only [psi, div_sub_div_same, ← Finset.sum_div]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hz.2.1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [psi] at hsum ⊢
  rw [hsum, hm]
  field_simp
  ring

theorem psi_pos_iff {z : Fin 5 → ℝ} (hz : z ∈ sphereSet) (j : Fin 5) :
    0 < psi z j ↔ z j < mx z := by
  have hD := sum_sub_mx_pos hz.2.1 hz.2.2
  simp only [psi]; rw [div_pos_iff_of_pos_right hD, sub_pos]

def cellSet (x : Fin 5 → ℝ) : Finset (Fin 5) := Finset.univ.filter fun j => x j < mx x

theorem lt_mx_of_eq_zero {z : Fin 5 → ℝ} (hz : z ∈ sphereSet) {k : Fin 5} (hk : z k = 0) :
    z k < mx z := by
  by_contra h
  have hm : mx z ≤ 0 := by linarith [not_lt.1 h]
  have : ∑ j, z j ≤ ∑ _j : Fin 5, (0 : ℝ) :=
    Finset.sum_le_sum fun j _ => (le_mx z j).trans hm
  simp [hz.2.1] at this; linarith

theorem cellSet_ne_univ (z : Fin 5 → ℝ) : cellSet z ≠ Finset.univ := by
  obtain ⟨j, hj⟩ := exists_eq_mx z
  intro h
  have : j ∈ cellSet z := h ▸ Finset.mem_univ j
  simp [cellSet, hj] at this

theorem cellSet_nonempty {z : Fin 5 → ℝ} (hz : z ∈ sphereSet) : (cellSet z).Nonempty := by
  obtain ⟨k, hk⟩ := hz.2.2
  exact ⟨k, by simpa [cellSet] using lt_mx_of_eq_zero hz hk⟩


def simplex (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ a, 0 ≤ t a) ∧ ∑ a, t a ≤ 1}

def openSimplex (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ a, 0 < t a) ∧ ∑ a, t a < 1}

theorem isOpen_openSimplex (n : ℕ) : IsOpen (openSimplex n) := by
  have : openSimplex n = (⋂ a, {t | 0 < t a}) ∩ {t | ∑ a, t a < 1} := by
    ext; simp [openSimplex]
  rw [this]
  exact (isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (continuous_apply a)).inter
    (isOpen_lt (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)

theorem isClosed_simplex (n : ℕ) : IsClosed (simplex n) := by
  have : simplex n = (⋂ a, {t | 0 ≤ t a}) ∩ {t | ∑ a, t a ≤ 1} := by
    ext; simp [simplex]
  rw [this]
  exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_le (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)

theorem openSimplex_subset (n : ℕ) : openSimplex n ⊆ simplex n :=
  fun _ ht => ⟨fun a => (ht.1 a).le, ht.2.le⟩

theorem openSimplex_subset_interior (n : ℕ) : openSimplex n ⊆ interior (simplex n) :=
  interior_maximal (openSimplex_subset n) (isOpen_openSimplex n)

theorem interior_simplex_subset (n : ℕ) : interior (simplex n) ⊆ openSimplex n := by
  intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
  have hmem : ∀ s, dist s t < ε → s ∈ simplex n := fun s hs =>
    interior_subset (hball (Metric.mem_ball.2 hs))
  have hd : ∀ c : Fin n → ℝ, (∀ a, |c a| ≤ 1) → dist (t + (ε / 2) • c) t < ε := by
    intro c hc
    rw [dist_eq_norm, add_sub_cancel_left]
    refine lt_of_le_of_lt (pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun a => ?_)
      (half_lt_self hε)
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    nlinarith [hc a, abs_nonneg (c a)]
  refine ⟨fun a => ?_, ?_⟩
  · have := (hmem _ (hd (-Pi.single a 1) fun b => by
      by_cases h : b = a <;> simp [h])).1 a
    simp at this; linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := (hmem _ (hd (fun _ => 1) fun b => by simp)).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have : (0 : ℝ) < n * (ε / 2) := by positivity
      linarith

theorem interior_simplex (n : ℕ) : interior (simplex n) = openSimplex n :=
  (interior_simplex_subset n).antisymm (openSimplex_subset_interior n)

theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro s hs t ht a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hs.1 i; have := ht.1 i; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hs.2, ht.2]

theorem simplex_subset_closedBall (n : ℕ) : simplex n ⊆ closedBall 0 1 := by
  intro t ht
  rw [mem_closedBall, dist_zero_right]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun a => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (ht.1 a)]
  exact (Finset.single_le_sum (fun b _ => ht.1 b) (Finset.mem_univ a)).trans ht.2

theorem openSimplex_nonempty (n : ℕ) : (openSimplex n).Nonempty := by
  refine ⟨fun _ => 1 / (n + 1), fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]; linarith

theorem exists_cubeHomeo (n : ℕ) : ∃ h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
    h '' interior (simplex n) = ball 0 1 ∧ h '' closure (simplex n) = closedBall 0 1 ∧
      h '' frontier (simplex n) = sphere 0 1 :=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall (convex_simplex n)
    ((openSimplex_nonempty n).mono (openSimplex_subset_interior n))
    ((Metric.isBounded_closedBall).subset (simplex_subset_closedBall n))

def cubeHomeo (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := (Classical.choose (exists_cubeHomeo n)).symm

theorem symm_image_of {n : ℕ} (e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {A B : Set (Fin n → ℝ)}
    (h : e '' A = B) : e.symm '' B = A := by
  rw [← h, Set.image_image]; simp

theorem cubeHomeo_spec (n : ℕ) : cubeHomeo n '' ball 0 1 = interior (simplex n) ∧
    cubeHomeo n '' closedBall 0 1 = closure (simplex n) ∧
      cubeHomeo n '' sphere 0 1 = frontier (simplex n) := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (exists_cubeHomeo n)
  exact ⟨symm_image_of _ h1, symm_image_of _ h2, symm_image_of _ h3⟩

theorem cubeHomeo_image_ball (n : ℕ) : cubeHomeo n '' ball 0 1 = openSimplex n := by
  rw [(cubeHomeo_spec n).1, interior_simplex]

theorem cubeHomeo_image_closedBall (n : ℕ) : cubeHomeo n '' closedBall 0 1 = simplex n := by
  rw [(cubeHomeo_spec n).2.1, (isClosed_simplex n).closure_eq]

theorem cubeHomeo_image_sphere (n : ℕ) :
    cubeHomeo n '' sphere 0 1 = simplex n \ openSimplex n := by
  rw [(cubeHomeo_spec n).2.2, frontier, (isClosed_simplex n).closure_eq, interior_simplex]


def cons1 {n : ℕ} (t : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ a, t a) t

@[simp] theorem cons1_zero {n : ℕ} (t : Fin n → ℝ) : cons1 t 0 = 1 - ∑ a, t a := rfl

@[simp] theorem cons1_succ {n : ℕ} (t : Fin n → ℝ) (a : Fin n) : cons1 t a.succ = t a := rfl

theorem continuous_cons1 {n : ℕ} (a : Fin (n + 1)) : Continuous fun t : Fin n → ℝ => cons1 t a := by
  refine Fin.cases ?_ (fun b => ?_) a
  · show Continuous fun t : Fin n → ℝ => 1 - ∑ a, t a
    exact continuous_const.sub (continuous_finsetSum _ fun a _ => continuous_apply a)
  · simpa using (continuous_apply b : Continuous fun t : Fin n → ℝ => t b)

def bary {n : ℕ} (T : Finset (Fin 5)) (hT : T.card = n + 1) (t : Fin n → ℝ) : Fin 5 → ℝ :=
  fun j => if hj : j ∈ T then cons1 t ((T.orderIsoOfFin hT).symm ⟨j, hj⟩) else 0

theorem exists_emb_eq {n : ℕ} {T : Finset (Fin 5)} (hT : T.card = n + 1) {j : Fin 5}
    (hj : j ∈ T) : ∃ a, T.orderEmbOfFin hT a = j := by
  have : j ∈ Set.range (T.orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; exact hj
  exact this

theorem bary_apply_mem {n : ℕ} (T : Finset (Fin 5)) (hT : T.card = n + 1) (t : Fin n → ℝ)
    (a : Fin (n + 1)) : bary T hT t (T.orderEmbOfFin hT a) = cons1 t a := by
  have hm := T.orderEmbOfFin_mem hT a
  have he : (⟨T.orderEmbOfFin hT a, hm⟩ : T) = T.orderIsoOfFin hT a :=
    Subtype.ext (Finset.coe_orderIsoOfFin_apply T hT a).symm
  simp only [bary, hm, dite_true, he, OrderIso.symm_apply_apply]

theorem bary_apply_not_mem {n : ℕ} {T : Finset (Fin 5)} (hT : T.card = n + 1) (t : Fin n → ℝ)
    {j : Fin 5} (hj : j ∉ T) : bary T hT t j = 0 := by
  simp [bary, hj]

theorem sum_eq_sum_fin {n : ℕ} (T : Finset (Fin 5)) (hT : T.card = n + 1) (f : Fin 5 → ℝ)
    (hf : ∀ j ∉ T, f j = 0) : ∑ j, f j = ∑ a : Fin (n + 1), f (T.orderEmbOfFin hT a) := by
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => hf j hj),
    ← Finset.sum_coe_sort T]
  have := (Equiv.sum_comp (T.orderIsoOfFin hT).toEquiv (fun x => f x)).symm
  simpa using this

theorem sum_bary {n : ℕ} (T : Finset (Fin 5)) (hT : T.card = n + 1) (t : Fin n → ℝ) :
    ∑ j, bary T hT t j = 1 := by
  rw [sum_eq_sum_fin T hT _ fun j hj => bary_apply_not_mem hT t hj]
  simp only [bary_apply_mem, Fin.sum_univ_succ, cons1_zero, cons1_succ]
  ring

theorem exists_bary_eq_zero {n : ℕ} {T : Finset (Fin 5)} (hT : T.card = n + 1)
    (hu : T ≠ Finset.univ) (t : Fin n → ℝ) : ∃ j, bary T hT t j = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
    by_contra h; push Not at h; exact hu (Finset.eq_univ_iff_forall.2 h)
  exact ⟨j, bary_apply_not_mem hT t hj⟩

theorem cons1_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ simplex n) (a : Fin (n + 1)) :
    0 ≤ cons1 t a := by
  refine Fin.cases ?_ (fun b => ?_) a
  · simp only [cons1_zero]; linarith [ht.2]
  · simpa using ht.1 b

theorem cons1_pos {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ openSimplex n) (a : Fin (n + 1)) :
    0 < cons1 t a := by
  refine Fin.cases ?_ (fun b => ?_) a
  · simp only [cons1_zero]; linarith [ht.2]
  · simpa using ht.1 b

theorem bary_mem {n : ℕ} {T : Finset (Fin 5)} (hT : T.card = n + 1) (hu : T ≠ Finset.univ)
    {t : Fin n → ℝ} (ht : t ∈ simplex n) : bary T hT t ∈ sphereSet := by
  refine ⟨fun j => ?_, sum_bary T hT t, exists_bary_eq_zero hT hu t⟩
  by_cases hj : j ∈ T
  · obtain ⟨a, rfl⟩ := exists_emb_eq hT hj
    rw [bary_apply_mem]; exact cons1_nonneg ht a
  · rw [bary_apply_not_mem hT t hj]

theorem bary_pos_iff {n : ℕ} {T : Finset (Fin 5)} (hT : T.card = n + 1) {t : Fin n → ℝ}
    (ht : t ∈ openSimplex n) (j : Fin 5) : 0 < bary T hT t j ↔ j ∈ T := by
  refine ⟨fun h => by_contra fun hj => by simp [bary_apply_not_mem hT t hj] at h, fun hj => ?_⟩
  obtain ⟨a, rfl⟩ := exists_emb_eq hT hj
  rw [bary_apply_mem]; exact cons1_pos ht a

theorem bary_pos_subset {n : ℕ} {T : Finset (Fin 5)} (hT : T.card = n + 1) {t : Fin n → ℝ}
    (ht : t ∈ simplex n \ openSimplex n) :
    Finset.univ.filter (fun j => 0 < bary T hT t j) ⊂ T := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by_contra fun hjT => ?_, fun heq => ?_⟩
  · simp [bary_apply_not_mem hT t hjT] at hj
  · have hpos : ∀ a, 0 < cons1 t a := fun a => by
      have hm : T.orderEmbOfFin hT a ∈ Finset.univ.filter (fun j => 0 < bary T hT t j) := by
        rw [heq]; exact T.orderEmbOfFin_mem hT a
      simpa [bary_apply_mem] using hm
    refine ht.2 ⟨fun b => by simpa using hpos b.succ, ?_⟩
    have := hpos 0; simp only [cons1_zero] at this; linarith

theorem bary_eq {n : ℕ} (T : Finset (Fin 5)) (hT : T.card = n + 1) {z : Fin 5 → ℝ}
    (hs : ∑ j, z j = 1) (hz : ∀ j ∉ T, z j = 0) :
    bary T hT (fun a => z (T.orderEmbOfFin hT a.succ)) = z := by
  funext j
  by_cases hj : j ∈ T
  · obtain ⟨a, rfl⟩ := exists_emb_eq hT hj
    rw [bary_apply_mem]
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [sum_eq_sum_fin T hT z hz, Fin.sum_univ_succ] at hs
      simp only [cons1_zero]; linarith
    · simp
  · rw [bary_apply_not_mem hT _ hj, hz j hj]

theorem mem_cellSet {z : Fin 5 → ℝ} {j : Fin 5} : j ∈ cellSet z ↔ z j < mx z := by
  simp [cellSet]

def cell (n : ℕ) : Type := {T : Finset (Fin 5) // T.card = n + 1 ∧ T ≠ Finset.univ}

instance (n : ℕ) : Finite (cell n) := Subtype.finite

theorem continuous_psi_of {α : Type*} [TopologicalSpace α] {f : α → Fin 5 → ℝ}
    (hf : Continuous f) (hD : ∀ a, ∑ i, (mx (f a) - f a i) ≠ 0) : Continuous (psi ∘ f) := by
  refine continuous_pi fun j => ?_
  simp only [Function.comp_apply, psi]
  refine Continuous.div ((continuous_mx.comp hf).sub ((continuous_apply j).comp hf))
    (continuous_finsetSum _ fun i _ => (continuous_mx.comp hf).sub ((continuous_apply i).comp hf))
    hD

theorem continuous_bary {n : ℕ} (T : Finset (Fin 5)) (hT : T.card = n + 1) :
    Continuous (bary T hT) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j ∈ T
  · have : (fun t => bary T hT t j) = fun t => cons1 t ((T.orderIsoOfFin hT).symm ⟨j, hj⟩) :=
      funext fun t => dif_pos hj
    rw [this]; exact continuous_cons1 _
  · have : (fun t => bary T hT t j) = fun _ => 0 := funext fun t => dif_neg hj
    rw [this]; exact continuous_const

def cellMap (n : ℕ) (T : cell n) : (Fin n → ℝ) → S3 := fun u =>
  ⟨psi (bary T.1 T.2.1 (cubeHomeo n u)),
    psi_mem (sum_bary _ _ _) (exists_bary_eq_zero T.2.1 T.2.2 _)⟩

theorem continuous_cellMap (n : ℕ) (T : cell n) : Continuous (cellMap n T) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_psi_of ((continuous_bary _ _).comp (cubeHomeo n).continuous) fun u =>
    (sum_sub_mx_pos (sum_bary _ _ _) (exists_bary_eq_zero T.2.1 T.2.2 _)).ne'

def cellInv (n : ℕ) (T : cell n) : S3 → Fin n → ℝ := fun x =>
  (cubeHomeo n).symm fun a => psi x.1 (T.1.orderEmbOfFin T.2.1 a.succ)

theorem continuous_cellInv (n : ℕ) (T : cell n) : Continuous (cellInv n T) := by
  refine (cubeHomeo n).symm.continuous.comp (continuous_pi fun a => ?_)
  have := continuous_psi_of continuous_subtype_val fun x : S3 =>
    (sum_sub_mx_pos x.2.2.1 x.2.2.2).ne'
  exact (continuous_apply _).comp this

theorem cellInv_cellMap (n : ℕ) (T : cell n) {u : Fin n → ℝ} (hu : u ∈ closedBall 0 1) :
    cellInv n T (cellMap n T u) = u := by
  have ht : cubeHomeo n u ∈ simplex n := cubeHomeo_image_closedBall n ▸ mem_image_of_mem _ hu
  have h : ∀ a : Fin n, bary T.1 T.2.1 (cubeHomeo n u) (T.1.orderEmbOfFin T.2.1 a.succ) =
      cubeHomeo n u a := fun a => by rw [bary_apply_mem, cons1_succ]
  simp only [cellInv, cellMap, psi_psi (bary_mem T.2.1 T.2.2 ht), h]
  exact (cubeHomeo n).symm_apply_apply u

theorem cellMap_image_ball (n : ℕ) (T : cell n) :
    cellMap n T '' ball 0 1 = {x | cellSet x.1 = T.1} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have ht : cubeHomeo n u ∈ openSimplex n := cubeHomeo_image_ball n ▸ mem_image_of_mem _ hu
    have hz := bary_mem T.2.1 T.2.2 (openSimplex_subset n ht)
    ext j
    change j ∈ cellSet (psi _) ↔ _
    rw [mem_cellSet,
      ← psi_pos_iff (psi_mem (sum_bary _ _ _) (exists_bary_eq_zero T.2.1 T.2.2 _)), psi_psi hz,
      bary_pos_iff T.2.1 ht]
  · intro hx
    have hz : psi x.1 ∈ sphereSet := psi_mem x.2.2.1 x.2.2.2
    have hpos : ∀ j, 0 < psi x.1 j ↔ j ∈ T.1 := fun j => by
      rw [psi_pos_iff x.2, ← mem_cellSet, show cellSet x.1 = T.1 from hx]
    have hoff : ∀ j ∉ T.1, psi x.1 j = 0 := fun j hj =>
      le_antisymm (not_lt.1 fun h => hj ((hpos j).1 h)) (hz.1 j)
    set t : Fin n → ℝ := fun a => psi x.1 (T.1.orderEmbOfFin T.2.1 a.succ)
    have hb : bary T.1 T.2.1 t = psi x.1 := bary_eq T.1 T.2.1 hz.2.1 hoff
    have ht : t ∈ openSimplex n := by
      refine ⟨fun a => (hpos _).2 (T.1.orderEmbOfFin_mem T.2.1 a.succ), ?_⟩
      have h0 := (hpos _).2 (T.1.orderEmbOfFin_mem T.2.1 0)
      have := hz.2.1
      rw [sum_eq_sum_fin T.1 T.2.1 _ hoff, Fin.sum_univ_succ] at this
      linarith
    rw [← cubeHomeo_image_ball n] at ht
    obtain ⟨u, hu, htu⟩ := ht
    refine ⟨u, hu, Subtype.ext ?_⟩
    simp only [cellMap, htu, hb, psi_psi x.2]

def cellEquiv (n : ℕ) (T : cell n) : PartialEquiv (Fin n → ℝ) S3 where
  toFun := cellMap n T
  invFun := cellInv n T
  source := ball 0 1
  target := cellMap n T '' ball 0 1
  map_source' _ hu := mem_image_of_mem _ hu
  map_target' := by
    rintro _ ⟨u, hu, rfl⟩; rwa [cellInv_cellMap n T (ball_subset_closedBall hu)]
  left_inv' _ hu := cellInv_cellMap n T (ball_subset_closedBall hu)
  right_inv' := by
    rintro _ ⟨u, hu, rfl⟩; rw [cellInv_cellMap n T (ball_subset_closedBall hu)]

def cellOf (x : S3) : cell ((cellSet x.1).card - 1) :=
  ⟨cellSet x.1, by have := (cellSet_nonempty x.2).card_pos; omega, cellSet_ne_univ _⟩

theorem mem_cellOf (x : S3) : x ∈ cellMap _ (cellOf x) '' ball 0 1 := by
  rw [cellMap_image_ball]; rfl

theorem cell_eq_of_val_eq {n m : ℕ} {T : cell n} {T' : cell m} (h : T.1 = T'.1) :
    (⟨n, T⟩ : Σ n, cell n) = ⟨m, T'⟩ := by
  have hnm : n = m := by have := T.2.1; have := T'.2.1; rw [h] at *; omega
  subst hnm
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

instance instCWComplex : Topology.CWComplex (univ : Set S3) :=
  Topology.CWComplex.mkFinite univ cell cellEquiv
    (Filter.eventually_atTop.2 ⟨4, fun n hn => ⟨fun T => T.2.2
      (Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
        (by rw [T.2.1, Fintype.card_fin]; omega)))⟩⟩)
    (fun n => inferInstance) (fun _ _ => rfl)
    (fun n T => (continuous_cellMap n T).continuousOn)
    (fun n T => (continuous_cellInv n T).continuousOn)
    (by
      rintro ⟨n, T⟩ - ⟨m, T'⟩ - hne
      refine Set.disjoint_left.2 fun x hx hx' => hne (cell_eq_of_val_eq ?_)
      change x ∈ cellMap n T '' ball 0 1 at hx
      change x ∈ cellMap m T' '' ball 0 1 at hx'
      rw [cellMap_image_ball] at hx hx'
      exact hx.symm.trans hx')
    (by
      intro n T u hu
      have ht : cubeHomeo n u ∈ simplex n \ openSimplex n :=
        cubeHomeo_image_sphere n ▸ mem_image_of_mem _ hu
      have hz := bary_mem T.2.1 T.2.2 ht.1
      set x := cellEquiv n T u
      have hcs : cellSet x.1 =
          Finset.univ.filter (fun j => 0 < bary T.1 T.2.1 (cubeHomeo n u) j) := by
        ext j
        rw [mem_cellSet, Finset.mem_filter, ← psi_pos_iff x.2]
        change 0 < psi (psi (bary T.1 T.2.1 (cubeHomeo n u))) j ↔ _
        rw [psi_psi hz]; simp
      have hlt := Finset.card_lt_card (bary_pos_subset T.2.1 ht)
      have h1 := (cellSet_nonempty x.2).card_pos
      refine mem_iUnion₂.2 ⟨(cellSet x.1).card - 1, by rw [hcs] at h1 ⊢; have := T.2.1; omega,
        mem_iUnion.2 ⟨cellOf x, ?_⟩⟩
      exact image_mono ball_subset_closedBall (mem_cellOf x))
    (eq_univ_of_forall fun x =>
      mem_iUnion₂.2 ⟨_, cellOf x, image_mono ball_subset_closedBall (mem_cellOf x)⟩)


instance (n : ℕ) : Fintype (cell n) :=
  inferInstanceAs (Fintype {T : Finset (Fin 5) // T.card = n + 1 ∧ T ≠ Finset.univ})

instance (n : ℕ) : DecidableEq (cell n) :=
  inferInstanceAs (DecidableEq {T : Finset (Fin 5) // T.card = n + 1 ∧ T ≠ Finset.univ})

theorem card_ne_univ {T : Finset (Fin 5)} (h : T.card < 5) : T ≠ Finset.univ := by
  rintro rfl; simp at h

def vcell (k : Fin 5) : cell 0 := ⟨{k}, Finset.card_singleton k, card_ne_univ (by simp)⟩

def ecell (k l : Fin 5) (h : k ≠ l) : cell 1 :=
  ⟨{k, l}, Finset.card_pair h, card_ne_univ (by rw [Finset.card_pair h]; norm_num)⟩

def vtx (v : cell 0) : Fin 5 := v.1.min' (Finset.card_pos.1 (by rw [v.2.1]; norm_num))

theorem vtx_spec (v : cell 0) : v.1 = {vtx v} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 v.2.1
  simp [vtx, ha]

theorem vtx_vcell (k : Fin 5) : vtx (vcell k) = k := by simp [vtx, vcell]

theorem vtx_injective : Function.Injective vtx := fun v w h =>
  Subtype.ext (by rw [vtx_spec v, vtx_spec w, h])

def endsFun (p : cell 0 × Fin 4) : cell 1 × Fin 2 :=
  (ecell (vtx p.1) ((vtx p.1).succAbove p.2) (Fin.succAbove_ne _ _).symm,
    if vtx p.1 < (vtx p.1).succAbove p.2 then 0 else 1)

theorem endsFun_bijective : Function.Bijective endsFun := by decide

def ends : cell 0 × Fin 4 ≃ cell 1 × Fin 2 := Equiv.ofBijective endsFun endsFun_bijective

theorem ends_fst_val (v : cell 0) (i : Fin 4) :
    (ends (v, i)).1.1 = {vtx v, (vtx v).succAbove i} := rfl

theorem openCell_eq (n : ℕ) (T : cell n) :
    Topology.RelCWComplex.openCell (C := (univ : Set S3)) n T = {x | cellSet x.1 = T.1} :=
  cellMap_image_ball n T

theorem mem_iUnion_openCell (n : ℕ) (x : S3) :
    x ∈ ⋃ i : Topology.RelCWComplex.cell (univ : Set S3) n,
      Topology.RelCWComplex.openCell (C := (univ : Set S3)) n i ↔ (cellSet x.1).card = n + 1 := by
  constructor
  · rintro ⟨_, ⟨T, rfl⟩, hx⟩
    have hx' : cellSet x.1 = (T : cell n).1 := (Set.ext_iff.1 (openCell_eq n T) x).1 hx
    rw [hx']; exact T.2.1
  · intro h
    exact mem_iUnion.2 ⟨(⟨cellSet x.1, h, cellSet_ne_univ _⟩ : cell n),
      (Set.ext_iff.1 (openCell_eq n ⟨cellSet x.1, h, cellSet_ne_univ _⟩) x).2 rfl⟩


def affine (k : Fin 5) (y : Fin 4 → ℝ) : Fin 5 → ℝ := Fin.insertNth k 0 fun i => (2 - 3 * y i) / 5

def yOf (k : Fin 5) (z : Fin 5 → ℝ) : Fin 4 → ℝ := fun i => (2 - 5 * z (k.succAbove i)) / 3

@[simp] theorem affine_self (k : Fin 5) (y : Fin 4 → ℝ) : affine k y k = 0 := by simp [affine]

@[simp] theorem affine_succAbove (k : Fin 5) (y : Fin 4 → ℝ) (i : Fin 4) :
    affine k y (k.succAbove i) = (2 - 3 * y i) / 5 := by simp [affine]

theorem yOf_affine (k : Fin 5) (y : Fin 4 → ℝ) : yOf k (affine k y) = y := by
  funext i; simp [yOf]; ring

theorem affine_yOf (k : Fin 5) {z : Fin 5 → ℝ} (hz : z k = 0) : affine k (yOf k z) = z := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
  · simp [hz]
  · simp [yOf]; ring

def basePoint : S3 :=
  ⟨![0, 1 / 4, 1 / 4, 1 / 4, 1 / 4], by
    refine ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_five]; norm_num,
      ⟨0, rfl⟩⟩⟩

open Classical in
def toS3 (z : Fin 5 → ℝ) : S3 := if h : z ∈ sphereSet then ⟨z, h⟩ else basePoint

theorem affine_mem (k : Fin 5) {y : Fin 4 → ℝ} (hy : y ∈ caltrop) : affine k y ∈ sphereSet := by
  refine ⟨fun j => ?_, ?_, ⟨k, affine_self k y⟩⟩
  · rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
    · simp
    · rw [affine_succAbove]; linarith [(hy.2 i).2]
  · rw [Fin.sum_univ_succAbove _ k]
    simp only [affine_self, affine_succAbove, zero_add, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hy.1]
    simp; norm_num

def embed (v : cell 0) (y : Fin 4 → ℝ) : S3 := toS3 (affine (vtx v) y)

theorem embed_val (v : cell 0) {y : Fin 4 → ℝ} (hy : y ∈ caltrop) :
    (embed v y).1 = affine (vtx v) y := by
  simp [embed, toS3, affine_mem _ hy]

theorem yOf_mem {k : Fin 5} {x : S3} (hk : x.1 k = 0) (hx : ∀ m, x.1 m ≤ 2 / 5) :
    yOf k x.1 ∈ caltrop := by
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · have := x.2.2.1
    rw [Fin.sum_univ_succAbove _ k, hk, zero_add] at this
    simp only [yOf, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, this]
    simp; norm_num
  · simp only [yOf]; linarith [hx (k.succAbove i)]
  · simp only [yOf]; linarith [x.2.1 (k.succAbove i)]

theorem image_embed (v : cell 0) (P : (Fin 4 → ℝ) → Prop) :
    embed v '' {y | y ∈ caltrop ∧ P y} =
      {x | x.1 (vtx v) = 0 ∧ (∀ m, x.1 m ≤ 2 / 5) ∧ P (yOf (vtx v) x.1)} := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hP⟩, rfl⟩
    have he := embed_val v hy
    refine ⟨by rw [he]; exact affine_self _ _, fun m => ?_, by rw [he, yOf_affine]; exact hP⟩
    rw [he]
    rcases Fin.eq_self_or_eq_succAbove (vtx v) m with rfl | ⟨i, rfl⟩
    · norm_num
    · rw [affine_succAbove]; linarith [(hy.2 i).1]
  · rintro ⟨hk, hx, hP⟩
    refine ⟨yOf (vtx v) x.1, ⟨yOf_mem hk hx, hP⟩, Subtype.ext ?_⟩
    rw [embed_val v (yOf_mem hk hx), affine_yOf _ hk]

theorem caltrop_eq : caltrop = {y | y ∈ caltrop ∧ True} := by simp

def capSet (e : Finset (Fin 5)) : Set S3 := {x | (∀ j ∈ e, x.1 j = 0) ∧ ∀ m, x.1 m ≤ 2 / 5}

theorem image_caltropCap (v : cell 0) (i : Fin 4) :
    embed v '' caltropCap i = capSet {vtx v, (vtx v).succAbove i} := by
  rw [show caltropCap i = {y | y ∈ caltrop ∧ y i = 2 / 3} from rfl, image_embed]
  ext x
  simp only [capSet, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, yOf]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, by rw [h3]; norm_num⟩

theorem image_capRim (v : cell 0) (i : Fin 4) :
    embed v '' capRim i = capSet {vtx v, (vtx v).succAbove i} ∩ {x | ∃ m, x.1 m = 2 / 5} := by
  rw [show capRim i = {y | y ∈ caltrop ∧ (y i = 2 / 3 ∧ ∃ m, y m = 0)} by
    ext y; simp only [capRim, caltropCap, caltropSphere, mem_inter_iff, mem_ofPred_eq]; tauto,
    image_embed]
  ext x
  simp only [capSet, mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, yOf]
  constructor
  · rintro ⟨h1, h2, h3, m, hm⟩
    exact ⟨⟨⟨h1, by linarith⟩, h2⟩, (vtx v).succAbove m, by linarith⟩
  · rintro ⟨⟨⟨h1, h3⟩, h2⟩, m, hm⟩
    refine ⟨h1, h2, by rw [h3]; norm_num, ?_⟩
    rcases Fin.eq_self_or_eq_succAbove (vtx v) m with rfl | ⟨j, rfl⟩
    · rw [h1] at hm; norm_num at hm
    · exact ⟨j, by rw [hm]; norm_num⟩

theorem neighborhood_eq : ⋃ v, embed v '' caltrop = {x : S3 | mx x.1 ≤ 2 / 5} := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hx⟩
    rw [caltrop_eq, image_embed] at hx
    exact mx_le hx.2.1
  · intro hx
    obtain ⟨k, hk⟩ := x.2.2.2
    refine ⟨vcell k, ?_⟩
    rw [caltrop_eq, image_embed, vtx_vcell]
    exact ⟨hk, fun m => (le_mx _ m).trans hx, trivial⟩

theorem sphere_eq : ⋃ v, embed v '' caltropSphere = {x : S3 | mx x.1 = 2 / 5} := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hx⟩
    rw [show caltropSphere = {y | y ∈ caltrop ∧ ∃ i, y i = 0} from rfl, image_embed] at hx
    obtain ⟨-, hle, m, hm⟩ := hx
    refine le_antisymm (mx_le hle) ?_
    have := le_mx x.1 ((vtx v).succAbove m)
    simp only [yOf] at hm; linarith
  · intro hx
    obtain ⟨k, hk⟩ := x.2.2.2
    obtain ⟨p, hp⟩ := exists_eq_mx x.1
    refine ⟨vcell k, ?_⟩
    rw [show caltropSphere = {y | y ∈ caltrop ∧ ∃ i, y i = 0} from rfl, image_embed, vtx_vcell]
    refine ⟨hk, fun m => (le_mx _ m).trans hx.le, ?_⟩
    rcases Fin.eq_self_or_eq_succAbove k p with rfl | ⟨j, rfl⟩
    · rw [hk] at hp; rw [← hp] at hx; norm_num at hx
    · exact ⟨j, by simp only [yOf]; rw [hp, hx]; norm_num⟩

theorem le_one_of_mem (x : S3) (j : Fin 5) : x.1 j ≤ 1 :=
  x.2.2.1 ▸ Finset.single_le_sum (fun i _ => x.2.1 i) (Finset.mem_univ j)

theorem frontier_eq : frontier {x : S3 | mx x.1 ≤ 2 / 5} = {x : S3 | mx x.1 = 2 / 5} := by
  refine (frontier_le_subset_eq (continuous_mx.comp continuous_subtype_val)
    continuous_const).antisymm fun x hx => ?_
  have hx : mx x.1 = 2 / 5 := hx
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (le_of_eq hx), Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := x.2.2.2
  obtain ⟨p, hp⟩ := exists_eq_mx x.1
  have hpk : p ≠ k := by rintro rfl; rw [hk] at hp; rw [← hp] at hx; norm_num at hx
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  set z : Fin 5 → ℝ := fun j => (1 - δ) * x.1 j + δ * (if j = p then 1 else 0)
  have hz : z ∈ sphereSet := by
    refine ⟨fun j => ?_, ?_, ⟨k, by simp [z, hk, hpk.symm]⟩⟩
    · have := x.2.1 j; simp only [z]; split_ifs <;> nlinarith
    · simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum, x.2.2.1]
      simp
  refine ⟨⟨z, hz⟩, ?_, ?_⟩
  · simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    refine lt_of_lt_of_le ?_ (le_mx z p)
    have : z p = (1 - δ) * (2 / 5) + δ := by simp [z, hp, hx]
    rw [this]; linarith
  · rw [Subtype.dist_eq, dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq]
    have h0 := x.2.1 j; have h1 := le_one_of_mem x j
    have : x.1 j - z j = δ * (x.1 j - if j = p then 1 else 0) := by simp only [z]; ring
    rw [this, abs_mul, abs_of_pos hδ]
    have : |x.1 j - if j = p then 1 else 0| ≤ 1 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    have : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    nlinarith [abs_nonneg (x.1 j - if j = p then 1 else 0)]


theorem card_cellSet_affine (k : Fin 5) {y : Fin 4 → ℝ} (hy : y ∈ caltrop) :
    (cellSet (affine k y)).card = modelStratum y + 1 := by
  have hz := affine_mem k hy
  have hk : k ∈ cellSet (affine k y) := by
    rw [mem_cellSet]; exact lt_mx_of_eq_zero hz (affine_self k y)
  have hi : ∀ i, k.succAbove i ∈ cellSet (affine k y) ↔ ¬ ∀ j, y i ≤ y j := by
    intro i
    rw [mem_cellSet, lt_mx_iff]
    constructor
    · rintro ⟨l, hl⟩ hmin
      rcases Fin.eq_self_or_eq_succAbove k l with hl' | ⟨j, rfl⟩
      · rw [hl', affine_self] at hl; linarith [hz.1 (k.succAbove i)]
      · rw [affine_succAbove, affine_succAbove] at hl; linarith [hmin j]
    · intro h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨k.succAbove j, by rw [affine_succAbove, affine_succAbove]; linarith⟩
  rw [cellSet, Finset.card_filter, Fin.sum_univ_succAbove _ k]
  have h1 : (if affine k y k < mx (affine k y) then 1 else 0) = 1 := if_pos (mem_cellSet.1 hk)
  rw [h1]
  have h2 : ∑ i : Fin 4, (if affine k y (k.succAbove i) < mx (affine k y) then 1 else 0) =
      (Finset.univ.filter fun i : Fin 4 => ¬ ∀ j, y i ≤ y j).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => if_congr (mem_cellSet.symm.trans (hi i)) rfl rfl
  rw [h2, modelStratum]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin 4 => ∀ j, y i ≤ y j)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem embed_stratum (v : cell 0) {y : Fin 4 → ℝ} (hy : y ∈ caltrop) (n : ℕ) :
    embed v y ∈ ⋃ i : Topology.RelCWComplex.cell (univ : Set S3) n,
      Topology.RelCWComplex.openCell (C := (univ : Set S3)) n i ↔ modelStratum y = n := by
  rw [mem_iUnion_openCell, embed_val v hy, card_cellSet_affine _ hy]; omega

theorem cellSet_eq_of_card {x : S3} {T : Finset (Fin 5)} (h : T ⊆ cellSet x.1)
    (hc : (cellSet x.1).card ≤ T.card) : cellSet x.1 = T :=
  (Finset.eq_of_subset_of_card_le h hc).symm

theorem modelStratum_quarter : modelStratum (fun _ => (1 : ℝ) / 4) = 0 := by
  simp [modelStratum]

theorem quarter_mem : (fun _ => (1 : ℝ) / 4) ∈ caltrop :=
  ⟨by simp, fun _ => ⟨by norm_num, by norm_num⟩⟩

theorem mx_le_third_of_card {x : S3} (h : (cellSet x.1).card ≤ 2) : mx x.1 ≤ 1 / 3 := by
  have hcompl : ∀ j ∈ (cellSet x.1)ᶜ, x.1 j = mx x.1 := fun j hj => by
    rw [Finset.mem_compl, mem_cellSet] at hj
    exact le_antisymm (le_mx _ j) (not_lt.1 hj)
  have hsum := x.2.2.1
  rw [← Finset.sum_compl_add_sum (cellSet x.1)] at hsum
  rw [Finset.sum_congr rfl hcompl, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
    Fintype.card_fin] at hsum
  have h0 : 0 ≤ ∑ j ∈ cellSet x.1, x.1 j := Finset.sum_nonneg fun j _ => x.2.1 j
  have hm : 0 ≤ mx x.1 := (x.2.1 0).trans (le_mx _ 0)
  have h3 : (3 : ℝ) ≤ ((5 - (cellSet x.1).card : ℕ) : ℝ) := by
    have : 3 ≤ 5 - (cellSet x.1).card := by omega
    exact_mod_cast this
  nlinarith

def caltropDecompositionS3 : Topology.CWComplex.CaltropDecomposition S3 where
  embed := embed
  ends := ends
  continuousOn_embed v := by
    refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    refine ContinuousOn.congr (f := affine (vtx v)) ?_ fun y hy => embed_val v hy
    refine (continuous_pi fun j => ?_).continuousOn
    rcases Fin.eq_self_or_eq_succAbove (vtx v) j with rfl | ⟨i, rfl⟩
    · simp only [affine_self]; exact continuous_const
    · simp only [affine_succAbove]; fun_prop
  injOn_embed v y hy y' hy' h := by
    have := congrArg (fun x : S3 => yOf (vtx v) x.1) h
    simpa [embed_val v hy.1, embed_val v hy'.1, yOf_affine] using this
  embed_eq_embed v w y hy y' hy' h := by
    have h' := congrArg Subtype.val h
    rw [embed_val v hy, embed_val w hy'] at h'
    by_cases hvw : vtx v = vtx w
    · left
      have hv : v = w := vtx_injective hvw
      subst hv
      have := congrArg (yOf (vtx v)) h'
      rw [yOf_affine, yOf_affine] at this
      exact ⟨rfl, this⟩
    · right
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hvw)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hvw
      have hyi : y i = 2 / 3 := by
        have := congrFun h' (vtx w)
        rw [← hi, affine_succAbove, hi, affine_self] at this; linarith
      have hyj : y' j = 2 / 3 := by
        have := congrFun h' (vtx v)
        rw [← hj, affine_succAbove, hj, affine_self] at this; linarith
      refine ⟨i, j, ⟨hy, hyi⟩, ⟨hy', hyj⟩,
        fun heq => hvw (by rw [show v = w from congrArg Prod.fst heq]), ?_⟩
      apply Subtype.ext
      rw [ends_fst_val, ends_fst_val, hi, hj, Finset.pair_comm]
  embed_stratum v y hy n := embed_stratum v hy n
  embed_vertex v := by
    have hc := card_cellSet_affine (vtx v) quarter_mem
    rw [modelStratum_quarter] at hc
    refine (Set.ext_iff.1 (openCell_eq 0 v) _).2 ?_
    change cellSet (embed v fun _ => 1 / 4).1 = v.1
    rw [embed_val v quarter_mem, vtx_spec v]
    refine cellSet_eq_of_card (x := ⟨_, affine_mem (vtx v) quarter_mem⟩) ?_
      (le_of_eq (hc.trans (Finset.card_singleton _).symm))
    rw [Finset.singleton_subset_iff, mem_cellSet]
    exact lt_mx_of_eq_zero (affine_mem _ quarter_mem) (affine_self _ _)
  embed_edge v i y hy hs := by
    refine (Set.ext_iff.1 (openCell_eq 1 (ends (v, i)).1) _).2 ?_
    change cellSet (embed v y).1 = (ends (v, i)).1.1
    have hyc : y ∈ caltrop := hy.1
    have hc := card_cellSet_affine (vtx v) hyc
    rw [hs] at hc
    rw [embed_val v hyc, ends_fst_val]
    have hne : vtx v ≠ (vtx v).succAbove i := (Fin.succAbove_ne _ _).symm
    refine cellSet_eq_of_card (x := ⟨_, affine_mem (vtx v) hyc⟩) ?_
      (le_of_eq (hc.trans (Finset.card_pair hne).symm))
    intro j hj
    have hz := affine_mem (vtx v) hyc
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_cellSet.2 (lt_mx_of_eq_zero hz (affine_self _ _))
    · refine mem_cellSet.2 (lt_mx_of_eq_zero hz ?_)
      rw [affine_succAbove, hy.2]; norm_num
  glue v i w j h := by
    have h' := congrArg Subtype.val h
    rw [ends_fst_val, ends_fst_val] at h'
    rw [image_caltropCap, image_caltropCap, image_capRim, image_capRim, h']
    exact ⟨rfl, rfl⟩
  oneSkeleton_subset n hn e := by
    intro x hx
    have hx' : cellSet x.1 = (e : cell n).1 := (Set.ext_iff.1 (openCell_eq n e) x).1 hx
    have hc : (cellSet x.1).card ≤ 2 := by rw [hx', e.2.1]; omega
    show x ∈ ⋃ v : cell 0, embed v '' caltrop
    rw [neighborhood_eq]
    exact (mx_le_third_of_card hc).trans (by norm_num)
  frontier_neighborhood := by
    show frontier (⋃ v : cell 0, embed v '' caltrop) = ⋃ v : cell 0, embed v '' caltropSphere
    rw [neighborhood_eq, sphere_eq, frontier_eq]

end QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.StateSum
