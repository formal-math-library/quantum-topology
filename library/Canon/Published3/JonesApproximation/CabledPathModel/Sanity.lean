/-
Tests for cabled braids in the path model.
-/
import Canon.KnotsQuivers.CabledWord.Sanity
import Canon.Lemmas.Braid.Cable.InnerLetters
import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.Links3.Braid.SatelliteConj
import Canon.Published3.JonesApproximation.CabledPathModel
import Canon.Published3.JonesApproximation.PathModel.Sanity
import Canon.Published3.JonesApproximation.SparseEncoding.Sanity

/-!
# Tests for cabled braids in the path model
-/

namespace Published3

namespace CabledPathModelSanity

open PathModel Matrix Braid Braid.BraidGroup KnotsQuivers Published3.Links.CabledWord
open Published.JonesRep (sector)

variable {r n ℓ : ℕ} {c : Fin n → ℕ}

private theorem comp_slotsAfter_symm {w : List (Fin (n - 1) × Bool)}
    (hc : ∀ a, c (strandPerm w a) = c a) : c ∘ (slotsAfter w (.refl _)).symm = c := by
  funext a
  obtain ⟨b, rfl⟩ := (slotsAfter w (.refl _)).surjective a
  simp [GridPosition.slotsAfter_eq_trans_strandPerm, hc]

private theorem exists_innerLetter {i : Fin ((∑ k, c k) - 1)}
    (hi : ∀ j, ∑ k ∈ Finset.Iio j, c k ≠ i + 1) :
    ∃ (a : Fin n) (j : ℕ) (hj : j + 1 < c a), innerLetter c rfl (.refl _) a hj = i := by
  obtain ⟨⟨a, p⟩, hp⟩ := (cableSlot c rfl (.refl _)).surjective ⟨i, by omega⟩
  have hp' := congrArg Fin.val hp
  rw [cableSlot_val, Published2.Braid.cableOffset_refl] at hp'
  simp only at hp'
  have hpa := p.isLt
  refine ⟨a, p, lt_of_le_of_ne p.isLt fun h => ?_, Fin.ext (by
    simpa [innerLetter] using congrArg Fin.val hp)⟩
  have hs : ∑ k ∈ Finset.Iio a, c k + c a = i + 1 := by omega
  by_cases ha : (a : ℕ) + 1 < n
  · refine hi ⟨a + 1, ha⟩ ?_
    have h1 : Finset.Iio (⟨a + 1, ha⟩ : Fin n) = insert a (Finset.Iio a) := by
      ext k
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
      omega
    rw [h1, Finset.sum_insert (by simp), add_comm, hs]
  · have h1 : insert a (Finset.Iio a) = Finset.univ := by
      ext k
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Finset.mem_univ,
        iff_true]
      omega
    have h2 : ∑ k, c k = c a + ∑ k ∈ Finset.Iio a, c k := by
      rw [← h1, Finset.sum_insert (by simp)]
    omega

private theorem innerLetter_ne {w : List (Fin (n - 1) × Bool)} (hc : ∀ a, c (strandPerm w a) = c a)
    (a : Fin n) {j : ℕ} (hj : j + 1 < c a) (b : Fin n) :
    ∑ k ∈ Finset.Iio b, c k ≠ innerLetter c rfl (slotsAfter w (.refl _)) a hj + 1 := by
  have h1 : cableOffset c (slotsAfter w (.refl _)) a =
      cableOffset c (.refl _) (slotsAfter w (.refl _) a) :=
    Finset.sum_congr rfl fun k _ => congrFun (comp_slotsAfter_symm hc) _
  have h2 : c (slotsAfter w (.refl _) a) = c a := by
    simpa using (congrFun (comp_slotsAfter_symm hc) (slotsAfter w (.refl _) a)).symm
  have h3 : (innerLetter c rfl (slotsAfter w (.refl _)) a hj : ℕ) =
      ∑ k ∈ Finset.Iio (slotsAfter w (.refl _) a), c k + j := by
    rw [← Published2.Braid.cableOffset_refl, ← h1]
    exact cableSlot_val rfl _ _ _
  rw [h3]
  rcases lt_trichotomy b (slotsAfter w (.refl _) a) with h | rfl | h
  · have := Published2.Braid.sum_Iio_add_le c h
    omega
  · omega
  · have := Published2.Braid.sum_Iio_add_le c h
    omega

/-- The matrix depends only on the braid and not on the word. -/
theorem cableUnitary_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    cableUnitary r ℓ c w = cableUnitary r ℓ c w' :=
  congrArg (sector r _ ℓ) (Published2.Braid.mk_labelledCableWord_eq c h)

/-- The braid of the cabled word. -/
theorem cableUnitary_eq (w : List (Fin (n - 1) × Bool)) :
    cableUnitary r ℓ c w = sector r _ ℓ (cableBraid c rfl w (.refl _)) :=
  congrArg (sector r _ ℓ)
    (Published3.Links.CabledWord.cableBraid_eq_mk_labelledCableWord c (.refl _) w).symm

/-- When all cables have `m` strands, the braid is the `m`-cable of the word. -/
theorem cableUnitary_const (m : ℕ) (w : List (Fin (n - 1) × Bool)) :
    cableUnitary r ℓ (fun _ : Fin n => m) w = sector r _ ℓ (BraidGroup.mk _ (FreeGroup.mk
      ((cableWord m w).map fun x => (Fin.cast (by simp) x.1, x.2)))) := by
  have h : Function.Injective fun x : Fin ((∑ _k : Fin n, m) - 1) × Bool => (x.1.val, x.2) :=
    Fin.val_injective.prodMap Function.injective_id
  refine congrArg (fun u => sector r _ ℓ (BraidGroup.mk _ (FreeGroup.mk u))) (h.list_map ?_)
  rw [CabledWordSanity.labelledCableWord_const, List.map_map]
  rfl

/-- Cables of one strand each give the matrix of the braid itself. -/
theorem cableUnitary_one (w : List (Fin (3 - 1) × Bool)) :
    cableUnitary r ℓ (fun _ : Fin 3 => 1) w =
      sector r 3 ℓ (BraidGroup.mk 3 (FreeGroup.mk w)) := by
  have h : ((cableWord 1 w).map fun x => (Fin.cast (by simp) x.1, x.2)) = w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      obtain ⟨i, e⟩ := x
      rw [cableWord, List.flatMap_cons, ← cableWord, List.map_append, ih]
      fin_cases i <;> cases e <;> rfl
  refine (cableUnitary_const 1 w).trans ?_
  exact congrArg (fun u => sector r 3 ℓ (BraidGroup.mk 3 (FreeGroup.mk u))) h

/-- For a braid that keeps the sizes of the cables, a product of words goes to the product of the
matrices. -/
theorem cableUnitary_append {w : List (Fin (n - 1) × Bool)} (hc : ∀ a, c (strandPerm w a) = c a)
    (w' : List (Fin (n - 1) × Bool)) :
    cableUnitary r ℓ c (w ++ w') = cableUnitary r ℓ c w * cableUnitary r ℓ c w' := by
  rw [cableUnitary_eq, cableUnitary_eq, cableUnitary_eq, ← map_mul, cableBraid_append,
    cableBraid_eq_evalWord c rfl (slotsAfter w (.refl _)),
    cableBraid_eq_evalWord c rfl (.refl _) w', comp_slotsAfter_symm hc]
  rfl

private theorem tl_mul_of_σ_mul {N : ℕ} {b : BraidGroup N} {i j : Fin (N - 1)}
    (h : σ i * b = b * σ j) :
    (JonesRep.tl r N ℓ i).map Complex.ofReal * (sector r N ℓ b).1 =
      (sector r N ℓ b).1 * (JonesRep.tl r N ℓ j).map Complex.ofReal := by
  have h1 := congrArg (fun x => (sector r N ℓ x).1) h
  simp only [map_mul] at h1
  change (JonesRep.sectorHom r N ℓ (σ i)).1 * (JonesRep.sectorHom r N ℓ b).1 =
    (JonesRep.sectorHom r N ℓ b).1 * (JonesRep.sectorHom r N ℓ (σ j)).1 at h1
  have hs : ∀ i, (JonesRep.sectorHom r N ℓ (σ i)).1 = _ := JonesRep.sectorHom_σ
  rw [hs, hs, JonesRep.braidMatrix, JonesRep.braidMatrix, add_mul, mul_add, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one, add_left_inj] at h1
  exact smul_right_injective _ (JonesRep.kauffmanA_ne_zero r) h1

theorem mem_cableSpace_iff (v : JonesRep.Path r (∑ k, c k) ℓ → ℂ) :
    v ∈ cableSpace r ℓ c ↔ ∀ i : Fin ((∑ k, c k) - 1), (∀ j, ∑ k ∈ Finset.Iio j, c k ≠ i + 1) →
      (JonesRep.tl r (∑ k, c k) ℓ i).map Complex.ofReal *ᵥ v = 0 := by
  simp [cableSpace, Submodule.mem_iInf, Matrix.toLin'_apply]

/-- **The cabling of a braid that keeps the sizes of the cables preserves the vectors that are
symmetric in each cable.** -/
theorem mulVec_mem_cableSpace {w : List (Fin (n - 1) × Bool)} (hc : ∀ a, c (strandPerm w a) = c a)
    {v : JonesRep.Path r (∑ k, c k) ℓ → ℂ} (hv : v ∈ cableSpace r ℓ c) :
    (cableUnitary r ℓ c w).1 *ᵥ v ∈ cableSpace r ℓ c := by
  rw [mem_cableSpace_iff] at hv ⊢
  intro i hi
  obtain ⟨a, j, hj, rfl⟩ := exists_innerLetter hi
  rw [cableUnitary_eq, mulVec_mulVec,
    tl_mul_of_σ_mul (σ_innerLetter_mul_cableBraid c rfl w (.refl _) a hj), ← mulVec_mulVec,
    hv _ (innerLetter_ne hc a hj), mulVec_zero]

private theorem apply_eq_zero_of_tl {m N : ℕ} (hm : m ≤ N) {v : JonesRep.Path r N ℓ → ℂ}
    (hv : ∀ i : Fin (N - 1), (i : ℕ) + 1 < m → (JonesRep.tl r N ℓ i).map Complex.ofReal *ᵥ v = 0)
    {k : ℕ} (hk : k < m) (p : JonesRep.Path r N ℓ) (h1 : ∀ j ≤ k, p.vertex j = j + 1)
    (h2 : p.vertex (k + 1) = k) : v p = 0 := by
  induction k generalizing p with
  | zero =>
    rw [p.vertex_eq (by omega)] at h2
    exact absurd h2 (p.val_ne_zero _)
  | succ k ih =>
    have h := congrFun (hv ⟨k, by omega⟩ hk) p
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h
    have h3 := h1 k (by omega)
    have h4 := h1 (k + 1) le_rfl
    have h5 : p.vertex k = p.vertex (k + 2) := h3.trans h2.symm
    rw [Finset.sum_eq_single p, JonesRep.tl_diag ⟨k, by omega⟩ _ h5, h3, h4] at h
    · refine (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (div_ne_zero ?_ ?_))
      · rw [← h4, p.vertex_eq (by omega)]
        exact (JonesRep.weight_pos (p.val_ne_zero _) (p.val_lt _)).ne'
      · rw [← h3, p.vertex_eq (by omega)]
        exact (JonesRep.weight_pos (p.val_ne_zero _) (p.val_lt _)).ne'
    · intro q _ hq
      by_cases hpq : ∀ j : Fin (N + 1), (j : ℕ) ≠ k + 1 → p.1 j = q.1 j
      · have hv : ∀ j < N + 1, j ≠ k + 1 → q.vertex j = p.vertex j := fun j hj hjk => by
          rw [q.vertex_eq hj, p.vertex_eq hj, hpq _ hjk]
        rw [ih (by omega) q, mul_zero]
        · intro j hj
          rw [hv j (by omega) (by omega), h1 j (by omega)]
        · have h6 := hv k (by omega) (by omega)
          have h7 := q.step (k := k) (by omega)
          rw [← q.vertex_eq, ← q.vertex_eq, h6, h3] at h7
          refine Nat.succ.inj (h7.resolve_left fun h8 => hq (Subtype.ext (funext fun j => ?_)))
          by_cases hj : (j : ℕ) = k + 1
          · have h9 := h4.trans h8
            rw [p.vertex_eq (by omega), q.vertex_eq (by omega)] at h9
            rw [show j = ⟨k + 1, by omega⟩ from Fin.ext hj]
            exact Fin.ext h9.symm
          · exact (hpq j hj).symm
      · rw [JonesRep.tl, if_neg fun h => hpq h.1, Complex.ofReal_zero, zero_mul]
    · simp

/-- The first cable is a particle of spin `c₀/2`: a vector that is symmetric in each cable is zero
on every walk that does not rise all along the first cable. -/
theorem vertex_eq_of_mem_cableSpace {c : Fin (n + 1) → ℕ} {v : JonesRep.Path r (∑ k, c k) ℓ → ℂ}
    (hv : v ∈ cableSpace r ℓ c) {p : JonesRep.Path r (∑ k, c k) ℓ} (hp : v p ≠ 0) {j : ℕ}
    (hj : j ≤ c 0) : p.vertex j = j + 1 := by
  rw [mem_cableSpace_iff] at hv
  have hc : c 0 ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hv : ∀ i : Fin ((∑ k, c k) - 1), (i : ℕ) + 1 < c 0 →
      (JonesRep.tl r (∑ k, c k) ℓ i).map Complex.ofReal *ᵥ v = 0 := fun i hi =>
    hv i fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · rw [Finset.sum_eq_zero fun k hk => absurd (Finset.mem_Iio.1 hk) (Fin.not_lt_zero k)]
        omega
      · have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Iio.2 (Fin.pos_of_ne_zero hj))
        omega
  have key : ∀ k ≤ c 0, ∀ j ≤ k, p.vertex j = j + 1 := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      obtain rfl : j = 0 := by omega
      rw [p.vertex_eq (by omega)]
      exact p.2.1
    | succ k ih =>
      intro hk j hj
      have ih := ih (by omega)
      rcases Nat.lt_or_ge k j with hj' | hj'
      · obtain rfl : j = k + 1 := by omega
        have h1 := p.step (k := k) (by omega)
        rw [← p.vertex_eq, ← p.vertex_eq, ih k le_rfl] at h1
        refine (h1.resolve_right fun h2 => hp ?_).symm
        exact apply_eq_zero_of_tl hc hv (by omega) p ih (Nat.succ.inj h2)
      · exact ih j hj'
  exact key _ le_rfl j hj

/-- One cable in its symmetric state is a particle of spin `c/2`: it has no other charge. -/
theorem cableSpace_single {c : Fin 1 → ℕ} (h : ℓ ≠ c 0 + 1) : cableSpace r ℓ c = ⊥ := by
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℂ).2 (funext fun p => ?_)
  by_contra hp
  have h1 := vertex_eq_of_mem_cableSpace hv hp le_rfl
  have h2 : (p.1 (Fin.last (∑ k, c k)) : ℕ) = ℓ := p.2.2.1
  rw [← Fin.sum_univ_one c, p.vertex_eq (by omega)] at h1
  exact h (by rw [← h2, ← Fin.sum_univ_one c]; exact h1)

private theorem tl_top {N : ℕ} (i : Fin (N - 1)) : JonesRep.tl r N (N + 1) i = 0 := by
  ext p q
  refine JonesRep.tl_eq_zero_of_vertex_ne i p q fun h => ?_
  have h1 : ∀ j ≤ N, q.vertex j ≤ j + 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [q.vertex_eq (by omega)]
      exact q.2.1.le
    | succ j ih =>
      intro hj
      have := q.step (k := j) (by omega)
      rw [← q.vertex_eq, ← q.vertex_eq] at this
      have := ih (by omega)
      omega
  have h2 : ∀ j ≤ N, N + 1 ≤ q.vertex (N - j) + j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, q.vertex_eq (by omega)]
      exact q.2.2.1.ge
    | succ j ih =>
      intro hj
      have := q.step (k := N - (j + 1)) (by omega)
      rw [← q.vertex_eq, ← q.vertex_eq, show N - (j + 1) + 1 = N - j by omega] at this
      have := ih (by omega)
      omega
  have h3 := h1 i (by omega)
  have h4 := h2 (N - (i + 2)) (by omega)
  rw [show N - (N - ((i : ℕ) + 2)) = i + 2 by omega, ← h] at h4
  omega

/-- On the greatest charge all strands together are in their symmetric state, so that the vectors
are symmetric in each cable. -/
theorem cableSpace_top : cableSpace r (∑ k, c k + 1) c = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [mem_cableSpace_iff]
  intro i _
  rw [tl_top]
  simp

/-- A cable of one strand is a particle of spin `1/2` itself. -/
theorem cableSpace_one (hc : ∀ k, c k ≤ 1) : cableSpace r ℓ c = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [mem_cableSpace_iff]
  intro i hi
  obtain ⟨a, j, hj, -⟩ := exists_innerLetter hi
  have := hc a
  omega

/-- On the greatest charge, where every crossing of two strands is multiplication by `A⁻¹`, the
crossing of two cables of `p` and `q` strands is multiplication by the power `A^(-p q)`. -/
theorem cableUnitary_top (k : Fin (n - 1)) :
    (cableUnitary r (∑ k, c k + 1) c [(k, true)]).1 =
      (JonesRep.kauffmanA r)⁻¹ ^ (c ⟨k, by omega⟩ * c ⟨k + 1, by omega⟩) • 1 := by
  refine (PathModelSanity.sector_word _).trans (Eq.trans (b := (List.replicate
    (c ⟨k, by omega⟩ * c ⟨k + 1, by omega⟩)
    ((JonesRep.kauffmanA r)⁻¹ • (1 : Matrix _ _ ℂ))).prod)
      (congrArg List.prod (List.eq_replicate_iff.2 ⟨?_, ?_⟩)) ?_)
  · simp [labelledCableWord, labelledLetter, Nat.mul_comm (c ⟨k + 1, _⟩)]
  · simp only [labelledCableWord, labelledLetter, List.map_nil, List.append_nil, if_true,
      List.mem_map, List.mem_flatMap]
    rintro _ ⟨_, ⟨a, _, b, _, rfl⟩, rfl⟩
    rw [if_pos rfl, JonesRep.braidMatrix, tl_top]
    simp
  · rw [List.prod_replicate, smul_pow, one_pow]

/-- Two cables of two strands with total charge zero: the vectors symmetric in both cables are the
multiples of the walk `1, 2, 3, 2, 1`, as two particles of spin `1` have one state of charge zero.
-/
theorem mem_cableSpace_two (h : 4 ≤ r) (v : JonesRep.Path r (2 * 2) 1 → ℂ) :
    v ∈ cableSpace r 1 (fun _ : Fin 2 => 2) ↔ v (qubitWalk h fun _ : Fin 1 => false) = 0 := by
  have hd : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (Real.cos_pos_of_mem_Ioo ?_).ne')
    have hr : (4 : ℝ) ≤ r := by exact_mod_cast h
    constructor
    · have : 0 < Real.pi / r := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
  have h0 : ∀ p : JonesRep.Path r (2 * 2) 1, p.vertex 0 = 1 := fun p => by
    rw [p.vertex_eq (by omega)]
    exact p.2.1
  have h4 : ∀ p : JonesRep.Path r (2 * 2) 1, p.vertex 4 = 1 := fun p => by
    rw [p.vertex_eq (by omega)]
    exact p.2.2.1
  have hp : ∀ p : JonesRep.Path r (2 * 2) 1, p.vertex 2 = 1 →
      p = qubitWalk h fun _ : Fin 1 => false := fun p hp => by
    obtain ⟨x, rfl⟩ := SparseEncodingSanity.qubitWalk_surjective_one h p
    have h2 := SparseEncodingSanity.vertex_middle h x 0
    rw [show 4 * ((0 : Fin 1) : ℕ) + 2 = 2 from rfl, hp] at h2
    have hx : x 0 = false := by
      by_contra hx
      simp [hx] at h2
    exact congrArg _ (funext fun j => by rw [Subsingleton.elim j 0, hx])
  have hrow : ∀ (i : Fin (2 * 2 - 1)) (p : JonesRep.Path r (2 * 2) 1), p.vertex i = 1 →
      ((JonesRep.tl r (2 * 2) 1 i).map Complex.ofReal *ᵥ v) p =
        if p.vertex (i + 2) = 1 then ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) * v p else 0 := by
    intro i p hi
    simp only [mulVec, dotProduct, Matrix.map_apply, PathModelSanity.tl_row i hi]
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq.symm]) (by simp)]
    by_cases h2 : p.vertex (i + 2) = 1 <;> simp [h2]
  have hmem : v ∈ cableSpace r 1 (fun _ : Fin 2 => 2) ↔ ∀ i : Fin (2 * 2 - 1), ((i : ℕ) ≠ 1) →
      (JonesRep.tl r (2 * 2) 1 i).map Complex.ofReal *ᵥ v = 0 := by
    refine (mem_cableSpace_iff (c := fun _ : Fin 2 => 2) v).trans
      (forall_congr' fun i => imp_congr ?_ Iff.rfl)
    simp only [Fin.forall_fin_two, Finset.sum_const, Fin.card_Iio, smul_eq_mul]
    norm_num
    omega
  rw [hmem]
  constructor
  · intro hv
    have h1 := congrFun (hv ⟨0, by omega⟩ (by norm_num)) (qubitWalk h fun _ : Fin 1 => false)
    rw [hrow _ _ (h0 _)] at h1
    have h2 : (qubitWalk h fun _ : Fin 1 => false).vertex 2 = 1 :=
      SparseEncodingSanity.vertex_middle h (fun _ : Fin 1 => false) 0
    exact (mul_eq_zero.1 ((if_pos h2).symm.trans h1)).resolve_left hd
  · intro hv i hi
    funext p
    by_cases h2 : p.vertex 2 = 1
    · obtain rfl := hp p h2
      have h1 : (qubitWalk h fun _ : Fin 1 => false).vertex i = 1 := by
        fin_cases i
        · exact h0 _
        · simp at hi
        · exact h2
      rw [hrow i _ h1, hv]
      simp
    · refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left (Complex.ofReal_eq_zero.2 ?_) _
      fin_cases i
      · exact (PathModelSanity.tl_row _ (h0 p) q).trans (if_neg fun h => h2 h.2)
      · simp at hi
      · refine if_neg fun h => h2 ?_
        have h5 : q.vertex 2 = 1 := h.2.trans (h4 q)
        refine Eq.trans ?_ h5
        rw [p.vertex_eq (by omega), q.vertex_eq (by omega), h.1 ⟨2, by omega⟩ (by simp)]

end CabledPathModelSanity

end Published3
