import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.RankMap
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.Separation
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.RoundedPath

/-!
# Samples of angles and their lattice coordinates

An angle along finitely many closed curves is sampled at equidistant times, in general position.
The lattice coordinates of the samples keep their order, so a window of samples that lies to one
side of another one gives coordinates to the same side.
-/

noncomputable section

open Real Set

namespace Canon.Skein.Torus.Lattice

/-- Whole periods add turns. -/
lemma apply_add_int {f : ℝ → ℝ} {a : ℤ} (hf : ∀ t, f (t + 1) = f t + a * (2 * π)) (t : ℝ) (q : ℤ) :
    f (t + q) = f t + (q * a : ℤ) * (2 * π) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ j hj =>
    rw [show t + ((j + 1 : ℤ) : ℝ) = t + j + 1 by push_cast; ring, hf,
      show t + (j : ℝ) = t + ((j : ℤ) : ℝ) by push_cast; rfl, hj]
    push_cast; ring
  | pred j hj =>
    have := hf (t + ((-j - 1 : ℤ) : ℝ))
    rw [show t + ((-(j : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-j : ℤ) : ℝ) by push_cast; ring, hj] at this
    push_cast at this ⊢
    linarith

/-- Samples of finitely many angle functions at the times `k / m`, moved by less than `η` so that
they are distinct modulo turns and avoid `π`, and repeat with the functions; together with a
finite set of angles of which they are translates. -/
lemma exists_samples {n m : ℕ} (hm : 0 < m) (f : Fin n → ℝ → ℝ) (a : Fin n → ℤ)
    (hf : ∀ i t, f i (t + 1) = f i t + a i * (2 * π)) {η : ℝ} (hη : 0 < η) :
    ∃ (X : Fin n → ℤ → ℝ) (S : Finset ℝ), S.card ≤ n * m ∧ (∀ i k, IsMarkedAngle S (X i k)) ∧
      (∀ i k, X i (k + m) = X i k + a i * (2 * π)) ∧ (∀ i k, |X i k - f i (k / m)| < η) ∧
      (∀ i k (j : ℤ), X i k ≠ π + j * (2 * π)) ∧
      ∀ i i' k k' (j : ℤ), X i k = X i' k' + j * (2 * π) → i = i' ∧ (m : ℤ) ∣ k - k' := by
  classical
  obtain ⟨b, hb, hbπ, hbinj⟩ := exists_generic_angles
    (fun p : Fin n × Fin m => f p.1 ((p.2 : ℕ) / m)) hη
  have hmne : (m : ℤ) ≠ 0 := by omega
  let r : ℤ → Fin m := fun k => ⟨(k % m).toNat, by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
    omega⟩
  have hr : ∀ k, ((r k : ℕ) : ℤ) = k % m := fun k => Int.toNat_of_nonneg (Int.emod_nonneg k hmne)
  refine ⟨fun i k => b (i, r k) + (k / (m : ℤ) * a i : ℤ) * (2 * π),
    Finset.univ.image b, ?_, fun i k => ⟨_, Finset.mem_image_of_mem b (Finset.mem_univ _), _, rfl⟩,
    fun i k => ?_, fun i k => ?_, fun i k j h => ?_, fun i i' k k' j h => ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · have e : r (k + m) = r k := Fin.ext (by
      have h1 := hr (k + m); have h2 := hr k
      rw [Int.add_emod_right] at h1
      omega)
    dsimp only
    rw [e, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hmne]
    push_cast; ring
  · have hk := Int.emod_add_mul_ediv k m
    have e : (k : ℝ) / m = ((r k : ℕ) : ℝ) / m + ((k / (m : ℤ) : ℤ) : ℝ) := by
      rw [div_add' _ _ _ (by exact_mod_cast hm.ne'), div_left_inj' (by exact_mod_cast hm.ne')]
      have : ((r k : ℕ) : ℤ) + k / (m : ℤ) * m = k := by rw [hr]; linarith
      exact_mod_cast this.symm
    rw [e, apply_add_int (hf i), add_sub_add_right_eq_sub]
    exact hb (i, r k)
  · refine hbπ (i, r k) (j - k / (m : ℤ) * a i) ?_
    push_cast
    push_cast at h
    linarith
  · have e := hbinj (i, r k) (i', r k') (j + k' / (m : ℤ) * a i' - k / (m : ℤ) * a i) (by
      push_cast; push_cast at h; linarith)
    simp only [Prod.mk.injEq] at e
    refine ⟨e.1, Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_)⟩
    rw [← hr k, ← hr k', e.2]

variable {N : ℕ} {S : Finset ℝ} {M : ℕ}

/-- A window of marked angles that lies below another one, up to turns, has coordinates below
those of the other, so curves bounded by the two windows are as far apart. -/
lemma lt_of_windows (hN : N = 2 * M + 1) (hM : S.card ≤ 2 * M) {I I' : Finset ℤ} (hI : I.Nonempty)
    {X X' : ℤ → ℝ} (hX' : ∀ l ∈ I', IsMarkedAngle S (X' l)) {j : ℤ}
    (h : ∀ l ∈ I, ∀ l' ∈ I', X l < X' l' + j * (2 * π)) {p p' : ℝ}
    (hp : ∀ c : ℤ, (∀ l ∈ I, latticeCoord S M (X l) ≤ c) → p ≤ Mosaic.scale N * c)
    (hp' : ∀ c : ℤ, (∀ l ∈ I', c ≤ latticeCoord S M (X' l)) → Mosaic.scale N * c ≤ p') :
    p < p' + j * (2 * π) := by
  subst hN
  set c := I.sup' hI fun l => latticeCoord S M (X l)
  have h1 := hp c fun l hl => Finset.le_sup' (fun l => latticeCoord S M (X l)) hl
  have h2 := hp' (c + 1 - j * (2 * M + 1 : ℕ)) fun l' hl' => by
    obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_sup' hI fun l => latticeCoord S M (X l)
    have := latticeCoord_lt (M := M) ((hX' l' hl').add_turns j) (h l hl l' hl')
    rw [latticeCoord_add_turns hM] at this
    show c + 1 - _ ≤ _
    rw [show c = _ from e]
    omega
  have hs : 0 < Mosaic.scale (2 * M + 1) := by unfold Mosaic.scale; positivity
  have he : Mosaic.scale (2 * M + 1) * ((2 * M + 1 : ℕ) : ℝ) = 2 * π := by
    unfold Mosaic.scale
    field_simp
  push_cast at h2 he
  have : Mosaic.scale (2 * M + 1) * ((c : ℝ) + 1 - j * (2 * M + 1)) =
      Mosaic.scale (2 * M + 1) * c + Mosaic.scale (2 * M + 1) - j * (2 * π) := by
    linear_combination -(j : ℝ) * he
  linarith

/-- A window of angles below `π`, up to turns, gives coordinates below the centre. -/
lemma lt_pi_of_window (hN : N = 2 * M + 1) (hM : S.card ≤ 2 * M) {I : Finset ℤ} (hI : I.Nonempty)
    {X : ℤ → ℝ} {j : ℤ} (h : ∀ l ∈ I, X l < π + j * (2 * π)) {p : ℝ}
    (hp : ∀ c : ℤ, (∀ l ∈ I, latticeCoord S M (X l) ≤ c) → p ≤ Mosaic.scale N * c) :
    p < π + j * (2 * π) := by
  subst hN
  set c := I.sup' hI fun l => latticeCoord S M (X l)
  have h1 := hp c fun l hl => Finset.le_sup' (fun l => latticeCoord S M (X l)) hl
  obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_sup' hI fun l => latticeCoord S M (X l)
  have h2 : c < (M : ℤ) + j * (2 * M + 1 : ℕ) := by
    rw [show c = _ from e]; exact latticeCoord_lt_centre hM (h l hl)
  have h3 : (c : ℝ) + 1 ≤ (M : ℝ) + j * (2 * M + 1 : ℕ) := by exact_mod_cast h2
  have hs : 0 < Mosaic.scale (2 * M + 1) := by unfold Mosaic.scale; positivity
  have he : Mosaic.scale (2 * M + 1) * ((2 * M + 1 : ℕ) : ℝ) = 2 * π := by
    unfold Mosaic.scale
    field_simp
  push_cast at h3 he
  have h4 := mul_le_mul_of_nonneg_left h3 hs.le
  have : Mosaic.scale (2 * M + 1) * ((M : ℝ) + j * (2 * M + 1)) =
      π - Mosaic.scale (2 * M + 1) / 2 + j * (2 * π) := by
    linear_combination ((1 / 2 : ℝ) + j) * he
  linarith

/-- A window of marked angles above `π`, up to turns, gives coordinates above the centre. -/
lemma pi_lt_of_window (hN : N = 2 * M + 1) (hM : S.card ≤ 2 * M) {I : Finset ℤ} (hI : I.Nonempty)
    {X : ℤ → ℝ} (hX : ∀ l ∈ I, IsMarkedAngle S (X l)) {j : ℤ}
    (h : ∀ l ∈ I, π + j * (2 * π) < X l) {p : ℝ}
    (hp : ∀ c : ℤ, (∀ l ∈ I, c ≤ latticeCoord S M (X l)) → Mosaic.scale N * c ≤ p) :
    π + j * (2 * π) < p := by
  subst hN
  set c := I.inf' hI fun l => latticeCoord S M (X l)
  have h1 := hp c fun l hl => Finset.inf'_le (fun l => latticeCoord S M (X l)) hl
  obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_inf' hI fun l => latticeCoord S M (X l)
  have h2 : (M : ℤ) + j * (2 * M + 1 : ℕ) < c := by
    rw [show c = _ from e]; exact centre_lt_latticeCoord hM (hX l hl) (h l hl)
  have h3 : (M : ℝ) + j * (2 * M + 1 : ℕ) + 1 ≤ c := by exact_mod_cast h2
  have hs : 0 < Mosaic.scale (2 * M + 1) := by unfold Mosaic.scale; positivity
  have he : Mosaic.scale (2 * M + 1) * ((2 * M + 1 : ℕ) : ℝ) = 2 * π := by
    unfold Mosaic.scale
    field_simp
  push_cast at h3 he
  have h4 := mul_le_mul_of_nonneg_left h3 hs.le
  have : Mosaic.scale (2 * M + 1) * ((M : ℝ) + j * (2 * M + 1) + 1) =
      π + Mosaic.scale (2 * M + 1) / 2 + j * (2 * π) := by
    linear_combination ((1 / 2 : ℝ) + j) * he
  linarith

end Canon.Skein.Torus.Lattice

end
