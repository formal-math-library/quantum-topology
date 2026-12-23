/-
Tests for stable translation lengths of graph automorphisms.
-/
import Canon.StandardForms.CurveGraph
import Canon.Lemmas.Geometry.Hyperbolic.Graph.TranslationLength
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for stable translation lengths

The translations of the line, with their values; automorphisms with bounded orbits, of value
zero although they move every vertex; a graph that is not connected; existence, uniqueness,
one vertex sufficing, powers, inverses and the lower bound for every displacement.
-/

namespace StandardForms.CurveGraph.Sanity

open Filter SimpleGraph
open scoped Topology

variable {V : Type*} {G : SimpleGraph V}

/-- The line with the integers as vertices, neighbours differing by one. -/
def line : SimpleGraph ℤ where
  Adj a b := |a - b| = 1
  symm := ⟨fun a b h => by simpa [abs_sub_comm] using h⟩
  loopless := ⟨fun a h => by simp at h⟩

/-- The translation of the line by `m`. -/
def translation (m : ℤ) : line ≃g line where
  toEquiv := Equiv.addRight m
  map_rel_iff' := by intro a b; simp [line]

theorem exists_walk_line (a : ℤ) (n : ℕ) : ∃ p : line.Walk a (a + n), p.length = n := by
  induction n generalizing a with
  | zero => exact ⟨(Walk.nil : line.Walk a a).copy rfl (by simp), by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (a + 1)
    have hadj : line.Adj a (a + 1) := by simp [line]
    exact ⟨(Walk.cons hadj p).copy rfl (by push_cast; ring), by simp [hp]⟩

theorem connected_line : line.Connected := by
  refine ⟨fun a b => ?_⟩
  rcases le_total a b with h | h
  · obtain ⟨p, -⟩ := exists_walk_line a (b - a).toNat
    exact ⟨p.copy rfl (by omega)⟩
  · obtain ⟨p, -⟩ := exists_walk_line b (a - b).toNat
    exact ⟨(p.copy rfl (by omega)).reverse⟩

theorem abs_sub_le_length {a b : ℤ} (p : line.Walk a b) : |a - b| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have h' : |a - b| = 1 := h
    have := abs_sub_le a b c
    simp only [Walk.length_cons]
    push_cast
    linarith

theorem dist_line_zero (a : ℤ) : (line.dist 0 a : ℤ) = |a| := by
  refine le_antisymm ?_ ?_
  · rcases le_total 0 a with h | h
    · obtain ⟨p, hp⟩ := exists_walk_line 0 a.toNat
      have := SimpleGraph.dist_le (p.copy rfl (show (0 : ℤ) + (a.toNat : ℤ) = a by omega))
      rw [Walk.length_copy, hp] at this
      rw [abs_of_nonneg h]
      omega
    · obtain ⟨p, hp⟩ := exists_walk_line a (-a).toNat
      have := SimpleGraph.dist_le (p.copy rfl (show a + ((-a).toNat : ℤ) = 0 by omega))
      rw [Walk.length_copy, hp, SimpleGraph.dist_comm] at this
      rw [abs_of_nonpos h]
      omega
  · obtain ⟨p, hp⟩ := (connected_line 0 a).exists_walk_length_eq_dist
    rw [← hp]
    simpa using abs_sub_le_length p

theorem translation_pow_apply (m : ℤ) (n : ℕ) (a : ℤ) :
    (translation m ^ n) a = a + n * m := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RelIso.mul_apply, ih]
    change a + m + _ = _
    push_cast
    ring

/-- One vertex suffices: all orbits move at the same rate. -/
theorem isStableTranslationLength_iff_exists (hG : G.Connected) (e : G ≃g G) (τ : ℝ) :
    IsStableTranslationLength G e τ ↔
      ∃ v : V, Tendsto (fun n : ℕ => (G.dist v ((e ^ n) v) : ℝ) / n) atTop (𝓝 τ) := by
  obtain ⟨σ, hσ, -, -⟩ := SimpleGraph.exists_translationLength e hG
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => ?_⟩
  · obtain ⟨v⟩ := hG.nonempty
    exact ⟨v, h.2 v⟩
  · rw [tendsto_nhds_unique hv (hσ v)]
    exact ⟨hG, hσ⟩

/-- Every automorphism of a connected graph has a stable translation length. -/
theorem exists_isStableTranslationLength (hG : G.Connected) (e : G ≃g G) :
    ∃ τ, IsStableTranslationLength G e τ := by
  obtain ⟨σ, hσ, -, -⟩ := SimpleGraph.exists_translationLength e hG
  exact ⟨σ, hG, hσ⟩

/-- There is at most one. -/
theorem isStableTranslationLength_unique {e : G ≃g G} {σ τ : ℝ}
    (hσ : IsStableTranslationLength G e σ) (hτ : IsStableTranslationLength G e τ) : σ = τ := by
  obtain ⟨v⟩ := hσ.1.nonempty
  exact tendsto_nhds_unique (hσ.2 v) (hτ.2 v)

/-- It is not negative and bounds every displacement by an integer power. -/
theorem mul_abs_le_dist {e : G ≃g G} {τ : ℝ} (h : IsStableTranslationLength G e τ) (v : V)
    (k : ℤ) : 0 ≤ τ ∧ τ * |(k : ℝ)| ≤ G.dist v ((e ^ k) v) := by
  obtain ⟨σ, hσ, hle, -⟩ := SimpleGraph.exists_translationLength e h.1
  rw [isStableTranslationLength_unique h ⟨h.1, hσ⟩]
  exact ⟨ge_of_tendsto' (hσ v) fun n => by positivity, hle v k⟩

/-- Value: the translation of the line by `m` has stable translation length `|m|`. -/
theorem isStableTranslationLength_translation (m : ℤ) :
    IsStableTranslationLength line (translation m) |(m : ℝ)| := by
  rw [isStableTranslationLength_iff_exists connected_line]
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (line.dist 0 ((translation m ^ n) 0) : ℤ) = (n : ℤ) * |m| := by
    rw [translation_pow_apply, zero_add, dist_line_zero, abs_mul, Nat.abs_cast]
  have h' : (line.dist 0 ((translation m ^ n) 0) : ℝ) = (n : ℝ) * |(m : ℝ)| := by
    have := congrArg (fun x : ℤ => (x : ℝ)) h
    push_cast at this
    exact this
  rw [h']
  field_simp

/-- Value: the translation by two has value two, and not one. -/
theorem isStableTranslationLength_translation_two_iff (τ : ℝ) :
    IsStableTranslationLength line (translation 2) τ ↔ τ = 2 := by
  have h := isStableTranslationLength_translation 2
  norm_num at h
  exact ⟨fun hτ => isStableTranslationLength_unique hτ h, fun hτ => hτ ▸ h⟩

/-- Some automorphism of a graph has value two, so the value is not always zero. -/
theorem exists_isStableTranslationLength_two :
    ∃ (H : SimpleGraph ℤ) (e : H ≃g H), IsStableTranslationLength H e 2 :=
  ⟨line, translation 2, (isStableTranslationLength_translation_two_iff 2).2 rfl⟩

/-- An automorphism with bounded orbits has value zero. -/
theorem isStableTranslationLength_zero_of_dist_le (hG : G.Connected) (e : G ≃g G) (B : ℕ)
    (hB : ∀ v w : V, G.dist v w ≤ B) : IsStableTranslationLength G e 0 :=
  ⟨hG, fun v => squeeze_zero (fun n => by positivity)
    (fun n => by gcongr; exact_mod_cast hB v _) (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ))⟩

/-- Value: the identity of a connected graph has value zero, also when the graph is unbounded. -/
theorem isStableTranslationLength_one (hG : G.Connected) :
    IsStableTranslationLength G 1 0 :=
  ⟨hG, fun v => by simp⟩

/-- Value: exchanging the two ends of an edge moves each vertex by one and has value zero. -/
theorem isStableTranslationLength_swap :
    IsStableTranslationLength (⊤ : SimpleGraph Bool)
        (Iso.completeGraph (Equiv.swap true false)) 0 ∧
      ¬ IsStableTranslationLength (⊤ : SimpleGraph Bool)
        (Iso.completeGraph (Equiv.swap true false)) 1 := by
  have h : IsStableTranslationLength (⊤ : SimpleGraph Bool)
      (Iso.completeGraph (Equiv.swap true false)) 0 :=
    isStableTranslationLength_zero_of_dist_le SimpleGraph.connected_top _ 1 fun v w => by
      rw [SimpleGraph.dist_top]
      split_ifs <;> omega
  exact ⟨h, fun h1 => one_ne_zero (isStableTranslationLength_unique h1 h)⟩

/-- A graph that is not connected has none. -/
theorem not_isStableTranslationLength_bot (τ : ℝ) :
    ¬ IsStableTranslationLength (⊥ : SimpleGraph Bool) (1 : _ ≃g _) τ := by
  rintro ⟨h, -⟩
  exact absurd (SimpleGraph.reachable_bot.1 (h true false)) (by decide)

/-- An automorphism and its inverse have the same value. -/
theorem isStableTranslationLength_inv {e : G ≃g G} {τ : ℝ}
    (h : IsStableTranslationLength G e τ) : IsStableTranslationLength G e⁻¹ τ := by
  refine ⟨h.1, fun v => (h.2 v).congr fun n => ?_⟩
  have h1 := SimpleGraph.dist_zpow_zpow e h.1 v (-(n : ℤ)) 0
  rw [zpow_zero, RelIso.one_apply, sub_neg_eq_add, zero_add, zpow_neg, zpow_natCast,
    SimpleGraph.dist_comm] at h1
  rw [inv_pow, h1]

/-- The `j`-th power has `j` times the value. -/
theorem isStableTranslationLength_pow {e : G ≃g G} {τ : ℝ}
    (h : IsStableTranslationLength G e τ) (j : ℕ) (hj : 0 < j) :
    IsStableTranslationLength G (e ^ j) (j * τ) := by
  refine ⟨h.1, fun v => ?_⟩
  refine (((h.2 v).comp (tendsto_id.const_mul_atTop' hj)).const_mul (j : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, id_eq, ← pow_mul, Nat.cast_mul]
  field_simp

/-- The line with chords of length two. -/
def squareLine : SimpleGraph ℤ where
  Adj a b := |a - b| = 1 ∨ |a - b| = 2
  symm := ⟨fun a b h => by rwa [abs_sub_comm b a]⟩
  loopless := ⟨fun a h => by simp at h⟩

/-- The translation of the line with chords by one. -/
def squareTranslation : squareLine ≃g squareLine where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by intro a b; simp [squareLine]

theorem squareTranslation_pow_apply (n : ℕ) (a : ℤ) : (squareTranslation ^ n) a = a + n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RelIso.mul_apply, ih]
    change a + 1 + _ = _
    push_cast
    ring

theorem exists_walk_squareLine (a : ℤ) (k : ℕ) :
    ∃ p : squareLine.Walk a (a + 2 * k), p.length = k := by
  induction k generalizing a with
  | zero => exact ⟨(Walk.nil : squareLine.Walk a a).copy rfl (by simp), by simp⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (a + 2)
    have hadj : squareLine.Adj a (a + 2) := Or.inr (by simp)
    exact ⟨(Walk.cons hadj p).copy rfl (by push_cast; ring), by simp [hp]⟩

theorem abs_sub_le_two_mul_length {a b : ℤ} (p : squareLine.Walk a b) :
    |a - b| ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have h' : |a - b| ≤ 2 := by rcases h with h | h <;> omega
    have := abs_sub_le a b c
    simp only [Walk.length_cons]
    push_cast
    linarith

/-- Value: the translation by one of the line with chords of length two has value one half, so
values need not be integers. -/
theorem isStableTranslationLength_squareTranslation :
    IsStableTranslationLength squareLine squareTranslation (1 / 2) := by
  have hconn : squareLine.Connected :=
    connected_line.mono fun a b h => Or.inl h
  rw [isStableTranslationLength_iff_exists hconn]
  refine ⟨0, ?_⟩
  have hlow : ∀ n : ℕ, (n : ℝ) ≤ 2 * squareLine.dist 0 ((squareTranslation ^ n) 0) := fun n => by
    rw [squareTranslation_pow_apply, zero_add]
    obtain ⟨p, hp⟩ := (hconn 0 (n : ℤ)).exists_walk_length_eq_dist
    have h := abs_sub_le_two_mul_length p
    rw [hp, zero_sub, abs_neg, Nat.abs_cast] at h
    exact_mod_cast h
  have hup : ∀ n : ℕ,
      2 * (squareLine.dist 0 ((squareTranslation ^ n) 0) : ℝ) ≤ n + 1 := fun n => by
    rw [squareTranslation_pow_apply, zero_add]
    have key : 2 * squareLine.dist 0 (n : ℤ) ≤ n + 1 := by
      obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
      · obtain ⟨p, hp⟩ := exists_walk_squareLine 0 k
        have := SimpleGraph.dist_le
          (p.copy rfl (show (0 : ℤ) + 2 * k = ((2 * k : ℕ) : ℤ) by simp))
        rw [Walk.length_copy, hp] at this
        omega
      · obtain ⟨p, hp⟩ := exists_walk_squareLine 1 k
        have hadj : squareLine.Adj 0 1 := Or.inl (by simp)
        have := SimpleGraph.dist_le ((Walk.cons hadj p).copy rfl
          (show (1 : ℤ) + 2 * k = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring))
        rw [Walk.length_copy, Walk.length_cons, hp] at this
        omega
    exact_mod_cast key
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (1 / 2 : ℝ)) (h := fun n : ℕ => 1 / 2 + 1 / (n : ℝ)) tendsto_const_nhds
    (by simpa only [add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add (1 / 2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    linarith [hlow n]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, one_div (n : ℝ), inv_mul_cancel₀ hn'.ne']
    linarith [hup n]

end StandardForms.CurveGraph.Sanity
