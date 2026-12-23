/-
Diffeomorphisms of the plane which move clusters of round holes along the real axis.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Swap
import Canon.Lemmas.PlanarDomain.Diffeo.Symmetric

/-!
# Moving clusters of holes

The holes of a planar surface lie about the slots `0, δ, 2δ, …` of the real axis, for a small
scale `δ`.  The surface glued from a pair of pants and two planar surfaces on its legs has two such
clusters, about `-1 / 4` and `1 / 4`.  A diffeomorphism of the plane which commutes with
conjugation moves the two clusters next to each other.

## Main definitions

* `PlanarBook.IsRealDiffeo R F`: the diffeomorphism `F` commutes with conjugation and fixes the
  points of norm at least `R`.
* `PlanarBook.slotDisc N`: a disc about the slots `0, …, N - 1`.
* `PlanarBook.IsSlotMap N G`: the map `G` of the plane is injective and fixes the points outside.

## Main results

* `PlanarBook.exists_gather`: moving two clusters next to each other.
-/

open Set Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

open PlaneDiffeo

/-- An orientation-preserving diffeomorphism of the plane which commutes with conjugation and fixes
the points of norm at least `R`. -/
structure IsRealDiffeo (R : ℝ) (F : ℂ ≃ₜ ℂ) : Prop where
  /-- The map is an orientation-preserving diffeomorphism. -/
  isOrientedDiffeo : IsOrientedDiffeo F
  /-- The map commutes with conjugation. -/
  conj_eq : ∀ z, F (conj z) = conj (F z)
  /-- The map fixes the points far from the origin. -/
  eq_of_le : ∀ z, R ≤ ‖z‖ → F z = z

/-- The identity is such a diffeomorphism. -/
theorem IsRealDiffeo.refl (R : ℝ) : IsRealDiffeo R (Homeomorph.refl ℂ) :=
  ⟨IsOrientedDiffeo.refl, fun _ => rfl, fun _ _ => rfl⟩

/-- Such diffeomorphisms compose. -/
theorem IsRealDiffeo.trans {R : ℝ} {F G : ℂ ≃ₜ ℂ} (hF : IsRealDiffeo R F)
    (hG : IsRealDiffeo R G) : IsRealDiffeo R (F.trans G) :=
  ⟨hF.1.trans hG.1, fun z => (congrArg G (hF.2 z)).trans (hG.2 _),
    fun z hz => (congrArg G (hF.3 z hz)).trans (hG.3 z hz)⟩

/-- **Sliding a disc along the real axis.**  The points to the left of the way, to its right and far
from the origin do not move. -/
theorem exists_slide (a v : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {S : ℝ}
    (ha : |a| + R ≤ S) (hav : |a + v| + R ≤ S) :
    ∃ F : ℂ ≃ₜ ℂ, IsRealDiffeo S F ∧ (∀ z, ‖z - (a : ℂ)‖ ≤ r → F z = z + (v : ℂ)) ∧
      (∀ z : ℂ, z.re + R ≤ a → z.re + R ≤ a + v → F z = z) ∧
      ∀ z : ℂ, a + R ≤ z.re → a + v + R ≤ z.re → F z = z := by
  obtain ⟨F, hF, ht, hi, hc⟩ := exists_isOrientedDiffeo_translate_real a v hr hrR
  refine ⟨F, ⟨hF, hc, fun z hz => hi z fun t ht => le_dist_of_norm (x := S - R) (y := 0)
    (by linarith) ?_ (by simp)⟩, ht, fun z h h' => hi z fun t ht => le_dist_of_le_abs_re ?_,
    fun z h h' => hi z fun t ht => le_dist_of_le_abs_re ?_⟩
  · have h₁ := abs_le.1 (show |a| ≤ S - R by linarith)
    have h₂ := abs_le.1 (show |a + v| ≤ S - R by linarith)
    rw [Complex.ofReal_re, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [Complex.ofReal_re, le_abs]
    right
    nlinarith [ht.1, ht.2]
  · rw [Complex.ofReal_re, le_abs]
    left
    nlinarith [ht.1, ht.2]

/-- The closed disc about the slots `0, …, N - 1` of the real axis, of radius `N / 2 - 1 / 8`. -/
def slotDisc (N : ℕ) : Set ℂ :=
  Metric.closedBall ((((N : ℝ) - 1) / 2 : ℝ) : ℂ) (N / 2 - 1 / 8)

/-- The points of the disc about the slots in coordinates. -/
theorem mem_slotDisc {N : ℕ} {p : ℂ} :
    p ∈ slotDisc N ↔ ‖p - ((((N : ℝ) - 1) / 2 : ℝ) : ℂ)‖ ≤ N / 2 - 1 / 8 :=
  mem_closedBall_iff_norm

/-- The real parts of the points of the disc about the slots. -/
theorem re_of_mem_slotDisc {N : ℕ} {p : ℂ} (h : p ∈ slotDisc N) :
    -(3 / 8) ≤ p.re ∧ p.re ≤ N - 5 / 8 := by
  have h' := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_slotDisc.1 h))
  rw [Complex.sub_re, Complex.ofReal_re] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- Without slots the disc is empty. -/
theorem notMem_slotDisc_zero (p : ℂ) : p ∉ slotDisc 0 := fun h => by
  have := re_of_mem_slotDisc h
  norm_num at this
  linarith

/-- The discs about the slots lie in the disc about all slots. -/
theorem mem_slotDisc_of_near {N k : ℕ} (hk : k < N) {p : ℂ} (h : ‖p - k‖ ≤ 3 / 8) :
    p ∈ slotDisc N := by
  have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have h₀ : (0 : ℝ) ≤ k := k.cast_nonneg
  have h₁ : ‖(k : ℂ) - ((((N : ℝ) - 1) / 2 : ℝ) : ℂ)‖ ≤ (N - 1) / 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  rw [mem_slotDisc, ← sub_add_sub_cancel p (k : ℂ)]
  linarith [norm_add_le (p - k) ((k : ℂ) - ((((N : ℝ) - 1) / 2 : ℝ) : ℂ))]

/-- An injective map of the plane which fixes the points outside the disc about the slots
`0, …, N - 1`. -/
structure IsSlotMap (N : ℕ) (G : ℂ → ℂ) : Prop where
  /-- The map is injective. -/
  injective : Function.Injective G
  /-- The map fixes the points outside the disc about the slots. -/
  eq_of_notMem : ∀ p ∉ slotDisc N, G p = p

/-- The identity is such a map. -/
theorem isSlotMap_id (N : ℕ) : IsSlotMap N id :=
  ⟨Function.injective_id, fun _ _ => rfl⟩

/-- Such a map keeps the disc about the slots. -/
theorem IsSlotMap.mem {N : ℕ} {G : ℂ → ℂ} (h : IsSlotMap N G) {p : ℂ} (hp : p ∈ slotDisc N) :
    G p ∈ slotDisc N := by
  by_contra hcon
  rw [h.injective (h.eq_of_notMem _ hcon)] at hcon
  exact hcon hp

/-- **Moving two clusters next to each other.**  For small `δ` a diffeomorphism which commutes with
conjugation carries the disc about the slots `0, …, N₁ - 1` from `-1 / 4` to the origin and the disc
about the slots `0, …, N₂ - 1` from `1 / 4` to the place after it. -/
theorem exists_gather (N₁ N₂ : ℕ) {δ : ℝ} (hδ : 0 < δ) (hN : δ * (N₁ + N₂) ≤ 1 / 16) :
    ∃ B : ℂ ≃ₜ ℂ, IsRealDiffeo (1 / 2) B ∧
      (∀ p ∈ slotDisc N₁, B (-1 / 4 + δ * p) = δ * p) ∧
      ∀ p ∈ slotDisc N₂, B (1 / 4 + δ * p) = δ * (N₁ + p) := by
  have h₁ : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  have h₂ : (0 : ℝ) ≤ N₂ := N₂.cast_nonneg
  have key : ∀ {N : ℕ} {p : ℂ} (c : ℝ), p ∈ slotDisc N →
      ‖(c : ℂ) + δ * p - ((c + δ * ((N - 1) / 2) : ℝ) : ℂ)‖ ≤ δ * (N / 2 - 1 / 8) :=
    fun {N p} c hp => by
      rw [show (c : ℂ) + δ * p - ((c + δ * ((N - 1) / 2) : ℝ) : ℂ) =
        δ * (p - ((((N : ℝ) - 1) / 2 : ℝ) : ℂ)) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ.le]
      exact mul_le_mul_of_nonneg_left (mem_slotDisc.1 hp) hδ.le
  have hpos : ∀ {N : ℕ}, 0 < N → (1 : ℝ) ≤ N := fun h => by exact_mod_cast h
  obtain ⟨F, hF, hF₁, hF₂⟩ : ∃ F : ℂ ≃ₜ ℂ, IsRealDiffeo (1 / 2) F ∧
      (∀ p ∈ slotDisc N₁, F (-1 / 4 + δ * p) = δ * p) ∧ ∀ z : ℂ, 1 / 8 ≤ z.re → F z = z := by
    rcases Nat.eq_zero_or_pos N₁ with rfl | h
    · exact ⟨_, IsRealDiffeo.refl _, fun p hp => (notMem_slotDisc_zero p hp).elim, fun _ _ => rfl⟩
    have h := hpos h
    obtain ⟨F, hF, hFt, -, hFr⟩ := exists_slide (-1 / 4 + δ * ((N₁ - 1) / 2)) (1 / 4)
      (r := δ * (N₁ / 2 - 1 / 8)) (R := δ * (N₁ / 2)) (by nlinarith) (by nlinarith) (S := 1 / 2)
      (by linarith [show |-1 / 4 + δ * (((N₁ : ℝ) - 1) / 2)| ≤ 3 / 8 from
        abs_le.2 ⟨by nlinarith, by nlinarith⟩, show δ * ((N₁ : ℝ) / 2) ≤ 1 / 8 by nlinarith])
      (by linarith [show |-1 / 4 + δ * (((N₁ : ℝ) - 1) / 2) + 1 / 4| ≤ 3 / 8 from
        abs_le.2 ⟨by nlinarith, by nlinarith⟩, show δ * ((N₁ : ℝ) / 2) ≤ 1 / 8 by nlinarith])
    refine ⟨F, hF, fun p hp => ?_, fun z hz => hFr z (by nlinarith) (by nlinarith)⟩
    have h := key (-1 / 4) hp
    push_cast at h hFt
    rw [hFt _ h]
    ring
  obtain ⟨G, hG, hG₁, hG₂⟩ : ∃ G : ℂ ≃ₜ ℂ, IsRealDiffeo (1 / 2) G ∧
      (∀ p ∈ slotDisc N₂, G (1 / 4 + δ * p) = δ * (N₁ + p)) ∧
      ∀ z : ℂ, z.re ≤ δ * (N₁ - 5 / 8) → G z = z := by
    rcases Nat.eq_zero_or_pos N₂ with rfl | h
    · exact ⟨_, IsRealDiffeo.refl _, fun p hp => (notMem_slotDisc_zero p hp).elim, fun _ _ => rfl⟩
    have h := hpos h
    obtain ⟨G, hG, hGt, hGl, -⟩ := exists_slide (1 / 4 + δ * ((N₂ - 1) / 2)) (δ * N₁ - 1 / 4)
      (r := δ * (N₂ / 2 - 1 / 8)) (R := δ * (N₂ / 2)) (by nlinarith) (by nlinarith) (S := 1 / 2)
      (by linarith [show |1 / 4 + δ * (((N₂ : ℝ) - 1) / 2)| ≤ 3 / 8 from
        abs_le.2 ⟨by nlinarith, by nlinarith⟩, show δ * ((N₂ : ℝ) / 2) ≤ 1 / 8 by nlinarith])
      (by linarith [show |1 / 4 + δ * (((N₂ : ℝ) - 1) / 2) + (δ * N₁ - 1 / 4)| ≤ 3 / 8 from
        abs_le.2 ⟨by nlinarith, by nlinarith⟩, show δ * ((N₂ : ℝ) / 2) ≤ 1 / 8 by nlinarith])
    refine ⟨G, hG, fun p hp => ?_, fun z hz => hGl z (by nlinarith) (by nlinarith)⟩
    have h := key (1 / 4) hp
    push_cast at h hGt
    rw [hGt _ h]
    ring
  refine ⟨F.trans G, hF.trans hG, fun p hp => ?_, fun p hp => ?_⟩ <;>
    have hp' := re_of_mem_slotDisc hp
  · rw [Homeomorph.trans_apply, hF₁ p hp, hG₂]
    rw [Complex.re_ofReal_mul]
    nlinarith
  · rw [Homeomorph.trans_apply, hF₂, hG₁ p hp]
    rw [Complex.add_re, Complex.re_ofReal_mul]
    norm_num
    nlinarith

end FurtherProofs.PlanarBook
