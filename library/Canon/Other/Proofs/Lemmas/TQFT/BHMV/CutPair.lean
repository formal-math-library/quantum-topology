import Canon.Other.Proofs.Lemmas.Skein.Threading.LoopTube
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopStacks

/-!
# The neighbourhood of a cut and the loops round it

Near the plane of the cut through a hole a compact part of the handlebodies lies over the middle of
a small square of a cut shape, so loops of at least a quarter of the size of the shape miss it,
also while their sizes change.

## Main results

* `Canon.BHMVPlanar.EnclosesNear.notMem_of_blend`
* `Canon.BHMVPlanar.notMem_nearHole_of_mem_cutPlane`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)

variable {genera : List ℕ}

lemma isOrientationPreserving_turnAxes :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) turnAxes := fun p => by
  rw [Skein.Closure.differential_eq_fderiv, turnAxes.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

variable (k : Fin genera.length) (j : Fin genera[k])

/-- The part of the slab of a handlebody over the first coordinates of a longitude. -/
def nearHole : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0 - holeX k j| ≤ 5 / 4 ∧ x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1}

/-- The middle square of half-width `a` of a shape covers the cuts of a set by all the planes at
distance at most `ε` from that of the hole. -/
def EnclosesNear (S : LoopShape) (a ε : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ D, |x 0 - holeX k j| ≤ ε → 1 < x 1 → x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
    x 1 ∈ Ioo (S.fst (-a)) (S.fst a) ∧ x 2 ∈ Ioo (S.snd (-a)) (S.snd a)

variable {k j}

/-- The cut through another hole is away from a hole. -/
lemma notMem_nearHole_of_mem_cutPlane {q : (k : Fin genera.length) × Fin genera[k]}
    (hq : q ≠ ⟨k, j⟩) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cutPlane q.1 q.2) :
    x ∉ nearHole k j := by
  rintro ⟨h0, h2⟩
  obtain ⟨k', j'⟩ := q
  obtain ⟨e0, -, e2⟩ := hx
  simp only at e0 e2
  have hk : (k' : ℕ) = (k : ℕ) := by
    have a : (2 * (k' : ℕ) : ℝ) < 2 * (k : ℕ) + 1 := by linarith [e2.1, h2.2]
    have b : (2 * (k : ℕ) : ℝ) < 2 * (k' : ℕ) + 1 := by linarith [h2.1, e2.2]
    have a' : 2 * (k' : ℕ) < 2 * (k : ℕ) + 1 := by exact_mod_cast a
    have b' : 2 * (k : ℕ) < 2 * (k' : ℕ) + 1 := by exact_mod_cast b
    omega
  obtain rfl : k' = k := Fin.ext hk
  refine hq (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  by_contra hne
  rw [e0, abs_le] at h0
  simp only [holeX] at h0
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := mod_cast h
    linarith
  · have : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := mod_cast h
    linarith

lemma EnclosesNear.mono {S : LoopShape} {a ε : ℝ} {D D' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : EnclosesNear k j S a ε D') (hD : D ⊆ D') : EnclosesNear k j S a ε D :=
  fun x hx => h x (hD hx)

/-- A loop of at least a quarter of the size of the shape, or one on the way between two such
sizes, misses a set enclosed by a small middle square. -/
lemma EnclosesNear.notMem_of_blend {S : LoopShape} (hS : IsCutShape k j S) {a ε : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : EnclosesNear k j S a ε D)
    {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (har : 2 * a ^ 2 ≤ r ^ 2)
    (har' : 2 * a ^ 2 ≤ r' ^ 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (hst : s ^ 2 + t ^ 2 = 1) {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0 - holeX k j| ≤ ε)
    (h1 : p 1 = (1 - u) * S.fst (r * s) + u * S.fst (r' * s))
    (h2 : p 2 = (1 - u) * S.snd (r * t) + u * S.snd (r' * t)) : p ∉ D := by
  intro hp
  have hs : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have ht : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hmem : ∀ {r x : ℝ}, r ∈ Icc (0 : ℝ) 1 → x ∈ Icc (-1 : ℝ) 1 → r * x ∈ Icc (-1 : ℝ) 1 :=
    fun hr hx => ⟨by nlinarith [hr.1, hr.2, hx.1], by nlinarith [hr.1, hr.2, hx.2]⟩
  have hu0 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hp1 : 1 < p 1 := h1 ▸ convex_Ioi (1 : ℝ) (hS.inside _ (hmem hr hs)).1
    (hS.inside _ (hmem hr' hs)).1 hu0 hu.1 (sub_add_cancel _ _)
  have hp2 : p 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have := convex_Ioo (0 : ℝ) 1 (hS.inside _ (hmem hr ht)).2.2 (hS.inside _ (hmem hr' ht)).2.2
      hu0 hu.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul] at this
    rw [h2]
    convert this using 1
    ring
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hD p hp h0 hp1 hp2
  have key : ∀ {g : ℝ → ℝ}, Monotone g → ∀ {x : ℝ}, 1 ≤ 2 * x ^ 2 →
      (1 - u) * g (r * x) + u * g (r' * x) ≤ g (-a) ∨
        g a ≤ (1 - u) * g (r * x) + u * g (r' * x) := fun {g} hg {x} hx => by
    have hb : ∀ {r : ℝ}, 2 * a ^ 2 ≤ r ^ 2 → 0 ≤ r → a ≤ r * |x| := fun {r} hra hr => by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, sq_abs]
      nlinarith
    rcases le_total x 0 with h | h
    · left
      exact convex_Iic (g (-a))
        (hg (show r * x ≤ -a by
          have := hb har hr.1
          rw [abs_of_nonpos h] at this
          linarith))
        (hg (show r' * x ≤ -a by
          have := hb har' hr'.1
          rw [abs_of_nonpos h] at this
          linarith))
        hu0 hu.1 (sub_add_cancel _ _)
    · right
      exact convex_Ici (g a)
        (hg (show a ≤ r * x by
          have := hb har hr.1
          rw [abs_of_nonneg h] at this
          linarith))
        (hg (show a ≤ r' * x by
          have := hb har' hr'.1
          rw [abs_of_nonneg h] at this
          linarith))
        hu0 hu.1 (sub_add_cancel _ _)
  rcases le_total (1 : ℝ) (2 * s ^ 2) with h | h
  · rcases key S.strictMono_fst.monotone h with h' | h' <;> linarith
  · rcases key S.strictMono_snd.monotone (show 1 ≤ 2 * t ^ 2 by linarith) with h' | h' <;> linarith

end Canon.BHMVPlanar
