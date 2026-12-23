/-
Chord-free triangulations of planar surfaces through given arcs.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.CircleLoops
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.CurveGraph
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightSurface

/-!
# Triangulations through arcs

On a connected planar surface let arcs run between marked points, meeting the boundary and each
other only at their ends, in distinct directions.  For every large `N` there is a chord-free
extended surface with a triangulation of class `C¹` in which each circle and each arc is cut into
`N` edges of equal parameter length, with the parameter affine in the barycentric coordinates.  The circles are given by
loops from the marked points (`TuraevViro.Surfaces.IsCircleLoops`), and their vertices are
numbered in one order for all such surfaces.  Circles and arcs form a full subcomplex.

## Main definitions

* `TuraevViro.Surfaces.IsParametrisedEdge`: an edge with a given parametrisation.
* `TuraevViro.Surfaces.IsCutThrough`: a surface cut through loops and arcs.

## Main results

* `TuraevViro.Surfaces.exists_chordFree_through_arcs`: the extended surface.
-/

open Function Set AbstractSimplicialComplex BordismB Manifold
open scoped Topology Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- The two vertices span an edge whose point of barycentric coordinates `(1 - s, s)` is `α s`. -/
def IsParametrisedEdge {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (v w : Fin T.numVertices) (α : ℝ → X) : Prop :=
  v ≠ w ∧ {v, w} ∈ T.faces ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ hy,
    T.toHomeomorph ⟨Pi.single v (1 - s) + Pi.single w s, hy⟩ = α s

theorem single_add_single_mem_closedFace {m : ℕ} (v w : Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Pi.single v (1 - s) + Pi.single w s ∈ closedFace ({v, w} : Finset (Fin m)) := by
  have h := convex_closedFace ({v, w} : Finset (Fin m))
    (single_mem_closedFace (Finset.mem_insert_self v {w}))
    (single_mem_closedFace (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
    (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  simpa [← Pi.single_smul] using h

/-- Two parameters of one loop differ by an integer, so are its two ends. -/
theorem ends_of_eq_add_int {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {m : ℤ}
    (h : s = t + m) (hne : s ≠ t) : s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have h1 : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := by
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : -1 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · left; push_cast at h; constructor <;> linarith [hs.1, ht.2]
  · simp at h; exact absurd h hne
  · right; push_cast at h; constructor <;> linarith [hs.2, ht.1]

variable {n : ℕ}
  {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier}

theorem deriv_circleCurve_add_int (ι : S.carrier → ℂ) (hℓ : IsCircleLoops ℓ) (j : Fin n) (t : ℝ)
    (m : ℤ) : deriv (circleCurve ι ℓ j) (t + m) = deriv (circleCurve ι ℓ j) t := by
  rw [← deriv_comp_add_const]
  refine congrArg (deriv · t) (funext fun u => ?_)
  simp only [circleCurve]
  rw [(hℓ.eq_iff j j (u + m) u).2 ⟨rfl, m, rfl⟩]

/-- The circles and the arcs meet at ends only, in distinct directions. -/
theorem sum_curves_meet {ι : S.carrier → ℂ} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι) (hιi : Injective ι)
    (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x)) (hℓ : IsCircleLoops ℓ)
    {k : ℕ} {γ : Fin k → ℝ → S.carrier}
    {c : Fin k → ℝ → ℂ} (hcγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t = ι (γ i t))
    (hends : ∀ i t, t = 0 ∨ t = 1 →
      ∃ j, γ i t = S.outCollar (⟨0, le_rfl⟩, ℓ j 0))
    (hinner : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t))
    (hmeet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (c i) s ≠ r • ((1 - 2 * t) • deriv (c j) t))
    (htrans : ∀ i t j, t = 0 ∨ t = 1 → γ i t = S.outCollar (⟨0, le_rfl⟩, ℓ j 0) →
      ∀ r : ℝ, deriv (c i) t ≠ r • deriv (circleCurve ι ℓ j) 0)
    (x y : Fin k ⊕ Fin n) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : Sum.elim c (circleCurve ι ℓ) x s = Sum.elim c (circleCurve ι ℓ) y t)
    (hne : (x, s) ≠ (y, t)) :
    (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
      (1 - 2 * s) • deriv (Sum.elim c (circleCurve ι ℓ) x) s ≠
        r • ((1 - 2 * t) • deriv (Sum.elim c (circleCurve ι ℓ) y) t) := by
  -- an arc meets a circle at marked points only, across it
  have mixed : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c i s = circleCurve ι ℓ j t →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧
        ∀ r : ℝ, (1 - 2 * s) • deriv (c i) s ≠ r • ((1 - 2 * t) • deriv (circleCurve ι ℓ j) t) := by
    intro i j s hs t ht he
    rw [hcγ i s hs] at he
    have he' : γ i s = S.outCollar (⟨0, le_rfl⟩, ℓ j t) := hιi he
    have hs01 : s = 0 ∨ s = 1 := by
      by_contra h
      push Not at h
      refine not_isInteriorPoint_circlePoint (S := S) (ℓ j t) (he' ▸ hinner i s ?_)
      exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2⟩
    obtain ⟨j', hj'⟩ := hends i s hs01
    have hl : ℓ j t = ℓ j' 0 :=
      (Prod.ext_iff.1 (S.injective_outCollar (he'.symm.trans hj'))).2
    obtain ⟨rfl, m, hm⟩ := (hℓ.eq_iff _ _ _ _).1 hl
    rw [zero_add] at hm
    have ht01 : t = 0 ∨ t = 1 := by
      have h1 : (0 : ℤ) ≤ m := by exact_mod_cast (hm ▸ ht.1 : (0 : ℝ) ≤ m)
      have h2 : m ≤ 1 := by exact_mod_cast (hm ▸ ht.2 : (m : ℝ) ≤ 1)
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      exacts [Or.inl (by simpa using hm), Or.inr (by simpa using hm)]
    refine ⟨hs01, ht01, fun r h => ?_⟩
    have hd : deriv (circleCurve ι ℓ j) t = deriv (circleCurve ι ℓ j) 0 := by
      rw [hm, ← zero_add (m : ℝ), deriv_circleCurve_add_int _ hℓ]
    rw [hd, smul_smul] at h
    refine htrans i s j hs01 hj' ((1 - 2 * s)⁻¹ * (r * (1 - 2 * t))) ?_
    have hs0 : (1 - 2 * s) ≠ 0 := by rcases hs01 with rfl | rfl <;> norm_num
    rw [← smul_smul (1 - 2 * s)⁻¹, ← h, inv_smul_smul₀ hs0]
  rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at he ⊢
  · rw [hcγ i s hs, hcγ j t ht] at he
    exact hmeet i j s hs t ht (hιi he) fun e => hne (by rw [Prod.ext_iff] at e ⊢; simpa using e)
  · obtain ⟨a, b, c'⟩ := mixed i j s hs t ht he
    exact ⟨a, b, fun r _ => c' r⟩
  · obtain ⟨b, a, c'⟩ := mixed j i t ht s hs he.symm
    refine ⟨a, b, fun r hr h => c' r⁻¹ ?_⟩
    rw [h, inv_smul_smul₀ hr.ne']
  · obtain ⟨rfl, m, hm⟩ := (hℓ.eq_iff _ _ _ _).1
      ((Prod.ext_iff.1 (S.injective_outCollar (hιi he))).2)
    have hst : s ≠ t := fun e => hne (by rw [e])
    have h01 := ends_of_eq_add_int hs ht hm hst
    refine ⟨h01.imp And.left And.left, h01.symm.imp And.right And.right, fun r hr h => ?_⟩
    have hd : deriv (circleCurve ι ℓ i) s = deriv (circleCurve ι ℓ i) t := by
      rw [hm, deriv_circleCurve_add_int _ hℓ]
    have h0 := deriv_circleCurve_ne_zero (S := S) hι hιd hℓ i t
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [hd, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
      norm_num at h
      exact h.elim (fun h => by linarith) h0

/-- In `U` the loops `ℓ` round the circles and the arcs `γ` are edge paths of `N` equal steps of
the parameter, through the vertices `φ` and `v`, the former increasing from circle to circle, and
a face with all its vertices on these paths lies in one of their edges. -/
structure IsCutThrough {κ : Type} {q : κ → M.carrier} (U : SurfaceTriangulation false S q)
    (ℓ : Fin n → ℝ → M.carrier) {k : ℕ} (γ : Fin k → ℝ → S.carrier) (N : ℕ)
    (φ : Fin (n * N) → Fin U.triangulation.numVertices)
    (v : Fin k → ℕ → Fin U.triangulation.numVertices) : Prop where
  strictMono : StrictMono φ
  circle : ∀ j (a : ℕ) (ha : a < N), IsParametrisedEdge U.triangulation
    (φ (finProdFinEquiv (j, ⟨a, ha⟩)))
    (φ (finProdFinEquiv (j, ⟨(a + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩)))
    fun s => S.outCollar (⟨0, le_rfl⟩, ℓ j ((a + s) / N))
  arc : ∀ i, ∀ a < N,
    IsParametrisedEdge U.triangulation (v i a) (v i (a + 1)) fun s => γ i ((a + s) / N)
  full : ∀ s ∈ U.triangulation.faces, (∀ x ∈ s, x ∈ range φ ∨ ∃ i a, a ≤ N ∧ x = v i a) →
    s.card = 1 ∨ (∃ i a, a < N ∧ s = {v i a, v i (a + 1)}) ∨ ∃ j a, ∃ ha : a < N,
      s = {φ (finProdFinEquiv (j, ⟨a, ha⟩)),
        φ (finProdFinEquiv (j, ⟨(a + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩))}

/-- **Triangulations through arcs.**  The arcs `γ`, read in the plane as `c`, run between marked
points.  For large `N` a chord-free surface, with any numbering of its marked points, is cut
through the loops and the arcs in `N` steps each, and its triangulation is of class `C¹`.  If the
model preserves the orientation, the surface is straightened with the positive triangles
counterclockwise and the division points fixed. -/
theorem exists_chordFree_through_arcs [PreconnectedSpace S.carrier] {ι : S.carrier → ℂ}
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι) (hιi : Injective ι)
    (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x))
    (hℓ : IsCircleLoops ℓ) {κ : Type} {q : κ → M.carrier} (e : κ ≃ Fin n)
    (hq : ∀ x, q x = ℓ (e x) 0) {k : ℕ} (γ : Fin k → ℝ → S.carrier) (c : Fin k → ℝ → ℂ)
    (hc : ∀ i, ContDiff ℝ 1 (c i))
    (hcγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t = ι (γ i t))
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (c i) t ≠ 0)
    (hends : ∀ i t, t = 0 ∨ t = 1 →
      ∃ j, γ i t = S.outCollar (⟨0, le_rfl⟩, ℓ j 0))
    (hinner : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t))
    (hmeet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (c i) s ≠ r • ((1 - 2 * t) • deriv (c j) t))
    (htrans : ∀ i t j, t = 0 ∨ t = 1 → γ i t = S.outCollar (⟨0, le_rfl⟩, ℓ j 0) →
      ∀ r : ℝ, deriv (c i) t ≠ r • deriv (circleCurve ι ℓ j) 0) :
    ∃ N₀, ∀ N, N₀ ≤ N → 0 < N ∧ ∃ U : SurfaceTriangulation false S q,
      U.IsChordFree ∧ ∃ (φ : Fin (n * N) → Fin U.triangulation.numVertices)
        (v : Fin k → ℕ → Fin U.triangulation.numVertices), IsCutThrough U ℓ γ N φ v ∧
        U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
        (S.orientation.Preserves PlanarDomain.planeOrientation ι →
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering S.orientation ![x, y, z] ↔ 0 < area p x y z)) ∧
            (∀ i (a : ℕ), a ≤ N → p (v i a) = c i (a / N)) ∧
            ∀ j (a : Fin N), p (φ (finProdFinEquiv (j, a))) =
              circleCurve ι ℓ j ((a : ℕ) / N)) := by
  classical
  let curve : Fin k ⊕ Fin n → ℝ → ℂ := Sum.elim c (circleCurve ι ℓ)
  let path : Fin k ⊕ Fin n → ℝ → S.carrier :=
    Sum.elim γ fun j t => S.outCollar (⟨0, le_rfl⟩, ℓ j t)
  let e₀ : Fin k ⊕ Fin n ≃ Fin (k + n) := finSumFinEquiv
  have hcp : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, curve x t = ι (path x t) := by
    rintro (i | j) t ht
    exacts [hcγ i t ht, rfl]
  obtain ⟨N₀, hN₀⟩ := exists_curveGraph hι hιi hιd (g := fun q => curve (e₀.symm q))
    (fun q => by
      rcases e₀.symm q with i | j
      exacts [hc i, contDiff_circleCurve hι hℓ j])
    (fun q => by
      rcases e₀.symm q with i | j
      exacts [hd i, fun t _ => deriv_circleCurve_ne_zero (S := S) hι hιd hℓ j t])
    (fun q q' s hs t ht he hne => sum_curves_meet hι hιi hιd hℓ hcγ hends hinner hmeet htrans _ _
      hs ht he fun e => hne (by
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
        exact Prod.ext (e₀.symm.injective e1) e2))
    (fun q => path (e₀.symm q)) (fun q t ht => hcp _ t ht) fun x hx => by
      obtain ⟨y, rfl⟩ := exists_circlePoint_of_not_isInteriorPoint (S := S) hx
      obtain ⟨j, t, ht, rfl⟩ := hℓ.exists_eq y
      exact ⟨e₀ (Sum.inr j), t, ht, by simp [path]⟩
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, T₀, p₀, h, V₀, hp₀, ⟨R, hR⟩, hΛ₀, hcard₀, -, hanti, hcls₀, hV₀, hE₀, hall₀⟩ :=
    hN₀ N hN
  have hNpos : 0 < N := lt_of_lt_of_le two_pos hN2
  refine ⟨hNpos, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- the vertices of the circles come first
  let w : Fin (n * N) → Fin T₀.numVertices := fun m =>
    V₀ (e₀ (Sum.inr (finProdFinEquiv.symm m).1)) (finProdFinEquiv.symm m).2
  have hwrap : ∀ j, V₀ (e₀ (Sum.inr j)) N = V₀ (e₀ (Sum.inr j)) 0 := fun j => hp₀ (by
    rw [(hV₀ _ N le_rfl).1, (hV₀ _ 0 (Nat.zero_le _)).1]
    simp only [e₀.symm_apply_apply, curve, Sum.elim_inr, circleCurve, div_self hN'.ne',
      Nat.cast_zero, zero_div]
    rw [(hℓ.eq_iff j j 1 0).2 ⟨rfl, 1, by norm_num⟩])
  have hw : Injective w := by
    intro m m' he
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
    obtain ⟨⟨j', a'⟩, rfl⟩ := finProdFinEquiv.surjective m'
    simp only [w, Equiv.symm_apply_apply] at he
    have := congrArg p₀ he
    rw [(hV₀ _ a a.2.le).1, (hV₀ _ a' a'.2.le).1] at this
    simp only [e₀.symm_apply_apply, curve, Sum.elim_inr, circleCurve] at this
    obtain ⟨rfl, l, hl⟩ := (hℓ.eq_iff _ _ _ _).1
      ((Prod.ext_iff.1 (S.injective_outCollar (hιi this))).2)
    have h1 : ((a : ℕ) : ℝ) = (a' : ℕ) + l * N := by field_simp at hl; linarith
    have h2 : ((a : ℕ) : ℤ) = (a' : ℕ) + l * N := by exact_mod_cast h1
    refine congrArg _ (Prod.ext rfl (Fin.ext ?_))
    have h3 := congrArg (· % (N : ℤ)) h2
    simp only [Int.add_mul_emod_self_right] at h3
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a'.2)] at h3
    exact_mod_cast h3
  obtain ⟨T, σ, hσ, hfaces, hpt⟩ := exists_numbering T₀ w hw
  let p : Fin T.numVertices → ℂ := p₀ ∘ σ.symm
  let V : Fin k ⊕ Fin n → ℕ → Fin T.numVertices := fun x a => σ (V₀ (e₀ x) a)
  have hp : Injective p := hp₀.comp σ.symm.injective
  have hΛ : ∀ y, h (ι (T.toHomeomorph y)) = ∑ v, (y : Fin T.numVertices → ℝ) v • p v := fun y => by
    obtain ⟨hy, he⟩ := hpt y
    rw [he, hΛ₀]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    simp [p]
  have hback : ∀ s ∈ T.faces, s.map σ.symm.toEmbedding ∈ T₀.faces := fun s hs => (hfaces _).1 (by
    rwa [Finset.map_map, ← Equiv.trans_toEmbedding, Equiv.symm_trans_self, Equiv.refl_toEmbedding,
      Finset.map_refl])
  have hcard : ∀ s ∈ T.faces, s.card ≤ 3 := fun s hs => by
    simpa using hcard₀ _ (hback s hs)
  have hV : ∀ x a, a ≤ N → p (V x a) = curve x (a / N) ∧ h (curve x (a / N)) = curve x (a / N) :=
    fun x a ha => by simpa [p, V] using hV₀ (e₀ x) a ha
  have hE : ∀ x a, a < N → V x a ≠ V x (a + 1) ∧ {V x a, V x (a + 1)} ∈ T.faces ∧
      ∀ s ∈ Icc (0 : ℝ) 1, h (curve x ((a + s) / N)) =
        (1 - s) • p (V x a) + s • p (V x (a + 1)) := fun x a ha => by
    obtain ⟨h1, h2, h3⟩ := hE₀ (e₀ x) a ha
    refine ⟨σ.injective.ne h1, ?_, fun s hs => by simpa [p, V] using h3 s hs⟩
    have := (hfaces _).2 h2
    simpa [V] using this
  have hall : ∀ s ∈ T.faces, (∀ v ∈ s, ∃ x a, a ≤ N ∧ v = V x a) →
      s.card = 1 ∨ ∃ x a, a < N ∧ s = {V x a, V x (a + 1)} := fun s hs hv => by
    refine (hall₀ _ (hback s hs) fun v hv' => ?_).imp (fun h1 => by simpa using h1) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv'
      obtain ⟨x, a, ha, rfl⟩ := hv u hu
      exact ⟨e₀ x, a, ha, by simp [V]⟩
    · rintro ⟨q, a, ha, hq⟩
      refine ⟨e₀.symm q, a, ha, ?_⟩
      have := congrArg (Finset.map σ.toEmbedding) hq
      rw [Finset.map_map, ← Equiv.trans_toEmbedding, Equiv.symm_trans_self,
        Equiv.refl_toEmbedding, Finset.map_refl] at this
      simpa [V] using this
  -- the surface
  have hcls : ∀ s ∈ T.faces,
      ContDiffOn ℝ 1 h.symm (convexHull ℝ (p '' (s : Set (Fin T.numVertices)))) := fun s hs => by
    have := hcls₀ _ (hback s hs)
    rwa [Finset.coe_map, image_image] at this
  have hT : T.IsOfClass (𝓡∂ 2) 1 := isOfClass_of_straight hι hιi hιd T p hanti
    (fun y => (h.symm_apply_eq.2 (hΛ y).symm).symm) hcls
  obtain ⟨J, j, hj, hpres, hJ⟩ := exists_positive_model S.orientation hι hιd
  have hji : Injective j := fun a b e => hιi (by rw [← hJ, ← hJ, e])
  obtain ⟨col, hcol, hconn, hcm⟩ := hℓ.exists_index
  let mk : κ → Fin T.numVertices := fun x => V (Sum.inr (e x)) 0
  have hedgePoint : ∀ (x : Fin k ⊕ Fin n) {y : T.complex.stdRealization} {t : ℝ},
      t ∈ Icc (0 : ℝ) 1 → ∑ v, (y : Fin T.numVertices → ℝ) v • p v = h (curve x t) →
        T.toHomeomorph y = path x t := fun x y t ht hy => hιi (h.injective (by
    rw [hΛ, hy, hcp x t ht]))
  have hmk : ∀ i, T.toHomeomorph (T.complex.vertex (mk i)) =
      S.outCollar (⟨0, le_rfl⟩, q i) := fun i => by
    have h0 := hV (Sum.inr (e i)) 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_div] at h0
    rw [hq, hedgePoint (Sum.inr (e i)) (t := 0) (left_mem_Icc.2 zero_le_one)
      (by simp [mk, vertex_apply, ite_smul, h0.1, h0.2])]
    simp [path]
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  let L : ℂ ≃L[ℝ] ℂ := J.symm.trans planeToComplex.toContinuousLinearEquiv
  obtain ⟨U, hU, hstU, hposU⟩ := exists_surface_of_straight (S := S) hj hji hpres T p
    (J.toHomeomorph.trans h) (fun y => by
      show h (J (j _)) = _
      rw [hJ, hΛ]) hcard (c := e.symm ∘ col)
    (continuous_of_discreteTopology.comp hcol) (fun i => by
      rw [show (e.symm ∘ col) ⁻¹' {i} = col ⁻¹' {e i} from ext fun y => by
        simp [e.symm_apply_eq]]
      exact hconn (e i)) (fun i => by
      show e.symm (col (q i)) = i
      rw [hq, hcm, e.symm_apply_apply]) mk hmk
    (fun s hs => L.contDiff.comp_contDiffOn (hcls s hs)) (L.antilipschitz.comp hanti)
  obtain ⟨TU, sm, mk', sim, D⟩ := U
  dsimp only at hU
  subst hU
  have hplane : S.orientation.Preserves PlanarDomain.planeOrientation ι →
      ∃ p : Fin TU.numVertices → ℂ, IsStraight TU p ∧
        (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ TU.faces →
          (TU.IsPositiveOrdering S.orientation ![x, y, z] ↔ 0 < area p x y z)) ∧
        (∀ i (a : ℕ), a ≤ N → p (V (Sum.inl i) a) = c i (a / N)) ∧
        ∀ j (a : Fin N), p (σ (w (finProdFinEquiv (j, a)))) =
          circleCurve ι ℓ j ((a : ℕ) / N) := by
    intro hor
    refine ⟨p, hstU, fun x y z' h1 h2 h3 hf => hposU (fun z => ?_) x y z' h1 h2 h3 hf,
      fun i a ha => (hV (Sum.inl i) a ha).1, fun j a => ?_⟩
    · have hd' := det_pos_of_preserves hj hpres hor (TU.toHomeomorph (TU.complex.vertex x)) J hJ
      have hL : 0 < L.toContinuousLinearMap.det := by
        have e : L.toLinearMap =
            (planeToComplex.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) ∘ₗ
            ((J.trans planeToComplex.symm.toContinuousLinearEquiv).toLinearEquiv.symm :
              EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
            (planeToComplex.toLinearEquiv.symm : ℂ →ₗ[ℝ] _) := LinearMap.ext fun x => by
          simp [L]
        show 0 < LinearMap.det L.toLinearMap
        rw [e, LinearMap.det_conj]
        exact (LinearEquiv.det_coe_symm _).trans_gt (inv_pos.2 hd')
      exact IsOrientationPreservingAt.comp (k := L) (g := h.symm)
        (isOrientationPreservingAt_of_hasFDerivAt L.hasFDerivAt
          (Filter.Eventually.of_forall fun _ => L.continuous.continuousAt) hL)
        (isOrientationPreservingAt_of_bounded_support h hR z)
    · rw [show σ (w (finProdFinEquiv (j, a))) = V (Sum.inr j) a by
        simp only [w, V, Equiv.symm_apply_apply]]
      exact (hV (Sum.inr j) a a.2.le).1
  -- the edges
  have key : ∀ x a, a < N → IsParametrisedEdge TU (V x a) (V x (a + 1))
      fun s => path x ((a + s) / N) := by
    intro x a ha
    refine ⟨(hE x a ha).1, (hE x a ha).2.1, fun s hs hy => ?_⟩
    have h1 : (a : ℝ) + 1 ≤ N := by exact_mod_cast ha
    refine hedgePoint x ⟨div_nonneg (by linarith [hs.1, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) hN'.le,
      div_le_one_of_le₀ (by linarith [hs.2]) hN'.le⟩ ?_
    rw [(hE x a ha).2.2 s hs]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
  have hcirc : ∀ j (a : ℕ) (ha : a < N), σ (w (finProdFinEquiv (j, ⟨a, ha⟩))) = V (Sum.inr j) a ∧
      σ (w (finProdFinEquiv (j, ⟨(a + 1) % N, Nat.mod_lt _ hNpos⟩))) = V (Sum.inr j) (a + 1) := by
    intro j a ha
    simp only [w, V, Equiv.symm_apply_apply, true_and]
    rcases (Nat.succ_le_of_lt ha).lt_or_eq with hlt | heN
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [← Nat.succ_eq_add_one, heN, Nat.mod_self, hwrap]
  refine ⟨⟨TU, sm, mk', sim, D⟩, ?_, σ ∘ w, fun i => V (Sum.inl i),
    ⟨hσ, fun j a ha => ?_, fun i a ha => key (Sum.inl i) a ha, fun s hs hx => ?_⟩, hT, hplane⟩
  pick_goal 3
  · refine (hall s hs fun x hxs => ?_).imp_right ?_
    · rcases hx x hxs with ⟨m, rfl⟩ | ⟨i, a, ha, rfl⟩
      · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
        exact ⟨Sum.inr j, a, a.2.le, (hcirc j a a.2).1⟩
      · exact ⟨_, a, ha, rfl⟩
    · rintro ⟨i | j, a, ha, rfl⟩
      · exact Or.inl ⟨i, a, ha, rfl⟩
      · obtain ⟨h1, h2⟩ := hcirc j a ha
        refine Or.inr ⟨j, a, ha, ?_⟩
        show _ = ({σ (w _), σ (w _)} : Finset _)
        rw [h1, h2]
  pick_goal 2
  · obtain ⟨h1, h2⟩ := hcirc j a ha
    show IsParametrisedEdge TU (σ (w _)) (σ (w _)) _
    rw [h1, h2]
    exact key (Sum.inr j) a ha
  -- no chords
  have hloc : ∀ (x : stdSimplex ℝ (Fin TU.numVertices)) y,
      SurfaceTriangulation.IsCirclePoint (⟨TU, sm, mk', sim, D⟩ :
        SurfaceTriangulation false S q) x y →
      ∃ j a, a < N ∧ ∀ v, 0 < (x : Fin TU.numVertices → ℝ) v →
        v = V (Sum.inr j) a ∨ v = V (Sum.inr j) (a + 1) := by
    rintro x y ⟨hx, hxe⟩
    obtain ⟨j, t, ht, rfl⟩ := hℓ.exists_eq y
    set a := min ⌊t * N⌋₊ (N - 1)
    have ha : a < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hNpos one_pos)
    have hs : t * N - a ∈ Icc (0 : ℝ) 1 := by
      have htN : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
      refine ⟨sub_nonneg.2 (le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le htN)), ?_⟩
      rcases min_choice ⌊t * N⌋₊ (N - 1) with h' | h'
      · simp only [a, h']
        linarith [Nat.lt_floor_add_one (t * N)]
      · simp only [a, h', Nat.cast_sub (Nat.one_le_of_lt hNpos), Nat.cast_one]
        linarith [mul_le_of_le_one_left hN'.le ht.2]
    refine ⟨j, a, ha, fun v hv => ?_⟩
    obtain ⟨-, hf, hedge⟩ := key (Sum.inr j) a ha
    have hf' := single_add_single_mem_closedFace (V (Sum.inr j) a) (V (Sum.inr j) (a + 1)) hs
    have hpeq := hedge _ hs (closedFace_subset_realization TU.complex hf hf')
    simp only [show ((a : ℝ) + (t * N - a)) / N = t by field_simp; ring] at hpeq
    have := congrArg Subtype.val ((TU).toHomeomorph.injective
      (hxe.trans hpeq.symm))
    by_contra hne
    push Not at hne
    exact hv.ne' ((congrFun this v).trans (by simp [hne.1, hne.2]))
  intro s hs hv
  have hends' : ∀ v ∈ s, ∃ j a, a ≤ N ∧ v = V (Sum.inr j) a := fun v hvs => by
    obtain ⟨x, y, hxy, hpos⟩ := hv v hvs
    obtain ⟨j, a, ha, hor⟩ := hloc x y hxy
    rcases hor v (hpos v (Finset.mem_singleton_self v)) with e | e
    exacts [⟨j, a, ha.le, e⟩, ⟨j, a + 1, ha, e⟩]
  rcases hall s hs (fun v hvs => by
      obtain ⟨j, a, ha, e⟩ := hends' v hvs
      exact ⟨_, a, ha, e⟩) with h1 | ⟨x, a, ha, rfl⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    exact hv v (Finset.mem_singleton_self v)
  rcases x with i | j
  · -- one end of a piece of an arc is inside the surface
    exfalso
    have hbd : ∀ b, b ≤ N → V (Sum.inl i) b ∈ ({V (Sum.inl i) a, V (Sum.inl i) (a + 1)} :
        Finset _) → b = 0 ∨ b = N := by
      intro b hb hmem
      obtain ⟨j, a', ha', he⟩ := hends' _ hmem
      have hpe := congrArg p he
      rw [(hV _ b hb).1, (hV _ a' ha').1] at hpe
      have hI : ∀ {m : ℕ}, m ≤ N → (m : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun {m} hm =>
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)⟩
      obtain ⟨h1, -, -⟩ := sum_curves_meet hι hιi hιd hℓ hcγ hends hinner hmeet htrans
        (Sum.inl i) (Sum.inr j) (hI hb) (hI ha') hpe (by simp)
      rcases h1 with h1 | h1
      · exact Or.inl (by simpa [hN'.ne'] using h1)
      · rw [div_eq_one_iff_eq hN'.ne'] at h1
        exact Or.inr (by exact_mod_cast h1)
    have h1 := hbd a ha.le (by simp)
    have h2 := hbd (a + 1) ha (by simp)
    omega
  · obtain ⟨-, hf, hedge⟩ := key (Sum.inr j) a ha
    have hm := single_add_single_mem_closedFace (V (Sum.inr j) a) (V (Sum.inr j) (a + 1))
      (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hx := closedFace_subset_realization TU.complex hf hm
    refine ⟨⟨_, hm.1⟩, ℓ j ((a + 1 / 2) / N),
      ⟨hx, hedge (1 / 2) ⟨by norm_num, by norm_num⟩ hx⟩, fun v hv' => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · show 0 < (Pi.single _ _ + Pi.single _ _ : Fin TU.numVertices → ℝ) _
      simp [(key (Sum.inr j) a ha).1]
      norm_num
    · show 0 < (Pi.single _ _ + Pi.single _ _ : Fin TU.numVertices → ℝ) _
      simp [(key (Sum.inr j) a ha).1.symm]

end TuraevViro.Surfaces
