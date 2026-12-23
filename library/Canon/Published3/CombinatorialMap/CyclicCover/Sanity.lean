import Canon.Published3.CombinatorialMap.CyclicCover
import Canon.CombinatorialMap.Basic.Sanity
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.Links3.CombinatorialMap.CyclicCover

/-!
# Tests for the cyclic covers of a triangulated surface

The example is the torus glued from two triangles, `thetaTorus.dual`, with a closed curve that
crosses two of its three edges.

* A path lifts from every sheet, and the sheet at its end is given by its algebraic intersection
  number with the multicurve; so a closed path lifts to closed paths exactly when this number is
  divisible by `N`.
* The covers are regular: the sheets can be permuted cyclically.
* The Euler characteristic of the cover is `N` times that of the surface.
* The covers of the torus for the curve are tori; for the empty multicurve the cover is not
  connected.
-/

namespace Published3.CombinatorialMap.CyclicCoverTest

open CombinatorialMapB NormalMulticurve

/-! ### Lifting of paths -/

section

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} (γ : NormalMulticurve M)
  (N : ℕ) [NeZero N]

/-- A closed edge path lifts to a closed path, from any sheet, exactly when its algebraic
intersection number with the multicurve is divisible by `N`. -/
theorem exists_closed_lift_iff {l : List D} {v : V} (h : M.IsPath l v v) (k : ZMod N) :
    (∃ l', l'.map Prod.fst = l ∧ (γ.cyclicCover N).IsPath l' (v, k) (v, k)) ↔
      (N : ℤ) ∣ γ.intersectionNumber l := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨l', rfl, h'⟩
    exact (left_eq_add.1 (γ.isPath_map_fst N h').2)
  · intro h0
    obtain ⟨l', h1, h2⟩ := γ.exists_lift N h k
    rw [h0, add_zero] at h2
    exact ⟨l', h1, h2⟩

/-- Adding a number to all sheets is a symmetry of the cover. -/
theorem cyclicCover_shift (d : D) (k m : ZMod N) :
    (γ.cyclicCover N).rot (d, k + m) = (((γ.cyclicCover N).rot (d, k)).1,
      ((γ.cyclicCover N).rot (d, k)).2 + m) ∧
    (γ.cyclicCover N).flip (d, k + m) = (((γ.cyclicCover N).flip (d, k)).1,
      ((γ.cyclicCover N).flip (d, k)).2 + m) :=
  ⟨rfl, Prod.ext rfl (add_right_comm _ _ _)⟩

/-- The Euler characteristic of the cover. -/
theorem euler_cyclicCover :
    (Nat.card (V × ZMod N) : ℤ) - Nat.card (Set.range fun x => s(x, γ.coverFlip N x)) +
      Nat.card (F × ZMod N) = N * ((Nat.card V : ℤ) - Nat.card E + Nat.card F) :=
  γ.euler_cyclicCover N

end

/-! ### Covers of the torus -/

/-- The cover for a curve that crosses the edge `0` from its right to its left: along this edge the
number of the sheet goes up by one, and along the edge `1`, which the curve does not cross, it does
not change. -/
theorem cyclicCover_flip_torus (γ : NormalMulticurve thetaTorus.dual)
    (h : γ.arcs = ![[true], [], [], [false], [], []]) :
    (γ.cyclicCover 3).flip (0, 0) = (3, 1) ∧ (γ.cyclicCover 3).flip (1, 0) = (4, 0) ∧
      (γ.cyclicCover 3).flip (2, 0) = (5, 2) := by
  obtain rfl : γ = ⟨_, by decide⟩ := NormalMulticurve.ext h
  decide

/-- The covers of the torus for this curve are tori. -/
theorem hasGenus_cyclicCover_torus (γ : NormalMulticurve thetaTorus.dual)
    (h : γ.arcs = ![[true], [], [], [false], [], []]) (N : ℕ) [NeZero N] :
    (γ.cyclicCover N).HasGenus 1 := by
  rw [BasicTest.hasGenus_iff_exists_isPath, γ.euler_cyclicCover N]
  refine ⟨⟨(0, 0)⟩, ?_, by simp [Nat.card_eq_fintype_card]⟩
  rintro ⟨u, k⟩ ⟨w, m⟩
  have hi : γ.intersectionNumber (List.replicate (m - k).val 0) = (m - k).val := by
    have h0 : γ.turning 0 - γ.turning (thetaTorus.dual.dual.rot 0) = 1 := by
      simp only [turning, h]
      decide
    rw [intersectionNumber, List.map_replicate, h0, List.sum_replicate, nsmul_one]
  have hp (n : ℕ) (u w : Fin 1) : thetaTorus.dual.IsPath (List.replicate n 0) u w := by
    induction n generalizing u with
    | zero => exact Subsingleton.elim _ _
    | succ n ih => exact ⟨Subsingleton.elim _ _, ih _⟩
  obtain ⟨l', -, h2⟩ := γ.exists_lift N (hp (m - k).val u w) k
  refine ⟨l', ?_⟩
  rw [hi, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel] at h2
  exact h2

/-- For the empty multicurve the twofold cover consists of two copies of the torus. -/
theorem not_hasGenus_cyclicCover_empty (γ : NormalMulticurve thetaTorus.dual)
    (h : γ.arcs = fun _ => []) (g : ℕ) : ¬(γ.cyclicCover 2).HasGenus g := by
  rw [BasicTest.hasGenus_iff_exists_isPath]
  rintro ⟨-, hc, -⟩
  obtain ⟨l, hl⟩ := hc (0, 0) (0, 1)
  have h1 := (γ.isPath_map_fst 2 hl).2
  have h2 (l : List (Fin 6)) : γ.intersectionNumber l = 0 := by
    simp [intersectionNumber, turning, h]
  rw [h2] at h1
  exact absurd h1 (by decide)

end Published3.CombinatorialMap.CyclicCoverTest
