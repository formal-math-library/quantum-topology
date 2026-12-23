/-
Cables of geometric braids.
-/
import Canon.Topology.Knot.Braid

/-!
# Cables of geometric braids

The `q`-cable of a braid on `n` strands is the braid on `n q` strands in which every strand is
replaced by `q` parallel copies.  The copies run side by side, in the direction in which the end
points of a braid lie, so that the bands which they form face the viewer of the diagram.

## Main definitions

* `Published3.HasDisjointBands β`: every strand of `β` has room for a band of width one.
* `Published3.cableBraid β h q`: the `q`-cable of `β`.
-/

namespace Published3

open unitInterval

variable {n : ℕ}

/-- The strands of the geometric braid `β` leave room for bands: two points that are at the same
depth `y` at the same time are at distance one at least.  So the segments of length one that start
at the points of `β` and run to the right, without their right ends, are disjoint at every time.
The braids of all words in the generators are in this position. -/
def HasDisjointBands (β : GeometricBraid n) : Prop :=
  ∀ (t : I) (j k : Fin n), j ≠ k → (β.strand j t).2 = (β.strand k t).2 →
    1 ≤ |(β.strand j t).1 - (β.strand k t).1|

/-- Two parallel copies of strands with disjoint bands never meet. -/
theorem HasDisjointBands.injective {β : GeometricBraid n} (h : HasDisjointBands β) (q : ℕ) (t : I) :
    Function.Injective fun x : Fin n × Fin q =>
      ((q : ℝ) * (β.strand x.1 t).1 + x.2, (q : ℝ) * (β.strand x.1 t).2) := by
  rintro ⟨j, r⟩ ⟨k, s⟩ hjk
  obtain ⟨h1, h2⟩ := Prod.mk.inj hjk
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Fin.pos r)
  have hr : (r : ℝ) + 1 ≤ q := by exact_mod_cast r.isLt
  have hs : (s : ℝ) + 1 ≤ q := by exact_mod_cast s.isLt
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  simp only at h1 h2
  have hjk : j = k := by
    by_contra hne
    rcases le_abs'.1 (h t j k hne (mul_left_cancel₀ hq.ne' h2)) with h3 | h3 <;> nlinarith
  subst hjk
  exact Prod.ext rfl (Fin.ext (by exact_mod_cast add_left_cancel h1))

/-- The `q`-**cable** of the geometric braid `β` on `n` strands, a geometric braid on `n q` strands:
every strand is replaced by `q` parallel copies.  The plane is first stretched by the factor `q`,
which makes room at the ends; then the strand `q j + r` runs at the distance `r` to the right of
the strand `j`, for `r = 0, …, q - 1`.

See more: standard textbooks
Convention: the copies lie side by side in the direction of the row of end points, which is the blackboard framing; `β` is in a position in which the bands of copies do not meet (`HasDisjointBands`), as every braid is after a deformation. -/
noncomputable def cableBraid (β : GeometricBraid n) (h : HasDisjointBands β) (q : ℕ) :
    GeometricBraid (n * q) where
  perm := finProdFinEquiv.symm.trans ((β.perm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)
  strand x :=
    { toFun := fun t => (q * (β.strand x.divNat t).1 + x.modNat, q * (β.strand x.divNat t).2)
      continuous_toFun := by fun_prop
      source' := by
        rw [Path.source]
        refine Prod.ext ?_ (mul_zero _)
        change (q : ℝ) * ((x / q : ℕ) : ℝ) + ((x % q : ℕ) : ℝ) = (x : ℕ)
        exact_mod_cast Nat.div_add_mod (x : ℕ) q
      target' := by
        rw [Path.target]
        refine Prod.ext ?_ (mul_zero _)
        change (q : ℝ) * ((β.perm x.divNat : ℕ) : ℝ) + ((x.modNat : ℕ) : ℝ) =
          ((x.modNat + q * β.perm x.divNat : ℕ) : ℝ)
        push_cast
        exact add_comm _ _ }
  injective t := (h.injective q t).comp finProdFinEquiv.symm.injective

end Published3
