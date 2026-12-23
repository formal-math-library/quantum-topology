import Canon.ToricCode.Region
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A rectangle of the square torus is a disc

The closed squares of an `a × b` rectangle of faces, `a, b < L`, cover the image of a translate of
`[0, a] × [0, b]` in the torus `(ℝ/Lℤ)²`. The projection is injective on it, so this image is
homeomorphic to a compact convex set with an interior point in the plane, hence to the closed disc.

## Main results

* `ToricCode.Rectangle.nonempty_homeomorph_closedBall`: the rectangle is a closed disc.
-/

open Set

namespace ToricCode.Rectangle

variable {L : ℕ} [NeZero L] (i j : ZMod L) {a b : ℕ}

/-- The projection of the plane onto the torus `(ℝ/Lℤ)²`. -/
def torusProj (L : ℕ) : ℝ × ℝ → AddCircle (L : ℝ) × AddCircle (L : ℝ) :=
  Prod.map (fun s : ℝ => (s : AddCircle (L : ℝ))) (fun s : ℝ => (s : AddCircle (L : ℝ)))

omit [NeZero L] in
/-- A natural number and its residue modulo `L`, shifted by the same amount, give one point of
the circle of length `L`. -/
theorem coe_add_natCast_mod (n : ℕ) (t : ℝ) :
    ((((n % L : ℕ) : ℝ) + t : ℝ) : AddCircle (L : ℝ)) =
        (((n : ℝ) + t : ℝ) : AddCircle (L : ℝ)) := by
  have h : (n : ℝ) + t = ((n % L : ℕ) : ℝ) + t + (n / L) • (L : ℝ) := by
    rw [nsmul_eq_mul]
    have : ((n % L : ℕ) : ℝ) + (L : ℝ) * ((n / L : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mod_add_div n L
    linarith
  rw [h]
  simp only [AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- An interval of unit steps lifts: `[(i + x).val, (i + x).val + 1]` and
`[i.val + x, i.val + x + 1]` have the same image on the circle. -/
theorem image_Icc_val_add (x : ℕ) :
    (fun s : ℝ => (s : AddCircle (L : ℝ))) ''
        Icc (((i + (x : ZMod L)).val : ℕ) : ℝ) (((i + (x : ZMod L)).val : ℕ) + 1) =
      (fun s : ℝ => (s : AddCircle (L : ℝ))) '' Icc ((i.val + x : ℕ) : ℝ) ((i.val + x :
          ℕ) + 1) := by
  have hv : (i + (x : ZMod L)).val = (i.val + x) % L := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hv]
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
  · refine ⟨((i.val + x : ℕ) : ℝ) + (s - (((i.val + x) % L : ℕ) : ℝ)), ?_, ?_⟩
    · constructor <;> linarith
    · exact (coe_add_natCast_mod _ _).symm.trans (by rw [add_sub_cancel])
  · refine ⟨(((i.val + x) % L : ℕ) : ℝ) + (s - ((i.val + x : ℕ) : ℝ)), ?_, ?_⟩
    · constructor <;> linarith
    · exact (coe_add_natCast_mod _ _).trans (by rw [add_sub_cancel])

/-- Unit intervals cover an interval of natural length. -/
theorem exists_step {c : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc c (c + n)) :
    ∃ k < n, s ∈ Icc (c + k) (c + k + 1) := by
  rcases eq_or_lt_of_le hs.2 with h | h
  · refine ⟨n - 1, by omega, ?_, ?_⟩ <;>
      (rw [Nat.cast_sub hn, h]; push_cast; linarith)
  · refine ⟨⌊s - c⌋₊, (Nat.floor_lt (by linarith [hs.1])).2 (by linarith), ?_, ?_⟩
    · linarith [Nat.floor_le (show 0 ≤ s - c by linarith [hs.1])]
    · linarith [Nat.lt_floor_add_one (s - c)]

/-- The faces of a rectangle cover the image of a translated box. -/
theorem closedRegion_rectangleFaces (ha : 1 ≤ a) (hb : 1 ≤ b) :
    closedRegion (rectangleFaces (i, j) a b) = torusProj L ''
      (Icc (i.val : ℝ) (i.val + a) ×ˢ Icc (j.val : ℝ) (j.val + b)) := by
  simp only [closedRegion, torusProj, prodMap_image_prod]
  refine Subset.antisymm ?_ ?_
  · refine iUnion₂_subset fun p hp => ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
    have hx : (x : ℝ) + 1 ≤ a := by exact_mod_cast hxy.1
    have hy : (y : ℝ) + 1 ≤ b := by exact_mod_cast hxy.2
    rw [image_Icc_val_add i x, image_Icc_val_add j y]
    refine prod_mono (image_mono (Icc_subset_Icc ?_ ?_)) (image_mono (Icc_subset_Icc ?_ ?_)) <;>
      push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) x, Nat.cast_nonneg (α := ℝ) y]
  · rintro q ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩
    obtain ⟨x, hx, hsx⟩ := exists_step ha hs
    obtain ⟨y, hy, hty⟩ := exists_step hb ht
    refine mem_iUnion₂.2 ⟨(i + (x : ZMod L), j + (y : ZMod L)),
      Finset.mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩, ?_⟩
    rw [image_Icc_val_add i x, image_Icc_val_add j y]
    exact ⟨⟨s, by push_cast; exact hsx, hs'⟩, t, by push_cast; exact hty, ht'⟩

/-- The union of the closed squares of a rectangle is homeomorphic to the closed disc. -/
theorem nonempty_homeomorph_closedBall (ha' : a + 2 ≤ L) (hb' : b + 2 ≤ L) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    Nonempty (closedRegion (rectangleFaces (i, j) a b) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : Fact (0 < (L : ℝ)) := ⟨by exact_mod_cast Nat.pos_of_neZero L⟩
  have haL : (a : ℝ) + 2 ≤ L := by exact_mod_cast ha'
  have hbL : (b : ℝ) + 2 ≤ L := by exact_mod_cast hb'
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set K := Icc (i.val : ℝ) (i.val + a) ×ˢ Icc (j.val : ℝ) (j.val + b) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hinj : InjOn (torusProj L) K := fun p hp q hq h => by
    refine Prod.ext ?_ ?_
    · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (i.val : ℝ))
        ⟨hp.1.1, by linarith [hp.1.2]⟩ ⟨hq.1.1, by linarith [hq.1.2]⟩).1 (congrArg Prod.fst h)
    · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (j.val : ℝ))
        ⟨hp.2.1, by linarith [hp.2.2]⟩ ⟨hq.2.1, by linarith [hq.2.2]⟩).1 (congrArg Prod.snd h)
  have hcont : Continuous (torusProj L) :=
    (AddCircle.continuous_mk' (L : ℝ)).prodMap (AddCircle.continuous_mk' (L : ℝ))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hg : Continuous (Equiv.Set.imageOfInjOn (torusProj L) K hinj) :=
    (hcont.comp continuous_subtype_val).subtype_mk _
  let e₁ : K ≃ₜ torusProj L '' K := hg.homeoOfEquivCompactToT2
  let u : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hne : (interior (u '' K)).Nonempty := by
    have hK0 : (interior K).Nonempty := by
      rw [hK, interior_prod_eq, interior_Icc, interior_Icc]
      exact (nonempty_Ioo.2 (by linarith)).prod (nonempty_Ioo.2 (by linarith))
    rw [show u '' K = u.toHomeomorph '' K from rfl, ← Homeomorph.image_interior]
    exact hK0.image _
  have hconv : Convex ℝ (u '' K) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image u.toLinearMap
  obtain ⟨h, -, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne
    (hKc.image u.continuous).isBounded
  rw [(hKc.image u.continuous).isClosed.closure_eq] at hcl
  rw [closedRegion_rectangleFaces i j ha hb, ← hcl]
  exact ⟨e₁.symm.trans ((u.toHomeomorph.image K).trans (h.image _))⟩

end ToricCode.Rectangle
