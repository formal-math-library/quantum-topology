/-
String links up to maps: disjoint paths in the cylinder that may meet themselves.
-/
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy
import Canon.Topology.ConfigurationSpace.Maps

/-!
# String link maps

Link homotopy lets the strands of a string link cross themselves, so its natural objects are not the
embedded strands but continuous paths in the cylinder `D² × [0, 1]` of which different ones are
disjoint.  These are the string link maps.

## Main definitions

* `Published2.StringLinkMap p`: the string link maps over the points `p`.
* `Published2.StringLinkMap.reflect γ`: the mirror image in the middle level.
* `Published2.StringLinkMap.restrict f γ`: the strands picked out by an injection.
* `Published2.StringLinkMap.complement γ`: the complement of the strands in the cylinder.
* `Published2.StringLinkMap.ofLoop l`: the string link map of a loop of configurations of points.
* `Published2.StringLinkMap.linkHomotopy p`: link homotopy, as an equivalence relation.
-/

open Set unitInterval
open DiscStringLink (cylinder LinkHomotopic)

noncomputable section

namespace Published2

variable {n m : ℕ}

/-- A **string link map** over the points `p 0, …, p (n - 1)` of the disc `D²`: a family of `n`
disjoint continuous paths in the cylinder `D² × [0, 1]`.  The `i`-th path runs from `(p i, 0)` to
`(p i, 1)`, and in between it stays strictly between the two ends of the cylinder.  A path may meet
itself.  So this is what a string link becomes when its embedded strands are replaced by maps.

See more: standard notion (Habegger and Lin, The classification of links up to link-homotopy; Koytcheff, Munson and Volić speak of homotopy string links)
Convention: `D²` is the closed unit disc of `ℂ`; if there is a string link map over `p`, its points are distinct and lie in the disc. -/
structure StringLinkMap (p : Fin n → ℂ) where
  /-- The strands. -/
  strand : ∀ i, Path ((p i, 0) : ℂ × ℝ) (p i, 1)
  /-- The strands stay over the disc. -/
  norm_le : ∀ i t, ‖(strand i t).1‖ ≤ 1
  /-- Only the end points of a strand lie on the two ends of the cylinder. -/
  height_mem : ∀ i t, t ≠ 0 → t ≠ 1 → (strand i t).2 ∈ Ioo (0 : ℝ) 1
  /-- Different strands are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (strand i)) (range (strand j))

namespace StringLinkMap

variable {p : Fin n → ℂ}

/-- The **mirror image** of a string link map in the middle level of the cylinder, with every strand
run backwards, so that it runs upwards again.

See more: standard notion (Habegger and Lin, The classification of links up to link-homotopy, the inverse of a string link)
Convention: the reflection is `(z, h) ↦ (z, 1 - h)`, and the time `t` becomes `1 - t`. -/
def reflect (γ : StringLinkMap p) : StringLinkMap p where
  strand i :=
    { toFun := fun t => ((γ.strand i (σ t)).1, 1 - (γ.strand i (σ t)).2)
      source' := by simp
      target' := by simp }
  norm_le i t := γ.norm_le i (σ t)
  height_mem i t h0 h1 := by
    have h := γ.height_mem i (σ t) (fun h => h1 (by rw [← symm_symm t, h, symm_zero]))
      fun h => h0 (by rw [← symm_symm t, h, symm_one])
    simpa [and_comm] using h
  disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have ht' : (γ.strand j (σ t)).1 = (γ.strand i (σ s)).1 ∧
        1 - (γ.strand j (σ t)).2 = 1 - (γ.strand i (σ s)).2 := Prod.ext_iff.1 ht
    exact disjoint_left.1 (γ.disjoint hij) ⟨σ s, rfl⟩
      ⟨σ t, Prod.ext ht'.1 (sub_right_injective ht'.2)⟩

/-- The string link map formed by the strands that an injection `f` of indices **picks out**, in
that order; the other strands are deleted.

See more: standard textbooks -/
def restrict (f : Fin m ↪ Fin n) (γ : StringLinkMap p) : StringLinkMap fun i => p (f i) where
  strand i := γ.strand (f i)
  norm_le i := γ.norm_le (f i)
  height_mem i := γ.height_mem (f i)
  disjoint _ _ h := γ.disjoint (f.injective.ne h)

/-- The **complement** of the strands of a string link map in the cylinder `D² × [0, 1]`.

See more: standard textbooks -/
def complement (γ : StringLinkMap p) : Set (ℂ × ℝ) :=
  cylinder \ ⋃ i, range (γ.strand i)

/-- The string link map of a **loop of configurations** of `n` distinct points of the disc: at the
height `t` its `i`-th strand is at the place of the `i`-th point at the time `t`.  So it is the
geometric pure braid that the motion of the points traces out.

See more: standard notion (Fox and Neuwirth, The braid groups)
Convention: the points move in the closed unit disc of `ℂ` and may touch its boundary. -/
def ofLoop {x : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1)} (l : Path x x) :
    StringLinkMap fun i => (x.1 i : ℂ) where
  strand i :=
    { toFun := fun t => (((l t).1 i : ℂ), t)
      continuous_toFun := (continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_induced_dom.comp l.continuous))).prodMk continuous_subtype_val
      source' := by simp
      target' := by simp }
  norm_le i t := mem_closedBall_zero_iff.1 ((l t).1 i).2
  height_mem _ t h0 h1 := ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
  disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain rfl : t = s := Subtype.ext (congrArg Prod.snd ht)
    exact hij ((l t).2 (Subtype.ext (congrArg Prod.fst ht))).symm

/-- The strands stay in the cylinder. -/
theorem strand_mem_cylinder (γ : StringLinkMap p) (i : Fin n) (t : I) :
    γ.strand i t ∈ cylinder := by
  refine ⟨mem_closedBall_zero_iff.2 (γ.norm_le i t), ?_⟩
  by_cases h0 : t = 0
  · rw [h0, (γ.strand i).source]
    exact left_mem_Icc.2 zero_le_one
  by_cases h1 : t = 1
  · rw [h1, (γ.strand i).target]
    exact right_mem_Icc.2 zero_le_one
  · exact Ioo_subset_Icc_self (γ.height_mem i t h0 h1)

/-- Different strands do not meet. -/
theorem strand_ne (γ : StringLinkMap p) {i j : Fin n} (hij : i ≠ j) (s t : I) :
    γ.strand i s ≠ γ.strand j t := fun h =>
  disjoint_left.1 (γ.disjoint hij) ⟨s, rfl⟩ ⟨t, h.symm⟩

variable (p) in
/-- **Link homotopy** of string link maps over the points `p`, as an equivalence relation: the
strands move continuously in the cylinder with their end points fixed, and different strands stay
disjoint.

Original citation: Milnor, Link groups.
See more: standard notion (Cohen, Komendarczyk, Koytcheff and Shonkwiler, Homotopy string links and the
κ-invariant, arXiv:1504.03233, §2, (2.4)–(2.5) and definition of H(n) (after Milnor, 1954); Habegger
and Lin, The classification of links up to link-homotopy) -/
def linkHomotopy : Setoid (StringLinkMap p) where
  r γ δ := LinkHomotopic p (fun i => (γ.strand i).extend) fun i => (δ.strand i).extend
  iseqv := by
    refine ⟨fun γ => ⟨fun i w => (γ.strand i).extend w.2, fun i => ?_, fun i _ _ _ _ =>
      γ.strand_mem_cylinder i _, fun i _ _ => ⟨?_, ?_⟩, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ _ hij _ _ _ _ => γ.strand_ne hij _ _⟩, DiscStringLink.LinkHomotopic.symm,
      DiscStringLink.LinkHomotopic.trans⟩
    · exact ((γ.strand i).continuous_extend.comp continuous_snd).continuousOn
    · exact (γ.strand i).extend_zero
    · exact (γ.strand i).extend_one

end StringLinkMap

end Published2
