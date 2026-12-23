/-
Tests for parallel cables of framed links.
-/
import Canon.Skein.Cable
import Canon.Lemmas.Skein.CableBands
import Canon.Lemmas.Skein.CableFraming
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.CylinderBands
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Skein.RoundCylinder
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.SubBand
import Canon.Lemmas.Skein.TwistedBand
import Canon.Lemmas.Skein.VerticalPower
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Skein.cable`

The tests compute the parallel strips for small multiplicities, show that the cable of a family of
bands is a framed link made of one band for each parallel copy, and record the first properties of
the construction.  They show that the cable depends only on the framed link, not on the
parametrisation of its bands: two families of bands sweeping out the same set have isotopic cables,
once their bands are matched.  For a simple closed curve of a surface with its vertical framing they
show that `k` parallel copies represent the `k`-th power of the curve in the skein algebra of the
surface, and for pairwise disjoint curves the product of such powers.  In a thickened surface the
cable of a stack of two families of bands is the stack of their cables.  They compute the cables of
round cylinders in the thickened plane, as sets and as elements of its skein module.  In Euclidean
3-space they compute the total framing and the total self-linking number of a cable from the linking
matrix of the bands, and show that two parallel copies of a framed knot of odd framing are not
isotopic to two copies of the knot one far above the other; the bands with `k` full twists around
the unit circle give the values `m * k` and `m ^ 2 * k` for `m` parallel copies.  At a primitive
twelfth root of unity a linear functional on the skein module of Euclidean 3-space, computed on the
cables of these bands, shows that two parallel copies of the band with one full twist and two copies
of it one far above the other also have different classes in the skein module.
-/

namespace Skein.CableSanity

open scoped Manifold ContDiff
open Set

/-! ### The parallel strips -/

/-- The `k` parallel strips as closed intervals: the `j`-th one, for `j < k`, is
`[-1 + 4 j / (2 k - 1), -1 + (4 j + 2) / (2 k - 1)]`. -/
theorem parallelStrip_eq_iUnion (k : ℕ) :
    parallelStrip k = ⋃ j ∈ Finset.range k,
      Icc (-1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1)) (-1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)) := by
  ext t
  simp only [parallelStrip, mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_Icc, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hk : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have e1 : -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) =
      -1 + (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) - 1) := by
    field_simp
    ring
  have e2 : -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) =
      -1 + (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1) + 1 / (2 * (k : ℝ) - 1) := by
    field_simp
    ring
  rw [abs_le, e1, e2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- No parallel strip. -/
theorem parallelStrip_zero : parallelStrip 0 = ∅ := by
  simp [parallelStrip_eq_iUnion]

/-- One parallel strip is the whole interval of widths of a band. -/
theorem parallelStrip_one : parallelStrip 1 = Icc (-1) 1 := by
  ext t
  simp only [parallelStrip_eq_iUnion, mem_iUnion, Finset.mem_range, mem_Icc, exists_prop]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    interval_cases j
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨0, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith

/-- Two parallel strips are the outer thirds of the interval of widths. -/
theorem parallelStrip_two : parallelStrip 2 = Icc (-1) (-1 / 3) ∪ Icc (1 / 3) 1 := by
  ext t
  simp only [parallelStrip_eq_iUnion, mem_iUnion, Finset.mem_range, mem_Icc, mem_union,
    exists_prop]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    interval_cases j
    · left
      norm_num at h1 h2
      exact ⟨h1, by linarith⟩
    · right
      norm_num at h1 h2
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨1, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith

/-- Three parallel strips are the first, third and fifth fifths of the interval of widths. -/
theorem parallelStrip_three :
    parallelStrip 3 = Icc (-1) (-3 / 5) ∪ Icc (-1 / 5) (1 / 5) ∪ Icc (3 / 5) 1 := by
  ext t
  simp only [parallelStrip_eq_iUnion, mem_iUnion, Finset.mem_range, mem_Icc, mem_union,
    exists_prop]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    interval_cases j
    · left; left
      norm_num at h1 h2
      exact ⟨h1, by linarith⟩
    · left; right
      norm_num at h1 h2
      exact ⟨by linarith, by linarith⟩
    · right
      norm_num at h1 h2
      exact ⟨by linarith, by linarith⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · refine ⟨0, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨1, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨2, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The parallel strips are symmetric about the middle of the band. -/
theorem neg_mem_parallelStrip {k : ℕ} {t : ℝ} : -t ∈ parallelStrip k ↔ t ∈ parallelStrip k := by
  have key : ∀ t : ℝ, t ∈ parallelStrip k → -t ∈ parallelStrip k := by
    rintro t ⟨j, hj, h⟩
    refine ⟨k - 1 - j, by omega, ?_⟩
    have hk : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hc : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have e : -t - (-1 + (4 * ((k - 1 - j : ℕ) : ℝ) + 1) / (2 * (k : ℝ) - 1)) =
        -(t - (-1 + (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1))) := by
      have e2 : (4 * ((k : ℝ) - 1 - j) + 1) / (2 * (k : ℝ) - 1) =
          2 - (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hk.ne']
        ring
      rw [hc, e2]
      ring
    rw [e, abs_neg]
    exact h
  exact ⟨fun h => by simpa using key _ h, key t⟩

/-! ### The cable of a family of bands -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed link with a given underlying set gives back a framed link from its own set. -/
theorem ofSet_coe [T2Space M] [IsManifold I ∞ M] (L : FramedLink I M) : FramedLink.ofSet I
    (L : Set M) = L := by
  refine FramedLink.ext ?_
  unfold FramedLink.ofSet
  split_ifs with h
  · rfl
  · exact absurd L.exists_bands h

omit [TopologicalSpace M] in
/-- The parallel sub-bands of a family of bands sweep out the images of the parallel strips. -/
theorem bandSet_cableBands_eq_iUnion {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    bandSet (cableBands b k) = ⋃ i, b i '' (univ ×ˢ parallelStrip (k i)) := by
  have h : bandSet (cableBands b k) =
      {x | ∃ i s t, t ∈ parallelStrip (k i) ∧ b i (s, t) = x} := bandSet_cableBands_eq b k
  rw [h]
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists]

/-- The framed link with underlying set swept out by a family of bands has that underlying set. -/
theorem coe_ofSet_bandSet [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) :
    (FramedLink.ofSet I (bandSet b) : Set M) = bandSet b := by
  unfold FramedLink.ofSet
  rw [dif_pos ⟨n, b, hb, rfl⟩]
  rfl

/-- The underlying set of the parallel cable of a family of bands is swept out by the family of
its parallel sub-bands over the intervals of `parallelStrip`. -/
theorem coe_cable_eq_bandSet_cableBands [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) : (cable I b k : Set M) = bandSet (cableBands b k) := by
  have hS : {x | ∃ i s t, t ∈ parallelStrip (k i) ∧ b i (s, t) = x} = bandSet (cableBands b k) :=
    (bandSet_cableBands_eq b k).symm
  unfold cable
  rw [hS]
  exact coe_ofSet_bandSet (hb.cableBands k)

/-- The parallel cable of a family of bands is a framed link swept out by one band for each
parallel copy, `∑ i, k i` bands in all, and its underlying set is the union of the images of the
parallel strips. -/
theorem exists_bands_cable [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) :
    ∃ b' : Fin (∑ i, k i) → ℝ × ℝ → M, IsBandFamily I b' ∧
      (cable I b k : Set M) = bandSet b' ∧
      bandSet b' = ⋃ i, b i '' (univ ×ˢ parallelStrip (k i)) :=
  ⟨cableBands b k, hb.cableBands k, coe_cable_eq_bandSet_cableBands hb k,
    bandSet_cableBands_eq_iUnion b k⟩

/-- The underlying set of the parallel cable of a family of bands: the union of the images of the
parallel strips. -/
theorem coe_cable [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) :
    (cable I b k : Set M) = ⋃ i, b i '' (univ ×ˢ parallelStrip (k i)) := by
  obtain ⟨b', -, h1, h2⟩ := exists_bands_cable hb k
  exact h1.trans h2

/-- Whatever the maps `b`, the cable lies inside the set swept out by them. -/
theorem coe_cable_subset [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (k : Fin n → ℕ) :
    (cable I b k : Set M) ⊆ bandSet b := by
  unfold cable FramedLink.ofSet
  split_ifs with h
  · rintro x ⟨i, s, t, ht, rfl⟩
    rw [parallelStrip_eq_iUnion] at ht
    simp only [mem_iUnion, Finset.mem_range, mem_Icc, exists_prop] at ht
    obtain ⟨j, hj, h1, h2⟩ := ht
    have hd : (0 : ℝ) < 2 * (k i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k i := by exact_mod_cast (by omega : 1 ≤ k i)
      linarith
    have h0 : (0 : ℝ) ≤ 4 * (j : ℝ) / (2 * (k i : ℝ) - 1) := div_nonneg (by positivity) hd.le
    have h3 : (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hd]
      have : (j : ℝ) + 1 ≤ k i := by exact_mod_cast hj
      linarith
    exact ⟨i, s, t, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
  · exact empty_subset _

/-- Taking every component once gives back the framed link swept out by the bands. -/
theorem cable_one [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) : cable I b (fun _ => 1) = L := by
  refine FramedLink.ext ?_
  rw [coe_cable hb, hL]
  ext x
  simp only [parallelStrip_one, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
    bandSet, mem_ofPred_eq, mem_Icc, abs_le]

/-- Taking no copy of any component gives the empty link, whatever the maps `b`. -/
theorem cable_zero [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) : cable I b
    (fun _ => 0) =
    ∅ := by
  have h : {x | ∃ (i : Fin n) (s t : ℝ), t ∈ parallelStrip 0 ∧ b i (s, t) = x} =
      ((∅ : FramedLink I M) : Set M) := by
    ext x
    simp [parallelStrip_zero]
  unfold cable
  rw [h]
  exact ofSet_coe ∅

/-- The empty link, swept out by the empty family of bands, has only one cable: the empty
link. -/
theorem cable_fin_zero [T2Space M] [IsManifold I ∞ M] (b : Fin 0 → ℝ × ℝ → M) (k : Fin 0 → ℕ) :
    cable I b k =
    ∅ := by
  rw [Subsingleton.elim k fun _ => 0]
  exact cable_zero b

/-- The cable has one component for each parallel copy: `∑ i, k i` components in all. -/
theorem numComponents_cable [IsManifold I ∞ M] [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) : (cable I b k).numComponentsB = ∑ i, k i := by
  obtain ⟨b', hb', h, -⟩ := exists_bands_cable hb k
  exact FramedLink.numComponents_eq hb' h

/-- A single point is not swept out by bands, so the framed link with that underlying set is the
empty link by default. -/
theorem ofSet_singleton [T2Space M] [IsManifold I ∞ M] (x : M) : FramedLink.ofSet I ({x} : Set M) =
    ∅ := by
  unfold FramedLink.ofSet
  rw [dif_neg]
  rintro ⟨n, b, hb, hx⟩
  have h1 : x ∈ bandSet b := hx ▸ mem_singleton x
  obtain ⟨i, s, t, -, -⟩ := h1
  have h2 : b i (s, 0) ∈ bandSet b := ⟨i, s, 0, by norm_num, rfl⟩
  have h3 : b i (s, 1) ∈ bandSet b := ⟨i, s, 1, by norm_num, rfl⟩
  rw [← hx, mem_singleton_iff] at h2 h3
  have h4 := (hb.2.2.2.1 i i s 0 s 1 (by norm_num) (by norm_num) (h2.trans h3.symm)).2.1
  norm_num at h4

/-- Maps that do not parametrise bands give the default value: the cable of a constant map is
the empty link. -/
theorem cable_const [T2Space M] [IsManifold I ∞ M] (x : M) : cable I
    (fun _ : Fin 1 => fun _ : ℝ × ℝ => x)
    (fun _ => 1) = ∅ := by
  have h : {y | ∃ (_ : Fin 1) (_ : ℝ) (t : ℝ), t ∈ parallelStrip 1 ∧ x = y} = ({x} : Set M) := by
    ext y
    simp only [parallelStrip_one, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, h⟩ => h.symm, fun h => ⟨0, 0, 0, by norm_num, h.symm⟩⟩
  unfold cable
  rw [h]
  exact ofSet_singleton x

/-- The cable does not depend on the direction across the band: reflecting every band in its
middle line gives the same cable. -/
theorem cable_flip [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    cable I (fun i p => b i (p.1, -p.2)) k = cable I b k := by
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, -t, neg_mem_parallelStrip.mpr ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, -t, neg_mem_parallelStrip.mpr ht, by simp⟩

/-- The cable does not depend on the direction along the band, nor on where its parameter
starts. -/
theorem cable_reverse_shift [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (a : Fin n → ℝ)
    (k : Fin n → ℕ) :
    cable I (fun i p => b i (a i - p.1, p.2)) k = cable I b k := by
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, a i - s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, a i - s, t, ht, by simp⟩

/-- The cable depends only on the circles `t = const` of the bands, and not on the way in which
these circles are parametrised: if, for every `i` and `t`, the circle of height `t` of the band
`b' i` is the circle of height `t` of the band `b i`, or for every `t` the circle of height `-t`,
then the two families have the same cables.  So the parallel copies are made of the pushoffs of
the core along the band, whatever their parametrisation. -/
theorem cable_eq_of_circles [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b b' : Fin n → ℝ × ℝ → M)
    (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h : ∀ i t, (range fun s => b' i (s, t)) = range fun s => b i (s, ε i * t))
    (k : Fin n → ℕ) : cable I b' k = cable I b k := by
  have hmem : ∀ i t, t ∈ parallelStrip (k i) → ε i * t ∈ parallelStrip (k i) := by
    intro i t ht
    rcases hε i with h1 | h1
    · rw [h1, one_mul]
      exact ht
    · rw [h1, neg_one_mul]
      exact neg_mem_parallelStrip.mpr ht
  have hsq : ∀ i t, ε i * (ε i * t) = t := by
    intro i t
    rcases hε i with h1 | h1 <;> rw [h1] <;> ring
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨s', hs'⟩ : b' i (s, t) ∈ range fun s => b i (s, ε i * t) := by
      rw [← h i t]
      exact mem_range_self s
    exact ⟨i, s', ε i * t, hmem i t ht, hs'⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨s', hs'⟩ : b i (s, t) ∈ range fun s => b' i (s, ε i * t) := by
      rw [h i (ε i * t), hsq i t]
      exact mem_range_self s
    exact ⟨i, s', ε i * t, hmem i t ht, hs'⟩

/-- The cable does not depend on the order of the components: renumbering the bands and their
multiplicities together gives the same cable. -/
theorem cable_reindex [T2Space M] [IsManifold I ∞ M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    cable I (fun i => b (σ i)) (fun i => k (σ i)) = cable I b k := by
  unfold cable
  congr 1
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨σ i, s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨σ.symm i, s, t, by simpa using ht, by simp⟩

/-- The choice of the parallel strips is harmless: the cable is isotopic to the framed link made
of any other parallel copies inside the bands, namely the sub-bands over any closed intervals
`[u i j, v i j]`, `j < k i`, of positive length inside `[-1, 1]` that increase with `j`. -/
theorem cable_isotopic_of_placement [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (hu : ∀ i, ∀ j < k i, -1 ≤ u i j)
    (huv : ∀ i, ∀ j < k i, u i j < v i j) (hv : ∀ i, ∀ j < k i, v i j ≤ 1)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j') :
    (cable I b k).IsotopicB (FramedLink.ofSet I
      (⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range (k i), Icc (u i j) (v i j)))) := by
  have hd : ∀ i, ∀ j < k i, (0 : ℝ) < 2 * (k i : ℝ) - 1 := fun i j hj => by
    have : (1 : ℝ) ≤ k i := by exact_mod_cast (by omega : 1 ≤ k i)
    linarith
  have hconv : Convex ℝ {t : ℝ | |t| ≤ 1} := by
    have : {t : ℝ | |t| ≤ 1} = Icc (-1 : ℝ) 1 := by
      ext t
      simp only [mem_ofPred_eq, mem_Icc, abs_le]
    rw [this]
    exact convex_Icc _ _
  obtain ⟨F, hF, hcond, h0, h1⟩ := exists_deformation_subBandFamily (I := I) hconv
    (p := -1) (q := 1) (by norm_num) hb k
    (fun i j => -1 + 4 * (j : ℝ) / (2 * (k i : ℝ) - 1))
    (fun i j => -1 + (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1)) u v
    (fun i j hj => by
      have := div_lt_div_of_pos_right (show 4 * (j : ℝ) < 4 * (j : ℝ) + 2 by linarith) (hd i j hj)
      linarith)
    huv
    (fun i j hj => by
      have h0 : (0 : ℝ) ≤ 4 * (j : ℝ) / (2 * (k i : ℝ) - 1) :=
        div_nonneg (by positivity) (hd i j hj).le
      have h1 : 4 * (j : ℝ) / (2 * (k i : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (hd i j hj)]
        have : (j : ℝ) + 1 ≤ k i := by exact_mod_cast hj
        linarith
      show |-1 + 4 * (j : ℝ) / (2 * (k i : ℝ) - 1)| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun i j hj => by
      have h0 : (0 : ℝ) ≤ (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1) :=
        div_nonneg (by positivity) (hd i j hj).le
      have h1 : (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (hd i j hj)]
        have : (j : ℝ) + 1 ≤ k i := by exact_mod_cast hj
        linarith
      show |-1 + (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1)| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun i j hj => abs_le.mpr ⟨hu i j hj, (huv i j hj).le.trans (hv i j hj)⟩)
    (fun i j hj => abs_le.mpr ⟨(hu i j hj).trans (huv i j hj).le, hv i j hj⟩)
    (fun i j' hj' j hj => by
      have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
      have := div_lt_div_of_pos_right (show 4 * (j : ℝ) + 2 < 4 * (j' : ℝ) by linarith)
        (hd i j' hj')
      linarith)
    hord
  have hband : ∀ τ ∈ Icc (0 : ℝ) 1, IsBandFamily I (F τ) := fun τ hτ =>
    ⟨(hcond τ hτ).1, (hcond τ hτ).2.1, fun l s t ht => (hcond τ hτ).2.2.1 l s t (abs_le.mp ht),
      fun l l' s t s' t' ht ht' h =>
        (hcond τ hτ).2.2.2.1 l l' s t s' t' (abs_le.mp ht) (abs_le.mp ht') h,
      fun l s t ht => (hcond τ hτ).2.2.2.2 l s t (abs_le.mp ht)⟩
  have hset : ∀ τ, bandSet (F τ) = {x | ∃ l s t, t ∈ Icc (-1 : ℝ) 1 ∧ F τ l (s, t) = x} := by
    intro τ
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_Icc, abs_le]
  refine FramedLink.BandIsotopic.isotopic ⟨_, F, hF, hband, ?_, ?_⟩
  · rw [coe_cable hb, hset, h0]
    simp only [parallelStrip_eq_iUnion]
  · rw [hset, h1]
    unfold FramedLink.ofSet
    rw [dif_pos ⟨_, F 1, hband 1 (by norm_num), by rw [hset, h1]⟩]
    rfl

/-- Each parallel copy is a copy: the framed link made of one sub-band of each band, over any
closed interval of positive length inside `[-1, 1]`, is isotopic to the framed link swept out by
the bands. -/
theorem subBands_isotopic [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (L : FramedLink I M) (hL : (L : Set M) = bandSet b) (u v : Fin n → ℝ) (hu : ∀ i, -1 ≤ u i)
    (huv : ∀ i, u i < v i) (hv : ∀ i, v i ≤ 1) :
    L.IsotopicB (FramedLink.ofSet I (⋃ i, b i '' (univ ×ˢ Icc (u i) (v i)))) := by
  have h := cable_isotopic_of_placement hb (fun _ => 1) (fun i _ => u i) (fun i _ => v i)
    (fun i _ _ => hu i) (fun i _ _ => huv i) (fun i _ _ => hv i) (fun i j' hj' j hj => by omega)
  rw [cable_one hb L hL] at h
  simpa using h

/-- **The cable depends only on the framed link, up to isotopy.**  If two families of bands in a
Hausdorff manifold sweep out the same set, their bands can be matched so that matching bands are
the same subsets of the manifold, and then the cables with the same numbers of copies of
matching bands are isotopic.  So the parametrisation `b` of the bands, which `cable` takes as an
argument, only matters through the framed link it sweeps out. -/
theorem exists_equiv_isotopic_cable [IsManifold I ∞ M] [T2Space M] {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n',
      (∀ i, b i '' (univ ×ˢ Icc (-1) 1) = b' (e i) '' (univ ×ˢ Icc (-1) 1)) ∧
        ∀ k : Fin n' → ℕ, (cable I b' k).IsotopicB (cable I b fun i => k (e i)) := by
  obtain ⟨e, he, hk⟩ := FramedLink.exists_equiv_isotopic_cableBands hb hb' h
  exact ⟨e, he, fun k => hk k _ _ (coe_cable_eq_bandSet_cableBands hb' k)
    (coe_cable_eq_bandSet_cableBands hb _)⟩

/-- The link made of `m` parallel copies of every component of a framed link is well defined up
to isotopy: two families of bands sweeping out the same set give isotopic cables. -/
theorem isotopic_cable_of_bandSet_eq [IsManifold I ∞ M] [T2Space M] {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : bandSet b = bandSet b') (m : ℕ) :
    (cable I b' fun _ => m).IsotopicB (cable I b fun _ => m) := by
  obtain ⟨e, -, he⟩ := exists_equiv_isotopic_cable hb hb' h
  exact he fun _ => m

/-- Two parametrisations `β`, `β'` of one band give isotopic cables of a framed knot: if the
images of the strip `ℝ × [-1, 1]` agree, the `m` parallel copies taken in either parametrisation
are isotopic. -/
theorem isotopic_cable_knot [IsManifold I ∞ M] [T2Space M] {β β' : ℝ × ℝ → M}
    (hβ : IsBandFamily I fun _ : Fin 1 => β) (hβ' : IsBandFamily I fun _ : Fin 1 => β')
    (h : β '' (univ ×ˢ Icc (-1) 1) = β' '' (univ ×ˢ Icc (-1) 1)) (m : ℕ) :
    (cable I (fun _ : Fin 1 => β') fun _ => m).IsotopicB
      (cable I (fun _ : Fin 1 => β) fun _ => m) :=
  FramedLink.isotopic_cableBands_of_band_eq hβ hβ' (fun _ => h) _ _ _
    (coe_cable_eq_bandSet_cableBands hβ' _) (coe_cable_eq_bandSet_cableBands hβ _)

end General

/-! ### Vertical annuli over a simple closed curve of a surface -/

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The cable of the vertical band `(s, t) ↦ (γ s, m + r * t)` between the heights `m - r` and
`m + r` over a simple closed curve `γ` of a surface, with `k` copies: the curve at `k` intervals
of heights, the images of the parallel strips under `t ↦ m + r * t`. -/
theorem coe_cable_verticalBand [T2Space F] [IsManifold I ∞ F] {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (cable (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) (p : ℝ × ℝ) => (γ p.1, m + r * p.2)) (fun _ => k) :
        Set (F × ℝ)) =
      range γ ×ˢ ⋃ j ∈ Finset.range k,
        Icc (m + r * (-1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1)))
          (m + r * (-1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1))) := by
  change (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => m) r) (fun _ => k) :
    Set (F × ℝ)) = _
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand γ (fun _ => m) r :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => m) (r := fun _ => r)
      (fun _ => hr) (fun _ => hγ) (fun _ => hγp) (fun _ => himm) (fun _ => hinj)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => hint
  rw [coe_cable hb]
  ext ⟨x, y⟩
  simp only [parallelStrip_eq_iUnion, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    Prod.exists, verticalBand_apply, Prod.mk.injEq, mem_range, Finset.mem_range, mem_Icc,
    exists_prop]
  constructor
  · rintro ⟨-, s, t, ⟨j, hj, h1, h2⟩, rfl, rfl⟩
    exact ⟨⟨s, rfl⟩, j, hj, by nlinarith, by nlinarith⟩
  · rintro ⟨⟨s, rfl⟩, j, hj, h1, h2⟩
    refine ⟨0, s, (y - m) / r, ⟨j, hj, ?_, ?_⟩, rfl, ?_⟩
    · rw [le_div_iff₀ hr]
      nlinarith
    · rw [div_le_iff₀ hr]
      nlinarith
    · field_simp
      ring

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- For a simple closed curve of an oriented surface with its vertical framing, parallel copies
are powers: in the skein algebra of the surface, whose product stacks the first factor above the
second, the class of the cable of the vertical band over the curve, with `k` copies, is the
`k`-th power of the class of the vertical annulus over the curve. -/
theorem mk_cable_verticalBand_eq_pow [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (m : ℝ) {r : ℝ} (hr : 0 < r)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (k : ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) (p : ℝ × ℝ) => (γ p.1, m + r * p.2))
          fun _ => k) =
      SkeinModule.mk (thickenedOrientation o) R A K ^ k := by
  have hd : ∀ j < k, (0 : ℝ) < 2 * (k : ℝ) - 1 := fun j hj => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  refine mk_prod_iUnion_Icc_eq_pow o R A hγ hγp himm hinj hint (by linarith : m - r < m + r) hK k
    (fun j => m + r * (-1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1)))
    (fun j => m + r * (-1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1))) (fun j hj => ?_)
    (fun j' hj' j hj => ?_) _ (coe_cable_verticalBand hγ hγp himm hinj hint m hr k)
  · have := div_lt_div_of_pos_right (show 4 * (j : ℝ) < 4 * (j : ℝ) + 2 by linarith) (hd j hj)
    nlinarith
  · have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
    have := div_lt_div_of_pos_right (show 4 * (j : ℝ) + 2 < 4 * (j' : ℝ) by linarith)
      (hd j' hj')
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- The cable of the vertical bands `(s, t) ↦ (γ i s, t)` between the heights `-1` and `1` over
pairwise disjoint simple closed curves `γ i` of a surface, with multiplicities `k i`: over the
curve `γ i` it lies at the heights of the `k i` parallel strips. -/
theorem coe_cable_verticalBand_of_disjoint [T2Space F] {n : ℕ} {γ : Fin n → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) (k : Fin n → ℕ) :
    (cable (I.prod 𝓘(ℝ, ℝ)) (fun (i : Fin n) (p : ℝ × ℝ) => (γ i p.1, p.2)) k : Set (F × ℝ)) =
      ⋃ i, range (γ i) ×ˢ parallelStrip (k i) := by
  have hband : (fun (i : Fin n) (p : ℝ × ℝ) => (γ i p.1, p.2)) =
      fun i => verticalBand (γ i) (fun _ => 0) 1 := by
    funext i p
    simp [verticalBand]
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun (i : Fin n) (p : ℝ × ℝ) => (γ i p.1, p.2) := by
    rw [hband]
    exact isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
      hγ hγp himm (fun i t t' h => (hinj i i t t' h).2)
      (fun i j hij ⟨t, t', h⟩ => absurd (hinj i j t t' h).1 hij) hint
  rw [coe_cable hb]
  refine iUnion_congr fun i => ?_
  ext ⟨x, y⟩
  simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq, mem_range]
  constructor
  · rintro ⟨s, t, ht, rfl, rfl⟩
    exact ⟨⟨s, rfl⟩, ht⟩
  · rintro ⟨⟨s, rfl⟩, hy⟩
    exact ⟨s, y, hy, rfl, rfl⟩

/-- For pairwise disjoint simple closed curves of an oriented surface with their vertical
framings, parallel copies are products of powers: in the skein algebra of the surface, the class
of the cable of the vertical bands over the curves `γ i`, with `k i` copies of the `i`-th one, is
the product, in the order of the curves, of the `k i`-th powers of the classes of the vertical
annuli over the curves. -/
theorem mk_cable_verticalBand_eq_prod [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R]
    (A : Rˣ) {n : ℕ} {γ : Fin n → ℝ → F} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1) (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t))
    {K : Fin n → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : ∀ i, (K i : Set (F × ℝ)) = range (γ i) ×ˢ Icc (-1) 1) (k : Fin n → ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun (i : Fin n) (p : ℝ × ℝ) => (γ i p.1, p.2)) k) =
      (List.ofFn fun i => SkeinModule.mk (thickenedOrientation o) R A (K i) ^ k i).prod := by
  have hd : ∀ (i : Fin n), ∀ j < k i, (0 : ℝ) < 2 * (k i : ℝ) - 1 := fun i j hj => by
    have : (1 : ℝ) ≤ k i := by exact_mod_cast (by omega : 1 ≤ k i)
    linarith
  refine mk_iUnion_prod_iUnion_Icc_eq_prod o R A hγ hγp himm hinj hint
    (a₀ := fun _ => -1) (b₀ := fun _ => 1) (fun _ => by norm_num) hK k
    (fun i j => -1 + 4 * (j : ℝ) / (2 * (k i : ℝ) - 1))
    (fun i j => -1 + (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1)) (fun i j hj => ?_)
    (fun i j' hj' j hj => ?_) _ ?_
  · have := div_lt_div_of_pos_right (show 4 * (j : ℝ) < 4 * (j : ℝ) + 2 by linarith)
      (hd i j hj)
    linarith
  · have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
    have := div_lt_div_of_pos_right (show 4 * (j : ℝ) + 2 < 4 * (j' : ℝ) by linarith)
      (hd i j' hj')
    linarith
  · rw [coe_cable_verticalBand_of_disjoint hγ hγp himm hinj hint k]
    simp only [parallelStrip_eq_iUnion]

end Vertical

/-! ### Cables of a stack in a thickened surface -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- **The cable of a stack is the stack of the cables.**  In a thickened surface `F × ℝ`, push a
family of bands `b` to the positive heights by `(x, t) ↦ (x, exp t)` and a family `b'` to the
negative heights by `(x, t) ↦ (x, -exp (-t))`; together they sweep out the stack of the two
framed links.  The parallel cable of this family, with `k i` copies of the bands of `b` and
`k' j` copies of the bands of `b'`, is the cable of `b` stacked above the cable of `b'`. -/
theorem cable_stack [T2Space F] [IsManifold I ∞ F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (k : Fin n → ℕ) (k' : Fin n' → ℕ) :
    cable (I.prod 𝓘(ℝ, ℝ))
        (Fin.append (fun i p => ((b i p).1, Real.exp (b i p).2))
          fun j p => ((b' j p).1, -Real.exp (-(b' j p).2))) (Fin.append k k') =
      (cable (I.prod 𝓘(ℝ, ℝ)) b k).stack (cable (I.prod 𝓘(ℝ, ℝ)) b' k') := by
  refine FramedLink.ext ?_
  show ((cable (I.prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun j p => ((b' j p).1, Height.down (b' j p).2)) (Fin.append k k') :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = _
  rw [coe_cable_eq_bandSet_cableBands (hb.stack hb'), FramedLink.coe_stack,
    coe_cable_eq_bandSet_cableBands hb, coe_cable_eq_bandSet_cableBands hb',
    bandSet_cableBands_append,
    show (fun i => Fin.append k k' (Fin.castAdd n' i)) = k from
      funext fun i => Fin.append_left k k' i,
    show (fun j => Fin.append k k' (Fin.natAdd n j)) = k' from
      funext fun j => Fin.append_right k k' j]
  exact congrArg₂ _ (bandSet_cableBands_comp (Prod.map id Height.up) b _)
    (bandSet_cableBands_comp (Prod.map id Height.down) b' _)

/-- Taking each band of a stack once gives the stack: the case `k = 1`, `k' = 1`. -/
theorem cable_stack_one [T2Space F] [IsManifold I ∞ F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (hL : (L : Set (F × ℝ)) = bandSet b)
    (hL' : (L' : Set (F × ℝ)) = bandSet b') :
    cable (I.prod 𝓘(ℝ, ℝ))
        (Fin.append (fun i p => ((b i p).1, Real.exp (b i p).2))
          fun j p => ((b' j p).1, -Real.exp (-(b' j p).2))) (fun _ => 1) = L.stack L' := by
  have h := cable_stack hb hb' (fun _ => 1) (fun _ => 1)
  rw [cable_one hb L hL, cable_one hb' L' hL'] at h
  rw [← h]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]
  | right j => rw [Fin.append_right]

end Stack

/-! ### Round cylinders in the thickened plane -/

/-- A family of `n` round cylinders in the thickened plane `(ℝ × ℝ) × ℝ`: the `i`-th band sends
`(s, t)` to the point of the unit circle of angle `2 π s` at the height `3 * i + t`, so that it
is the vertical annulus over the unit circle occupying the heights from `3 * i - 1` to
`3 * i + 1`. -/
noncomputable def cyl (n : ℕ) (i : Fin n) : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p =>
  ((Real.cos (2 * Real.pi * p.1), Real.sin (2 * Real.pi * p.1)), 3 * (i : ℝ) + p.2)

/-- The round cylinders are the vertical bands of length `1` over the unit circle around the
heights `3 * i`. -/
theorem cyl_eq_verticalBand (n : ℕ) (i : Fin n) :
    cyl n i = verticalBand unitCircleCurve (fun _ => 3 * (i : ℝ)) 1 := by
  funext p
  simp [cyl, verticalBand, unitCircleCurve]

/-- The round cylinders are a family of bands: pairwise disjoint embedded annuli. -/
theorem isBandFamily_cyl (n : ℕ) : IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl n) := by
  rw [show cyl n = fun i : Fin n => verticalBand unitCircleCurve (fun _ => 3 * (i : ℝ)) 1 from
    funext (cyl_eq_verticalBand n)]
  refine bandConditions_cylinders (fun i : Fin n => 3 * (i : ℝ)) one_ne_zero
    (W := {t | |t| ≤ 1}) ?_
  intro i j t ht t' ht' h
  have h1 := abs_le.mp (show |t| ≤ 1 from ht)
  have h2 := abs_le.mp (show |t'| ≤ 1 from ht')
  have h3 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
  have h4 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
  have h5 : (i : ℕ) < j + 1 := by exact_mod_cast h3
  have h6 : (j : ℕ) < i + 1 := by exact_mod_cast h4
  exact Fin.ext (by omega)

/-- The cable of the round cylinders: a point lies on it exactly when it lies over the unit
circle and its height, measured from the middle of some cylinder, lies in the parallel strips
for the multiplicity of that cylinder. -/
theorem mem_cable_cyl {n : ℕ} (k : Fin n → ℕ) (x : (ℝ × ℝ) × ℝ) :
    x ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl n) k ↔
      x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i, x.2 - 3 * (i : ℝ) ∈ parallelStrip (k i) := by
  rw [← SetLike.mem_coe, coe_cable (isBandFamily_cyl n) k]
  simp only [mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
    cyl_eq_verticalBand, verticalBand_apply]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    have hs : unitCircleCurve s ∈ range unitCircleCurve := mem_range_self s
    rw [range_unitCircleCurve] at hs
    refine ⟨hs, i, ?_⟩
    simpa using ht
  · rintro ⟨hx, i, hi⟩
    have hs : x.1 ∈ range unitCircleCurve := by
      rw [range_unitCircleCurve]
      exact hx
    obtain ⟨s, hs⟩ := hs
    exact ⟨i, s, x.2 - 3 * (i : ℝ), hi, Prod.ext hs (by simp)⟩

/-- The round cylinders are a family of bands, and their cable with every multiplicity `1` is
the framed link that they sweep out: the `n` cylinders over the unit circle between the heights
`3 * i - 1` and `3 * i + 1`. -/
theorem coe_cable_cyl_one (n : ℕ) :
    IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl n) ∧
      (cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl n) (fun _ => 1) : Set ((ℝ × ℝ) × ℝ)) =
        {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i : Fin n, |x.2 - 3 * (i : ℝ)| ≤ 1} := by
  refine ⟨isBandFamily_cyl n, ?_⟩
  ext x
  rw [SetLike.mem_coe, mem_cable_cyl]
  simp [parallelStrip_one, abs_le]

/-- Two parallel copies of one round cylinder: the two cylinders over the unit circle occupying
the outer thirds of the heights. -/
theorem coe_cable_cyl_two :
    (cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 2) : Set ((ℝ × ℝ) × ℝ)) =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧
        (x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∨ x.2 ∈ Icc (1 / 3 : ℝ) 1)} := by
  ext x
  rw [SetLike.mem_coe, mem_cable_cyl]
  simp only [parallelStrip_two, mem_ofPred_eq, mem_union]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨0, by simpa using h⟩⟩
  rintro ⟨i, hi⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simpa using hi

/-- Taking the cylinder once keeps its middle circle. -/
theorem middle_mem_cable_one :
    (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 1) := by
  rw [mem_cable_cyl]
  refine ⟨by norm_num, 0, ?_⟩
  rw [parallelStrip_one]
  norm_num

/-- Taking the cylinder once keeps its top circle. -/
theorem top_mem_cable_one :
    (((1 : ℝ), (0 : ℝ)), (1 : ℝ)) ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 1) := by
  rw [mem_cable_cyl]
  refine ⟨by norm_num, 0, ?_⟩
  rw [parallelStrip_one]
  norm_num

/-- The top of the cylinder lies on its double. -/
theorem top_mem_cable_two :
    (((1 : ℝ), (0 : ℝ)), (1 : ℝ)) ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 2) := by
  rw [mem_cable_cyl]
  refine ⟨by norm_num, 0, ?_⟩
  rw [parallelStrip_two]
  norm_num

/-- The bottom of the cylinder lies on its double. -/
theorem bottom_mem_cable_two :
    (((1 : ℝ), (0 : ℝ)), (-1 : ℝ)) ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 2) := by
  rw [mem_cable_cyl]
  refine ⟨by norm_num, 0, ?_⟩
  rw [parallelStrip_two]
  norm_num

/-- The middle circle of the cylinder does not lie on its double. -/
theorem middle_notMem_cable_two :
    (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ∉ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 2) := by
  rw [mem_cable_cyl]
  rintro ⟨-, i, hi⟩
  rw [parallelStrip_two] at hi
  norm_num at hi

/-- The two copies of the double end at the heights `-1 / 3` and `1 / 3`: the height `1 / 4` is
between them. -/
theorem quarter_notMem_cable_two :
    (((1 : ℝ), (0 : ℝ)), (1 / 4 : ℝ)) ∉
      cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 2) := by
  rw [mem_cable_cyl]
  rintro ⟨-, i, hi⟩
  rw [parallelStrip_two] at hi
  norm_num at hi

/-- The middle circle of the cylinder lies on its triple. -/
theorem middle_mem_cable_three :
    (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 3) := by
  rw [mem_cable_cyl]
  refine ⟨by norm_num, 0, ?_⟩
  rw [parallelStrip_three]
  norm_num

/-- The height `2 / 5` lies between two copies of the triple. -/
theorem gap_notMem_cable_three :
    (((1 : ℝ), (0 : ℝ)), (2 / 5 : ℝ)) ∉
      cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) (fun _ => 3) := by
  rw [mem_cable_cyl]
  rintro ⟨-, i, hi⟩
  rw [parallelStrip_three] at hi
  norm_num at hi

/-- Multiplicities belong to components: in the family of two cylinders, the multiplicities
`(0, 1)` remove the first cylinder and keep the second. -/
theorem mem_cable_cyl_zero_one (x : (ℝ × ℝ) × ℝ) :
    x ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 2) ![0, 1] ↔
      x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc (2 : ℝ) 4 := by
  rw [mem_cable_cyl]
  refine and_congr_right fun _ => ?_
  simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, parallelStrip_zero,
    parallelStrip_one, mem_empty_iff_false, false_or, Fin.val_one, Nat.cast_one, mul_one, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- With the multiplicities `(0, 1)` the middle circle of the second cylinder, at height `3`, is
on the cable. -/
theorem middle_mem_cable_zero_one :
    (((1 : ℝ), (0 : ℝ)), (3 : ℝ)) ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 2) ![0, 1] := by
  rw [mem_cable_cyl_zero_one]
  norm_num

/-- The multiplicities `(2, 0)` double the first cylinder and remove the second. -/
theorem mem_cable_cyl_two_zero (x : (ℝ × ℝ) × ℝ) :
    x ∈ cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 2) ![2, 0] ↔
      x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ (x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∨ x.2 ∈ Icc (1 / 3 : ℝ) 1) := by
  rw [mem_cable_cyl]
  refine and_congr_right fun _ => ?_
  simp [Fin.exists_fin_two, parallelStrip_zero, parallelStrip_two]

/-- In the thickened plane, `k` parallel copies of the round cylinder are `k` trivial framed knots
at different heights: in the skein module, the class of the cable with `k` copies is
`(-(A² + A⁻²)) ^ k` times the class of the empty link. -/
theorem mk_cable_cyl (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (R : Type*) [CommRing R]
    (A : Rˣ) (k : ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) fun _ => k) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ k •
        SkeinModule.mk (thickenedOrientation o) R A ∅ := by
  have hcyl : cyl 1 = fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [cyl_eq_verticalBand]
  let K : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) :=
    ⟨bandSet (cyl 1), 1, cyl 1, isBandFamily_cyl 1, rfl⟩
  have hK : (K : Set ((ℝ × ℝ) × ℝ)) = range unitCircleCurve ×ˢ Icc (0 - 1 : ℝ) (0 + 1) := by
    show bandSet (cyl 1) = _
    rw [hcyl, bandSet_verticalBand_const (fun _ : Fin 1 => unitCircleCurve) (fun _ => 0)
      (r := fun _ => 1) fun _ => one_pos]
    exact iUnion_const _
  have hone : SkeinModule.mk (thickenedOrientation o) R A K =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • (1 : SkeinAlgebra o R A) := by
    rw [SkeinModule.mk_roundCylinder (thickenedOrientation o) R A (L := K) (by rw [← hcyl]; rfl),
      SkeinAlgebra.one_def, neg_smul, pow_two, pow_two]
  have hpow := mk_cable_verticalBand_eq_pow o R A
    (contMDiff_iff_contDiff.2 contDiff_unitCircleCurve) unitCircleCurve_add_one
    mfderiv_unitCircleCurve_ne_zero (fun _ _ h => unitCircleCurve_eq_iff.1 h)
    (fun _ => BoundarylessManifold.isInteriorPoint) 0 one_pos hK k
  change SkeinModule.mk (thickenedOrientation o) R A
    (cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1) fun _ => k) = _ at hpow
  rw [hcyl, hpow, hone, smul_pow, one_pow, SkeinAlgebra.one_def]

/-- **The span of the cables of the round cylinder.**  In the skein module of the thickened plane,
the linear span of the classes of all cables of the round cylinder, with `k = 0, 1, 2, …` parallel
copies, is the line spanned by the class of the empty link. -/
theorem span_mk_cable_cyl (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    Submodule.span R (range fun k : ℕ => SkeinModule.mk (thickenedOrientation o) R A
        (cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cyl 1) fun _ => k)) =
      Submodule.span R {SkeinModule.mk (thickenedOrientation o) R A ∅} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, rfl⟩
    beta_reduce
    rw [mk_cable_cyl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    exact Submodule.subset_span ⟨0, by beta_reduce; rw [cable_zero]⟩

/-! ### Parallel copies along the framing: linking numbers in Euclidean 3-space -/

section Framing

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The cables of a framed link of Euclidean 3-space are governed by its linking matrix.**  A
family of bands has an integer matrix `lam`, with the framings of the bands on the diagonal and
the linking numbers of the pairs of components off it, such that for all multiplicities `k` the
cable has total framing `∑ i, k i * lam i i` and total self-linking number
`∑ i, ∑ j, k i * k j * lam i j` modulo `4`.  This is what parallel copies pushed off along the
framing are: every copy of the `i`-th component has the framing of that component, two copies of
it are linked as often as its band is twisted, and copies of different components are linked as
the components are. -/
theorem exists_linkingMatrix_cable (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ lam : Fin n → Fin n → ℤ, ∀ k : Fin n → ℕ,
      (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b k).framing = ∑ i, (k i : ℤ) * lam i i ∧
        (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b k).selfLinking =
          ((∑ i, ∑ j, (k i : ℤ) * ((k j : ℤ) * lam i j) : ℤ) : ZMod 4) := by
  obtain ⟨lam, h⟩ := hb.exists_linkingMatrix_cableBands
  exact ⟨lam, fun k => h k _ (coe_cable_eq_bandSet_cableBands hb k)⟩

/-- **Every parallel copy has the framing of its component.**  The total framing of the cable of
a framed link of Euclidean 3-space is the sum over the components of the multiplicity times the
framing of the component; the `i`-th component alone is the cable with multiplicity `1` at `i`
and `0` elsewhere. -/
theorem framing_cable (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (k : Fin n → ℕ) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b k).framing =
      ∑ i, (k i : ℤ) * (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b (Pi.single i 1)).framing := by
  obtain ⟨lam, h⟩ := exists_linkingMatrix_cable hb
  rw [(h k).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h (Pi.single i 1)).1]
  simp [Pi.single_apply]

/-- **Two parallel copies of a framed knot are linked as often as its band is twisted.**  For a
framed knot of Euclidean 3-space with framing `f`, the cable with `m` parallel copies has total
self-linking number `m ^ 2 * f` modulo `4`: each of the `m` copies has framing `f`, and each of
the `m * (m - 1)` ordered pairs of copies has linking number `f`. -/
theorem selfLinking_cable_knot {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (m : ℕ) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => m).selfLinking =
      (((m : ℤ) ^ 2 * (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => 1).framing : ℤ) :
        ZMod 4) := by
  obtain ⟨lam, h⟩ := exists_linkingMatrix_cable hb
  rw [(h fun _ => m).2, (h fun _ => 1).1]
  simp only [Fin.sum_univ_one, Nat.cast_one, one_mul]
  congr 1
  ring

/-- The union of a framed knot `K` of Euclidean 3-space, swept out by a band whose points differ
in height by at most `M`, and of a copy of `K` translated by a height `h > M` has total
self-linking number twice the framing of `K`, modulo `4`: the two copies are not linked. -/
theorem selfLinking_stack_knot {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b, ∀ y ∈ bandSet b, x 2 - y 2 ≤ M) (hMh : M < h) :
    (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (bandSet b ∪ (fun x => x + EuclideanSpace.single 2 h) '' bandSet b)).selfLinking =
      ((2 * (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => 1).framing : ℤ) : ZMod 4) := by
  have hK : (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b (fun _ => 1) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet b :=
    congrArg _ (cable_one hb ⟨bandSet b, 1, b, hb, rfl⟩ rfl)
  have hset : (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (bandSet b ∪ (fun x => x + EuclideanSpace.single 2 h) '' bandSet b) :
      Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet b ∪ (fun x => x + EuclideanSpace.single 2 h) '' bandSet b := by
    have h1 := coe_ofSet_bandSet (hb.append_add_vertical hM hMh)
    rwa [bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 h) b] at h1
  rw [FramedLink.selfLinking_union_add_vertical _ _ hb hK hM hMh hset,
    FramedLink.selfLinking_eq_framing _ hb hK]
  push_cast
  rfl

/-- **Two parallel copies are not the square.**  Let `K` be a framed knot of Euclidean 3-space
whose framing is odd, swept out by a band whose points differ in height by at most `M`.  The
cable with two parallel copies of `K` is not isotopic to the union of `K` and of a copy of `K`
translated by a height `h > M`, which is how the square of `K` is formed in the skein algebra of
the plane.  So the cable of a framed knot whose framing is not vertical is not its power. -/
theorem not_isotopic_cable_two_stack {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b, ∀ y ∈ bandSet b, x 2 - y 2 ≤ M) (hMh : M < h)
    (hodd : Odd (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => 1).framing) :
    ¬ (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => 2).IsotopicB
      (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (bandSet b ∪ (fun x => x + EuclideanSpace.single 2 h) '' bandSet b)) := by
  intro hiso
  have h1 := hiso.selfLinking_eq
  rw [selfLinking_cable_knot hb 2, selfLinking_stack_knot hb hM hMh] at h1
  obtain ⟨c, hc⟩ := hodd
  rw [hc] at h1
  push_cast at h1
  generalize (c : ZMod 4) = d at h1
  revert d
  decide

/-- The cable with `m` parallel copies of a framed knot of Euclidean 3-space has `m` times its
framing. -/
theorem framing_cable_knot {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (m : ℕ) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => m).framing =
      m * (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b fun _ => 1).framing := by
  obtain ⟨lam, h⟩ := exists_linkingMatrix_cable hb
  rw [(h fun _ => m).1, (h fun _ => 1).1]
  simp

/-- The band with `k` full twists around the unit circle of the plane `z = 0`.  Its edge `t = 1`
is the unit circle, its edge `t = -1` is the closed curve
`s ↦ (cos 2πs, sin 2πs, cos 2πks) / (√2 - sin 2πks)`, which winds `k` times around the circle,
and the band is the union of the segments joining the points of the two edges with the same
`s`. -/
noncomputable def twist (k : ℤ) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
  !₂[(1 + p.2) / 2 * Real.cos (2 * Real.pi * p.1) + (1 - p.2) / 2 *
      (Real.cos (2 * Real.pi * p.1) / (√2 - Real.sin (k * (2 * Real.pi * p.1)))),
    (1 + p.2) / 2 * Real.sin (2 * Real.pi * p.1) + (1 - p.2) / 2 *
      (Real.sin (2 * Real.pi * p.1) / (√2 - Real.sin (k * (2 * Real.pi * p.1)))),
    (1 - p.2) / 2 *
      (Real.cos (k * (2 * Real.pi * p.1)) / (√2 - Real.sin (k * (2 * Real.pi * p.1))))]

/-- The band `twist k` is the twisted band of the lemma files. -/
theorem twist_eq_twistedBand (k : ℤ) : twist k = twistedBand k := by
  funext p
  simp [twist, twistedBand, GaussLinking.planeCircle, GaussLinking.parallelCurve]

/-- The band with `k` full twists is a family of bands, with one band. -/
theorem isBandFamily_twist (k : ℤ) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) := by
  rw [twist_eq_twistedBand]
  exact isBandFamily_twistedBand k

/-- The band with `k` full twists has framing `k`: taken once, the cable is a framed knot whose
two edges have linking number `k`. -/
theorem framing_cable_twist_one (k : ℤ) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) fun _ => 1).framing =
      k := by
  have hK : (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) (fun _ => 1) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun _ : Fin 1 => twist k) :=
    congrArg _ (cable_one (isBandFamily_twist k) ⟨_, 1, _, isBandFamily_twist k, rfl⟩ rfl)
  refine FramedLink.framing_eq_of_framingIntegral_eq _ (isBandFamily_twist k) hK ?_
  rw [twist_eq_twistedBand]
  simp [framingIntegral, gaussLinking_edgeCurve_twistedBand]

/-- **The cables of the twisted bands.**  The cable with `m` parallel copies of the band with
`k` full twists has total framing `m * k`: each copy is again twisted `k` times. -/
theorem framing_cable_twist (k : ℤ) (m : ℕ) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) fun _ => m).framing =
      m * k := by
  rw [framing_cable_knot (isBandFamily_twist k), framing_cable_twist_one]

/-- The cable with `m` parallel copies of the band with `k` full twists has total self-linking
number `m ^ 2 * k` modulo `4`: any two of the copies are linked `k` times. -/
theorem selfLinking_cable_twist (k : ℤ) (m : ℕ) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) fun _ => m).selfLinking =
      (((m : ℤ) ^ 2 * k : ℤ) : ZMod 4) := by
  rw [selfLinking_cable_knot (isBandFamily_twist k), framing_cable_twist_one]

/-- The cable remembers the framing: the cables with `m ≥ 1` parallel copies of two bands with
different numbers of full twists are not isotopic. -/
theorem cable_twist_isotopic_iff (k k' : ℤ) {m : ℕ} (hm : m ≠ 0) :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) fun _ => m).IsotopicB
        (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k') fun _ => m) ↔
      k = k' := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.EqvGen.refl _⟩
  have h1 := h.framing_eq
  rw [framing_cable_twist, framing_cable_twist] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hm) h1

/-- The heights of the points of a twisted band are at most `3` in absolute value. -/
theorem abs_twist_apply_two_le (k : ℤ) {s t : ℝ} (ht : |t| ≤ 1) : |twist k (s, t) 2| ≤ 3 := by
  have hD : 1 / 3 ≤ √2 - Real.sin (k * (2 * Real.pi * s)) := by
    have h1 : (4 / 3 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 := Real.sin_le_one (k * (2 * Real.pi * s))
    linarith
  have hD0 : 0 < √2 - Real.sin (k * (2 * Real.pi * s)) := by linarith
  have hc : |Real.cos (k * (2 * Real.pi * s)) / (√2 - Real.sin (k * (2 * Real.pi * s)))| ≤ 3 := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have := Real.abs_cos_le_one (k * (2 * Real.pi * s))
    linarith
  have ht2 : |(1 - t) / 2| ≤ 1 := by
    rw [abs_le] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have hval : twist k (s, t) 2 = (1 - t) / 2 *
      (Real.cos (k * (2 * Real.pi * s)) / (√2 - Real.sin (k * (2 * Real.pi * s)))) := by
    simp [twist]
  rw [hval, abs_mul]
  calc |(1 - t) / 2| * |Real.cos (k * (2 * Real.pi * s)) /
        (√2 - Real.sin (k * (2 * Real.pi * s)))| ≤ 1 * 3 :=
        mul_le_mul ht2 hc (abs_nonneg _) zero_le_one
    _ = 3 := by norm_num

/-- The points of a twisted band differ in height by at most `6`. -/
theorem twist_apply_two_sub_le (k : ℤ) :
    ∀ x ∈ bandSet (fun _ : Fin 1 => twist k), ∀ y ∈ bandSet (fun _ : Fin 1 => twist k),
      x 2 - y 2 ≤ 6 := by
  rintro x ⟨i, s, t, ht, rfl⟩ y ⟨j, s', t', ht', rfl⟩
  have h1 := abs_le.1 (abs_twist_apply_two_le k (s := s) ht)
  have h2 := abs_le.1 (abs_twist_apply_two_le k (s := s') ht')
  linarith [h1.2, h2.1]

/-- The two links of the next test are told apart by their total self-linking numbers modulo
`4`: the cable with two parallel copies of the band with one full twist has `0`, because the two
copies are linked once, and the union of the band and of its translate by the height `10` has
`2`. -/
theorem selfLinking_cable_two_twist_stack :
    (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist 1) fun _ => 2).selfLinking =
        0 ∧
      (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
          bandSet (fun _ : Fin 1 => twist 1))).selfLinking = 2 := by
  refine ⟨?_, ?_⟩
  · rw [selfLinking_cable_twist]
    decide
  · rw [selfLinking_stack_knot (isBandFamily_twist 1) (twist_apply_two_sub_le 1) (by norm_num),
      framing_cable_twist_one]
    decide

/-- **Two parallel copies of the band with one full twist are not its square.**  The cable with
two parallel copies of the band with one full twist is not isotopic to the union of the band and
of its translate by the height `10`, which lies above it. -/
theorem not_isotopic_cable_two_twist_stack :
    ¬ (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist 1) fun _ => 2).IsotopicB
      (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (bandSet (fun _ : Fin 1 => twist 1) ∪
          (fun x => x + EuclideanSpace.single 2 10) '' bandSet (fun _ : Fin 1 => twist 1))) := by
  refine not_isotopic_cable_two_stack (isBandFamily_twist 1) (twist_apply_two_sub_le 1)
    (by norm_num) ?_
  rw [framing_cable_twist_one]
  exact odd_one

end Framing

/-! ### Two parallel copies and the square in the skein module of Euclidean 3-space -/

section Linking

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The union of the band with one full twist and of its translate by the height `10` is a framed
link with two components. -/
theorem numComponents_twist_stack :
    (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
        bandSet (fun _ : Fin 1 => twist 1))).numComponentsB = 2 := by
  have hb := (isBandFamily_twist 1).append_add_vertical (twist_apply_two_sub_le 1)
    (show (6 : ℝ) < 10 by norm_num)
  have h1 := coe_ofSet_bandSet hb
  rw [bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 10)
    (fun _ : Fin 1 => twist 1)] at h1
  refine FramedLink.numComponents_eq hb ?_
  rw [h1, bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 10)
    (fun _ : Fin 1 => twist 1)]

/-- **A linear functional on the skein module of `ℝ³` that sees the twists.**  When
`A ^ 12 = 1`, the skein module of Euclidean 3-space with its standard orientation has a linear
functional with the value `(-A² - A⁻²) ^ c * (-A³) ^ σ` on the class of a framed link with `c`
components and total self-linking number `σ` modulo `4`.  Its value on the class of the cable
with `m` parallel copies of the band with `k` full twists is `(-A² - A⁻²) ^ m * (-A³) ^ σ` with
`σ` the residue of `m ^ 2 * k` modulo `4`, and its value on the class of the union of the band
with one full twist and of its translate by the height `10` is `(-A² - A⁻²) ^ 2 * (-A³) ^ 2`. -/
theorem exists_functional_cable_twist (hA : A ^ 12 = 1) :
    ∃ f : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R,
      (∀ (k : ℤ) (m : ℕ), f (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
          (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist k) fun _ => m)) =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m *
          (-(A : R) ^ 3) ^ (((m : ℤ) ^ 2 * k : ℤ) : ZMod 4).val) ∧
      f (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
          (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
              bandSet (fun _ : Fin 1 => twist 1)))) =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (-(A : R) ^ 3) ^ 2 := by
  have hu : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by
    simp [linkingUnit]
  refine ⟨linkingFunctional R A hA, fun k m => ?_, ?_⟩
  · rw [linkingFunctional_mk, linkingValue, numComponents_cable (isBandFamily_twist k),
      selfLinking_cable_twist, hu, Fin.sum_univ_one]
  · rw [linkingFunctional_mk, linkingValue, numComponents_twist_stack,
      selfLinking_cable_two_twist_stack.2, hu]
    rfl

/-- **Two parallel copies of the band with one full twist are not its square in the skein
module.**  Over a domain in which `2 ≠ 0`, at a primitive twelfth root of unity `A`, the class of
the cable with two parallel copies of the band with one full twist is not the class of the union
of the band and of its translate by the height `10`. -/
theorem mk_cable_two_twist_ne_mk_stack [IsDomain R] (hA : IsPrimitiveRoot A 12) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist 1) fun _ => 2) ≠
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
            bandSet (fun _ : Fin 1 => twist 1))) := by
  obtain ⟨f, h1, h2⟩ := exists_functional_cable_twist A hA.pow_eq_one
  intro h
  have h1 := h1 1 2
  rw [h, h2] at h1
  have h3 : ((((2 : ℕ) : ℤ) ^ 2 * 1 : ℤ) : ZMod 4).val = 0 := by decide
  rw [h3, pow_zero, mul_one] at h1
  have hne : ∀ l : ℕ, l ≠ 0 → l < 12 → (A : R) ^ l ≠ 1 := fun l h0 hl hl1 =>
    hA.pow_ne_one_of_pos_of_lt h0 hl (Units.ext (by rw [Units.val_pow_eq_pow_val, hl1]; rfl))
  have h12 : (A : R) ^ 12 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one]
    rfl
  have hac : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6 : (A : R) ^ 6 + 1 = 0 :=
    (mul_eq_zero.1 (show ((A : R) ^ 6 - 1) * ((A : R) ^ 6 + 1) = 0 by
      linear_combination h12)).resolve_left (sub_ne_zero.2 (hne 6 (by norm_num) (by norm_num)))
  have h4 : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0 :=
    (mul_eq_zero.1 (show ((A : R) ^ 2 + 1) * ((A : R) ^ 4 - (A : R) ^ 2 + 1) = 0 by
      linear_combination h6)).resolve_left fun h' =>
        hne 4 (by norm_num) (by norm_num) (by linear_combination ((A : R) ^ 2 - 1) * h')
  have hδ : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = -1 := by
    linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * h4 +
      (((A : R) ^ 2 - 1) * (1 + (A : R) * ((A⁻¹ : Rˣ) : R))) * hac
  rw [hδ] at h1
  exact hne 6 (by norm_num) (by norm_num) (by linear_combination h1)

/-- The preceding test is not vacuous: it applies to the complex numbers with
`A = exp (2πi / 12)`. -/
theorem mk_cable_two_twist_ne_mk_stack_complex :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 12)) (Complex.exp_ne_zero _))
        (cable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ : Fin 1 => twist 1) fun _ => 2) ≠
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 12)) (Complex.exp_ne_zero _))
        (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
            bandSet (fun _ : Fin 1 => twist 1))) :=
  mk_cable_two_twist_ne_mk_stack _ (IsPrimitiveRoot.coe_units_iff.1
    (by simpa using Complex.isPrimitiveRoot_exp 12 (by norm_num)))

end Linking

end Skein.CableSanity
