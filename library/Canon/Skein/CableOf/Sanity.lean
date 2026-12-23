/-
Tests for parallel copies of a framed link.
-/
import Canon.Skein.CableOf
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CablePower
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.ComponentCount

/-!
# Tests for `Skein.FramedLink.IsCableOf`

Example: in `ℂ × ℝ`, the two cylinders `S¹ × [-1, -1/3]` and `S¹ × [1/3, 1]` are two parallel
copies of the cylinder `S¹ × [-1, 1]`, the unit circle with its vertical framing.

Properties: a framed link consists of `k` parallel copies of `L` exactly when, for some band
family sweeping out `L`, its points are those of `k` parallel strips of every band, namely the
intervals kept when the interval from `-1` to `1` is cut into `2 * k - 1` equal intervals and
every other one is kept; zero copies give the empty link and one copy gives the link itself;
parallel copies exist for every framed link and every `k`, lie inside the link, and `k` copies
of a link with `n` components have `k * n` components.

Value: for a simple closed curve of a surface `F` with its vertical framing in `F × ℝ`, the `k`
parallel copies at the heights of these `k` intervals have, in the skein algebra of `F`, the
class of the `k`-th power of the curve; so two parallel copies of the cylinder are its square.

Independence of the parametrisation: in a Hausdorff manifold any two framed links made of `k`
parallel copies of the same framed link are isotopic. The parallel copies cut out by a band
family do not change when the cores are reversed, the bands turned over, the starting points
moved or the bands reordered, and any `k` disjoint sub-bands of every band, in place of the
parallel strips, give a link isotopic to them.

Non-examples: a framed knot is not two parallel copies of itself, and the empty link is not one
copy of a nonempty link.
-/

namespace Skein.CableOfSanity

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A framed link consists of `k` parallel copies of `L` exactly when, for some band family
sweeping out `L`, its points are the points of the images of the strips `ℝ × J`, where `J` runs
through the `k` intervals that are kept when the interval from `-1` to `1` is cut into
`2 * k - 1` equal intervals and every other one is kept, beginning with the first. -/
theorem isCableOf_iff_coe_eq [IsManifold I ∞ M] [T2Space M] (L' L : FramedLink I M) (k : ℕ) :
    L'.IsCableOf k L ↔ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧
      (L : Set M) = bandSet b ∧ (L' : Set M) = {x | ∃ i s t, (∃ j : ℕ, j < k ∧
        -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
          t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)) ∧ b i (s, t) = x} := by
  have hset : ∀ {n : ℕ} (b : Fin n → ℝ × ℝ → M),
      {x | ∃ i s t, (∃ j : ℕ, j < k ∧ -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
        t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)) ∧ b i (s, t) = x} =
      {x | ∃ i s t, t ∈ parallelStrip k ∧ b i (s, t) = x} := by
    intro n b
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, mem_parallelStrip_iff_Icc.2 ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, mem_parallelStrip_iff_Icc.1 ht, rfl⟩
  constructor
  · rintro ⟨n, b, hb, hL, rfl⟩
    exact ⟨n, b, hb, hL, (coe_cable hb _).trans (hset b).symm⟩
  · rintro ⟨n, b, hb, hL, hL'⟩
    exact ⟨n, b, hb, hL, FramedLink.ext ((hL'.trans (hset b)).trans (coe_cable hb _).symm)⟩

/-- The parallel cable of a band family with `k` copies of every band consists of `k` parallel
copies of the framed link swept out by the family. -/
theorem isCableOf_cable [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : ℕ) :
    (cable I b fun _ => k).IsCableOf k (FramedLink.ofSet I (bandSet b)) :=
  ⟨n, b, hb, FramedLink.coe_ofSet_bandSet hb, rfl⟩

/-- Zero parallel copies of a framed link form the empty link, and nothing else does. -/
theorem isCableOf_zero_iff [IsManifold I ∞ M] [T2Space M]
    (L' L : FramedLink I M) : L'.IsCableOf 0 L ↔ L' = ∅ := by
  constructor
  · rintro ⟨n, b, -, -, rfl⟩
    exact cable_zero b
  · rintro rfl
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    exact ⟨n, b, hb, hL, (cable_zero b).symm⟩

/-- One parallel copy of a framed link is the link itself, and nothing else is. -/
theorem isCableOf_one_iff [IsManifold I ∞ M] [T2Space M] (L' L : FramedLink I M) : L'.IsCableOf 1 L
    ↔ L' = L := by
  constructor
  · rintro ⟨n, b, hb, hL, rfl⟩
    exact cable_one hb L hL
  · rintro rfl
    obtain ⟨n, b, hb, hL⟩ := L'.exists_bands
    exact ⟨n, b, hb, hL, (cable_one hb L' hL).symm⟩

/-- Every framed link has `k` parallel copies, for every `k`. -/
theorem exists_isCableOf [T2Space M] [IsManifold I ∞ M] (L : FramedLink I M) (k : ℕ) :
    ∃ L' : FramedLink I M, L'.IsCableOf k L := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact ⟨cable I b fun _ => k, n, b, hb, hL, rfl⟩

/-- Parallel copies of a framed link lie inside it. -/
theorem coe_subset_of_isCableOf [IsManifold I ∞ M] [T2Space M] {L' L : FramedLink I M} {k : ℕ}
    (h : L'.IsCableOf k L) :
    (L' : Set M) ⊆ L := by
  obtain ⟨n, b, hb, hL, rfl⟩ := h
  rw [hL, coe_cable hb]
  rintro x ⟨i, s, t, ht, rfl⟩
  exact ⟨i, s, t, parallelStrip_subset k ht, rfl⟩

/-- In a Hausdorff manifold, `k` parallel copies of a framed link with `n` components have
`k * n` components. -/
theorem card_connectedComponents_of_isCableOf [IsManifold I ∞ M] [T2Space M] {L' L : FramedLink I M}
    {k : ℕ}
    (h : L'.IsCableOf k L) :
    Nat.card (ConnectedComponents (L' : Set M)) =
      k * Nat.card (ConnectedComponents (L : Set M)) := by
  obtain ⟨n, b, hb, hL, rfl⟩ := h
  rw [hL, hb.card_connectedComponents, coe_cable_eq_bandSet_cableBands hb,
    (hb.cableBands _).card_connectedComponents]
  simp [mul_comm]

/-- The parallel copies of a framed link are determined up to isotopy: in a Hausdorff manifold,
any two framed links that consist of `k` parallel copies of the same framed link are isotopic,
whatever band families they were cut out of. -/
theorem isotopic_of_isCableOf [IsManifold I ∞ M] [T2Space M] {L₁ L₂ L : FramedLink I M} {k : ℕ}
    (h₁ : L₁.IsCableOf k L) (h₂ : L₂.IsCableOf k L) : L₁.IsotopicB L₂ := by
  obtain ⟨n, b, hb, hL, rfl⟩ := h₁
  obtain ⟨n', b', hb', hL', rfl⟩ := h₂
  exact FramedLink.isotopic_cable_const hb' hb (hL'.symm.trans hL) k

/-- Parallel copies do not depend on the directions of the cores, on the sides of the bands, on
the starting points of the cores, or on the order of the bands. If the band family `b` sweeps
out `L`, then the bands `(s, t) ↦ b (σ i) (ε i * s + c i, δ i * t)`, with signs `ε i`, `δ i`,
shifts `c i` and a permutation `σ`, cut out the same `k` parallel copies of `L` as `b`: the
images of their `k` strips, the intervals kept when the interval from `-1` to `1` is cut into
`2 * k - 1` equal intervals and every other one is kept, form the parallel cable of `b`. -/
theorem isCableOf_of_reparametrisation [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) (k : ℕ) (σ : Equiv.Perm (Fin n))
    (ε δ c : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    {L' : FramedLink I M}
    (hL' : (L' : Set M) = {x | ∃ i s t, (∃ j : ℕ, j < k ∧
      -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
        t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)) ∧
      b (σ i) (ε i * s + c i, δ i * t) = x}) :
    L'.IsCableOf k L ∧ L' = cable I b fun _ => k := by
  replace hL' : (L' : Set M) =
      {x | ∃ i s t, t ∈ parallelStrip k ∧ b (σ i) (ε i * s + c i, δ i * t) = x} := by
    rw [hL']
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, mem_parallelStrip_iff_Icc.2 ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, mem_parallelStrip_iff_Icc.1 ht, rfl⟩
  have hmem : ∀ i t, t ∈ parallelStrip k → δ i * t ∈ parallelStrip k := by
    intro i t ht
    rcases hδ i with h | h
    · rw [h, one_mul]
      exact ht
    · rw [h, neg_one_mul]
      exact neg_mem_parallelStrip_iff.2 ht
  have hset : (L' : Set M) = {x | ∃ i s t, t ∈ parallelStrip k ∧ b i (s, t) = x} := by
    rw [hL']
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨σ i, ε i * s + c i, δ i * t, hmem i t ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨σ.symm i, ε (σ.symm i) * (s - c (σ.symm i)), δ (σ.symm i) * t,
        hmem _ t ht, ?_⟩
      have h1 : ε (σ.symm i) * (ε (σ.symm i) * (s - c (σ.symm i))) + c (σ.symm i) = s := by
        rcases hε (σ.symm i) with h | h <;> rw [h] <;> ring
      have h2 : δ (σ.symm i) * (δ (σ.symm i) * t) = t := by
        rcases hδ (σ.symm i) with h | h <;> rw [h] <;> ring
      rw [Equiv.apply_symm_apply, h1, h2]
  have hcable : L' = cable I b fun _ => k := FramedLink.ext (hset.trans (coe_cable hb _).symm)
  exact ⟨⟨n, b, hb, hL, hcable⟩, hcable⟩

/-- The placement of the parallel strips does not matter up to isotopy. If the band family `b`
sweeps out `L`, then any `k` disjoint sub-bands of every band of `b`, over intervals
`[u j, v j]` inside `[-1, 1]` listed in increasing order, form a framed link that is isotopic to
a link of `k` parallel copies of `L`. -/
theorem exists_isCableOf_isotopic_of_subbands [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {L : FramedLink I M} (hL : (L : Set M) = bandSet b) (k : ℕ)
    (u v : ℕ → ℝ) (huv : ∀ j < k, u j < v j) (hlo : ∀ j < k, -1 ≤ u j) (hhi : ∀ j < k, v j ≤ 1)
    (hord : ∀ j' < k, ∀ j < j', v j < u j') (L'' : FramedLink I M)
    (hL'' : (L'' : Set M) =
      ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range k, Icc (u j) (v j))) :
    ∃ L' : FramedLink I M, L'.IsCableOf k L ∧ L'.IsotopicB L'' :=
  ⟨cable I b fun _ => k, ⟨n, b, hb, hL, rfl⟩,
    (FramedLink.cable_bandIsotopic hb (fun _ => k) (fun _ => u) (fun _ => v) (fun _ => huv)
      (fun _ => hlo) (fun _ => hhi) (fun _ => hord) L'' hL'').isotopic⟩

/-- The cylinder `S¹ × [-1, 1]` in `ℂ × ℝ` is a framed link, swept out by one band. -/
theorem coe_cylinder :
    ((FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} :
      FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) : Set (ℂ × ℝ)) =
      bandSet fun _ : Fin 1 => CircleBand.band :=
  (FramedLink.coe_ofSet ⟨1, _, CircleBand.isBandFamily_band, CircleBand.bandSet_band.symm⟩).trans
    CircleBand.bandSet_band.symm

/-- The union of the cylinders `S¹ × [-1, -1/3]` and `S¹ × [1/3, 1]` in `ℂ × ℝ` is a framed
link. -/
theorem coe_two_cylinders :
    ((FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∪ Icc (1 / 3) 1} :
      FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) : Set (ℂ × ℝ)) =
      {x : ℂ × ℝ | ∃ (_ : Fin 1) (s t : ℝ), t ∈ parallelStrip 2 ∧ CircleBand.band (s, t) = x} := by
  have h : {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∪ Icc (1 / 3) 1} =
      {x : ℂ × ℝ | ∃ (_ : Fin 1) (s t : ℝ), t ∈ parallelStrip 2 ∧ CircleBand.band (s, t) = x} := by
    rw [← CircleBand.image_band_prod, ← parallelStrip_two]
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, ht, rfl⟩
    · rintro ⟨_, s, t, ht, rfl⟩
      exact ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
  rw [h]
  exact FramedLink.coe_ofSet ⟨_, cableBands (fun _ : Fin 1 => CircleBand.band) (fun _ => 2),
    CircleBand.isBandFamily_band.cableBands _, (bandSet_cableBands _ _).symm⟩

/-- In `ℂ × ℝ`, the union of the cylinders `S¹ × [-1, -1/3]` and `S¹ × [1/3, 1]` consists of two
parallel copies of the cylinder `S¹ × [-1, 1]`. -/
theorem isCableOf_two_cylinder :
    (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∪ Icc (1 / 3) 1}).IsCableOf 2
      (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) :=
  ⟨1, fun _ => CircleBand.band, CircleBand.isBandFamily_band, coe_cylinder,
    FramedLink.ext (coe_two_cylinders.trans (coe_cable CircleBand.isBandFamily_band _).symm)⟩

/-- The cylinder `S¹ × [-1, 1]` has one component. -/
theorem card_connectedComponents_cylinder :
    Nat.card (ConnectedComponents
      ((FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} :
        FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) : Set (ℂ × ℝ))) = 1 := by
  rw [coe_cylinder]
  exact CircleBand.isBandFamily_band.card_connectedComponents

/-- The cylinder `S¹ × [-1, 1]` is not two parallel copies of itself. -/
theorem not_isCableOf_two_cylinder_self :
    ¬ (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}).IsCableOf 2
      (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) := by
  intro h
  have h1 := card_connectedComponents_of_isCableOf h
  rw [card_connectedComponents_cylinder] at h1
  omega

/-- Zero parallel copies of the cylinder `S¹ × [-1, 1]` form the empty link. -/
theorem isCableOf_zero_cylinder :
    (∅ : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)).IsCableOf 0
      (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) :=
  (isCableOf_zero_iff _ _).2 rfl

/-- The empty link is not one parallel copy of the cylinder `S¹ × [-1, 1]`. -/
theorem not_isCableOf_one_empty_cylinder :
    ¬ (∅ : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)).IsCableOf 1
      (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) := by
  intro h
  have h1 := (isCableOf_one_iff _ _).1 h
  have h2 := card_connectedComponents_cylinder
  rw [← h1, FramedLink.coe_empty] at h2
  have : IsEmpty (ConnectedComponents (∅ : Set (ℂ × ℝ))) :=
    ⟨fun c => c.exists_rep.elim fun x _ => x.2.elim⟩
  rw [Nat.card_of_isEmpty] at h2
  exact zero_ne_one h2

section Vertical

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- In a thickened surface `F × ℝ`, the product of a simple closed curve of `F` with `k`
intervals of heights, those kept when the interval from `-1` to `1` is cut into `2 * k - 1`
equal intervals and every other one is kept, consists of `k` parallel copies of the vertical
annulus over the curve, its product with the interval `[-1, 1]`. -/
theorem isCableOf_vertical [IsManifold I ∞ F] [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (k : ℕ) {K L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (-1) 1)
    (hL : (L : Set (F × ℝ)) = range γ ×ˢ {t | ∃ j : ℕ, j < k ∧
      -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
        t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)}) : L.IsCableOf k K := by
  have hstrip : {t : ℝ | ∃ j : ℕ, j < k ∧ -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
      t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)} = parallelStrip k := by
    ext t
    exact mem_parallelStrip_iff_Icc.symm
  rw [hstrip] at hL
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1 :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
      (fun _ => hinj) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hint)
  refine ⟨1, fun _ => verticalBand γ (fun _ => 0) 1, hb, ?_, FramedLink.ext ?_⟩
  · rw [hK, bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const]
    norm_num
  · rw [hL, coe_cable hb]
    ext ⟨x, y⟩
    simp only [mem_prod, mem_range, mem_ofPred_eq, verticalBand_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s, rfl⟩, hy⟩
      exact ⟨0, s, y, hy, rfl, by ring⟩
    · rintro ⟨_, s, t, ht, rfl, rfl⟩
      refine ⟨⟨s, rfl⟩, ?_⟩
      rw [zero_add, one_mul]
      exact ht

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- For a simple closed curve of a surface `F` with its vertical framing in `F × ℝ`, the product
of the curve with the `k` intervals of heights kept when the interval from `-1` to `1` is cut
into `2 * k - 1` equal intervals and every other one is kept consists of `k` parallel copies of
the vertical annulus over the curve, and its class in the skein algebra of `F` is the `k`-th
power of the class of the annulus. -/
theorem isCableOf_vertical_and_mk_eq_pow [T2Space F] (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (k : ℕ) {K L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (-1) 1)
    (hL : (L : Set (F × ℝ)) = range γ ×ˢ {t | ∃ j : ℕ, j < k ∧
      -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
        t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)}) :
    L.IsCableOf k K ∧ SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A K ^ k := by
  refine ⟨isCableOf_vertical hγ hγp himm hinj hint k hK hL, ?_⟩
  have hstrip : {t : ℝ | ∃ j : ℕ, j < k ∧ -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) ≤ t ∧
      t ≤ -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1)} = parallelStrip k := by
    ext t
    exact mem_parallelStrip_iff_Icc.symm
  rw [hstrip] at hL
  exact mk_prod_parallelStrip_eq_pow o R A hγ hγp himm hinj hint hK k L hL

end Vertical

/-- In the skein algebra of the plane, the class of the two parallel copies `S¹ × [-1, -1/3]` and
`S¹ × [1/3, 1]` of the cylinder `S¹ × [-1, 1]` is the square of the class of the cylinder. -/
theorem mk_two_cylinders_eq_sq (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (R : Type*) [CommRing R]
    (A : Rˣ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
          {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∪ Icc (1 / 3) 1}) =
      SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) ^ 2 := by
  refine mk_prod_parallelStrip_eq_pow o R A (contMDiff_iff_contDiff.2 CircleBand.contDiff_curve)
    CircleBand.periodic_curve CircleBand.mfderiv_curve_ne_zero
    (fun t t' h => CircleBand.curve_eq_imp h) (fun _ => BoundarylessManifold.isInteriorPoint)
    ?_ 2 _ ?_
  · rw [coe_cylinder, CircleBand.bandSet_band, CircleBand.range_curve]
    ext x
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  · rw [coe_two_cylinders, CircleBand.range_curve]
    have h := CircleBand.image_band_prod (parallelStrip 2)
    ext x
    constructor
    · rintro ⟨_, s, t, ht, rfl⟩
      have hx : CircleBand.band (s, t) ∈ CircleBand.band '' (univ ×ˢ parallelStrip 2) :=
        ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
      rw [h] at hx
      exact hx
    · intro hx
      have hx' : x ∈ CircleBand.band '' (univ ×ˢ parallelStrip 2) := by
        rw [h]
        exact hx
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
      exact ⟨0, s, t, ht, rfl⟩

end Skein.CableOfSanity
