import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GraphStep
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ZeroLevel

/-!
# Values of the data of graphs over a strip

A site is a tangle that is a graph over a strip of one band and admissible at the zero levels of
the others. New data on the site give a tangle, and so a value at each level of the strip. It is
constant along admissible families of data and along levels at which all data are admissible.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*}

/-- A tangle that is a graph over the strip of levels in `Icc a c` of the band `e` and admissible at
the zero levels of the other bands; its data may be changed at the levels in `Icc a' c'`. -/
structure GraphSite (b : ι → LevelBand F) (e : ι) (N : ℕ) where
  /-- The number of loops. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The strands. -/
  strands : Strands F numLoops numArcs
  isTangle : IsTangle strands
  /-- The signs of the ends. -/
  state : Fin numArcs × Bool → ℤˣ
  /-- The lower end of the strip. -/
  a : ℝ
  /-- The lower end of the changes. -/
  a' : ℝ
  /-- The upper end of the changes. -/
  c' : ℝ
  /-- The upper end of the strip. -/
  c : ℝ
  lt_lower : a < a'
  lt_upper : c' < c
  /-- The data of the graph. -/
  data : GraphData N
  isProper : data.IsProper a c
  isGraphOn : IsGraphOn (b e) a c strands data
  others : ∀ i ≠ e, IsAdmissibleAt (b i) 0 strands

variable {b : ι → LevelBand F} {e : ι} {N : ℕ} {V : Type*}

namespace GraphSite

variable (S : GraphSite b e N)

/-- The data that may be put on the site. -/
structure Allows (H : GraphData N) : Prop where
  proper : H.IsProper S.a S.c
  agree : S.data.AgreeOutside H S.a' S.c'

/-- The site allows its own data. -/
lemma allows_data : S.Allows S.data := ⟨S.isProper, fun _ _ _ => rfl⟩

/-- The tangle with new data. -/
def tangle {H : GraphData N} (hH : S.Allows H) : StatedTangle F :=
  reshapeTangle S.isGraphOn S.isProper S.isTangle S.lt_lower S.lt_upper hH.proper hH.agree S.state

/-- The strands of the tangle with new data are the reshaped strands. -/
lemma strands_tangle {H : GraphData N} (hH : S.Allows H) :
    (S.tangle hH).strands = reshapeStrands (b e) S.a S.c S.data H S.strands :=
  StatedTangle.strands_ofStrands _ _ _

/-- The levels zero, except `y` at the band of the site. -/
def levels [DecidableEq ι] (_S : GraphSite b e N) (y : ℝ) : ι → ℝ := update (fun _ => 0) e y

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
include hb

/-- A line of another band misses the strip of the site. -/
lemma disjoint_line {i : ι} (hi : i ≠ e) (r : ℝ) :
    Disjoint ((b i).strip r r) ((b e).strip S.a' S.c') :=
  Disjoint.mono ((b i).strip_subset_range _ _) ((b e).strip_subset_range _ _) (hb hi)

/-- With data admissible at a level of the strip the tangle is admissible there. -/
lemma isAdmissible [DecidableEq ι] {H : GraphData N} (hH : S.Allows H) {y : ℝ}
    (hy : y ∈ Icc S.a S.c) (hadm : H.IsAdmissibleLevel y) :
    IsAdmissible b (S.levels y) (S.tangle hH).strands := by
  refine (S.strands_tangle hH).symm ▸ IsAdmissible.reshape S.isGraphOn S.isProper S.isTangle
    S.lt_lower S.lt_upper hH.proper hH.agree fun i => ?_
  by_cases hi : i = e
  · subst hi
    exact .inl ⟨rfl, by simpa [levels] using hy, by simpa [levels] using hadm⟩
  · refine Or.inr ?_
    rw [levels, update_of_ne hi]
    exact ⟨S.others i hi, S.disjoint_line hb hi 0⟩

variable [Finite ι] [DecidableEq ι]

open scoped Classical in
/-- The value of data at a level of the band of the site. -/
def value (v : StatedTangle F → V) (y : ℝ) (H : GraphData N) : V :=
  if hH : S.Allows H then levelValue hb v (S.levels y) (S.tangle hH)
  else levelValue hb v (S.levels y) (S.tangle S.allows_data)

/-- The value of allowed data. -/
lemma value_eq (v : StatedTangle F → V) (y : ℝ) {H : GraphData N}
    (hH : S.Allows H) : S.value hb v y H = levelValue hb v (S.levels y) (S.tangle hH) :=
  dif_pos hH

variable {v : StatedTangle F → V} (hP : IsStepInvariant b v)
include hP

/-- The value is constant along a family of data admissible at the level. -/
theorem value_eq_of_family {y : ℝ} (hy : y ∈ Icc S.a S.c) {H : ℝ → GraphData N}
    (hp : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (H q.1).place j q.2)
    (hw : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (H q.1).vector j q.2)
    (hH : ∀ l ∈ Icc (0 : ℝ) 1, (H l).IsProper S.a S.c)
    (hG : ∀ l, S.data.AgreeOutside (H l) S.a' S.c')
    (hadm : ∀ l ∈ Icc (0 : ℝ) 1, (H l).IsAdmissibleLevel y) :
    S.value hb v y (H 0) = S.value hb v y (H 1) := by
  rw [S.value_eq hb v y ⟨hH 0 ⟨le_rfl, zero_le_one⟩, hG 0⟩,
    S.value_eq hb v y ⟨hH 1 ⟨zero_le_one, le_rfl⟩, hG 1⟩]
  refine levelValue_eq_of_step hP (isAdmissibleStep_reshape S.isGraphOn S.isProper S.isTangle
    S.lt_lower S.lt_upper hp hw hH hG (fun l hl i => ?_) S.state)
  by_cases hi : i = e
  · subst hi
    exact .inl ⟨rfl, by simpa [levels] using hy, by simpa [levels] using hadm l hl⟩
  · refine Or.inr ?_
    rw [levels, update_of_ne hi]
    exact ⟨S.others i hi, S.disjoint_line hb hi 0⟩

/-- Data admissible at all levels between two have one value at them. -/
theorem value_eq_of_levels {y y' : ℝ} (hyy : y ≤ y') (hy : S.a ≤ y) (hy' : y' ≤ S.c)
    {H : GraphData N} (hH : S.Allows H) (hadm : ∀ x ∈ Icc y y', H.IsAdmissibleLevel x) :
    S.value hb v y H = S.value hb v y' H := by
  set τ := fun i => (LevelShift.exists_shift (S.levels y i) 0).choose
  have hτ : ∀ i, (τ i).toFun (S.levels y i) = 0 := fun i =>
    (LevelShift.exists_shift (S.levels y i) 0).choose_spec
  set τ' := fun i => (LevelShift.exists_shift (S.levels y' i) 0).choose
  have hτ' : ∀ i, (τ' i).toFun (S.levels y' i) = 0 := fun i =>
    (LevelShift.exists_shift (S.levels y' i) 0).choose_spec
  rw [S.value_eq hb v y hH, S.value_eq hb v y' hH]
  refine hP _ _ (isAdmissibleStep_interpolate hb τ τ' _ fun l hl => ?_)
  set σ := fun i => (τ i).interpolate (τ' i) l hl
  have hle : ∀ i, S.levels y i ≤ S.levels y' i := fun i => by
    by_cases hi : i = e
    · subst hi; simpa [levels] using hyy
    · simp [levels, hi]
  have hex : ∀ i, ∃ r ∈ Icc (S.levels y i) (S.levels y' i), (σ i).toFun r = 0 := fun i => by
    have h₁ : (σ i).toFun (S.levels y i) ≤ 0 := by
      have := (τ' i).strictMono.monotone (hle i)
      rw [hτ'] at this
      show (1 - l) * (τ i).toFun _ + l * (τ' i).toFun _ ≤ 0
      rw [hτ]
      nlinarith [hl.1]
    have h₂ : 0 ≤ (σ i).toFun (S.levels y' i) := by
      have := (τ i).strictMono.monotone (hle i)
      rw [hτ] at this
      show 0 ≤ (1 - l) * (τ i).toFun _ + l * (τ' i).toFun _
      rw [hτ']
      nlinarith [hl.2]
    exact intermediate_value_Icc (hle i) (σ i).contDiff.continuous.continuousOn ⟨h₁, h₂⟩
  choose r hr hr0 using hex
  have hry : r e ∈ Icc y y' := by simpa [levels] using hr e
  have hre : r = S.levels (r e) := funext fun i => by
    by_cases hi : i = e
    · subst hi; simp [levels]
    · simpa [levels, hi] using hr i
  have hA := S.isAdmissible hb hH (y := r e) ⟨hy.trans hry.1, hry.2.trans hy'⟩ (hadm _ hry)
  rw [← hre] at hA
  simpa only [hr0] using hA.shift hb σ (S.tangle hH).isTangle_strands

end GraphSite

end Canon.Skein
