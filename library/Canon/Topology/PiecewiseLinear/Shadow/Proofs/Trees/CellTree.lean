/-
Trees in the three-cell with discs in its boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Shell
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.HandleCalculus.Collapse.Staircase
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.TreeBody

/-!
# Trees in the cube with discs in its boundary

The cube with finitely many disjoint discs in its boundary collapses onto a tree with these discs,
the tree meeting each disc in its centre.  The shell between an inner cube and the boundary is a
product; it collapses onto the inner sphere with the columns over the discs, and these onto the
discs, their bottoms and the columns over the centres.  The inner cube collapses onto a tree with
leaves at the bottoms of these columns.  The columns over the discs are charts of the tree at its
leaves.  With two or more discs the tree has flows with prescribed ends at them.

## Main results

* `HandleCalculus.Shadow.exists_isColumnFamily`: the columns over the discs.
* `HandleCalculus.Shadow.exists_cellTree`: the tree with its charts at the leaves.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Filter Topology Geometry Geometry.SimplicialComplex
open Canon (coneOver halfSpaceInter IsPiecewiseAffineOn plSphere)
open Canon.GluingSpines

/-- The inequalities of the cube of radius `ε`. -/
def cubeForms (n : ℕ) (ε : ℝ) : Finset ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := by
  classical
  exact (Finset.univ.image fun j => ContinuousAffineMap.const ℝ (Fin n → ℝ) ε +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toContinuousAffineMap) ∪
    Finset.univ.image fun j => ContinuousAffineMap.const ℝ (Fin n → ℝ) ε -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toContinuousAffineMap

/-- The cube is cut out by its inequalities. -/
theorem mem_cubeForms_iff {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} :
    (x ∈ halfSpaceInter (cubeForms n ε) ↔ ∀ j, |x j| ≤ ε) ∧
      ((∀ ℓ ∈ cubeForms n ε, 0 < ℓ x) ↔ ∀ j, |x j| < ε) ∧
      ((∃ ℓ ∈ cubeForms n ε, ℓ x = 0) ↔ ∃ j, x j = -ε ∨ x j = ε) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [halfSpaceInter, cubeForms, or_imp, forall_and, or_and_right, exists_or, abs_le, abs_lt,
      add_eq_zero_iff_neg_eq, sub_eq_zero, eq_comm]
  all_goals grind

/-- The cube of radius `ε` is bounded. -/
theorem isBounded_cubeForms (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Bornology.IsBounded (halfSpaceInter (cubeForms n ε)) :=
  (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := ε)).subset fun x hx => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hε]
    exact mem_cubeForms_iff.1.1 hx

/-- The cube is a compact polyhedron. -/
theorem isCompactPolyhedron_cube (n : ℕ) : IsCompactPolyhedron (Icc (-1 : Fin n → ℝ) 1) := by
  have : Icc (-1 : Fin n → ℝ) 1 = halfSpaceInter (cubeForms n 1) := by
    ext z
    rw [mem_cubeForms_iff.1]
    simp [Pi.le_def, forall_and, abs_le]
  exact this ▸ isCompactPolyhedron_halfSpaceInter _ (isBounded_cubeForms _ zero_le_one)

/-- The boundary of a cube is a compact polyhedron. -/
theorem isCompactPolyhedron_plSphere (n : ℕ) : IsCompactPolyhedron (plSphere n) := by
  classical
  let pr (i : Fin (n + 1)) : (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).toContinuousAffineMap
  let side (i : Fin (n + 1) × Bool) : Set (Fin (n + 1) → ℝ) :=
    halfSpaceInter (insert (bif i.2 then pr i.1 - ContinuousAffineMap.const ℝ _ 1
      else -pr i.1 - ContinuousAffineMap.const ℝ _ 1) (cubeForms (n + 1) 1))
  have : plSphere n = ⋃ i, side i := by
    ext x
    simp only [plSphere, Canon.plBall, mem_ofPred_eq, mem_iUnion, Prod.exists, Bool.exists_bool]
    have key : ∀ ℓ : (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ,
        x ∈ halfSpaceInter (insert ℓ (cubeForms (n + 1) 1)) ↔ 0 ≤ ℓ x ∧ ∀ j, |x j| ≤ 1 := by
      intro ℓ
      rw [← mem_cubeForms_iff.1]
      simp [halfSpaceInter]
    simp only [side, key, cond_false, cond_true]
    simp [pr]
    grind
  rw [this]
  exact isCompactPolyhedron_iUnion fun i => isCompactPolyhedron_halfSpaceInter _
    ((isBounded_cubeForms _ zero_le_one).subset fun x hx ℓ hℓ => hx ℓ (Finset.mem_insert_of_mem hℓ))

/-- The prism over the square collapses onto its ends and the segment over the centre. -/
theorem polyhedronCollapses_prism :
    PolyhedronCollapses (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(0 : ℝ)} ∪ Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(1 : ℝ)} ∪
        {0} ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let ht : ((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap
  let pr : ((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap
  let sides : Finset (((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ) := (cubeForms 2 1).image fun ℓ => ℓ.comp pr
  let L : Finset (((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ) := insert ht (insert (ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) 1 - ht) sides)
  have hcube : ∀ z : Fin 2 → ℝ, z ∈ Icc (-1 : Fin 2 → ℝ) 1 ↔ ∀ j, |z j| ≤ 1 := fun z => by
    simp [Pi.le_def, forall_and, abs_le]
  have hsides : ∀ p : ((Fin 2 → ℝ) × ℝ), (∀ ℓ ∈ sides, 0 ≤ ℓ p) ↔ p.1 ∈ Icc (-1 : Fin 2 → ℝ) 1 := fun p => by
    rw [hcube, ← mem_cubeForms_iff.1]
    simp [sides, pr, halfSpaceInter]
  have hbody : halfSpaceInter L = Icc (-1 : Fin 2 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    simp only [halfSpaceInter, L, Finset.mem_insert, forall_eq_or_imp, mem_ofPred_eq, hsides p,
      mem_prod]
    simp [ht]
    tauto
  have hpos : ∀ c : ℝ, ∀ ℓ ∈ sides, 0 < ℓ ((0 : Fin 2 → ℝ), c) := by
    intro c ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hℓ
    exact mem_cubeForms_iff.2.1.2 (fun j => by simp [pr]) m hm
  have hhalf : ∀ ℓ ∈ L, 0 < ℓ ((0 : Fin 2 → ℝ), (1 / 2 : ℝ)) := by
    intro ℓ hℓ
    simp only [L, Finset.mem_insert] at hℓ
    rcases hℓ with rfl | rfl | hℓ
    · simp [ht]
    · simp [ht]; norm_num
    · exact hpos _ ℓ hℓ
  have hbdd : Bornology.IsBounded (halfSpaceInter L) :=
    hbody ▸ (isCompact_Icc.prod isCompact_Icc).isBounded
  have hend : ∀ c : ℝ, PolyhedronCollapses (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {c})
      {((0 : Fin 2 → ℝ), c)} := by
    intro c
    have hset : {p : ((Fin 2 → ℝ) × ℝ) | (∀ ℓ ∈ sides, 0 ≤ ℓ p) ∧
        ∀ ℓ ∈ ({ht - ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) c} : Finset (((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ)), ℓ p = 0} =
        Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {c} := by
      ext p
      simp [hsides p, ht, sub_eq_zero]
    have h := polyhedronCollapses_convexBody sides {ht - ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) c}
      (a := ((0 : Fin 2 → ℝ), c)) (hpos c) (by simp [ht])
      (hset ▸ (isCompact_Icc.prod isCompact_singleton).isBounded)
      (by simpa using isCompactPolyhedron_finset (∅ : Finset ((Fin 2 → ℝ) × ℝ))) (empty_subset _)
    rwa [hset, show insert ((0 : Fin 2 → ℝ), c) (coneOver ((0 : Fin 2 → ℝ), c) (∅ : Set ((Fin 2 → ℝ) × ℝ))) =
      {((0 : Fin 2 → ℝ), c)} by simp [coneOver]] at h
  have hpoly : ∀ c : ℝ, IsCompactPolyhedron (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {c}) := fun c => by
    obtain ⟨S, -, hS, hSs, -, -⟩ := hend c
    exact ⟨S, hS, hSs⟩
  set bot : Set ((Fin 2 → ℝ) × ℝ) := Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(0 : ℝ)} with hbot
  set top : Set ((Fin 2 → ℝ) × ℝ) := Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(1 : ℝ)} with htop
  have hends : ∀ p ∈ bot ∪ top, p ∈ halfSpaceInter L ∧ ∃ ℓ ∈ L, ℓ p = 0 := by
    rintro p (⟨hp, hp'⟩ | ⟨hp, hp'⟩) <;> rw [mem_singleton_iff] at hp' <;>
      refine ⟨hbody ▸ ⟨hp, by rw [hp']; simp⟩, ?_⟩
    · exact ⟨ht, Finset.mem_insert_self _ _, by simpa [ht] using hp'⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [ht, hp']⟩
  have hB : IsCompactPolyhedron (bot ∪ top) := isCompactPolyhedron_union (hpoly 0) (hpoly 1)
  have h1 := polyhedronCollapses_halfSpaceInter L hhalf hbdd hB hends
  obtain ⟨Tt, hTt, hTts⟩ := hpoly 1
  obtain ⟨To, hTo, hTos⟩ := isCompactPolyhedron_finset ({((0 : Fin 2 → ℝ), (0 : ℝ))} : Finset ((Fin 2 → ℝ) × ℝ))
  have h2 := polyhedronCollapses_union (hend 0) Tt hTt (by
    rintro p ⟨⟨-, hp⟩, hp'⟩
    rw [hTts] at hp'
    simp only [mem_singleton_iff] at hp
    exact absurd (hp.symm.trans hp'.2) zero_ne_one)
  have h3 := polyhedronCollapses_union (hend 1) To hTo (by
    rintro p ⟨⟨-, hp⟩, hp'⟩
    simp [hTos] at hp'
    simp only [mem_singleton_iff] at hp
    exact absurd (hp.symm.trans (by simp [hp'])) one_ne_zero)
  rw [hTts] at h2
  rw [hTos, Finset.coe_singleton, union_comm] at h3
  have h4 := polyhedronCollapses_trans h2 h3
  have h5 := polyhedronCollapses_trans h1
    (polyhedronCollapses_coneLift h4 (isRadialBase_boundary hhalf hends))
  rw [hbody] at h5
  suffices h : (bot ∪ top ∪ insert ((0 : Fin 2 → ℝ), (1 / 2 : ℝ)) (coneOver ((0, 1 / 2) : ((Fin 2 → ℝ) × ℝ))
      ({((0 : Fin 2 → ℝ), (1 : ℝ))} ∪ {((0 : Fin 2 → ℝ), (0 : ℝ))}))) =
      bot ∪ top ∪ {0} ×ˢ Icc (0 : ℝ) 1 by rwa [h] at h5
  congr 1
  ext ⟨z, s⟩
  have hset : ({((0 : Fin 2 → ℝ), (1 : ℝ))} ∪ {((0 : Fin 2 → ℝ), (0 : ℝ))} : Set ((Fin 2 → ℝ) × ℝ)) =
      (({((0 : Fin 2 → ℝ), (1 : ℝ)), ((0 : Fin 2 → ℝ), (0 : ℝ))} : Finset ((Fin 2 → ℝ) × ℝ)) : Set ((Fin 2 → ℝ) × ℝ)) := by
    ext p
    simp
    tauto
  rw [hset, mem_cone_finset (Finset.insert_nonempty _ _)]
  simp [segment_eq_image', mem_prod]
  constructor
  · rintro (⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩) <;>
      exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, hs0, hs1⟩
    rcases le_total (1 / 2) s with h | h
    · exact Or.inl ⟨2 * s - 1, ⟨by linarith, by linarith⟩, rfl, by ring⟩
    · exact Or.inr ⟨1 - 2 * s, ⟨by linarith, by linarith⟩, rfl, by ring⟩

/-- The square times an interval, over which a column stands. -/
def columnBox : Set ((Fin 2 → ℝ) × ℝ) :=
  Icc (-1) 1 ×ˢ Icc 0 1

/-- The cube of half the size. -/
def innerCube : Set (Fin 3 → ℝ) :=
  halfSpaceInter (cubeForms 3 (1 / 2))

/-- Disjoint columns over discs in the boundary of the cube, from the discs down to the inner
cube, height measured by the norm. -/
structure IsColumnFamily {ι : Type*} (χ : ι → (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (κ : ι → (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ)) : Prop where
  pa : ∀ i, IsPiecewiseAffineOn (κ i) columnBox
  eq_of_eq : ∀ i j, ∀ p ∈ columnBox, ∀ q ∈ columnBox, κ i p = κ j q → i = j ∧ p = q
  base : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ i (z, 0) = χ i z
  norm_eq : ∀ i, ∀ p ∈ columnBox, ‖κ i p‖ = 1 - p.2 / 2

/-- The points of the boundary of the cube have norm one. -/
theorem norm_eq_one_of_mem_plSphere {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : y ∈ plSphere n) :
    ‖y‖ = 1 := by
  obtain ⟨hy, j, hj⟩ := hy
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hy) ?_
  rw [← hj]
  exact norm_le_pi_norm y j

/-- The points of the inner cube, by their norm. -/
theorem mem_innerCube_iff {x : Fin 3 → ℝ} : x ∈ innerCube ↔ ‖x‖ ≤ 1 / 2 := by
  rw [innerCube, mem_cubeForms_iff.1, pi_norm_le_iff_of_nonneg (by norm_num)]
  rfl

/-- The points of the cube, by their norm. -/
theorem mem_cube_iff_norm {n : ℕ} {x : Fin n → ℝ} : x ∈ Icc (-1 : Fin n → ℝ) 1 ↔ ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp [Pi.le_def, forall_and, abs_le]

/-- The box of a column is a compact polyhedron. -/
theorem isCompactPolyhedron_columnBox : IsCompactPolyhedron columnBox := by
  obtain ⟨T, -, hT, hTs, -, -⟩ := polyhedronCollapses_prism
  exact ⟨T, hT, hTs⟩

/-- The cube collapses onto the inner cube and columns over the discs. -/
theorem exists_isColumnFamily {ι : Type*} [Finite ι] (χ : ι → (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hχ : ∀ i, IsPiecewiseAffineOn (χ i) (Icc (-1) 1)) (hinj : ∀ i, InjOn (χ i) (Icc (-1) 1))
    (hbd : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, χ i z ∈ plSphere 2)
    (hdis : Pairwise fun i j => Disjoint (χ i '' Icc (-1) 1) (χ j '' Icc (-1) 1)) :
    ∃ κ, IsColumnFamily χ κ ∧
      PolyhedronCollapses (Icc (-1 : Fin 3 → ℝ) 1) (innerCube ∪ ⋃ i, κ i '' columnBox) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hσn⟩ :=
    Canon.Ends.exists_shell_chart (m := 2) (ε := 1 / 2) (by norm_num) (by norm_num)
  norm_num only at hσ hτ hinv hσn
  let ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => (τ y).1
  have hshell : plSphere 2 ⊆ Canon.Ends.cubeShell 2 (1 / 2) := fun y hy => by
    have h1 := norm_eq_one_of_mem_plSphere hy
    exact ⟨by norm_num [h1], h1.le⟩
  have hρmem : ∀ y ∈ plSphere 2, ρ y ∈ plSphere 2 ∧ σ (ρ y, 1 / 2) = y := by
    intro y hy
    have hm := hτ.bijOn.mapsTo (hshell hy)
    have hs := hinv.2 (hshell hy)
    have hn := hσn _ hm
    rw [hs, norm_eq_one_of_mem_plSphere hy] at hn
    have h2 : (τ y).2 = 1 / 2 := by linarith
    exact ⟨hm.1, by rw [← h2]; exact hs⟩
  have hρinj : InjOn ρ (plSphere 2) := fun y hy y' hy' e => by
    rw [← (hρmem y hy).2, ← (hρmem y' hy').2, e]
  have hfst : IsPiecewiseAffineOn (fun p : ((Fin 3 → ℝ) × ℝ) => p.1) univ :=
    Canon.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toContinuousAffineMap univ
  have hρpa : IsPiecewiseAffineOn ρ (plSphere 2) :=
    (hfst.comp hτ.isPiecewiseAffineOn (mapsTo_univ _ _)).mono hshell
  let place (u : ℝ) : (Fin 3 → ℝ) → ((Fin 3 → ℝ) × ℝ) := fun y => (y, u)
  have hplace : ∀ u s, IsPiecewiseAffineOn (place u) s := fun u s =>
    (Canon.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousAffineMap.id ℝ (Fin 3 → ℝ)).prod (ContinuousAffineMap.const ℝ _ u)) s).congr
        fun _ _ => rfl
  -- the discs in the inner coordinates
  set D : ι → Set (Fin 3 → ℝ) := fun i => χ i '' Icc (-1) 1 with hD
  have hsquare := isCompactPolyhedron_cube 2
  have hDpoly : ∀ i, IsCompactPolyhedron (D i) := fun i => isCompactPolyhedron_image hsquare (hχ i)
  have hDS : ∀ i, D i ⊆ plSphere 2 := fun i => image_subset_iff.2 (hbd i)
  -- the charts
  let slide : (Fin 2 → ℝ) × ℝ → ℝ := fun p => (1 - p.2) / 2
  let κ : ι → (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ) := fun i p => σ (ρ (χ i p.1), slide p)
  set B := columnBox with hB
  have hslide : IsPiecewiseAffineOn slide B :=
    (Canon.isPiecewiseAffineOn_continuousAffineMap
      ((1 / 2 : ℝ) • (ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) 1 -
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap)) B).congr fun p _ => by
      simp [slide]; ring
  have hinner : ∀ i, MapsTo (fun p : (Fin 2 → ℝ) × ℝ => (ρ (χ i p.1), slide p)) B
      (plSphere 2 ×ˢ Icc 0 (1 / 2)) := fun i p hp =>
    ⟨(hρmem _ (hbd i _ hp.1)).1, by
      simp only [slide, mem_Icc]; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hκpa : ∀ i, IsPiecewiseAffineOn (κ i) B := by
    intro i
    have h1 : IsPiecewiseAffineOn (fun p : (Fin 2 → ℝ) × ℝ => ρ (χ i p.1)) B :=
      hρpa.comp ((hχ i).comp (Canon.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap B) fun p hp => hp.1)
        fun p hp => hbd i _ hp.1
    exact hσ.isPiecewiseAffineOn.comp (h1.prodMk hslide) (hinner i)
  have hκinj : ∀ i j, ∀ p ∈ B, ∀ q ∈ B, κ i p = κ j q → i = j ∧ p = q := by
    intro i j p hp q hq e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hσ.bijOn.injOn (hinner i hp) (hinner j hq) e)
    have e3 := hρinj (hbd i _ hp.1) (hbd j _ hq.1) e1
    have hij : i = j := by_contra fun h =>
      disjoint_left.1 (hdis h) ⟨_, hp.1, rfl⟩ ⟨_, hq.1, e3.symm⟩
    subst hij
    exact ⟨rfl, Prod.ext (hinj i hp.1 hq.1 e3) (by simp only [slide] at e2; linarith)⟩
  have hκ0 : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ i (z, 0) = χ i z := fun i z hz => by
    simp only [κ, slide, sub_zero]
    exact (hρmem _ (hbd i z hz)).2
  have hκ1 : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ i (z, 1) = (1 / 2 : ℝ) • ρ (χ i z) :=
    fun i z hz => by
      simp only [κ, slide, sub_self, zero_div]
      exact hσ0 _ (hρmem _ (hbd i z hz)).1
  have hκn : ∀ i, ∀ p ∈ B, ‖κ i p‖ = 1 - p.2 / 2 := fun i p hp => by
    rw [hσn _ (hinner i hp)]
    simp only [slide]
    ring
  -- the shell collapses onto the inner sphere and the columns over the discs
  obtain ⟨TS, hTS, hTSs⟩ := isCompactPolyhedron_image (isCompactPolyhedron_plSphere 2)
    (hplace 0 _)
  have hρD : IsCompactPolyhedron (⋃ i, ρ '' D i) :=
    isCompactPolyhedron_iUnion fun i => isCompactPolyhedron_image (hDpoly i) (hρpa.mono (hDS i))
  obtain ⟨TD, hTD, hTDs⟩ := isCompactPolyhedron_image hρD (hplace 0 _)
  obtain ⟨M, A, hM, hMs, hA⟩ := exists_common_triangulation ![TS, TD]
    (fun i => by fin_cases i <;> assumption)
  have hρDS : (⋃ i, ρ '' D i) ⊆ plSphere 2 := iUnion_subset fun i => by
    rintro _ ⟨y, hy, rfl⟩
    exact (hρmem y (hDS i hy)).1
  have hM' : M.space = place 0 '' plSphere 2 := by
    rw [hMs, ← hTSs]
    refine subset_antisymm (iUnion_subset fun i => ?_) (subset_iUnion_of_subset 0 subset_rfl)
    fin_cases i
    · exact subset_rfl
    · simpa [hTSs, hTDs] using image_mono hρDS
  have hA1 : (A 1).space = place 0 '' ⋃ i, ρ '' D i := (hA 1).2.1.trans hTDs
  obtain ⟨S, S', hSfin, hSs, hS's, -, -, -, -, hScol⟩ :=
    exists_staircase M (A 1) hM (hA 1).1 ((0, 1) : ((Fin 3 → ℝ) × ℝ)) (fun _ => 0) (fun _ => 1 / 2)
      (fun c _ => ⟨AffineMap.const ℝ ((Fin 3 → ℝ) × ℝ) 0, fun _ _ => rfl⟩)
      (fun c _ => ⟨AffineMap.const ℝ ((Fin 3 → ℝ) × ℝ) (1 / 2 : ℝ), fun _ _ => rfl⟩)
      (fun _ _ => by norm_num) (by
        rw [hM']
        rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ t h
        simpa [place] using congrArg Prod.snd h)
  have hSspace : S.space = plSphere 2 ×ˢ Icc (0 : ℝ) (1 / 2) := by
    rw [hSs, hM']
    ext ⟨y, u⟩
    simp [place, mem_prod]
  have hS'space : S'.space =
      plSphere 2 ×ˢ {(0 : ℝ)} ∪ (⋃ i, ρ '' D i) ×ˢ Icc (0 : ℝ) (1 / 2) := by
    rw [hS's, hM', hA1]
    ext ⟨y, u⟩
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, t, ht, hor, e⟩
      obtain ⟨rfl, rfl⟩ : y = y' ∧ u = t := by simpa [place] using e
      rcases hor with rfl | ⟨y'', hy'', e'⟩
      · exact Or.inl ⟨hy', rfl⟩
      · obtain rfl : y'' = y := congrArg Prod.fst e'
        exact Or.inr ⟨hy'', ht⟩
    · rintro (⟨hy, hu⟩ | ⟨hy, hu⟩)
      · obtain rfl : u = 0 := hu
        exact ⟨_, ⟨y, hy, rfl⟩, 0, by norm_num, Or.inl rfl, by simp [place]⟩
      · exact ⟨_, ⟨y, hρDS hy, rfl⟩, u, hu, Or.inr ⟨y, hy, rfl⟩, by simp [place]⟩
  have hσemb := isPLEmbeddingOn_of_injOn (⟨S, hSfin, hSspace⟩ :
    IsCompactPolyhedron (plSphere 2 ×ˢ Icc (0 : ℝ) (1 / 2))) hσ.isPiecewiseAffineOn hσ.bijOn.injOn
  have hshellc : PolyhedronCollapses (Canon.Ends.cubeShell 2 (1 / 2))
      (σ '' (plSphere 2 ×ˢ {(0 : ℝ)}) ∪ ⋃ i, κ i '' B) := by
    have h := polyhedronCollapses_image hσemb subset_rfl
      (⟨S, S', hSfin, hSspace, hS'space, hScol⟩ : PolyhedronCollapses _ _)
    rw [hσ.bijOn.image_eq, image_union] at h
    suffices e : σ '' ((⋃ i, ρ '' D i) ×ˢ Icc (0 : ℝ) (1 / 2)) = ⋃ i, κ i '' B by
      rwa [e] at h
    ext x
    simp only [mem_iUnion, mem_image, mem_prod]
    constructor
    · rintro ⟨⟨y, u⟩, ⟨⟨i, _, ⟨z, hz, rfl⟩, rfl⟩, hu⟩, rfl⟩
      refine ⟨i, (z, 1 - 2 * u), ⟨hz, by constructor <;> linarith [hu.1, hu.2]⟩, ?_⟩
      simp only [κ, slide]
      congr 2
      ring
    · rintro ⟨i, p, hp, rfl⟩
      exact ⟨(ρ (χ i p.1), slide p), ⟨⟨i, χ i p.1, ⟨p.1, hp.1, rfl⟩, rfl⟩, (hinner i hp).2⟩, rfl⟩
  obtain ⟨TK, hTK, hTKs⟩ := isCompactPolyhedron_halfSpaceInter _
    (isBounded_cubeForms 3 (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  change TK.space = innerCube at hTKs
  have hinsphere : σ '' (plSphere 2 ×ˢ {(0 : ℝ)}) ⊆ innerCube := by
    rintro _ ⟨⟨y, u⟩, ⟨hy, rfl : u = 0⟩, rfl⟩
    rw [mem_innerCube_iff, hσ0 y hy, norm_smul, norm_eq_one_of_mem_plSphere hy]
    norm_num
  refine ⟨κ, ⟨hκpa, hκinj, hκ0, hκn⟩, ?_⟩
  have hstep1 : PolyhedronCollapses (Icc (-1 : Fin 3 → ℝ) 1) (innerCube ∪ ⋃ i, κ i '' B) := by
    have h := polyhedronCollapses_union hshellc TK hTK (by
      rintro x ⟨hx, hx'⟩
      rw [hTKs, mem_innerCube_iff] at hx'
      obtain ⟨⟨y, u⟩, hp, rfl⟩ := hσ.bijOn.surjOn hx
      rw [hσn _ hp] at hx'
      exact Or.inl ⟨(y, u), ⟨hp.1, le_antisymm (by linarith) hp.2.1⟩, rfl⟩)
    rw [hTKs, show Canon.Ends.cubeShell 2 (1 / 2) ∪ innerCube = Icc (-1 : Fin 3 → ℝ) 1 by
        ext x
        rw [mem_union, mem_innerCube_iff, mem_cube_iff_norm]
        exact ⟨fun h => h.elim (fun h' => h'.2) fun h' => h'.trans (by norm_num), fun h =>
          (le_total (1 / 2) ‖x‖).imp (fun h' => ⟨h', h⟩) id⟩] at h
    convert h using 1
    rw [union_assoc, union_eq_self_of_subset_left (hinsphere.trans subset_union_right),
      union_comm]
  exact hstep1

section Columns

variable {ι : Type*} [Finite ι] {χ : ι → (Fin 2 → ℝ) → (Fin 3 → ℝ)}
  {κ : ι → (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ)}

/-- The origin of the square. -/
theorem zero_mem_square : (0 : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := by simp

/-- The segment over the centre lies in the box. -/
theorem axis_subset_columnBox :
    ({0} ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 2 → ℝ) × ℝ)) ⊆ columnBox :=
  prod_mono (singleton_subset_iff.2 zero_mem_square) subset_rfl

omit [Finite ι] in
/-- A column reaches the inner cube at its lower end only. -/
theorem IsColumnFamily.snd_eq_one (h : IsColumnFamily χ κ) {i : ι} {p : (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ columnBox) (hK : κ i p ∈ innerCube) : p.2 = 1 := by
  rw [mem_innerCube_iff, h.norm_eq i p hp] at hK
  linarith [hp.2.2]

omit [Finite ι] in
/-- The discs lie outside the inner cube. -/
theorem IsColumnFamily.disc_notMem (h : IsColumnFamily χ κ) {i : ι} {z : Fin 2 → ℝ}
    (hz : z ∈ Icc (-1 : Fin 2 → ℝ) 1) : χ i z ∉ innerCube := fun hK => by
  have := h.snd_eq_one ⟨hz, left_mem_Icc.2 zero_le_one⟩ (h.base i z hz ▸ hK)
  exact zero_ne_one this

omit [Finite ι] in
/-- The axis of a column meets the inner cube in its lower end. -/
theorem IsColumnFamily.axis_meet (h : IsColumnFamily χ κ) {i : ι} {x : Fin 3 → ℝ}
    (hx : x ∈ κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)) (hK : x ∈ innerCube) : x = κ i (0, 1) := by
  obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩ := hx
  obtain rfl : z = 0 := hz
  obtain rfl : u = 1 := h.snd_eq_one (p := (0, u)) ⟨zero_mem_square, hu⟩ hK
  rfl

omit [Finite ι] in
/-- The axis of a column is a graph with its ends as leaves. -/
theorem IsColumnFamily.isLeafedGraph_axis (h : IsColumnFamily χ κ) (i : ι) :
    IsLeafedGraph (κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)) {χ i 0, κ i (0, 1)} := by
  have hseg : segment ℝ ((0 : Fin 2 → ℝ), (0 : ℝ)) ((0 : Fin 2 → ℝ), (1 : ℝ)) =
      {0} ×ˢ Icc (0 : ℝ) 1 := by
    rw [← Prod.image_mk_segment_right, segment_eq_Icc zero_le_one, singleton_prod]
  have h' := (isLeafedGraph_segment (a := ((0 : Fin 2 → ℝ), (0 : ℝ)))
    (b := ((0 : Fin 2 → ℝ), (1 : ℝ))) (by simp)).image
    ((h.pa i).mono (hseg ▸ axis_subset_columnBox)) (fun p hp q hq e =>
      (h.eq_of_eq i i p (axis_subset_columnBox (hseg ▸ hp)) q
        (axis_subset_columnBox (hseg ▸ hq)) e).2)
  rwa [hseg, image_pair, h.base i 0 zero_mem_square] at h'

omit [Finite ι] in
/-- A disc and the axis of its column lie in the column. -/
theorem IsColumnFamily.spine_subset (h : IsColumnFamily χ κ) (i : ι) :
    χ i '' Icc (-1) 1 ∪ κ i '' ({0} ×ˢ Icc (0 : ℝ) 1) ⊆ κ i '' columnBox :=
  union_subset
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, left_mem_Icc.2 zero_le_one⟩, h.base i z hz⟩)
    (image_mono axis_subset_columnBox)

omit [Finite ι] in
/-- A column collapses, away from the rest, onto its disc, its lower end and its axis. -/
theorem IsColumnFamily.collapses_column (h : IsColumnFamily χ κ) (j : ι) {A : Set (Fin 3 → ℝ)}
    (hA : IsCompactPolyhedron A) (hKA : innerCube ⊆ A)
    (hmeet : ∀ p ∈ columnBox, κ j p ∈ A → p.2 = 1) :
    PolyhedronCollapses (κ j '' columnBox ∪ A)
      (χ j '' Icc (-1) 1 ∪ κ j '' ({0} ×ˢ Icc (0 : ℝ) 1) ∪ A) := by
  obtain ⟨TA, hTA, rfl⟩ := hA
  have hc := polyhedronCollapses_union
    (polyhedronCollapses_image (isPLEmbeddingOn_of_injOn isCompactPolyhedron_columnBox (h.pa j)
      fun p hp q hq e => (h.eq_of_eq j j p hp q hq e).2) subset_rfl polyhedronCollapses_prism)
    TA hTA (by
      rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
      exact mem_image_of_mem _ (Or.inl (Or.inr ⟨hp.1, hmeet p hp hx⟩)))
  rw [image_union, image_union] at hc
  have hdisc : κ j '' (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(0 : ℝ)}) = χ j '' Icc (-1) 1 := by
    ext x
    constructor
    · rintro ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      obtain rfl : u = 0 := hu
      exact ⟨z, hz, (h.base j z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, h.base j z hz⟩
  have hlow : κ j '' (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(1 : ℝ)}) ⊆ TA.space := by
    rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    obtain rfl : u = 1 := hu
    refine hKA ?_
    rw [mem_innerCube_iff, h.norm_eq j _ ⟨hz, right_mem_Icc.2 zero_le_one⟩]
    norm_num
  rw [hdisc, union_assoc (χ j '' Icc (-1) 1 ∪ _), union_assoc (χ j '' Icc (-1) 1),
    ← union_assoc (κ j '' (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(1 : ℝ)})),
    union_comm (κ j '' (Icc (-1 : Fin 2 → ℝ) 1 ×ˢ {(1 : ℝ)})), union_assoc,
    union_eq_self_of_subset_left hlow, ← union_assoc] at hc
  exact hc

/-- The inner cube and the columns collapse onto the inner cube, the discs and the axes. -/
theorem IsColumnFamily.collapses_columns (h : IsColumnFamily χ κ) :
    PolyhedronCollapses (innerCube ∪ ⋃ i, κ i '' columnBox)
      (innerCube ∪ ⋃ i, (χ i '' Icc (-1) 1 ∪ κ i '' ({0} ×ˢ Icc (0 : ℝ) 1))) := by
  classical
  have := Fintype.ofFinite ι
  let spine : ι → Set (Fin 3 → ℝ) := fun i =>
    χ i '' Icc (-1) 1 ∪ κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)
  let part : Finset ι → ι → Set (Fin 3 → ℝ) := fun s i =>
    if i ∈ s then spine i else κ i '' columnBox
  have hcol : ∀ i, IsCompactPolyhedron (κ i '' columnBox) := fun i =>
    isCompactPolyhedron_image isCompactPolyhedron_columnBox (h.pa i)
  have hsq := isCompactPolyhedron_cube 2
  have hspine : ∀ i, IsCompactPolyhedron (spine i) := fun i => by
    have hχ : IsPiecewiseAffineOn (χ i) (Icc (-1) 1) :=
      ((h.pa i).comp (Canon.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousAffineMap.id ℝ (Fin 2 → ℝ)).prod (ContinuousAffineMap.const ℝ _ 0)) _)
          fun z hz => ⟨hz, left_mem_Icc.2 zero_le_one⟩).congr fun z hz => (h.base i z hz).symm
    exact isCompactPolyhedron_union (isCompactPolyhedron_image hsq hχ) (h.isLeafedGraph_axis i).1
  have hK : IsCompactPolyhedron innerCube :=
    isCompactPolyhedron_halfSpaceInter _ (isBounded_cubeForms _ (by norm_num))
  suffices ∀ s : Finset ι,
      PolyhedronCollapses (innerCube ∪ ⋃ i, κ i '' columnBox) (innerCube ∪ ⋃ i, part s i) by
    simpa [part] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (innerCube ∪ ⋃ i, κ i '' columnBox) :=
      isCompactPolyhedron_union hK (isCompactPolyhedron_iUnion hcol)
    have := polyhedronCollapses_refl T hT
    simpa [part, hTs] using this
  | @insert j s hjs ih =>
    have hA : IsCompactPolyhedron (innerCube ∪ ⋃ i : {i // i ≠ j}, part s i) :=
      isCompactPolyhedron_union hK (isCompactPolyhedron_iUnion fun i => by
        simp only [part]
        split_ifs
        · exact hspine i
        · exact hcol i)
    have hc := h.collapses_column j hA subset_union_left (by
      intro p hp hx
      rcases hx with hx | hx
      · exact h.snd_eq_one hp hx
      · simp only [mem_iUnion] at hx
        obtain ⟨⟨i, hi⟩, hx⟩ := hx
        have hx' : κ j p ∈ κ i '' columnBox := by
          simp only [part] at hx
          split_ifs at hx
          · exact h.spine_subset i hx
          · exact hx
        obtain ⟨q, hq, e⟩ := hx'
        exact absurd (h.eq_of_eq i j q hq p hp e).1 hi)
    have hold : innerCube ∪ ⋃ i, part s i =
        κ j '' columnBox ∪ (innerCube ∪ ⋃ i : {i // i ≠ j}, part s i) := by
      ext x
      simp only [part, mem_union, mem_iUnion, Subtype.exists, exists_prop]
      grind
    have hnew : innerCube ∪ ⋃ i, part (insert j s) i =
        spine j ∪ (innerCube ∪ ⋃ i : {i // i ≠ j}, part s i) := by
      ext x
      simp only [part, mem_union, mem_iUnion, Subtype.exists, exists_prop]
      grind
    rw [hold] at ih
    rw [hnew]
    exact polyhedronCollapses_trans ih hc

/-- The tree in the inner cube and the axes make up a tree. -/
theorem IsColumnFamily.isLeafedGraph_tree (h : IsColumnFamily χ κ) {G₁ : Set (Fin 3 → ℝ)}
    (hG₁ : IsLeafedGraph G₁ (range fun i => κ i (0, 1))) (hG₁K : G₁ ⊆ innerCube) :
    IsLeafedGraph (G₁ ∪ ⋃ i, κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)) (range fun i => χ i 0) := by
  classical
  have := Fintype.ofFinite ι
  let col : ι → Set (Fin 3 → ℝ) := fun i => κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)
  have hz1 : ((0 : Fin 2 → ℝ), (1 : ℝ)) ∈ columnBox := ⟨zero_mem_square, right_mem_Icc.2 zero_le_one⟩
  have hz0 : ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ columnBox := ⟨zero_mem_square, left_mem_Icc.2 zero_le_one⟩
  have hsub := axis_subset_columnBox
  suffices key : ∀ s : Finset ι, IsLeafedGraph (G₁ ∪ ⋃ i ∈ s, col i)
      (((fun i => κ i (0, 1)) '' (sᶜ : Set ι)) ∪ ((fun i => χ i 0) '' (s : Set ι))) by
    simpa [col] using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty,
      Finset.coe_empty, compl_empty, image_univ, image_empty]
    exact hG₁
  | @insert j s hjs ih =>
    have hset : G₁ ∪ ⋃ i ∈ insert j s, col i = (G₁ ∪ ⋃ i ∈ s, col i) ∪ col j := by
      rw [Finset.set_biUnion_insert]
      ac_rfl
    have hmeet : ∀ x ∈ (G₁ ∪ ⋃ i ∈ s, col i) ∩ col j, x = κ j (0, 1) := by
      rintro x ⟨hx | hx, hx'⟩
      · exact h.axis_meet hx' (hG₁K hx)
      · simp only [mem_iUnion] at hx
        obtain ⟨i, hi, p, hp, rfl⟩ := hx
        obtain ⟨q, hq, e⟩ := hx'
        exact absurd ((h.eq_of_eq j i q (hsub hq) p (hsub hp) e).1 ▸ hi) hjs
    rw [hset]
    refine ih.union (h.isLeafedGraph_axis j) (fun x hx => ?_)
      ((finite_singleton _).subset hmeet) ?_
    · rw [hmeet x hx]
      exact ⟨Or.inl ⟨j, fun h => hjs h, rfl⟩, Or.inr rfl⟩
    · rintro x (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or, Finset.mem_coe] at hi
        refine Or.inl ⟨Or.inl ⟨i, hi.2, rfl⟩, fun hx => ?_⟩
        have he := h.axis_meet hx (mem_innerCube_iff.2 (by rw [h.norm_eq i _ hz1]; norm_num))
        exact hi.1 (h.eq_of_eq i j _ hz1 _ hz1 he).1
      · simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hi
        simp only
        rw [← h.base i 0 zero_mem_square]
        rcases hi with rfl | hi
        · refine Or.inr ⟨Or.inl (h.base i 0 zero_mem_square), ?_⟩
          rintro (hx | hx)
          · exact h.disc_notMem zero_mem_square (h.base i 0 zero_mem_square ▸ hG₁K hx)
          · simp only [mem_iUnion] at hx
            obtain ⟨i', hi', q, hq, e⟩ := hx
            exact hjs ((h.eq_of_eq i' i q (hsub hq) _ hz0 e).1 ▸ hi')
        · refine Or.inl ⟨Or.inr ⟨i, Finset.mem_coe.2 hi, (h.base i 0 zero_mem_square).symm⟩, ?_⟩
          rintro ⟨q, hq, e⟩
          exact hjs ((h.eq_of_eq j i q (hsub hq) _ hz0 e).1 ▸ hi)

/-- A flow of the tree in the inner cube continues along the axes to the discs. -/
theorem IsColumnFamily.exists_isFlow_tree (h : IsColumnFamily χ κ) {G₁ : Set (Fin 3 → ℝ)}
    (hG₁K : G₁ ⊆ innerCube) {P Q : (Fin 3 → ℝ) → ℝ} {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))}
    (hlow : (range fun i => κ i (0, 1)) ⊆ G₁)
    (hflow : IsFlow G₁ (range fun i => κ i (0, 1)) Q 𝒜) (hQ : ∀ i, Q (κ i (0, 1)) = P (χ i 0))
    (hP : ∀ i, P (χ i 0) = 0 ∨ P (χ i 0) = 1) :
    ∃ ℬ, IsFlow (G₁ ∪ ⋃ i, κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)) (range fun i => χ i 0) P ℬ := by
  classical
  have := Fintype.ofFinite ι
  let col : ι → Set (Fin 3 → ℝ) := fun i => κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)
  have hz1 : ((0 : Fin 2 → ℝ), (1 : ℝ)) ∈ columnBox := ⟨zero_mem_square, right_mem_Icc.2 zero_le_one⟩
  have hz0 : ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ columnBox := ⟨zero_mem_square, left_mem_Icc.2 zero_le_one⟩
  have hsub := axis_subset_columnBox
  have hin : ∀ i, κ i (0, 1) ∈ innerCube := fun i =>
    mem_innerCube_iff.2 (by rw [h.norm_eq i _ hz1]; norm_num)
  let τ : ι → (Fin 3 → ℝ) → ℝ := fun i y =>
    if P (χ i 0) = 1 then 2 * ‖y‖ - 1 else 2 - 2 * ‖y‖
  let val : ι → ℝ → ℝ := fun i u => if P (χ i 0) = 1 then 1 - u else u
  have hτ : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, τ i (κ i (0, u)) = val i u := fun i u hu => by
    simp only [τ, val, h.norm_eq i (0, u) ⟨zero_mem_square, hu⟩]
    split_ifs <;> ring
  have haxis : ∀ i, IsFlow (col i) {χ i 0, κ i (0, 1)}
      (fun y => if y ∈ innerCube then 1 - P (χ i 0) else P y) {(col i, τ i)} := by
    intro i
    have hc : ∀ x ∈ col i, ∃ u ∈ Icc (0 : ℝ) 1, κ i (0, u) = x := by
      rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      obtain rfl : z = 0 := hz
      exact ⟨u, hu, rfl⟩
    have hinj : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
        κ i (0, u) = κ i (0, v) → u = v := fun hu hv e =>
      congrArg Prod.snd (h.eq_of_eq i i _ ⟨zero_mem_square, hu⟩ _ ⟨zero_mem_square, hv⟩ e).2
    have hmem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → κ i (0, u) ∈ col i := fun hu =>
      mem_image_of_mem _ ⟨rfl, hu⟩
    refine isFlow_singleton
      (isCompact_of_isCompactPolyhedron (h.isLeafedGraph_axis i).1) ?_ ?_ ?_ ?_ ?_
    · simp only [τ]
      split_ifs <;> fun_prop
    · intro x hx y hy e
      obtain ⟨u, hu, rfl⟩ := hc x hx
      obtain ⟨v, hv, rfl⟩ := hc y hy
      rw [hτ i u hu, hτ i v hv] at e
      simp only [val] at e
      split_ifs at e
      · rw [sub_right_injective e]
      · rw [e]
    · ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hc x hx
        rw [hτ i u hu]
        simp only [val]
        split_ifs <;> constructor <;> linarith [hu.1, hu.2]
      · intro ht
        have hu : val i t ∈ Icc (0 : ℝ) 1 := by
          simp only [val]
          split_ifs <;> constructor <;> linarith [ht.1, ht.2]
        refine ⟨_, hmem hu, ?_⟩
        rw [hτ i _ hu]
        simp only [val]
        split_ifs <;> ring
    · rintro x (rfl | rfl)
      · rw [if_neg (h.disc_notMem zero_mem_square), ← h.base i 0 zero_mem_square]
        refine ⟨hmem (left_mem_Icc.2 zero_le_one), ?_⟩
        rw [hτ i 0 (left_mem_Icc.2 zero_le_one), h.base i 0 zero_mem_square]
        rcases hP i with e | e <;> simp [val, e]
      · rw [if_pos (hin i)]
        refine ⟨hmem (right_mem_Icc.2 zero_le_one), ?_⟩
        rw [hτ i 1 (right_mem_Icc.2 zero_le_one)]
        rcases hP i with e | e <;> simp [val, e]
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := hc x hx
      rw [hτ i u hu, mem_insert_iff, mem_singleton_iff, ← h.base i 0 zero_mem_square]
      constructor
      · rintro (e | e)
        · rw [hinj hu (left_mem_Icc.2 zero_le_one) e]
          simp only [val]
          split_ifs <;> simp
        · rw [hinj hu (right_mem_Icc.2 zero_le_one) e]
          simp only [val]
          split_ifs <;> simp
      · intro e
        have : u = 0 ∨ u = 1 := by
          simp only [val] at e
          split_ifs at e
          · rcases e with e | e <;> [right; left] <;> linarith
          · exact e
        rcases this with rfl | rfl <;> simp
  suffices key : ∀ s : Finset ι, ∃ ℬ, IsFlow (G₁ ∪ ⋃ i ∈ s, col i)
      (((fun i => κ i (0, 1)) '' (sᶜ : Set ι)) ∪ ((fun i => χ i 0) '' (s : Set ι)))
      (fun y => if y ∈ innerCube then Q y else P y) ℬ by
    obtain ⟨ℬ, hℬ⟩ := key Finset.univ
    simp only [Finset.coe_univ, compl_univ, image_empty, image_univ, empty_union,
      Finset.mem_univ, iUnion_true] at hℬ
    refine ⟨ℬ, { hℬ with leaf := fun x hx => ?_ }⟩
    obtain ⟨i, rfl⟩ := id hx
    simpa [h.disc_notMem zero_mem_square] using hℬ.leaf _ hx
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty,
      Finset.coe_empty, compl_empty, image_univ, image_empty]
    refine ⟨𝒜, { hflow with leaf := fun x hx => ?_ }⟩
    simpa [hG₁K (hlow hx)] using hflow.leaf x hx
  | @insert j s hjs ih =>
    obtain ⟨ℬ, hℬ⟩ := ih
    have hset : G₁ ∪ ⋃ i ∈ insert j s, col i = (G₁ ∪ ⋃ i ∈ s, col i) ∪ col j := by
      rw [Finset.set_biUnion_insert]
      ac_rfl
    have hmeet : ∀ x ∈ (G₁ ∪ ⋃ i ∈ s, col i) ∩ col j, x = κ j (0, 1) := by
      rintro x ⟨hx | hx, hx'⟩
      · exact h.axis_meet hx' (hG₁K hx)
      · simp only [mem_iUnion] at hx
        obtain ⟨i, hi, p, hp, rfl⟩ := hx
        obtain ⟨q, hq, e⟩ := hx'
        exact absurd ((h.eq_of_eq j i q (hsub hq) p (hsub hp) e).1 ▸ hi) hjs
    rw [hset]
    refine ⟨ℬ ∪ {(col j, τ j)}, hℬ.union (haxis j) (fun x hx => ?_) (fun x hx => ?_) ?_
      (fun x _ => rfl) (fun x hx => ?_)⟩
    · rw [hmeet x hx]
      exact ⟨Or.inl ⟨j, fun h => hjs h, rfl⟩, Or.inr rfl⟩
    · simp [hmeet x hx, hin j, hQ j]
    · have hlow0 : ∀ i, κ i (0, 1) ∈ G₁ := fun i => hlow ⟨i, rfl⟩
      have hne : ∀ i, χ i 0 ∉ G₁ := fun i hx => h.disc_notMem zero_mem_square (hG₁K hx)
      have hlowcol : ∀ i, κ i (0, 1) ∈ col j ↔ i = j := fun i =>
        ⟨fun ⟨q, hq, e⟩ => ((h.eq_of_eq j i q (hsub hq) _ hz1 e).1).symm,
          fun e => e ▸ ⟨_, ⟨Set.mem_singleton _, right_mem_Icc.2 zero_le_one⟩, rfl⟩⟩
      have hdisccol : ∀ i k, χ i 0 ∈ col k ↔ i = k := fun i k => by
        rw [← h.base i 0 zero_mem_square]
        exact ⟨fun ⟨q, hq, e⟩ => ((h.eq_of_eq k i q (hsub hq) _ hz0 e).1).symm,
          fun e => e ▸ ⟨_, ⟨Set.mem_singleton _, left_mem_Icc.2 zero_le_one⟩, rfl⟩⟩
      ext x
      simp only [mem_union, Set.mem_sdiff, mem_image, mem_compl_iff, Finset.coe_insert,
        mem_insert_iff, mem_singleton_iff, Finset.mem_coe, mem_iUnion, not_or, not_exists,
        exists_prop, not_and]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inl ⟨Or.inl ⟨i, hi.2, rfl⟩, fun hx => hi.1 ((hlowcol i).1 hx)⟩
        · rcases hi with rfl | hi
          · exact Or.inr ⟨Or.inl rfl, hne _, fun k hk hx => hjs ((hdisccol _ k).1 hx ▸ hk)⟩
          · exact Or.inl ⟨Or.inr ⟨i, hi, rfl⟩, fun hx => hjs ((hdisccol i j).1 hx ▸ hi)⟩
      · rintro (⟨⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hx⟩ | ⟨rfl | rfl, hxG, -⟩)
        · exact Or.inl ⟨i, ⟨fun e => hx ((hlowcol i).2 e), hi⟩, rfl⟩
        · exact Or.inr ⟨i, Or.inr hi, rfl⟩
        · exact Or.inr ⟨j, Or.inl rfl, rfl⟩
        · exact absurd (hlow0 j) hxG
    · rcases hx.1 with rfl | rfl
      · simp [h.disc_notMem zero_mem_square]
      · exact absurd (Or.inl (hlow ⟨j, rfl⟩)) hx.2

end Columns

/-- The cube with disjoint discs in its boundary collapses onto a tree through their centres and
the discs; near each disc there is a chart in which the tree is the column over the centre. -/
theorem exists_cellTree {ι : Type*} [Finite ι] (χ : ι → (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hχ : ∀ i, IsPiecewiseAffineOn (χ i) (Icc (-1) 1)) (hinj : ∀ i, InjOn (χ i) (Icc (-1) 1))
    (hbd : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, χ i z ∈ plSphere 2)
    (hdis : Pairwise fun i j => Disjoint (χ i '' Icc (-1) 1) (χ j '' Icc (-1) 1)) :
    ∃ (G : Set (Fin 3 → ℝ)) (κ : ι → (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ)),
      IsLeafedGraph G (range fun i => χ i 0) ∧ G ⊆ Icc (-1 : Fin 3 → ℝ) 1 ∧
      (∀ x ∈ G, x ∈ plSphere 2 → ∃ i, χ i 0 = x) ∧
      (∀ i, IsPiecewiseAffineOn (κ i) columnBox ∧ InjOn (κ i) columnBox ∧
        MapsTo (κ i) columnBox (Icc (-1) 1) ∧
        (∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ i (z, 0) = χ i z) ∧
        (∀ p ∈ columnBox, 0 < p.2 → κ i p ∉ plSphere 2) ∧
        ∀ p ∈ columnBox, κ i p ∈ G ↔ p.1 = 0) ∧
      PolyhedronCollapses (Icc (-1 : Fin 3 → ℝ) 1) (G ∪ ⋃ i, χ i '' Icc (-1) 1) ∧
      ∀ P : (Fin 3 → ℝ) → ℝ, 2 ≤ Nat.card ι → (∀ i, P (χ i 0) = 0 ∨ P (χ i 0) = 1) →
        (Nat.card ι = 2 → ∀ i j, i ≠ j → P (χ i 0) + P (χ j 0) = 1) →
          ∃ 𝒜, IsFlow G (range fun i => χ i 0) P 𝒜 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨κ, hκ, hc⟩ := exists_isColumnFamily χ hχ hinj hbd hdis
  have hz1 : ((0 : Fin 2 → ℝ), (1 : ℝ)) ∈ columnBox :=
    ⟨zero_mem_square, right_mem_Icc.2 zero_le_one⟩
  let low : Finset (Fin 3 → ℝ) := Finset.univ.image fun i => κ i (0, 1)
  have hlow : (low : Set (Fin 3 → ℝ)) = range fun i => κ i (0, 1) := by simp [low]
  have hlown : ∀ i, ‖κ i (0, 1)‖ = 1 / 2 := fun i => by rw [hκ.norm_eq i _ hz1]; norm_num
  obtain ⟨G₁, hG₁, hG₁K, hG₁pos, hG₁c, hG₁flow⟩ := exists_tree_convexBody low (cubeForms 3 (1 / 2))
    (a := 0) (mem_cubeForms_iff.2.1.2 fun j => by norm_num) (isBounded_cubeForms _ (by norm_num))
    (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨mem_innerCube_iff.2 (hlown i).le, mem_cubeForms_iff.2.2.2 ?_⟩
      by_contra hcon
      push Not at hcon
      refine (hlown i).not_lt ((pi_norm_lt_iff (by norm_num)).2 fun j => ?_)
      have hle := (norm_le_pi_norm (κ i (0, 1)) j).trans (hlown i).le
      refine hle.lt_of_ne fun e => ?_
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 e with e' | e'
      · exact (hcon j).2 e'
      · exact (hcon j).1 e')
  refine ⟨G₁ ∪ ⋃ i, κ i '' ({0} ×ˢ Icc (0 : ℝ) 1), κ,
    hκ.isLeafedGraph_tree (hlow ▸ hG₁) hG₁K, ?_, ?_, fun i => ⟨hκ.pa i,
      fun p hp q hq e => (hκ.eq_of_eq i i p hp q hq e).2, fun p hp => ?_, hκ.base i, ?_, ?_⟩, ?_,
    fun P hcard hP hP2 => ?_⟩
  · rintro x (hx | hx)
    · exact mem_cube_iff_norm.2 ((mem_innerCube_iff.1 (hG₁K hx)).trans (by norm_num))
    · simp only [mem_iUnion] at hx
      obtain ⟨i, p, hp, rfl⟩ := hx
      rw [mem_cube_iff_norm, hκ.norm_eq i p (axis_subset_columnBox hp)]
      linarith [(axis_subset_columnBox hp).2.1]
  · rintro x (hx | hx) hxs
    · have := mem_innerCube_iff.1 (hG₁K hx)
      rw [norm_eq_one_of_mem_plSphere hxs] at this
      norm_num at this
    · simp only [mem_iUnion] at hx
      obtain ⟨i, ⟨z, u⟩, ⟨hz, hu⟩, rfl⟩ := hx
      obtain rfl : z = 0 := hz
      have hn := hκ.norm_eq i ((0 : Fin 2 → ℝ), u) ⟨zero_mem_square, hu⟩
      rw [norm_eq_one_of_mem_plSphere hxs] at hn
      simp only at hn
      exact ⟨i, by rw [show u = 0 by linarith, hκ.base i 0 zero_mem_square]⟩
  · rw [mem_cube_iff_norm, hκ.norm_eq i p hp]
    linarith [hp.2.1]
  · intro p hp hp0 hps
    have := hκ.norm_eq i p hp
    rw [norm_eq_one_of_mem_plSphere hps] at this
    linarith
  · intro p hp
    constructor
    · rintro (hx | hx)
      · by_contra hne
        have hout : κ i p ∉ low := fun hl => by
          obtain ⟨j, -, e⟩ := Finset.mem_image.1 hl
          exact hne ((congrArg Prod.fst (hκ.eq_of_eq j i _ hz1 p hp e).2).symm)
        have hs : ‖κ i p‖ < 1 / 2 :=
          (pi_norm_lt_iff (by norm_num)).2 (mem_cubeForms_iff.2.1.1 (hG₁pos _ hx hout))
        rw [hκ.norm_eq i p hp, hκ.snd_eq_one hp (hG₁K hx)] at hs
        norm_num at hs
      · simp only [mem_iUnion] at hx
        obtain ⟨j, q, hq, e⟩ := hx
        rw [← (hκ.eq_of_eq j i q (axis_subset_columnBox hq) p hp e).2]
        exact hq.1
    · intro hp1
      exact Or.inr (mem_iUnion.2 ⟨i, p, ⟨hp1, hp.2⟩, rfl⟩)
  · obtain ⟨TF, hTF, hTFs⟩ : IsCompactPolyhedron
        (⋃ i, (χ i '' Icc (-1) 1 ∪ κ i '' ({0} ×ˢ Icc (0 : ℝ) 1))) := by
      refine isCompactPolyhedron_iUnion fun i => isCompactPolyhedron_union
        (isCompactPolyhedron_image (isCompactPolyhedron_cube 2) (hχ i))
        (hκ.isLeafedGraph_axis i).1
    have h := polyhedronCollapses_union hG₁c TF hTF (by
      rintro x ⟨hx, hx'⟩
      rw [hTFs, mem_iUnion] at hx'
      obtain ⟨i, ⟨z, hz, rfl⟩ | hx'⟩ := hx'
      · exact absurd hx (hκ.disc_notMem hz)
      · rw [hκ.axis_meet hx' hx]
        exact hG₁.2.1 (hlow.symm ▸ mem_range_self i))
    rw [hTFs] at h
    refine polyhedronCollapses_trans hc (polyhedronCollapses_trans hκ.collapses_columns ?_)
    have e : (G₁ ∪ ⋃ i, κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)) ∪ ⋃ i, χ i '' Icc (-1) 1 =
        G₁ ∪ ⋃ i, (χ i '' Icc (-1) 1 ∪ κ i '' ({0} ×ˢ Icc (0 : ℝ) 1)) := by
      simp only [iUnion_union_distrib]
      ac_rfl
    rw [e]
    exact h
  · have hinjlow : Function.Injective fun i => κ i (0, 1) := fun i j e =>
      (hκ.eq_of_eq i j _ hz1 _ hz1 e).1
    have : Nonempty ι := (Nat.card_pos_iff.1 (by omega)).1
    set Q : (Fin 3 → ℝ) → ℝ := fun y => P (χ (Function.invFun (fun i => κ i (0, 1)) y) 0) with hQdef
    have hQ : ∀ i, Q (κ i (0, 1)) = P (χ i 0) := fun i => by
      simp only [Q]
      rw [show Function.invFun (fun i => κ i (0, 1)) (κ i (0, 1)) = i from
        Function.leftInverse_invFun hinjlow i]
    have hcard' : low.card = Nat.card ι := by
      rw [Finset.card_image_of_injective _ hinjlow, Finset.card_univ, Nat.card_eq_fintype_card]
    obtain ⟨𝒜, h𝒜⟩ := hG₁flow Q (hcard' ▸ hcard)
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        rw [hQ]; exact hP i)
      (fun h2 x hx y hy hxy => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        rw [hQ, hQ]
        exact hP2 (hcard' ▸ h2) i j fun e => hxy (by rw [e]))
    exact hκ.exists_isFlow_tree hG₁K (hlow ▸ hG₁.2.1) (hlow ▸ h𝒜) hQ hP

end HandleCalculus.Shadow
