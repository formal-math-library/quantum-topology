import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.NerveRealisation
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Stage
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Weights

/-!
# Triangulation of a smooth domain

A closed set of a second countable smooth 3-manifold which near each of its points is a
neighbourhood or a half-space in a chart is triangulated. Along an exhaustion there are smooth
complexes cut along the set whose changes are piecewise affine over the compact sets reached
earlier. Cubes in them around the shells of the exhaustion form a locally finite family of pieces
with faded coordinates which are piecewise affine on every piece, and the faces of the pieces in
the set are realised in the nerve of a piecewise affine partition of unity through these
coordinates.

## Main results

* `Canon.IsHalfSpaceDomain.exists_triangulation`
-/

noncomputable section

open Set Filter Geometry Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The part of a set reached between the compact sets of index one less and two more of an
exhaustion. -/
def shell {X : Type*} [TopologicalSpace X] (L : CompactExhaustion X) (n : ℕ) : Set X :=
  interior (L (n + 2)) \ L (n - 1)

/-- A piece over the `n`th shell of an exhaustion: cubes of one size in a complex, which lie over
the shell when doubled and which cover the compact core of the shell. -/
structure ShellPiece {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {D : Set X} (S : CutComplex D) (L : CompactExhaustion X) (n : ℕ) where
  /-- The size of the cubes. -/
  radius : ℝ
  /-- The size is positive. -/
  radius_pos : 0 < radius
  /-- The centres of the cubes. -/
  centres : Finset (Fin S.dim → ℝ)
  /-- The doubled cubes lie over the shell. -/
  mem_shell : ∀ a ∈ centres, ∀ x ∈ S.complex.space ∩ closedBall a (2 * radius),
    S.map x ∈ shell L n
  /-- The cubes cover the core of the shell. -/
  exists_centre : ∀ x ∈ S.complex.space, S.map x ∈ L (n + 1) \ interior (L n) →
    ∃ a ∈ centres, x ∈ closedBall a radius

/-- A closed set which about each of its points is a neighbourhood or a half-space in a chart,
in a second countable smooth 3-manifold, is homeomorphic to the polyhedron of a countable,
locally finite complex of dimension at most three. -/
theorem IsHalfSpaceDomain.exists_triangulation {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] {D : Set X} (hD : IsHalfSpaceDomain D) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (K : SimplicialComplex ℝ E),
      K.faces.Countable ∧ K.IsStarFinite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
        Nonempty (K.Polyhedron ≃ₜ D) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨Fin 0 → ℝ, inferInstance, inferInstance, ⊥, by simp [SimplicialComplex.faces_bot],
      fun v hv => ?_, by simp [SimplicialComplex.faces_bot], ?_⟩
    · simp [SimplicialComplex.faces_bot]
    · have : IsEmpty (⊥ : SimplicialComplex ℝ (Fin 0 → ℝ)).Polyhedron :=
        ⟨fun x => by simpa [SimplicialComplex.space_bot] using x.2⟩
      exact ⟨Homeomorph.empty⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  set L : CompactExhaustion X := (CompactExhaustion.choice X).shiftr
  have hL0 : L 0 = ∅ := rfl
  obtain ⟨S₀, hS₀, hS₀c⟩ := hD.exists_stages L
  let S : ℕ → CutComplex D := fun n => S₀ (n + 3)
  have hcover : ∀ n, L (n + 2) ⊆ (S n).image := fun n =>
    ((L.subset (by omega)).trans (hS₀ (n + 3))).trans interior_subset
  have hchange : ∀ i j, IsPiecewiseAffineOn (invFunOn (S i).map (S i).complex.space ∘ (S j).map)
      ((S j).complex.space ∩ (S j).map ⁻¹' L (min i j + 2)) := by
    intro i j
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij]
      exact (hS₀c (i + 2) (j + 3) (by omega)).2
    · rw [min_eq_right hij]
      exact (hS₀c (j + 2) (i + 3) (by omega)).1
  have hshell_fin : LocallyFinite (shell L) := fun x => by
    obtain ⟨k, hk⟩ := L.exists_mem x
    refine ⟨interior (L (k + 1)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hk),
      (finite_Iic (k + 2)).subset fun n ⟨y, hy, hy'⟩ => ?_⟩
    simp only [mem_Iic]
    by_contra hn
    exact hy.2 (L.subset (show k + 1 ≤ n - 1 by omega) (interior_subset hy'))
  have hshell_open : ∀ n, IsOpen (shell L n) := fun n =>
    isOpen_interior.sdiff (L.isCompact _).isClosed
  have hshell_sub : ∀ n, shell L n ⊆ L (n + 2) := fun n => sdiff_subset.trans interior_subset
  -- the pieces
  have hpiece : ∀ n, Nonempty (ShellPiece (S n) L n) := by
    intro n
    have hRV : L (n + 1) \ interior (L n) ⊆ shell L n := by
      refine fun x hx => ⟨L.subset_interior_succ _ hx.1, fun hx' => ?_⟩
      rcases n with _ | k
      · rw [hL0] at hx'
        exact hx'
      · exact hx.2 (L.subset_interior_succ k hx')
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 (S n).isSmooth.continuousOn _ (hshell_open n)
    have hK := (S n).isSmooth.isCompact_space
    obtain ⟨r, hr, t, htU, hXt⟩ := exists_finset_closedBall
      (hK.of_isClosed_subset ((S n).isSmooth.continuousOn.preimage_isClosed_of_isClosed hK.isClosed
        ((L.isCompact (n + 1)).diff isOpen_interior).isClosed) inter_subset_left) hU
      fun x hx => (hUeq.subset ⟨hRV hx.2, hx.1⟩).1
    exact ⟨⟨r, hr, t, fun a ha x hx => (hUeq.superset ⟨htU a ha hx.2, hx.1⟩).1, fun x hx hxR =>
      mem_iUnion₂.1 (hXt ⟨hx, hxR⟩) |>.imp fun a ha => ⟨ha.1, ha.2⟩⟩⟩
  let P := fun n => (hpiece n).some
  choose Q hQ using fun n => fun a : (P n).centres =>
    exists_halfSpaceInter_eq_closedBall (a : Fin (S n).dim → ℝ) (P n).radius_pos.le
  choose B hB hBs hBf using fun n => exists_complex_inter (S n).isSmooth.finite (Q n)
  have hBmem : ∀ n, ∀ x ∈ (B n).space, x ∈ (S n).complex.space ∧ (S n).map x ∈ shell L n ∧
      ∃ a ∈ (P n).centres, x ∈ closedBall a (P n).radius := fun n x hx => by
    rw [hBs n] at hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx.2
    rw [hQ n a] at ha
    exact ⟨hx.1, (P n).mem_shell a a.2 x ⟨hx.1, closedBall_subset_closedBall
      (by linarith [(P n).radius_pos]) ha⟩, a, a.2, ha⟩
  let K : ∀ n, SimplicialComplex ℝ (Fin (S n).dim → ℝ) := fun n =>
    { faces := {u ∈ (B n).faces | MapsTo (S n).map (convexHull ℝ (u : Set _)) D}
      isRelLowerSet_faces := fun u hu => ⟨(B n).nonempty_of_mem_faces hu.1, fun v hvu hv =>
        ⟨(B n).down_closed hu.1 hvu hv, hu.2.mono_left (convexHull_mono (Finset.coe_subset.2 hvu))⟩⟩
      indep := fun hu => (B n).indep hu.1
      inter_subset_convexHull := fun hu hv => (B n).inter_subset_convexHull hu.1 hv.1 }
  have hKsub : ∀ n, (K n).space ⊆ (B n).space := fun n x hx => by
    obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact (B n).convexHull_subset_space hu.1 hxu
  have hKc : ∀ n, IsCompact (K n).space := fun n => by
    rw [SimplicialComplex.space]
    exact ((hB n).subset fun u hu => hu.1).isCompact_biUnion fun u _ =>
      u.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKcont : ∀ n, ContinuousOn (S n).map (K n).space := fun n =>
    (S n).isSmooth.continuousOn.mono ((hKsub n).trans fun x hx => (hBmem n x hx).1)
  -- coordinates
  let C := Σ n, (P n).centres
  let ι := Σ n, (P n).centres × Option (Fin (S n).dim)
  let σ : ∀ n, (Fin (S n).dim → ℝ) → (Fin (S n).dim → ℝ) →ᴬ[ℝ] (Fin (S n).dim → ℝ) := fun n a =>
    (P n).radius⁻¹ • (ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ a)
  let g : ∀ n, Option (Fin (S n).dim) → (Fin (S n).dim → ℝ) → ℝ := fun n o u =>
    o.elim (cubeChart none u) fun j => (cubeChart (some j) u + cubeChart none u) / 2
  let coord : ι → X → ℝ := fun i => (shell L i.1).indicator fun z =>
    g i.1 i.2.2 (σ i.1 i.2.1 (invFunOn (S i.1).map (S i.1).complex.space z))
  let fade : C → X → ℝ := fun c => coord ⟨c.1, c.2, none⟩
  let box : ι → Set X := fun i => (S i.1).map '' ((S i.1).complex.space ∩
    closedBall (i.2.1 : Fin (S i.1).dim → ℝ) (2 * (P i.1).radius))
  have hσ : ∀ n a x, ‖σ n a x‖ = (P n).radius⁻¹ * dist x a := fun n a x => by
    simp [σ, norm_smul, dist_eq_norm, abs_of_pos (P n).radius_pos]
  have hgI : ∀ n o u, g n o u ∈ Icc (0 : ℝ) 1 := fun n o u => by
    have h₁ : cubeFade u ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rcases o with - | j
    · exact h₁
    · have h₂ : -cubeFade u ≤ cubeCoord j u ∧ cubeCoord j u ≤ cubeFade u :=
        ⟨le_max_left _ _, max_le (by linarith [h₁.1]) (min_le_left _ _)⟩
      change 0 ≤ (cubeCoord j u + cubeFade u) / 2 ∧ (cubeCoord j u + cubeFade u) / 2 ≤ 1
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hgPA : ∀ n o s, IsPiecewiseAffineOn (g n o) s := fun n o s => by
    rcases o with - | j
    · exact isPiecewiseAffineOn_cubeChart none s
    · exact ((isPiecewiseAffineOn_continuousAffineMap ((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap univ).comp
          ((isPiecewiseAffineOn_cubeChart (some j) s).prodMk (isPiecewiseAffineOn_cubeChart none s))
            (mapsTo_univ _ _)).congr fun u _ => by simp [g]; ring
  have hboxc : ∀ i, IsCompact (box i) := fun i =>
    ((S i.1).isSmooth.isCompact_space.inter_right isClosed_closedBall).image_of_continuousOn
      ((S i.1).isSmooth.continuousOn.mono inter_subset_left)
  have hboxV : ∀ i, box i ⊆ shell L i.1 := fun i => by
    rintro _ ⟨x, hx, rfl⟩
    exact (P i.1).mem_shell _ i.2.1.2 x hx
  have hzero : ∀ (i : ι), ∀ z ∈ shell L i.1, z ∉ box i →
      g i.1 i.2.2 (σ i.1 i.2.1 (invFunOn (S i.1).map (S i.1).complex.space z)) = 0 := by
    intro i z hz hzb
    obtain ⟨x, hx, rfl⟩ := hcover i.1 (hshell_sub i.1 hz)
    rw [(S i.1).isSmooth.injOn.leftInvOn_invFunOn hx]
    have h2 : 2 ≤ ‖σ i.1 i.2.1 x‖ := by
      rw [hσ, le_inv_mul_iff₀ (P i.1).radius_pos]
      by_contra hlt
      exact hzb (mem_image_of_mem _ ⟨hx, mem_closedBall.2 (by linarith)⟩)
    rcases i.2.2 with - | j
    · exact cubeChart_of_two_le none h2
    · simp [g, cubeChart_of_two_le _ h2]
  have hsupp : ∀ i, support (coord i) ⊆ box i := fun i z hz => by
    by_contra hzb
    by_cases hzV : z ∈ shell L i.1
    · exact hz ((indicator_of_mem hzV _).trans (hzero i z hzV hzb))
    · exact hz (indicator_of_notMem hzV _)
  have hcoordc : ∀ i, Continuous (coord i) := fun i => by
    refine continuous_indicator_of_isCompact (hshell_open _) (hboxc i) (hboxV i) ?_
      fun z hz hzb => hzero i z hz hzb
    exact (hgPA i.1 i.2.2 univ).1.comp ((σ i.1 i.2.1).continuous.comp_continuousOn
      ((continuousOn_invFunOn (S i.1).isSmooth.isCompact_space (S i.1).isSmooth.continuousOn
        (S i.1).isSmooth.injOn).mono ((hshell_sub i.1).trans (hcover i.1)))) (mapsTo_univ _ _)
  have hcoordI : ∀ i z, coord i z ∈ Icc (0 : ℝ) 1 := fun i z => by
    by_cases hz : z ∈ shell L i.1
    · simp only [coord, indicator_of_mem hz]
      exact hgI _ _ _
    · simp [coord, indicator_of_notMem hz]
  have hcoordfin : LocallyFinite fun i => support (coord i) := fun z => by
    obtain ⟨O, hO, hfin⟩ := hshell_fin z
    refine ⟨O, hO, ((hfin.biUnion (t := fun n => (range fun o => (⟨n, o⟩ : ι)))
      fun n _ => finite_range _)).subset ?_⟩
    rintro ⟨n, o⟩ ⟨y, hy, hyO⟩
    exact mem_biUnion (show n ∈ {n | (shell L n ∩ O).Nonempty} from
      ⟨y, hboxV _ (hsupp _ hy), hyO⟩) (mem_range_self o)
  have hcoordsupp : ∀ i, IsCompact (closure (support (coord i))) := fun i =>
    (hboxc i).of_isClosed_subset isClosed_closure
      (closure_minimal (hsupp i) (hboxc i).isClosed)
  have hcoordPA : ∀ i j, IsPiecewiseAffineOn (coord i ∘ (S j).map) (K j).space := by
    intro i j
    refine isPiecewiseAffineOn_of_finite_cover (s := fun b : Bool => bif b
      then (K j).space ∩ (S j).map ⁻¹' box i
      else (K j).space ∩ (S j).map ⁻¹' {z | coord i z = 0}) ?_ ?_ ?_
    · rintro (_ | _)
      · exact (hKcont j).preimage_isClosed_of_isClosed (hKc j).isClosed
          (isClosed_eq (hcoordc i) continuous_const)
      · exact (hKcont j).preimage_isClosed_of_isClosed (hKc j).isClosed (hboxc i).isClosed
    · intro x hx
      by_cases h0 : coord i ((S j).map x) = 0
      · exact mem_iUnion.2 ⟨false, hx, h0⟩
      · exact mem_iUnion.2 ⟨true, hx, hsupp i h0⟩
    · rintro (_ | _)
      · exact (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun x hx => hx.2.2
      · refine ((((hgPA i.1 i.2.2 univ).comp (isPiecewiseAffineOn_continuousAffineMap
          (σ i.1 i.2.1) univ) (mapsTo_univ _ _)).comp (hchange i.1 j) (mapsTo_univ _ _)).mono
            fun x hx => ?_).congr fun x hx => ?_
        · obtain ⟨hxK, hxV, -⟩ := hBmem j x (hKsub j hx.1)
          refine ⟨hxK, ?_⟩
          rcases le_total i.1 j with hij | hij
          · rw [mem_preimage, min_eq_left hij]
            exact hshell_sub _ (hboxV i hx.2.2)
          · rw [mem_preimage, min_eq_right hij]
            exact hshell_sub _ hxV
        · simp only [comp_apply, coord, indicator_of_mem (hboxV i hx.2.2)]
  -- the pieces cover the set, and the coordinates separate its points
  have hcore : ∀ z, ∃ (n : ℕ) (a : (P n).centres) (x : Fin (S n).dim → ℝ),
      x ∈ (B n).space ∧ (S n).map x = z ∧ ‖σ n a x‖ ≤ 1 ∧ z ∈ shell L n := by
    intro z
    have hex := L.exists_mem z
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hz := Nat.find_spec hex
      rw [h0, hL0] at hz
      exact hz
    have hz : z ∈ L (n + 1) \ interior (L n) := ⟨hn ▸ Nat.find_spec hex, fun h =>
      Nat.find_min hex (show n < Nat.find hex by omega) (interior_subset h)⟩
    obtain ⟨x, hx, rfl⟩ := hcover n (L.subset (show n + 1 ≤ n + 2 by omega) hz.1)
    obtain ⟨a, ha, hxa⟩ := (P n).exists_centre x hx hz
    have hxB : x ∈ (B n).space := by
      rw [hBs n]
      exact ⟨hx, mem_iUnion.2 ⟨⟨a, ha⟩, (hQ n ⟨a, ha⟩).symm ▸ hxa⟩⟩
    refine ⟨n, ⟨a, ha⟩, x, hxB, rfl, ?_, (hBmem n x hxB).2.1⟩
    rw [hσ, inv_mul_le_iff₀ (P n).radius_pos, mul_one]
    exact mem_closedBall.1 hxa
  have hsep : InjOn (fun z i => coord i z) D := by
    intro z hz z' _ hzz
    obtain ⟨n, a, x, hx, rfl, hx1, hxV⟩ := hcore z
    have hval : ∀ o, coord ⟨n, a, o⟩ z' = g n o (σ n a x) := fun o => by
      refine (congrFun hzz ⟨n, a, o⟩).symm.trans ?_
      simp only [coord, indicator_of_mem hxV,
        (S n).isSmooth.injOn.leftInvOn_invFunOn (hBmem n x hx).1]
    have hnone : coord ⟨n, a, none⟩ z' = 1 := (hval none).trans (cubeChart_none hx1)
    have hz' : z' ∈ shell L n := by
      by_contra h
      simp [coord, indicator_of_notMem h] at hnone
    obtain ⟨x', hx', rfl⟩ := hcover n (hshell_sub n hz')
    simp only [coord, indicator_of_mem hz', (S n).isSmooth.injOn.leftInvOn_invFunOn hx'] at hval
    have hn' : cubeChart none (σ n a x') = 1 := (hval none).trans (cubeChart_none hx1)
    have hσσ : σ n a x = σ n a x' := funext fun j => by
      have := hval (some j)
      simp only [g, Option.elim_some, hn', cubeChart_none hx1] at this
      rw [← cubeChart_some j hx1, ← cubeChart_some j (norm_le_one_of_cubeChart_none hn')]
      linarith
    have : x = x' := by
      simpa [σ, smul_right_injective _ (inv_ne_zero (P n).radius_pos.ne') |>.eq_iff] using hσσ
    rw [this]
  have hfade : ∀ z, ∃ c, fade c z = 1 := fun z => by
    obtain ⟨n, a, x, hx, rfl, hx1, hxV⟩ := hcore z
    refine ⟨⟨n, a⟩, ?_⟩
    simp only [fade, coord, indicator_of_mem hxV,
      (S n).isSmooth.injOn.leftInvOn_invFunOn (hBmem n x hx).1]
    exact cubeChart_none hx1
  -- enumeration
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat ι
  let code' : C → ℕ := fun c => code ⟨c.1, c.2, none⟩
  let f : ℕ → X → ℝ := extend code coord 0
  let χ : ℕ → X → ℝ := extend code' fade 0
  have hinjC : Injective fun c : C => (⟨c.1, c.2, none⟩ : ι) := by
    rintro ⟨n, a⟩ ⟨n', a'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (eq_of_heq h)
    rfl
  have hcode' : Injective code' := hcode.comp hinjC
  have hpad : ∀ {T : Type} (c : T → ℕ) (u : T → X → ℝ), Injective c →
      (∀ t, Continuous (u t)) → (∀ t z, u t z ∈ Icc (0 : ℝ) 1) →
      (LocallyFinite fun t => support (u t)) → (∀ t, IsCompact (closure (support (u t)))) →
      (∀ k, Continuous (extend c u 0 k)) ∧ (∀ k z, extend c u 0 k z ∈ Icc (0 : ℝ) 1) ∧
        (LocallyFinite fun k => support (extend c u 0 k)) ∧
        ∀ k, IsCompact (closure (support (extend c u 0 k))) := by
    intro T c u hc huc huI hufin husupp
    have hk : ∀ k, (∃ t, c t = k ∧ extend c u 0 k = u t) ∨
        (k ∉ range c ∧ extend c u 0 k = 0) := fun k => by
      by_cases h : k ∈ range c
      · obtain ⟨t, rfl⟩ := h
        exact .inl ⟨t, rfl, hc.extend_apply _ _ _⟩
      · exact .inr ⟨h, extend_apply' _ _ _ fun ⟨t, ht⟩ => h ⟨t, ht⟩⟩
    refine ⟨fun k => ?_, fun k z => ?_, fun z => ?_, fun k => ?_⟩
    · rcases hk k with ⟨t, -, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact huc t
      · exact continuous_const
    · rcases hk k with ⟨t, -, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact huI t z
      · simp
    · obtain ⟨O, hO, hfin⟩ := hufin z
      refine ⟨O, hO, (hfin.image c).subset fun k ⟨y, hy, hyO⟩ => ?_⟩
      replace hy : y ∈ support (extend c u 0 k) := hy
      rcases hk k with ⟨t, ht, h⟩ | ⟨-, h⟩ <;> rw [h] at hy
      · exact ⟨t, ⟨y, hy, hyO⟩, ht⟩
      · simp at hy
    · rcases hk k with ⟨t, -, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact husupp t
      · simp [support_zero]
  obtain ⟨hfc, hfI, hffin, hfs⟩ := hpad code coord hcode hcoordc hcoordI hcoordfin hcoordsupp
  obtain ⟨hχc, hχI, hχfin, hχs⟩ := hpad code' fade hcode' (fun c => hcoordc _)
    (fun c => hcoordI _) (hcoordfin.comp_injective hinjC) (fun c => hcoordsupp _)
  obtain ⟨w, hw, hwfin, hws, hw0, hw1, hwinj, hwPA⟩ := exists_piecewiseAffine_weights
    (f := f) (χ := χ) hfc hχc hfI hχI hffin hχfin hfs hχs
    (fun z hz z' hz' h => hsep hz hz' (funext fun i => by
      simpa [f, hcode.extend_apply] using congrFun h (code i)))
    (fun z _ => by
      obtain ⟨c, hc⟩ := hfade z
      calc (1 : ℝ) = χ (code' c) z := by simp [χ, hcode'.extend_apply, hc]
        _ ≤ ∑ᶠ k, χ k z := single_le_finsum (code' c) (hχfin.point_finite z) fun k => (hχI k z).1)
  have hPA' : ∀ {T : Type} (c : T → ℕ) (u : T → X → ℝ), Injective c → ∀ j,
      (∀ t, IsPiecewiseAffineOn (u t ∘ (S j).map) (K j).space) →
        ∀ k, IsPiecewiseAffineOn (extend c u 0 k ∘ (S j).map) (K j).space := by
    intro T c u hc j hu k
    by_cases h : k ∈ range c
    · obtain ⟨t, rfl⟩ := h
      rw [hc.extend_apply]
      exact hu t
    · rw [extend_apply' _ _ _ fun ⟨t, ht⟩ => h ⟨t, ht⟩]
      exact (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun _ _ => rfl
  refine exists_triangulation_of_weights K (fun n => (S n).map)
    (fun n => (hB n).subset fun u hu => hu.1) (fun n u hu => ?_) hKcont
    (hshell_fin.subset fun n => ?_) ?_ hw hwfin hws hw0 hw1 hwinj
    fun j i => hwPA (S j).map (K j).space ((hKc j).image_of_continuousOn (hKcont j))
      (hPA' code coord hcode j fun i => hcoordPA i j)
      (hPA' code' fade hcode' j fun c => hcoordPA _ j) i
  · exact ((S n).isSmooth.of_exists_face (hB n) (hBf n)).card_le_four hu.1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hBmem n x (hKsub n hx)).2.1
  · refine Subset.antisymm (iUnion_subset fun n => ?_) fun z hz => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact hu.2 hxu
    · obtain ⟨n, a, x, hx, rfl, -, -⟩ := hcore z
      obtain ⟨u, hu, hxu, huD⟩ := (S n).cut.of_exists_face (hBf n) x hx hz
      exact mem_iUnion.2 ⟨n, mem_image_of_mem _
        (SimplicialComplex.mem_space_iff.2 ⟨u, ⟨hu, huD⟩, hxu⟩)⟩

end Canon
