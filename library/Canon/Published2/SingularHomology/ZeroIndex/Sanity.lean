import Canon.Lemmas.Links2.SingularHomology.ZeroIndex
import Canon.Published2.SingularHomology.LocalDegree.Sanity
import Canon.Published2.SingularHomology.ZeroIndex
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tests for the intersection number with a set of zeros

* For a chain near the zeros it is the local degree of the image, and it vanishes on relative
  boundaries, so for chains which miss the zeros; these properties determine it.
* If the map is defined on the whole space the number is the local degree of the image of the chain,
  whatever the neighbourhood of the zeros.
* A chain of a fibre of the projection `Y × ℝⁿ → Y` meets the zero section with its local degree at
  zero.
* The circle, run through once, meets a point once, although its coordinate is not defined
  everywhere. Zeros of opposite signs cancel: a path from `-2` to `2` has the number zero for
  `x² - 1`.
-/

noncomputable section

namespace Published2.SingularHomology.ZeroIndexSanity

open CategoryTheory Simplicial Opposite AlgebraicTopology TopologicalSpace Set
open RelativeCyclesSanity LocalDegreeSanity

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Opens X} {n : ℕ}

section Basic

variable {f : C(U, EuclideanSpace ℝ (Fin n))} (hf : IsClosed (zeros f))

/-- For a chain of the neighbourhood the number is the local degree at zero of its image. -/
theorem zeroIndex_inclusion (w : relativeCycles ℤ (f ⁻¹' {0})ᶜ n) :
    zeroIndex f hf (mapRelativeCycles ℤ (inclusion U) (mapsTo_inclusion f) n w) =
      localDegree 0 (mapRelativeCycles ℤ f (mapsTo_compl_zero f) n w) :=
  zeroIndex_eq hf (by rw [sub_self]; exact Submodule.zero_mem _)

/-- The number vanishes on relative boundaries: it depends only on the class of the chain in
`H_n(X, X ∖ F)`. -/
theorem zeroIndex_eq_zero_of_mem {z : relativeCycles ℤ (zeros f)ᶜ n}
    (hz : z.1 ∈ relativeBoundaries ℤ (zeros f)ᶜ n) : zeroIndex f hf z = 0 := by
  rw [zeroIndex_eq hf (w := 0), map_zero, map_zero]
  rwa [map_zero, Submodule.coe_zero, sub_zero]

/-- A chain which misses the zeros has the number zero. -/
theorem zeroIndex_eq_zero_of_mem_subspaceChains {z : relativeCycles ℤ (zeros f)ᶜ n}
    (hz : z.1 ∈ subspaceChains ℤ (zeros f)ᶜ n) : zeroIndex f hf z = 0 :=
  zeroIndex_eq_zero_of_mem hf (Submodule.mem_sup_right hz)

/-- The value on chains of the neighbourhood and the vanishing on relative boundaries determine the
number. -/
theorem eq_zeroIndex (φ : relativeCycles ℤ (zeros f)ᶜ n →+ ℤ)
    (h : ∀ w : relativeCycles ℤ (f ⁻¹' {0})ᶜ n,
      φ (mapRelativeCycles ℤ (inclusion U) (mapsTo_inclusion f) n w) =
        localDegree 0 (mapRelativeCycles ℤ f (mapsTo_compl_zero f) n w))
    (h0 : ∀ z, z.1 ∈ relativeBoundaries ℤ (zeros f)ᶜ n → φ z = 0) : φ = zeroIndex f hf := by
  ext z
  obtain ⟨-, ⟨w, hw, -⟩, -⟩ := existsUnique_localDegree_map f hf z
  rw [zeroIndex_eq hf hw, ← h, ← sub_eq_zero, ← map_sub]
  exact h0 _ hw

end Basic

/-- If the map is defined on the whole space, the number is the local degree of the image of the
chain. -/
theorem zeroIndex_comp_inclusion (f : C(X, EuclideanSpace ℝ (Fin n)))
    (hf : IsClosed (zeros (f.comp (inclusion U))))
    (h : MapsTo f (zeros (f.comp (inclusion U)))ᶜ {0}ᶜ)
    (z : relativeCycles ℤ (zeros (f.comp (inclusion U)))ᶜ n) :
    zeroIndex (f.comp (inclusion U)) hf z = localDegree 0 (mapRelativeCycles ℤ f h n z) := by
  obtain ⟨-, ⟨w, hw, -⟩, -⟩ := existsUnique_localDegree_map _ hf z
  rw [zeroIndex_eq hf hw, ← mapRelativeCycles_comp rfl (mapsTo_inclusion _) h]
  refine (localDegree_eq_of_sub_mem ?_).symm
  rw [← Submodule.coe_sub, ← map_sub]
  exact map_mem_relativeBoundaries f h hw

/-- A chain of the fibre over `p` of the projection `Y × ℝⁿ → Y` meets the zeros `Y × {0}` of the
other projection with its local degree at zero. -/
theorem zeroIndex_snd_slice (p : Y) {U : Opens (Y × EuclideanSpace ℝ (Fin n))}
    (hf : IsClosed (zeros ((ContinuousMap.snd : C(Y × EuclideanSpace ℝ (Fin n), _)).comp
      (inclusion U)))) (hU : ∀ q : Y, (q, 0) ∈ U)
    (z : relativeCycles ℤ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    ∃ h : MapsTo ((ContinuousMap.const _ p).prodMk (ContinuousMap.id (EuclideanSpace ℝ (Fin n))))
        {0}ᶜ (zeros ((ContinuousMap.snd : C(Y × EuclideanSpace ℝ (Fin n), _)).comp
          (inclusion U)))ᶜ,
      zeroIndex _ hf (mapRelativeCycles ℤ _ h n z) = localDegree 0 z := by
  have h : MapsTo ((ContinuousMap.const _ p).prodMk
      (ContinuousMap.id (EuclideanSpace ℝ (Fin n)))) {0}ᶜ
        (zeros ((ContinuousMap.snd : C(Y × EuclideanSpace ℝ (Fin n), _)).comp (inclusion U)))ᶜ := by
    rintro v hv ⟨x, hx, hxv⟩
    exact hv ((congrArg Prod.snd hxv).symm.trans hx)
  refine ⟨h, ?_⟩
  have h' : MapsTo (ContinuousMap.snd : C(Y × EuclideanSpace ℝ (Fin n), _))
      (zeros ((ContinuousMap.snd : C(Y × EuclideanSpace ℝ (Fin n), _)).comp (inclusion U)))ᶜ
        {0}ᶜ := by
    rintro ⟨q, v⟩ hv (rfl : v = 0)
    exact hv ⟨⟨(q, 0), hU q⟩, rfl, rfl⟩
  rw [zeroIndex_comp_inclusion _ hf h', mapRelativeCycles_comp (m := ContinuousMap.id _) rfl h h'
    (mapsTo_id _)]
  exact congrArg _ (mapRelativeCycles_id _ z)

/-- A number as a point of `ℝ¹`. -/
def line : C(ℝ, EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun x => WithLp.toLp 2 fun _ => x, (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    continuous_id)⟩

/-- The coordinate `x - 1 / 2` on the circle `ℝ / ℤ` without the point `0`. -/
def coordinate : C((⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens (AddCircle (1 : ℝ))),
    EuclideanSpace ℝ (Fin 1)) :=
  line.comp ⟨fun x => (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) - 1 / 2,
    (continuousOn_iff_continuous_domRestrict.1
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).continuousOn_symm).sub continuous_const⟩

/-- The path once round the circle. -/
def loop : C(stdSimplex ℝ (Fin 2), AddCircle (1 : ℝ)) :=
  ⟨fun t => (t 1 : ℝ), (AddCircle.continuous_mk' 1).comp
    ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- A number is zero as a point of `ℝ¹` exactly if it is zero. -/
theorem line_eq_zero_iff {x : ℝ} : line x = 0 ↔ x = 0 :=
  ⟨fun h => congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h, fun h => by
    rw [h]
    rfl⟩

/-- The coordinate of a point of the path. -/
theorem coordinate_loop {t : stdSimplex ℝ (Fin 2)} (h : loop t ≠ 0) :
    coordinate ⟨loop t, h⟩ = line (t 1 - 1 / 2) := by
  have h0 : (0 : ℝ) ≤ t 1 := t.2.1 1
  have h1 : t 1 < 0 + 1 := by
    have hs : t 0 + t 1 = 1 := (Fin.sum_univ_two _).symm.trans t.2.2
    have h0' : (0 : ℝ) ≤ t 0 := t.2.1 0
    refine lt_of_le_of_ne (by linarith) fun h' => h ?_
    show ((t 1 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [h', zero_add, AddCircle.coe_period]
  have e : (AddCircle.equivIco (1 : ℝ) 0 (t 1 : ℝ) : ℝ) = t 1 := by
    rw [AddCircle.equivIco_coe_eq ⟨h0, h1⟩]
  exact congrArg (fun x : ℝ => line (x - 1 / 2)) e

/-- The path from the first to the second vertex in its coordinate `t₁ - 1 / 2`. -/
def segment : C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 1)) :=
  line.comp ⟨fun t => t 1 - 1 / 2,
    ((continuous_apply 1).comp continuous_subtype_val).sub continuous_const⟩

/-- A straight path through zero in the positive direction has local degree one. -/
theorem localDegree_segment :
    ∃ h : Finsupp.single (path segment) (1 : ℤ) ∈ relativeCycles ℤ {0}ᶜ 1,
      localDegree 0 ⟨_, h⟩ = 1 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![line (-(1 / 2)), line (1 / 2)]
  let t₀ : stdSimplex ℝ (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by positivity, by simp⟩
  have hdet : (edgeMatrix v).det = 1 := by
    rw [Matrix.det_unique]
    show (1 / 2 : ℝ) - -(1 / 2) = 1
    norm_num
  have hseg : path segment = affineSimplex v := by
    refine congrArg _ (ContinuousMap.ext fun t => ?_)
    have hs : t 0 + t 1 = 1 := (Fin.sum_univ_two _).symm.trans t.2.2
    ext i
    show (t 1 - 1 / 2 : ℝ) = (∑ k, t k • v k) i
    rw [Fin.sum_univ_two]
    show (t 1 - 1 / 2 : ℝ) = t 0 * -(1 / 2) + t 1 * (1 / 2)
    linarith
  have h0 : ∑ k, t₀ k • v k = 0 := by
    ext i
    rw [Fin.sum_univ_two]
    show (1 / 2 : ℝ) * -(1 / 2) + 1 / 2 * (1 / 2) = 0
    norm_num
  have h := localDegree_affineSimplex v t₀ (fun _ => show (0 : ℝ) < 1 / 2 by positivity)
    (hdet.trans_ne one_ne_zero)
  rw [h0, hdet, ← hseg] at h
  simpa using h

/-- The circle, run through once, meets the point `1 / 2` once. -/
theorem zeroIndex_loop (hf : IsClosed (zeros coordinate)) :
    ∃ h : Finsupp.single (path loop) (1 : ℤ) ∈ relativeCycles ℤ (zeros coordinate)ᶜ 1,
      zeroIndex coordinate hf ⟨_, h⟩ = 1 := by
  let V : Opens (stdSimplex ℝ (Fin 2)) :=
    ⟨loop ⁻¹' {0}ᶜ, isOpen_compl_singleton.preimage loop.continuous⟩
  have hV : zeros (segment.comp (inclusion V)) = segment ⁻¹' {0} := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ht) fun t ht =>
      ⟨⟨t, fun h => ?_⟩, ht, rfl⟩
    have h1 : t 1 = 1 / 2 := sub_eq_zero.1 (line_eq_zero_iff.1 ht)
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (x := t 1) (y := 0) (by rw [h1]; norm_num) (by norm_num)).1 h
    norm_num [h1] at h2
  have hf' : IsClosed (zeros (segment.comp (inclusion V))) :=
    hV ▸ isClosed_singleton.preimage segment.continuous
  have hz : Finsupp.single (path (ContinuousMap.id _)) (1 : ℤ) ∈
      relativeCycles ℤ (zeros (segment.comp (inclusion V)))ᶜ 1 := by
    refine (path_mem_relativeCycles_iff _).2 (Or.inr ?_)
    rw [hV]
    constructor <;> intro h <;> norm_num [segment, line_eq_zero_iff] at h
  have hl : MapsTo loop (zeros (segment.comp (inclusion V)))ᶜ (zeros coordinate)ᶜ := by
    rintro t ht ⟨x, hx, hxt⟩
    have h : loop t ≠ 0 := hxt ▸ x.2
    refine ht ⟨⟨t, h⟩, (coordinate_loop h).symm.trans (Eq.trans ?_ hx), rfl⟩
    exact congrArg coordinate (Subtype.ext hxt.symm)
  have hs : MapsTo segment (zeros (segment.comp (inclusion V)))ᶜ {0}ᶜ := fun t ht h =>
    ht (hV.ge h)
  have h1 := zeroIndex_map hf loop hf' (fun y => ⟨y.2, (coordinate_loop y.2).symm⟩) hl ⟨_, hz⟩
  have h2 := zeroIndex_comp_inclusion segment hf' hs ⟨_, hz⟩
  obtain ⟨h, h3⟩ := localDegree_segment
  have e1 : (mapRelativeCycles ℤ loop hl 1 ⟨_, hz⟩).1 = Finsupp.single (path loop) (1 : ℤ) :=
    Finsupp.mapDomain_single
  have e2 : mapRelativeCycles ℤ segment hs 1 ⟨_, hz⟩ = ⟨_, h⟩ :=
    Subtype.ext Finsupp.mapDomain_single
  refine ⟨e1 ▸ (mapRelativeCycles ℤ loop hl 1 ⟨_, hz⟩).2, ?_⟩
  exact (congrArg _ (Subtype.ext e1.symm)).trans
    (h1.trans (h2.trans ((congrArg (localDegree 0) e2).trans h3)))

/-- The function `x² - 1` on the line. -/
def parabola : C(ℝ, EuclideanSpace ℝ (Fin 1)) :=
  line.comp ⟨fun x => x ^ 2 - 1, by fun_prop⟩

/-- The straight path from `-2` to `2`. -/
def longPath : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun t => 4 * t 1 - 2, (continuous_const.mul
    ((continuous_apply 1).comp continuous_subtype_val)).sub continuous_const⟩

/-- Zeros of opposite signs cancel: a path from `-2` to `2` runs through the two zeros of `x² - 1`,
and the number is zero. -/
theorem zeroIndex_longPath (hf : IsClosed (zeros (parabola.comp (inclusion ⊤)))) :
    ∃ h : Finsupp.single (path longPath) (1 : ℤ) ∈
        relativeCycles ℤ (zeros (parabola.comp (inclusion ⊤)))ᶜ 1,
      zeroIndex (parabola.comp (inclusion ⊤)) hf ⟨_, h⟩ = 0 := by
  have hz : zeros (parabola.comp (inclusion ⊤)) = parabola ⁻¹' {0} :=
    Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ht) fun t ht => ⟨⟨t, trivial⟩, ht, rfl⟩
  have h : Finsupp.single (path longPath) (1 : ℤ) ∈
      relativeCycles ℤ (zeros (parabola.comp (inclusion ⊤)))ᶜ 1 := by
    refine (path_mem_relativeCycles_iff _).2 (Or.inr ?_)
    rw [hz]
    constructor <;> intro h <;> norm_num [parabola, longPath, line_eq_zero_iff] at h
  refine ⟨h, ?_⟩
  rw [zeroIndex_comp_inclusion parabola hf fun t ht h => ht (hz.ge h)]
  refine (localDegree_eq_of_d_eq _ 0 ?_).trans (map_zero _)
  have e : parabola (longPath (stdSimplex.vertex 1)) =
      parabola (longPath (stdSimplex.vertex 0)) := by
    norm_num [parabola, longPath]
  refine (congrArg _ Finsupp.mapDomain_single).trans
    ((d_path (R := ℤ) (parabola.comp longPath)).trans ((sub_eq_zero.2 ?_).trans (map_zero _).symm))
  exact congrArg (fun p => Finsupp.single (point p) 1) e

end Published2.SingularHomology.ZeroIndexSanity

end
