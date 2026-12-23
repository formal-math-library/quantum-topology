/-
The ordered tetrahedra of a gluing as cells of hyperbolic space completed at the cusps.
-/
import Canon.Lemmas.ExtendedBloch.CuspChains
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellCusps
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellOrder
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedIntegrals

/-!
# The cells in the completed space

Hyperbolic space completed at the parabolic fixed points carries an ideal tetrahedron as a
singular simplex that sends the vertices to the ideal points and is smooth off them.  The cells of
glued tetrahedra agree along faces up to the group.

## Main definitions

* `VolumeConjecture.Expansion.cellHat`: the singular simplex.

## Main results

* `VolumeConjecture.Expansion.isSmoothOffVertices_cellHat`
* `VolumeConjecture.Expansion.exists_smul_cellHat_face`
-/

noncomputable section

open Matrix Set Filter Topology CuspChains DecoratedSimplex
open scoped MatrixGroups OnePoint

namespace VolumeConjecture.Expansion

open Canon Canon.IdealTetrahedron
open Hyperbolic (moebiusAtInfinity CompleteStructure horoball otherGroup)
open Hyperbolic.CompleteStructure (cuspAction IsCuspCoordinates.deepNhd)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A weight vector of the simplex with a weight one is a vertex. -/
theorem eq_single_of_apply_eq_one {n : ℕ} {u : stdSimplex ℝ (Fin n)} {k : Fin n}
    (hk : u.1 k = 1) : u.1 = Pi.single k 1 :=
  funext fun l => by
    rcases eq_or_ne l k with rfl | hl
    · simpa using hk
    · rw [Pi.single_eq_of_ne hl]
      have h2 : u.1 l + u.1 k ≤ 1 := by
        rw [← u.2.2, ← Finset.sum_pair hl]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => u.2.1 s
      linarith [u.2.1 l]

/-- A weight vector of the simplex outside `weightSimplex` is a vertex. -/
theorem exists_eq_single_of_not_mem {u : stdSimplex ℝ (Fin 4)} (hu : u.1 ∉ weightSimplex) :
    ∃ k, u.1 = Pi.single k 1 := by
  obtain ⟨k, hk⟩ : ∃ k, u.1 k = 1 := by
    by_contra h
    exact hu ⟨u.2, fun k hk => h ⟨k, hk⟩⟩
  exact ⟨k, eq_single_of_apply_eq_one hk⟩

/-- Weights with two nonzero entries are not a vertex. -/
theorem mem_weightSimplex_of_two {u : stdSimplex ℝ (Fin 4)}
    (hu : ∃ a b, a ≠ b ∧ u.1 a ≠ 0 ∧ u.1 b ≠ 0) : u.1 ∈ weightSimplex := by
  by_contra h
  obtain ⟨k, hk⟩ := exists_eq_single_of_not_mem h
  obtain ⟨a, b, hab, ha, hb⟩ := hu
  rw [hk] at ha hb
  have : ∀ l, (Pi.single k (1 : ℝ) : Fin 4 → ℝ) l ≠ 0 → l = k := fun l hl => by
    by_contra hne
    exact hl (Pi.single_eq_of_ne hne 1)
  exact hab ((this a ha).trans (this b hb).symm)

/-- A vertex is outside `weightSimplex`. -/
theorem single_notMem_weightSimplex (k : Fin 4) :
    (Pi.single k (1 : ℝ) : Fin 4 → ℝ) ∉ weightSimplex :=
  fun h => h.2 k (Pi.single_eq_same k 1)

section

variable {hΓ : S.IsOriented}

open Classical in
/-- The value of a cell at given weights: the point of the weights, and the given ideal point at
a vertex. -/
def cellHatValue (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (v : Fin 4 → Fin 2 → ℂ) (p : Fin 4 → S.Cusp) (u : stdSimplex ℝ (Fin 4)) :
    letI := cuspAction hΓ; B.Hat :=
  letI := cuspAction hΓ
  if h : u.1 ∈ weightSimplex then B.incl (cellPointUpper v u.1)
  else B.ideal (p (exists_eq_single_of_not_mem h).choose)

/-- The value at a vertex. -/
theorem cellHatValue_of_eq_single
    (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (v : Fin 4 → Fin 2 → ℂ) (p : Fin 4 → S.Cusp) {u : stdSimplex ℝ (Fin 4)} {k : Fin 4}
    (hu : u.1 = Pi.single k 1) :
    cellHatValue B v p u = (letI := cuspAction hΓ; B.ideal (p k)) := by
  have h : u.1 ∉ weightSimplex := hu ▸ single_notMem_weightSimplex k
  rw [cellHatValue, dif_neg h]
  congr
  by_contra hne
  have he := congrFun ((exists_eq_single_of_not_mem h).choose_spec.symm.trans hu) k
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at he
  exact zero_ne_one he

/-- The value off the vertices. -/
theorem cellHatValue_of_mem
    (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (v : Fin 4 → Fin 2 → ℂ) (p : Fin 4 → S.Cusp) {u : stdSimplex ℝ (Fin 4)}
    (hu : u.1 ∈ weightSimplex) :
    cellHatValue B v p u = (letI := cuspAction hΓ; B.incl (cellPointUpper v u.1)) :=
  dif_pos hu

/-- **A cell is continuous**, at a vertex because the pairing with its null form tends to zero. -/
theorem continuous_cellHatValue
    (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1)
    {v : Fin 4 → Fin 2 → ℂ}
    (hv : IsIndependent v) {p : Fin 4 → S.Cusp} (hp : ∀ k, (p k).1 = vectorPoint (v k)) :
    letI := cuspAction hΓ
    Continuous (cellHatValue B v p) := by
  let _ := cuspAction hΓ
  have hopen : IsOpen {u : stdSimplex ℝ (Fin 4) | u.1 ∈ weightSimplex} := by
    have : {u : stdSimplex ℝ (Fin 4) | u.1 ∈ weightSimplex} =
        ⋂ k, {u : stdSimplex ℝ (Fin 4) | u.1 k ≠ 1} := by
      ext u
      simp [weightSimplex]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_ne_fun
      ((continuous_apply k).comp continuous_subtype_val) continuous_const
  have hon : ContinuousOn (cellPointUpper v) weightSimplex :=
    Hyperbolic.UpperHalfSpace.toOther.symm.continuous.comp_continuousOn
      (continuousOn_cellPoint hv)
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u.1 ∈ weightSimplex
  · refine ContinuousAt.congr ?_ (Filter.eventually_of_mem (hopen.mem_nhds hu)
      fun u' hu' => (cellHatValue_of_mem B v p hu').symm)
    exact B.isOpenEmbedding_incl.continuous.continuousAt.comp
      ((hon.comp continuous_subtype_val.continuousOn fun _ h => h).continuousAt
        (hopen.mem_nhds hu))
  · obtain ⟨k, hk⟩ := exists_eq_single_of_not_mem hu
    rw [ContinuousAt, cellHatValue_of_eq_single B v p hk, tendsto_nhds]
    intro U hU hpU
    obtain ⟨A₀, hA₀, hA₀U⟩ : B.incl ⁻¹' U ∈ IsCuspCoordinates.deepNhd (p k).1 :=
      hB (p k) ▸ hU.2 (p k) hpU
    obtain ⟨A, hA, hheight⟩ := exists_vertex_frame (ne_zero_of_isIndependent hv k)
    obtain ⟨c, hc, hball⟩ := Hyperbolic.exists_horoball_eq_of_infty_eq
      (A := A₀) (B := A) (by rw [hA₀, hA, hp k])
    have hev : ∀ᶠ u' in 𝓝[weightSimplex] (Pi.single k (1 : ℝ)),
        B.incl (cellPointUpper v u') ∈ U := by
      filter_upwards [(tendsto_formPairing_cellPoint hv k).eventually_lt_const (inv_pos.2 hc)]
        with u' hsmall
      refine hA₀U (hball ▸ ⟨A⁻¹ • cellPointUpper v u', ?_, smul_inv_smul _ _⟩)
      have e := hheight (cellPointUpper v u')
      rw [toOther_cellPointUpper] at e
      show c < _
      have h2 : formPairing (cellPoint v u').toHermitian (nullForm (v k)) * c < 1 := by
        rwa [← lt_div_iff₀ hc, one_div]
      exact lt_of_mul_lt_mul_left (h2.trans_le e.ge)
        (formPairing_toHermitian_pos _ (ne_zero_of_isIndependent hv k)).le
    have hne : ∀ᶠ u' in 𝓝 u, u'.1 ∈ weightSimplex ∨ u'.1 = Pi.single k 1 := by
      have h0 : ∀ᶠ u' in 𝓝 u, 0 < u'.1 k :=
        ((continuous_apply k).comp continuous_subtype_val).continuousAt.eventually_const_lt
          (show (0 : ℝ) < u.1 k by rw [hk, Pi.single_eq_same]; exact one_pos)
      filter_upwards [h0] with u' hu'
      by_cases h' : u'.1 ∈ weightSimplex
      · exact Or.inl h'
      · obtain ⟨l, hl⟩ := exists_eq_single_of_not_mem h'
        rcases eq_or_ne l k with rfl | hlk
        · exact Or.inr hl
        · rw [hl, Pi.single_eq_of_ne hlk.symm] at hu'
          exact absurd hu' (lt_irrefl _)
    have hev' : ∀ᶠ u' in 𝓝 u, u'.1 ∈ weightSimplex → B.incl (cellPointUpper v u'.1) ∈ U := by
      have ht : Tendsto (fun u' : stdSimplex ℝ (Fin 4) => u'.1) (𝓝 u) (𝓝 (Pi.single k 1)) :=
        hk ▸ continuous_subtype_val.continuousAt
      exact ht.eventually (eventually_nhdsWithin_iff.1 hev)
    filter_upwards [hne, hev'] with u' h1 h2
    rcases h1 with h1 | h1
    · show cellHatValue B v p u' ∈ U
      rw [cellHatValue_of_mem B v p h1]
      exact h2 h1
    · show cellHatValue B v p u' ∈ U
      rw [cellHatValue_of_eq_single B v p h1]
      exact hpU

/-- The singular simplex of a tetrahedron in the completed space. -/
def cellHat (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1)
    {v : Fin 4 → Fin 2 → ℂ}
    (hv : IsIndependent v) {p : Fin 4 → S.Cusp} (hp : ∀ k, (p k).1 = vectorPoint (v k)) :
    letI := cuspAction hΓ
    C(stdSimplex ℝ (Fin 4), B.Hat) :=
  letI := cuspAction hΓ
  ⟨cellHatValue B v p, continuous_cellHatValue B hB hv hp⟩

/-- Off the vertices the coordinates of a cell are the map of the barycentric coordinates. -/
theorem completedCoords_cellHat
    (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1)
    {v : Fin 4 → Fin 2 → ℂ}
    (hv : IsIndependent v) {p : Fin 4 → S.Cusp} (hp : ∀ k, (p k).1 = vectorPoint (v k))
    {u : stdSimplex ℝ (Fin 4)} (hu : u.1 ∈ weightSimplex) :
    completedCoords (cellHat B hB hv hp u) = cellCoords v u.1 := by
  show completedCoords (cellHatValue B v p u) = _
  rw [cellHatValue_of_mem B v p hu, cellCoords_eq_coords (weightSimplex_subset_cellDomain hv hu),
    ← toOther_cellPointUpper]
  rfl

/-- **A cell is smooth off its vertices.** -/
theorem isSmoothOffVertices_cellHat
    (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1)
    {v : Fin 4 → Fin 2 → ℂ}
    (hv : IsIndependent v) {p : Fin 4 → S.Cusp} (hp : ∀ k, (p k).1 = vectorPoint (v k)) :
    IsSmoothOffVertices fun u => completedCoords (cellHat B hB hv hp u) :=
  ⟨cellDomain v, cellCoords v, isOpen_cellDomain v, contDiffOn_cellCoords v, fun _ hu =>
    ⟨weightSimplex_subset_cellDomain hv (mem_weightSimplex_of_two hu),
      completedCoords_cellHat B hB hv hp (mem_weightSimplex_of_two hu)⟩⟩

end

/-- Vectors with equal null forms have the same point at infinity. -/
theorem vectorPoint_eq_of_nullForm_eq {a b : Fin 2 → ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : nullForm a = nullForm b) : vectorPoint a = vectorPoint b := by
  refine (vectorPoint_eq_iff ha hb).2 ?_
  have h1 := formPairing_nullForm a b
  rw [h, formPairing_nullForm, vecDet_self] at h1
  simpa using h1.symm

/-- A pairing as an element of the group of a structure with the group of the pairings. -/
theorem moebius_pairing_mem {ι : Type*} {D : IdealGluing ι} (hgroup : otherGroup S.Γ = D.group)
    (i : ι) (a : Fin 4) : Hyperbolic.moebius (D.pairing i a) ∈ S.Γ := by
  have h : Hyperbolic.isometryGroupEquiv (Hyperbolic.moebius (D.pairing i a)) ∈ otherGroup S.Γ := by
    rw [Hyperbolic.isometryGroupEquiv_moebius, hgroup]
    exact Subgroup.subset_closure ⟨(i, a), rfl⟩
  exact (Subgroup.mem_map_iff_mem Hyperbolic.isometryGroupEquiv.injective).1 h

/-- The coordinates of a point of a face. -/
theorem map_succAbove_eq_insertNth (k : Fin 4) (u : stdSimplex ℝ (Fin 3)) :
    (stdSimplex.map k.succAbove u).1 = k.insertNth 0 u.1 := by
  classical
  funext j
  rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
  · rw [Fin.insertNth_apply_same]
    show stdSimplex.map j.succAbove u j = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun c hc =>
      absurd (Finset.mem_filter.1 hc).2 (Fin.succAbove_ne j c)
  · rw [Fin.insertNth_apply_succAbove]
    show stdSimplex.map k.succAbove u (k.succAbove l) = u l
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single_of_mem l (by simp) fun c hc hne =>
        (hne (Fin.succAbove_right_injective (Finset.mem_filter.1 hc).2)).elim]

/-- **Glued faces of the cells differ by an element of the group.** -/
theorem exists_smul_cellHat_face {hΓ : S.IsOriented} {ι : Type*} {D : IdealGluing ι}
    (hD : D.IsMatched) {ord : ι → Equiv.Perm (Fin 4)} (hord : IsVertexOrder D ord)
    (hgroup : otherGroup S.Γ = D.group)
    (B : letI := cuspAction hΓ; BallSystem S.Γ Hyperbolic.UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1)
    {p : ι → Fin 4 → S.Cusp} (hp : ∀ i k, (p i k).1 = vectorPoint (orderedVertices D ord i k))
    (f : ι × Fin 4) :
    letI := cuspAction hΓ
    ∃ γ : S.Γ, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) =
        Hyperbolic.moebius (D.pairing f.1 (ord f.1 f.2)) ∧
      (∀ l, γ • p f.1 (f.2.succAbove l) =
        p (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove l)) ∧
      γ • (cellHat B hB (isIndependent_orderedVertices hD ord f.1) (hp f.1)).comp
          (SingularSubdivision.face 2 f.2) =
        (cellHat B hB (isIndependent_orderedVertices hD ord (orderedPair D ord f).1)
          (hp (orderedPair D ord f).1)).comp
          (SingularSubdivision.face 2 (orderedPair D ord f).2) := by
  let _ := cuspAction hΓ
  set g := D.pairing f.1 (ord f.1 f.2)
  let γ : S.Γ := ⟨Hyperbolic.moebius g, moebius_pairing_mem hgroup _ _⟩
  have hcusp : ∀ l, γ • p f.1 (f.2.succAbove l) =
      p (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove l) := fun l => by
    refine Subtype.ext ?_
    show moebiusAtInfinity ((Hyperbolic.CompleteStructure.lift hΓ).toFun γ) _ = _
    set w := orderedVertices D ord f.1 (f.2.succAbove l)
    have hw : w ≠ 0 := ne_zero_of_isIndependent (isIndependent_orderedVertices hD ord f.1) _
    have hw2 := pair_ne_zero hw
    have hgw : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ≠ 0 := fun he => hw (by
      have h1 := congrArg ((g : Matrix (Fin 2) (Fin 2) ℂ).adjugate *ᵥ ·) he
      simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, g.det_coe,
        one_smul, Matrix.one_mulVec] at h1
      exact h1)
    rw [Hyperbolic.SiteCells.moebiusAtInfinity_eq_of_moebius_eq
      (Hyperbolic.CompleteStructure.moebius_lift hΓ γ), hp, hp]
    refine Eq.trans ?_ (vectorPoint_eq_of_nullForm_eq hgw
      (ne_zero_of_isIndependent (isIndependent_orderedVertices hD ord _) _)
      (hord.nullForm_pairing_succAbove hD f l))
    show moebiusAtInfinity g (vectorPoint w) = vectorPoint _
    rw [vectorPoint, ← SignedVec.point_mk _ hw2, Hyperbolic.moebiusAtInfinity_point, smul_mk,
      SignedVec.point_mk, vectorPoint]
    congr 1
    simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨γ, rfl, hcusp, ContinuousMap.ext fun u => ?_⟩
  show γ • cellHatValue B (orderedVertices D ord f.1) (p f.1) (stdSimplex.map f.2.succAbove u) =
    cellHatValue B (orderedVertices D ord (orderedPair D ord f).1) (p (orderedPair D ord f).1)
      (stdSimplex.map (orderedPair D ord f).2.succAbove u)
  set k := f.2
  set k' := (orderedPair D ord f).2
  have e := map_succAbove_eq_insertNth k u
  have e' := map_succAbove_eq_insertNth k' u
  have hsum : ∀ m : Fin 4, m.insertNth 0 u.1 ∈ stdSimplex ℝ (Fin 4) := fun m =>
    map_succAbove_eq_insertNth m u ▸ (stdSimplex.map m.succAbove u).2
  by_cases hone : ∃ l, u.1 l = 1
  · obtain ⟨l, hl⟩ := hone
    have hu : u = stdSimplex.vertex l := Subtype.ext (eq_single_of_apply_eq_one hl)
    rw [hu, stdSimplex.map_vertex, stdSimplex.map_vertex,
      cellHatValue_of_eq_single B _ _ (k := k.succAbove l) rfl,
      cellHatValue_of_eq_single B _ _ (k := k'.succAbove l) rfl]
    exact congrArg B.ideal (hcusp l)
  · have hmem : ∀ m : Fin 4, m.insertNth 0 u.1 ∈ weightSimplex := fun m =>
      ⟨hsum m, fun j hj => hone (by
        rcases Fin.eq_self_or_eq_succAbove m j with rfl | ⟨l, rfl⟩
        · rw [Fin.insertNth_apply_same] at hj
          exact absurd hj zero_ne_one
        · exact ⟨l, by simpa using hj⟩)⟩
    rw [cellHatValue_of_mem B _ _ (e ▸ hmem k), cellHatValue_of_mem B _ _ (e' ▸ hmem k'), e, e']
    refine congrArg B.incl ?_
    refine Hyperbolic.UpperHalfSpace.toOther.injective ?_
    show Hyperbolic.UpperHalfSpace.toOther
      (g • cellPointUpper (orderedVertices D ord f.1) (k.insertNth 0 u.1)) = _
    rw [Hyperbolic.UpperHalfSpace.toOther_smul, toOther_cellPointUpper, toOther_cellPointUpper]
    exact hord.smul_cellPoint_face hD f u.1 (hmem k)

end VolumeConjecture.Expansion

end
