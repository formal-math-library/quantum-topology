import Canon.Skein.Surface.IdealTriangulation
import Canon.Models.InvarianceOfDomain.Final

noncomputable section

namespace IdealTriangulationTwoSides

open Set unitInterval
open CombinatorialTriangulation (triangleEdge)

/-- The exactly-two-sides claim: for every ideal triangulation `T : Δ.IdealRealization F` of a
finite type surface `F = FiniteTypeSurface g V`, every edge of `Δ` is carried by exactly two
sides. Posed, not proved here.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
def TwoSidesClaim : Prop :=
  ∀ (g : ℕ) (V : Finset (ClosedSurface g)) (Δ : CombinatorialTriangulation),
    Δ.IdealRealization (FiniteTypeSurface g V) →
      ∀ e : Δ.Edge, Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2

/-- A point in the open part of a side lies on that side alone.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem triangleEdge_index_eq {i j : Fin 3} {t s : I} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (h : triangleEdge i t = triangleEdge j s) : i = j := by
  have h0 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 i) h
  have h1 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 (i + 1)) h
  simp only [triangleEdge, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at h0 h1
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, reduceIte, mul_one,
      mul_zero, add_zero, zero_add] at h0 h1 ⊢ <;> linarith

/-- A point in the open part of the side `i` of the face `f`, where `f`'s side `i` is the only
side carrying its edge, is glued to no other point: `T x = T y` only for `y = x`.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem apply_eq_iff_eq_of_card_side_eq_one {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (T : Δ.IdealRealization X) {f : Δ.Face} {i : Fin 3}
    (h1 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} = 1) {t : I}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (hx : x.1 = f) (hx2 : x.2.1 = triangleEdge i t) :
    T.toFun x = T.toFun y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => congrArg T.toFun h⟩
  have hsub : Subsingleton {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} :=
    (Nat.card_eq_one_iff_unique.1 h1).1
  have hstep : ∀ a b, (∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ a.1 = f ∧
      a.2.1 = triangleEdge i t ∧ b.1 = g ∧ b.2.1 = triangleEdge j (σ t)) →
      a ≠ x ∧ b ≠ x := by
    rintro a b ⟨f', g', i', j', t', hne, hs, ha1, ha2, hb1, hb2⟩
    constructor
    · rintro rfl
      have hi : i = i' := triangleEdge_index_eq ht0 ht1 (hx2.symm.trans ha2)
      subst hi
      have hf : f' = f := ha1.symm.trans hx
      subst hf
      have := congrArg Subtype.val
        (hsub.elim ⟨(f', i), rfl⟩ ⟨(g', j'), hs.symm⟩)
      exact hne this
    · rintro rfl
      have hj : i = j' := triangleEdge_index_eq ht0 ht1 (hx2.symm.trans hb2)
      subst hj
      have hg : g' = f := hb1.symm.trans hx
      subst hg
      have := congrArg Subtype.val
        (hsub.elim ⟨(f', i'), hs⟩ ⟨(g', i), rfl⟩)
      exact hne this
  have key : ∀ a b, Relation.EqvGen (fun x y => ∃ f g i j t, (f, i) ≠ (g, j) ∧
      Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧ y.1 = g ∧
        y.2.1 = triangleEdge j (σ t)) a b → (a = x ↔ b = x) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨ha, hb⟩ := hstep a b hr
      exact ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact ((key x y ((T.apply_eq_iff x y).1 h)).1 rfl).symm

/-- A point of the simplex with positive coordinates `i` and `i + 1` lies on no side but `i`.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem triangleEdge_index_eq_of_pos {i j : Fin 3} {s : I} {x : stdSimplex ℝ (Fin 3)}
    (hi : 0 < x.1 i) (hi1 : 0 < x.1 (i + 1)) (h : x = triangleEdge j s) : j = i := by
  have h0 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 i) h
  have h1 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 (i + 1)) h
  simp only [triangleEdge, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at h0 h1
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, reduceIte, mul_one,
      mul_zero, add_zero, zero_add] at h0 h1 hi hi1 ⊢ <;> linarith

/-- The open star of a side carried alone: the points of the face `f` with positive coordinates
`i` and `i + 1`, that is the open face with the open side `i` added.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem isOpen_sideStar {Δ : CombinatorialTriangulation} (f : Δ.Face) (i : Fin 3) :
    IsOpen {y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} |
      y.1 = f ∧ 0 < y.2.1.1 i ∧ 0 < y.2.1.1 (i + 1)} := by
  rw [isOpen_sigma_iff]
  intro k
  by_cases hk : k = f
  · subst hk
    have hc : ∀ m : Fin 3, Continuous
        (fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => x.1.1 m) := fun m =>
      (continuous_apply m).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hs : (Sigma.mk k ⁻¹' {y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} |
        y.1 = k ∧ 0 < y.2.1.1 i ∧ 0 < y.2.1.1 (i + 1)}) =
        {x | 0 < x.1.1 i} ∩ {x | 0 < x.1.1 (i + 1)} := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨rfl, h.1, h.2⟩⟩
    rw [hs]
    exact (isOpen_lt continuous_const (hc i)).inter (isOpen_lt continuous_const (hc (i + 1)))
  · have hs : (Sigma.mk k ⁻¹' {y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} |
        y.1 = f ∧ 0 < y.2.1.1 i ∧ 0 < y.2.1.1 (i + 1)}) = ∅ := by
      ext x
      exact ⟨fun h => (hk h.1).elim, fun h => h.elim⟩
    rw [hs]
    exact isOpen_empty

/-- A point of the open star of a side carried alone is glued to no other point.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem eq_of_apply_eq_of_mem_sideStar {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (T : Δ.IdealRealization X) {f : Δ.Face} {i : Fin 3}
    (h1 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} = 1)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (hx : x.1 = f ∧ 0 < x.2.1.1 i ∧ 0 < x.2.1.1 (i + 1)) (h : T.toFun x = T.toFun y) :
    x = y := by
  have hsub : Subsingleton {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} :=
    (Nat.card_eq_one_iff_unique.1 h1).1
  have hstep : ∀ a b, (∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ a.1 = f ∧
      a.2.1 = triangleEdge i t ∧ b.1 = g ∧ b.2.1 = triangleEdge j (σ t)) →
      a ≠ x ∧ b ≠ x := by
    rintro a b ⟨f', g', i', j', t', hne, hs, ha1, ha2, hb1, hb2⟩
    constructor
    · rintro rfl
      have hi : i' = i := triangleEdge_index_eq_of_pos hx.2.1 hx.2.2 ha2
      subst hi
      have hf : f' = f := ha1.symm.trans hx.1
      subst hf
      exact hne (congrArg Subtype.val (hsub.elim ⟨(f', i'), rfl⟩ ⟨(g', j'), hs.symm⟩))
    · rintro rfl
      have hj : j' = i := triangleEdge_index_eq_of_pos hx.2.1 hx.2.2 hb2
      subst hj
      have hg : g' = f := hb1.symm.trans hx.1
      subst hg
      exact hne (congrArg Subtype.val (hsub.elim ⟨(f', i'), hs⟩ ⟨(g', j'), rfl⟩))
  have key : ∀ a b, Relation.EqvGen (fun x y => ∃ f g i j t, (f, i) ≠ (g, j) ∧
      Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧ y.1 = g ∧
        y.2.1 = triangleEdge j (σ t)) a b → (a = x ↔ b = x) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨ha, hb⟩ := hstep a b hr
      exact ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact ((key x y ((T.apply_eq_iff x y).1 h)).1 rfl).symm

/-- The gluing map of `T`, restricted to the open star of a side `(f, i)` that alone carries its
edge, is an open embedding into `X`: the image of the side has a half-disc neighbourhood.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem isOpenEmbedding_sideStar {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (T : Δ.IdealRealization X) {f : Δ.Face} {i : Fin 3}
    (h1 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} = 1) :
    Topology.IsOpenEmbedding (Set.domRestrict
      {y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} |
        y.1 = f ∧ 0 < y.2.1.1 i ∧ 0 < y.2.1.1 (i + 1)} T.toFun) := by
  have hS := isOpen_sideStar f i
  refine .of_continuous_injective_isOpenMap (T.toFun.continuous.comp continuous_subtype_val)
    (fun a b h => Subtype.ext (eq_of_apply_eq_of_mem_sideStar T h1 a.1 b.1 a.2 h)) ?_
  intro W hW
  have hW' : IsOpen (Subtype.val '' W) := hS.isOpenMap_subtype_val W hW
  have himg : Set.domRestrict _ T.toFun '' W = T.toFun '' (Subtype.val '' W) := by
    rw [Set.image_image]
    rfl
  rw [himg, ← T.isQuotientMap.isOpen_preimage]
  convert hW' using 1
  ext y
  refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
  obtain ⟨w', hw', rfl⟩ := hw
  rw [← eq_of_apply_eq_of_mem_sideStar T h1 w'.1 y w'.2 hwy]
  exact ⟨w', hw', rfl⟩

/-- Every index of `Fin 3` is `i`, `i + 1` or `i + 2`.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem fin_three_eq_or_add (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by
  revert i k; decide

/-- The three coordinates, read from any of them.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem sum_fin_three_eq (i : Fin 3) (x : Fin 3 → ℝ) :
    ∑ k, x k = x i + x (i + 1) + x (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Fin.zero_eta] <;> ring

/-- A side carried alone meets no chart onto an open set of `ℂ`: if the image of a point of the
open side `i` of `f` lies in the source of an open partial homeomorphism `χ : X → ℂ`, and no other
side carries the edge of `(f, i)`, then `False`. The image of the side has half-disc
neighbourhoods (`isOpenEmbedding_sideStar`); invariance of domain (Hatcher, Theorem 2B.3) forbids
a half-disc open in the plane.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem false_of_mem_chart_source {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (T : Δ.IdealRealization X) {f : Δ.Face} {i : Fin 3}
    (h1 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} = 1)
    (χ : OpenPartialHomeomorph X ℂ)
    (p : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (hp : p.1 = f ∧ 0 < p.2.1.1 i ∧ 0 < p.2.1.1 (i + 1)) (hp2 : p.2.1.1 (i + 2) = 0)
    (hχ : T.toFun p ∈ χ.source) : False := by
  let S := {y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} |
    y.1 = f ∧ 0 < y.2.1.1 i ∧ 0 < y.2.1.1 (i + 1)}
  let q : S := ⟨p, hp⟩
  have : Nonempty S := ⟨q⟩
  have hemb : Topology.IsOpenEmbedding (S.domRestrict T.toFun) := isOpenEmbedding_sideStar T h1
  let e := hemb.toOpenPartialHomeomorph (S.domRestrict T.toFun)
  let ρ := χ.symm.trans e.symm
  let L0 : (Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) → ℂ := fun y =>
    (y.2.1.1 (i + 1) : ℂ) + (y.2.1.1 (i + 2) : ℂ) * Complex.I
  have hL0 : Continuous L0 := by
    refine continuous_sigma_iff.2 fun k => ?_
    have hc : ∀ m : Fin 3, Continuous
        (fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => x.1.1 m) := fun m =>
      (continuous_apply m).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (Complex.continuous_ofReal.comp (hc (i + 1))).add
      ((Complex.continuous_ofReal.comp (hc (i + 2))).mul continuous_const)
  let L : S → ℂ := fun y => L0 y.1
  have hL : Continuous L := hL0.comp continuous_subtype_val
  have hLinj : Function.Injective L := by
    rintro ⟨⟨fy, xy⟩, hy⟩ ⟨⟨fz, xz⟩, hz⟩ h
    have hfy : fy = f := hy.1
    have hfz : fz = f := hz.1
    subst hfy hfz
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [L, L0, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre him
    have hsy := sum_fin_three_eq i xy.1.1
    have hsz := sum_fin_three_eq i xz.1.1
    rw [xy.1.2.2] at hsy
    rw [xz.1.2.2] at hsz
    have h0 : xy.1.1 i = xz.1.1 i := by linarith
    have hx : xy = xz := by
      apply Subtype.ext
      apply Subtype.ext
      funext k
      rcases fin_three_eq_or_add i k with rfl | rfl | rfl
      · exact h0
      · exact hre
      · exact him
    subst hx
    rfl
  have hopen : IsOpen ((L ∘ ρ) '' ρ.source) :=
    InvarianceOfDomain.isOpen_image_of_injOn (E := ℂ) (F := ℂ) rfl ρ.open_source
      (hL.comp_continuousOn ρ.continuousOn) (fun a ha b hb hab => ρ.injOn ha hb (hLinj hab))
  have hq : q ∈ ρ.target := by
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
    refine ⟨Set.mem_univ _, ?_⟩
    show e q ∈ χ.source
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact hχ
  have hmem : L q ∈ (L ∘ ρ) '' ρ.source := by
    rw [Set.image_comp, ρ.image_source_eq_target]
    exact ⟨q, hq, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (L q) hmem
  have hin : L q - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (L q) ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨c, -, hc⟩ := hball hin
  have him := congrArg Complex.im hc
  simp only [Function.comp_apply, L, L0, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, Complex.sub_im,
    q] at him
  rw [hp2] at him
  have hnn : 0 ≤ (ρ c).1.2.1.1 (i + 2) := (ρ c).1.2.1.2.1 (i + 2)
  linarith

/-- The coordinates of the point `t` of the side `i`: `1 - t` at `i`, `t` at `i + 1`, `0` at
`i + 2`.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem triangleEdge_coords (i : Fin 3) (t : I) :
    (triangleEdge i t).1 i = 1 - t ∧ (triangleEdge i t).1 (i + 1) = t ∧
      (triangleEdge i t).1 (i + 2) = 0 := by
  simp only [triangleEdge, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, reduceIte, mul_one,
      mul_zero, add_zero, zero_add, and_self]

/-- The point `t` (`0 < t < 1`) of the open side `i` of the face `f`, with its positive
coordinates at `i`, `i + 1` and its zero at `i + 2`.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem exists_sidePoint {Δ : CombinatorialTriangulation} (f : Δ.Face) (i : Fin 3) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ∃ p : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
      (p.1 = f ∧ 0 < p.2.1.1 i ∧ 0 < p.2.1.1 (i + 1)) ∧ p.2.1.1 (i + 2) = 0 ∧
        p.2.1.1 (i + 1) = t := by
  obtain ⟨hc0, hc1, hc2⟩ := triangleEdge_coords i t
  have hne : ∀ j, (triangleEdge i t).1 j ≠ 1 := by
    intro j
    rcases fin_three_eq_or_add i j with rfl | rfl | rfl
    · rw [hc0]; linarith
    · rw [hc1]; linarith
    · rw [hc2]; norm_num
  refine ⟨⟨f, ⟨triangleEdge i t, hne⟩⟩, ⟨rfl, ?_, ?_⟩, hc2, hc1⟩
  · show 0 < (triangleEdge i t).1 i
    rw [hc0]; linarith
  · show 0 < (triangleEdge i t).1 (i + 1)
    rw [hc1]; exact ht0

/-- On a space every point of which but at most one lies in the source of a chart onto an open
set of `ℂ`, every edge of an ideal triangulation `T` is carried by exactly two sides.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem card_side_eq_two_of_chart_off {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (T : Δ.IdealRealization X) (K : Set X) (hK : K.Subsingleton)
    (hX : ∀ z : X, z ∉ K → ∃ χ : OpenPartialHomeomorph X ℂ, z ∈ χ.source) (e : Δ.Edge) :
    Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 := by
  have hc := Δ.card_side e
  rw [List.mem_cons, List.mem_singleton] at hc
  rcases hc with h1 | h2
  · exfalso
    obtain ⟨-, ⟨⟨⟨f, i⟩, hfi⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    subst hfi
    obtain ⟨p, hp, hp2, hpt⟩ := exists_sidePoint f i ⟨1 / 2, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)
    obtain ⟨p', hp', hp2', hpt'⟩ := exists_sidePoint f i ⟨1 / 4, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)
    have hne : T.toFun p ≠ T.toFun p' := by
      intro h
      have := eq_of_apply_eq_of_mem_sideStar T h1 p p' hp h
      subst this
      have h12 : (1 / 2 : ℝ) = 1 / 4 := hpt.symm.trans hpt'
      norm_num at h12
    by_cases hpK : T.toFun p ∈ K
    · have hp'K : T.toFun p' ∉ K := fun h => hne (hK hpK h)
      obtain ⟨χ, hχ⟩ := hX _ hp'K
      exact false_of_mem_chart_source T h1 χ p' hp' hp2' hχ
    · obtain ⟨χ, hχ⟩ := hX _ hpK
      exact false_of_mem_chart_source T h1 χ p hp hp2 hχ
  · exact h2

/-- On a space every point of which lies in the source of a chart onto an open set of `ℂ` (a
topological surface without boundary), every edge of an ideal triangulation `T` is carried by
exactly two sides.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem card_side_eq_two_of_forall_chart {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (T : Δ.IdealRealization X)
    (hX : ∀ z : X, ∃ χ : OpenPartialHomeomorph X ℂ, z ∈ χ.source) (e : Δ.Edge) :
    Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 :=
  card_side_eq_two_of_chart_off T ∅ Set.subsingleton_empty (fun z _ => hX z) e

/-- Two points of the closed disc with one class in `ClosedSurface g`, the second inside the open
disc, are equal: interior points are glued to nothing.
See more: fkl-dimension-trace, §3.1, prose.
Catalogue: qt-def-surface-of-finite-type. -/
theorem val_eq_of_mk_eq {g : ℕ} (w' : Metric.closedBall (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1)
    (h : (Quotient.mk _ w' : ClosedSurface g) =
      Quotient.mk _ ⟨w.1, Metric.ball_subset_closedBall w.2⟩) : (w' : ℂ) = w := by
  have h' := Quotient.exact h
  change Canon.Skein.polygonCode g _ = Canon.Skein.polygonCode g _ at h'
  unfold Canon.Skein.polygonCode Canon.Skein.polygonEdgeCode at h'
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
  by_cases hw' : ‖(w' : ℂ)‖ < 1
  · simp only [hw, hw', ↓reduceIte, Sum.inl.injEq] at h'
    exact h'
  · simp only [hw, hw', ↓reduceIte] at h'
    split_ifs at h'

/-- The open unit disc embeds openly in `ClosedSurface g` by the quotient map.
See more: fkl-dimension-trace, §3.1, prose.
Catalogue: qt-def-surface-of-finite-type. -/
theorem isOpenEmbedding_ballMk (g : ℕ) :
    Topology.IsOpenEmbedding (fun w : Metric.ball (0 : ℂ) 1 =>
      (Quotient.mk _ ⟨w.1, Metric.ball_subset_closedBall w.2⟩ : ClosedSurface g)) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun a b h => Subtype.ext (val_eq_of_mk_eq _ b h)) ?_
  intro O hO
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have hO' : IsOpen (Subtype.val '' O : Set ℂ) := Metric.isOpen_ball.isOpenMap_subtype_val O hO
  convert continuous_subtype_val.isOpen_preimage _ hO' using 1
  ext y
  constructor
  · rintro ⟨o, ho, hoy⟩
    exact ⟨o, ho, (val_eq_of_mk_eq y o hoy.symm).symm⟩
  · rintro ⟨o, ho, hoy⟩
    refine ⟨o, ho, ?_⟩
    show Quotient.mk _ _ = Quotient.mk _ y
    congr 1
    exact Subtype.ext hoy

/-- A point of `FiniteTypeSurface g V` that is the class of a point of the open disc lies in the
source of a chart onto an open set of `ℂ`.
See more: fkl-dimension-trace, §3.1, prose.
Catalogue: qt-def-surface-of-finite-type. -/
theorem exists_chart_of_ball {g : ℕ} {V : Finset (ClosedSurface g)} (z : FiniteTypeSurface g V)
    (w : Metric.ball (0 : ℂ) 1)
    (hz : z.1 = Quotient.mk _ ⟨w.1, Metric.ball_subset_closedBall w.2⟩) :
    ∃ χ : OpenPartialHomeomorph (FiniteTypeSurface g V) ℂ, z ∈ χ.source := by
  have hj := isOpenEmbedding_ballMk g
  let W : Set (Metric.ball (0 : ℂ) 1) :=
    {w | (Quotient.mk _ ⟨w.1, Metric.ball_subset_closedBall w.2⟩ : ClosedSurface g) ∉ V}
  have hW : IsOpen W :=
    ((V.finite_toSet.preimage hj.injective.injOn).isClosed).isOpen_compl
  let φ : W → FiniteTypeSurface g V := fun w =>
    ⟨Quotient.mk _ ⟨w.1.1, Metric.ball_subset_closedBall w.1.2⟩, w.2⟩
  have hφ : Topology.IsOpenEmbedding φ := by
    refine .of_continuous_injective_isOpenMap
      (Continuous.subtype_mk (hj.continuous.comp continuous_subtype_val) _)
      (fun a b h => Subtype.ext (hj.injective (congrArg Subtype.val h))) ?_
    intro O hO
    have hO' := hj.isOpenMap _ (hW.isOpenMap_subtype_val O hO)
    convert continuous_subtype_val.isOpen_preimage _ hO' using 1
    ext x
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨o.1, ⟨o, ho, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨o, ho, rfl⟩, hx⟩
      exact ⟨o, ho, Subtype.ext hx⟩
  let w0 : W := ⟨w, by
    show (Quotient.mk _ ⟨w.1, Metric.ball_subset_closedBall w.2⟩ : ClosedSurface g) ∉ V
    rw [← hz]
    exact z.2⟩
  have : Nonempty W := ⟨w0⟩
  have hWe : Topology.IsOpenEmbedding (fun w : W => (w.1.1 : ℂ)) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp hW.isOpenEmbedding_subtypeVal
  refine ⟨(hφ.toOpenPartialHomeomorph φ).symm.trans
    (hWe.toOpenPartialHomeomorph (fun w : W => (w.1.1 : ℂ))), ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact ⟨⟨w0, Subtype.ext hz.symm⟩, Set.mem_univ _⟩

/-- In genus `0` every point of the boundary circle has the class of `1`.
See more: fkl-dimension-trace, §3.1, prose.
Catalogue: qt-def-surface-of-finite-type. -/
theorem genusZero_mk_eq_one (w : Metric.closedBall (0 : ℂ) 1) (hw : ¬ ‖(w : ℂ)‖ < 1) :
    (Quotient.mk _ w : ClosedSurface 0) =
      Quotient.mk _ ⟨1, by rw [mem_closedBall_zero_iff, norm_one]⟩ := by
  apply Quotient.sound
  change Canon.Skein.polygonCode 0 _ = Canon.Skein.polygonCode 0 _
  unfold Canon.Skein.polygonCode Canon.Skein.polygonEdgeCode
  simp only [hw, norm_one, lt_self_iff_false, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul,
    Int.fract_zero]

/-- **Two sides at every edge, genus `0`.** For every ideal triangulation
`T : Δ.IdealRealization (FiniteTypeSurface 0 V)` of a punctured sphere, every edge of `Δ` is
carried by exactly two sides.
See more: fkl-unicity, §3.4, unnumbered (p. 16, prose).
Catalogue: qt-def-triangulable-surface-2. -/
theorem card_side_eq_two_genusZero (V : Finset (ClosedSurface 0))
    {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization (FiniteTypeSurface 0 V))
    (e : Δ.Edge) : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 := by
  refine card_side_eq_two_of_chart_off T
    {z | z.1 = Quotient.mk _ ⟨1, by rw [mem_closedBall_zero_iff, norm_one]⟩}
    (fun a ha b hb => Subtype.ext (ha.trans hb.symm)) (fun z hz => ?_) e
  obtain ⟨w, hw⟩ := Quotient.exists_rep z.1
  by_cases hw1 : ‖(w : ℂ)‖ < 1
  · exact exists_chart_of_ball z ⟨w.1, mem_ball_zero_iff.2 hw1⟩ hw.symm
  · exact (hz (hw.symm.trans (genusZero_mk_eq_one w hw1))).elim

end IdealTriangulationTwoSides
