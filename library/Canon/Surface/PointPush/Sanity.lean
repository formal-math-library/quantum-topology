/-
Tests for point pushes.
-/
import Canon.Surface.PointPush
import Canon.Lemmas.Surface.PointPush.Basic
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.PointPush.Unique
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PointPush.Torus
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Lemmas.Surface.PointPush.ClosedSurface
import Canon.Surface.PointPush.Witnesses.PuncturedDisc
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Tests for `Surface.Mod.IsPointPush`

The general tests are stated for a manifold `S`, possibly with boundary, with an orientation
`o` and a point `x₀`; where it is needed `S` is finite-dimensional and Hausdorff and `x₀` is an
interior point.

* Every class of the fundamental group at an interior point has a point push
  (`exists_isPointPush`): the marked point can be dragged around any loop by an isotopy fixing
  the boundary.  The point push of a class is unique (`isPointPush_unique`).
* A point of the boundary cannot be pushed: there only the trivial class has a point push, the
  identity class (`isPointPush_iff_of_mem_boundary`).
* The constant isotopy pushes along the trivial class to the identity class
  (`isPointPush_one_one`), nothing else does (`eq_one_of_isPointPush_one`), point pushes
  multiply, in the order of the product of the fundamental group (`isPointPush_mul`), and the
  inverse of a point push along a class is a point push along the inverse class, the class of
  the reversed loop (`isPointPush_inv`).
* A mapping class is a point push exactly when its diffeomorphisms become isotopic to the
  identity once the marked point is allowed to move (`exists_isPointPush_mk_iff`): the point
  pushes form the kernel of the map forgetting the marked point, as in the Birman exact
  sequence.
* A point push along `γ` acts on the fundamental group as the conjugation `a ↦ γ * a * γ⁻¹`
  (`mapOfEq_eq_conj_of_isPointPush`), so a class with a trivial point push is central
  (`mem_center_of_isPointPush_one`), and a mapping class is a point push along at most one class
  when the centre is trivial (`eq_of_isPointPush_of_center_eq_bot`).
* On the plane without two points, a sphere with three punctures, a mapping class is a point
  push along at most one class (`eq_of_isPointPush_pants`), the push around one puncture is not
  the identity class (`isPointPush_pantsLoopZero_ne_one`) and the pushes around the two
  punctures do not commute (`not_commute_of_isPointPush_pantsLoop`).
* On the closed surface of genus `g ≥ 2` the push around the first hole is not the identity
  class (`isPointPush_standardLoopZero_ne_one`) and the pushes around the first two holes do not
  commute (`not_commute_of_isPointPush_standardLoop`).
* On the torus the class of the cat map, which fixes the point `(1, 1)`, is not a point push
  (`not_isPointPush_catMatrix`), and every point push is the identity class
  (`eq_one_of_isPointPush_torus`).
* On the closed disc, a surface with boundary, the identity class is the only point push at a
  point of the open disc, along the only class of the fundamental group
  (`isPointPush_closedDisc_iff`), and a point of the boundary circle has the same point pushes
  (`isPointPush_closedDisc_boundary_iff`).
* On the closed disc without two interior points, a surface with a boundary circle and two
  punctures, the centre can be dragged once around a puncture, and the resulting point push is
  not the identity class (`exists_isPointPush_discLoopZero_ne_one`,
  `isPointPush_discLoopZero_ne_one`); the pushes around the two punctures do not commute
  (`not_commute_of_isPointPush_discLoop`).
-/

namespace Surface.PointPushSanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S)

/-- Every class of the fundamental group at an interior point has a point push: on a Hausdorff
manifold, with or without boundary, a loop at an interior point can be moved off the boundary,
and the marked point can then be dragged around it by an isotopy of the manifold that fixes
the boundary. -/
theorem exists_isPointPush (hx₀ : I.IsInteriorPoint x₀) (γ : FundamentalGroup S x₀) :
    ∃ φ : Mod o {x₀}, Mod.IsPointPush o x₀ γ φ := by
  obtain ⟨q, rfl⟩ := FundamentalGroup.exists_fromPath_mk γ
  obtain ⟨q', hq'q, hq'⟩ := Manifold.exists_path_homotopic_isInteriorPoint hx₀ q
  obtain ⟨F, p, hF, hFs, hF0, hp, hpq⟩ := exists_isotopy_tracking o q' hq'
  have hx : F 1 x₀ = x₀ := by
    have h := hp 1
    rw [p.target] at h
    simpa using h.symm
  have h1 : F 1 ∈ diffeoGroup o {x₀} := mem_diffeoGroup_singleton_iff.2 ⟨hF 1, hx⟩
  exact ⟨QuotientGroup.mk ⟨F 1, h1⟩, F, hF, hFs, hF0, h1, p, hp, rfl,
    FundamentalGroup.fromPath_mk_eq_iff.2 (hpq.trans hq'q)⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The constant isotopy pushes along the trivial class to the identity class. -/
theorem isPointPush_one_one : Mod.IsPointPush o x₀ 1 1 :=
  ⟨fun _ => 1, fun _ => one_mem _, contMDiff_snd, rfl, one_mem _, Path.refl x₀, fun _ => rfl,
    rfl, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Point pushes multiply: dragging the marked point around a loop of class `γ` and then around
a loop of class `γ'` is a point push along `γ' * γ`, the class of the concatenated loop, and its
mapping class is the product of the two mapping classes, the first one applied first. -/
theorem isPointPush_mul {γ γ' : FundamentalGroup S x₀} {φ φ' : Mod o {x₀}}
    (h : Mod.IsPointPush o x₀ γ φ) (h' : Mod.IsPointPush o x₀ γ' φ') :
    Mod.IsPointPush o x₀ (γ' * γ) (φ' * φ) := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩ := h
  obtain ⟨L, hL, hLs, hL0, l1, q', hq', rfl, rfl⟩ := h'
  obtain ⟨K, r, hK, hKs, hK0, hK1, hr, hrh⟩ :=
    exists_isotopy_trans o hF hFs hF0 hL hLs hL0 hq hq'
  have k1 : K 1 ∈ diffeoGroup o {x₀} := by
    rw [hK1]
    exact mul_mem l1 h1
  refine ⟨K, hK, hKs, hK0, k1, r, hr, ?_, ?_⟩
  · have e : (⟨K 1, k1⟩ : diffeoGroup o {x₀}) = ⟨L 1, l1⟩ * ⟨F 1, h1⟩ := Subtype.ext hK1
    rw [e]
    rfl
  · rw [← FundamentalGroup.fromPath_mk_trans]
    exact FundamentalGroup.fromPath_mk_eq_iff.2 hrh

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The inverse of a point push along `γ` is a point push along `γ⁻¹`, the class of the reversed
loop: it is reached from the identity by the isotopy `t ↦ F (1 - t) ∘ (F 1)⁻¹`, along which the
marked point runs backwards through the loop. -/
theorem isPointPush_inv {γ : FundamentalGroup S x₀} {φ : Mod o {x₀}}
    (h : Mod.IsPointPush o x₀ γ φ) : Mod.IsPointPush o x₀ γ⁻¹ φ⁻¹ := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩ := h
  have hx : (F 1)⁻¹ x₀ = x₀ := apply_eq_of_mem_diffeoGroup_singleton (inv_mem h1)
  have e1 : F (1 - 1) * (F 1)⁻¹ = (F 1)⁻¹ := by
    rw [sub_self, hF0, one_mul]
  have k1 : F (1 - 1) * (F 1)⁻¹ ∈ diffeoGroup o {x₀} := by
    rw [e1]
    exact inv_mem h1
  refine ⟨fun t => F (1 - t) * (F 1)⁻¹, fun t => mul_mem (hF _) (inv_mem (hF 1)), ?_, ?_, k1,
    q.symm, ?_, ?_, rfl⟩
  · have h1s : ContMDiff I I ∞ (F 1).symm := contMDiff_symm_of_mem_diffeoGroup (hF 1)
    have ht : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => 1 - p.1) :=
      ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
    exact hFs.comp (ht.prodMk (h1s.comp contMDiff_snd))
  · show F (1 - 0) * (F 1)⁻¹ = 1
    rw [sub_zero, mul_inv_cancel]
  · intro t
    show q (unitInterval.symm t) = F (1 - t) ((F 1)⁻¹ x₀)
    rw [hx, hq, unitInterval.coe_symm_eq]
  · have e : (⟨F (1 - 1) * (F 1)⁻¹, k1⟩ : diffeoGroup o {x₀}) = (⟨F 1, h1⟩)⁻¹ := Subtype.ext e1
    rw [e]
    rfl

/-- The point push of a class at an interior point is unique: two isotopies that drag the
marked point around homotopic loops end at diffeomorphisms with the same mapping class. -/
theorem isPointPush_unique (hx₀ : I.IsInteriorPoint x₀) {γ : FundamentalGroup S x₀}
    {φ φ' : Mod o {x₀}} (h : Mod.IsPointPush o x₀ γ φ) (h' : Mod.IsPointPush o x₀ γ φ') :
    φ = φ' := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩ := h
  obtain ⟨F', hF', hFs', hF0', h1', q', hq', rfl, hγ⟩ := h'
  exact Mod.mk_eq_mk_iff.2 (smoothIsotopicThrough_of_homotopic_tracks o x₀ hx₀ hF hFs hF0
    hF' hFs' hF0' hq hq' (FundamentalGroup.fromPath_mk_eq_iff.1 hγ.symm))

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A point of the boundary cannot be pushed: the diffeomorphisms fix the boundary, so the
marked point stays where it is.  At a boundary point only the trivial class has a point push,
and that point push is the identity class. -/
theorem isPointPush_iff_of_mem_boundary (hx₀ : x₀ ∈ I.boundary S) {γ : FundamentalGroup S x₀}
    {φ : Mod o {x₀}} : Mod.IsPointPush o x₀ γ φ ↔ γ = 1 ∧ φ = 1 := by
  constructor
  · rintro ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩
    have hfix : ∀ t, F t x₀ = x₀ := fun t => (hF t).1.2 x₀ hx₀
    have e : q = Path.refl x₀ := by
      ext t
      rw [hq t, hfix]
      rfl
    refine ⟨by rw [e]; rfl, ?_⟩
    exact (QuotientGroup.eq_one_iff _).2 (SmoothIsotopicThrough.symm
      ⟨F, fun t => mem_diffeoGroup_singleton_iff.2 ⟨hF t, hfix t⟩, hFs, hF0, rfl⟩)
  · rintro ⟨rfl, rfl⟩
    exact isPointPush_one_one o x₀

/-- A point push along the trivial class is the identity class: a diffeomorphism obtained by
dragging the marked point around a null-homotopic loop is isotopic to the identity relative to
the marked point. -/
theorem eq_one_of_isPointPush_one {φ : Mod o {x₀}} (h : Mod.IsPointPush o x₀ 1 φ) : φ = 1 := by
  rcases I.isInteriorPoint_or_isBoundaryPoint x₀ with hx₀ | hx₀
  · exact isPointPush_unique o x₀ hx₀ h (isPointPush_one_one o x₀)
  · exact ((isPointPush_iff_of_mem_boundary o x₀ hx₀).1 h).2

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The point pushes are exactly the mapping classes of the diffeomorphisms fixing the marked
point that become isotopic to the identity once the marked point is allowed to move: they form
the kernel of the map forgetting the marked point. -/
theorem exists_isPointPush_mk_iff (f : diffeoGroup o {x₀}) :
    (∃ γ : FundamentalGroup S x₀, Mod.IsPointPush o x₀ γ (QuotientGroup.mk f)) ↔
      SmoothIsotopicThrough I (diffeoGroup o ∅) (1 : S ≃ₜ S) f := by
  constructor
  · rintro ⟨γ, F, hF, hFs, hF0, h1, q, hq, hφ, -⟩
    have e1 : SmoothIsotopicThrough I (diffeoGroup o ∅) (1 : S ≃ₜ S) (F 1) :=
      ⟨F, hF, hFs, hF0, rfl⟩
    have e2 : SmoothIsotopicThrough I (diffeoGroup o ∅) (F 1) (f : S ≃ₜ S) := by
      obtain ⟨L, hL, hLs, hL0, hL1⟩ := Mod.mk_eq_mk_iff.1 hφ
      exact ⟨L, fun t => mem_diffeoGroup_empty_of_mem_singleton (hL t), hLs, hL0, hL1⟩
    exact e1.trans e2 (contMDiff_symm_of_mem_diffeoGroup (hF 1))
  · rintro ⟨F, hF, hFs, hF0, hF1⟩
    have hx : F 1 x₀ = x₀ := by
      rw [hF1]
      exact apply_eq_of_mem_diffeoGroup_singleton f.2
    have hx0 : F 0 x₀ = x₀ := by
      rw [hF0]
      rfl
    obtain ⟨p, hp⟩ := exists_path_track hFs hx0 hx
    have h1 : F 1 ∈ diffeoGroup o {x₀} := mem_diffeoGroup_singleton_iff.2 ⟨hF 1, hx⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p),
      F, hF, hFs, hF0, h1, p, hp, ?_, rfl⟩
    exact congrArg QuotientGroup.mk (Subtype.ext hF1)

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A point push along `γ` acts on the fundamental group at the marked point as the conjugation
by `γ`: every diffeomorphism `f` in the class induces the map `a ↦ γ * a * γ⁻¹`.  This fixes the
direction in which the point is dragged. -/
theorem mapOfEq_eq_conj_of_isPointPush {γ : FundamentalGroup S x₀} (f : diffeoGroup o {x₀})
    (h : Mod.IsPointPush o x₀ γ (QuotientGroup.mk f)) (a : FundamentalGroup S x₀) :
    FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
      (apply_eq_of_mem_diffeoGroup_singleton f.2) a = γ * a * γ⁻¹ := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, hφ, rfl⟩ := h
  have hx : F 1 x₀ = x₀ := apply_eq_of_mem_diffeoGroup_singleton h1
  rw [← PointPush.mapOfEq_eq_of_smoothIsotopicThrough o (Mod.mk_eq_mk_iff.1 hφ) hx
    (apply_eq_of_mem_diffeoGroup_singleton f.2) a]
  exact PointPush.mapOfEq_eq_conj_of_isotopy hFs.continuous hF0 hq hx a

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A class of the fundamental group whose point push is the identity class is central. -/
theorem mem_center_of_isPointPush_one {γ : FundamentalGroup S x₀}
    (h : Mod.IsPointPush o x₀ γ 1) : γ ∈ Subgroup.center (FundamentalGroup S x₀) := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, hφ, rfl⟩ := h
  exact PointPush.fromPath_mem_center_of_isotopy o hFs hF0 hq ((QuotientGroup.eq_one_iff _).1 hφ)

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- When the centre of the fundamental group is trivial, as it is for the surfaces of negative
Euler characteristic, a mapping class is a point push along at most one class: the Birman exact
sequence is exact on the left. -/
theorem eq_of_isPointPush_of_center_eq_bot
    (hc : Subgroup.center (FundamentalGroup S x₀) = ⊥) {γ γ' : FundamentalGroup S x₀}
    {φ : Mod o {x₀}} (h : Mod.IsPointPush o x₀ γ φ) (h' : Mod.IsPointPush o x₀ γ' φ) :
    γ = γ' := by
  have h1 := isPointPush_mul o x₀ h (isPointPush_inv o x₀ h')
  rw [inv_mul_cancel] at h1
  have h2 := mem_center_of_isPointPush_one o x₀ h1
  rw [hc, Subgroup.mem_bot] at h2
  exact (inv_mul_eq_one.1 h2).symm

end General

section Torus

/-- The cat map `(z, w) ↦ (z ^ 2 * w, z * w)` of the torus belongs to the group of the torus
marked at `(1, 1)`: it is an orientation-preserving diffeomorphism fixing that point. -/
theorem catMatrix_mem_diffeoGroup :
    (Torus.slDiffeo torusOrientation Torus.catMatrix : Circle × Circle ≃ₜ Circle × Circle) ∈
      diffeoGroup torusOrientation {((1 : Circle), (1 : Circle))} := by
  refine mem_diffeoGroup_singleton_iff.2 ⟨(Torus.slDiffeo torusOrientation Torus.catMatrix).2, ?_⟩
  rw [Torus.slDiffeo_catMatrix_apply]
  simp

/-- Not every mapping class is a point push: on the torus marked at `(1, 1)` the class of the
cat map is not a point push along any class of the fundamental group, because the cat map is
not homotopic to the identity. -/
theorem not_isPointPush_catMatrix (γ : FundamentalGroup (Circle × Circle) (1, 1)) :
    ¬ Mod.IsPointPush torusOrientation ((1 : Circle), (1 : Circle)) γ
      (QuotientGroup.mk ⟨_, catMatrix_mem_diffeoGroup⟩) := by
  intro h
  have h1 := (exists_isPointPush_mk_iff torusOrientation ((1 : Circle), (1 : Circle))
    ⟨_, catMatrix_mem_diffeoGroup⟩).1 ⟨γ, h⟩
  have h3 := h1.homotopic
  have e2 : ((1 : Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)) =
      Torus.monomialMap 1 := by
    rw [Torus.monomialMap_one]
    rfl
  rw [e2] at h3
  have h4 : (1 : Matrix (Fin 2) (Fin 2) ℤ) = Torus.catMatrix.1 :=
    Torus.monomialMap_homotopic_iff.1 h3
  have h5 := congrFun (congrFun h4 0) 0
  simp [Torus.catMatrix] at h5

/-- On the torus every point push is the identity class: the translations of the torus undo the
motion of the marked point.  (The fundamental group of the torus is commutative.) -/
theorem eq_one_of_isPointPush_torus {x₀ : Circle × Circle}
    {γ : FundamentalGroup (Circle × Circle) x₀} {φ : Mod torusOrientation {x₀}}
    (h : Mod.IsPointPush torusOrientation x₀ γ φ) : φ = 1 := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, -⟩ := h
  exact (QuotientGroup.eq_one_iff _).2 (Torus.smoothIsotopicThrough_one_of_isotopy hF hFs hF0
    (apply_eq_of_mem_diffeoGroup_singleton h1))

end Torus

section Pants

open PointPush

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ↥twicePuncturedPlane)

/-- The plane without the points `0` and `1`, a sphere with three punctures, has an
orientation, so the tests of this section are about something. -/
theorem nonempty_orientation_pants :
    Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) ↥twicePuncturedPlane) :=
  ⟨(Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (Module.finBasis ℝ ℂ).orientation).restrictOpens twicePuncturedPlane⟩

/-- On the plane without the points `0` and `1`, a surface of negative Euler characteristic,
a mapping class is a point push of the point `1/2` along at most one class of the fundamental
group. -/
theorem eq_of_isPointPush_pants {γ γ' : FundamentalGroup ↥twicePuncturedPlane pantsBase}
    {φ : Mod o {pantsBase}} (h : Mod.IsPointPush o pantsBase γ φ)
    (h' : Mod.IsPointPush o pantsBase γ' φ) : γ = γ' :=
  eq_of_isPointPush_of_center_eq_bot o pantsBase center_pants_eq_bot h h'

/-- A point push that is not trivial: on the plane without the points `0` and `1`, dragging the
point `1/2` once around the point `0` gives a mapping class different from the identity
class. -/
theorem isPointPush_pantsLoopZero_ne_one {φ : Mod o {pantsBase}}
    (h : Mod.IsPointPush o pantsBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) φ) : φ ≠ 1 := by
  rintro rfl
  exact fromPath_pantsLoopZero_notMem_center (mem_center_of_isPointPush_one o pantsBase h)

/-- On the plane without the points `0` and `1` the point pushes around the point `0` and around
the point `1` do not commute: point pushing does not factor through the homology of the
surface. -/
theorem not_commute_of_isPointPush_pantsLoop {φ ψ : Mod o {pantsBase}}
    (h : Mod.IsPointPush o pantsBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) φ)
    (h' : Mod.IsPointPush o pantsBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)) ψ) :
    ¬ Commute φ ψ := by
  intro hc
  have h1 := isPointPush_mul o pantsBase h' h
  have h2 := isPointPush_mul o pantsBase h h'
  rw [hc.eq] at h1
  exact not_commute_pantsLoop (eq_of_isPointPush_pants o h1 h2)

end Pants

section Closed

open PointPush

variable (g : ℕ) (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) ↥(standard g))

/-- The standard closed surface of genus `g` has an orientation, so the tests of this section
are about something. -/
theorem nonempty_orientation_standard :
    Nonempty (Manifold.Orientation (𝓡 2) ↥(standard g)) :=
  ⟨standardOrientation g⟩

/-- A point push of a closed surface of genus at least two that is not trivial: on the standard
surface of genus `g ≥ 2`, dragging the base point once around the first hole gives a mapping
class different from the identity class. -/
theorem isPointPush_standardLoopZero_ne_one {φ : Mod o {standardBase g hg}}
    (h : Mod.IsPointPush o (standardBase g hg)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))) φ) :
    φ ≠ 1 := by
  rintro rfl
  exact fromPath_standardLoopZero_notMem_center g hg
    (mem_center_of_isPointPush_one o (standardBase g hg) h)

/-- On the closed surface of genus `g ≥ 2` the point pushes around the first hole and around
the second hole do not commute. -/
theorem not_commute_of_isPointPush_standardLoop {φ ψ : Mod o {standardBase g hg}}
    (h : Mod.IsPointPush o (standardBase g hg)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))) φ)
    (h' : Mod.IsPointPush o (standardBase g hg)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg))) ψ) :
    ¬ Commute φ ψ := by
  intro hc
  have h1 := isPointPush_mul o _ (isPointPush_mul o _ (isPointPush_mul o _
    (isPointPush_inv o _ h') (isPointPush_inv o _ h)) h') h
  have e : φ * (ψ * (φ⁻¹ * ψ⁻¹)) = 1 := by
    rw [← mul_assoc, hc.eq, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  rw [e] at h1
  refine not_commute_commutator_standardLoop g hg (Subgroup.mem_center_iff.1
    (mem_center_of_isPointPush_one o (standardBase g hg) ?_) _).symm
  convert h1 using 1
  group

end Closed

section Disc

open Manifold

variable (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2))

/-- The closed disc is a surface with boundary: it has an orientation, the points of the open
disc are its interior points and the points of the unit circle are its boundary points, so the
tests of this section are about something. -/
theorem nonempty_orientation_closedDisc :
    Nonempty (Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) ∧
      (∀ x : ClosedBall 2, (𝓡∂ 2).IsInteriorPoint x ↔ ‖x.val‖ < 1) ∧
      ∀ x : ClosedBall 2, x ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ ‖x.val‖ = 1 :=
  ⟨⟨ClosedBall.orientation 2⟩, ClosedBall.isInteriorPoint_iff, ClosedBall.isBoundaryPoint_iff⟩

/-- Every loop in the closed disc is null-homotopic: the fundamental group has one element. -/
theorem eq_one_of_closedDisc {x₀ : ClosedBall 2} (γ : FundamentalGroup (ClosedBall 2) x₀) :
    γ = 1 := by
  have hc : ContractibleSpace (ClosedBall 2) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨q, rfl⟩ := FundamentalGroup.exists_fromPath_mk γ
  rw [← FundamentalGroup.fromPath_mk_refl, FundamentalGroup.fromPath_mk_eq_iff]
  exact SimplyConnectedSpace.paths_homotopic q (Path.refl x₀)

/-- On the closed disc, a surface with boundary, the identity class is the only point push at a
point of the open disc: the marked point can be dragged around every loop by an isotopy fixing
the boundary circle, every loop is null-homotopic, and the end of the isotopy is isotopic to
the identity relative to the marked point and the boundary. -/
theorem isPointPush_closedDisc_iff {x₀ : ClosedBall 2} (hx₀ : ‖x₀.val‖ < 1)
    {γ : FundamentalGroup (ClosedBall 2) x₀} {φ : Mod o {x₀}} :
    Mod.IsPointPush o x₀ γ φ ↔ φ = 1 := by
  have hint : (𝓡∂ 2).IsInteriorPoint x₀ := (ClosedBall.isInteriorPoint_iff x₀).2 hx₀
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_isPointPush o x₀ hint 1
    rw [eq_one_of_closedDisc γ] at h
    rw [isPointPush_unique o x₀ hint h hψ]
    exact eq_one_of_isPointPush_one o x₀ hψ
  · rintro rfl
    rw [eq_one_of_closedDisc γ]
    exact isPointPush_one_one o x₀

/-- A point of the boundary circle of the closed disc has the same point pushes: the identity
class, reached by the constant isotopy, and nothing else. -/
theorem isPointPush_closedDisc_boundary_iff {x₀ : ClosedBall 2} (hx₀ : ‖x₀.val‖ = 1)
    {γ : FundamentalGroup (ClosedBall 2) x₀} {φ : Mod o {x₀}} :
    Mod.IsPointPush o x₀ γ φ ↔ φ = 1 := by
  rw [isPointPush_iff_of_mem_boundary o x₀ ((ClosedBall.isBoundaryPoint_iff x₀).2 hx₀)]
  exact and_iff_right (eq_one_of_closedDisc γ)

end Disc

section PuncturedDisc

open PointPush Manifold

variable (o : Manifold.Orientation (𝓡∂ 2) ↥twicePuncturedDisc)

/-- The closed disc without two interior points, a surface with one boundary circle and two
punctures, has an orientation, and its centre is an interior point, so the tests of this
section are about something. -/
theorem nonempty_orientation_twicePuncturedDisc :
    Nonempty (Manifold.Orientation (𝓡∂ 2) ↥twicePuncturedDisc) ∧
      (𝓡∂ 2).IsInteriorPoint discBase :=
  ⟨⟨(ClosedBall.orientation 2).restrictOpens twicePuncturedDisc⟩, isInteriorPoint_discBase⟩

/-- A point push of a surface with boundary that is not trivial: on the closed disc without two
interior points, a mapping class obtained by dragging the centre once around the first puncture,
by an isotopy fixing the boundary circle, is different from the identity class. -/
theorem isPointPush_discLoopZero_ne_one {φ : Mod o {discBase}}
    (h : Mod.IsPointPush o discBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero)) φ) : φ ≠ 1 := by
  rintro rfl
  exact fromPath_discLoopZero_notMem_center (mem_center_of_isPointPush_one o discBase h)

/-- On the closed disc without two interior points the centre can be dragged once around the
first puncture by an isotopy fixing the boundary circle, and the mapping class of the end of
the isotopy is not the identity class. -/
theorem exists_isPointPush_discLoopZero_ne_one :
    ∃ φ : Mod o {discBase}, Mod.IsPointPush o discBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero)) φ ∧ φ ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_isPointPush o discBase isInteriorPoint_discBase
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero))
  exact ⟨φ, hφ, isPointPush_discLoopZero_ne_one o hφ⟩

/-- On the closed disc without two interior points the point pushes of the centre around the
first and around the second puncture do not commute. -/
theorem not_commute_of_isPointPush_discLoop {φ ψ : Mod o {discBase}}
    (h : Mod.IsPointPush o discBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero)) φ)
    (h' : Mod.IsPointPush o discBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopOne)) ψ) :
    ¬ Commute φ ψ := by
  intro hc
  have h1 := isPointPush_mul o _ (isPointPush_mul o _ (isPointPush_mul o _
    (isPointPush_inv o _ h') (isPointPush_inv o _ h)) h') h
  have e : φ * (ψ * (φ⁻¹ * ψ⁻¹)) = 1 := by
    rw [← mul_assoc, hc.eq, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  rw [e] at h1
  refine not_commute_commutator_discLoop (Subgroup.mem_center_iff.1
    (mem_center_of_isPointPush_one o discBase ?_) _).symm
  convert h1 using 1
  group

end PuncturedDisc

end Surface.PointPushSanity
