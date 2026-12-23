/-
Tests for the class of a stated diagram.
-/
import Canon.Skein.DiagramClass
import Canon.Skein.MullerBasis.Sanity
import Canon.Skein.Stated.Sanity
import Canon.Lemmas.Skein.DiagramClass.ArchPairStrands
import Canon.Lemmas.Skein.DiagramClass.Bigon
import Canon.Lemmas.Skein.DiagramClass.HalfPlane
import Canon.Lemmas.Skein.DiagramClass.ReturnArch
import Canon.Lemmas.Skein.DiagramClass.TurnArc
import Canon.Lemmas.Skein.TangleDiagram.Examples

/-!
# Tests for the class of a stated diagram

The class `[D, s]` of a stated diagram (`Skein.StatedSkein.IsDiagramClass`) is the class of the
lifts of the diagram (`Skein.StatedSkein.IsDiagramClass.IsLift`): the positively ordered tangles
in standard position over it.  The tests show what a lift keeps of the tangle that draws the
diagram, that the class exists and is unique, and they compute it for the diagrams of the
half-plane with one arc and with two crossing arcs, and for diagrams of the bigon, a surface
with two boundary edges.

## Main statements

* `hasDiagramOf_refl`, `hasDiagramOf_trans`: the relation "the same stated diagram"
  (`Skein.StatedTangle.HasDiagramOf`) is reflexive and transitive.
* `isLift_self`, `isLift_iff_of_isInDiagramPosition`, `image_fst_eq_of_isLift`,
  `doublePoints_eq_of_isLift`, `exists_mem_ends_iff_of_isLift`, `exists_orderIso_of_isLift`: a
  positively ordered tangle in diagram position is a lift of its own diagram; a lift has the
  projection, the double points and the states of the tangle that draws the diagram, and over
  every point the same strands in the same order; its standard position follows from the rest.
* `isDiagramClass_unique`, `isDiagramClass_iff_exists`,
  `isDiagramClass_iff_of_isPositivelyOrdered`, `isDiagramClass_empty_iff`: a stated diagram has
  at most one class; it is the class of any lift, and of the tangle that draws the diagram when
  this one is positively ordered.
* `existsUnique_isDiagramClass_of_increasing`: a stated diagram has exactly one class on every
  surface with a smooth function that increases along the boundary.
* `existsUnique_isDiagramClass_halfPlane`, `isDiagramClass_congr_halfPlane`: every stated
  diagram of the half-plane has exactly one class, which depends only on the diagram.
* `isLift_returnArch_iff`, `isDiagramClass_returnArch_iff` and the values after it: the lifts
  and the class of the diagram with one trivial arc, whatever the heights of the tangle that
  draws it.
* `not_isDiagramClass_returnArch_self`, `isDiagramClass_returnArch_ne`: the class of a diagram
  need not be the class of the tangle that draws it, and it depends on the states.
* `isDiagramClass_archPair_iff`, `not_isLift_archPair_of_switched`, `not_isLift_mirror`: two
  crossing arcs; a tangle with the crossing switched is not a lift of their diagram.
* `not_isDiagramClass_teardrop`: a tangle that is not in diagram position has no such class.
* `existsUnique_isDiagramClass_bigon`, `isDiagramClass_stripTangle_iff`,
  `isDiagramClass_crossTangle`: on the bigon, with its two boundary edges, every stated diagram
  has exactly one class; the ends of an arc that joins the two edges are not compared; two
  crossing arcs that join the edges obey the crossing rule.
* `not_isDiagramClass_turnTangle`: a diagram of the closed annulus with two ends on one boundary
  circle has no lift, so it has no class.
-/

namespace Skein.DiagramClassSanity

open scoped Manifold ContDiff EuclideanSpace

open Set Skein.MullerBasisSanity Skein.HalfPlaneBoundary Skein.StatedSkein

attribute [local instance] Skein.AnnulusArc.fact_finrank_model Skein.Bigon.fact_finrank_model

/-! ### Tangles with the same stated diagram -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {T D U : StatedSurfaceTangle I S}

omit [IsManifold I ∞ S] in
/-- A smooth function on the thickened surface is differentiable along every vertical line. -/
theorem differentiable_vertical {f : S × ℝ → ℝ}
    (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) (z : S) :
    Differentiable ℝ fun t => f (z, t) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => f (z, t) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  exact (contMDiff_iff_contDiff.1 h1).differentiable (by simp)

/-- **A stated tangle has its own stated diagram**: the heights are not changed. -/
theorem hasDiagramOf_refl (D : StatedSurfaceTangle I S) : D.HasDiagramOf D := by
  refine ⟨Prod.snd, contMDiff_snd, fun z h => ?_, ?_, fun l => ?_⟩
  · have : (fun t : ℝ => (z, t).2) = id := rfl
    rw [this, deriv_id]
    exact one_pos
  · exact (image_id _).symm
  · exact (image_id _).symm

/-- **Having the same stated diagram is transitive.** -/
theorem hasDiagramOf_trans (h₁ : T.HasDiagramOf D) (h₂ : U.HasDiagramOf T) :
    U.HasDiagramOf D := by
  obtain ⟨f, hf, hfpos, hfT, hfe⟩ := h₁
  obtain ⟨g, hg, hgpos, hgU, hge⟩ := h₂
  refine ⟨fun p => g (p.1, f p), hg.comp (contMDiff_fst.prodMk hf), fun z h => ?_, ?_,
    fun l => ?_⟩
  · have hcomp : (fun t => g (z, f (z, t))) = (fun t => g (z, t)) ∘ fun t => f (z, t) := rfl
    rw [hcomp, deriv_comp h (differentiable_vertical hg z _) (differentiable_vertical hf z h)]
    exact mul_pos (hgpos z _) (hfpos z h)
  · rw [hgU, hfT, image_image]
  · rw [hge, hfe, image_image]

end General

/-! ### The lifts of a diagram of any surface -/

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {D T : StatedSurfaceTangle I S}

/-- **A lift has the projection of the diagram**: the lifts of the stated diagram of `D` have
the same projection to the surface as `D`. -/
theorem image_fst_eq_of_isLift (h : IsDiagramClass.IsLift o D T) :
    Prod.fst '' T.1.1 = Prod.fst '' D.1.1 := by
  obtain ⟨f, -, -, hfT, -⟩ := h.2.1
  rw [hfT, image_image]

/-- **A lift has the double points of the diagram** (`Skein.StatedTangle.doublePoints`). -/
theorem doublePoints_eq_of_isLift (h : IsDiagramClass.IsLift o D T) :
    T.doublePoints = D.doublePoints := by
  obtain ⟨f, hf, hfpos, hfT, -⟩ := h.2.1
  have hmono : ∀ z, StrictMono fun t => f (z, t) := fun z => strictMono_of_deriv_pos (hfpos z)
  have hmem : ∀ z h, (z, f (z, h)) ∈ T.1.1 ↔ (z, h) ∈ D.1.1 := by
    intro z h
    rw [hfT]
    constructor
    · rintro ⟨p, hp, e⟩
      have e1 : p.1 = z := congrArg Prod.fst e
      have e2 : f p = f (z, h) := congrArg Prod.snd e
      have e3 : p = (z, p.2) := Prod.ext e1 rfl
      rw [e3] at e2 hp
      rwa [← (hmono z).injective e2]
    · intro hp
      exact ⟨(z, h), hp, rfl⟩
  ext z
  constructor
  · rintro ⟨h₁', h', h₂', hlt₁, hlt₂, m₁, m, m₂⟩
    rw [hfT] at m₁ m₂
    obtain ⟨p₁, hp₁, e₁⟩ := m₁
    obtain ⟨p₂, hp₂, e₂⟩ := m₂
    have ez₁ : p₁ = (z, p₁.2) := Prod.ext (show p₁.1 = z from congrArg Prod.fst e₁) rfl
    have ez₂ : p₂ = (z, p₂.2) := Prod.ext (show p₂.1 = z from congrArg Prod.fst e₂) rfl
    have eh₁ : f (z, p₁.2) = h₁' := by
      rw [← ez₁]
      exact congrArg Prod.snd e₁
    have eh₂ : f (z, p₂.2) = h₂' := by
      rw [← ez₂]
      exact congrArg Prod.snd e₂
    have hlt : p₁.2 < p₂.2 := (hmono z).lt_iff_lt.1 (by rw [eh₁, eh₂]; exact hlt₁.trans hlt₂)
    obtain ⟨h, hh, eh⟩ := intermediate_value_Ioo hlt.le
      (differentiable_vertical hf z).continuous.continuousOn
      (show h' ∈ Ioo (f (z, p₁.2)) (f (z, p₂.2)) by rw [eh₁, eh₂]; exact ⟨hlt₁, hlt₂⟩)
    refine ⟨p₁.2, h, p₂.2, hh.1, hh.2, by rwa [← ez₁], fun hm => m ?_, by rwa [← ez₂]⟩
    rw [← eh]
    exact (hmem z h).2 hm
  · rintro ⟨h₁, h, h₂, hlt₁, hlt₂, m₁, m, m₂⟩
    exact ⟨f (z, h₁), f (z, h), f (z, h₂), hmono z hlt₁, hmono z hlt₂, (hmem z h₁).2 m₁,
      fun hm => m ((hmem z h).1 hm), (hmem z h₂).2 m₂⟩

/-- **A lift has the states of the diagram**: over a point of the surface there is an end of
the lift with the state `l` exactly when there is such an end of `D`. -/
theorem exists_mem_ends_iff_of_isLift (h : IsDiagramClass.IsLift o D T) (l : ℤˣ) (z : S) :
    (∃ h, (z, h) ∈ T.1.2 l) ↔ ∃ h, (z, h) ∈ D.1.2 l := by
  obtain ⟨f, -, -, -, hfe⟩ := h.2.1
  rw [hfe]
  constructor
  · rintro ⟨h, p, hp, e⟩
    have e1 : p.1 = z := congrArg Prod.fst e
    exact ⟨p.2, by rw [← e1]; exact hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨f (z, h), (z, h), hp, rfl⟩

/-- **A lift has the strands of the diagram in the same order over every point**: the heights
of the points of `D` over a point `z` of the surface correspond to those of the lift by an
increasing bijection, under which the points of the ends with the state `l` correspond to each
other.  So the upper strand over a double point is the same for both. -/
theorem exists_orderIso_of_isLift (h : IsDiagramClass.IsLift o D T) (z : S) :
    ∃ e : {h | (z, h) ∈ D.1.1} ≃o {h | (z, h) ∈ T.1.1},
      ∀ l h, (z, (e h : ℝ)) ∈ T.1.2 l ↔ (z, (h : ℝ)) ∈ D.1.2 l := by
  obtain ⟨f, hf, hfpos, hfT, hfe⟩ := h.2.1
  have hmono : StrictMono fun t => f (z, t) := strictMono_of_deriv_pos (hfpos z)
  have hsurj : ∀ h' : {h | (z, h) ∈ T.1.1}, ∃ h : {h | (z, h) ∈ D.1.1}, f (z, h) = h' := by
    rintro ⟨h', hh'⟩
    rw [mem_ofPred_eq, hfT] at hh'
    obtain ⟨p, hp, e⟩ := hh'
    have e1 : p.1 = z := congrArg Prod.fst e
    have e3 : p = (z, p.2) := Prod.ext e1 rfl
    exact ⟨⟨p.2, by rw [mem_ofPred_eq, ← e3]; exact hp⟩, by rw [← e3]; exact congrArg Prod.snd e⟩
  let φ : {h | (z, h) ∈ D.1.1} → {h | (z, h) ∈ T.1.1} := fun h =>
    ⟨f (z, h), by rw [mem_ofPred_eq, hfT]; exact ⟨(z, h), h.2, rfl⟩⟩
  have hφmono : StrictMono φ := fun a b hab => hmono hab
  have hφsurj : Function.Surjective φ := fun h' => by
    obtain ⟨h, e⟩ := hsurj h'
    exact ⟨h, Subtype.ext e⟩
  refine ⟨StrictMono.orderIsoOfSurjective φ hφmono hφsurj, fun l h => ?_⟩
  change (z, f (z, (h : ℝ))) ∈ T.1.2 l ↔ _
  rw [hfe]
  constructor
  · rintro ⟨p, hp, e⟩
    have e1 : p.1 = z := congrArg Prod.fst e
    have e3 : p = (z, p.2) := Prod.ext e1 rfl
    have e2 : f (z, p.2) = f (z, (h : ℝ)) := by rw [← e3]; exact congrArg Prod.snd e
    rw [← hmono.injective e2, ← e3]
    exact hp
  · intro hp
    exact ⟨(z, h), hp, rfl⟩

/-- **The standard position of a lift follows from the rest.**  A positively ordered tangle
with the stated diagram of a tangle `D` in diagram position is a lift of the diagram of `D`: a
height change that is increasing on every vertical line keeps the framing vertical and the
projection in general position. -/
theorem isLift_iff_of_isInDiagramPosition (hD : D.IsInDiagramPosition) :
    IsDiagramClass.IsLift o D T ↔ T.HasDiagramOf D ∧ T.IsPositivelyOrdered o :=
  ⟨fun h => h.2, fun h => ⟨h.1.isInDiagramPosition hD, h⟩⟩

/-- **A positively ordered tangle in diagram position is a lift of its own stated diagram.** -/
theorem isLift_self (hD : D.IsInDiagramPosition) (hp : D.IsPositivelyOrdered o) :
    IsDiagramClass.IsLift o D D :=
  ⟨hD, hasDiagramOf_refl D, hp⟩

end Lift

/-! ### The class of a diagram of any surface -/

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}
  {D : StatedSurfaceTangle I S} {x y : StatedSkein o R r}

/-- **A stated diagram has at most one class.** -/
theorem isDiagramClass_unique (hx : IsDiagramClass o R r D x) (hy : IsDiagramClass o R r D y) :
    x = y := by
  obtain ⟨T, hT⟩ := hx.2.1
  exact (hx.2.2 T hT).trans (hy.2.2 T hT).symm

/-- **The two conditions of the convention single out one class.**  On a surface on which any
two different points of one boundary edge come one before the other, all the lifts of a stated
diagram have the same class in the stated skein module.  So `x` is the class of the diagram of
`D` as soon as `x` is the class of one lift: the last condition of
`Skein.StatedSkein.IsDiagramClass` then holds by itself. -/
theorem isDiagramClass_iff_exists
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v) :
    IsDiagramClass o R r D x ↔ D.IsInDiagramPosition ∧ ∃ T : StatedSurfaceTangle I S,
      IsDiagramClass.IsLift o D T ∧ x = StatedSkein.mk o R r T := by
  constructor
  · rintro ⟨hD, ⟨T, hT⟩, hall⟩
    exact ⟨hD, T, hT, hall T hT⟩
  · rintro ⟨hD, T, hT, rfl⟩
    exact ⟨hD, ⟨T, hT⟩, fun T' hT' => hT.2.1.mk_eq_mk hT'.2.1 hT.2.2 hT'.2.2 hcomp R r⟩

/-- **The class of a positively ordered diagram is the class of the tangle that draws it.**  If
the stated tangle `D` stands in diagram position and is positively ordered, then `[D, s]` is the
class of `D` in the stated skein module. -/
theorem isDiagramClass_iff_of_isPositivelyOrdered
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v)
    (hD : D.IsInDiagramPosition) (hp : D.IsPositivelyOrdered o) :
    IsDiagramClass o R r D x ↔ x = StatedSkein.mk o R r D := by
  rw [isDiagramClass_iff_exists hcomp]
  constructor
  · rintro ⟨-, T, hT, rfl⟩
    exact hT.2.1.mk_eq_mk (hasDiagramOf_refl D) hT.2.2 hp hcomp R r
  · rintro rfl
    exact ⟨hD, D, isLift_self hD hp, rfl⟩

/-- **A stated diagram has exactly one class** on every oriented surface with a smooth function
`k` that increases along the boundary, in the direction induced by the orientation, and is
injective on every boundary edge, if any two different points of one boundary edge come one
before the other: moving the ends of the tangle that draws the diagram to heights given by `k`
makes a lift. -/
theorem existsUnique_isDiagramClass_of_increasing {k : S → ℝ} (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hmono : ∀ v w, BoundaryPrecedes o v w → k v < k w)
    (hinj : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S,
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      k v = k w → v = w)
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v)
    (hD : D.IsInDiagramPosition) : ∃! x : StatedSkein o R r, IsDiagramClass o R r D x :=
  existsUnique_isDiagramClass hk hmono hinj hcomp hD

/-- **The empty diagram.**  On every oriented surface the class of the empty diagram is the
class of the empty tangle: the empty tangle is the only tangle over it. -/
theorem isDiagramClass_empty_iff :
    IsDiagramClass o R r (StatedTangle.empty I (I.boundary S) ℤˣ) x ↔
      x = StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) := by
  have hlift : ∀ T : StatedSurfaceTangle I S,
      T.HasDiagramOf (StatedTangle.empty I (I.boundary S) ℤˣ) →
        T = StatedTangle.empty I (I.boundary S) ℤˣ := by
    rintro T ⟨f, -, -, hfT, hfe⟩
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hfT]
      exact image_empty _
    · rw [hfe l]
      exact image_empty _
  constructor
  · rintro ⟨-, ⟨T, hT⟩, hall⟩
    rw [hall T hT, hlift T hT.2.1]
  · rintro rfl
    refine ⟨isInDiagramPosition_empty, ⟨_, isLift_self isInDiagramPosition_empty
      (isPositivelyOrdered_empty o)⟩, fun T hT => ?_⟩
    rw [hlift T hT.2.1]

end Class

/-! ### Diagrams of the half-plane -/

section HalfPlane

variable {R : Type*} [CommRing R] {r : Rˣ}
  {D D' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
  {x : StatedSkein halfPlaneOrientation R r}

/-- **Every stated diagram of the half-plane has exactly one class**: there is a positively
ordered tangle in standard position over it, and all of them have the same class. -/
theorem existsUnique_isDiagramClass_halfPlane (hD : D.IsInDiagramPosition) :
    ∃! x : StatedSkein halfPlaneOrientation R r,
      IsDiagramClass halfPlaneOrientation R r D x := by
  obtain ⟨T, hT, hTd, hTp⟩ := exists_hasDiagramOf hD
  have hx := (isDiagramClass_iff_exists (R := R) (r := r) boundaryPrecedes_or_of_mem_boundary).2
    ⟨hD, T, ⟨hTd, hT, hTp⟩, rfl⟩
  exact ⟨_, hx, fun y hy => isDiagramClass_unique hy hx⟩

/-- **The class depends only on the stated diagram.**  Two stated tangles of the half-plane in
diagram position with the same stated diagram have the same class `[D, s]`, also when their
ends are at other heights and their own classes differ. -/
theorem isDiagramClass_congr_halfPlane (hD : D.IsInDiagramPosition)
    (hD' : D'.IsInDiagramPosition) (h : D'.HasDiagramOf D) :
    IsDiagramClass halfPlaneOrientation R r D' x ↔
      IsDiagramClass halfPlaneOrientation R r D x := by
  obtain ⟨T, hT, hTd, hTp⟩ := exists_hasDiagramOf hD'
  have hTD : T.HasDiagramOf D := hasDiagramOf_trans h hT
  rw [isDiagramClass_iff_exists boundaryPrecedes_or_of_mem_boundary,
    isDiagramClass_iff_exists boundaryPrecedes_or_of_mem_boundary]
  constructor
  · rintro ⟨-, T', hT', rfl⟩
    exact ⟨hD, T', ⟨hT'.1, hasDiagramOf_trans h hT'.2.1, hT'.2.2⟩, rfl⟩
  · rintro ⟨-, T', hT', rfl⟩
    exact ⟨hD', T, ⟨hTd, hT, hTp⟩,
      hT'.2.1.mk_eq_mk hTD hT'.2.2 hTp boundaryPrecedes_or_of_mem_boundary R r⟩

/-! #### One arc -/

/-- The height change `(z, h) ↦ h + a + b z₁` of the thickened half-plane is smooth. -/
theorem contMDiff_shear (a b : ℝ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanHalfSpace 2 × ℝ => p.2 + (a + b * p.1.1 1)) := by
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : EuclideanHalfSpace 2 => z.val) := (𝓡∂ 2).contMDiff
  have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z : EuclideanHalfSpace 2 => z.val 1) := by
    have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
        (fun v : EuclideanSpace ℝ (Fin 2) => v 1) := by
      rw [contMDiff_iff_contDiff]
      fun_prop
    exact h.comp h1
  exact contMDiff_snd.add (contMDiff_const.add (contMDiff_const.mul (h2.comp contMDiff_fst)))

/-- **All the trivial arcs over the parabola have the same stated diagram.**  The trivial arcs
`Skein.returnArch` of the half-plane with the same states, at any heights of their two ends,
are carried to each other by height changes `(z, h) ↦ (z, h + a + b z₁)`, which shear the
thickened half-plane along the vertical lines. -/
theorem hasDiagramOf_returnArch {h₀ h₁ h₀' h₁' : ℝ} (hh : 1 / 2 < |h₀ - h₁|)
    (hh' : 1 / 2 < |h₀' - h₁'|) (μ ν : ℤˣ) :
    (returnArch h₀' h₁' hh' μ ν).HasDiagramOf (returnArch h₀ h₁ hh μ ν) := by
  have hk : ∀ p : EuclideanHalfSpace 2 × ℝ,
      (h₀' - h₀ + ((h₁' - h₀') - (h₁ - h₀)) / 2) + ((h₁' - h₀') - (h₁ - h₀)) / 2 * p.1.1 1 =
        (h₀' + (h₁' - h₀') * ((p.1.1 1 + 1) / 2)) - (h₀ + (h₁ - h₀) * ((p.1.1 1 + 1) / 2)) :=
    fun p => by ring
  refine ⟨fun p => p.2 + ((h₀' - h₀ + ((h₁' - h₀') - (h₁ - h₀)) / 2) +
    ((h₁' - h₀') - (h₁ - h₀)) / 2 * p.1.1 1), contMDiff_shear _ _, fun z h => ?_, ?_, fun l => ?_⟩
  · dsimp only
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  · ext p
    rw [mem_returnArch_iff]
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨(p.1, p.2 - ((h₀' + (h₁' - h₀') * ((p.1.1 1 + 1) / 2)) -
        (h₀ + (h₁ - h₀) * ((p.1.1 1 + 1) / 2)))), (mem_returnArch_iff hh μ ν _).2 ⟨e1, ?_⟩, ?_⟩
      · convert e2 using 2
        ring
      · refine Prod.ext rfl ?_
        change _ + _ = p.2
        rw [hk]
        ring
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨e1, e2⟩ := (mem_returnArch_iff hh μ ν q).1 hq
      refine ⟨e1, ?_⟩
      change |q.2 + _ - _| ≤ _
      rw [hk]
      convert e2 using 2
      ring
  · ext p
    rw [mem_returnArch_ends]
    constructor
    · rintro (⟨⟨e0, e1, e2⟩, rfl⟩ | ⟨⟨e0, e1, e2⟩, rfl⟩)
      · refine ⟨(p.1, p.2 - (h₀' - h₀)), (mem_returnArch_ends hh μ ν _ _).2
          (Or.inl ⟨⟨e0, e1, ?_⟩, rfl⟩), Prod.ext rfl ?_⟩
        · convert e2 using 2
          ring
        · change _ + _ = p.2
          rw [e1]
          ring
      · refine ⟨(p.1, p.2 - (h₁' - h₁)), (mem_returnArch_ends hh μ ν _ _).2
          (Or.inr ⟨⟨e0, e1, ?_⟩, rfl⟩), Prod.ext rfl ?_⟩
        · convert e2 using 2
          ring
        · change _ + _ = p.2
          rw [e1]
          ring
    · rintro ⟨q, hq, rfl⟩
      rcases (mem_returnArch_ends hh μ ν _ q).1 hq with ⟨⟨e0, e1, e2⟩, rfl⟩ | ⟨⟨e0, e1, e2⟩, rfl⟩
      · refine Or.inl ⟨⟨e0, e1, ?_⟩, rfl⟩
        change |q.2 + _ - _| ≤ _
        rw [e1]
        convert e2 using 2
        ring
      · refine Or.inr ⟨⟨e0, e1, ?_⟩, rfl⟩
        change |q.2 + _ - _| ≤ _
        rw [e1]
        convert e2 using 2
        ring

/-- **The lifts of the diagram with one trivial arc.**  Let the diagram be drawn by the trivial
arc of the half-plane at any heights `h₀` and `h₁`, with the state `μ` over the boundary point
`(0, -1)` and the state `ν` over `(0, 1)`.  The trivial arc at the heights `h₀'` and `h₁'` with
the states `μ'` and `ν'` is a lift of this diagram exactly when it is positively ordered, which
means `h₁' < h₀'`, the end over the later boundary point `(0, -1)` being the higher one, and
has the same states. -/
theorem isLift_returnArch_iff {h₀ h₁ h₀' h₁' : ℝ} (hh : 1 / 2 < |h₀ - h₁|)
    (hh' : 1 / 2 < |h₀' - h₁'|) (μ ν μ' ν' : ℤˣ) :
    IsDiagramClass.IsLift halfPlaneOrientation (returnArch h₀ h₁ hh μ ν)
        (returnArch h₀' h₁' hh' μ' ν') ↔ h₁' < h₀' ∧ μ' = μ ∧ ν' = ν := by
  constructor
  · intro h
    refine ⟨(isPositivelyOrdered_returnArch_iff hh' μ' ν').1 h.2.2, ?_, ?_⟩
    · have hmem : ((bpt (-1), h₀') : EuclideanHalfSpace 2 × ℝ) ∈
          (returnArch h₀' h₁' hh' μ' ν').1.2 μ' :=
        (mem_returnArch_ends hh' μ' ν' μ' _).2
          (Or.inl ⟨⟨bpt_val_zero _, bpt_val_one _, by simp⟩, rfl⟩)
      obtain ⟨y, hy⟩ := (exists_mem_ends_iff_of_isLift h μ' (bpt (-1))).1 ⟨h₀', hmem⟩
      rcases (mem_returnArch_ends hh μ ν μ' _).1 hy with ⟨-, e⟩ | ⟨⟨-, e1, -⟩, -⟩
      · exact e.symm
      · rw [bpt_val_one] at e1
        norm_num at e1
    · have hmem : ((bpt 1, h₁') : EuclideanHalfSpace 2 × ℝ) ∈
          (returnArch h₀' h₁' hh' μ' ν').1.2 ν' :=
        (mem_returnArch_ends hh' μ' ν' ν' _).2
          (Or.inr ⟨⟨bpt_val_zero _, bpt_val_one _, by simp⟩, rfl⟩)
      obtain ⟨y, hy⟩ := (exists_mem_ends_iff_of_isLift h ν' (bpt 1)).1 ⟨h₁', hmem⟩
      rcases (mem_returnArch_ends hh μ ν ν' _).1 hy with ⟨⟨-, e1, -⟩, -⟩ | ⟨-, e⟩
      · rw [bpt_val_one] at e1
        norm_num at e1
      · exact e.symm
  · rintro ⟨hlt, rfl, rfl⟩
    exact ⟨isInDiagramPosition_returnArch hh' μ' ν', hasDiagramOf_returnArch hh hh' μ' ν',
      (isPositivelyOrdered_returnArch_iff hh' μ' ν').2 hlt⟩

/-- **The class of the diagram with one trivial arc.**  Let the diagram be drawn by the trivial
arc of the half-plane whose ends are at any heights `h₀` and `h₁`, in the positive or in the
negative order, with the state `μ` over the boundary point `(0, -1)` and the state `ν` over
`(0, 1)`.  Its class `[D, s]` is the class of the standard trivial arc `Skein.returnTangle μ ν`,
which is in the positive order: the end with the state `μ`, the later one along the boundary,
is the higher one. -/
theorem isDiagramClass_returnArch_iff {h₀ h₁ : ℝ} (hh : 1 / 2 < |h₀ - h₁|) (μ ν : ℤˣ) :
    IsDiagramClass halfPlaneOrientation R r (returnArch h₀ h₁ hh μ ν) x ↔
      x = StatedSkein.mk halfPlaneOrientation R r (returnTangle μ ν) := by
  have hret : IsDiagramClass.IsLift halfPlaneOrientation (returnArch h₀ h₁ hh μ ν)
      (returnTangle μ ν) :=
    (isLift_returnArch_iff hh (by norm_num : (1 / 2 : ℝ) < |1 - 0|) μ ν μ ν).2
      ⟨one_pos, rfl, rfl⟩
  rw [isDiagramClass_iff_exists boundaryPrecedes_or_of_mem_boundary]
  constructor
  · rintro ⟨-, T, hT, rfl⟩
    exact hT.2.1.mk_eq_mk hret.2.1 hT.2.2 hret.2.2 boundaryPrecedes_or_of_mem_boundary R r
  · rintro rfl
    exact ⟨isInDiagramPosition_returnArch hh μ ν, _, hret, rfl⟩

/-- **Value.**  The class of the diagram with one trivial arc whose later end has the state `+`
and whose earlier end has the state `-` is `q^(-1/2) = r⁻¹` times the class of the empty
diagram, whatever the heights of the tangle that draws it. -/
theorem isDiagramClass_returnArch_pos_neg {h₀ h₁ : ℝ} (hh : 1 / 2 < |h₀ - h₁|) :
    IsDiagramClass halfPlaneOrientation R r (returnArch h₀ h₁ hh 1 (-1))
      (((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) :=
  (isDiagramClass_returnArch_iff hh 1 (-1)).2 (mk_returnTangle_pos_neg R r).symm

/-- **Value.**  The class of the diagram with one trivial arc whose two ends have the same state
is zero. -/
theorem isDiagramClass_returnArch_same {h₀ h₁ : ℝ} (hh : 1 / 2 < |h₀ - h₁|) (μ : ℤˣ) :
    IsDiagramClass halfPlaneOrientation R r (returnArch h₀ h₁ hh μ μ) 0 :=
  (isDiagramClass_returnArch_iff hh μ μ).2 (mk_returnTangle_eq_zero R r μ).symm

/-- **Value.**  The class of the diagram with one trivial arc whose later end has the state `-`
and whose earlier end has the state `+` is `-q^(-5/2) = -r⁻⁵` times the class of the empty
diagram. -/
theorem isDiagramClass_returnArch_neg_pos {h₀ h₁ : ℝ} (hh : 1 / 2 < |h₀ - h₁|) :
    IsDiagramClass halfPlaneOrientation R r (returnArch h₀ h₁ hh (-1) 1)
      (-((((r ^ 5)⁻¹ : Rˣ) : R) •
        StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ))) :=
  (isDiagramClass_returnArch_iff hh (-1) 1).2 (mk_returnTangle_neg_pos R r).symm

/-- **The class of a diagram is not the class of the tangle that draws it.**  Over the field
with nine elements `𝔽₃[i]`, at its unit `i`, the trivial arc with the states `+` and `-` whose
ends are in the negative order, the end over `(0, -1)` at the height `0` and the end over
`(0, 1)` at the height `1`, stands in diagram position, but its own class is not the class
`[D, s]` of its diagram: the convention takes the heights in the positive order. -/
theorem not_isDiagramClass_returnArch_self :
    (returnArch 0 1 (by norm_num) (1 : ℤˣ) (-1)).IsInDiagramPosition ∧
      ¬ IsDiagramClass halfPlaneOrientation F9 F9.i (returnArch 0 1 (by norm_num) 1 (-1))
        (StatedSkein.mk halfPlaneOrientation F9 F9.i (returnArch 0 1 (by norm_num) 1 (-1))) :=
  ⟨isInDiagramPosition_returnArch _ 1 (-1),
    fun h => StatedSkein.mk_returnArch_ne ((isDiagramClass_returnArch_iff _ 1 (-1)).1 h)⟩

/-- **The class of a diagram depends on its states.**  Over the field with nine elements, the
class of the diagram with one trivial arc and the states `+` and `-` is not the class of the
same diagram with the state `+` at both ends: the first is `i⁻¹` times the class of the empty
diagram, which is not zero, and the second is zero. -/
theorem isDiagramClass_returnArch_ne {h₀ h₁ : ℝ} (hh : 1 / 2 < |h₀ - h₁|)
    {x y : StatedSkein halfPlaneOrientation F9 F9.i}
    (hx : IsDiagramClass halfPlaneOrientation F9 F9.i (returnArch h₀ h₁ hh 1 (-1)) x)
    (hy : IsDiagramClass halfPlaneOrientation F9 F9.i (returnArch h₀ h₁ hh 1 1) y) : x ≠ y := by
  rw [isDiagramClass_unique hx (isDiagramClass_returnArch_pos_neg hh),
    isDiagramClass_unique hy (isDiagramClass_returnArch_same hh 1)]
  intro h0
  have h1 := congrArg (fun z => ((F9.i : F9ˣ) : F9) • z) h0
  simp only [smul_smul, Units.mul_inv, one_smul, smul_zero] at h1
  exact StatedSanity.mk_empty_ne_zero_halfPlane F9.three_eq_zero F9.i_sq h1

/-! #### Two crossing arcs -/

/-- **The class of the diagram of two crossing arcs.**  The tangle of the two crossing arches of
the half-plane, with any states on its four ends, stands in diagram position and is positively
ordered, so the class of its diagram is its own class. -/
theorem isDiagramClass_archPair_iff (σ : Fin 2 → Bool → ℤˣ) :
    IsDiagramClass halfPlaneOrientation R r (ArchPair.tangle σ) x ↔
      x = StatedSkein.mk halfPlaneOrientation R r (ArchPair.tangle σ) :=
  isDiagramClass_iff_of_isPositivelyOrdered boundaryPrecedes_or_of_mem_boundary
    (ArchPair.isInDiagramPosition_tangle σ) (ArchPair.isPositivelyOrdered_tangle σ)

/-- **The stated diagram shows which strand is the upper one.**  In the tangle of the two
crossing arches the first arch passes over the second: over the crossing point its band is
around the height `7` and the band of the second arch around the height `5`.  A stated tangle
`T` whose bands stand over the same two arches at heights `η'`, with the band of the second arch
above the band of the first over the crossing point, is not a lift of the diagram of this
tangle, although it has the same projection: the crossing is switched. -/
theorem not_isLift_archPair_of_switched (σ : Fin 2 → Bool → ℤˣ)
    {T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)} {η' : Fin 2 → ℝ → ℝ}
    (hη' : ∀ j, Continuous (η' j))
    (hT : ∀ p, p ∈ T.1.1 ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, p.1 = ArchPair.curve j t ∧ |p.2 - η' j t| ≤ 1 / 2)
    (hswitch : η' 0 (5 / 8) + 1 ≤ η' 1 (3 / 8)) :
    ¬ IsDiagramClass.IsLift halfPlaneOrientation (ArchPair.tangle σ) T := by
  rintro ⟨-, ⟨f, hf, hfpos, hfT, -⟩, -⟩
  have key := ArchPair.abs_sub_le_of_forall_exists (η := ArchPair.height) (η' := η')
    (fun j => by unfold ArchPair.height; fun_prop) hη' hf.continuous
    (fun j t ht => by
      have hmem : (ArchPair.curve j t, ArchPair.height j t) ∈ (ArchPair.tangle σ).1.1 :=
        (ArchPair.mem_tangle_iff σ _).2 ⟨j, t, ht, rfl, by simp⟩
      have himg : (ArchPair.curve j t, f (ArchPair.curve j t, ArchPair.height j t)) ∈ T.1.1 := by
        rw [hfT]
        exact ⟨_, hmem, rfl⟩
      exact (hT _).1 himg)
  have h7 : ArchPair.height 0 (5 / 8) = 7 := by norm_num [ArchPair.height]
  have h5 : ArchPair.height 1 (3 / 8) = 5 := by norm_num [ArchPair.height]
  rw [h7, h5] at key
  have hlt : f (ArchPair.crossPoint, 5) < f (ArchPair.crossPoint, 7) :=
    strictMono_of_deriv_pos (hfpos ArchPair.crossPoint) (by norm_num)
  have k1 := (abs_le.1 key.1).2
  have k2 := (abs_le.1 key.2).1
  linarith

/-- **Switching the crossing changes the stated diagram.**  The stated tangle
`Skein.ArchPair.mirror σ` stands over the two crossing arches with the same states as
`Skein.ArchPair.tangle σ`, but in it the second arch passes over the first.  The two tangles
have the same projection to the half-plane, and yet the first is not a lift of the diagram of
the second. -/
theorem not_isLift_mirror (σ : Fin 2 → Bool → ℤˣ) :
    Prod.fst '' (ArchPair.mirror σ).1.1 = Prod.fst '' (ArchPair.tangle σ).1.1 ∧
      ¬ IsDiagramClass.IsLift halfPlaneOrientation (ArchPair.tangle σ) (ArchPair.mirror σ) :=
  ⟨ArchPair.fst_image_mirror σ, not_isLift_archPair_of_switched σ
    (fun j => by unfold ArchPair.mirrorHeight; fun_prop) (ArchPair.mem_mirror_iff σ)
    (by norm_num [ArchPair.mirrorHeight])⟩

/-! #### A tangle that is not in diagram position -/

/-- **A tangle that draws no diagram has no class of a diagram.**  The teardrop tangle of the
half-plane leaves the boundary point `(0, 0)` and comes back to it: its projection has a double
point on the boundary, it does not stand in diagram position, and no element of the stated
skein module is the class of its diagram. -/
theorem not_isDiagramClass_teardrop (ε₀ ε₁ : ℤˣ) :
    ¬ IsDiagramClass halfPlaneOrientation R r (teardropTangle ε₀ ε₁) x :=
  fun h => not_isInDiagramPosition_teardrop ε₀ ε₁ h.1

end HalfPlane

/-! ### Diagrams of the bigon: two boundary edges -/

section Bigon

open Skein.Bigon

variable {R : Type*} [CommRing R] {r : Rˣ}
  {D : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
  {x : StatedSkein Bigon.orientation R r}

/-- **Every stated diagram of the bigon has exactly one class.**  The bigon `[0, 1] × ℝ` has two
boundary edges: the left edge, which runs downwards in the direction induced by the orientation,
and the right edge, which runs upwards.  Both are lines, so the two conditions of the convention
single out one class. -/
theorem existsUnique_isDiagramClass_bigon (hD : D.IsInDiagramPosition) :
    ∃! x : StatedSkein Bigon.orientation R r, IsDiagramClass Bigon.orientation R r D x :=
  Bigon.existsUnique_isDiagramClass hD

/-- **An arc that joins the two edges.**  The heights of ends on different boundary edges are
not compared: the arc across the bigon from the left edge at the height `h₀` to the right edge
at the height `h₁` is a lift of its own diagram whatever `h₀` and `h₁` are, and the class of its
diagram is its own class. -/
theorem isDiagramClass_stripTangle_iff (h₀ h₁ : ℝ) {w : ℝ} (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    IsDiagramClass Bigon.orientation R r (stripTangle h₀ h₁ w hw ε₀ ε₁) x ↔
      x = StatedSkein.mk Bigon.orientation R r (stripTangle h₀ h₁ w hw ε₀ ε₁) :=
  isDiagramClass_iff_of_isPositivelyOrdered Bigon.boundaryPrecedes_or_of_mem_boundary
    (isInDiagramPosition_stripTangle hw ε₀ ε₁)
    (isPositivelyOrdered_strip Bigon.orientation h₀ h₁ w hw ε₀ ε₁)

/-- **The crossing rule for diagrams of the bigon.**  Two arcs that join the two edges of the
bigon and cross once have two ends on each edge, at the heights `-1` and `1`.  The tangle is
positively ordered: on the left edge, which runs downwards, the lower end lies at the greater
height, and on the right edge, which runs upwards, the upper end does.  The class of its diagram
is `q` times the class of the diagram of its `0`-smoothing plus `q⁻¹` times the class of the
diagram of its `∞`-smoothing, with `q = r²`. -/
theorem isDiagramClass_crossTangle (σ : Fin 2 → Bool → ℤˣ)
    {y z : StatedSkein Bigon.orientation R r}
    (hy : IsDiagramClass Bigon.orientation R r (zeroTangle σ) y)
    (hz : IsDiagramClass Bigon.orientation R r (inftyTangle σ) z) :
    IsDiagramClass Bigon.orientation R r (crossTangle σ)
      (((r ^ 2 : Rˣ) : R) • y + (((r ^ 2)⁻¹ : Rˣ) : R) • z) := by
  rw [isDiagramClass_iff_of_isPositivelyOrdered Bigon.boundaryPrecedes_or_of_mem_boundary
    (isInDiagramPosition_zeroTangle σ) (isPositivelyOrdered_zeroTangle σ)] at hy
  rw [isDiagramClass_iff_of_isPositivelyOrdered Bigon.boundaryPrecedes_or_of_mem_boundary
    (isInDiagramPosition_inftyTangle σ) (isPositivelyOrdered_inftyTangle σ)] at hz
  rw [isDiagramClass_iff_of_isPositivelyOrdered Bigon.boundaryPrecedes_or_of_mem_boundary
    (isInDiagramPosition_crossTangle σ) (isPositivelyOrdered_crossTangle σ), hy, hz]
  exact (mk_skein (isSkeinTriple_crossTangle σ)).symm

end Bigon

/-! ### A diagram without lifts -/

section Annulus

open Skein.AnnulusArc

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **A diagram with two ends on a boundary circle has no class.**  The arc of the closed annulus
`[0, 1] × Circle` from the point `(0, 1)` to the point `(0, exp i)` has both ends on the boundary
circle `{0} × Circle`, on which every point comes before every other point.  The stated tangle
over this arc stands in diagram position, for all heights `h₀` and `h₁` of its ends and all
states, but a tangle over the same arc would need each of its two ends to be lower than the
other one: the diagram has no lift, and no element of the stated skein module is its class.
The boundary edges of the source are arcs; on a surface with a smooth function that increases
along the boundary every stated diagram has a class
(`existsUnique_isDiagramClass_of_increasing`). -/
theorem not_isDiagramClass_turnTangle (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ)
    (x : StatedSkein ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) R r) :
    (turnTangle h₀ h₁ hh ε₀ ε₁).IsInDiagramPosition ∧
      ¬ IsDiagramClass ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) R r
        (turnTangle h₀ h₁ hh ε₀ ε₁) x := by
  refine ⟨isInDiagramPosition_turnTangle hh ε₀ ε₁, ?_⟩
  rintro ⟨-, ⟨T, -, ⟨f, -, -, hfT, -⟩, hp⟩, -⟩
  exact not_isPositivelyOrdered_of_image_turnTangle hh ε₀ ε₁ hfT hp

end Annulus

end Skein.DiagramClassSanity
