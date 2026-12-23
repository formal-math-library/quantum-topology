/-
Tests for ambient isotopy of maps.
-/
import Canon.Published2.CurveIsotopy.Rel
import Canon.Published2.MapIsotopy
import Canon.Knot.Ambient
import Canon.Knot.OrientedAmbient
import Canon.Knot.SmoothAmbient
import Canon.Topology.Isotopy

/-!
# Tests for `Published2.MapIsotopy.AmbientlyIsotopicRel`

* It is an equivalence relation.
* Without a fixed set it says that a homeomorphism isotopic to the identity carries `f` to `g`; the
  images are then ambient isotopic as subsets, and smoothly ambient isotopic maps are related.
* The smooth ambient isotopies, and those of curves relative to a subset, are isotopies in this sense.
* Two collars of the boundary of the half plane are ambiently isotopic relative to the boundary, but
  not by an isotopy with compact support.
* A parametrised round circle in space is ambiently isotopic to the same circle run through from
  another starting point and to any translate of it, relative to no point.
* On the line two points cannot be exchanged; relative to a point its image does not move.
-/

namespace Published2.MapIsotopySanity

open Published2.MapIsotopy
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace Y] {Z : Set X} {f g k : X → Y}

/-- Every map is ambiently isotopic to itself. -/
theorem refl (Z : Set X) (f : X → Y) : AmbientlyIsotopicRel Z f f :=
  ⟨fun _ => Homeomorph.refl Y, continuous_snd, rfl, fun _ _ _ => rfl, rfl⟩

/-- The relation is symmetric. -/
theorem symm (h : AmbientlyIsotopicRel Z f g) : AmbientlyIsotopicRel Z g f := by
  obtain ⟨H, hc, h0, hZ, h1⟩ := h
  have hg : ∀ z ∈ Z, (H 1).symm (g z) = f z := fun z _ => by
    rw [← h1]
    exact (H 1).symm_apply_apply (f z)
  have hgz : ∀ z ∈ Z, g z = f z := fun z hz => by
    rw [← h1]
    exact hZ 1 z hz
  refine ⟨fun t => (H 1).symm.trans (H (σ t)), ?_, ?_, fun t z hz => ?_, ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((H 1).symm.continuous.comp continuous_snd))
  · ext y
    simp
  · show H (σ t) ((H 1).symm (g z)) = g z
    rw [hg z hz, hZ _ z hz, hgz z hz]
  · funext x
    show H (σ 1) ((H 1).symm (g x)) = f x
    rw [unitInterval.symm_one, h0, ← h1]
    exact (H 1).symm_apply_apply (f x)

/-- The relation is transitive. -/
theorem trans (h : AmbientlyIsotopicRel Z f g) (h' : AmbientlyIsotopicRel Z g k) :
    AmbientlyIsotopicRel Z f k := by
  obtain ⟨H, hc, h0, hZ, h1⟩ := h
  obtain ⟨H', hc', h0', hZ', h1'⟩ := h'
  refine ⟨fun t => (H t).trans (H' t), hc'.comp (continuous_fst.prodMk hc), ?_, fun t z hz => ?_, ?_⟩
  · show (H 0).trans (H' 0) = _
    rw [h0, h0']
    rfl
  · have hgz : g z = f z := by
      rw [← h1]
      exact hZ 1 z hz
    show H' t (H t (f z)) = f z
    rw [hZ t z hz, ← hgz]
    exact hZ' t z hz
  · rw [← h1', ← h1]
    rfl

/-- Without a fixed set the relation says that a homeomorphism isotopic to the identity carries `f`
to `g`, point by point. -/
theorem empty_iff : AmbientlyIsotopicRel ∅ f g ↔
    ∃ h : Y ≃ₜ Y, (Homeomorph.refl Y).IsotopicB h ∧ h ∘ f = g := by
  constructor
  · rintro ⟨H, hc, h0, -, h1⟩
    refine ⟨H 1, ⟨⟨⟨⟨fun p => H p.1 p.2, hc⟩, fun y => ?_, fun y => rfl⟩, fun t => ?_⟩⟩, h1⟩
    · show H 0 y = y
      rw [h0]
      rfl
    · exact (H t).isHomeomorph
  · rintro ⟨h, ⟨F⟩, rfl⟩
    have hF : ∀ t, IsHomeomorph fun y => F (t, y) := F.prop
    refine ⟨fun t => (hF t).homeomorph, F.continuous, ?_, fun _ z hz => hz.elim, ?_⟩
    · ext y
      exact F.apply_zero y
    · funext x
      exact F.apply_one (f x)

/-- The images of ambiently isotopic maps are ambient isotopic as subsets. -/
theorem ambientIsotopic_range (h : AmbientlyIsotopicRel Z f g) :
    Knot.AmbientIsotopic (Set.range f) (Set.range g) := by
  obtain ⟨H, hc, h0, -, rfl⟩ := h
  exact ⟨H, hc, h0, (Set.range_comp _ _).symm⟩

/-- Two parametrised knots are ambient isotopic as oriented knots when the one is ambiently isotopic
to the other, run through with another parameter that is homotopic to the given one. -/
theorem orientedAmbientIsotopic_iff {γ γ' : Circle → Y} : Knot.OrientedAmbientIsotopic γ γ' ↔
    ∃ θ : Circle ≃ₜ Circle, (θ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) ∧
      AmbientlyIsotopicRel ∅ γ (γ' ∘ θ) := by
  simp only [empty_iff]
  constructor
  · rintro ⟨g, θ, hg, hθ, h⟩
    exact ⟨θ, hθ, g, hg, funext h⟩
  · rintro ⟨θ, hθ, g, hg, h⟩
    exact ⟨g, θ, hg, hθ, congrFun h⟩

open scoped Manifold ContDiff in
/-- Smoothly ambient isotopic maps are ambiently isotopic. -/
theorem of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H Y]
    (h : Knot.SmoothAmbientIsotopic J f g) : AmbientlyIsotopicRel ∅ f g := by
  obtain ⟨-, -, ψ, hψ, h0, h1⟩ := h
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, fun _ z hz => hz.elim, h1⟩
  · exact hψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · ext y
    show ψ 0 y = y
    rw [h0]
    rfl

section Smooth

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [ChartedSpace H Y]

/-- Maps that an ambient isotopy of a manifold, fixed on the image of `Z`, carries to each other are
ambiently isotopic relative to `Z`. -/
theorem of_ambientIsotopy (F : AmbientIsotopy J Y) (hZ : ∀ t, ∀ z ∈ Z, F.stage t (f z) = f z) :
    AmbientlyIsotopicRel Z f (F.stage 1 ∘ f) := by
  refine ⟨fun t => (F.stage t).toHomeomorph, ?_, ?_, fun t => hZ t, rfl⟩
  · exact continuous_snd.comp (F.track.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · ext y
    exact congrArg Prod.snd (F.track_zero y)

/-- A curve that is isotopic, relative to marked points, to the image of `f` is the image of a map
that is ambiently isotopic to `f` relative to the preimage of the marked points. -/
theorem of_isotopicRel {P T : Set Y} (h : CurveIsotopy.IsotopicRel J P (Set.range f) T) :
    ∃ g, Set.range g = T ∧ AmbientlyIsotopicRel (f ⁻¹' P) f g := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨_, Set.range_comp _ _, of_ambientIsotopy J F fun t z hz => hF t _ hz⟩

end Smooth

/-- Relative to the whole source only equal maps are related. -/
theorem univ_iff : AmbientlyIsotopicRel Set.univ f g ↔ f = g := by
  refine ⟨?_, fun h => h ▸ refl _ _⟩
  rintro ⟨H, -, -, hZ, rfl⟩
  exact funext fun x => (hZ 1 x trivial).symm

/-- On the set `Z` the two maps agree. -/
theorem eq_of_mem (h : AmbientlyIsotopicRel Z f g) {z : X} (hz : z ∈ Z) : g z = f z := by
  obtain ⟨H, -, -, hZ, rfl⟩ := h
  exact hZ 1 z hz

/-- Relative to its point, the constant map at `1` is not ambiently isotopic to the one at `-1`. -/
theorem not_const : ¬ AmbientlyIsotopicRel Set.univ (fun _ : Unit => (1 : ℂ)) fun _ => -1 := by
  intro h
  have := eq_of_mem h (Set.mem_univ ())
  norm_num at this

/-! ### Collars of the half plane -/

/-- Two collars of the boundary of the half plane, `(x, s) ↦ (x, s)` and `(x, s) ↦ (x, 2 s)`, are
ambiently isotopic relative to the boundary. -/
theorem collar : AmbientlyIsotopicRel {p : ℝ × unitInterval | p.2 = 0}
    (fun p => (p.1, unitInterval.toNNReal p.2))
    fun p => (p.1, 2 * unitInterval.toNNReal p.2) := by
  refine ⟨fun t => (Homeomorph.refl ℝ).prodCongr
    (Homeomorph.mulLeft₀ (1 + unitInterval.toNNReal t) (by positivity)), ?_, ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × (ℝ × NNReal) =>
      (p.2.1, (1 + unitInterval.toNNReal p.1) * p.2.2)
    fun_prop
  · ext p <;> simp
  · rintro t ⟨x, s⟩ rfl
    simp
  · funext p
    simp [one_add_one_eq_two]

/-- The boundary of the half plane is not compact, and an isotopy that carries the first of these
collars to the second moves points outside every compact set. -/
theorem collar_moves {h : ℝ × NNReal → ℝ × NNReal}
    (hh : ∀ p : ℝ × unitInterval,
      h (p.1, unitInterval.toNNReal p.2) = (p.1, 2 * unitInterval.toNNReal p.2))
    {K : Set (ℝ × NNReal)} (hK : IsCompact K) : ∃ y ∉ K, h y ≠ y := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem (Prod.fst '' K)).1 fun h' =>
    noncompact_univ ℝ (h' ▸ hK.image continuous_fst)
  refine ⟨(x, unitInterval.toNNReal 1), fun h' => hx ⟨_, h', rfl⟩, fun h' => ?_⟩
  have := congrArg Prod.snd ((hh (x, 1)).symm.trans h')
  simp at this

/-! ### Translations and rotations -/

/-- A map into a normed space is ambiently isotopic to its translates. -/
theorem translate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) (v : V) :
    AmbientlyIsotopicRel ∅ f fun x => f x + v :=
  ⟨fun t => Homeomorph.addRight ((t : ℝ) • v), by
      show Continuous fun p : unitInterval × V => p.2 + (p.1 : ℝ) • v
      fun_prop, by
      ext y
      simp, fun _ z hz => hz.elim, funext fun x => by
      show f x + ((1 : unitInterval) : ℝ) • v = f x + v
      simp⟩

/-- The round circle is ambiently isotopic to the same circle with another starting point. -/
theorem rotate (a : ℝ) :
    AmbientlyIsotopicRel ∅ (fun z : Circle => (z : ℂ)) fun z => (Circle.exp a * z : ℂ) :=
  ⟨fun t => Homeomorph.mulLeft₀ (Circle.exp (t * a) : ℂ) (Circle.coe_ne_zero _), by
      show Continuous fun p : unitInterval × ℂ => (Circle.exp (p.1 * a) : ℂ) * p.2
      fun_prop, by
      ext y
      simp, fun _ z hz => hz.elim, funext fun z => by simp⟩

/-- Two points of the line cannot be exchanged. -/
theorem not_exchange : ¬ AmbientlyIsotopicRel ∅ (fun b : Bool => if b then (1 : ℝ) else 0)
    fun b : Bool => if b then (0 : ℝ) else 1 := by
  rintro ⟨H, hc, h0, -, h1⟩
  have hd : Continuous fun t : unitInterval => H t 1 - H t 0 :=
    (hc.comp (continuous_id.prodMk continuous_const)).sub
      (hc.comp (continuous_id.prodMk continuous_const))
  have e0 : H 0 1 - H 0 0 = 1 := by
    rw [h0]
    simp
  have e1 : H 1 1 - H 1 0 = -1 := by
    have a := congrFun h1 true
    have b := congrFun h1 false
    simp only [Function.comp_apply, if_true, Bool.false_eq_true, if_false] at a b
    rw [a, b]
    norm_num
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hd ⟨1, e1.le.trans (by norm_num)⟩
    ⟨0, (by norm_num : (0 : ℝ) ≤ 1).trans e0.ge⟩
  exact one_ne_zero ((H t).injective (sub_eq_zero.1 ht))

end Published2.MapIsotopySanity
