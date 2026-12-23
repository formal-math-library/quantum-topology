/-
Tests for `Canon.Topology.MappingCylinder`.
-/
import Canon.Topology.MappingCylinder
import Canon.Lemmas.Topology.MappingCylinder
import Canon.Surface.MappingClassGroup
import Canon.Topology.Homotopy.MappingCone
import Canon.Topology.Homotopy.NDRPair
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for the mapping cylinder

* The gluing on the smallest example, the exchange of two points: the point `(1, x)` of the
  cylinder is the point `f x` of the target, and no other point of the target; the bottom end
  does not meet the target; the target is not collapsed.
* The topology: the cylinder maps continuously, the target is a closed point for a one-point
  space, and a map out of the mapping cylinder is continuous exactly when it is so on the
  cylinder and on the target.
* The points, in general: when two points of the mapping cylinder agree.
* The source's case: the mapping cylinder of a homeomorphism of a surface is the cylinder over
  the surface with its end at `1` marked by the homeomorphism; it is compact and Hausdorff when
  the surface is; two representatives of one mapping class of a compact surface have the same
  mapping cylinder, by a homeomorphism that is the identity on both ends.
* The example of the source: the elliptic involution of the torus.
* The other forms in the library: the attaching space of the cylinder along its end at `1`, and
  the cylinder glued along its end at `0`.
-/

namespace MappingCylinderSanity

open MappingCylinder Function
open scoped Manifold ContDiff

universe u v w

/-! ### The gluing, for the exchange of two points -/

/-- The point `(1, true)` of the cylinder is glued to the image `false` of `true`. -/
theorem glue_not :
    (Quot.mk _ (Sum.inl (1, true)) : MappingCylinder (not : Bool → Bool)) =
      Quot.mk _ (Sum.inr false) :=
  cyl_one not true

/-- The point `(1, true)` of the cylinder is not glued to the point `true` of the target: the
gluing is by the map, not by the identity. -/
theorem glue_ne :
    (Quot.mk _ (Sum.inl (1, true)) : MappingCylinder (not : Bool → Bool)) ≠
      Quot.mk _ (Sum.inr true) := fun h =>
  Bool.false_ne_true (cyl_eq_top_iff.1 h).2

/-- The bottom end of the cylinder is not glued to the target: the mapping cylinder is not the
target, and it is not a mapping torus. -/
theorem bottom_ne_target :
    (Quot.mk _ (Sum.inl (0, true)) : MappingCylinder (not : Bool → Bool)) ≠
      Quot.mk _ (Sum.inr false) :=
  cyl_zero_ne_top true false

/-- Two points of the target stay different in the mapping cylinder. -/
theorem target_injective :
    (Quot.mk _ (Sum.inr true) : MappingCylinder (not : Bool → Bool)) ≠
      Quot.mk _ (Sum.inr false) := fun h =>
  Bool.false_ne_true (top_injective not h).symm

/-- Two points of the cylinder below its end at `1` stay different. -/
theorem bottom_injective :
    (Quot.mk _ (Sum.inl (0, true)) : MappingCylinder (not : Bool → Bool)) ≠
      Quot.mk _ (Sum.inl (0, false)) := fun h =>
  Bool.false_ne_true (cyl_zero_injective not h).symm

/-! ### The topology -/

/-- The interval maps continuously into the mapping cylinder of a point. -/
theorem continuous_interval :
    ∃ c : unitInterval → MappingCylinder (id : Unit → Unit),
      Continuous c ∧ ∀ t, c t = Quot.mk _ (Sum.inl (t, ())) :=
  ⟨fun t => cyl id (t, ()), (continuous_cyl id).comp (by fun_prop), fun _ => rfl⟩

/-- In the mapping cylinder of a point, an interval, the target is a closed point. -/
theorem isClosed_target :
    IsClosed ({Quot.mk _ (Sum.inr ())} : Set (MappingCylinder (id : Unit → Unit))) := by
  have : T2Space (MappingCylinder (id : Unit → Unit)) :=
    (homeomorphProd (Homeomorph.refl Unit)).symm.t2Space
  exact isClosed_singleton

/-- The mapping cylinder of a point is the interval. -/
theorem nonempty_homeomorph_interval :
    Nonempty (MappingCylinder (id : Unit → Unit) ≃ₜ unitInterval) :=
  ⟨(homeomorphProd (Homeomorph.refl Unit)).trans (Homeomorph.prodPUnit unitInterval)⟩

section General

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)

/-- A map out of the mapping cylinder is continuous exactly when it is continuous on the cylinder
and on the target: the topology is the quotient topology. -/
theorem continuous_iff_of_mappingCylinder {Z : Type w} [TopologicalSpace Z]
    (g : MappingCylinder f → Z) :
    Continuous g ↔ Continuous (fun p : unitInterval × X => g (Quot.mk _ (Sum.inl p))) ∧
      Continuous fun y : Y => g (Quot.mk _ (Sum.inr y)) :=
  continuous_iff

/-- The maps out of the mapping cylinder are the pairs of a map of the cylinder and a map of the
target that agree along the gluing. -/
theorem existsUnique_map {Z : Type w} (h : unitInterval × X → Z) (k : Y → Z)
    (hk : ∀ x, h (1, x) = k (f x)) :
    ∃! g : MappingCylinder f → Z, (∀ p, g (Quot.mk _ (Sum.inl p)) = h p) ∧
      ∀ y, g (Quot.mk _ (Sum.inr y)) = k y := by
  refine ⟨lift h k hk, ⟨fun _ => rfl, fun _ => rfl⟩, fun g hg => funext fun z => ?_⟩
  induction z using ind with
  | hc p => exact hg.1 p
  | ht y => exact hg.2 y

/-! ### The points -/

/-- The gluing: the point `(1, x)` is the point `f x` of the target. -/
theorem glue (x : X) :
    (Quot.mk _ (Sum.inl (1, x)) : MappingCylinder f) = Quot.mk _ (Sum.inr (f x)) :=
  cyl_one f x

/-- A point of the cylinder is a point of the target only at the parameter `1`. -/
theorem mk_inl_eq_mk_inr_iff (t : unitInterval) (x : X) (y : Y) :
    (Quot.mk _ (Sum.inl (t, x)) : MappingCylinder f) = Quot.mk _ (Sum.inr y) ↔
      t = 1 ∧ f x = y :=
  cyl_eq_top_iff

/-- Two points of the cylinder are glued only at the parameter `1`, over points with the same
image. -/
theorem mk_inl_eq_mk_inl_iff (p q : unitInterval × X) :
    (Quot.mk _ (Sum.inl p) : MappingCylinder f) = Quot.mk _ (Sum.inl q) ↔
      p = q ∨ (p.1 = 1 ∧ q.1 = 1 ∧ f p.2 = f q.2) :=
  cyl_eq_cyl_iff

/-- The target is a subspace of the mapping cylinder of a continuous map, and a retract of
it. -/
theorem isEmbedding_target (hf : Continuous f) :
    ∃ i : Y → MappingCylinder f, Topology.IsEmbedding i ∧ ∀ y, i y = Quot.mk _ (Sum.inr y) :=
  ⟨top f, isEmbedding_top hf, fun _ => rfl⟩

/-- The mapping cylinder of a map of compact spaces is compact. -/
theorem compactSpace_mappingCylinder [CompactSpace X] [CompactSpace Y] :
    CompactSpace (MappingCylinder f) :=
  Quot.compactSpace

end General

/-! ### The mapping cylinder of a homeomorphism of a surface -/

section Homeomorph

variable {S : Type u} [TopologicalSpace S]

/-- The mapping cylinder of a homeomorphism `φ` of `S` is the cylinder over `S` with its end at
`1` marked by `φ`: the point `y` of the separate copy of `S` is the point `(1, φ⁻¹ y)`.  For a
surface `S` it is therefore a three-manifold with boundary. -/
theorem exists_homeomorph_cylinder (φ : S ≃ₜ S) :
    ∃ e : MappingCylinder φ ≃ₜ unitInterval × S,
      (∀ p, e (Quot.mk _ (Sum.inl p)) = p) ∧ ∀ y, e (Quot.mk _ (Sum.inr y)) = (1, φ.symm y) :=
  ⟨homeomorphProd φ, fun _ => rfl, fun _ => rfl⟩

/-- The mapping cylinder of a homeomorphism of a Hausdorff space is Hausdorff. -/
theorem t2Space_mappingCylinder [T2Space S] (φ : S ≃ₜ S) : T2Space (MappingCylinder φ) :=
  (homeomorphProd φ).symm.t2Space

/-- The mapping cylinder of a homeomorphism of a connected space is connected. -/
theorem connectedSpace_mappingCylinder [ConnectedSpace S] (φ : S ≃ₜ S) :
    ConnectedSpace (MappingCylinder φ) :=
  (homeomorphProd φ).symm.surjective.connectedSpace (homeomorphProd φ).symm.continuous

/-- The mapping cylinder of the identity is the cylinder, with the identity marking. -/
theorem exists_homeomorph_cylinder_refl :
    ∃ e : MappingCylinder (Homeomorph.refl S) ≃ₜ unitInterval × S,
      (∀ p, e (Quot.mk _ (Sum.inl p)) = p) ∧ ∀ y, e (Quot.mk _ (Sum.inr y)) = (1, y) :=
  ⟨homeomorphProd (Homeomorph.refl S), fun _ => rfl, fun _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- **The mapping cylinder of a mapping class.**  Two diffeomorphisms of a compact surface that
represent the same mapping class have the same mapping cylinder: there is a homeomorphism
between their mapping cylinders which is the identity on the bottom end of the cylinder and on
the separate copy of the surface. -/
theorem exists_homeomorph_of_mk_eq [CompactSpace S] [T2Space S] {f g : Surface.diffeoGroup o P}
    (h : (QuotientGroup.mk f : Surface.Mod o P) = QuotientGroup.mk g) :
    ∃ e : MappingCylinder (f : S ≃ₜ S) ≃ₜ MappingCylinder (g : S ≃ₜ S),
      (∀ x, e (Quot.mk _ (Sum.inl (0, x))) = Quot.mk _ (Sum.inl (0, x))) ∧
        ∀ y, e (Quot.mk _ (Sum.inr y)) = Quot.mk _ (Sum.inr y) := by
  obtain ⟨F, -, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  exact exists_homeomorph_of_family F hs.continuous h0 h1

end Homeomorph

/-! ### The example of the source: the elliptic involution of the torus -/

/-- The elliptic involution of the torus `S¹ × S¹`: it sends `(z, w)` to `(z⁻¹, w⁻¹)`, in
additive notation `(x, y)` to `(-x, -y)`. -/
noncomputable def ellipticInvolution : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.inv Circle)

/-- The mapping cylinder of the elliptic involution is the cylinder over the torus, with its end
at `1` marked by the involution. -/
theorem exists_homeomorph_cylinder_ellipticInvolution :
    ∃ e : MappingCylinder ellipticInvolution ≃ₜ unitInterval × (Circle × Circle),
      (∀ p, e (Quot.mk _ (Sum.inl p)) = p) ∧
        ∀ z w, e (Quot.mk _ (Sum.inr (z, w))) = (1, (z⁻¹, w⁻¹)) :=
  ⟨homeomorphProd ellipticInvolution, fun _ => rfl, fun _ _ => rfl⟩

/-- The gluing of the mapping cylinder of the elliptic involution. -/
theorem glue_ellipticInvolution (z w : Circle) :
    (Quot.mk _ (Sum.inl (1, (z, w))) : MappingCylinder ellipticInvolution) =
      Quot.mk _ (Sum.inr (z⁻¹, w⁻¹)) :=
  cyl_one ellipticInvolution (z, w)

/-- The point `(1, (z, w))` of the cylinder is the point `(z, w)` of the separate copy of the
torus only at the four fixed points of the involution. -/
theorem glue_ellipticInvolution_eq_iff (z w : Circle) :
    (Quot.mk _ (Sum.inl (1, (z, w))) : MappingCylinder ellipticInvolution) =
      Quot.mk _ (Sum.inr (z, w)) ↔ z ^ 2 = 1 ∧ w ^ 2 = 1 := by
  have key : ∀ a : Circle, a⁻¹ = a ↔ a ^ 2 = 1 := fun a => by
    rw [sq]
    exact ⟨fun h => by nth_rewrite 1 [← h]; exact inv_mul_cancel a,
      fun h => inv_eq_of_mul_eq_one_left h⟩
  rw [mk_inl_eq_mk_inr_iff]
  show (1 : unitInterval) = 1 ∧ (z⁻¹, w⁻¹) = (z, w) ↔ _
  rw [Prod.mk.injEq, key, key]
  simp

/-- The mapping cylinder of the elliptic involution is compact and Hausdorff. -/
theorem compactSpace_t2Space_ellipticInvolution :
    CompactSpace (MappingCylinder ellipticInvolution) ∧
      T2Space (MappingCylinder ellipticInvolution) :=
  ⟨Quot.compactSpace, t2Space_mappingCylinder ellipticInvolution⟩

/-! ### The other forms in the library -/

section Links

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The mapping cylinder is the attaching space of the cylinder `X × [0, 1]` to `Y` along its
end at `1`. -/
theorem nonempty_homeomorph_attachingMappingCylinder (f : C(X, Y)) :
    Nonempty (MappingCylinder f ≃ₜ f.AttachingMappingCylinder) := by
  let c₀ : C(Y, MappingCylinder f) := ⟨top f, continuous_top f⟩
  let c₁ : C(X × unitInterval, MappingCylinder f) :=
    ⟨fun q => cyl f (q.2, q.1), (continuous_cyl f).comp (by fun_prop)⟩
  have hc : ∀ x, c₁ ((⟨fun x => (x, 1), by fun_prop⟩ : C(X, X × unitInterval)) x) = c₀ (f x) :=
    fun x => cyl_one f x
  have hk : ∀ x, (AdjunctionSpace.inr (x, (1 : unitInterval)) : f.AttachingMappingCylinder) =
      AdjunctionSpace.inl (f x) := fun x => Quot.sound (AdjunctionSpace.Rel.glue x)
  refine ⟨⟨⟨lift (fun p => (AdjunctionSpace.inr (p.2, p.1) : f.AttachingMappingCylinder))
    (fun y => AdjunctionSpace.inl y) hk, AdjunctionSpace.desc c₀ c₁ hc, fun z => ?_, fun z => ?_⟩,
    ?_, (AdjunctionSpace.desc c₀ c₁ hc).continuous⟩⟩
  · induction z using ind with
    | hc p => rfl
    | ht y => rfl
  · induction z using Quot.ind with
    | mk a =>
      cases a with
      | inl y => rfl
      | inr q => rfl
  · exact continuous_lift hk (AdjunctionSpace.inr.continuous.comp (by fun_prop))
      AdjunctionSpace.inl.continuous

/-- The mapping cylinder is the cylinder `X × [0, 1]` glued to `Y` along its end at `0`, with the
interval reversed. -/
theorem nonempty_homeomorph_mappingCylinder (f : C(X, Y)) :
    Nonempty (MappingCylinder f ≃ₜ ContinuousMap.MappingCylinder f) := by
  have hk : ∀ x, (Quot.mk _ (Sum.inl (x, unitInterval.symm 1)) : ContinuousMap.MappingCylinder f) =
      Quot.mk _ (Sum.inr (f x)) := fun x => Quot.sound ⟨x, by simp, rfl⟩
  refine ⟨⟨⟨lift (fun p => Quot.mk _ (Sum.inl (p.2, unitInterval.symm p.1)))
    (fun y => Quot.mk _ (Sum.inr y)) hk,
    Quot.lift (Sum.elim (fun q => cyl f (unitInterval.symm q.2, q.1)) (top f)) ?_,
    fun z => ?_, fun z => ?_⟩, ?_, ?_⟩⟩
  · rintro _ _ ⟨x, rfl, rfl⟩
    simpa using cyl_one f x
  · induction z using ind with
    | hc p => simp [lift_cyl]
    | ht y => rfl
  · induction z using Quot.ind with
    | mk a =>
      cases a with
      | inl q => simp [lift_cyl]
      | inr y => rfl
  · exact continuous_lift hk (continuous_quot_mk.comp (continuous_inl.comp (by fun_prop)))
      (continuous_quot_mk.comp continuous_inr)
  · exact continuous_quot_lift _ (continuous_sum_dom.2
      ⟨(continuous_cyl f).comp (by fun_prop), continuous_top f⟩)

end Links

end MappingCylinderSanity
