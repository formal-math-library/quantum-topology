import Canon.Surface.TrainTrack.OrientationDoubleCover
import Canon.Lemmas.Surface.CircleThickening
import Canon.Lemmas.Surface.OrientationLift
import Canon.Lemmas.Surface.ThickeningDoubleCover

/-!
# Tests of the orientation double cover with its extension

Every thickening has such a cover, with the projections and involutions of the two covers as
parts; all of them agree over the track and are isomorphic over the thickening.
-/

namespace Surface.TrainTrack.OrientationDoubleCoverSanity

open Filter Set Topology
open scoped Manifold

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}
  (U : τ.Thickening)

/-- Value: the projection and the involution of the orientation double cover are `(x, o) ↦ x` and
the exchange of the two orientations. -/
theorem proj_involution_orientationDoubleCover :
    (∀ ξ, (orientationDoubleCover U).proj ξ = OrientationCover.proj ξ) ∧
      (∀ ξ, (orientationDoubleCover U).involution ξ = OrientationCover.involution ξ) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

open AxisTrack CircleTrack

variable {U}

/-- Property: the projection sends a tangent vector to its point and the orientation at that
point of the cover is the ray of the vector. -/
theorem proj_orientation (d : OrientationDoubleCover U) (p : τ.tangentVectors) :
    (d.proj (Quot.mk _ p) : S) = p.1.proj ∧ d.orientation (Quot.mk _ p) =
      rayOfNeZero ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1 :=
  d.proj_orientation_mk p

/-- Property: the involution of any such cover is the exchange of the two orientations, and that
of the extension moves every point and restricts to it. -/
theorem involution_spec (d : OrientationDoubleCover U) (ξ : τ.OrientationCover) :
    d.involution ξ = OrientationCover.involution ξ ∧ d.involution ξ ≠ ξ ∧
      d.involution (d.involution ξ) = ξ ∧
      d.coverInvolution (d.incl ξ) = d.incl (d.involution ξ) := by
  have hproj : ∀ η, d.proj η = OrientationCover.proj η := fun η => by
    induction η using Quot.ind with | mk p => exact Subtype.ext (d.proj_orientation_mk p).1
  have h : ∀ η, d.involution η = OrientationCover.involution η := fun η => by
    have hp : OrientationCover.proj η = OrientationCover.proj (d.involution η) := by
      rw [← hproj, ← hproj, (d.involution_spec η).1]
    refine (OrientationCover.eq_or_eq_involution hp).resolve_left fun he => ?_
    have ho := (d.involution_spec η).2
    rw [he] at ho
    exact Module.Ray.ne_neg_self _ ho
  refine ⟨h ξ, h ξ ▸ OrientationCover.involution_ne ξ, ?_, d.coverInvolution_spec.2 ξ⟩
  rw [h, h, OrientationCover.involution_involution]

/-- Property: both covers have two points over every point. -/
theorem natCard_fibres (d : OrientationDoubleCover U) (x : τ.carrier) (u : U.carrier) :
    Nat.card (d.proj ⁻¹' {x}) = 2 ∧ Nat.card (d.coverProj ⁻¹' {u}) = 2 :=
  ⟨d.isDoubleCover_proj.2 x, d.isDoubleCover_coverProj.2 u⟩

/-- Property: every extension is that of the standard double cover of the thickening, up to an
isomorphism over the thickening and over the track. -/
theorem exists_homeomorph_doubleCover (d : OrientationDoubleCover U) :
    ∃ Φ : U.DoubleCover ≃ₜ d.Cover,
      (∀ e, d.coverProj (Φ e) = Thickening.DoubleCover.proj e) ∧
      ∀ ξ, Φ (Thickening.DoubleCover.ofTrack ξ) = d.incl ξ := by
  obtain ⟨he, hp, -, hr⟩ := Thickening.DoubleCover.ofTrack_spec (U := U)
  refine d.exists_homeomorph U.DoubleCover Thickening.DoubleCover.proj
    ⟨Thickening.DoubleCover.ofTrack, he.continuous⟩ Thickening.DoubleCover.isCoveringMap_proj
    he.injective (fun ξ => ?_) hr
  induction ξ using Quot.ind with | mk p => exact (hp _).trans (d.proj_orientation_mk p).1.symm

/-- Value: over the point `(1, 0)` of the circle the vector `(0, 1)` gives the point of the cover
oriented anticlockwise, and the involution sends it to the clockwise one. -/
theorem orientation_pt_one :
    ∀ (τ : TrainTrack space) (U : τ.Thickening), τ.carrier = CircleTrack.carrier →
      ∀ d : OrientationDoubleCover U, ∃ (p : τ.tangentVectors) (hv : !₂[(0 : ℝ), 1] ≠ 0),
        ((p.1.proj : space) : Plane) = pt 1 ∧ (p.1.2 : Plane) = !₂[(0 : ℝ), 1] ∧
        d.orientation (Quot.mk _ p) = rayOfNeZero ℝ (!₂[(0 : ℝ), 1] : Plane) hv ∧
        d.orientation (d.involution (Quot.mk _ p)) = -rayOfNeZero ℝ (!₂[(0 : ℝ), 1] : Plane) hv := by
  intro τ U h d
  have hm : pt 1 ∈ space := mem_space_of_norm (by norm_num [norm_pt]) (by norm_num [norm_pt])
  let x : space := ⟨pt 1, hm⟩
  have hx : x ∈ CircleTrack.carrier := by show ‖pt 1‖ = 1; norm_num [norm_pt]
  have e : turnLeft (x : Plane) = !₂[(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [x, turnLeft, pt]
  have hv : (!₂[(0 : ℝ), 1] : Plane) ≠ 0 := fun h0 => turnLeft_ne_zero hx (e.trans h0)
  let p : τ.tangentVectors := ⟨⟨x, (!₂[(0 : ℝ), 1] : Plane)⟩, (h.symm ▸ hx : x ∈ τ.carrier), hv, by
    show (!₂[(0 : ℝ), 1] : Plane) ∈ posTangentConeAt
      (chartAt Plane x '' (τ.carrier ∩ (chartAt Plane x).source)) (chartAt Plane x x)
    rw [h, ← e]
    exact turnLeft_mem_posTangentConeAt hx⟩
  refine ⟨p, hv, rfl, rfl, (d.proj_orientation_mk p).2, ?_⟩
  exact (d.involution_spec _).2.trans (congrArg Neg.neg (d.proj_orientation_mk p).2)

/-- Value: on the circle with its annulus the point `(1, 0)` with the vector `(0, 1)` is oriented
anticlockwise in the orientation double cover, and its partner clockwise. -/
theorem orientationDoubleCover_pt_one :
    ∀ (τ : TrainTrack space) (U : τ.Thickening), τ.carrier = CircleTrack.carrier →
      ∃ (p : τ.tangentVectors) (hv : !₂[(0 : ℝ), 1] ≠ 0),
        ((p.1.proj : space) : Plane) = pt 1 ∧ (p.1.2 : Plane) = !₂[(0 : ℝ), 1] ∧
        (orientationDoubleCover U).orientation (Quot.mk _ p) =
          rayOfNeZero ℝ (!₂[(0 : ℝ), 1] : Plane) hv ∧
        (orientationDoubleCover U).orientation ((orientationDoubleCover U).involution
          (Quot.mk _ p)) = -rayOfNeZero ℝ (!₂[(0 : ℝ), 1] : Plane) hv :=
  fun τ U h => orientation_pt_one τ U h _

/-- Property: the involution reverses the canonical orientation, and the involution of the
extension moves every point within its fibre, is an involution, and restricts to the former. -/
theorem orientationDoubleCover_involution (ξ : τ.OrientationCover)
    (e : (orientationDoubleCover U).Cover) :
    (orientationDoubleCover U).orientation ((orientationDoubleCover U).involution ξ) =
        -(orientationDoubleCover U).orientation ξ ∧
      (orientationDoubleCover U).involution ξ ≠ ξ ∧
      (orientationDoubleCover U).coverInvolution e ≠ e ∧
      (orientationDoubleCover U).coverProj ((orientationDoubleCover U).coverInvolution e) =
        (orientationDoubleCover U).coverProj e ∧
      (orientationDoubleCover U).coverInvolution
          ((orientationDoubleCover U).coverInvolution e) = e ∧
      (orientationDoubleCover U).coverInvolution ((orientationDoubleCover U).incl ξ) =
        (orientationDoubleCover U).incl ((orientationDoubleCover U).involution ξ) :=
  ⟨((orientationDoubleCover U).involution_spec ξ).2, (involution_spec _ ξ).2.1,
    ((orientationDoubleCover U).coverInvolution_spec.1 e).2,
    ((orientationDoubleCover U).coverInvolution_spec.1 e).1,
    Thickening.DoubleCover.involution_involution e, (involution_spec _ ξ).2.2.2⟩

/-- Property: `τ̂ → τ` and `Û → U` are coverings with two points over every point, and over the
track `Û` is `τ̂`. -/
theorem orientationDoubleCover_coverings (x : τ.carrier) (u : U.carrier) :
    IsCoveringMap (orientationDoubleCover U).proj ∧
      IsCoveringMap (orientationDoubleCover U).coverProj ∧
      Nat.card ((orientationDoubleCover U).proj ⁻¹' {x}) = 2 ∧
      Nat.card ((orientationDoubleCover U).coverProj ⁻¹' {u}) = 2 ∧
      range (orientationDoubleCover U).incl =
        {e | ((orientationDoubleCover U).coverProj e : S) ∈ τ.carrier} :=
  ⟨(orientationDoubleCover U).isDoubleCover_proj.1,
    (orientationDoubleCover U).isDoubleCover_coverProj.1, (natCard_fibres _ x u).1,
    (natCard_fibres _ x u).2, (orientationDoubleCover U).incl_spec.2.2⟩

/-- Property: the choice of the retraction does not matter: the extension of every orientation
double cover is isomorphic to the constructed one over the thickening and over the track. -/
theorem exists_homeomorph_orientationDoubleCover (d : OrientationDoubleCover U) :
    ∃ Φ : (orientationDoubleCover U).Cover ≃ₜ d.Cover,
      (∀ e, d.coverProj (Φ e) = (orientationDoubleCover U).coverProj e) ∧
      ∀ ξ, Φ ((orientationDoubleCover U).incl ξ) = d.incl ξ :=
  exists_homeomorph_doubleCover d

/-- Example: the circle with its annulus has a thickening and so an orientation double cover,
whose two orientations at a point are exchanged. -/
theorem exists_circle : ∃ (τ : TrainTrack space) (U : τ.Thickening) (ξ : τ.OrientationCover),
      τ.carrier = CircleTrack.carrier ∧ (orientationDoubleCover U).involution ξ ≠ ξ := by
  obtain ⟨τ, hτ, -⟩ := CircleTrack.exists_trainTrack
  obtain ⟨U, hU⟩ := CircleTrack.exists_thickening τ hτ
  obtain ⟨a, ha⟩ := CircleTrack.exists_mem_annulus_inter (σ := 1) (Or.inl rfl)
  obtain ⟨p, -⟩ := Thickening.DoubleCover.proj_surjective
    (U := U) ⟨a, by rw [hU]; exact ha.1⟩
  exact ⟨τ, U, p.1.2, hτ, (involution_spec _ p.1.2).2.1⟩

end Surface.TrainTrack.OrientationDoubleCoverSanity
