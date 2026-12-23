/-
Tests for the presentations of Seifert manifolds over the sphere.
-/
import Canon.Lemmas.Links3.Seifert.TubeSign
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Manifold.Orientation.LocalSign.Sanity
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.SeifertManifold.Sanity
import Canon.Published3.Seifert.Presentation

/-!
# Tests for `Published3.SeifertPresentation`

* Link: an oriented 3-manifold has a presentation with the slopes `r₀, …, r_{n+1}`, for its
  orientation or for the opposite one, exactly when it is the Seifert manifold
  `M(0, 0; r₀, …, r_{n+1})` of the library (`isSeifertManifold_iff`).
* Examples: the three-sphere has a presentation with fibres of multiplicity 2 and 3
  (`exists_threeSphere`), also with a third solid torus around a regular fibre
  (`exists_threeSphere_pants`), but none with the slopes `0, 0` (`isEmpty_threeSphere`).
* Properties: the inclusions of the solid tori preserve orientation (`tube_hasLocalSign`), the
  rotation of the fibres extends to the solid tori (`tube_rotate`), and the pieces determine the
  orientation (`bundle_ne`).
-/

namespace Published3

open Set Topology Manifold3 Metric
open scoped Manifold

/-- The Seifert manifold `M(0, 0; r₀, …, r_{n+1})` with at least two slopes is the Dehn filling of
the product of a sphere with `n + 2` holes and the circle. -/
theorem isSeifertManifold_ofFn_iff {M : Type*} [TopologicalSpace M] {n : ℕ} (r : Fin (n + 2) → ℚ) :
    IsSeifertManifold 0 0 (List.ofFn r) M ↔
      ∃ j : holedAnnulus n × Circle → M, IsDehnFillingVia j (boundaryTorus n)
        fun i u => (boundaryCircle n i (u ^ ((r i).den : ℤ)), u ^ (r i).num) := by
  have hr : ∀ i : Fin (n + 2), (List.ofFn r).getD i 0 = r i := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
  have key : ∀ (k m : ℕ) (hkm : k + 2 ≤ m + 2), k = n → m = n →
      (IsDehnFilling (holedAnnulus m × Circle)
        (fun i : Fin (k + 2) => boundaryTorus m (i.castLE hkm))
        (fun i => slopeCurve (boundaryCircle m (i.castLE hkm)) ((List.ofFn r).getD i 0)) M ↔
      ∃ j : holedAnnulus n × Circle → M, IsDehnFillingVia j (boundaryTorus n)
        fun i u => (boundaryCircle n i (u ^ ((r i).den : ℤ)), u ^ (r i).num)) := by
    intro k m hkm hk hm
    subst hk hm
    have h1 : (fun (i : Fin (m + 2)) u =>
        (boundaryCircle m i (u ^ ((r i).den : ℤ)), u ^ (r i).num)) =
          fun i : Fin (m + 2) => slopeCurve (boundaryCircle m (i.castLE hkm))
            ((List.ofFn r).getD i 0) := by
      funext i u
      rw [hr, slopeCurve, zpow_natCast]
      rfl
    rw [h1]
    refine ⟨fun h => h.2.2, fun ⟨j, hj⟩ => hj.isDehnFilling_of_subset_boundary
      (isTopologicalManifold_holedAnnulus_prod_circle _) fun i => ?_⟩
    rw [boundary_eq_iUnion_boundaryTorus]
    exact subset_iUnion _ i
  refine (isSeifertManifold_genus_zero_iff 0 _ M).trans (key _ _ _ (by simp) ?_)
  rw [List.length_ofFn]
  show 0 + (n + 2 - 2) + 0 = n
  omega

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {n : ℕ}

/-- Link. An oriented 3-manifold is the Seifert manifold `M(0, 0; r₀, …, r_{n+1})` exactly when it
has a presentation with these slopes, for its orientation or for the opposite one. -/
theorem isSeifertManifold_iff (o : Manifold.Orientation (𝓡 3) M) (r : Fin (n + 2) → ℚ) :
    IsSeifertManifold 0 0 (List.ofFn r) M ↔
      Nonempty (SeifertPresentation o (fun i => (r i).num) fun i => (r i).den) ∨
        Nonempty (SeifertPresentation (-o) (fun i => (r i).num) fun i => (r i).den) := by
  rw [isSeifertManifold_ofFn_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hab : ∀ i, ∃ a b : ℤ, (r i).num * b - (r i).den * a = 1 := fun i => by
      obtain ⟨b, a, h⟩ := (r i).isCoprime_num_den
      exact ⟨-a, b, by linarith⟩
    choose a b hdet using hab
    obtain ⟨g, hg, hg'⟩ := exists_linear_tubes (a := a) (b := b)
      (fun i => by rw [hdet]; exact isUnit_one) hj
    obtain ⟨f, hf, hs⟩ := exists_positive_bundle o hg.1.continuous hg.1.injective
    exact hs.imp (fun h => ⟨⟨j, g, a, b, hdet, hg, hg', f, hf, h⟩⟩)
      fun h => ⟨⟨j, g, a, b, hdet, hg, hg', f, hf, h⟩⟩
  · rintro (⟨⟨P⟩⟩ | ⟨⟨P⟩⟩)
    exacts [⟨P.bundle, P.tube, P.isDehnFillingGluing⟩, ⟨P.bundle, P.tube, P.isDehnFillingGluing⟩]

/-- The numerators and denominators of the slopes `1/2`, `0` and `-1/3`. -/
private theorem num_den_slopes (i : Fin 3) : (![1 / 2, 0, -1 / 3] i : ℚ).num = ![1, 0, -1] i ∧
    ((![1 / 2, 0, -1 / 3] i : ℚ).den : ℤ) = ![2, 1, 3] i := by
  have h : (1 / 2 : ℚ).num = 1 ∧ (1 / 2 : ℚ).den = 2 ∧ (-1 / 3 : ℚ).num = -1 ∧
      (-1 / 3 : ℚ).den = 3 := by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := h
  fin_cases i
  exacts [⟨h1, congrArg Nat.cast h2⟩, ⟨rfl, rfl⟩, ⟨h3, congrArg Nat.cast h4⟩]

/-- Example. The three-sphere has a presentation with the slopes `1/2` and `-1/3`: two exceptional
fibres, of multiplicity 2 and 3. -/
theorem exists_threeSphere :
    ∃ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Nonempty (SeifertPresentation o ![1, -1] ![2, 3]) := by
  have h := (isSeifertManifold_iff (Manifold.sphereOrientation 3) ![1 / 2, -1 / 3]).1
    isSeifertManifold_zero_half_neg_third_sphere
  have e : (fun i => (![1 / 2, -1 / 3] i : ℚ).num) = ![1, -1] ∧
      (fun i => ((![1 / 2, -1 / 3] i : ℚ).den : ℤ)) = ![2, 3] := by
    constructor <;> funext i <;> fin_cases i
    exacts [(num_den_slopes 0).1, (num_den_slopes 2).1, (num_den_slopes 0).2, (num_den_slopes 2).2]
  rw [e.1, e.2] at h
  exact h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

/-- Example. The three-sphere is also made of a pair of pants times the circle and three solid tori
with the slopes `1/2`, `0` and `-1/3`; the second solid torus surrounds a regular fibre. -/
theorem exists_threeSphere_pants :
    ∃ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Nonempty (SeifertPresentation o ![1, 0, -1] ![2, 1, 3]) := by
  have h := (isSeifertManifold_iff (Manifold.sphereOrientation 3) ![1 / 2, 0, -1 / 3]).1
    isSeifertManifold_half_zero_neg_third_sphere
  rw [show (fun i => (![1 / 2, 0, -1 / 3] i : ℚ).num) = ![1, 0, -1] from
      funext fun i => (num_den_slopes i).1,
    show (fun i => ((![1 / 2, 0, -1 / 3] i : ℚ).den : ℤ)) = ![2, 1, 3] from
      funext fun i => (num_den_slopes i).2] at h
  exact h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

/-- Non-example. The three-sphere has no presentation with the slopes `0` and `0`, which belong to
the product of a sphere and the circle. -/
theorem isEmpty_threeSphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsEmpty (SeifertPresentation o ![0, 0] ![1, 1]) := by
  refine ⟨fun P => ?_⟩
  have h := (isSeifertManifold_iff o (![0, 0] : Fin 2 → ℚ)).2 (Or.inl ?_)
  · rcases (isSeifertManifold_zero_sphere_iff 0 0).1 h with h | h <;> norm_num at h
  · rw [show (fun i => (![0, 0] i : ℚ).num) = ![0, 0] by funext i; fin_cases i <;> rfl,
      show (fun i => ((![0, 0] i : ℚ).den : ℤ)) = ![1, 1] by funext i; fin_cases i <;> rfl]
    exact ⟨P⟩

variable {o : Manifold.Orientation (𝓡 3) M} {α β : Fin (n + 2) → ℤ}

/-- Property. The rotation of the fibres by `θ` is, on the boundary of the `i`-th solid torus, the
rotation by `θ ^ b_i` along the meridian and by `θ ^ (-β_i)` along the core: so it extends to the
solid torus, and the core is an orbit of order `|β_i|`. -/
theorem tube_rotate (P : SeifertPresentation o α β) (i : Fin (n + 2)) (θ u w : Circle)
    (h : ((θ ^ P.b i * u : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1) :
    P.tube i (⟨(θ ^ P.b i * u : Circle), h⟩, θ ^ (-β i) * w) =
      P.bundle (boundaryCircle n i (u ^ β i * w ^ P.b i), θ * (u ^ α i * w ^ P.a i)) := by
  rw [P.tube_boundary]
  refine congrArg P.bundle (Prod.ext (congrArg (boundaryCircle n i) ?_) ?_) <;>
    simp only [mul_zpow, ← zpow_mul]
  · rw [mul_mul_mul_comm, ← zpow_add, show P.b i * β i + -β i * P.b i = 0 by ring, zpow_zero,
      one_mul]
  · rw [mul_mul_mul_comm, ← zpow_add,
      show P.b i * α i + -β i * P.a i = 1 by linarith [P.det_eq_one i], zpow_one]

/-- Property. The inclusions of the solid tori preserve orientation: in the coordinates
`(Re z, Im z, x)`, `w = exp (i x)`, they have the local sign `1`. -/
theorem tube_hasLocalSign (P : SeifertPresentation o α β) (i : Fin (n + 2))
    {F : EuclideanSpace ℝ (Fin 3) → M}
    (hF : ∀ y h, F y = P.tube i (⟨⟨y 0, y 1⟩, h⟩, Circle.exp (y 2))) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖(⟨y 0, y 1⟩ : ℂ)‖ < 1) : o.HasLocalSign F y 1 := by
  obtain ⟨f, hf, hs⟩ := P.isPositive
  exact hasLocalSign_tube P.isDehnFillingGluing (P.det_eq_one i) (P.tube_boundary i) hf hs hF hy

/-- Property. The pieces determine the orientation: no presentation of the manifold with the
opposite orientation has the same circle bundle. -/
theorem bundle_ne (P : SeifertPresentation o α β) {α' β' : Fin (n + 2) → ℤ}
    (P' : SeifertPresentation (-o) α' β') : P'.bundle ≠ P.bundle := by
  intro h
  obtain ⟨f, hf, hs⟩ := P.isPositive
  obtain ⟨f', hf', hs'⟩ := P'.isPositive
  let y : EuclideanSpace ℝ (Fin 3) := !₂[3 / 2, 0, 0]
  have hy : (⟨y 0, y 1⟩ : ℂ) ∈ interior (holedAnnulus n) := by
    have h1 : (⟨y 0, y 1⟩ : ℂ) = ((3 / 2 : ℝ) : ℂ) := Complex.ext rfl rfl
    have h2 : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [h1, mem_interior_holedAnnulus_iff, h2]
    refine ⟨by norm_num, fun j => ?_⟩
    have h3 := norm_sub_norm_le ((3 / 2 : ℝ) : ℂ) (holeCentre n j)
    rw [h2] at h3
    linarith [(norm_holeCentre_bounds n j).2, HoledAnnulus.radius_le j]
  have hfy : f' =ᶠ[𝓝 y] f := by
    filter_upwards [(isOpen_interior.preimage continuous_complex_mk).mem_nhds hy] with z hz
    rw [hf z (interior_subset hz), hf' z (interior_subset hz), h]
  have h1 := (Manifold.LocalSignSanity.hasLocalSign_neg o f y 1).1 ((hs' y hy).congr hfy)
  have h2 := Manifold.LocalSignSanity.hasLocalSign_unique_any h1 (hs y hy)
  norm_num at h2

end Published3
