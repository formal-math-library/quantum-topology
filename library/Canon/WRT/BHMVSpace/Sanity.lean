/-
Tests and examples for the Witten–Reshetikhin–Turaev spaces in skein form.
-/
import Canon.WRT.BHMVSpace
import Canon.WRT.HeegaardSplitting.Sanity
import Canon.Lemmas.WRT.CliffordLongitude
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.WRT.CliffordTwist
import Canon.Lemmas.WRT.HeegaardAdjoint
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Lemmas.WRT.CliffordUpperLongitude
import Canon.Lemmas.WRT.CylinderSplitting
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.MeridianRecursion
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Tests for the Witten–Reshetikhin–Turaev spaces in skein form

The tests are about the space `WRT.BHMVSpace s R A` of a Heegaard splitting `s` of the 3-sphere,
the vectors `WRT.BHMVSpace.ofLink s R A L` of the framed links of the first handlebody and the
operators `WRT.skeinOperator s R A x` of the skeins of the Heegaard surface.

* For every splitting: the Hopf pairing of two framed links is the class of their union, and it
  is the only such bilinear map; a skein represents the zero vector exactly when its pairing
  with every skein of the second handlebody vanishes; the action of the skeins of the thickened
  surface through the collar has its values on links off the collar, is the only such bilinear
  map, is compatible with stacking and has adjoints for the pairing; the operators form a
  representation of the skein algebra; the vector of the empty link is not zero.
* At a fourth root of `-1`, the first level of the theory, the space of every splitting is a
  line spanned by the vector of the empty link, and the vectors and operators of the non-empty
  framed links vanish.
* For the splitting of genus zero into two hemispheres the space is not zero.
* For the splitting of genus one along the Clifford torus: the meridian acts on the empty link
  and on the core of the first solid torus by the scalars `-(A² + A⁻²)` and `-(A⁴ + A⁻⁴)`; the
  curves of slope `(1, q)` act on the empty link as multiples of the longitude; the pairings of
  the empty link and of the core with the Chebyshev polynomials of the core of the second solid
  torus are the values `(-1)^(i+j) [(i+1)(j+1)]` of the coloured Hopf link; the space has
  dimension one at the level `2` and at least two at the levels `k ≥ 3`, and the relation
  `T_N(ρ(γ)) = -2` holds on the two vectors for the meridian `γ` and `A` of odd order `N`.
* For the same splitting, with `vₙ` the vector of the core of the first solid torus coloured by
  the Chebyshev polynomial `S_n`: the meridian has the eigenvalue `-(A^(2(n+1)) + A^(-2(n+1)))`
  on `vₙ`, for every `n`; the pairings of the vectors `vᵢ` with the coloured cores of the second
  solid torus are `(-1)^(i+j) [(i+1)(j+1)]`, for all `i` and `j`, so that for `A ^ (2 N) = 1`
  the row `N - 1` vanishes and, for odd `N`, the rows `n` and `N - 2 - n` agree; when `A²` is a
  primitive root of unity of order `M`, the vectors `vₙ` with `2 (n + 1) < M` are linearly
  independent, so the dimension is at least `(N - 1) / 2` for `A` of odd order `N` and at least
  `k - 1` at the level `k`; and `T_N(ρ(γ)) = -2` holds on every `vₙ` for the meridian `γ`.

The last section collects the main statements, for every Heegaard splitting or for every
splitting along the Clifford torus.
-/

namespace WRT

namespace BHMVSpaceSanity

open scoped Manifold ContDiff
open Skein Set HeegaardSplittingSanity
open BHMVSpace (collarAction)

noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### The pairing, the space, the action and the operators of a Heegaard splitting -/

section Splitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- Every vector of the space is represented by a skein of the first handlebody. -/
theorem mk_surjective {s : HeegaardSplitting oF g} : Function.Surjective (BHMVSpace.mk s R A) :=
  Submodule.mkQ_surjective _

/-- **The kernel**: a skein of the first handlebody lies in the kernel of the Hopf pairing
exactly when its pairing with every skein of the second handlebody vanishes. -/
theorem mem_kernel_iff {s : HeegaardSplitting oF g} (u : SkeinModule s.lowerOrientation R A) :
    u ∈ BHMVSpace.kernel s R A ↔ ∀ v, BHMVSpace.hopfPairing s R A u v = 0 := by
  rw [BHMVSpace.kernel, LinearMap.mem_ker]
  exact LinearMap.ext_iff

/-- A skein of the first handlebody represents the zero vector exactly when its Hopf pairing
with every skein of the second handlebody vanishes. -/
theorem mk_eq_zero_iff {s : HeegaardSplitting oF g} (u : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.mk s R A u = 0 ↔ ∀ v, BHMVSpace.hopfPairing s R A u v = 0 := by
  have h : BHMVSpace.mk s R A u = 0 ↔ u ∈ BHMVSpace.kernel s R A :=
    Submodule.Quotient.mk_eq_zero _
  rw [h, mem_kernel_iff]

/-- Two skeins of the first handlebody represent the same vector exactly when they have the
same Hopf pairing with every skein of the second handlebody. -/
theorem mk_eq_mk_iff {s : HeegaardSplitting oF g} (u u' : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.mk s R A u = BHMVSpace.mk s R A u' ↔
      ∀ v, BHMVSpace.hopfPairing s R A u v = BHMVSpace.hopfPairing s R A u' v := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  refine forall_congr' fun v => ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]

/-- **The space of the source**: when the skein module of the sphere is identified with the
ground ring by an injective linear map `ε`, as it is by the map sending the class of the empty
link to `1`, a skein of the first handlebody represents the zero vector exactly when its scalar
pairing `ε ⟨u, v⟩` with every skein of the second handlebody vanishes.  So the space is the
skein module divided by the kernel of the scalar pairing. -/
theorem mk_eq_zero_iff_of_injective {s : HeegaardSplitting oF g}
    {ε : SkeinModule s.orientation R A →ₗ[R] R} (hε : Function.Injective ε)
    (u : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.mk s R A u = 0 ↔ ∀ v, ε (BHMVSpace.hopfPairing s R A u v) = 0 := by
  rw [mk_eq_zero_iff]
  exact forall_congr' fun v => (map_eq_zero_iff ε hε).symm

/-- The space is spanned by the vectors of the framed links of the first handlebody. -/
theorem span_range_mk_mk {s : HeegaardSplitting oF g} :
    Submodule.span R (Set.range fun L : FramedLink (𝓡 3) s.lower =>
      BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A L)) = ⊤ := by
  have h : (Set.range fun L : FramedLink (𝓡 3) s.lower =>
      BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A L)) =
        BHMVSpace.mk s R A '' Set.range (SkeinModule.mk s.lowerOrientation R A) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, SkeinModule.span_range_mk, Submodule.map_top,
    LinearMap.range_eq_top]
  exact mk_surjective

/-- The space is the image of the skein module of the first handlebody under the Hopf pairing:
it is isomorphic to the module of the linear maps `v ↦ (u, v)`, the vector of `u` corresponding
to the pairing with `u`. -/
theorem exists_linearEquiv_range (s : HeegaardSplitting oF g) :
    ∃ e : BHMVSpace s R A ≃ₗ[R] LinearMap.range (BHMVSpace.hopfPairing s R A),
      ∀ u, (e (BHMVSpace.mk s R A u) :
          SkeinModule s.upperOrientation R A →ₗ[R] SkeinModule s.orientation R A) =
        BHMVSpace.hopfPairing s R A u :=
  ⟨(BHMVSpace.hopfPairing s R A).quotKerEquivRange, fun _ => rfl⟩

/-- A framed link of the first handlebody and a framed link of the second handlebody together
form a framed link of the sphere. -/
theorem exists_coe_eq_union (s : HeegaardSplitting oF g)
    (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper) :
    ∃ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) :=
  FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val Subtype.val_injective
    s.preserves_lower contMDiff_subtype_val Subtype.val_injective s.preserves_upper
    (by rw [Subtype.range_coe, Subtype.range_coe]; exact s.isSplittingCollar.disjoint) L₁ L₂

/-- **The Hopf pairing of two framed links**: the pairing of the classes of a framed link of
the first handlebody and of a framed link of the second is the class of their union in the
sphere. -/
theorem hopfPairing_mk_mk (s : HeegaardSplitting oF g)
    {L₁ : FramedLink (𝓡 3) s.lower} {L₂ : FramedLink (𝓡 3) s.upper}
    {L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper)) :
    BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A L₁)
      (SkeinModule.mk s.upperOrientation R A L₂) = SkeinModule.mk s.orientation R A L :=
  (Classical.choose_spec (s.existsUnique_unionPairing R A)).1 L₁ L₂ L hL

/-- **The Hopf pairing is determined**: it is the only bilinear map sending the classes of two
framed links to the class of their union. -/
theorem hopfPairing_unique (s : HeegaardSplitting oF g)
    {P : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R]
      SkeinModule s.orientation R A}
    (hP : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        P (SkeinModule.mk s.lowerOrientation R A L₁) (SkeinModule.mk s.upperOrientation R A L₂) =
          SkeinModule.mk s.orientation R A L) :
    BHMVSpace.hopfPairing s R A = P :=
  (s.existsUnique_unionPairing R A).unique (fun _ _ _ hL => hopfPairing_mk_mk s hL) hP

/-- The pairing of the class of a framed link of the first handlebody with the class of the
empty link of the second is the class of that framed link in the sphere. -/
theorem hopfPairing_mk_mk_empty (s : HeegaardSplitting oF g)
    {L₁ : FramedLink (𝓡 3) s.lower}
    {L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Subtype.val '' (L₁ : Set s.lower)) :
    BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A L₁)
      (SkeinModule.mk s.upperOrientation R A ∅) = SkeinModule.mk s.orientation R A L :=
  hopfPairing_mk_mk s (by rw [hL, FramedLink.coe_empty, image_empty, union_empty])

/-- Every framed link of the first handlebody is isotopic to a framed link off the collar, and
a framed link of the collar together with a framed link off the collar is a framed link: the
rule defining the collar action applies to every pair of classes. -/
theorem exists_isotopic_off_collar (s : HeegaardSplitting oF g)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' : FramedLink (𝓡 3) s.lower) :
    ∃ L'' K : FramedLink (𝓡 3) s.lower, L'.IsotopicB L'' ∧
      Disjoint (Set.range s.collar) (L'' : Set s.lower) ∧
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L'' : Set s.lower) := by
  have := s.compactSpace
  obtain ⟨L'', hiso, hoff⟩ :=
    s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L'
  obtain ⟨K, hK⟩ :=
    s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar L hoff
  exact ⟨L'', K, hiso, hoff, hK⟩

/-- **The action through the collar**: the class of a framed link `L` of the thickened surface
acts on the class of a framed link `L'` of the first handlebody off the collar as the class of
`i(L) ∪ L'`. -/
theorem collarAction_mk_mk (s : HeegaardSplitting oF g)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L' K : FramedLink (𝓡 3) s.lower}
    (hoff : Disjoint (Set.range s.collar) (L' : Set s.lower))
    (hK : (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower)) :
    collarAction s R A (SkeinModule.mk _ R A L) (SkeinModule.mk s.lowerOrientation R A L') =
      SkeinModule.mk s.lowerOrientation R A K :=
  (Classical.choose_spec (s.existsUnique_collarAction R A)).1 L L' K hoff hK

/-- **The action through the collar is determined**: it is the only bilinear map with these
values. -/
theorem collarAction_unique (s : HeegaardSplitting oF g)
    {act : SkeinAlgebra oF R A →ₗ[R]
      SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.lowerOrientation R A}
    (hact : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
        (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
          act (SkeinModule.mk _ R A L) (SkeinModule.mk s.lowerOrientation R A L') =
            SkeinModule.mk s.lowerOrientation R A K) :
    collarAction s R A = act :=
  (s.existsUnique_collarAction R A).unique (fun _ _ _ hoff hK => collarAction_mk_mk s hoff hK)
    hact

/-- The class of the empty link of the thickened surface acts as the identity. -/
theorem collarAction_mk_empty [T2Space F] (s : HeegaardSplitting oF g)
    (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A (SkeinModule.mk _ R A ∅) u = u := by
  have := s.compactSpace
  exact s.isSplittingCollar.isCollarAction_empty s.preserves_lower s.coe_collar
    (fun _ _ _ hoff hK => collarAction_mk_mk s hoff hK) u

/-- The class of a framed link of the collar acts on the class of the empty link as the class of
its image under the collar. -/
theorem collarAction_mk_mk_empty (s : HeegaardSplitting oF g)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K : FramedLink (𝓡 3) s.lower}
    (hK : (K : Set s.lower) = s.collar '' (L : Set (F × ℝ))) :
    collarAction s R A (SkeinModule.mk _ R A L) (SkeinModule.mk s.lowerOrientation R A ∅) =
      SkeinModule.mk s.lowerOrientation R A K :=
  collarAction_mk_mk s (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
    (by rw [hK, FramedLink.coe_empty, union_empty])

/-- **The action through the collar is compatible with stacking**: the framed link of the
thickened surface obtained by stacking `Lx` above `Ly` acts as `Ly` followed by `Lx`. -/
theorem collarAction_stack (s : HeegaardSplitting oF g)
    (Lx Ly : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A (SkeinModule.mk _ R A (Lx.stack Ly)) u =
      collarAction s R A (SkeinModule.mk _ R A Lx)
        (collarAction s R A (SkeinModule.mk _ R A Ly) u) := by
  have := s.compactSpace
  exact s.isSplittingCollar.isCollarAction_stack s.preserves_lower s.coe_collar
    (fun _ _ _ hoff hK => collarAction_mk_mk s hoff hK) (FramedLink.coe_stack Lx Ly) u

/-- **The action through the collar has adjoints for the Hopf pairing**: a link of the collar
of the first handlebody can be moved across the Heegaard surface into the second handlebody.
This is why the action passes to the quotient by the kernel of the pairing. -/
theorem exists_adjoint (s : HeegaardSplitting oF g) (x : SkeinAlgebra oF R A) :
    ∃ g : SkeinModule s.upperOrientation R A → SkeinModule s.upperOrientation R A, ∀ u v,
      BHMVSpace.hopfPairing s R A (collarAction s R A x u) v =
        BHMVSpace.hopfPairing s R A u (g v) := by
  have := s.compactSpace
  exact s.isSplittingCollar.isCollarAction_adjoint s.preserves_lower s.preserves_upper
    s.coe_collar (fun _ _ _ hoff hK => collarAction_mk_mk s hoff hK)
    (fun _ _ _ hL => hopfPairing_mk_mk s hL) x

/-- **The operator of a skein**: it sends the vector of every skein `u` of the first handlebody
to the vector of `x · u`. -/
theorem skeinOperator_apply_mk (s : HeegaardSplitting oF g) (x : SkeinAlgebra oF R A)
    (u : SkeinModule s.lowerOrientation R A) :
    skeinOperator s R A x (BHMVSpace.mk s R A u) = BHMVSpace.mk s R A (collarAction s R A x u) :=
  rfl

/-- The operator of a framed link of the collar adds this link inside the collar: it sends the
vector of a framed link `L'` off the collar to the vector of `i(L) ∪ L'`. -/
theorem skeinOperator_mk_mk (s : HeegaardSplitting oF g)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L' K : FramedLink (𝓡 3) s.lower}
    (hoff : Disjoint (Set.range s.collar) (L' : Set s.lower))
    (hK : (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower)) :
    skeinOperator s R A (SkeinModule.mk _ R A L)
        (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A L')) =
      BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A K) := by
  rw [skeinOperator_apply_mk s, collarAction_mk_mk s hoff hK]

/-- The operator of the empty link is the identity. -/
theorem skeinOperator_mk_empty [T2Space F] (s : HeegaardSplitting oF g) :
    skeinOperator s R A (SkeinModule.mk _ R A ∅) = 1 := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q
  rw [skeinOperator_apply_mk s, collarAction_mk_empty s]
  rfl

/-- The operator of a stack of two framed links of the collar is the composition of their
operators, the upper link acting last. -/
theorem skeinOperator_stack (s : HeegaardSplitting oF g)
    (Lx Ly : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    skeinOperator s R A (SkeinModule.mk _ R A (Lx.stack Ly)) =
      skeinOperator s R A (SkeinModule.mk _ R A Lx) *
        skeinOperator s R A (SkeinModule.mk _ R A Ly) := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q
  rw [Module.End.mul_apply, skeinOperator_apply_mk s, skeinOperator_apply_mk s,
    skeinOperator_apply_mk s, collarAction_stack s Lx Ly]

/-- The operator of a skein depends linearly on the skein. -/
theorem skeinOperator_add_smul (s : HeegaardSplitting oF g) (r : R) (x y : SkeinAlgebra oF R A) :
    skeinOperator s R A (r • x + y) = r • skeinOperator s R A x + skeinOperator s R A y := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q
  rw [LinearMap.add_apply, LinearMap.smul_apply, skeinOperator_apply_mk s,
    skeinOperator_apply_mk s, skeinOperator_apply_mk s, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]

/-- **The vector of the empty link is not zero** as soon as the class of the empty link of the
sphere is not zero: its pairing with the empty link of the second handlebody is that class. -/
theorem mk_mk_empty_ne_zero (s : HeegaardSplitting oF g)
    (hne : SkeinModule.mk s.orientation R A ∅ ≠ 0) :
    BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) ≠ 0 := by
  intro h0
  rw [mk_eq_zero_iff] at h0
  refine hne ?_
  rw [← h0 (SkeinModule.mk s.upperOrientation R A ∅)]
  exact (hopfPairing_mk_mk_empty s
    (by rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty])).symm

/-- At a primitive eighth root of unity, and more generally when `A ^ 4 = -1` in a nontrivial
ring, the vector of the empty link is not zero and the space is not zero. -/
theorem mk_mk_empty_ne_zero_of_pow_four [Nontrivial R] (s : HeegaardSplitting oF g)
    (hA : (A : R) ^ 4 = -1) :
    BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) ≠ 0 :=
  mk_mk_empty_ne_zero s (SkeinModule.mk_empty_ne_zero s.orientation R A hA)

/-- At a primitive sixth root of unity, and more generally when `A ^ 3 = -1` in a nontrivial
ring, the vector of the empty link is not zero and the space is not zero. -/
theorem mk_mk_empty_ne_zero_of_pow_three [Nontrivial R] (s : HeegaardSplitting oF g)
    (hA : (A : R) ^ 3 = -1) :
    BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) ≠ 0 := by
  refine mk_mk_empty_ne_zero s fun h0 => ?_
  have h1 := SkeinModule.augmentation_mk_empty s.orientation R A hA
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The operator of a framed link of the collar sends the vector of the empty link to the vector
of the image of the link under the collar. -/
theorem skeinOperator_mk_mk_empty (s : HeegaardSplitting oF g)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K : FramedLink (𝓡 3) s.lower}
    (hK : (K : Set s.lower) = s.collar '' (L : Set (F × ℝ))) :
    skeinOperator s R A (SkeinModule.mk _ R A L)
        (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) =
      BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A K) := by
  rw [skeinOperator_apply_mk s, collarAction_mk_mk_empty s hK]

/-- A framed link of the thickened surface has a copy in the collar of the second handlebody,
`(x, t) ↦ bicollar (x, 1 / (1 + e⁻ᵗ))`, whose heights fill the interval from `0` to `1`. -/
theorem exists_coe_eq_upperCollar (s : HeegaardSplitting oF g)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ K : FramedLink (𝓡 3) s.upper, Subtype.val '' (K : Set s.upper) =
      (fun q : F × ℝ => s.bicollar (q.1, 1 / (1 + Real.exp (-q.2)))) '' (L : Set (F × ℝ)) := by
  have := s.compactSpace
  exact s.isSplittingCollar.exists_coe_eq_upperCollar_image s.preserves_upper L

/-- **A link of the collar moves across the Heegaard surface**: the pairing of `L · u` with the
class of the empty link of the second handlebody is the pairing of `u` with the class of the
copy of `L` in the collar of the second handlebody.  This is the adjoint of the action through
the collar in its simplest case, and it computes pairings with non-empty links of the second
handlebody. -/
theorem hopfPairing_collarAction_mk_empty (s : HeegaardSplitting oF g)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K : FramedLink (𝓡 3) s.upper}
    (hK : Subtype.val '' (K : Set s.upper) =
      (fun q : F × ℝ => s.bicollar (q.1, 1 / (1 + Real.exp (-q.2)))) '' (L : Set (F × ℝ)))
    (u : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.hopfPairing s R A (collarAction s R A (SkeinModule.mk _ R A L) u)
        (SkeinModule.mk s.upperOrientation R A ∅) =
      BHMVSpace.hopfPairing s R A u (SkeinModule.mk s.upperOrientation R A K) := by
  have := s.compactSpace
  exact s.isSplittingCollar.isCollarAction_adjoint_empty s.preserves_lower s.preserves_upper
    s.coe_collar (fun _ _ _ hoff hK => collarAction_mk_mk s hoff hK)
    (fun _ _ _ hL => hopfPairing_mk_mk s hL) hK u

/-! ### The representation of the skein algebra -/

/-- **The action through the collar is an action of the skein algebra**: the product of two
skeins of the surface acts as the second followed by the first, and the unit acts as the
identity. -/
theorem collarAction_mul [T2Space F] (s : HeegaardSplitting oF g) (x y : SkeinAlgebra oF R A)
    (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A (x * y) u = collarAction s R A x (collarAction s R A y u) ∧
      collarAction s R A 1 u = u := by
  refine ⟨?_, collarAction_mk_empty s u⟩
  have key : (LinearMap.mul R (SkeinAlgebra oF R A)).compr₂ (collarAction s R A) =
      (LinearMap.mul R (Module.End R (SkeinModule s.lowerOrientation R A))).compl₁₂
        (collarAction s R A) (collarAction s R A) := by
    refine SkeinModule.hom_ext _ R A fun Lx => SkeinModule.hom_ext _ R A fun Ly =>
      LinearMap.ext fun v => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.mul_apply', Module.End.mul_apply, SkeinAlgebra.mk_mul_mk]
    exact collarAction_stack s Lx Ly v
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun key x) y) u

/-- **The operators form a representation of the skein algebra**: the operator of a product is
the composition of the operators and the operator of the unit is the identity. -/
theorem skeinOperator_mul_one [T2Space F] (s : HeegaardSplitting oF g) (x y : SkeinAlgebra oF R A) :
    skeinOperator s R A (x * y) = skeinOperator s R A x * skeinOperator s R A y ∧
      skeinOperator s R A 1 = 1 := by
  refine ⟨?_, skeinOperator_mk_empty s⟩
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q
  have e : ∀ (z : SkeinAlgebra oF R A) (v : SkeinModule s.lowerOrientation R A),
      skeinOperator s R A z (BHMVSpace.mk s R A v) = BHMVSpace.mk s R A (collarAction s R A z v) :=
    fun z v => skeinOperator_apply_mk s z v
  rw [Module.End.mul_apply, e, e, e, (collarAction_mul s x y u).1]

/-! ### The skein module of the 3-sphere -/

/-- In the skein module of the 3-sphere every skein is a multiple of the class of the empty
link, for every unit `A`: the module is the ground ring, the class of the empty link
corresponding to `1`. -/
theorem exists_eq_smul_mk_empty_sphere
    {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (A : Rˣ)
    (x : SkeinModule oN R A) : ∃ r : R, x = r • SkeinModule.mk oN R A ∅ := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) oN A
  refine ⟨e x, e.injective ?_⟩
  rw [map_smul, he, smul_eq_mul, mul_one]

/-- Over a nontrivial ring the class of the empty link of the 3-sphere is not zero, for every
unit `A`. -/
theorem mk_empty_sphere_ne_zero [Nontrivial R]
    {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (A : Rˣ) :
    SkeinModule.mk oN R A ∅ ≠ 0 := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) oN A
  intro h0
  rw [h0, map_zero] at he
  exact zero_ne_one he

/-- **The vector of the empty link is not zero**, for every splitting of the 3-sphere, every
nontrivial ring and every unit `A`: the skein module of the 3-sphere is the ground ring, with
the class of the empty link corresponding to `1`. -/
theorem mk_mk_empty_ne_zero_sphere [Nontrivial R] (s : HeegaardSplitting oF g) (A : Rˣ) :
    BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) ≠ 0 :=
  mk_mk_empty_ne_zero s (mk_empty_sphere_ne_zero A)

/-- **At a fourth root of `-1` every non-empty framed link of the 3-sphere has class zero**:
its class is a multiple of the class of the empty link, and the coefficient of the empty link,
which is a linear functional when `A ^ 4 = -1`, vanishes on it. -/
theorem mk_sphere_eq_zero_of_pow_four
    {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {A : Rˣ}
    (hA : (A : R) ^ 4 = -1)
    {L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty) :
    SkeinModule.mk oN R A L = 0 := by
  obtain ⟨r, hr⟩ := exists_eq_smul_mk_empty_sphere A (SkeinModule.mk oN R A L)
  have h1 := congrArg (SkeinModule.emptyIndicator oN R A hA) hr
  rw [SkeinModule.emptyIndicator_mk_of_nonempty oN R A hA hL, map_smul,
    SkeinModule.emptyIndicator_mk_empty, smul_eq_mul, mul_one] at h1
  rw [hr, ← h1, zero_smul]

/-- **The vector of a non-empty framed link is zero at a fourth root of `-1`**, for every
splitting of the 3-sphere: the pairing of the link with any framed link of the second
handlebody is the class of a non-empty framed link of the sphere.  At the first level of the
theory, where `A` is a primitive eighth root of unity, every non-empty link of the handlebody
therefore represents the zero vector. -/
theorem mk_mk_eq_zero_of_pow_four (s : HeegaardSplitting oF g) {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) {K : FramedLink (𝓡 3) s.lower} (hK : (K : Set s.lower).Nonempty) :
    BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A K) = 0 := by
  rw [mk_eq_zero_iff]
  have key : BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A K) = 0 := by
    refine SkeinModule.hom_ext s.upperOrientation R A fun L₂ => ?_
    obtain ⟨L, hL⟩ := exists_coe_eq_union s K L₂
    rw [hopfPairing_mk_mk s hL, LinearMap.zero_apply]
    refine mk_sphere_eq_zero_of_pow_four hA ?_
    obtain ⟨x, hx⟩ := hK
    exact ⟨x, by rw [hL]; exact Or.inl ⟨x, hx, rfl⟩⟩
  intro v
  rw [key, LinearMap.zero_apply]

/-- **The vector of a skein at a fourth root of `-1`**, for every splitting of the 3-sphere: it
is the vector of the empty link multiplied by the coefficient of the empty link in the skein. -/
theorem mk_eq_emptyIndicator_smul (s : HeegaardSplitting oF g) {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) (u : SkeinModule s.lowerOrientation R A) :
    BHMVSpace.mk s R A u = SkeinModule.emptyIndicator s.lowerOrientation R A hA u •
        BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) := by
  have key : BHMVSpace.mk s R A = (SkeinModule.emptyIndicator s.lowerOrientation R A hA).smulRight
        (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) := by
    refine SkeinModule.hom_ext s.lowerOrientation R A fun K => ?_
    rw [LinearMap.smulRight_apply]
    rcases (K : Set s.lower).eq_empty_or_nonempty with hK | hK
    · rw [FramedLink.ext (hK.trans FramedLink.coe_empty.symm),
        SkeinModule.emptyIndicator_mk_empty, one_smul]
    · rw [mk_mk_eq_zero_of_pow_four s hA hK,
        SkeinModule.emptyIndicator_mk_of_nonempty s.lowerOrientation R A hA hK, zero_smul]
  rw [key, LinearMap.smulRight_apply, ← key]

/-- **The space of a splitting of the 3-sphere at a fourth root of `-1` is free of rank one on
the vector of the empty link**: there is a linear equivalence with the ground ring sending the
vector of every skein to the coefficient of the empty link in it, so the vector of the empty
link to `1` and the vector of every non-empty framed link to `0`. -/
theorem exists_linearEquiv_of_pow_four (s : HeegaardSplitting oF g) {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) :
    ∃ e : BHMVSpace s R A ≃ₗ[R] R,
      ∀ u, e (BHMVSpace.mk s R A u) = SkeinModule.emptyIndicator s.lowerOrientation R A hA u := by
  obtain ⟨ε, -, -, hε, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  have hpair : BHMVSpace.hopfPairing s R A
      (SkeinModule.mk s.lowerOrientation R A ∅) (SkeinModule.mk s.upperOrientation R A ∅) =
          SkeinModule.mk s.orientation R A ∅ :=
    hopfPairing_mk_mk_empty s (by rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty])
  have hinj : Function.Injective (LinearMap.toSpanSingleton R (BHMVSpace s R A)
      (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    rw [LinearMap.toSpanSingleton_apply, ← map_smul, mk_eq_zero_iff] at hr
    have h1 := congrArg ε (hr (SkeinModule.mk s.upperOrientation R A ∅))
    rw [map_smul, LinearMap.smul_apply, hpair, map_smul, hε, map_zero, smul_eq_mul,
      mul_one] at h1
    exact h1
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R (BHMVSpace s R A)
      (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅))) := by
    intro q
    obtain ⟨u, rfl⟩ := mk_surjective q
    exact ⟨SkeinModule.emptyIndicator s.lowerOrientation R A hA u, by
      rw [LinearMap.toSpanSingleton_apply, ← mk_eq_emptyIndicator_smul s hA u]⟩
  refine ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm, fun u => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact mk_eq_emptyIndicator_smul s hA u

/-- **The space of a splitting of the 3-sphere has dimension one at a fourth root of `-1`**,
over every field: at the first level of the theory the space of every Heegaard surface of the
3-sphere is a line, spanned by the vector of the empty link. -/
theorem finrank_eq_one_of_pow_four {k : Type*} [Field k]
    (s : HeegaardSplitting oF g) {A : kˣ} (hA : (A : k) ^ 4 = -1) :
    Module.finrank k (BHMVSpace s k A) = 1 := by
  obtain ⟨e, -⟩ := exists_linearEquiv_of_pow_four s hA
  rw [e.finrank_eq, Module.finrank_self]

/-- **The operator of a non-empty framed link of the collar is zero at a fourth root of `-1`**,
for every splitting of the 3-sphere: it sends the vector of a framed link off the collar to the
vector of a non-empty framed link. -/
theorem skeinOperator_mk_eq_zero_of_pow_four (s : HeegaardSplitting oF g) {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)).Nonempty) :
    skeinOperator s R A (SkeinModule.mk _ R A L) = 0 := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q
  have key : (skeinOperator s R A (SkeinModule.mk _ R A L)).comp (BHMVSpace.mk s R A) = 0 := by
    refine SkeinModule.hom_ext s.lowerOrientation R A fun L' => ?_
    obtain ⟨L'', K, hiso, hoff, hK⟩ := exists_isotopic_off_collar s L L'
    rw [LinearMap.comp_apply, SkeinModule.mk_eq_of_isotopic s.lowerOrientation R A hiso,
      skeinOperator_mk_mk s hoff hK, LinearMap.zero_apply]
    refine mk_mk_eq_zero_of_pow_four s hA ?_
    obtain ⟨x, hx⟩ := hL
    exact ⟨s.collar x, by rw [hK]; exact Or.inl ⟨x, hx, rfl⟩⟩
  have h1 := congrArg (fun f => f u) key
  exact h1

/-- At a fourth root of `-1` the operator `ρ` of every non-empty framed link of the collar
satisfies `T₂(ρ) = -2`, where `T₂ = X² - 2` is the Chebyshev polynomial with
`T₂(x + x⁻¹) = x² + x⁻²`.  This is the relation `T_N(ρ) = -2` of the theory in the case `N = 2`,
where the quantum integer `[2] = A² + A⁻²` vanishes. -/
theorem aeval_chebyshev_two_skeinOperator_mk (s : HeegaardSplitting oF g) {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)).Nonempty) :
    Polynomial.aeval (skeinOperator s R A (SkeinModule.mk _ R A L)) (Polynomial.Chebyshev.C R 2) =
      -2 := by
  rw [skeinOperator_mk_eq_zero_of_pow_four s hA hL, Polynomial.Chebyshev.C_two, map_sub, map_pow,
    Polynomial.aeval_X, map_ofNat, zero_pow two_ne_zero, zero_sub]

end Splitting

/-! ### Examples: the hemispheres and the solid tori bounded by the Clifford torus -/

section Hemispheres

variable {R : Type*} [CommRing R]

/-- **The space of the 2-sphere**, for the Heegaard splitting of genus zero of the 3-sphere
into the two hemispheres around the poles `-v` and `v`, with the two-sided collar of the
equator: over a nontrivial ring the vector of the empty link is not zero, at every unit `A`,
for instance at the parameter `A = -exp(iπ/4)` of the first level `k = 2` of the
Witten–Reshetikhin–Turaev theory; and the operators of the skeins of the thickened 2-sphere
form a representation of its skein algebra. -/
theorem ofLink_empty_ne_zero_hemispheres [Nontrivial R]
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hoN : (thickenedOrientation (Manifold.sphereOrientation 2)).Preserves oN
      (Hemisphere.bicollar v)) (A : Rˣ) :
    BHMVSpace.ofLink (hemisphereSplitting v oN hoN) R A ∅ ≠ 0 ∧
      skeinOperator (hemisphereSplitting v oN hoN) R A 1 = 1 ∧
      ∀ x y : SkeinAlgebra (Manifold.sphereOrientation 2) R A,
        skeinOperator (hemisphereSplitting v oN hoN) R A (x * y) =
          skeinOperator (hemisphereSplitting v oN hoN) R A x *
            skeinOperator (hemisphereSplitting v oN hoN) R A y :=
  ⟨mk_mk_empty_ne_zero_sphere (hemisphereSplitting v oN hoN) A,
    (skeinOperator_mul_one (hemisphereSplitting v oN hoN) 1 1).2,
    fun x y => (skeinOperator_mul_one (hemisphereSplitting v oN hoN) x y).1⟩

end Hemispheres

section Clifford

variable {R : Type*} [CommRing R]
  {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hoN : (thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar)

/-- For an algebra acting on a module: if the actions of `a` and of `c • b` on a vector cancel,
every left multiple of `a + c • b` kills this vector. -/
theorem act_mul_add_smul_eq_zero {K V : Type*} [Ring K] [Algebra R K] [AddCommGroup V] [Module R V]
    {act : K →ₗ[R] V →ₗ[R] V} (hmul : ∀ x y u, act (x * y) u = act x (act y u)) {a b : K} {v : V}
    {c : R} (h : act a v + c • act b v = 0) (y : K) :
    act (y * (a + c • b)) v = 0 := by
  rw [hmul, LinearMap.map_add₂, LinearMap.map_smul₂, h, map_zero]

/-- For an algebra acting on a module: if `m * ℓ = p • c₁ + q • c₂` and the elements `c₁` and
`c₂` act on a vector `v` as the multiples `a • (ℓ · v)` and `b • (ℓ · v)`, then `m` acts on
`ℓ · v` as the scalar `p a + q b`. -/
theorem act_act_eq_neg_smul {K V : Type*} [Ring K] [Algebra R K] [AddCommGroup V] [Module R V]
    {act : K →ₗ[R] V →ₗ[R] V} (hmul : ∀ x y u, act (x * y) u = act x (act y u)) {m ℓ c₁ c₂ : K}
    {v : V} {p q a b c : R} (hprod : m * ℓ = p • c₁ + q • c₂) (ha : act c₁ v = a • act ℓ v)
    (hb : act c₂ v = b • act ℓ v) (hc : p * a + q * b = -c) :
    act m (act ℓ v) = -(c • act ℓ v) := by
  rw [← hmul, hprod, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, ha, hb,
    smul_smul, smul_smul, ← add_smul, hc, neg_smul]

/-- For a bilinear pairing `P`: if `u = e • v` and `P v w = d • z`, then
`c • P u w = (c e d) • z`. -/
theorem smul_pairing_eq_smul {V W Z : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] [AddCommGroup Z] [Module R Z] (P : V →ₗ[R] W →ₗ[R] Z) {u v : V} {w : W} {z : Z}
    {c e d r : R} (hu : u = e • v) (hP : P v w = d • z) (hr : c * e * d = r) :
    c • P u w = r • z := by
  rw [hu, LinearMap.map_smul₂, hP, smul_smul, smul_smul, hr]

/-- **A curve of the torus pushed into the solid torus.**  In the Heegaard splitting of genus
one of the 3-sphere, the class of the curve of slope `(p, q)` in the skein algebra of the torus
acts on the class of the empty link of the first solid torus as the class of the band over this
curve, between any two heights, seen through the collar. -/
theorem collarAction_torusCurve_empty (A : Rˣ) {p q : ℤ} (hpq : IsCoprime p q) {a b : ℝ}
    (hab : a < b) :
    ∃ K : FramedLink (𝓡 3) Clifford.lower,
      (K : Set Clifford.lower) = Clifford.collar '' (torusCurve p q ×ˢ Icc a b) ∧
      collarAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve p q))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
        SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A K := by
  have hL := coe_ofSet_torusCurve_prod_Icc hpq hab
  obtain ⟨K, hK⟩ := (cliffordSplitting oN hoN).isSplittingCollar.exists_coe_eq_collar_union
      (cliffordSplitting oN hoN).preserves_lower (cliffordSplitting oN hoN).coe_collar
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b)) (L' := ∅)
    (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  rw [FramedLink.coe_empty, union_empty] at hK
  refine ⟨K, by rw [hK, hL]; rfl, ?_⟩
  rw [curveClass_torusCurve_eq_mk R A hpq hab hL]
  exact collarAction_mk_mk_empty (cliffordSplitting oN hoN) hK

/-- **The meridian bounds a disc in the solid torus**: in the Heegaard splitting of genus one
of the 3-sphere, the meridian of the first solid torus, the curve of slope `(0, 1)` of the
torus, acts on the class of the empty link as the scalar `-(A² + A⁻²)`. -/
theorem collarAction_meridian (A : Rˣ) :
    collarAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) := by
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK, e⟩ := collarAction_torusCurve_empty (R := R) hoN A
    (isCoprime_zero_left.2 isUnit_one) hab
  rw [e]
  exact Clifford.mk_meridian (cliffordSplitting oN hoN).lowerOrientation A hK

/-- **The curves which run once along the core of the solid torus**: the curve of slope
`(1, q)` of the torus acts on the class of the empty link as `(-A³)^(-q)` times the longitude,
the curve of slope `(1, 0)`: pushed into the solid torus it is the core with `-q` more twists of
the framing. -/
theorem collarAction_torusCurve_one (A : Rˣ) (q : ℤ) :
    collarAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 q))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
      (((-(A ^ 3)) ^ (-q) : Rˣ) : R) •
        collarAction (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) := by
  have hab : -Real.log 2 < 0 := neg_lt_zero.2 (Real.log_pos (by norm_num))
  obtain ⟨K', hK', e'⟩ := collarAction_torusCurve_empty (R := R) hoN A
    (isCoprime_one_left : IsCoprime 1 q) hab
  obtain ⟨K, hK, e⟩ := collarAction_torusCurve_empty (R := R) hoN A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  have hK'' := hK'.trans (congrArg (fun n : ℤ =>
    Clifford.collar '' (torusCurve 1 n ×ˢ Icc (-Real.log 2) 0)) (neg_neg q).symm)
  exact e'.trans ((Clifford.mk_collar_torusCurve (cliffordSplitting oN hoN).preserves_lower hoN
    A (-q) hK hK'').trans (congrArg (fun x => (((-(A ^ 3)) ^ (-q) : Rˣ) : R) • x) e.symm))

/-- **The first relation of the solid torus** (Frohman and Gelca): the element
`(0, 1) + A² + A⁻²` of the skein algebra of the torus, the meridian plus the scalar `A² + A⁻²`,
annihilates the class of the empty link of the solid torus, and so does every element of the
left ideal that it generates. -/
theorem collarAction_mul_meridian_add (A : Rˣ) (y : SkeinAlgebra Surface.torusOrientation R A) :
    collarAction (cliffordSplitting oN hoN) R A
        (y * (curveClass Surface.torusOrientation R A (torusCurve 0 1) +
            ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • 1))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) = 0 := by
  refine act_mul_add_smul_eq_zero
    (fun x y u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1) ?_ y
  rw [(collarAction_mul (cliffordSplitting oN hoN) 1 1 _).2, collarAction_meridian hoN A,
    neg_add_cancel]

/-- **The second relation of the solid torus** (Frohman and Gelca): the element
`(1, 1) + A⁻³ (1, 0)` of the skein algebra of the torus annihilates the class of the empty link
of the solid torus, and so does every element of the left ideal that it generates. -/
theorem collarAction_mul_torusCurve_one_one_add (A : Rˣ)
    (y : SkeinAlgebra Surface.torusOrientation R A) :
    collarAction (cliffordSplitting oN hoN) R A
        (y * (curveClass Surface.torusOrientation R A (torusCurve 1 1) +
            ((A⁻¹ : Rˣ) : R) ^ 3 • curveClass Surface.torusOrientation R A (torusCurve 1 0)))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) = 0 := by
  have e : (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg_one, inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
  refine act_mul_add_smul_eq_zero
    (fun x y u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1) ?_ y
  rw [collarAction_torusCurve_one hoN A 1, e, neg_smul, neg_add_cancel]

/-- **The meridian slides over the longitude with two more twists**: on the longitude of the
solid torus, the class `(1, 0) · [∅]`, the meridian acts as the scalar `-(A⁴ + A⁻⁴)`. -/
theorem collarAction_meridian_longitude (A : Rˣ) :
    collarAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (collarAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) =
      -(((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        collarAction (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) := by
  have hmul := curveClass_torusCurve_mul_of_det_eq_one R A (p := 0) (q := 1) (r := -1) (s := 0)
    (by norm_num)
  have h1 : torusCurve (-1) 0 = torusCurve 1 0 := by
    have e := Torus.range_slopeMap_neg 1 0
    rw [neg_zero] at e
    exact e
  have h2 : torusCurve (0 + -1) (1 + 0) = torusCurve 1 (-1) := by
    have e := Torus.range_slopeMap_neg 1 (-1)
    rw [neg_neg] at e
    rw [zero_add, add_zero]
    exact e
  have h3 : torusCurve (0 - -1) (1 - 0) = torusCurve 1 1 := by
    rw [sub_neg_eq_add, zero_add, sub_zero]
  rw [h1, h2, h3] at hmul
  have e1 : (((-(A ^ 3)) ^ (-(-1 : ℤ)) : Rˣ) : R) = -(A : R) ^ 3 := by
    rw [neg_neg, zpow_one, Units.val_neg, Units.val_pow_eq_pow_val]
  have e2 : (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg_one, inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
  exact act_act_eq_neg_smul
    (fun x y u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1) hmul
    (collarAction_torusCurve_one hoN A (-1)) (collarAction_torusCurve_one hoN A 1)
    (by rw [e1, e2]; ring)

/-- **Two eigenvectors of the meridian**: in the space of the torus, the vector of the empty
link is an eigenvector of the operator of the meridian, with eigenvalue `-(A² + A⁻²)`, and its
image under the operator of the longitude, the vector of the core of the solid torus, is an
eigenvector with eigenvalue `-(A⁴ + A⁻⁴)`. -/
theorem skeinOperator_meridian_clifford (A : Rˣ) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (BHMVSpace.mk (cliffordSplitting oN hoN) R A
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        BHMVSpace.mk (cliffordSplitting oN hoN) R A
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) ∧
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (skeinOperator (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.mk (cliffordSplitting oN hoN) R A
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))) =
      -(((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        skeinOperator (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (BHMVSpace.mk (cliffordSplitting oN hoN) R A
              (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))) := by
  have key : ∀ {x : SkeinAlgebra Surface.torusOrientation R A}
      {u w : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A} {c : R},
      collarAction (cliffordSplitting oN hoN) R A x u = -(c • w) →
        skeinOperator (cliffordSplitting oN hoN) R A x
            (BHMVSpace.mk (cliffordSplitting oN hoN) R A u) =
          -(c • BHMVSpace.mk (cliffordSplitting oN hoN) R A w) := fun h =>
    (congrArg (BHMVSpace.mk (cliffordSplitting oN hoN) R A) h).trans
      ((map_neg _ _).trans (congrArg Neg.neg (map_smul _ _ _)))
  exact ⟨key (collarAction_meridian hoN A), key (collarAction_meridian_longitude hoN A)⟩

/-- **The operators of the curves which run once along the core**: the operator of the curve of
slope `(1, q)` sends the vector of the empty link to `(-A³)^(-q)` times the vector of the core
of the solid torus. -/
theorem skeinOperator_torusCurve_one_clifford (A : Rˣ) (q : ℤ) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 q))
        (BHMVSpace.mk (cliffordSplitting oN hoN) R A
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) =
      (((-(A ^ 3)) ^ (-q) : Rˣ) : R) •
        skeinOperator (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (BHMVSpace.mk (cliffordSplitting oN hoN) R A
              (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) := by
  rw [skeinOperator_apply_mk (cliffordSplitting oN hoN), skeinOperator_apply_mk (cliffordSplitting
      oN hoN), collarAction_torusCurve_one hoN A q, map_smul]

/-- **A computed value**: when `A ^ 4 = -1` in a nontrivial ring, for instance at the first
level `k = 2` of the Witten–Reshetikhin–Turaev theory, the operator of the meridian kills the
vector of the empty link, which is not zero; so this operator is not injective, and it is not
the identity. -/
theorem skeinOperator_meridian_of_pow_four_clifford [Nontrivial R] (A : Rˣ)
    (hA : (A : R) ^ 4 = -1) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (BHMVSpace.mk (cliffordSplitting oN hoN) R A
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) = 0 ∧
    BHMVSpace.mk (cliffordSplitting oN hoN) R A
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) ≠ 0 ∧
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1)) ≠ 1 := by
  have hne := mk_mk_empty_ne_zero_of_pow_four (cliffordSplitting oN hoN) hA
  have hδ : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0 := by
    have h1 : ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) * ((A : R) * (A : R)) = 1 := by
      rw [mul_mul_mul_comm, Units.inv_mul, one_mul]
    have h2 : (A : R) * (A : R) * ((A : R) * (A : R)) = -1 := by
      rw [← hA]
      ring
    have h3 : ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = -((A : R) * (A : R)) := by
      calc ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)
          = ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) * -((A : R) * (A : R) * ((A : R) * (A : R))) := by
            rw [h2, neg_neg, mul_one]
        _ = -(((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) * ((A : R) * (A : R))) * ((A : R) * (A : R)) := by
            ring
        _ = -((A : R) * (A : R)) := by rw [h1, neg_one_mul]
    rw [h3, add_neg_cancel]
  have h0 : skeinOperator (cliffordSplitting oN hoN) R A
      (curveClass Surface.torusOrientation R A (torusCurve 0 1))
      (BHMVSpace.mk (cliffordSplitting oN hoN) R A (SkeinModule.mk (cliffordSplitting oN
          hoN).lowerOrientation R A ∅)) = 0 := by
    rw [(skeinOperator_meridian_clifford hoN A).1, hδ, zero_smul, neg_zero]
  refine ⟨h0, hne, fun h1 => hne ?_⟩
  rw [h1, Module.End.one_apply] at h0
  exact h0

/-! #### The Gram matrix of genus one

The classes `v₀ = [∅]` and `v₁ = (1, 0) · [∅]` of the first solid torus, the empty link and the
core, are paired with the classes `w₀ = [∅]` and `w₁` of the second solid torus, where `w₁` is
the copy of the meridian `(0, 1)` of the first solid torus in the collar of the second one,
which runs once along the core of the second solid torus.  The matrix of the pairings, in
multiples of the class of the empty link of the 3-sphere, is

`⟨v₀, w₀⟩ = 1`, `⟨v₁, w₀⟩ = ⟨v₀, w₁⟩ = -(A² + A⁻²)`, `⟨v₁, w₁⟩ = (A⁴ + A⁻⁴)(A² + A⁻²)`:

the values of the empty link, of the unknot and of the Hopf link.  Its determinant is
`(A² + A⁻²)(A⁴ + A⁻⁴ - A² - A⁻²) = A⁻⁴ (A² + A⁻²)(A⁶ - 1)(A² - 1)`.

More generally, with `q = A²` and `w_j` the class `S_j` of the core of the second solid torus,
`(q - q⁻¹) ⟨vᵢ, w_j⟩ = (-1)^(i+j) (q^((i+1)(j+1)) - q^(-(i+1)(j+1)))` for `i = 0, 1` and every
`j`: the first two rows of the matrix `⟨vᵢ, v_j⟩ = (-1)^(i+j) [(i+1)(j+1)]`. -/

/-- **Gram matrix, the core of the first solid torus against the empty link**: the longitude
pushed into the first solid torus bounds a disc in the 3-sphere, a meridian disc of the second
solid torus, so its class pairs with the empty link of the second solid torus to `-(A² + A⁻²)`
times the class of the empty link of the sphere. -/
theorem hopfPairing_longitude_empty (A : Rˣ) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (collarAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk oN R A ∅) := by
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK, e⟩ := collarAction_torusCurve_empty (R := R) hoN A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  obtain ⟨L, hL⟩ := exists_coe_eq_union (cliffordSplitting oN hoN) K ∅
  rw [FramedLink.coe_empty, image_empty, union_empty, hK] at hL
  rw [e, hopfPairing_mk_mk_empty (cliffordSplitting oN hoN) (by rw [hL, hK])]
  exact Clifford.mk_longitude_sphere oN A hL

include hoN in
/-- The band over a curve of the torus has a copy in the collar of the second solid torus: a
framed link of the second solid torus whose points are the points
`Clifford.bicollar (x, 1 / (1 + e⁻ᵗ))` for `x` on the curve and `t` between the two heights. -/
theorem exists_coe_eq_upperCollar_torusCurve {p q : ℤ} (hpq : IsCoprime p q) {a b : ℝ}
    (hab : a < b) :
    ∃ K : FramedLink (𝓡 3) Clifford.upper,
      Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve p q ×ˢ Icc a b) := by
  obtain ⟨K, hK⟩ := exists_coe_eq_upperCollar (cliffordSplitting oN hoN)
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b))
  exact ⟨K, by rw [hK, coe_ofSet_torusCurve_prod_Icc hpq hab]⟩

/-- **A curve of the torus moves across the torus**: the pairing of `(p, q) · u` with the empty
link of the second solid torus is the pairing of `u` with the copy of the curve of slope
`(p, q)` in the collar of the second solid torus. -/
theorem hopfPairing_collarAction_torusCurve (A : Rˣ) {p q : ℤ} (hpq : IsCoprime p q) {a b : ℝ}
    (hab : a < b) {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve p q ×ˢ Icc a b))
    (u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (collarAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve p q)) u)
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A K) := by
  have hL := coe_ofSet_torusCurve_prod_Icc hpq hab
  rw [curveClass_torusCurve_eq_mk R A hpq hab hL]
  exact hopfPairing_collarAction_mk_empty (cliffordSplitting oN hoN) (by rw [hK, hL]) u

/-- **Gram matrix, the empty link against the core of the second solid torus**: the copy of
the meridian of the first solid torus in the collar of the second one, which runs once along
the core of the second solid torus, pairs with the empty link of the first solid torus to
`-(A² + A⁻²)` times the class of the empty link of the sphere.  The meridian is moved across
the torus into the first solid torus, where it bounds a disc. -/
theorem hopfPairing_empty_meridian (A : Rˣ) {a b : ℝ} (hab : a < b)
    {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 0 1 ×ˢ Icc a b)) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A K) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk oN R A ∅) := by
  rw [← hopfPairing_collarAction_torusCurve hoN A (isCoprime_zero_left.2 isUnit_one) hab hK,
    collarAction_meridian hoN A, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    hopfPairing_mk_mk_empty (cliffordSplitting oN hoN) (L := ∅) (by rw [FramedLink.coe_empty,
        FramedLink.coe_empty,
      image_empty])]

/-- **Gram matrix, the two cores**: the cores of the two solid tori form a Hopf link of the
3-sphere, and their classes pair to `(A⁴ + A⁻⁴)(A² + A⁻²)` times the class of the empty link.
The meridian around the core of the first solid torus is moved across the torus, and on the
core it acts as the scalar `-(A⁴ + A⁻⁴)`. -/
theorem hopfPairing_longitude_meridian (A : Rˣ) {a b : ℝ} (hab : a < b)
    {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 0 1 ×ˢ Icc a b)) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (collarAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A K) =
      (((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) *
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        SkeinModule.mk oN R A ∅ := by
  rw [← hopfPairing_collarAction_torusCurve hoN A (isCoprime_zero_left.2 isUnit_one) hab hK,
    collarAction_meridian_longitude hoN A, map_neg, map_smul, LinearMap.neg_apply,
    LinearMap.smul_apply, hopfPairing_longitude_empty hoN A, smul_neg, neg_neg, smul_smul]

/-- **The longitude of the first solid torus is a meridian of the second**: its copy in the
collar of the second solid torus pairs with the empty link of the first solid torus to
`-(A² + A⁻²)` times the class of the empty link of the sphere, as an unknot does. -/
theorem hopfPairing_empty_longitude (A : Rˣ) {a b : ℝ} (hab : a < b)
    {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 1 0 ×ˢ Icc a b)) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A K) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk oN R A ∅) := by
  rw [← hopfPairing_collarAction_torusCurve hoN A isCoprime_one_left hab hK,
    hopfPairing_longitude_empty hoN A]

/-- The Chebyshev polynomial `S_n` with `S_n(x + x⁻¹) (x - x⁻¹) = x^(n+1) - x^(-(n+1))`
(Mathlib's `Polynomial.Chebyshev.S`) satisfies
`S_n(-(x + y)) (x - y) = (-1)^n (x^(n+1) - y^(n+1))` when `x y = 1`. -/
theorem eval_chebyshev_S_neg_add {x y : R} (h : x * y = 1) (n : ℕ) :
    (Polynomial.Chebyshev.S R n).eval (-(x + y)) * (x - y) =
      (-1) ^ n * (x ^ (n + 1) - y ^ (n + 1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X]
    ring
  | more n ih0 ih1 =>
    have hS : Polynomial.Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.S R (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.S_add_two R n
    rw [hS, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc,
      ih1, ih0]
    linear_combination ((-1) ^ n * (x ^ (n + 1) - y ^ (n + 1))) * h

/-- The Chebyshev polynomials of the meridian act on the classes of the empty link and of the
core of the first solid torus as their values at the eigenvalues `-(A² + A⁻²)` and
`-(A⁴ + A⁻⁴)` of the meridian. -/
theorem collarAction_chebyshev (A : Rˣ) (j : ℕ) :
    collarAction (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
          (Polynomial.Chebyshev.S R j))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
      (Polynomial.Chebyshev.S R j).eval
          (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅ ∧
    collarAction (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
            (Polynomial.Chebyshev.S R j) *
          curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) =
      (Polynomial.Chebyshev.S R j).eval (-((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4)) •
        collarAction (cliffordSplitting oN hoN) R A
            (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) := by
  let φ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R (SkeinModule
      (cliffordSplitting oN hoN).lowerOrientation R A) :=
    AlgHom.ofLinearMap (collarAction (cliffordSplitting oN hoN) R A)
      (LinearMap.ext fun u => (collarAction_mul (cliffordSplitting oN hoN) 1 1 u).2)
      (fun x y => LinearMap.ext fun u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1)
  have key : ∀ (w : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A) (μ : R),
      φ (curveClass Surface.torusOrientation R A (torusCurve 0 1)) w = μ • w →
      φ (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (Polynomial.Chebyshev.S R j)) w = (Polynomial.Chebyshev.S R j).eval μ • w := by
    intro w μ hw
    rw [← Polynomial.aeval_algHom_apply]
    exact Module.End.aeval_apply_of_mem_apply_eq_smul hw
  constructor
  · exact key _ _ ((collarAction_meridian hoN A).trans (neg_smul _ _).symm)
  · rw [(collarAction_mul (cliffordSplitting oN hoN) _ _ _).1]
    exact key _ _ ((collarAction_meridian_longitude hoN A).trans (neg_smul _ _).symm)

/-- **Gram matrix, two rows**: let `v₀` be the class of the empty link of the first solid torus
and `v₁ = (1, 0) · v₀` the class of its core.  The meridian `(0, 1)` of the first solid torus
runs once along the core of the second, so the class `S_j` of the core of the second solid
torus pairs with `vᵢ` as the empty link pairs with `S_j((0, 1)) · vᵢ`.  With `q = A²`, this
pairing times `q - q⁻¹` is `(-1)^(i+j) (q^((i+1)(j+1)) - q^(-(i+1)(j+1)))` times the class of
the empty link of the sphere, for `i = 0, 1` and every `j`: the value
`(-1)^(i+j) [(i+1)(j+1)]` of the Hopf link coloured by `S_i` and `S_j`. -/
theorem hopfPairing_chebyshev (A : Rˣ) {i : ℕ} (hi : i ≤ 1) (j : ℕ) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
          (collarAction (cliffordSplitting oN hoN) R A
            (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
                (Polynomial.Chebyshev.S R j) *
              curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ i)
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      ((-1) ^ (i + j) *
        ((A : R) ^ (2 * ((i + 1) * (j + 1))) - ((A⁻¹ : Rˣ) : R) ^ (2 * ((i + 1) * (j + 1))))) •
        SkeinModule.mk oN R A ∅ := by
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hxy : (A : R) * (A : R) * (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) = 1 := by
    linear_combination (1 + (A : R) * ((A⁻¹ : Rˣ) : R)) * hAB
  have hP0 : BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
      (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) (SkeinModule.mk
          (cliffordSplitting oN hoN).upperOrientation R A ∅) = SkeinModule.mk oN R A ∅ :=
    hopfPairing_mk_mk_empty (cliffordSplitting oN hoN) (L := ∅) (by
      rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty])
  have h0 : ∀ x ℓ : SkeinAlgebra Surface.torusOrientation R A, x * ℓ ^ 0 = x := fun x ℓ => by
    rw [pow_zero, mul_one]
  have h1 : ∀ x ℓ : SkeinAlgebra Surface.torusOrientation R A, x * ℓ ^ 1 = x * ℓ := fun x ℓ => by
    rw [pow_one]
  interval_cases i
  · have hS := eval_chebyshev_S_neg_add hxy j
    refine smul_pairing_eq_smul _
      ((congrArg (fun y => collarAction (cliffordSplitting oN hoN) R A y _) (h0 _ _)).trans
        (collarAction_chebyshev hoN A j).1) (hP0.trans (one_smul R _).symm) ?_
    linear_combination hS
  · have hxy4 : (A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) ^ 4 = 1 := by
      rw [← mul_pow, hAB, one_pow]
    have hS := eval_chebyshev_S_neg_add hxy4 j
    refine smul_pairing_eq_smul _
      ((congrArg (fun y => collarAction (cliffordSplitting oN hoN) R A y _) (h1 _ _)).trans
        (collarAction_chebyshev hoN A j).2)
      ((hopfPairing_longitude_empty hoN A).trans (neg_smul _ _).symm) ?_
    linear_combination (-1 : R) * hS

/-- **The vector of the core of the solid torus is not zero** when `A² + A⁻² ≠ 0`: its pairing
with the empty link of the second solid torus is `-(A² + A⁻²)` times the class of the empty link
of the 3-sphere, which corresponds to `1` in the ground ring. -/
theorem skeinOperator_longitude_ne_zero (A : Rˣ)
    (hδ : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) ≠ 0) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.mk (cliffordSplitting oN hoN) R A
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) ≠ 0 := by
  rw [skeinOperator_apply_mk (cliffordSplitting oN hoN)]
  intro h0
  rw [mk_eq_zero_iff] at h0
  have h1 := h0 (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅)
  rw [hopfPairing_longitude_empty hoN A] at h1
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) oN A
  have h2 := congrArg e h1
  rw [map_neg, map_smul, he, map_zero, smul_eq_mul, mul_one, neg_eq_zero] at h2
  exact hδ h2

/-- **Two independent vectors in genus one**: over a field, when `A² + A⁻² ≠ 0` and
`A⁴ + A⁻⁴ ≠ A² + A⁻²`, the vector of the empty link and the vector of the core of the solid
torus are linearly independent in the space of the torus: they are eigenvectors of the operator
of the meridian for two different eigenvalues, and neither is zero. -/
theorem linearIndependent_empty_longitude {k : Type*} [Field k] {A : kˣ}
    (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
        (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) :
    LinearIndependent k
        ![BHMVSpace.mk (cliffordSplitting oN hoN) k A
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation k A ∅),
        skeinOperator (cliffordSplitting oN hoN) k A
            (curveClass Surface.torusOrientation k A (torusCurve 1 0))
            (BHMVSpace.mk (cliffordSplitting oN hoN) k A
              (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation k A ∅))] := by
  have h0 := mk_mk_empty_ne_zero_sphere (cliffordSplitting oN hoN) A
  have h1 := skeinOperator_longitude_ne_zero hoN A hδ
  obtain ⟨e0, e1⟩ := skeinOperator_meridian_clifford hoN A
  refine Module.End.eigenvectors_linearIndependent'
    (skeinOperator (cliffordSplitting oN hoN) k A (curveClass Surface.torusOrientation k A
        (torusCurve 0 1)))
    ![-((A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)),
      -((A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4)] ?_ _ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (neg_injective hij).symm hne
    · exact absurd (neg_injective hij) hne
    · rfl
  · rw [Fin.forall_fin_two]
    exact ⟨⟨Module.End.mem_eigenspace_iff.2 (e0.trans (neg_smul _ _).symm), h0⟩,
      ⟨Module.End.mem_eigenspace_iff.2 (e1.trans (neg_smul _ _).symm), h1⟩⟩

/-- **The space of the torus has dimension at least two** over a field when `A² + A⁻² ≠ 0` and
`A⁴ + A⁻⁴ ≠ A² + A⁻²`. -/
theorem two_le_rank_clifford {k : Type*} [Field k] {A : kˣ}
    (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
        (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) :
    2 ≤ Module.rank k (BHMVSpace (cliffordSplitting oN hoN) k A) := by
  have h2 := (linearIndependent_empty_longitude hoN hδ hne).cardinal_lift_le_rank
  simpa using h2

/-- **A computed value**: at a sixth root of `-1` in a field of characteristic different from
two, for instance at a primitive twelfth root of unity in `ℂ`, the space of the torus has
dimension at least two, whereas at a fourth root of `-1` its dimension is one. -/
theorem two_le_rank_clifford_of_pow_six {k : Type*} [Field k] {A : kˣ} (hA : (A : k) ^ 6 = -1)
    (h2 : (2 : k) ≠ 0) :
    2 ≤ Module.rank k (BHMVSpace (cliffordSplitting oN hoN) k A) := by
  have hxy : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := Units.mul_inv A
  have hfac : ((A : k) * (A : k) + 1) * ((A : k) ^ 4 - (A : k) * (A : k) + 1) = 0 := by
    linear_combination hA
  rcases mul_eq_zero.1 hfac with ha | ha
  · have hb : ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) + 1 = 0 := by
      linear_combination (((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) * ha -
        ((A : k) * ((A⁻¹ : kˣ) : k) + 1) * hxy
    refine two_le_rank_clifford hoN (fun h0 => h2 ?_) (fun h0 => h2 (mul_self_eq_zero.1 ?_))
    · linear_combination ha + hb - h0
    · linear_combination h0 - ((A : k) * (A : k) - 1) * ha -
        (((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) - 1) * hb + ha + hb
  · have hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) = 1 := by
      linear_combination (((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) * ha -
        ((A : k) * (A : k) - 1) * ((A : k) * ((A⁻¹ : kˣ) : k) + 1) * hxy
    refine two_le_rank_clifford hoN (by rw [hδ]; exact one_ne_zero) (fun h0 => h2 ?_)
    linear_combination -h0 + ((A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) + 1) * hδ -
      2 * ((A : k) * ((A⁻¹ : kˣ) : k) + 1) * hxy - hδ

/-- **The vector of the core is zero at a fourth root of `-1`**: at the first level of the
theory, where `N = 2`, the vector `v_{N-1} = v₁` of the core of the solid torus vanishes in the
space of the torus, although it is not zero as soon as `A² + A⁻² ≠ 0`. -/
theorem skeinOperator_longitude_of_pow_four (A : Rˣ) (hA : (A : R) ^ 4 = -1) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.mk (cliffordSplitting oN hoN) R A
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) = 0 := by
  obtain ⟨K, hK, e⟩ := collarAction_torusCurve_empty (R := R) hoN A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) (zero_lt_one' ℝ)
  rw [skeinOperator_apply_mk (cliffordSplitting oN hoN), e]
  refine mk_mk_eq_zero_of_pow_four (cliffordSplitting oN hoN) hA ?_
  rw [hK]
  exact ⟨Clifford.collar ((1, 1), 0), ((1, 1), 0), ⟨⟨1, by simp⟩, left_mem_Icc.2 zero_le_one⟩, rfl⟩

/-- **Dimension at least two at the roots of unity**: over a field, when `A²` is a primitive
root of unity of an order `n` dividing neither `3` nor `4`, the space of the torus has dimension
at least two.  This covers `A` of odd order `N ≥ 5`, where the dimension is `(N - 1) / 2`, and
`A = -exp(iπ/(2k))` with `k ≥ 3`, where it is `k - 1`. -/
theorem two_le_rank_clifford_of_isPrimitiveRoot {k : Type*} [Field k] {A : kˣ} {n : ℕ}
    (hA : IsPrimitiveRoot ((A : k) * (A : k)) n) (h3 : ¬n ∣ 3) (h4 : ¬n ∣ 4) :
    2 ≤ Module.rank k (BHMVSpace (cliffordSplitting oN hoN) k A) := by
  have hab : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := Units.mul_inv A
  refine two_le_rank_clifford hoN (fun h0 => h4 (hA.dvd_of_pow_eq_one 4 ?_))
    (fun h0 => h3 (hA.dvd_of_pow_eq_one 3 ?_))
  · have e : ((A : k) * (A : k)) ^ 2 = -1 := by
      linear_combination ((A : k) * (A : k)) * h0 - ((A : k) * ((A⁻¹ : kˣ) : k) + 1) * hab
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e, neg_one_sq]
  · have e : (((A : k) * (A : k)) ^ 3 - 1) * ((A : k) * (A : k) - 1) = 0 := by
      linear_combination ((A : k) ^ 4) * h0 +
        ((A : k) * (A : k) * ((A : k) * ((A⁻¹ : kˣ) : k) + 1) -
          (((A : k) * ((A⁻¹ : kˣ) : k)) ^ 3 + ((A : k) * ((A⁻¹ : kˣ) : k)) ^ 2 +
            (A : k) * ((A⁻¹ : kˣ) : k) + 1)) * hab
    rcases mul_eq_zero.1 e with e1 | e1
    · exact sub_eq_zero.1 e1
    · rw [sub_eq_zero.1 e1, one_pow]

/-- **The levels of the Witten–Reshetikhin–Turaev theory**: at the parameter
`A = -exp(iπ/(2k))` of the theory of level `k`, the space of the torus has dimension one for
`k = 2` and dimension at least two for `k ≥ 3`; the dimension of the theory is `k - 1`. -/
theorem rank_clifford_level :
    Module.finrank ℂ
        (BHMVSpace (cliffordSplitting oN hoN) ℂ
          (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * (2 : ℕ))))
            (neg_ne_zero.mpr (Complex.exp_ne_zero _)))) = 1 ∧
    ∀ k : ℕ, 3 ≤ k → 2 ≤ Module.rank ℂ
              (BHMVSpace (cliffordSplitting oN hoN) ℂ
                (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
                  (neg_ne_zero.mpr (Complex.exp_ne_zero _)))) := by
  have hsq : ∀ k : ℕ, (-Complex.exp (Complex.I * Real.pi / (2 * k))) *
      (-Complex.exp (Complex.I * Real.pi / (2 * k))) =
      Complex.exp (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ)) := by
    intro k
    rw [neg_mul_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  constructor
  · refine finrank_eq_one_of_pow_four (cliffordSplitting oN hoN) ?_
    rw [Units.val_mk0, show (-Complex.exp (Complex.I * Real.pi / (2 * (2 : ℕ)))) ^ 4 =
        ((-Complex.exp (Complex.I * Real.pi / (2 * (2 : ℕ)))) *
          (-Complex.exp (Complex.I * Real.pi / (2 * (2 : ℕ))))) ^ 2 by ring, hsq 2,
      ← Complex.exp_nat_mul]
    have e : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 * 2 : ℕ) : ℂ)) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_mul_I]
  · intro k hk
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ)))
        (2 * k) := Complex.isPrimitiveRoot_exp (2 * k) (by omega)
    rw [← hsq k] at hprim
    refine two_le_rank_clifford_of_isPrimitiveRoot hoN hprim (fun hd => ?_) (fun hd => ?_)
    · have := Nat.le_of_dvd (by norm_num) hd
      omega
    · have := Nat.le_of_dvd (by norm_num) hd
      omega

/-- **A computed example over the rationals**: let the 3-sphere be oriented so that the
two-sided collar of the Clifford torus preserves orientation, and let the two open solid tori
carry the induced orientations.  At `A = 2` over `ℚ` the classes of the empty link and of the
core of the first solid torus give linearly independent vectors of the space of the torus: the
kernel of the Hopf pairing is smaller than the kernel of the map into the skein module of the
sphere, which has rank one. -/
theorem linearIndependent_clifford_rat :
    LinearIndependent ℚ
        ![BHMVSpace.mk (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero)
            (SkeinModule.mk _ ℚ (Units.mk0 2 two_ne_zero) ∅),
        BHMVSpace.mk (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero)
            (collarAction (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero)
              (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
              (SkeinModule.mk _ ℚ (Units.mk0 2 two_ne_zero) ∅))] := by
  have e : ((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) = Units.mk0 (2⁻¹ : ℚ) (by norm_num) := by
    ext
    simp
  have hli := linearIndependent_empty_longitude (A := Units.mk0 (2 : ℚ) two_ne_zero) hoN
    (by rw [e]; norm_num) (by rw [e]; norm_num)
  rw [skeinOperator_apply_mk (cliffordSplitting oN hoN)] at hli
  exact hli

/-! #### The vectors of the coloured core

With `q = A²`, let `vₙ` be the vector of the core of the first solid torus coloured by the
Chebyshev polynomial `S_n`: the image of the vector of the empty link under the operator of
`S_n((1, 0))`.  The meridian `(0, 1)` has the eigenvalue `-(q^(n+1) + q^(-(n+1)))` on `vₙ`, and
the pairings of the vectors `vᵢ` with the coloured cores of the second solid torus form the
matrix `(-1)^(i+j) [(i+1)(j+1)]` of the coloured Hopf link. -/

/-- **The eigenvalues of the meridian**: in the space of the torus, the vector `vₙ` of the core
of the first solid torus coloured by the Chebyshev polynomial `S_n`, the image of the vector of
the empty link under the operator of `S_n((1, 0))`, satisfies
`ρ((0, 1)) vₙ = -(A^(2(n+1)) + A^(-2(n+1))) vₙ`, for every `n`. -/
theorem skeinOperator_meridian_chebyshev_clifford (A : Rˣ) (n : ℕ) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅)) =
      -((((A : R) ^ 2) ^ (n + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) •
        skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅)) := by
  obtain ⟨ρ, hρ⟩ := (cliffordSplitting oN hoN).exists_algHom_skeinOperator R A
  have hlong : torusCurve (-1) 0 = torusCurve 1 0 := by
    have e := Torus.range_slopeMap_neg 1 0
    rw [neg_zero] at e
    exact e
  -- the products of the longitude with the curves of slope `(m, 1)`
  have h₁ : ∀ m : ℤ,
      curveClass Surface.torusOrientation R A (torusCurve m 1) *
          curveClass Surface.torusOrientation R A (torusCurve 1 0) =
        (A : R) • curveClass Surface.torusOrientation R A (torusCurve (m - 1) 1) +
          ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve (m + 1) 1) := by
    intro m
    have hmul := curveClass_torusCurve_mul_of_det_eq_one R A (p := m) (q := 1) (r := -1)
      (s := 0) (by ring)
    rw [hlong, add_zero, ← sub_eq_add_neg, sub_neg_eq_add, sub_zero] at hmul
    exact hmul
  have h₂ : ∀ m : ℤ,
      curveClass Surface.torusOrientation R A (torusCurve 1 0) *
          curveClass Surface.torusOrientation R A (torusCurve m 1) =
        (A : R) • curveClass Surface.torusOrientation R A (torusCurve (m + 1) 1) +
          ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve (m - 1) 1) := by
    intro m
    have hmul := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 0) (r := m)
      (s := 1) (by ring)
    have e : torusCurve (1 - m) (-1) = torusCurve (m - 1) 1 := by
      have e := Torus.range_slopeMap_neg (m - 1) 1
      rwa [neg_sub] at e
    rw [zero_add, add_comm 1 m, zero_sub, e] at hmul
    exact hmul
  have e2 : (((-(A ^ 3)) ^ (-(1 : ℤ)) : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg_one, inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
  have key := Skein.MeridianRecursion.apply_aeval_S_of_unit ρ A
    (c := fun m : ℤ => curveClass Surface.torusOrientation R A (torusCurve m 1)) h₁ h₂
    (e := BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅)
    (by rw [hρ]; exact (skeinOperator_meridian_clifford hoN A).1)
    (by
      rw [hρ, hρ]
      exact (skeinOperator_torusCurve_one_clifford hoN A 1).trans
        ((congrArg (fun r : R => r • _) e2).trans (neg_smul _ _))) n
  rw [hρ, hρ] at key
  exact key

/-- **The polynomials of the meridian on the vectors of the coloured core**: the operator of
`P((0, 1))`, for a polynomial `P`, multiplies the vector `vₙ` by the value of `P` at the
eigenvalue `-(A^(2(n+1)) + A^(-2(n+1)))` of the meridian. -/
theorem skeinOperator_aeval_meridian_chebyshev_clifford (A : Rˣ) (P : Polynomial R) (n : ℕ) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1)) P)
        (skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅)) =
      P.eval (-(((A : R) ^ 2) ^ (n + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1))) •
        skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅) := by
  obtain ⟨ρ, hρ⟩ := (cliffordSplitting oN hoN).exists_algHom_skeinOperator R A
  rw [← hρ (Polynomial.aeval _ P), ← Polynomial.aeval_algHom_apply, hρ]
  exact Module.End.aeval_apply_of_mem_apply_eq_smul
    ((skeinOperator_meridian_chebyshev_clifford hoN A n).trans (neg_smul _ _).symm)

set_option maxHeartbeats 400000 in
-- the types of the skein modules of both solid tori are long
/-- **The longitude of the first solid torus bounds a disc in the second**: the pairing of
`P((1, 0)) · u` with the empty link of the second solid torus, for a polynomial `P` and a skein
`u` of the first solid torus, is the value of `P` at `-(A² + A⁻²)` times the pairing of `u` with
the empty link.  The copies of the longitude are moved across the torus into the second solid
torus, where each bounds a disc. -/
theorem hopfPairing_collarAction_aeval_longitude (A : Rˣ) (P : Polynomial R)
    (u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (collarAction (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0)) P) u)
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      P.eval (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) := by
  have hab : -Real.log (7 / 5) < Real.log 3 := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK⟩ := exists_coe_eq_upperCollar_torusCurve hoN
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  refine Skein.MeridianRecursion.pairing_act_aeval
    (fun x y u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1)
    (fun u => (collarAction_mul (cliffordSplitting oN hoN) 1 1 u).2)
    (BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A) (fun w => ?_) P u
  rw [hopfPairing_collarAction_torusCurve hoN A isCoprime_one_left hab hK w,
    Clifford.mk_upper_longitude (cliffordSplitting oN hoN).upperOrientation A hK, map_neg,
    map_smul, neg_smul]

/-- **The matrix of the coloured Hopf link, read on the vectors.**  Let `vᵢ` be the vector of
the core of the first solid torus coloured by `S_i`.  The meridian `(0, 1)` of the first solid
torus runs once along the core of the second, so the pairing of `vᵢ` with the core of the second
solid torus coloured by `S_j` is the pairing of `S_j((0, 1)) vᵢ` with the empty link.  With
`q = A²`: every skein `u` of the first solid torus which represents the vector
`ρ(S_j((0, 1))) vᵢ` pairs with the empty link of the second solid torus to
`(-1)^(i+j) (q^((i+1)(j+1)) - q^(-(i+1)(j+1)))` times the class of the empty link of the sphere,
after multiplication by `q - q⁻¹`, for all `i` and `j`: this is the matrix
`(-1)^(i+j) [(i+1)(j+1)]`. -/
theorem hopfPairing_of_mk_eq_chebyshev (A : Rˣ) (i j : ℕ)
    {u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A}
    (hu : BHMVSpace.mk (cliffordSplitting oN hoN) R A u =
      skeinOperator (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
          (Polynomial.Chebyshev.S R j))
        (skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R i))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅))) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      ((-1) ^ (i + j) *
        ((A : R) ^ (2 * ((i + 1) * (j + 1))) - ((A⁻¹ : Rˣ) : R) ^ (2 * ((i + 1) * (j + 1))))) •
        SkeinModule.mk oN R A ∅ := by
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hAA : (A : R) * (A : R) * (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) = 1 := by
    linear_combination (1 + (A : R) * ((A⁻¹ : Rˣ) : R)) * hAB
  have hqp' : ((A : R) ^ 2) ^ (i + 1) * (((A⁻¹ : Rˣ) : R) ^ 2) ^ (i + 1) = 1 := by
    rw [← mul_pow, ← mul_pow, hAB, one_pow, one_pow]
  -- two skeins with the same vector have the same pairings
  have hpair := (mk_eq_mk_iff u _).1
    (hu.trans ((skeinOperator_aeval_meridian_chebyshev_clifford hoN A
      (Polynomial.Chebyshev.S R j) i).trans (map_smul (BHMVSpace.mk (cliffordSplitting oN hoN) R A)
        _ (collarAction (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R i))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))).symm))
    (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅)
  have hlon := hopfPairing_collarAction_aeval_longitude hoN A (Polynomial.Chebyshev.S R i)
    (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)
  rw [hopfPairing_mk_mk_empty (cliffordSplitting oN hoN) (L := ∅) (by
    rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty])] at hlon
  have hS1 := eval_chebyshev_S_neg_add hAA i
  have hS2 := eval_chebyshev_S_neg_add hqp' j
  have hpow' : ∀ x : R, ((x ^ 2) ^ (i + 1)) ^ (j + 1) = x ^ (2 * ((i + 1) * (j + 1))) :=
    fun x => by rw [← pow_mul, ← pow_mul]
  rw [hpow', hpow'] at hS2
  refine (congrArg (fun z => ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • z) hpair).trans
    (smul_pairing_eq_smul _ rfl hlon ?_)
  linear_combination (Polynomial.Chebyshev.S R j).eval
      (-(((A : R) ^ 2) ^ (i + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (i + 1))) * hS1 +
    (-1) ^ i * hS2

/-- **Row `N - 1` of the matrix vanishes**, the table form of the relation `[v_(N-1)] = 0`:
when `A ^ (2 N) = 1`, every skein which represents `ρ(S_j((0, 1))) v_(N-1)` pairs with the
empty link of the second solid torus to zero, after multiplication by `A² - A⁻²`, for every
`j`.  This concerns the pairings of `v_(N-1)` with the coloured cores of the second solid torus
only; it does not give the vanishing of the vector `v_(N-1)` itself. -/
theorem hopfPairing_eq_zero_of_mk_eq_chebyshev (A : Rˣ) {N : ℕ} (hA : (A : R) ^ (2 * N) = 1)
    {i : ℕ} (hi : i + 1 = N) (j : ℕ)
    {u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A}
    (hu : BHMVSpace.mk (cliffordSplitting oN hoN) R A u =
      skeinOperator (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
          (Polynomial.Chebyshev.S R j))
        (skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R i))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅))) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) = 0 := by
  have hB : ((A⁻¹ : Rˣ) : R) ^ (2 * N) = 1 := by
    calc ((A⁻¹ : Rˣ) : R) ^ (2 * N) = ((A⁻¹ : Rˣ) : R) ^ (2 * N) * (A : R) ^ (2 * N) := by
          rw [hA, mul_one]
      _ = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  rw [hopfPairing_of_mk_eq_chebyshev hoN A i j hu, hi, ← mul_assoc, pow_mul, pow_mul _ (2 * N),
    hA, hB, one_pow, sub_self, mul_zero, zero_smul]

/-- **Rows `n` and `N - 2 - n` of the matrix agree**, the table form of the relation
`[v_(N-2-n)] = [vₙ]`: when `N` is odd and `A ^ (2 N) = 1`, and `n + n' + 2 = N`, skeins which
represent `ρ(S_j((0, 1))) vₙ` and `ρ(S_j((0, 1))) v_(n')` have the same pairing with the empty
link of the second solid torus, after multiplication by `A² - A⁻²`, for every `j`.  This
concerns the pairings with the coloured cores of the second solid torus only; it does not give
the equality of the two vectors. -/
theorem hopfPairing_eq_of_mk_eq_chebyshev (A : Rˣ) {N : ℕ} (hN : Odd N)
    (hA : (A : R) ^ (2 * N) = 1) {n n' : ℕ} (h : n + n' + 2 = N) (j : ℕ)
    {u u' : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A}
    (hu : BHMVSpace.mk (cliffordSplitting oN hoN) R A u =
      skeinOperator (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
          (Polynomial.Chebyshev.S R j))
        (skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅)))
    (hu' : BHMVSpace.mk (cliffordSplitting oN hoN) R A u' =
      skeinOperator (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
          (Polynomial.Chebyshev.S R j))
        (skeinOperator (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n'))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅))) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u'
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) := by
  have hB : ((A⁻¹ : Rˣ) : R) ^ (2 * N) = 1 := by
    calc ((A⁻¹ : Rˣ) : R) ^ (2 * N) = ((A⁻¹ : Rˣ) : R) ^ (2 * N) * (A : R) ^ (2 * N) := by
          rw [hA, mul_one]
      _ = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  have hsum : 2 * ((n + 1) * (j + 1)) + 2 * ((n' + 1) * (j + 1)) = 2 * N * (j + 1) := by
    rw [← h]
    ring
  have hXX : (A : R) ^ (2 * ((n + 1) * (j + 1))) * (A : R) ^ (2 * ((n' + 1) * (j + 1))) = 1 := by
    rw [← pow_add, hsum, pow_mul, hA, one_pow]
  have hYY : ((A⁻¹ : Rˣ) : R) ^ (2 * ((n + 1) * (j + 1))) *
      ((A⁻¹ : Rˣ) : R) ^ (2 * ((n' + 1) * (j + 1))) = 1 := by
    rw [← pow_add, hsum, pow_mul, hB, one_pow]
  have hXY : (A : R) ^ (2 * ((n + 1) * (j + 1))) *
      ((A⁻¹ : Rˣ) : R) ^ (2 * ((n + 1) * (j + 1))) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hsign : (-1 : R) ^ (n' + j) = -(-1) ^ (n + j) := by
    have h1 : (-1 : R) ^ n * (-1) ^ n' = -1 := by
      have e : (-1 : R) ^ (n + n') = (-1) ^ N := by
        rw [← h, pow_add _ (n + n') 2, neg_one_sq, mul_one]
      rw [← pow_add, e, hN.neg_one_pow]
    have h2 : (-1 : R) ^ n * (-1) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [pow_add, pow_add]
    linear_combination ((-1 : R) ^ n * (-1) ^ j) * h1 - ((-1 : R) ^ n' * (-1) ^ j) * h2
  rw [hopfPairing_of_mk_eq_chebyshev hoN A n j hu, hopfPairing_of_mk_eq_chebyshev hoN A n' j hu',
    hsign]
  congr 1
  linear_combination
    ((-1 : R) ^ (n + j) * ((A⁻¹ : Rˣ) : R) ^ (2 * ((n' + 1) * (j + 1))) -
      (-1 : R) ^ (n + j) * (A : R) ^ (2 * ((n' + 1) * (j + 1)))) * hXY +
    ((-1 : R) ^ (n + j) * ((A⁻¹ : Rˣ) : R) ^ (2 * ((n + 1) * (j + 1)))) * hXX -
    ((-1 : R) ^ (n + j) * (A : R) ^ (2 * ((n + 1) * (j + 1)))) * hYY

/-- **The vectors of the coloured core are not zero**: the vector `vₙ` of the core of the first
solid torus coloured by `S_n` is not zero when `A^(2(n+1)) ≠ A^(-2(n+1))`: its pairing with the
empty link of the second solid torus is `(-1)^n [n+1]`, the value of the unknot coloured by
`S_n`. -/
theorem skeinOperator_chebyshev_ofLink_empty_ne_zero (A : Rˣ) (n : ℕ)
    (h : ((A : R) ^ 2) ^ (n + 1) ≠ (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) :
    skeinOperator (cliffordSplitting oN hoN) R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (Polynomial.Chebyshev.S R n))
        (BHMVSpace.ofLink (cliffordSplitting oN hoN) R A ∅) ≠ 0 := by
  intro h0
  have key := hopfPairing_of_mk_eq_chebyshev hoN A n 0 (u := 0) (by rw [h0, map_zero, map_zero])
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) oN A
  have h2 := congrArg e key
  rw [map_zero, LinearMap.zero_apply, smul_zero, map_zero, map_smul, he, smul_eq_mul, mul_one,
    add_zero, zero_add, mul_one, pow_mul, pow_mul] at h2
  have h3 : ((-1 : R) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine h ?_
  linear_combination (-(-1 : R) ^ n) * h2 -
    (((A : R) ^ 2) ^ (n + 1) - (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) * h3

/-- **Independent vectors at a root of unity**: over a field, when `q = A²` is a primitive root
of unity of order `M` and `2 d < M`, the vectors `v₀, …, v_(d-1)` of the core of the first solid
torus coloured by `S_0, …, S_(d-1)` are linearly independent in the space of the torus: they
are eigenvectors of the operator of the meridian for `d` different eigenvalues, and none is
zero. -/
theorem linearIndependent_skeinOperator_chebyshev_clifford {k : Type*} [Field k] {A : kˣ}
    {M d : ℕ} (hA : IsPrimitiveRoot ((A : k) * (A : k)) M) (hd : 2 * d < M) :
    LinearIndependent k fun n : Fin d =>
      skeinOperator (cliffordSplitting oN hoN) k A
        (Polynomial.aeval (curveClass Surface.torusOrientation k A (torusCurve 1 0))
          (Polynomial.Chebyshev.S k (n : ℕ)))
        (BHMVSpace.ofLink (cliffordSplitting oN hoN) k A ∅) := by
  have hAB : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := Units.mul_inv A
  have hqp : ∀ m : ℕ, ((A : k) ^ 2) ^ m * (((A⁻¹ : kˣ) : k) ^ 2) ^ m = 1 := fun m => by
    rw [← mul_pow, ← mul_pow, hAB, one_pow, one_pow]
  rw [← sq] at hA
  refine Module.End.eigenvectors_linearIndependent'
    (skeinOperator (cliffordSplitting oN hoN) k A
      (curveClass Surface.torusOrientation k A (torusCurve 0 1)))
    (fun n : Fin d => -(((A : k) ^ 2) ^ ((n : ℕ) + 1) + (((A⁻¹ : kˣ) : k) ^ 2) ^ ((n : ℕ) + 1)))
    ?_ _ fun n => ⟨Module.End.mem_eigenspace_iff.2
      ((skeinOperator_meridian_chebyshev_clifford hoN A n).trans (neg_smul _ _).symm), ?_⟩
  · intro n n' hnn
    have hn := n.2
    have hn' := n'.2
    have hnn' : ((A : k) ^ 2) ^ ((n : ℕ) + 1) + (((A⁻¹ : kˣ) : k) ^ 2) ^ ((n : ℕ) + 1) =
        ((A : k) ^ 2) ^ ((n' : ℕ) + 1) + (((A⁻¹ : kˣ) : k) ^ 2) ^ ((n' : ℕ) + 1) :=
      neg_injective hnn
    have hfac : (((A : k) ^ 2) ^ ((n : ℕ) + 1) - ((A : k) ^ 2) ^ ((n' : ℕ) + 1)) *
        (((A : k) ^ 2) ^ ((n : ℕ) + 1 + ((n' : ℕ) + 1)) - 1) = 0 := by
      rw [pow_add]
      linear_combination
        (((A : k) ^ 2) ^ ((n : ℕ) + 1) * ((A : k) ^ 2) ^ ((n' : ℕ) + 1)) * hnn' -
        (((A : k) ^ 2) ^ ((n' : ℕ) + 1)) * hqp ((n : ℕ) + 1) +
        (((A : k) ^ 2) ^ ((n : ℕ) + 1)) * hqp ((n' : ℕ) + 1)
    rcases mul_eq_zero.1 hfac with h1 | h1
    · have := hA.pow_inj (by omega) (by omega) (sub_eq_zero.1 h1)
      exact Fin.ext (by omega)
    · have := Nat.le_of_dvd (by omega) (hA.dvd_of_pow_eq_one _ (sub_eq_zero.1 h1))
      omega
  · refine skeinOperator_chebyshev_ofLink_empty_ne_zero hoN A n fun h => ?_
    have hn := n.2
    have h1 : ((A : k) ^ 2) ^ (2 * ((n : ℕ) + 1)) = 1 := by
      rw [two_mul, pow_add]
      nth_rewrite 2 [h]
      exact hqp _
    have := Nat.le_of_dvd (by omega) (hA.dvd_of_pow_eq_one _ h1)
    omega

/-- **The dimension of the space of the torus at a root of unity**: over a field, when `A²` is
a primitive root of unity of order `M` and `2 d < M`, the space of the torus has dimension at
least `d`. -/
theorem le_rank_clifford_of_isPrimitiveRoot {k : Type*} [Field k] {A : kˣ} {M d : ℕ}
    (hA : IsPrimitiveRoot ((A : k) * (A : k)) M) (hd : 2 * d < M) :
    (d : Cardinal) ≤ Module.rank k (BHMVSpace (cliffordSplitting oN hoN) k A) := by
  have h := (linearIndependent_skeinOperator_chebyshev_clifford hoN hA hd).cardinal_lift_le_rank
  simpa using h

/-- **The levels of the Witten–Reshetikhin–Turaev theory**: at the parameter
`A = -exp(iπ/(2k))` of the theory of level `k` the space of the torus has dimension at least
`k - 1`, the dimension of the theory, for every `k ≥ 1`. -/
theorem le_rank_clifford_level (k : ℕ) (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : Cardinal) ≤ Module.rank ℂ
      (BHMVSpace (cliffordSplitting oN hoN) ℂ
        (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
          (neg_ne_zero.mpr (Complex.exp_ne_zero _)))) := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ)))
      (2 * k) := Complex.isPrimitiveRoot_exp (2 * k) (by omega)
  have hsq : (-Complex.exp (Complex.I * Real.pi / (2 * k))) *
      (-Complex.exp (Complex.I * Real.pi / (2 * k))) =
      Complex.exp (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ)) := by
    rw [neg_mul_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hsq] at hprim
  exact le_rank_clifford_of_isPrimitiveRoot hoN hprim (by omega)

/-- **The links must first be pushed off the collar.**  The rule `[L] · [L'] = [i(L) ∪ L']` of
the action holds for the framed links `L'` off the collar only: over the integers at `A = -1`,
for the band `L` over the meridian, whose copy `K` in the collar bounds a disc, one has
`[L] · [∅] = [K] = -2 [∅]`, hence `[L] · [K] = 4 [∅]`, which is not `[K]`, although `K` is
the union of `K` with the copy of `L`.  So no bilinear map obeys the rule for all framed links
`L'` of the first solid torus. -/
theorem exists_collarAction_mk_mk_ne :
    ∃ (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (L' K : FramedLink (𝓡 3) (cliffordSplitting oN hoN).lower),
      (K : Set (cliffordSplitting oN hoN).lower) =
          (cliffordSplitting oN hoN).collar '' (L : Set ((Circle × Circle) × ℝ)) ∪
            (L' : Set (cliffordSplitting oN hoN).lower) ∧
        collarAction (cliffordSplitting oN hoN) ℤ (-1)
            (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℤ (-1) L)
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) L') ≠
          SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) K := by
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  have hL := coe_ofSet_torusCurve_prod_Icc (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1)
    hab
  generalize FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (torusCurve 0 1 ×ˢ Icc (-Real.log 3) (Real.log (7 / 5))) = L at hL
  obtain ⟨K, hK⟩ := (cliffordSplitting oN hoN).isSplittingCollar.exists_coe_eq_collar_union
    (cliffordSplitting oN hoN).preserves_lower (cliffordSplitting oN hoN).coe_collar L (L' := ∅)
    (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  rw [FramedLink.coe_empty, union_empty] at hK
  refine ⟨L, K, K, by rw [hK]; exact (union_self _).symm, fun e2 => ?_⟩
  have e1 : collarAction (cliffordSplitting oN hoN) ℤ (-1)
      (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℤ (-1) L)
      (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) ∅) =
      SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) K :=
    collarAction_mk_mk_empty (cliffordSplitting oN hoN) hK
  have e3 : SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) K =
      -((((-1 : ℤˣ) : ℤ) * ((-1 : ℤˣ) : ℤ) +
          (((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) * (((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)) •
        SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) ∅) :=
    Clifford.mk_meridian (cliffordSplitting oN hoN).lowerOrientation (-1) (by rw [hK, hL]; rfl)
  rw [e3, map_neg, map_smul, e1, e3] at e2
  have h6 : (6 : ℤ) • SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) ∅ = 0 := by
    norm_num at e2
    linear_combination (norm := module) e2
  have h60 := SkeinModule.smul_mk_empty_injective (cliffordSplitting oN hoN).lowerOrientation ℤ (-1)
    (by norm_num) (h6.trans (zero_smul ℤ _).symm)
  norm_num at h60

/-- **The pairing is the class of the link formed by the two links, and of no larger one.**
Over the integers at `A = -1` the empty links of the two solid tori pair to the class of the
empty link of the sphere, which is not the class of a non-empty framed link of the sphere,
although every framed link of the sphere contains the two empty links.  So no bilinear map
sends the classes of `L₁` and `L₂` to the class of every framed link that contains them. -/
theorem exists_hopfPairing_mk_mk_ne :
    ∃ (L₁ : FramedLink (𝓡 3) (cliffordSplitting oN hoN).lower)
      (L₂ : FramedLink (𝓡 3) (cliffordSplitting oN hoN).upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Subtype.val '' (L₁ : Set (cliffordSplitting oN hoN).lower) ∪
          Subtype.val '' (L₂ : Set (cliffordSplitting oN hoN).upper) ⊆
          (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        BHMVSpace.hopfPairing (cliffordSplitting oN hoN) ℤ (-1)
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℤ (-1) L₁)
            (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation ℤ (-1) L₂) ≠
          SkeinModule.mk (cliffordSplitting oN hoN).orientation ℤ (-1) L := by
  obtain ⟨K₁, hK₁⟩ := (cliffordSplitting oN hoN).isSplittingCollar.exists_coe_eq_collar_union
    (cliffordSplitting oN hoN).preserves_lower (cliffordSplitting oN hoN).coe_collar
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve 0 1 ×ˢ Icc (0 : ℝ) 1))
    (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  rw [FramedLink.coe_empty, union_empty, coe_ofSet_torusCurve_prod_Icc
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1) (zero_lt_one' ℝ)] at hK₁
  obtain ⟨K, hK⟩ := exists_coe_eq_union (cliffordSplitting oN hoN) K₁ ∅
  have hne : (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty := by
    rw [hK, hK₁]
    exact ⟨_, Or.inl ⟨_, ⟨((1, 1), 0), ⟨⟨1, by simp⟩, left_mem_Icc.2 zero_le_one⟩, rfl⟩, rfl⟩⟩
  refine ⟨∅, ∅, K, by simp [FramedLink.coe_empty], fun e => ?_⟩
  rw [hopfPairing_mk_mk (cliffordSplitting oN hoN) (L := ∅) (by simp [FramedLink.coe_empty])] at e
  exact mk_ne_mk_empty_int (cliffordSplitting oN hoN).orientation hne e.symm

end Clifford

/-! ### Every Heegaard splitting: the space of a surface and its operators -/

section Heegaard

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {R : Type*} [CommRing R]

/-- **The vectors of the space**: every vector of the space of a Heegaard splitting is the
vector of a skein of the first handlebody, and a skein gives the zero vector exactly when its
pairing with every skein of the second handlebody, read in the ground ring by the isomorphism
of the skein module of the sphere sending the empty link to `1`, vanishes. -/
theorem mk_eq_zero_iff_heegaard (s : HeegaardSplitting oF g) (A : Rˣ) :
    Function.Surjective (BHMVSpace.mk s R A) ∧
    ∃ e : SkeinModule s.orientation R A ≃ₗ[R] R,
      e (SkeinModule.mk s.orientation R A ∅) = 1 ∧
      ∀ u, BHMVSpace.mk s R A u = 0 ↔ ∀ v, e (BHMVSpace.hopfPairing s R A u v) = 0 := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  exact ⟨mk_surjective, e, he,
    fun u => mk_eq_zero_iff_of_injective (ε := e.toLinearMap) e.injective u⟩

/-- **The Hopf pairing of two framed links**: a framed link of the first handlebody and a framed
link of the second together form a framed link of the sphere, and the pairing of their classes
is the class of this union in the skein module of the sphere. -/
theorem hopfPairing_mk_mk_heegaard (s : HeegaardSplitting oF g) (A : Rˣ)
    (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper) :
    ∃ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) ∧
      BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A L₁)
        (SkeinModule.mk s.upperOrientation R A L₂) = SkeinModule.mk s.orientation R A L := by
  obtain ⟨L, hL⟩ := exists_coe_eq_union s L₁ L₂
  exact ⟨L, hL, hopfPairing_mk_mk s hL⟩

/-- **The vector of a framed link**: the vectors of the framed links of the first handlebody
span the space, isotopic links give the same vector, and a link gives the zero vector exactly
when its union with every framed link of the second handlebody has class zero in the skein
module of the sphere. -/
theorem ofLink_eq_zero_iff (s : HeegaardSplitting oF g) (A : Rˣ) :
    Submodule.span R (Set.range (BHMVSpace.ofLink s R A)) = ⊤ ∧
    (∀ L L' : FramedLink (𝓡 3) s.lower,
      L.IsotopicB L' → BHMVSpace.ofLink s R A L = BHMVSpace.ofLink s R A L') ∧
    ∀ L : FramedLink (𝓡 3) s.lower,
      BHMVSpace.ofLink s R A L = 0 ↔
        ∀ (L₂ : FramedLink (𝓡 3) s.upper)
          (K : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            Subtype.val '' (L : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
            SkeinModule.mk s.orientation R A K = 0 := by
  refine ⟨span_range_mk_mk, fun L L' h => ?_, fun L => ⟨fun h L₂ K hK => ?_, fun h => ?_⟩⟩
  · exact congrArg (BHMVSpace.mk s R A) (SkeinModule.mk_eq_of_isotopic _ R A h)
  · rw [← hopfPairing_mk_mk s hK]
    exact (mk_eq_zero_iff _).1 h _
  · refine (mk_eq_zero_iff _).2 fun v => ?_
    have key : BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A L) = 0 := by
      refine SkeinModule.hom_ext s.upperOrientation R A fun L₂ => ?_
      obtain ⟨K, hK⟩ := exists_coe_eq_union s L L₂
      rw [hopfPairing_mk_mk s hK, LinearMap.zero_apply]
      exact h L₂ K hK
    rw [key, LinearMap.zero_apply]

/-- **The action through the collar**, for every Heegaard splitting: every framed link of the
first handlebody is isotopic to one off the collar, and the class of a framed link `L` of the
thickened surface acts on the class of a framed link `L'` off the collar as the class of the
union of `L'` with the copy of `L` in the collar. -/
theorem collarAction_heegaard [T2Space F] (s : HeegaardSplitting oF g) (A : Rˣ) :
    (∀ L' : FramedLink (𝓡 3) s.lower, ∃ L'' : FramedLink (𝓡 3) s.lower,
      L'.IsotopicB L'' ∧ Disjoint (Set.range s.collar) (L'' : Set s.lower)) ∧
    ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
        collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A L)
          (SkeinModule.mk s.lowerOrientation R A L') = SkeinModule.mk s.lowerOrientation R A K := by
  refine ⟨fun L' => ?_, fun L L' K hoff hK => collarAction_mk_mk s hoff hK⟩
  obtain ⟨L'', -, hiso, hoff, -⟩ := exists_isotopic_off_collar s ∅ L'
  exact ⟨L'', hiso, hoff⟩

/-- **The skein module of the first handlebody is a module over the skein algebra of the
surface**, for every Heegaard splitting: through the collar the unit acts as the identity and a
product acts as the composition. -/
theorem collarAction_mul_heegaard [T2Space F] (s : HeegaardSplitting oF g) (A : Rˣ)
    (x y : SkeinAlgebra oF R A) (u : SkeinModule s.lowerOrientation R A) :
    collarAction s R A 1 u = u ∧
      collarAction s R A (x * y) u = collarAction s R A x (collarAction s R A y u) := by
  exact ⟨(collarAction_mul s x y u).2, (collarAction_mul s x y u).1⟩

/-- **The operator of a skein of the surface**: it sends the vector of every skein `u` of the
first handlebody to the vector of `x · u`; in particular the operator of a framed link `L` of
the thickened surface sends the vector of a framed link `L'` off the collar to the vector of
the union of `L'` with the copy of `L` in the collar. -/
theorem skeinOperator_mk (s : HeegaardSplitting oF g) (A : Rˣ) :
    (∀ (x : SkeinAlgebra oF R A) (u : SkeinModule s.lowerOrientation R A),
      skeinOperator s R A x (BHMVSpace.mk s R A u) = BHMVSpace.mk s R A (collarAction s R A x u)) ∧
    ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
        skeinOperator s R A (SkeinModule.mk (thickenedOrientation oF) R A L)
          (BHMVSpace.ofLink s R A L') = BHMVSpace.ofLink s R A K := by
  exact ⟨fun x u => skeinOperator_apply_mk s x u,
    fun L L' K hoff hK => skeinOperator_mk_mk s hoff hK⟩

/-- **The operators form a representation of the skein algebra of the surface**, over every
ring and at every unit: the operator of a product is the composition of the operators, the
operator of the unit is the identity, and the operator depends linearly on the skein. -/
theorem skeinOperator_mul [T2Space F] (s : HeegaardSplitting oF g) (A : Rˣ) :
    skeinOperator s R A 1 = 1 ∧
    (∀ x y : SkeinAlgebra oF R A,
      skeinOperator s R A (x * y) = skeinOperator s R A x * skeinOperator s R A y) ∧
    ∀ (r : R) (x y : SkeinAlgebra oF R A),
      skeinOperator s R A (r • x + y) = r • skeinOperator s R A x + skeinOperator s R A y := by
  exact ⟨(skeinOperator_mul_one s 1 1).2,
    fun x y => (skeinOperator_mul_one s x y).1,
    fun r x y => skeinOperator_add_smul s r x y⟩

/-- **The vector of the empty link is not zero**, for every Heegaard splitting, every
nontrivial ring and every unit `A`. -/
theorem ofLink_empty_ne_zero [Nontrivial R] (s : HeegaardSplitting oF g) (A : Rˣ) :
    BHMVSpace.ofLink s R A ∅ ≠ 0 := by
  exact mk_mk_empty_ne_zero_sphere s A

/-- **The first level**: at a fourth root of `-1` in a field, for instance at
`A = -exp(iπ/4)`, the parameter of the theory of level `k = 2`, the space of every Heegaard
splitting has dimension one, whatever the genus, the vector of every non-empty framed link of
the first handlebody is zero, and the operator of every non-empty framed link of the thickened
surface is zero. -/
theorem finrank_eq_one_heegaard {k : Type*} [Field k] (s : HeegaardSplitting oF g) {A : kˣ}
    (hA : (A : k) ^ 4 = -1) :
    Module.finrank k (BHMVSpace s k A) = 1 ∧
    (∀ L : FramedLink (𝓡 3) s.lower, (L : Set s.lower).Nonempty → BHMVSpace.ofLink s k A L = 0) ∧
    ∀ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)).Nonempty →
      skeinOperator s k A (SkeinModule.mk (thickenedOrientation oF) k A L) = 0 := by
  exact ⟨finrank_eq_one_of_pow_four s hA,
    fun L hL => mk_mk_eq_zero_of_pow_four s hA hL,
    fun L hL => skeinOperator_mk_eq_zero_of_pow_four s hA hL⟩

/-- **A framed link whose vector is not the vector of the empty link**: for a Heegaard
splitting along the torus and a fourth root of `-1` in a nontrivial ring, the band over the
longitude of the torus, pushed into the first handlebody through the collar, gives the zero
vector, and the empty link does not. -/
theorem exists_ofLink_ne_ofLink_empty [Nontrivial R]
    (s : HeegaardSplitting Surface.torusOrientation 1) {A : Rˣ} (hA : (A : R) ^ 4 = -1) :
    ∃ L : FramedLink (𝓡 3) s.lower, BHMVSpace.ofLink s R A L ≠ BHMVSpace.ofLink s R A ∅ := by
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve 1 0 ×ˢ Icc (0 : ℝ) 1))
    (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  rw [FramedLink.coe_empty, union_empty,
    coe_ofSet_torusCurve_prod_Icc isCoprime_one_left (zero_lt_one' ℝ)] at hK
  refine ⟨K, fun h => ofLink_empty_ne_zero s A ?_⟩
  rw [← h]
  refine mk_mk_eq_zero_of_pow_four s hA ?_
  rw [hK]
  exact ⟨s.collar ((1, 1), 0), ((1, 1), 0), ⟨⟨1, by simp⟩, left_mem_Icc.2 zero_le_one⟩, rfl⟩

/-- **The space of the torus at the levels of the theory**, for the Heegaard splitting along
the Clifford torus: at the parameter `A = -exp(iπ/(2k))` of the theory of level `k` the space
has dimension one for `k = 2` and dimension at least two for `k ≥ 3`; and at `A = 2` over the
rationals the vectors of the empty link and of the core of the first solid torus are linearly
independent. -/
theorem rank_cliffordSplitting
    (oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hoN : (thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar) :
    Module.finrank ℂ (BHMVSpace (cliffordSplitting oN hoN) ℂ
        (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * (2 : ℕ))))
          (neg_ne_zero.mpr (Complex.exp_ne_zero _)))) = 1 ∧
    (∀ k : ℕ, 3 ≤ k → 2 ≤ Module.rank ℂ (BHMVSpace (cliffordSplitting oN hoN) ℂ
        (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
          (neg_ne_zero.mpr (Complex.exp_ne_zero _))))) ∧
    LinearIndependent ℚ
      ![BHMVSpace.ofLink (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero) ∅,
        skeinOperator (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero)
          (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
          (BHMVSpace.ofLink (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero) ∅)] := by
  refine ⟨(rank_clifford_level hoN).1, (rank_clifford_level hoN).2, ?_⟩
  have e := (skeinOperator_mk (cliffordSplitting oN hoN) (Units.mk0 (2 : ℚ) two_ne_zero)).1
    (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
    (SkeinModule.mk _ ℚ (Units.mk0 2 two_ne_zero) ∅)
  rw [show BHMVSpace.ofLink (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero) ∅ =
    BHMVSpace.mk (cliffordSplitting oN hoN) ℚ (Units.mk0 2 two_ne_zero)
      (SkeinModule.mk _ ℚ (Units.mk0 2 two_ne_zero) ∅) from rfl, e]
  exact linearIndependent_clifford_rat hoN

/-- **The space of the torus, with nothing assumed**: there is a Heegaard splitting of genus one
of the 3-sphere whose handlebodies are the two solid tori bounded by the Clifford torus, with
the two-sided collar of the torus; its space has dimension one at the parameter of the theory
of level `2` and dimension at least two at the parameters of the levels `k ≥ 3`, and at `A = 2`
over the rationals the vectors of the empty link and of the core of the first solid torus are
linearly independent. -/
theorem exists_heegaardSplitting_clifford_rank :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ s.upper = Clifford.upper ∧ s.bicollar = Clifford.bicollar ∧
      Module.finrank ℂ (BHMVSpace s ℂ
        (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * (2 : ℕ))))
          (neg_ne_zero.mpr (Complex.exp_ne_zero _)))) = 1 ∧
      (∀ k : ℕ, 3 ≤ k → 2 ≤ Module.rank ℂ (BHMVSpace s ℂ
        (Units.mk0 (-Complex.exp (Complex.I * Real.pi / (2 * k)))
          (neg_ne_zero.mpr (Complex.exp_ne_zero _))))) ∧
      LinearIndependent ℚ
        ![BHMVSpace.ofLink s ℚ (Units.mk0 2 two_ne_zero) ∅,
          skeinOperator s ℚ (Units.mk0 2 two_ne_zero)
            (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
            (BHMVSpace.ofLink s ℚ (Units.mk0 2 two_ne_zero) ∅)] := by
  obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
  exact ⟨cliffordSplitting oN hoN, rfl, rfl, rfl, rank_cliffordSplitting oN hoN⟩

/-- **Two independent vectors for the Clifford torus**: for every Heegaard splitting whose
handlebodies are the two solid tori bounded by the Clifford torus, with the two-sided collar of
the torus, at `A = 2` over the rationals the vector of the empty link and its image under the
operator of the longitude `(1, 0)` are linearly independent, so the space has dimension at
least two. -/
theorem linearIndependent_ofLink_skeinOperator_clifford
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) :
    LinearIndependent ℚ
      ![BHMVSpace.ofLink s ℚ (Units.mk0 2 two_ne_zero) ∅,
        skeinOperator s ℚ (Units.mk0 2 two_ne_zero)
          (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
          (BHMVSpace.ofLink s ℚ (Units.mk0 2 two_ne_zero) ∅)] := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  exact (rank_cliffordSplitting o h4).2.2

/-- **The relations of Frohman and Gelca in the space of the torus**: for a Heegaard splitting
whose handlebodies are the two solid tori bounded by the Clifford torus, with the two-sided
collar of the torus, the operators of the elements `y · ((0, 1) + A² + A⁻²)` and
`y · ((1, 1) + A⁻³ (1, 0))` of the skein algebra of the torus kill the vector of the empty
link. -/
theorem skeinOperator_frohmanGelca (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) (A : Rˣ)
    (y : SkeinAlgebra Surface.torusOrientation R A) :
    skeinOperator s R A (y * (curveClass Surface.torusOrientation R A (torusCurve 0 1) +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • 1))
        (BHMVSpace.ofLink s R A ∅) = 0 ∧
    skeinOperator s R A (y * (curveClass Surface.torusOrientation R A (torusCurve 1 1) +
        ((A⁻¹ : Rˣ) : R) ^ 3 • curveClass Surface.torusOrientation R A (torusCurve 1 0)))
        (BHMVSpace.ofLink s R A ∅) = 0 := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  have e := (skeinOperator_mk (cliffordSplitting o h4) A).1
  exact ⟨(e _ (SkeinModule.mk _ R A ∅)).trans ((congrArg (BHMVSpace.mk (cliffordSplitting o h4)
      R A) (collarAction_mul_meridian_add h4 A y)).trans (map_zero _)),
    (e _ (SkeinModule.mk _ R A ∅)).trans ((congrArg (BHMVSpace.mk (cliffordSplitting o h4)
      R A) (collarAction_mul_torusCurve_one_one_add h4 A y)).trans (map_zero _))⟩

/-- **The operator of a curve of the torus on the vector of the empty link**: for a Heegaard
splitting whose handlebodies are the two solid tori bounded by the Clifford torus, with the
two-sided collar of the torus, the operator of the curve of slope `(p, q)` sends the vector of
the empty link to the vector of the band over this curve, between any two heights, pushed into
the first solid torus through the collar; and the curve of slope `(1, q)`, which runs once along
the core, gives `(-A³)^(-q)` times the vector given by the longitude `(1, 0)`. -/
theorem skeinOperator_torusCurve (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) (A : Rˣ) :
    (∀ {p q : ℤ}, IsCoprime p q → ∀ {a b : ℝ}, a < b → ∃ K : FramedLink (𝓡 3) s.lower,
      (K : Set s.lower) = s.collar '' (torusCurve p q ×ˢ Icc a b) ∧
      skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve p q))
        (BHMVSpace.ofLink s R A ∅) = BHMVSpace.ofLink s R A K) ∧
    ∀ q : ℤ, skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 q))
        (BHMVSpace.ofLink s R A ∅) =
      (((-(A ^ 3)) ^ (-q) : Rˣ) : R) •
        skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅) := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  refine ⟨fun {p q} hpq {a b} hab => ?_, fun q => skeinOperator_torusCurve_one_clifford h4 A q⟩
  obtain ⟨K, hK, e⟩ := collarAction_torusCurve_empty (R := R) h4 A hpq hab
  exact ⟨K, hK, ((skeinOperator_mk (cliffordSplitting o h4) A).1 _
    (SkeinModule.mk _ R A ∅)).trans (congrArg (BHMVSpace.mk (cliffordSplitting o h4) R A) e)⟩

/-- **The operator of the meridian on the torus**: for a Heegaard splitting whose handlebodies
are the two solid tori bounded by the Clifford torus, with the two-sided collar of the torus,
the vector of the empty link and the vector of the core of the first solid torus, its image
under the operator of the longitude `(1, 0)`, are eigenvectors of the operator of the meridian
`(0, 1)` with the eigenvalues `-(A² + A⁻²)` and `-(A⁴ + A⁻⁴)`; the vector of the core is not
zero when `A² + A⁻² ≠ 0`. -/
theorem skeinOperator_meridian (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) (A : Rˣ) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (BHMVSpace.ofLink s R A ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • BHMVSpace.ofLink s R A ∅) ∧
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅)) =
      -(((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅)) ∧
    ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) ≠ 0 →
      skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.ofLink s R A ∅) ≠ 0) := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  exact ⟨(skeinOperator_meridian_clifford h4 A).1, (skeinOperator_meridian_clifford h4 A).2,
    fun hδ => skeinOperator_longitude_ne_zero h4 A hδ⟩

/-- The Chebyshev polynomial `T_N` with `T_N(x + x⁻¹) = x^N + x^(-N)` (Mathlib's
`Polynomial.Chebyshev.C`) takes the value `(-1)^N (x^N + y^N)` at `-(x + y)` when `x y = 1`. -/
theorem eval_chebyshev_neg_add {x y : R} (h : x * y = 1) (N : ℕ) :
    (Polynomial.Chebyshev.C R N).eval (-(x + y)) = (-1) ^ N * (x ^ N + y ^ N) := by
  induction N using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp
  | more n ih0 ih1 =>
    have hC : Polynomial.Chebyshev.C R ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.C R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.C R (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.C_add_two R n
    rw [hC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0]
    linear_combination ((-1) ^ n * (x ^ n + y ^ n)) * h

/-- **The relation `T_N(ρ(γ)) = -2` on the torus**: for a Heegaard splitting whose handlebodies
are the two solid tori bounded by the Clifford torus, with the two-sided collar of the torus,
when `N` is odd and `A ^ (2 N) = 1`, as for a root of unity `A` of odd order `N`, the Chebyshev
polynomial `T_N` of the operator of the meridian sends the vector of the empty link and the
vector of the core of the first solid torus to `-2` times themselves. -/
theorem aeval_chebyshev_skeinOperator_meridian
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) (A : Rˣ) {N : ℕ}
    (hN : Odd N) (hA : (A : R) ^ (2 * N) = 1) :
    Polynomial.aeval (skeinOperator s R A
          (curveClass Surface.torusOrientation R A (torusCurve 0 1)))
        (Polynomial.Chebyshev.C R N) (BHMVSpace.ofLink s R A ∅) =
      (-2 : R) • BHMVSpace.ofLink s R A ∅ ∧
    Polynomial.aeval (skeinOperator s R A
          (curveClass Surface.torusOrientation R A (torusCurve 0 1)))
        (Polynomial.Chebyshev.C R N)
        (skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅)) =
      (-2 : R) • skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.ofLink s R A ∅) := by
  obtain ⟨e0, e1, -⟩ := skeinOperator_meridian (R := R) s hl hu hb A
  have hB : ((A⁻¹ : Rˣ) : R) ^ (2 * N) = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← Units.val_pow_eq_pow_val] at *
    rw [Units.val_eq_one] at hA ⊢
    rw [hA, inv_one]
  have hs : (-1 : R) ^ N = -1 := hN.neg_one_pow
  constructor
  · rw [Module.End.aeval_apply_of_mem_apply_eq_smul (e0.trans (neg_smul _ _).symm),
      eval_chebyshev_neg_add (by rw [mul_mul_mul_comm, Units.mul_inv, one_mul]) N, hs,
      ← pow_two, ← pow_two, ← pow_mul, ← pow_mul, hA, hB]
    norm_num
  · rw [Module.End.aeval_apply_of_mem_apply_eq_smul (e1.trans (neg_smul _ _).symm),
      eval_chebyshev_neg_add (by rw [← mul_pow, Units.mul_inv, one_pow]) N, hs,
      ← pow_mul, ← pow_mul, show 4 * N = 2 * N * 2 by ring, pow_mul, pow_mul _ (2 * N) 2, hA, hB]
    norm_num

/-- **The first level on the torus**: for a Heegaard splitting whose handlebodies are the two
solid tori bounded by the Clifford torus, with the two-sided collar of the torus, at a fourth
root of `-1` in a nontrivial ring the operator of the meridian kills the vector of the empty
link, which is not zero, so this operator is not the identity; and the vector of the core of the
first solid torus is zero. -/
theorem skeinOperator_meridian_of_pow_four [Nontrivial R]
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) (A : Rˣ)
    (hA : (A : R) ^ 4 = -1) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (BHMVSpace.ofLink s R A ∅) = 0 ∧
      skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1)) ≠ 1 ∧
      skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.ofLink s R A ∅) = 0 := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  have h' := skeinOperator_meridian_of_pow_four_clifford h4 A hA
  exact ⟨h'.1, h'.2.2, skeinOperator_longitude_of_pow_four h4 A hA⟩

/-- **The vector of the empty link is cyclic at the first level**: at a fourth root of `-1` in
a field every vector of the space of a Heegaard splitting is the image of the vector of the
empty link under the operator of a skein of the surface. -/
theorem exists_skeinOperator_ofLink_empty_eq [T2Space F] {k : Type*} [Field k]
    (s : HeegaardSplitting oF g) {A : kˣ} (hA : (A : k) ^ 4 = -1) (v : BHMVSpace s k A) :
    ∃ x : SkeinAlgebra oF k A, skeinOperator s k A x (BHMVSpace.ofLink s k A ∅) = v := by
  have h1 := (finrank_eq_one_heegaard s hA).1
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (ofLink_empty_ne_zero s A)).1 h1 v
  refine ⟨c • 1, ?_⟩
  have h2 := (skeinOperator_mul s A).2.2 c 1 0
  have h3 : skeinOperator s k A 0 = 0 := by
    have h4 := (skeinOperator_mul s A).2.2 (1 : k) 0 0
    rw [one_smul, add_zero, one_smul] at h4
    exact left_eq_add.1 h4
  rw [add_zero] at h2
  rw [h2, (skeinOperator_mul s A).1, h3, add_zero, LinearMap.smul_apply, Module.End.one_apply]

/-- **The eigenvalues of the meridian on the torus**: for a Heegaard splitting whose
handlebodies are the two solid tori bounded by the Clifford torus, with the two-sided collar of
the torus, let `vₙ` be the image of the vector of the empty link under the operator of
`S_n((1, 0))`, the vector of the core of the first solid torus coloured by the Chebyshev
polynomial `S_n`.  Then `ρ((0, 1)) vₙ = λₙ vₙ` with `λₙ = -(A^(2(n+1)) + A^(-2(n+1)))`, for
every `n`. -/
theorem skeinOperator_meridian_chebyshev (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) (A : Rˣ) (n : ℕ) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (skeinOperator s R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink s R A ∅)) =
      -((((A : R) ^ 2) ^ (n + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) •
        skeinOperator s R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink s R A ∅)) := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  exact skeinOperator_meridian_chebyshev_clifford h4 A n

/-- **The relation `T_N(ρ(γ)) = -2` on the vectors of the coloured core**: for a Heegaard
splitting whose handlebodies are the two solid tori bounded by the Clifford torus, with the
two-sided collar of the torus, when `N` is odd and `A ^ (2 N) = 1`, the Chebyshev polynomial
`T_N` of the operator of the meridian sends every vector `vₙ` to `-2 vₙ`. -/
theorem aeval_chebyshev_skeinOperator_meridian_chebyshev
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) (A : Rˣ) {N : ℕ}
    (hN : Odd N) (hA : (A : R) ^ (2 * N) = 1) (n : ℕ) :
    Polynomial.aeval (skeinOperator s R A
          (curveClass Surface.torusOrientation R A (torusCurve 0 1)))
        (Polynomial.Chebyshev.C R N)
        (skeinOperator s R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (BHMVSpace.ofLink s R A ∅)) =
      (-2 : R) • skeinOperator s R A
        (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (Polynomial.Chebyshev.S R n))
        (BHMVSpace.ofLink s R A ∅) := by
  have hB : ((A⁻¹ : Rˣ) : R) ^ (2 * N) = 1 := by
    calc ((A⁻¹ : Rˣ) : R) ^ (2 * N) = ((A⁻¹ : Rˣ) : R) ^ (2 * N) * (A : R) ^ (2 * N) := by
          rw [hA, mul_one]
      _ = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  have hx : ∀ x : R, x ^ (2 * N) = 1 → ((x ^ 2) ^ (n + 1)) ^ N = 1 := fun x h => by
    rw [← pow_mul, ← pow_mul, show 2 * ((n + 1) * N) = 2 * N * (n + 1) by ring, pow_mul, h, one_pow]
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul
      ((skeinOperator_meridian_chebyshev s hl hu hb A n).trans (neg_smul _ _).symm),
    eval_chebyshev_neg_add (by rw [← mul_pow, ← mul_pow, Units.mul_inv, one_pow, one_pow]) N,
    hN.neg_one_pow, hx _ hA, hx _ hB]
  norm_num

/-- **Independent vectors and the dimension at a root of unity**: for a Heegaard splitting
whose handlebodies are the two solid tori bounded by the Clifford torus, with the two-sided
collar of the torus, over a field in which `q = A²` is a primitive root of unity of order `M`,
the vectors `v₀, …, v_(d-1)` are linearly independent when `2 d < M`, so the space has dimension
at least `d`. -/
theorem linearIndependent_skeinOperator_chebyshev {k : Type*} [Field k]
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) {A : kˣ} {M d : ℕ}
    (hA : IsPrimitiveRoot ((A : k) * (A : k)) M) (hd : 2 * d < M) :
    (LinearIndependent k fun n : Fin d =>
      skeinOperator s k A
        (Polynomial.aeval (curveClass Surface.torusOrientation k A (torusCurve 1 0))
          (Polynomial.Chebyshev.S k (n : ℕ)))
        (BHMVSpace.ofLink s k A ∅)) ∧
    (d : Cardinal) ≤ Module.rank k (BHMVSpace s k A) := by
  obtain ⟨S, φ, ψ, e₁, e₂, c, f₁, f₂, hS, l, u, r₁, r₂, o, b, h2, h3, h4, h5, h6, h7⟩ := s
  dsimp only at hl hu hb
  subst hl hu hb
  exact ⟨linearIndependent_skeinOperator_chebyshev_clifford h4 hA hd,
    le_rank_clifford_of_isPrimitiveRoot h4 hA hd⟩

/-- **The dimension in genus one at a root of unity of odd order**: for a Heegaard splitting
whose handlebodies are the two solid tori bounded by the Clifford torus, with the two-sided
collar of the torus, over a field in which `A` is a primitive root of unity of odd order `N`,
the space has dimension at least `(N - 1) / 2`: the vectors `vₙ` with `0 ≤ n ≤ (N - 3) / 2` are
linearly independent. -/
theorem le_rank_of_isPrimitiveRoot_of_odd {k : Type*} [Field k]
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) {A : kˣ} {N : ℕ}
    (hN : Odd N) (hA : IsPrimitiveRoot (A : k) N) :
    (((N - 1) / 2 : ℕ) : Cardinal) ≤ Module.rank k (BHMVSpace s k A) := by
  have hq := hA.pow_of_coprime 2 (Nat.coprime_two_left.2 hN)
  rw [sq] at hq
  obtain ⟨m, rfl⟩ := hN
  exact (linearIndependent_skeinOperator_chebyshev s hl hu hb hq (by omega)).2

end Heegaard

end

end BHMVSpaceSanity

end WRT
