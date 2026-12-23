/-
Tests for the quantum invariant of closed extended 3-manifolds and for the vector spaces of the
universal construction.
-/
import Canon.WRT.TQFT
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.Action
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreFilling
import Canon.Lemmas.LinkPoly.BracketLoopOne
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkOperator
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs
import Canon.Lemmas.WRT.SurgeryTransport
import Canon.WRT.Pair.Sanity
import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.ComponentCountUnion
import Canon.WRT.TQFT.Witnesses.TorusRank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Canon.Lemmas.Supplements.StateSpaces.RegularValues

/-!
# Tests for `WRT.IsExtendedValue`, `WRT.StateSpace` and `WRT.StateSpace.mk`

## The invariant `θ_p`

* An extended bordism without points has exactly one value, `κ ^ n` for the weight `n`; one with
  an end that has a point has none.
* A closed extended 3-manifold of weight `n` has exactly the values `κ ^ n v`, where `v` runs
  over the values of the same manifold and link with the weight `0`.
* A connected closed extended 3-manifold with a framed link has exactly the values
  `κ ^ n * v`, where `v` is a value of the invariant of Reshetikhin and Turaev of the manifold
  with the framed link.  Every connected closed oriented 3-manifold `M` with a framed link `L`
  occurs, and with the weight `0` its values are exactly those of `⟨M, L⟩`.
* The 3-sphere of weight `n`: with the empty link it has the value `κ ^ n η`, which at `p = 2r`
  and `A = exp (π i / (2r))` and weight `0` is `√(2/r) sin (π/r)`; with an unknot of framing `m`
  it has the value `κ ^ n η (-A³) ^ m (-A² - A⁻²)`; and a framed link presented by a diagram
  without surgery components has the value `κ ^ n η ⟨L⟩`.
* Where `κ` is not zero the values are multiplicative for disjoint unions; the disjoint union of
  two 3-spheres of weights `n` and `n'` has the value `κ ^ (n + n') η²`.
* Where the constant `η` vanishes, for instance at `A = 1`, every value of a manifold with a
  point is zero.

## The constant `κ`

* The colours, the Kirby colour with its twists and the constant `κ` as functions of `A`: at
  `p = 5` the colours `0, 2` and `κ = η (1 + (A⁴ + 1 + A⁻⁴)² A⁸)`; at `p = 6` the colours `0, 1`
  and `κ = η (1 - (A² + A⁻²)² A³)`; the empty 3-manifold of weight `n` has the `n`-th powers of
  these as values, for every unit `A`.
* Closed forms at roots of unity: `κ = (1 - i) / √2` at `p = 6` and `A = exp (π i / 6)`;
  `κ = exp (-(3/r + (r+1)/4) π i)` at `p = r` odd and `A = exp (π i / r)`, which is
  `exp (-π i / 10)` at `p = 5`.  So the empty 3-manifold of weight `n` has the values
  `((1 - i) / √2) ^ n`, `exp (-(3/r + (r+1)/4) π i) ^ n` and `exp (-π i / 10) ^ n` there, and
  the 3-sphere of weight `n` has the value `((1 - i) / √2) ^ n / √2` at `p = 6`.
* At `p = 2r` and a primitive `4r`-th root of unity the empty 3-manifold of weight `-1` has the
  value `η ⟨ω⟩_{U₋}`; and the 3-sphere of weight `n`, presented by the circle with framing `±1`
  as a surgery component carrying the Kirby colour, has the value `κ ^ n η² κ ^ (∓1) ⟨ω⟩_{U_±}`,
  which is `κ ^ n η`.

## The universal construction

* The vectors of the 3-manifolds with boundary `S` span `V_p(S)`.
* Every assignment of values of `θ_p` to the gluings with a fixed 3-manifold `N` with boundary
  `S` is a linear functional on `V_p(S)`; a combination of vectors is zero exactly when all
  these functionals kill it, and two 3-manifolds give the same vector exactly when all these
  assignments agree on them.
* For the surface without points, pairing with the empty 3-manifold of weight `m` sends the
  vector of the empty 3-manifold of weight `n` to `κ ^ (n + m)`; for `m = 0` this is the value
  `θ_p` of the empty 3-manifold, as for the isomorphism `V_p(∅) ≅ ℂ` of the source.  So the
  vector of the empty 3-manifold is not zero and `V_p(∅)` is not the zero space.
* Where the constant `η` vanishes, for instance at `A = 1`, the vector of every 3-manifold with a
  point is zero, for instance the vector of the 3-sphere: the formal combinations are really
  divided.
* Where the constant `η` is not zero, the vector of the 3-sphere is not zero; and at `p = 4` and
  a primitive eighth root of unity the 3-sphere contains a framed link whose vector is different
  from the vector of the 3-sphere with the empty link: the vectors see the framed links.
* In the regime of the source, `p = 2r` with `r ≥ 3` and a primitive `4r`-th root of unity: the
  pairing with the 3-sphere of weight `n'` is a linear functional on `V_p(∅)` which sends the
  vector of the 3-sphere of weight `n` with an unknot of framing `m` to
  `κ ^ (n + n') η² (-A³) ^ m (-A² - A⁻²)`, not zero, and with the empty link to `κ ^ (n + n') η²`:
  the values of `θ_p` on the disjoint union of the two spheres.
* In the same regime, across a surface with points: the 3-sphere of weight `0` is a gluing along
  the 2-sphere of two 3-manifolds with boundary the 2-sphere, and the pairing with the second is
  a linear functional on `V_p(S²)` which sends the vector of the first to `η`, the value of the
  3-sphere, not zero.  So `V_p(S²)` is not the zero space.
* In the same regime the pairing sees the framed link of the second manifold: the pairing with
  the 3-sphere of weight `n'` and an unknot of framing `m` in it sends the vector of the 3-sphere
  of weight `n` with the empty link to `κ ^ (n + n') η² (-A³) ^ m (-A² - A⁻²)`, not zero.

* At `p = 2r`, `r ≥ 3`, and a primitive `4r`-th root of unity there is an extended surface with a
  point, the 2-sphere, whose space is not zero.
* At every primitive `2p`-th root of unity the space of the torus contains `(p - 1) / 2`
  independent vectors, its dimension in the source, and for `p ≥ 3` the space of the disjoint union
  of two tori contains `((p - 1) / 2) ^ 2`: the values of `θ_p` on the gluings with solid tori form
  a regular matrix, and those of disjoint unions are products.
* With no hypothesis on `θ_p`, gluing mapping cylinders makes the diffeomorphisms of the surface act
  on its space by linear automorphisms, composites going to composites up to the weight; and
  diffeomorphic surfaces have isomorphic spaces, whatever their Lagrangian subspaces.
* If every closed extended 3-manifold has a value of `θ_p`, glued values are unique and `κ` is
  not zero, then the vector of a closed manifold is its value times the vector of the empty one,
  and `V_p(∅)` is one-dimensional: the axiom `V(∅) = ℂ`.
* If every gluing has exactly one value, `V_p(S)` is the space `UniversalConstruction.space` of
  the matrix of the pairing, with the same generators.
* Where the values are unique and `κ` is not zero the weights are no datum of the space: `V_p(S)` is
  the universal construction applied to plain 3-manifolds with framed links.  At `p = 3` and
  `A = exp (π i / 3)` this needs no hypothesis.
* At `p = 3` and `A = exp (π i / 3)`, a root of unity of the `SO(3)` theory, uniqueness is proved
  here: every value of a closed extended 3-manifold with any framed link is `1`.  So without any
  hypothesis the kernel does not depend on the choice of values, a combination of vectors is
  zero exactly when for every `N` the coefficients of the pieces with a valued gluing sum to
  zero, the weight does not change a vector, and the 3-manifolds of weight `0` span.
* Where the values of `θ_p` on gluings are unique, as the theorem of the field theory says at
  roots of unity of order `2p`, the space is the quotient by the right kernel of the pairing, a
  change of the weight of a 3-manifold multiplies its vector by a power of `κ`, and the
  3-manifolds of weight `0` span.
* The torus: a solid torus without a link and the same solid torus with a band around its core
  have independent vectors, so `V_p(T²)` has dimension at least two at every primitive `2p`-th root
  of unity with `p ≥ 5`.

## The functor and the mapping class group

* Where the values of `θ_p` are unique, every extended bordism from `S` to `S'` with a framed link
  has exactly one map `V_p(S) → V_p(S')`, the gluing; the maps of two bordisms compose to the map
  of their gluing, and the mapping cylinder of the identity acts as the identity.
* Every orientation-preserving diffeomorphism of the surface acts on `V_p(S)` by its mapping
  cylinder, with no hypothesis, and these maps compose as the extended mapping classes do; where the
  values are unique, the mapping class group acts up to scalars, in exactly one way.
* The Dehn twist of the torus fixes the vector of a solid torus without a link and turns the bands
  around its core once more; from `p = 5` on it does not act as a scalar.
-/

namespace WRT.TQFTSanity

open scoped Manifold ContDiff
open BordismB

variable {p : ℕ} {A : ℂˣ}

/-! ### Values of the invariant of closed extended 3-manifolds -/

/-- Value. An extended bordism without points has the value `κ ^ n`, where `n` is its weight,
and no other value. -/
theorem isExtendedValue_iff_of_isEmpty {E E' : ExtendedSurface} (X : ExtendedBordismB E E')
    [IsEmpty X.toBordismB.carrier] (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (z : ℂ) : IsExtendedValue p A X L z ↔ z = kappa p A ^ X.weight := by
  constructor
  · rintro ⟨-, -, n, U, v, hconn, -, -, -, rfl⟩
    have hn : IsEmpty (Fin n) := ⟨fun i => by
      obtain ⟨x, -⟩ := (hconn i).nonempty
      exact isEmptyElim x⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  · rintro rfl
    refine ⟨Function.isEmpty X.toBordismB.inEnd, Function.isEmpty X.toBordismB.outEnd,
      0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_,
      fun i => i.elim0, ?_⟩
    · exact Set.eq_univ_of_forall fun x => isEmptyElim x
    · rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- Value. The empty 3-manifold with weight `n`, as an extended bordism between two extended
surfaces without points, has the value `κ ^ n` and no other value. -/
theorem isExtendedValue_emptyBordism_iff (p : ℕ) (A : ℂˣ) (E E' : ExtendedSurface)
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (n : ℤ) (z : ℂ) :
    IsExtendedValue p A
        (⟨emptyBordism E.surface E'.surface, n⟩ : ExtendedBordismB E E') ∅ z ↔
      z = kappa p A ^ n :=
  isExtendedValue_iff_of_isEmpty _ _ z

/-- Example. The empty 3-manifold with weight `0` has the value `1`. -/
theorem isExtendedValue_emptyBordism_zero (p : ℕ) (A : ℂˣ) :
    IsExtendedValue p A
      (⟨emptyBordism _ _, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
      1 := by
  rw [isExtendedValue_emptyBordism_iff, zpow_zero]

/-- Property. A connected closed extended 3-manifold has only values of the form `κ ^ n * v`,
where `n` is its weight and `v` is a value of the invariant of Reshetikhin and Turaev of the
manifold with its framed link. -/
theorem exists_isPairValue_of_isExtendedValue {E E' : ExtendedSurface}
    {X : ExtendedBordismB E E'} [ConnectedSpace X.toBordismB.carrier]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z) :
    ∃ v, IsPairValue p A X.toBordismB.carrier X.toBordismB.orientation L v ∧
      z = kappa p A ^ X.weight * v := by
  obtain ⟨-, -, n, U, v, hconn, hdisj, hcover, hval, rfl⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.toBordismB.carrier)
  have hx₀ : x₀ ∈ ⋃ i, (U i : Set X.toBordismB.carrier) := hcover ▸ Set.mem_univ x₀
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hx₀
  have hnot : ∀ j, j ≠ i₀ → ∀ x, x ∈ U j → x ∉ U i₀ := fun j hj x hxj hxi =>
    (hdisj j i₀ hj).le_bot (show x ∈ U j ⊓ U i₀ from ⟨hxj, hxi⟩)
  have hcompl : (U i₀ : Set X.toBordismB.carrier)ᶜ =
      ⋃ j ∈ {j | j ≠ i₀}, (U j : Set X.toBordismB.carrier) := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ ⋃ i, (U i : Set X.toBordismB.carrier) := hcover ▸ Set.mem_univ x
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx'
      refine Set.mem_iUnion₂.2 ⟨j, ?_, hj⟩
      rintro rfl
      exact hx hj
    · intro hx
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
      exact hnot j hj x hxj
  have hclopen : IsClopen (U i₀ : Set X.toBordismB.carrier) := by
    refine ⟨⟨?_⟩, (U i₀).isOpen⟩
    rw [hcompl]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  have huniv : (U i₀ : Set X.toBordismB.carrier) = Set.univ := hclopen.eq_univ ⟨x₀, hi₀⟩
  have hmem : ∀ x : X.toBordismB.carrier, x ∈ U i₀ := fun x => by
    rw [← SetLike.mem_coe, huniv]
    exact Set.mem_univ x
  have hall : ∀ j, j = i₀ := by
    intro j
    by_contra hne
    obtain ⟨y, hy⟩ := (hconn j).nonempty
    exact hnot j hne y hy (hmem y)
  have hprod : ∏ i, v i = v i₀ :=
    Fintype.prod_eq_single i₀ fun j hj => absurd (hall j) hj
  obtain ⟨oU, Λ, hpres, hΛ, hpair⟩ := hval i₀
  let φ : U i₀ ≃ₜ X.toBordismB.carrier :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hmem x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  refine ⟨v i₀, hpair.of_homeomorph φ contMDiff_subtype_val hpres ?_, by rw [hprod]⟩
  rw [hΛ]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hmem x⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

/-- Value. A connected closed extended 3-manifold with a framed link has exactly the values
`κ ^ n * v`, where `n` is its weight and `v` is a value of the invariant of Reshetikhin and
Turaev of the manifold with the framed link: one component, and the weight enters through the
factor `κ ^ n`. -/
theorem isExtendedValue_iff_of_connectedSpace {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (X : ExtendedBordismB E E')
    [ConnectedSpace X.toBordismB.carrier]
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ) :
    IsExtendedValue p A X L z ↔
      ∃ v, IsPairValue p A X.toBordismB.carrier X.toBordismB.orientation L v ∧
        z = kappa p A ^ X.weight * v := by
  constructor
  · intro h
    exact exists_isPairValue_of_isExtendedValue h
  · rintro ⟨v, hv, rfl⟩
    exact IsExtendedValue.of_isPairValue hv

/-- Property. The invariant of the pair given back: with the weight `0`, the values of a connected
closed 3-manifold with a framed link are exactly those of `⟨M, L⟩` of Reshetikhin and Turaev. -/
theorem isExtendedValue_weight_zero_iff {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (M : BordismB E.surface E'.surface) [ConnectedSpace M.carrier]
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier) (z : ℂ) :
    IsExtendedValue p A (⟨M, 0⟩ : ExtendedBordismB E E') L z ↔
      IsPairValue p A M.carrier M.orientation L z := by
  have : ConnectedSpace (⟨M, 0⟩ : ExtendedBordismB E E').toBordismB.carrier :=
    ‹ConnectedSpace M.carrier›
  rw [isExtendedValue_iff_of_connectedSpace]
  simp only [zpow_zero, one_mul]
  exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun h => ⟨z, h, rfl⟩⟩

/-- Property. The invariant of a closed pair `(M, L)` given back, for every closed 3-manifold: a
connected closed oriented 3-manifold `M` with a framed link `L` in it is an extended bordism of
weight `0` between empty surfaces, and its values are exactly those of `⟨M, L⟩` of Reshetikhin and
Turaev.  The same manifold with the weight `n` has these values times `κ ^ n`. -/
theorem isExtendedValue_ofClosed_iff (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    [BoundarylessManifold (𝓡∂ (2 + 1)) M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) M) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M) (z : ℂ) :
    (IsExtendedValue p A
        (⟨ofClosed M o, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L z ↔
      IsPairValue p A M o L z) ∧
    ∀ n : ℤ, IsExtendedValue p A
        (⟨ofClosed M o, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L z ↔
      ∃ v, IsPairValue p A M o L v ∧ z = kappa p A ^ n * v := by
  have hM : ConnectedSpace (ofClosed M o :
      BordismB ExtendedSurface.empty.surface ExtendedSurface.empty.surface).carrier :=
    ‹ConnectedSpace M›
  refine ⟨isExtendedValue_weight_zero_iff (ofClosed M o) L z, fun n => ?_⟩
  have : ConnectedSpace (⟨ofClosed M o, n⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty).toBordismB.carrier := hM
  exact isExtendedValue_iff_of_connectedSpace (⟨ofClosed M o, n⟩ : ExtendedBordismB _ _) L z

/-- Value. Where the constant `η` vanishes, every value of an extended bordism with a point is
zero: each component contributes the factor `η ^ (1 + n)` of the surgery formula. -/
theorem eq_zero_of_isExtendedValue_of_eta_eq_zero {E E' : ExtendedSurface}
    {X : ExtendedBordismB E E'} [Nonempty X.toBordismB.carrier]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z) (hη : eta p A = 0) : z = 0 := by
  obtain ⟨-, -, n, U, v, -, -, hcover, hval, rfl⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.toBordismB.carrier)
  have hx₀ : x₀ ∈ ⋃ i, (U i : Set X.toBordismB.carrier) := hcover ▸ Set.mem_univ x₀
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.1 hx₀
  obtain ⟨oU, Λ, -, -, hpair⟩ := hval i₀
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hpair.eq_zero_of_eta_eq_zero hη), mul_zero]

/-- Value. At `A = 1`, where `A² = A⁻²`, every value of an extended bordism with a point is
zero, whatever `p` is: the theory needs a root of unity of order `2p`. -/
theorem isExtendedValue_one_eq_zero (p : ℕ) {E E' : ExtendedSurface} (X : ExtendedBordismB E E')
    [Nonempty X.toBordismB.carrier] (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (z : ℂ) (h : IsExtendedValue p 1 X L z) : z = 0 :=
  eq_zero_of_isExtendedValue_of_eta_eq_zero h (by simp [eta])

/-- Non-example. An extended bordism with an end that has a point has no value, for any `p` and
`A`: neither the cylinder over a surface with a point nor a ball bounding the 2-sphere is a
closed 3-manifold. -/
theorem not_isExtendedValue_cylinder (p : ℕ) (A : ℂˣ) (S : ExtendedSurface)
    [Nonempty S.surface.carrier]
    (L : Skein.FramedLink (𝓡∂ (2 + 1))
      (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian).toBordismB.carrier)
    (z : ℂ) :
    ¬ IsExtendedValue p A (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      L z :=
  fun h => h.1.false (Classical.arbitrary S.surface.carrier)

/-! ### Values at roots of unity: the 3-sphere -/

/-- The extended 3-sphere is connected. -/
theorem connectedSpace_extendedSphere (n : ℤ) :
    ConnectedSpace (extendedSphere n).toBordismB.carrier := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)

/-- Value. `⟨S³⟩ = η`: the 3-sphere with the weight `n` and the empty link has the value
`κ ^ n η`, for every `p` and every unit `A`. -/
theorem isExtendedValue_extendedSphere (p : ℕ) (A : ℂˣ) (n : ℤ) :
    IsExtendedValue p A (extendedSphere n) ∅ (kappa p A ^ n * eta p A) := by
  have := connectedSpace_extendedSphere n
  have h := (PairSanity.isPairValue_sphere p A).overHalfSpace
  rw [Skein.FramedLink.map_empty] at h
  exact IsExtendedValue.of_isPairValue (X := extendedSphere n) h

/-- Value. The `SU(2)` theory at an actual root of unity: at `p = 2r`, `r ≥ 1`, and
`A = exp (π i / (2r))`, of order `4r`, the 3-sphere with the weight `0` and the empty link has
the value `√(2/r) sin (π/r)`, which is not zero for `r ≥ 2`. -/
theorem isExtendedValue_extendedSphere_two_mul (r : ℕ) (A : ℂˣ) (hr : 1 ≤ r)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * r))) :
    IsExtendedValue (2 * r) A (extendedSphere 0) ∅
      ((Real.sqrt (2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) := by
  have := connectedSpace_extendedSphere 0
  have h := (PairSanity.isPairValue_sphere_two_mul r A hr hA).overHalfSpace
  rw [Skein.FramedLink.map_empty] at h
  have h' := IsExtendedValue.of_isPairValue (X := extendedSphere 0) h
  rwa [extendedSphere_weight, zpow_zero, one_mul] at h'

/-- Value. `⟨S³, L⟩ = η ⟨L⟩` for the unknot: for every integer `m` the 3-sphere contains a
non-empty framed link, an annulus around an unknot whose edge links the core `m` times, such
that the 3-sphere of weight `n` with this link has the value `κ ^ n η (-A³) ^ m (-A² - A⁻²)`,
for every `p` and every unit `A`. -/
theorem exists_isExtendedValue_extendedSphere_unknot (n m : ℤ) :
    ∃ Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n).toBordismB.carrier,
      (Λ : Set (extendedSphere n).toBordismB.carrier).Nonempty ∧
        ∀ (p : ℕ) (A : ℂˣ), IsExtendedValue p A (extendedSphere n) Λ
          (kappa p A ^ n * (eta p A *
            ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  have := connectedSpace_extendedSphere n
  let o : PairSanity.circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  obtain ⟨Λ, hne, -, hval⟩ := PairSanity.isPairValue_sphere_unknot m o
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  refine ⟨Λ.map ψ, ?_, fun p A => ?_⟩
  · have hc : ((Λ.map ψ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n).toBordismB.carrier) :
        Set (extendedSphere n).toBordismB.carrier) = ψ '' (Λ : Set _) :=
      Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ
    rw [hc]
    exact hne.image ψ
  · exact IsExtendedValue.of_isPairValue (X := extendedSphere n) (hval p A).overHalfSpace

/-- Property. `⟨S³, L⟩ = η ⟨L⟩` in general: a connected closed extended 3-manifold of weight `n`
with a framed link which is presented by a framed link diagram `(D, f)` without surgery
components, so that the manifold is a 3-sphere, has the value `κ ^ n η ⟨L⟩`, where `⟨L⟩` is the
Kauffman bracket of the framed link: the state sum of `D` times `(-A³) ^ (f a - w a)` for every
component `a` with writhe `w a`. -/
theorem isExtendedValue_of_isPairDiagram_false {E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (X : ExtendedBordismB E E')
    [ConnectedSpace X.toBordismB.carrier]
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (p : ℕ) (A : ℂˣ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ)
    (h : IsPairDiagram D o f (fun _ => false) X.toBordismB.carrier X.toBordismB.orientation L) :
    IsExtendedValue p A X L (kappa p A ^ X.weight * (eta p A *
      ((∏ a, (((-A ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * LinkPoly.bracketAt A D))) :=
  IsExtendedValue.of_isPairValue
    (PairSanity.isPairValue_of_isPairDiagram_false _ _ _ _ _ L p A D o f h)

/-! ### The constant `κ`: colours, twists and closed forms -/

/-- Value. The Kirby colour and the constant `κ` of the `SO(3)` theory at `p = 5`, for every unit
`A`: the colours are `0` and `2`; the Kirby colour with `k` full twists is
`1 + (A⁴ + 1 + A⁻⁴) A ^ (8k) (z² - 1)`, as `e_2 = z² - 1` has the bracket `A⁴ + 1 + A⁻⁴` and the
twist factor `A⁸`; and `κ = η (1 + (A⁴ + 1 + A⁻⁴)² A⁸)`. -/
theorem kappa_five (A : ℂˣ) :
    levelColours 5 = {0, 2} ∧
      (∀ k : ℤ, twistedColor A (levelColours 5) k =
        1 + Polynomial.C (((A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) * (((A ^ 8) ^ k : ℂˣ) : ℂ)) *
          (Polynomial.X ^ 2 - 1)) ∧
      kappa 5 A =
        eta 5 A * (1 + ((A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) ^ 2 * (A : ℂ) ^ 8) := by
  have hl : levelColours 5 = {0, 2} := by decide
  have hS2 : Polynomial.Chebyshev.S ℂ (2 : ℕ) = Polynomial.X ^ 2 - 1 := by
    have h := Polynomial.Chebyshev.S_two ℂ
    exact_mod_cast h
  have hS0 : Polynomial.Chebyshev.S ℂ (0 : ℕ) = 1 := by
    have h := Polynomial.Chebyshev.S_zero ℂ
    exact_mod_cast h
  have hinv : ((A ^ 2 : ℂˣ) : ℂ) * (((A ^ 2)⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hinv' : (((A ^ 2)⁻¹ : ℂˣ) : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by simp
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have htw0 : twistFactor A 0 = 1 := by simp [twistFactor]
  have htw2 : twistFactor A 2 = A ^ 8 := by simp [twistFactor]
  have hev : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).eval
      (-((A ^ 2 : ℂˣ) : ℂ) - (((A ^ 2)⁻¹ : ℂˣ) : ℂ)) =
        (A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [hinv', Units.val_pow_eq_pow_val]
    linear_combination (2 * (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 2) * hAA
  have htc : ∀ k : ℤ, twistedColor A (levelColours 5) k =
      1 + Polynomial.C (((A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) * (((A ^ 8) ^ k : ℂˣ) : ℂ)) *
        (Polynomial.X ^ 2 - 1) := by
    intro k
    unfold twistedColor
    rw [hl, Finset.sum_pair (by norm_num), hS0, hS2, htw0, htw2, hev]
    simp
  refine ⟨hl, htc, ?_⟩
  unfold kappa colouredStabilizer
  rw [htc 1]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    zpow_one]
  rw [hev, Units.val_pow_eq_pow_val]
  ring

/-- Value. The Kirby colour and the constant `κ` of the `SU(2)` theory at `p = 6`, that is
`r = 3`, for every unit `A`: the colours are `0` and `1`; the Kirby colour with `k` full twists
is `1 + (-A² - A⁻²) (-A³) ^ k z`; and `κ = η (1 - (A² + A⁻²)² A³)`. -/
theorem kappa_six (A : ℂˣ) :
    levelColours 6 = {0, 1} ∧
      (∀ k : ℤ, twistedColor A (levelColours 6) k =
        1 + Polynomial.C ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (((-A ^ 3) ^ k : ℂˣ) : ℂ)) *
          Polynomial.X) ∧
      kappa 6 A = eta 6 A * (1 - ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (A : ℂ) ^ 3) := by
  have hl : levelColours 6 = {0, 1} := by decide
  have hS1 : Polynomial.Chebyshev.S ℂ (1 : ℕ) = Polynomial.X := by
    have h := Polynomial.Chebyshev.S_one ℂ
    exact_mod_cast h
  have hS0 : Polynomial.Chebyshev.S ℂ (0 : ℕ) = 1 := by
    have h := Polynomial.Chebyshev.S_zero ℂ
    exact_mod_cast h
  have hinv' : (((A ^ 2)⁻¹ : ℂˣ) : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by simp
  have htw0 : twistFactor A 0 = 1 := by simp [twistFactor]
  have htw1 : twistFactor A 1 = -A ^ 3 := by simp [twistFactor]
  have htc : ∀ k : ℤ, twistedColor A (levelColours 6) k =
      1 + Polynomial.C ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (((-A ^ 3) ^ k : ℂˣ) : ℂ)) *
        Polynomial.X := by
    intro k
    unfold twistedColor
    rw [hl, Finset.sum_pair (by norm_num), hS0, hS1, htw0, htw1]
    simp
  refine ⟨hl, htc, ?_⟩
  unfold kappa colouredStabilizer
  rw [htc 1]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, zpow_one]
  rw [hinv']
  simp only [Units.val_neg, Units.val_pow_eq_pow_val]
  ring

/-- Value. The constant `κ` of the `SU(2)` theory at `p = 6` in closed form: at the root of unity
`A = exp (π i / 6)` of order `12`, where `η = 1 / √2` and `⟨ω⟩_{U₊} = 1 - A³ = 1 - i`, it is
`(1 - i) / √2`, the root of unity `exp (-π i / 4)`. -/
theorem kappa_six_exp (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 6)) :
    kappa 6 A = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  have hA' : (A : ℂ) = Complex.exp (Real.pi * Complex.I / ((6 : ℕ) : ℂ)) := by
    rw [hA]
    norm_num
  have hη := PairSanity.eta_exp 6 A (by norm_num) hA'
  have h3 : (A : ℂ) ^ 3 = Complex.I := by
    rw [hA, ← Complex.exp_nat_mul]
    rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) = Real.pi / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hA, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) = (Real.pi : ℂ) / 3 * Complex.I by
        push_cast; ring]
    have hc := Complex.ofReal_cos (Real.pi / 3)
    rw [Real.cos_pi_div_three, Complex.cos, neg_mul] at hc
    push_cast at hc
    linear_combination (-2 : ℂ) * hc
  have hsin : Real.sin (2 * Real.pi / ((6 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring]
    exact Real.sin_pi_div_three
  have h6 : Real.sqrt ((6 : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (((6 : ℕ)) : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hηv : eta 6 A = 1 / (Real.sqrt 2 : ℂ) := by
    rw [hη, hsin, h6]
    push_cast
    have hs2' : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs2
    have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs3
    field_simp
  rw [(kappa_six A).2.2, h2, h3, hηv]
  ring

/-- Value. The constant `κ` of the `SO(3)` theory in closed form: at `p = r` odd, `r ≥ 3`, and
the root of unity `A = exp (π i / r)` of order `2r`, the Gauss sum `κ = η ⟨ω⟩_{U₊}` over the even
colours `0, 2, …, r - 3` is `exp (-(3/r + (r+1)/4) π i)`; for `r = 5` this is `exp (-π i / 10)`,
which is not real, and for `r = 3` it is `1`. -/
theorem kappa_odd_exp (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / r)) :
    kappa r A = Complex.exp (-((3 / r + (r + 1) / 4) * Real.pi * Complex.I)) := by
  have hl : levelColours r = (Finset.range (r - 1)).filter Even := by
    unfold levelColours
    rw [if_neg (Nat.not_even_iff_odd.2 hr)]
  unfold kappa
  rw [PairSanity.eta_exp r A (by omega) hA, hl, ← mu_mul_colouredStabilizer_one hr h3 A hA,
    colouredStabilizer_range_eq_two_mul_even hr h3 A hA]
  push_cast
  ring

/-- Value. At `p = 5` and `A = exp (π i / 5)` the constant `κ` is `exp (-π i / 10)`. -/
theorem kappa_five_exp (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    kappa 5 A = Complex.exp (-(Real.pi * Complex.I / 10)) := by
  have hA' : (A : ℂ) = Complex.exp (Real.pi * Complex.I / ((5 : ℕ) : ℂ)) := by
    rw [hA]
    norm_num
  rw [kappa_odd_exp 5 (by decide) (by norm_num) A hA']
  have h : -((3 / ((5 : ℕ) : ℂ) + (((5 : ℕ) : ℂ) + 1) / 4) * Real.pi * Complex.I) =
      -(Real.pi * Complex.I / 10) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Value. The weight in the `SO(3)` theory at `p = 5`, for every unit `A`, with the colour sum
written out: the colours of the Kirby colour are `0` and `2`; the Kirby colour with `k` full
twists is `1 + (A⁴ + 1 + A⁻⁴) A ^ (8k) (z² - 1)`; and the empty 3-manifold of weight `n` has
the value `(η (1 + (A⁴ + 1 + A⁻⁴)² A⁸)) ^ n`. -/
theorem isExtendedValue_emptyBordism_five_unit (A : ℂˣ) :
    levelColours 5 = {0, 2} ∧
      (∀ k : ℤ, twistedColor A (levelColours 5) k =
        1 + Polynomial.C (((A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) * (((A ^ 8) ^ k : ℂˣ) : ℂ)) *
          (Polynomial.X ^ 2 - 1)) ∧
      ∀ n : ℤ, IsExtendedValue 5 A
        (⟨emptyBordism _ _, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
        ((eta 5 A * (1 + ((A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) ^ 2 * (A : ℂ) ^ 8)) ^ n) := by
  refine ⟨(kappa_five A).1, (kappa_five A).2.1, fun n => ?_⟩
  rw [isExtendedValue_emptyBordism_iff, (kappa_five A).2.2]

/-- Value. The weight in the `SU(2)` theory at `p = 6`, for every unit `A`, with the colour sum
written out: the colours of the Kirby colour are `0` and `1`; the Kirby colour with `k` full
twists is `1 + (-A² - A⁻²) (-A³) ^ k z`; and the empty 3-manifold of weight `n` has the value
`(η (1 - (A² + A⁻²)² A³)) ^ n`. -/
theorem isExtendedValue_emptyBordism_six_unit (A : ℂˣ) :
    levelColours 6 = {0, 1} ∧
      (∀ k : ℤ, twistedColor A (levelColours 6) k =
        1 + Polynomial.C ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * (((-A ^ 3) ^ k : ℂˣ) : ℂ)) *
          Polynomial.X) ∧
      ∀ n : ℤ, IsExtendedValue 6 A
        (⟨emptyBordism _ _, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
        ((eta 6 A * (1 - ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (A : ℂ) ^ 3)) ^ n) := by
  refine ⟨(kappa_six A).1, (kappa_six A).2.1, fun n => ?_⟩
  rw [isExtendedValue_emptyBordism_iff, (kappa_six A).2.2]

/-- Value. The weight in the `SU(2)` theory at `p = 6`, with `κ` computed: at `A = exp (π i / 6)`
the empty 3-manifold of weight `n` has the value `((1 - i) / √2) ^ n`. -/
theorem isExtendedValue_emptyBordism_six (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 6)) (n : ℤ) :
    IsExtendedValue 6 A
      (⟨emptyBordism _ _, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
      (((1 - Complex.I) / (Real.sqrt 2 : ℂ)) ^ n) := by
  rw [isExtendedValue_emptyBordism_iff, kappa_six_exp A hA]

/-- Value. The weight in the `SO(3)` theory, with `κ` computed: at `p = r` odd, `r ≥ 3`, and
`A = exp (π i / r)` the empty 3-manifold of weight `n` has the value
`exp (-(3/r + (r+1)/4) π i) ^ n`. -/
theorem isExtendedValue_emptyBordism_odd (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / r)) (n : ℤ) :
    IsExtendedValue r A
      (⟨emptyBordism _ _, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
      (Complex.exp (-((3 / r + (r + 1) / 4) * Real.pi * Complex.I)) ^ n) := by
  rw [isExtendedValue_emptyBordism_iff, kappa_odd_exp r hr h3 A hA]

/-- Value. The weight in the `SO(3)` theory at `p = 5`: at `A = exp (π i / 5)` the empty
3-manifold of weight `n` has the value `exp (-π i / 10) ^ n`. -/
theorem isExtendedValue_emptyBordism_five (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) (n : ℤ) :
    IsExtendedValue 5 A
      (⟨emptyBordism _ _, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
      (Complex.exp (-(Real.pi * Complex.I / 10)) ^ n) := by
  rw [isExtendedValue_emptyBordism_iff, kappa_five_exp A hA]

/-- Value. Negative weights in the `SU(2)` theory: at `p = 2r`, `r ≥ 2`, and a primitive
`4r`-th root of unity `A` the empty 3-manifold of weight `-1` has the value `η ⟨ω⟩_{U₋}`, the
constant formed with the unknot of framing `-1` in place of the unknot of framing `1`: the two
constants are inverse to each other. -/
theorem isExtendedValue_emptyBordism_neg_one (r : ℕ) (A : ℂˣ) (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    IsExtendedValue (2 * r) A
      (⟨emptyBordism _ _, -1⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
      (eta (2 * r) A * colouredStabilizer A (levelColours (2 * r)) (-1)) := by
  obtain ⟨-, hκ, h⟩ := PairSanity.eta_sq_mul_colouredStabilizer r A hr hA
  rw [isExtendedValue_emptyBordism_iff, zpow_neg_one]
  refine eq_inv_of_mul_eq_one_left ?_
  unfold kappa
  linear_combination h

/-- Value. The 3-sphere with a weight, with all constants computed: at `p = 6` and
`A = exp (π i / 6)` the 3-sphere of weight `n` with the empty link has the value
`((1 - i) / √2) ^ n / √2`. -/
theorem isExtendedValue_extendedSphere_six (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 6)) (n : ℤ) :
    IsExtendedValue 6 A (extendedSphere n) ∅
      (((1 - Complex.I) / (Real.sqrt 2 : ℂ)) ^ n / (Real.sqrt 2 : ℂ)) := by
  have h := isExtendedValue_extendedSphere 6 A n
  have hA' : (A : ℂ) = Complex.exp (Real.pi * Complex.I / ((6 : ℕ) : ℂ)) := by
    rw [hA]
    norm_num
  have hη := PairSanity.eta_exp 6 A (by norm_num) hA'
  have hsin : Real.sin (2 * Real.pi / ((6 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring]
    exact Real.sin_pi_div_three
  have h6 : Real.sqrt ((6 : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (((6 : ℕ)) : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hηv : eta 6 A = 1 / (Real.sqrt 2 : ℂ) := by
    rw [hη, hsin, h6]
    push_cast
    field_simp
  rw [kappa_six_exp A hA, hηv] at h
  rwa [div_eq_mul_one_div]

/-- Value. A value computed through a surgery component carrying the Kirby colour.  The round
circle with the integer `ε = ±1` as a surgery component presents the 3-sphere with the empty
link; so at `p = 2r`, `r ≥ 2`, and a primitive `4r`-th root of unity `A` the 3-sphere of weight
`n` has the value `κ ^ n η² κ ^ (-ε) ⟨ω⟩_{U_ε}`, with `1 + n(L) = 2`, signature `ε` and the Kirby
colour on the unknot with framing `ε`; and this is `κ ^ n η`, the value from the empty
diagram: the constant `κ` of the weight is the one that corrects the signature. -/
theorem isExtendedValue_extendedSphere_circle (ε : ℤ) (o : PairSanity.circle.Orientation)
    (hε : ε = 1 ∨ ε = -1) (r : ℕ) (A : ℂˣ) (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (n : ℤ) :
    IsExtendedValue (2 * r) A (extendedSphere n) ∅
        (kappa (2 * r) A ^ n * (eta (2 * r) A ^ 2 * kappa (2 * r) A ^ (-ε) *
          colouredStabilizer A (levelColours (2 * r)) ε)) ∧
      eta (2 * r) A ^ 2 * kappa (2 * r) A ^ (-ε) *
        colouredStabilizer A (levelColours (2 * r)) ε = eta (2 * r) A := by
  have := connectedSpace_extendedSphere n
  obtain ⟨hval, hform, hη⟩ := PairSanity.isPairValue_sphere_circle ε o hε r A hr hA
  refine ⟨?_, hη⟩
  rw [hform] at hval
  have h := hval.overHalfSpace
  rw [Skein.FramedLink.map_empty] at h
  exact IsExtendedValue.of_isPairValue (X := extendedSphere n) h

/-! ### Disjoint unions -/

/-- Property. Multiplicativity for disjoint unions: if `κ` is not zero, a disjoint union of two
extended bordisms with framed links, with the union of the two links, has the product of a value
of the first and a value of the second as a value. -/
theorem isExtendedValue_sum {E E' F F' : ExtendedSurface} (X : ExtendedBordismB E E')
    (X' : ExtendedBordismB F F') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier)
    (hL : (L'' : Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' (L : Set X.toBordismB.carrier) ∪ Sum.inr '' (L' : Set X'.toBordismB.carrier))
    {z z' : ℂ} (h : IsExtendedValue p A X L z) (h' : IsExtendedValue p A X' L' z')
    (hκ : kappa p A ≠ 0) : IsExtendedValue p A (X.sum X') L'' (z * z') :=
  h.sum h' hL hκ

/-- Value. A manifold with two components: at `p = 2r`, `r ≥ 2`, and a primitive `4r`-th root of
unity `A`, the disjoint union of the 3-spheres of weights `n` and `n'`, with the empty link, has
the value `κ ^ (n + n') η²`. -/
theorem isExtendedValue_sum_extendedSphere (r : ℕ) (A : ℂˣ) (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (n n' : ℤ) :
    IsExtendedValue (2 * r) A ((extendedSphere n).sum (extendedSphere n')) ∅
      (kappa (2 * r) A ^ (n + n') * eta (2 * r) A ^ 2) := by
  have hκ : kappa (2 * r) A ≠ 0 := (PairSanity.eta_sq_mul_colouredStabilizer r A hr hA).2.1
  have h0 : ∀ {E E' F F' : ExtendedSurface} (X : ExtendedBordismB E E')
      (X' : ExtendedBordismB F F'),
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier) :
        Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) ∪
      Sum.inr '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier) :
        Set X'.toBordismB.carrier) := by
    intro E E' F F' X X'
    have h1 : ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) = ∅ := Skein.FramedLink.coe_empty
    have h2 : ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier) :
        Set X'.toBordismB.carrier) = ∅ := Skein.FramedLink.coe_empty
    rw [h1, h2, Set.image_empty, Set.image_empty, Set.union_empty]
    exact Skein.FramedLink.coe_empty (M := (X.sum X').toBordismB.carrier)
  have h := isExtendedValue_sum (extendedSphere n) (extendedSphere n') ∅ ∅ ∅ (h0 _ _)
    (isExtendedValue_extendedSphere (2 * r) A n) (isExtendedValue_extendedSphere (2 * r) A n') hκ
  have hv : kappa (2 * r) A ^ n * eta (2 * r) A * (kappa (2 * r) A ^ n' * eta (2 * r) A) =
      kappa (2 * r) A ^ (n + n') * eta (2 * r) A ^ 2 := by
    rw [zpow_add₀ hκ]
    ring
  rwa [hv] at h

/-! ### The universal construction -/

/-- The function `z` assigns to every 3-manifold `M` with boundary `S` and every framed link `L`
in it a value of `θ_p` on a gluing of `(M, L)` and `(N, K)` along `S`, and `0` if no gluing of
them has a value. -/
def IsValueAssignment (p : ℕ) (A : ℂˣ) {S E' : ExtendedSurface} (N : ExtendedBordismB S E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S),
      Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ) : Prop :=
  ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
    IsGluedValue p A M L N K (z F M L) ∨
      ((¬ ∃ v, IsGluedValue p A M L N K v) ∧ z F M L = 0)

/-- A 3-manifold `M` with boundary `S` and a framed link `L` in it, as a generator of the formal
combinations. -/
def filling {S F : ExtendedSurface} [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : Filling S :=
  ⟨⟨F, inferInstance⟩, M, L⟩

/-- A function of the 3-manifolds with boundary `S` and framed links, as a function of the
generators of the formal combinations. -/
def onFilling {S : ExtendedSurface}
    (z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S),
      Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ) :
    Filling S → ℂ :=
  fun M => @z M.1.1 M.1.2 M.2.1 M.2.2

/-- A value of `θ_p` on a gluing of `(M, L)` and `(N, K)` is a value on an extended bordism
that is a gluing of `M` and `N`, with a framed link whose points are those of `L` and of `K`. -/
theorem isGluedValue_iff {E S E' : ExtendedSurface} (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (N : ExtendedBordismB S E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z : ℂ) :
    IsGluedValue p A M L N K z ↔
      ∃ (X : ExtendedBordismB E E') (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
        (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
        M.IsGluing N X j₁ j₂ ∧
        (∀ x, x ∈ LX ↔ (∃ w ∈ L, j₁ w = x) ∨ ∃ w ∈ K, j₂ w = x) ∧
        IsExtendedValue p A X LX z := by
  refine exists_congr fun X => exists_congr fun LX => exists_congr fun j₁ => exists_congr fun j₂ =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [Set.ext_iff]
  rfl

/-- A formal combination of 3-manifolds with boundary `S` lies in the kernel that is divided out
exactly when every assignment of values to the gluings with every `N` kills it. -/
theorem mem_stateKernel_iff {S : ExtendedSurface} (a : Filling S →₀ ℂ) :
    a ∈ stateKernel p A S ↔
      ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
        (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
        (z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S),
          Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ),
        IsValueAssignment p A N K z → Finsupp.linearCombination ℂ (onFilling z) a = 0 := by
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h E' hE' N K z hz
    exact h ⟨E', hE'⟩ N K ⟨onFilling z, fun M => @hz M.1.1 M.1.2 M.2.1 M.2.2⟩
  · intro h E' N K z
    exact @h E'.1 E'.2 N K (fun F hF M L => z.1 ⟨⟨F, hF⟩, M, L⟩)
      fun F hF M L => z.2 ⟨⟨F, hF⟩, M, L⟩

/-- The quotient map from the formal combinations of 3-manifolds with boundary `S` onto
`V_p(S)`, as a linear map. -/
noncomputable def toStateSpace (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    (Filling S →₀ ℂ) →ₗ[ℂ] StateSpace p A S :=
  (stateKernel p A S).mkQ

/-- The quotient map sends a 3-manifold with boundary `S` to its vector. -/
theorem toStateSpace_single (p : ℕ) (A : ℂˣ) {S F : ExtendedSurface}
    [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    toStateSpace p A S (Finsupp.single (filling M L) 1) = StateSpace.mk p A M L :=
  rfl

/-- The quotient map onto `V_p(S)` is onto. -/
theorem toStateSpace_surjective (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    Function.Surjective (toStateSpace p A S) :=
  Submodule.mkQ_surjective _

/-- A formal combination goes to zero in `V_p(S)` exactly when it lies in the kernel that is
divided out. -/
theorem toStateSpace_eq_zero_iff (p : ℕ) (A : ℂˣ) {S : ExtendedSurface}
    (a : Filling S →₀ ℂ) :
    toStateSpace p A S a = 0 ↔ a ∈ stateKernel p A S :=
  Submodule.Quotient.mk_eq_zero _

/-- Property. The vectors of the 3-manifolds with boundary `S` and framed links span
`V_p(S)`. -/
theorem span_mk_eq_top (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    Submodule.span ℂ {x : StateSpace p A S | ∃ (F : ExtendedSurface)
      (_ : IsEmpty F.surface.carrier) (M : ExtendedBordismB F S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier), StateSpace.mk p A M L = x} =
        ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := toStateSpace_surjective p A S x
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | single M c =>
    have h : Finsupp.single M c = c • Finsupp.single M (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨M.1.1, M.1.2, M.2.1, M.2.2, rfl⟩)

/-- Property. Every assignment `z` of values of `θ_p` to the gluings with a 3-manifold `N` with
boundary `S` is a linear functional on `V_p(S)`: there is a linear map `V_p(S) → ℂ` whose value
on the vector of every `M` is `z M`.  This is the pairing of the universal construction with
`N`. -/
theorem exists_linearMap_apply_mk (p : ℕ) (A : ℂˣ) {S E' : ExtendedSurface}
    [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S),
      Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ)
    (hz : IsValueAssignment p A N K z) :
    ∃ φ : StateSpace p A S →ₗ[ℂ] ℂ, ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier]
      (M : ExtendedBordismB F S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      φ (StateSpace.mk p A M L) = z F M L := by
  have hle : stateKernel p A S ≤ LinearMap.ker (Finsupp.linearCombination ℂ (onFilling z)) :=
    fun a ha => (mem_stateKernel_iff a).1 ha E' N K z hz
  refine ⟨(stateKernel p A S).liftQ _ hle, fun F hF M L => ?_⟩
  rw [← toStateSpace_single]
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single ℂ 1 _).trans (one_smul _ _))

/-- Property. A combination of vectors of 3-manifolds with boundary `S` is zero in `V_p(S)`
exactly when the same combination of the numbers `z M` is zero for every 3-manifold `N` with
boundary `S` and every assignment `z` of values of `θ_p` to the gluings with `N`: the vectors are
divided by the kernel of the pairing with all `N`, and by nothing more. -/
theorem sum_smul_mk_eq_zero_iff (p : ℕ) (A : ℂˣ) {S : ExtendedSurface} {ι : Type} [Fintype ι]
    (F : ι → ExtendedSurface) [∀ k, IsEmpty (F k).surface.carrier]
    (M : ∀ k, ExtendedBordismB (F k) S)
    (L : ∀ k, Skein.FramedLink (𝓡∂ (2 + 1)) (M k).toBordismB.carrier) (a : ι → ℂ) :
    ∑ k, a k • StateSpace.mk p A (M k) (L k) = 0 ↔
      ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
        (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
        (z : ∀ (G : ExtendedSurface) [IsEmpty G.surface.carrier] (M : ExtendedBordismB G S),
          Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ),
        IsValueAssignment p A N K z → ∑ k, a k * z (F k) (M k) (L k) = 0 := by
  have hb : ∑ k, a k • StateSpace.mk p A (M k) (L k) =
      toStateSpace p A S (∑ k, a k • Finsupp.single (filling (M k) (L k)) 1) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, toStateSpace_single]
  have hsum : ∀ z : ∀ (G : ExtendedSurface) [IsEmpty G.surface.carrier]
      (M : ExtendedBordismB G S), Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ,
      Finsupp.linearCombination ℂ (onFilling z)
          (∑ k, a k • Finsupp.single (filling (M k) (L k)) 1) =
        ∑ k, a k * z (F k) (M k) (L k) := by
    intro z
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
    rfl
  rw [hb, toStateSpace_eq_zero_iff, mem_stateKernel_iff]
  exact forall_congr' fun E' => forall_congr' fun hE' => forall_congr' fun N =>
    forall_congr' fun K => forall_congr' fun z => by rw [hsum z]

/-- Property. Two 3-manifolds with boundary `S` and framed links give the same vector of
`V_p(S)` exactly when every assignment of values of `θ_p` to the gluings with every `N` gives
them the same number. -/
theorem mk_eq_mk_iff (p : ℕ) (A : ℂˣ) {S F₁ F₂ : ExtendedSurface}
    [IsEmpty F₁.surface.carrier] [IsEmpty F₂.surface.carrier]
    (M₁ : ExtendedBordismB F₁ S) (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
    (M₂ : ExtendedBordismB F₂ S) (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier) :
    StateSpace.mk p A M₁ L₁ = StateSpace.mk p A M₂ L₂ ↔
      ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
        (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
        (z : ∀ (G : ExtendedSurface) [IsEmpty G.surface.carrier] (M : ExtendedBordismB G S),
          Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ),
        IsValueAssignment p A N K z → z F₁ M₁ L₁ = z F₂ M₂ L₂ := by
  have hF : ∀ k : Bool, IsEmpty (Bool.rec F₂ F₁ k : ExtendedSurface).surface.carrier := by
    rintro (_ | _) <;> infer_instance
  have h := sum_smul_mk_eq_zero_iff p A (S := S) (ι := Bool) (fun k => Bool.rec F₂ F₁ k)
    (fun k => Bool.rec M₂ M₁ k) (fun k => Bool.rec L₂ L₁ k) (fun k => Bool.rec (-1) 1 k)
  simp only [Fintype.sum_bool, one_smul, neg_smul, one_mul, neg_mul] at h
  rw [← sub_eq_zero, sub_eq_add_neg, h]
  exact forall_congr' fun E' => forall_congr' fun hE' => forall_congr' fun N =>
    forall_congr' fun K => forall_congr' fun z => forall_congr' fun _ => by
      rw [← sub_eq_add_neg, sub_eq_zero]

/-! ### The notion of the source, where the values are unique

The theorem of Blanchet, Habegger, Masbaum and Vogel says that at a root of unity of order `2p`
the invariant has exactly one value on every gluing; here this is a hypothesis, named in each
test. -/

/-- Property. The notion of the source: if, against every `N`, every 3-manifold with boundary
`S` has exactly one glued value, then a formal combination of 3-manifolds is zero in `V_p(S)`
exactly when its pairing with every `N` is zero, that is when `∑ a_M θ_p(M ∪_S N) = 0`: the space
is the quotient by the right kernel of the pairing, and no other choice enters. -/
theorem toStateSpace_eq_zero_iff_pairing (p : ℕ) (A : ℂˣ) {S : ExtendedSurface}
    (hval : ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (M : Filling S),
      ∃! z, IsGluedValue p A M.2.1 M.2.2 N K z)
    (a : Filling S →₀ ℂ) :
    toStateSpace p A S a = 0 ↔
      ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
        (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (θ : Filling S → ℂ),
        (∀ M, IsGluedValue p A M.2.1 M.2.2 N K (θ M)) →
          ∑ M ∈ a.support, a M * θ M = 0 := by
  rw [toStateSpace_eq_zero_iff, mem_stateKernel_iff]
  constructor
  · intro h E' _ N K θ hθ
    have h' := h E' N K (fun F _ M L => θ (filling M L)) fun F _ M L => Or.inl (hθ (filling M L))
    rwa [Finsupp.linearCombination_apply] at h'
  · intro h E' _ N K z hz
    rw [Finsupp.linearCombination_apply]
    refine h E' N K (onFilling z) fun M => ?_
    obtain ⟨v, hv, -⟩ := hval E' N K M
    exact (@hz M.1.1 M.1.2 M.2.1 M.2.2).resolve_right fun hno => hno.1 ⟨v, hv⟩

/-- The value of a gluing moves with the weight of the first piece by the powers of `κ`. -/
theorem isGluedValue_weight_add (hκ : kappa p A ≠ 0) {F S E' : ExtendedSurface}
    (M : BordismB F.surface S.surface) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier)
    (N : ExtendedBordismB S E') (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (n k : ℤ) {z : ℂ} (h : IsGluedValue p A (⟨M, n⟩ : ExtendedBordismB F S) L N K z) :
    IsGluedValue p A (⟨M, n + k⟩ : ExtendedBordismB F S) L N K (kappa p A ^ k * z) := by
  obtain ⟨X, LX, j₁, j₂, ⟨hB, β, hβ, hw⟩, hL, hE, hE', m, U, v, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨⟨X.toBordismB, X.weight + k⟩, LX, j₁, j₂, ⟨hB, β, hβ, ?_⟩, hL, hE, hE', m, U, v, h1, h2,
    h3, h4, ?_⟩
  · change X.weight + k = n + k + N.weight - _
    rw [hw]
    change n + N.weight - _ + k = _
    ring
  · rw [← mul_assoc, ← zpow_add₀ hκ, add_comm]

/-- Property. The weight is only the framing anomaly: if `κ` is not zero and the glued values of
`M` of weight `n` are unique, a change of the weight by `k` multiplies the vector by `κ ^ k`.
This relation between vectors of different extended 3-manifolds is proper to `θ_p`. -/
theorem mk_weight_add (hκ : kappa p A ≠ 0) {F S : ExtendedSurface} [IsEmpty F.surface.carrier]
    (M : BordismB F.surface S.surface) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier) (n k : ℤ)
    (huniq : ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z z' : ℂ),
      IsGluedValue p A (⟨M, n⟩ : ExtendedBordismB F S) L N K z →
        IsGluedValue p A (⟨M, n⟩ : ExtendedBordismB F S) L N K z' → z = z') :
    StateSpace.mk p A (⟨M, n + k⟩ : ExtendedBordismB F S) L =
      kappa p A ^ k • StateSpace.mk p A (⟨M, n⟩ : ExtendedBordismB F S) L := by
  have hback : ∀ {E' : ExtendedSurface} {N : ExtendedBordismB S E'}
      {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {w : ℂ},
      IsGluedValue p A (⟨M, n + k⟩ : ExtendedBordismB F S) L N K w →
        IsGluedValue p A (⟨M, n⟩ : ExtendedBordismB F S) L N K (kappa p A ^ (-k) * w) := by
    intro E' N K w hw
    have h := isGluedValue_weight_add hκ M L N K (n + k) (-k) hw
    rwa [add_neg_cancel_right] at h
  have hG : ∀ b : Bool, IsEmpty ((fun _ : Bool => F) b).surface.carrier := fun _ => inferInstance
  rw [← sub_eq_zero]
  have key := (sum_smul_mk_eq_zero_iff p A (S := S) (fun _ : Bool => F)
    (fun b => ⟨M, bif b then n + k else n⟩) (fun _ => L)
    (fun b => bif b then 1 else -(kappa p A ^ k))).2 ?_
  · simpa [Fintype.sum_bool, sub_eq_add_neg] using key
  intro E' _ N K z hz
  simp only [Fintype.sum_bool, cond_true, cond_false, one_mul]
  rcases hz F ⟨M, n + k⟩ L with hw | ⟨hno, h0⟩
  · rcases hz F ⟨M, n⟩ L with hv | ⟨hno', -⟩
    · rw [huniq E' N K _ _ hv (hback hw), neg_mul, ← mul_assoc, ← zpow_add₀ hκ,
        add_neg_cancel, zpow_zero, one_mul, add_neg_cancel]
    · exact absurd ⟨_, hback hw⟩ hno'
  · rcases hz F ⟨M, n⟩ L with hv | ⟨-, h0'⟩
    · exact absurd ⟨_, isGluedValue_weight_add hκ M L N K n k hv⟩ hno
    · rw [h0, h0', mul_zero, add_zero]

/-- Property. No generator is lost with the weight: if `κ` is not zero and the glued values are
unique, the 3-manifolds of weight `0` with framed links span `V_p(S)`, which is the span of the
plain 3-manifolds with boundary `S` and framed links. -/
theorem span_mk_weight_zero_eq_top (hκ : kappa p A ≠ 0) (S : ExtendedSurface)
    (huniq : ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (M : Filling S) (z z' : ℂ),
      IsGluedValue p A M.2.1 M.2.2 N K z → IsGluedValue p A M.2.1 M.2.2 N K z' → z = z') :
    Submodule.span ℂ {x : StateSpace p A S | ∃ (F : ExtendedSurface)
      (_ : IsEmpty F.surface.carrier) (M : BordismB F.surface S.surface)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier),
        StateSpace.mk p A (⟨M, 0⟩ : ExtendedBordismB F S) L = x} = ⊤ := by
  rw [eq_top_iff, ← span_mk_eq_top p A S, Submodule.span_le]
  rintro _ ⟨F, hF, ⟨M, n⟩, L, rfl⟩
  have h := mk_weight_add hκ M L 0 n fun E' _ N K z z' =>
    huniq E' N K (filling (⟨M, 0⟩ : ExtendedBordismB F S) L) z z'
  rw [zero_add] at h
  rw [SetLike.mem_coe, h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hF, M, L, rfl⟩)

/-! ### Gluings of pieces with and without points -/

section Gluing

variable {M N P : ExtendedSurface} {W₁ : ExtendedBordismB M N} {W₂ : ExtendedBordismB N P}
  {X : ExtendedBordismB M P} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}

/-- A gluing of two extended bordisms without points has no points. -/
theorem isEmpty_of_isGluing [IsEmpty W₁.toBordismB.carrier] [IsEmpty W₂.toBordismB.carrier]
    (h : W₁.IsGluing W₂ X j₁ j₂) : IsEmpty X.toBordismB.carrier := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ Set.range j₁ ∪ Set.range j₂ := h.toBordism_isGluing.range_union ▸ Set.mem_univ x
  rcases hx with ⟨w, -⟩ | ⟨w, -⟩
  · exact isEmptyElim w
  · exact isEmptyElim w

/-- A gluing of an extended bordism with a point and another extended bordism has a point. -/
theorem nonempty_of_isGluing [Nonempty W₁.toBordismB.carrier] (_h : W₁.IsGluing W₂ X j₁ j₂) :
    Nonempty X.toBordismB.carrier :=
  ⟨j₁ (Classical.arbitrary _)⟩

end Gluing

/-! ### The surface without points -/

/-- The empty 3-manifold with the weight `n`, a closed extended 3-manifold. -/
noncomputable abbrev emptyManifold (n : ℤ) :
    ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty :=
  ⟨emptyBordism _ _, n⟩

/-- Value. Pairing with the empty 3-manifold of weight `m`: there is a linear functional on
`V_p(∅)` whose value on the vector of every extended 3-manifold `M` without points is
`κ ^ (n + m)`, where `n` is the weight of `M`; this is the value of `θ_p` on the gluing of `M`
and the empty 3-manifold of weight `m`.  For `m = 0` the functional sends the vector of the
empty 3-manifold of weight `n` to its value `κ ^ n`, as the isomorphism `V_p(∅) ≅ ℂ` of the
source does. -/
theorem exists_linearMap_apply_mk_of_isEmpty (p : ℕ) (A : ℂˣ) (m : ℤ) :
    ∃ φ : StateSpace p A ExtendedSurface.empty →ₗ[ℂ] ℂ,
      ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier]
        (M : ExtendedBordismB F ExtendedSurface.empty) [IsEmpty M.toBordismB.carrier]
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        φ (StateSpace.mk p A M L) = kappa p A ^ (M.weight + m) := by
  classical
  let z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier]
      (M : ExtendedBordismB F ExtendedSurface.empty),
      Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ := fun F _ M L =>
    if h : ∃ v, IsGluedValue p A M L (emptyManifold m) ∅ v then Classical.choose h else 0
  have hz : IsValueAssignment p A (emptyManifold m) ∅ z := by
    intro F hF M L
    by_cases h : ∃ v, IsGluedValue p A M L (emptyManifold m) ∅ v
    · left
      simp only [z, dif_pos h]
      exact Classical.choose_spec h
    · right
      refine ⟨h, ?_⟩
      simp only [z, dif_neg h]
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk p A (emptyManifold m) ∅ z hz
  refine ⟨φ, fun F hF M hM L => ?_⟩
  have hMe : IsEmpty (emptyManifold m).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  have h : ∃ v, IsGluedValue p A M L (emptyManifold m) ∅ v := by
    obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing M (emptyManifold m)
    have := isEmpty_of_isGluing hX
    exact ⟨_, X, ∅, j₁, j₂, hX, Set.ext fun x => (this.false x).elim,
      (isExtendedValue_iff_of_isEmpty X ∅ _).2 rfl⟩
  rw [hφ]
  simp only [z, dif_pos h]
  obtain ⟨X, LX, j₁, j₂, hX, -, hv⟩ := Classical.choose_spec h
  have := isEmpty_of_isGluing hX
  rw [(isExtendedValue_iff_of_isEmpty X LX _).1 hv, hX.weight_eq_add_of_isEmpty]

/-- Value. There is a linear functional on `V_p(∅)` whose value on the vector of the empty
3-manifold of weight `n` is `κ ^ n`, the value of `θ_p` on it, for every `n`. -/
theorem exists_linearMap_apply_mk_emptyManifold (p : ℕ) (A : ℂˣ) :
    ∃ φ : StateSpace p A ExtendedSurface.empty →ₗ[ℂ] ℂ,
      ∀ n : ℤ, φ (StateSpace.mk p A (emptyManifold n) ∅) = kappa p A ^ n := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk_of_isEmpty p A 0
  refine ⟨φ, fun n => ?_⟩
  have : IsEmpty (emptyManifold n).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  rw [hφ, add_zero]

/-- Example. The vector of the empty 3-manifold of weight `0` is not zero in `V_p(∅)`, for every
`p` and `A`: it pairs to `1` with the empty 3-manifold. -/
theorem mk_emptyManifold_ne_zero (p : ℕ) (A : ℂˣ) :
    StateSpace.mk p A (emptyManifold 0) ∅ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk_emptyManifold p A
  intro h
  have h1 := hφ 0
  rw [h, map_zero, zpow_zero] at h1
  exact zero_ne_one h1

/-- Example. The vector space of the surface without points is not the zero space. -/
theorem nontrivial_stateSpace_empty (p : ℕ) (A : ℂˣ) :
    Nontrivial (StateSpace p A ExtendedSurface.empty) :=
  ⟨⟨_, 0, mk_emptyManifold_ne_zero p A⟩⟩

/-! ### Relations: where the constant `η` vanishes -/

/-- Property. Where the constant `η` vanishes, the vector of every 3-manifold with a point is
zero in `V_p(S)`: every gluing with it has a point, so all the values of `θ_p` on it are zero,
and a pair without a valued gluing pairs to zero.  So the formal combinations are really divided:
`V_p(S)` is not the free vector space on the 3-manifolds with boundary `S`. -/
theorem mk_eq_zero_of_eta_eq_zero (p : ℕ) (A : ℂˣ) {S F : ExtendedSurface}
    [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S) [Nonempty M.toBordismB.carrier]
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (hη : eta p A = 0) : StateSpace.mk p A M L = 0 := by
  rw [← toStateSpace_single, toStateSpace_eq_zero_iff, mem_stateKernel_iff]
  intro E' hE' N K z hz
  rw [Finsupp.linearCombination_single, one_smul]
  rcases hz F M L with ⟨X, LX, j₁, j₂, hX, -, hv⟩ | ⟨-, h0⟩
  · have := nonempty_of_isGluing hX
    exact eq_zero_of_isExtendedValue_of_eta_eq_zero hv hη
  · exact h0

/-- Example. At `A = 1` the vector of the 3-sphere of any weight is zero in `V_p(∅)`, while the
vector of the empty 3-manifold is not zero there. -/
theorem mk_extendedSphere_one_eq_zero (p : ℕ) (n : ℤ) :
    StateSpace.mk p 1 (extendedSphere n) ∅ = 0 :=
  have := nonempty_extendedSphere_carrier n
  mk_eq_zero_of_eta_eq_zero p 1 (extendedSphere n) ∅ (by simp [eta])

/-! ### Vectors at a root of unity -/

open Classical in
/-- Two 3-manifolds with boundary `S` and framed links can be given any two values of `θ_p` on
their gluings with `N`, if these are equal when the two are the same: there is an assignment of
values to the gluings with `N` which takes these two values. -/
theorem exists_isValueAssignment_eq (p : ℕ) (A : ℂˣ) {S E' : ExtendedSurface}
    (N : ExtendedBordismB S E') (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    {F₁ F₂ : ExtendedSurface} [IsEmpty F₁.surface.carrier] [IsEmpty F₂.surface.carrier]
    (M₁ : ExtendedBordismB F₁ S) (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
    (M₂ : ExtendedBordismB F₂ S) (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier)
    {v₁ v₂ : ℂ} (h₁ : IsGluedValue p A M₁ L₁ N K v₁) (h₂ : IsGluedValue p A M₂ L₂ N K v₂)
    (h : filling M₁ L₁ = filling M₂ L₂ → v₁ = v₂) :
    ∃ z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S),
        Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ,
      IsValueAssignment p A N K z ∧ z F₁ M₁ L₁ = v₁ ∧ z F₂ M₂ L₂ = v₂ := by
  let zf : Filling S → ℂ := fun x =>
    if x = filling M₁ L₁ then v₁ else if x = filling M₂ L₂ then v₂ else
      if hx : ∃ v, IsGluedValue p A x.2.1 x.2.2 N K v then Classical.choose hx else 0
  have hzf : ∀ x : Filling S, IsGluedValue p A x.2.1 x.2.2 N K (zf x) ∨
      ((¬ ∃ v, IsGluedValue p A x.2.1 x.2.2 N K v) ∧ zf x = 0) := by
    intro x
    by_cases hx1 : x = filling M₁ L₁
    · subst hx1
      left
      simp only [zf, if_pos]
      exact h₁
    · by_cases hx2 : x = filling M₂ L₂
      · subst hx2
        left
        simp only [zf, if_neg hx1, if_pos]
        exact h₂
      · by_cases hx : ∃ v, IsGluedValue p A x.2.1 x.2.2 N K v
        · left
          simp only [zf, if_neg hx1, if_neg hx2, dif_pos hx]
          exact Classical.choose_spec hx
        · right
          refine ⟨hx, ?_⟩
          simp only [zf, if_neg hx1, if_neg hx2, dif_neg hx]
  refine ⟨fun F _ M L => zf (filling M L), fun F _ M L => hzf (filling M L), ?_, ?_⟩
  · simp only [zf, if_pos]
  · by_cases h12 : filling M₂ L₂ = filling M₁ L₁
    · simp only [zf, if_pos h12]
      exact h h12.symm
    · simp only [zf, if_neg h12, if_pos]

/-- Example. At a root of unity the vector of the 3-sphere is not zero: wherever the constant
`η` is not zero, the vector of the 3-sphere of weight `0` with the empty link is not zero in
`V_p(∅)`; it pairs to `η` with the empty 3-manifold. -/
theorem mk_extendedSphere_ne_zero (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0) :
    StateSpace.mk p A (extendedSphere 0) ∅ ≠ 0 := by
  have := connectedSpace_extendedSphere 0
  have hMe : IsEmpty (emptyManifold 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  have hp := (PairSanity.isPairValue_sphere p A).overHalfSpace
  rw [Skein.FramedLink.map_empty] at hp
  have hg : IsGluedValue p A (extendedSphere 0) ∅ (emptyManifold 0) ∅ (eta p A) := by
    have h := IsGluedValue.of_isPairValue_of_isEmpty (M := extendedSphere 0) (L := ∅)
      (emptyManifold 0) hp
    have key : kappa p A ^ ((extendedSphere 0).weight + (emptyManifold 0).weight) * eta p A =
        eta p A := by
      show kappa p A ^ ((0 : ℤ) + 0) * eta p A = eta p A
      rw [add_zero, zpow_zero, one_mul]
    rw [key] at h
    exact h
  obtain ⟨z, hz, hz1, -⟩ := exists_isValueAssignment_eq p A (emptyManifold 0) ∅
    (extendedSphere 0) ∅ (extendedSphere 0) ∅ hg hg fun _ => rfl
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk p A (emptyManifold 0) ∅ z hz
  intro h0
  have h1 := hφ ExtendedSurface.empty (extendedSphere 0) ∅
  rw [h0, map_zero, hz1] at h1
  exact hη h1.symm

/-- Example. The vector sees the framed link: at `p = 4` and a primitive eighth root of unity
`A` with `A² = i`, where `η = 1` and `-A² - A⁻² = 0`, the 3-sphere contains a framed link whose
vector in `V_p(∅)` is different from the vector of the 3-sphere with the empty link; pairing
with the empty 3-manifold sends the first to `0` and the second to `1`. -/
theorem exists_mk_extendedSphere_ne (A : ℂˣ) (hA : (A : ℂ) ^ 2 = Complex.I) :
    ∃ Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere 0).toBordismB.carrier,
      StateSpace.mk 4 A (extendedSphere 0) Λ ≠ StateSpace.mk 4 A (extendedSphere 0) ∅ := by
  have := connectedSpace_extendedSphere 0
  have hMe : IsEmpty (emptyManifold 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  let o : PairSanity.circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  obtain ⟨Λ₀, hne₀, -, hval⟩ := PairSanity.isPairValue_sphere_unknot 0 o
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  let Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere 0).toBordismB.carrier := Λ₀.map ψ
  have hne : (Λ : Set (extendedSphere 0).toBordismB.carrier).Nonempty := by
    have hc : (Λ : Set (extendedSphere 0).toBordismB.carrier) = ψ '' (Λ₀ : Set _) :=
      Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ₀
    rw [hc]
    exact hne₀.image ψ
  have hη : eta 4 A = 1 := PairSanity.eta_values.2.1 A hA
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 0 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hA, Complex.inv_I]
    ring
  have hw : ∀ v : ℂ,
      kappa 4 A ^ ((extendedSphere 0).weight + (emptyManifold 0).weight) * v = v := by
    intro v
    show kappa 4 A ^ ((0 : ℤ) + 0) * v = v
    rw [add_zero, zpow_zero, one_mul]
  have hg₁ : IsGluedValue 4 A (extendedSphere 0) Λ (emptyManifold 0) ∅ 0 := by
    have h := IsGluedValue.of_isPairValue_of_isEmpty (M := extendedSphere 0) (L := Λ)
      (emptyManifold 0) (hval 4 A).overHalfSpace
    rw [hw, hδ, mul_zero, mul_zero] at h
    exact h
  have hg₂ : IsGluedValue 4 A (extendedSphere 0) ∅ (emptyManifold 0) ∅ 1 := by
    have hp := (PairSanity.isPairValue_sphere 4 A).overHalfSpace
    rw [Skein.FramedLink.map_empty] at hp
    have h := IsGluedValue.of_isPairValue_of_isEmpty (M := extendedSphere 0) (L := ∅)
      (emptyManifold 0) hp
    rw [hw, hη] at h
    exact h
  have hfill : filling (extendedSphere 0) Λ = filling (extendedSphere 0) ∅ → (0 : ℂ) = 1 := by
    intro h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have h3 : Λ = ∅ := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    rw [h3, Skein.FramedLink.coe_empty] at hne
    exact absurd hne Set.not_nonempty_empty
  obtain ⟨z, hz, hz1, hz2⟩ := exists_isValueAssignment_eq 4 A (emptyManifold 0) ∅
    (extendedSphere 0) Λ (extendedSphere 0) ∅ hg₁ hg₂ hfill
  refine ⟨Λ, fun h => ?_⟩
  have h' := (mk_eq_mk_iff 4 A (extendedSphere 0) Λ (extendedSphere 0) ∅).1 h
    ExtendedSurface.empty (emptyManifold 0) ∅ z hz
  rw [hz1, hz2] at h'
  exact zero_ne_one h'

/-- Value. The pairing of the universal construction in the regime of the source, property (4)
of the theorem for two 3-spheres: at `p = 2r`, `r ≥ 3`, and a primitive `4r`-th root of unity
`A`, where the theory is `Z_r`, the 3-sphere contains a non-empty framed link `Λ`, an annulus
around an unknot whose edge links the core `m` times, and `V_p(∅)` has a linear functional `φ`,
the pairing with the 3-sphere of weight `n'`, such that

* `φ` sends the vector of every 3-manifold `M` with a framed link `L` to a value of `θ_p` on a
  gluing of `(M, L)` and the 3-sphere of weight `n'`, and to `0` if no gluing of them has a value;
* `φ [S³, Λ] = κ ^ (n + n') η² (-A³) ^ m (-A² - A⁻²)` for the 3-sphere of weight `n`, the value
  `κ ^ (n + n') ⟨S³, Λ⟩ ⟨S³⟩` of the disjoint union of the two spheres, and this is not zero;
* `φ [S³, ∅] = κ ^ (n + n') η²`. -/
theorem exists_pairing_mk_extendedSphere (r : ℕ) (A : ℂˣ) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (n n' m : ℤ) :
    ∃ (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n).toBordismB.carrier)
      (φ : StateSpace (2 * r) A ExtendedSurface.empty →ₗ[ℂ] ℂ),
      (Λ : Set (extendedSphere n).toBordismB.carrier).Nonempty ∧
      IsValueAssignment (2 * r) A (extendedSphere n') ∅
        (fun _ _ M L => φ (StateSpace.mk (2 * r) A M L)) ∧
      φ (StateSpace.mk (2 * r) A (extendedSphere n) Λ) =
        kappa (2 * r) A ^ (n + n') * (eta (2 * r) A ^ 2 *
          ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      φ (StateSpace.mk (2 * r) A (extendedSphere n) ∅) =
        kappa (2 * r) A ^ (n + n') * eta (2 * r) A ^ 2 ∧
      φ (StateSpace.mk (2 * r) A (extendedSphere n) Λ) ≠ 0 := by
  have := connectedSpace_extendedSphere n
  have := connectedSpace_extendedSphere n'
  obtain ⟨hη, hκ, -⟩ := PairSanity.eta_sq_mul_colouredStabilizer r A (by omega) hA
  let o : PairSanity.circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  obtain ⟨Λ₀, hne₀, -, hval⟩ := PairSanity.isPairValue_sphere_unknot m o
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  let Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n).toBordismB.carrier := Λ₀.map ψ
  have hne : (Λ : Set (extendedSphere n).toBordismB.carrier).Nonempty := by
    have hc : (Λ : Set (extendedSphere n).toBordismB.carrier) = ψ '' (Λ₀ : Set _) :=
      Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ₀
    rw [hc]
    exact hne₀.image ψ
  have hs : IsPairValue (2 * r) A (extendedSphere n').toBordismB.carrier
      (extendedSphere n').toBordismB.orientation ∅ (eta (2 * r) A) := by
    have h := (PairSanity.isPairValue_sphere (2 * r) A).overHalfSpace
    rwa [Skein.FramedLink.map_empty] at h
  have hs' : IsPairValue (2 * r) A (extendedSphere n).toBordismB.carrier
      (extendedSphere n).toBordismB.orientation ∅ (eta (2 * r) A) := by
    have h := (PairSanity.isPairValue_sphere (2 * r) A).overHalfSpace
    rwa [Skein.FramedLink.map_empty] at h
  have hw : (extendedSphere n).weight + (extendedSphere n').weight = n + n' := rfl
  have hg₁ : IsGluedValue (2 * r) A (extendedSphere n) Λ (extendedSphere n') ∅
      (kappa (2 * r) A ^ (n + n') * (eta (2 * r) A ^ 2 *
        ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
    have h := IsGluedValue.of_isPairValue_of_isPairValue (M := extendedSphere n) (L := Λ)
      (N := extendedSphere n') (K := ∅) (hval (2 * r) A).overHalfSpace hs
    rw [hw] at h
    have e : eta (2 * r) A *
        ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) * eta (2 * r) A =
        eta (2 * r) A ^ 2 *
          ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
      ring
    rwa [e] at h
  have hg₂ : IsGluedValue (2 * r) A (extendedSphere n) ∅ (extendedSphere n') ∅
      (kappa (2 * r) A ^ (n + n') * eta (2 * r) A ^ 2) := by
    have h := IsGluedValue.of_isPairValue_of_isPairValue (M := extendedSphere n) (L := ∅)
      (N := extendedSphere n') (K := ∅) hs' hs
    rw [hw] at h
    have e : eta (2 * r) A * eta (2 * r) A = eta (2 * r) A ^ 2 := by ring
    rwa [e] at h
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    have h4 : (A : ℂ) ^ 4 = -1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow] at h0
      field_simp at h0
      linear_combination -h0
    have h8 : (A : ℂ) ^ 8 = 1 := by
      have : (A : ℂ) ^ 8 = ((A : ℂ) ^ 4) ^ 2 := by ring
      rw [this, h4]
      norm_num
    have hdvd := hA.dvd_of_pow_eq_one 8 h8
    have : 4 * r ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hval₁ : kappa (2 * r) A ^ (n + n') * (eta (2 * r) A ^ 2 *
      ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hκ)
      (mul_ne_zero (pow_ne_zero 2 hη) (mul_ne_zero (Units.ne_zero _) hδ))
  have hfill : filling (extendedSphere n) Λ = filling (extendedSphere n) ∅ →
      kappa (2 * r) A ^ (n + n') * (eta (2 * r) A ^ 2 *
        ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) =
      kappa (2 * r) A ^ (n + n') * eta (2 * r) A ^ 2 := by
    intro h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have h3 : Λ = ∅ := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    rw [h3, Skein.FramedLink.coe_empty] at hne
    exact absurd hne Set.not_nonempty_empty
  obtain ⟨z, hz, hz1, hz2⟩ := exists_isValueAssignment_eq (2 * r) A (extendedSphere n') ∅
    (extendedSphere n) Λ (extendedSphere n) ∅ hg₁ hg₂ hfill
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk (2 * r) A (extendedSphere n') ∅ z hz
  refine ⟨Λ, φ, hne, ?_, ?_, ?_, ?_⟩
  · intro F hF M L
    beta_reduce
    rw [hφ F M L]
    exact hz F M L
  · rw [hφ, hz1]
  · rw [hφ, hz2]
  · rw [hφ, hz1]
    exact hval₁

/-- Value. The pairing of the universal construction across a surface with points, property (4)
of the theorem for the two halves of the 3-sphere: at `p = 2r`, `r ≥ 3`, and a primitive `4r`-th
root of unity `A`, where the theory is `Z_r`, there are an extended bordism `B'` of weight `0`
from the extended 2-sphere to the empty surface, maps which make the 3-sphere of weight `0` a
gluing along the 2-sphere of the reversed bordism, a 3-manifold with boundary the 2-sphere, and
`B'`, and a linear functional `φ` on `V_p(S²)`, the pairing with `B'`, such that

* `φ` sends the vector of every 3-manifold `M` with boundary the 2-sphere and a framed link `L`
  to a value of `θ_p` on a gluing of `(M, L)` and `B'`, and to `0` if no gluing of them has a
  value;
* `φ` sends the vector of the reversed bordism with the empty link to `η = ⟨S³⟩`, the value of
  the 3-sphere, and this is not zero;

so this vector is not zero: the space `V_p(S²)` of a surface with points is not zero. -/
theorem exists_pairing_mk_ball (r : ℕ) (A : ℂˣ) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    ∃ (B' : ExtendedBordismB extendedTwoSphere ExtendedSurface.empty)
      (j₁ : B'.reverse.toBordismB.carrier → (extendedSphere 0).toBordismB.carrier)
      (j₂ : B'.toBordismB.carrier → (extendedSphere 0).toBordismB.carrier)
      (φ : StateSpace (2 * r) A extendedTwoSphere →ₗ[ℂ] ℂ),
      B'.weight = 0 ∧ B'.reverse.IsGluing B' (extendedSphere 0) j₁ j₂ ∧
      IsValueAssignment (2 * r) A B' ∅
        (fun _ _ M L => φ (StateSpace.mk (2 * r) A M L)) ∧
      φ (StateSpace.mk (2 * r) A B'.reverse ∅) = eta (2 * r) A ∧
      eta (2 * r) A ≠ 0 ∧
      StateSpace.mk (2 * r) A B'.reverse ∅ ≠ 0 := by
  obtain ⟨hη, -, -⟩ := PairSanity.eta_sq_mul_colouredStabilizer r A (by omega) hA
  obtain ⟨B', j₁, j₂, hw, hglue⟩ := exists_isGluing_extendedSphere_ball
  have hval : IsExtendedValue (2 * r) A (extendedSphere 0) ∅ (eta (2 * r) A) := by
    have h := isExtendedValue_extendedSphere (2 * r) A 0
    rwa [zpow_zero, one_mul] at h
  have hg : IsGluedValue (2 * r) A B'.reverse ∅ B' ∅ (eta (2 * r) A) :=
    ⟨extendedSphere 0, ∅, j₁, j₂, hglue, by
      rw [Skein.FramedLink.coe_empty, Skein.FramedLink.coe_empty, Skein.FramedLink.coe_empty,
        Set.image_empty, Set.image_empty, Set.union_empty], hval⟩
  obtain ⟨z, hz, hz1, -⟩ := exists_isValueAssignment_eq (2 * r) A B' ∅
    B'.reverse ∅ B'.reverse ∅ hg hg fun _ => rfl
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk (2 * r) A B' ∅ z hz
  refine ⟨B', j₁, j₂, φ, hw, hglue, ?_, ?_, hη, ?_⟩
  · intro F hF M L
    beta_reduce
    rw [hφ F M L]
    exact hz F M L
  · rw [hφ, hz1]
  · intro h0
    have h1 := hφ ExtendedSurface.empty B'.reverse ∅
    rw [h0, map_zero, hz1] at h1
    exact hη h1.symm

/-- Value. The pairing sees the framed link of the second manifold: at `p = 2r`, `r ≥ 3`, and a
primitive `4r`-th root of unity `A`, the 3-sphere of weight `n'` contains a non-empty framed
link `Λ`, an annulus around an unknot whose edge links the core `m` times, and `V_p(∅)` has a
linear functional `φ`, the pairing with this 3-sphere and the link `Λ` in it, such that

* `φ` sends the vector of every 3-manifold `M` with a framed link `L` to a value of `θ_p` on a
  gluing of `(M, L)` and the 3-sphere of weight `n'` with the link `Λ`, and to `0` if no gluing
  of them has a value;
* `φ [S³, ∅] = κ ^ (n + n') η² (-A³) ^ m (-A² - A⁻²)` for the 3-sphere of weight `n`, the value
  `κ ^ (n + n') ⟨S³⟩ ⟨S³, Λ⟩` of the disjoint union of the two spheres, the link `Λ` in the
  second, and this is not zero.

The pairing with the same 3-sphere and the empty link sends this vector to `κ ^ (n + n') η²`
(`exists_pairing_mk_extendedSphere`). -/
theorem exists_pairing_link_mk_extendedSphere (r : ℕ) (A : ℂˣ) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (n n' m : ℤ) :
    ∃ (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n').toBordismB.carrier)
      (φ : StateSpace (2 * r) A ExtendedSurface.empty →ₗ[ℂ] ℂ),
      (Λ : Set (extendedSphere n').toBordismB.carrier).Nonempty ∧
      IsValueAssignment (2 * r) A (extendedSphere n') Λ
        (fun _ _ M L => φ (StateSpace.mk (2 * r) A M L)) ∧
      φ (StateSpace.mk (2 * r) A (extendedSphere n) ∅) =
        kappa (2 * r) A ^ (n + n') * (eta (2 * r) A ^ 2 *
          ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      φ (StateSpace.mk (2 * r) A (extendedSphere n) ∅) ≠ 0 := by
  have := connectedSpace_extendedSphere n
  have := connectedSpace_extendedSphere n'
  obtain ⟨hη, hκ, -⟩ := PairSanity.eta_sq_mul_colouredStabilizer r A (by omega) hA
  let o : PairSanity.circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  obtain ⟨Λ₀, hne₀, -, hval⟩ := PairSanity.isPairValue_sphere_unknot m o
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  let Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n').toBordismB.carrier := Λ₀.map ψ
  have hne : (Λ : Set (extendedSphere n').toBordismB.carrier).Nonempty := by
    have hc : (Λ : Set (extendedSphere n').toBordismB.carrier) = ψ '' (Λ₀ : Set _) :=
      Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ₀
    rw [hc]
    exact hne₀.image ψ
  have hs : IsPairValue (2 * r) A (extendedSphere n).toBordismB.carrier
      (extendedSphere n).toBordismB.orientation ∅ (eta (2 * r) A) := by
    have h := (PairSanity.isPairValue_sphere (2 * r) A).overHalfSpace
    rwa [Skein.FramedLink.map_empty] at h
  have hw : (extendedSphere n).weight + (extendedSphere n').weight = n + n' := rfl
  have hg : IsGluedValue (2 * r) A (extendedSphere n) ∅ (extendedSphere n') Λ
      (kappa (2 * r) A ^ (n + n') * (eta (2 * r) A ^ 2 *
        ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
    have h := IsGluedValue.of_isPairValue_of_isPairValue (M := extendedSphere n) (L := ∅)
      (N := extendedSphere n') (K := Λ) hs (hval (2 * r) A).overHalfSpace
    rw [hw] at h
    have e : eta (2 * r) A * (eta (2 * r) A *
        ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) =
        eta (2 * r) A ^ 2 *
          ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
      ring
    rwa [e] at h
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    have h4 : (A : ℂ) ^ 4 = -1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow] at h0
      field_simp at h0
      linear_combination -h0
    have h8 : (A : ℂ) ^ 8 = 1 := by
      have : (A : ℂ) ^ 8 = ((A : ℂ) ^ 4) ^ 2 := by ring
      rw [this, h4]
      norm_num
    have hdvd := hA.dvd_of_pow_eq_one 8 h8
    have : 4 * r ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  obtain ⟨z, hz, hz1, -⟩ := exists_isValueAssignment_eq (2 * r) A (extendedSphere n') Λ
    (extendedSphere n) ∅ (extendedSphere n) ∅ hg hg fun _ => rfl
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk (2 * r) A (extendedSphere n') Λ z hz
  refine ⟨Λ, φ, hne, ?_, ?_, ?_⟩
  · intro F hF M L
    beta_reduce
    rw [hφ F M L]
    exact hz F M L
  · rw [hφ, hz1]
  · rw [hφ, hz1]
    exact mul_ne_zero (zpow_ne_zero _ hκ)
      (mul_ne_zero (pow_ne_zero 2 hη) (mul_ne_zero (Units.ne_zero _) hδ))

/-! ### The passage from pairs, the empty surface and the universal construction -/

/-- Property. The invariant of pairs with the weight as its only new datum: a closed extended
3-manifold of weight `n`, with any number of components, has exactly the values `κ ^ n * v`,
where `v` runs over the values of the same manifold and link with the weight `0`. -/
theorem isExtendedValue_weight_iff {E E' : ExtendedSurface} (M : BordismB E.surface E'.surface)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier) (n : ℤ) (z : ℂ) :
    IsExtendedValue p A (⟨M, n⟩ : ExtendedBordismB E E') L z ↔
      ∃ v, IsExtendedValue p A (⟨M, 0⟩ : ExtendedBordismB E E') L v ∧
        z = kappa p A ^ n * v := by
  constructor
  · rintro ⟨hE, hE', m, U, v, h1, h2, h3, h4, rfl⟩
    exact ⟨∏ i, v i, ⟨hE, hE', m, U, v, h1, h2, h3, h4, by
      show _ = kappa p A ^ (0 : ℤ) * _
      rw [zpow_zero, one_mul]⟩, rfl⟩
  · rintro ⟨w, ⟨hE, hE', m, U, v, h1, h2, h3, h4, rfl⟩, rfl⟩
    refine ⟨hE, hE', m, U, v, h1, h2, h3, h4, ?_⟩
    show _ * (kappa p A ^ (0 : ℤ) * _) = _
    rw [zpow_zero, one_mul]

/-- Example. A surface with points: at `p = 2r`, `r ≥ 3`, and a primitive `4r`-th root of unity
`A` there is an extended surface with a point, the 2-sphere, whose space `V_p` is not zero. -/
theorem exists_nonempty_nontrivial_stateSpace (r : ℕ) (A : ℂˣ) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    ∃ S : ExtendedSurface, Nonempty S.surface.carrier ∧
      Nontrivial (StateSpace (2 * r) A S) := by
  obtain ⟨B', j₁, j₂, φ, -, -, -, -, -, hne⟩ := exists_pairing_mk_ball r A hr hA
  exact ⟨extendedTwoSphere, ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩, ⟨⟨_, 0, hne⟩⟩⟩

/-- Property. `V(∅) = ℂ`, first half: if every closed extended 3-manifold has a value, glued
values along the empty surface are unique and `κ` is not zero, then the vector of a closed
extended 3-manifold with a framed link is its value times the vector of the empty 3-manifold. -/
theorem mk_eq_smul_mk_emptyManifold (hκ : kappa p A ≠ 0)
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue p A X L v)
    (huniq : ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier]
      (N : ExtendedBordismB ExtendedSurface.empty E')
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (M : Filling ExtendedSurface.empty)
      (z z' : ℂ), IsGluedValue p A M.2.1 M.2.2 N K z → IsGluedValue p A M.2.1 M.2.2 N K z' →
        z = z')
    {F : ExtendedSurface} [IsEmpty F.surface.carrier]
    (M : ExtendedBordismB F ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) {v : ℂ}
    (hv : IsExtendedValue p A M L v) :
    StateSpace.mk p A M L = v • StateSpace.mk p A (emptyManifold 0) ∅ := by
  rw [← sub_eq_zero, ← toStateSpace_single, ← toStateSpace_single, ← map_smul, ← map_sub,
    toStateSpace_eq_zero_iff, mem_stateKernel_iff]
  intro E' _ N K z hz
  rw [map_sub, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, smul_eq_mul, sub_eq_zero]
  obtain ⟨w, hw⟩ := hex ExtendedSurface.empty E' N K
  have h1 := IsGluedValue.of_isExtendedValue hv hw hκ
  have h2 := IsGluedValue.of_isExtendedValue
    (isExtendedValue_emptyBordism_zero p A) hw hκ
  rcases hz F M L with hz1 | ⟨hno, -⟩
  · rcases hz ExtendedSurface.empty (emptyManifold 0) ∅ with hz0 | ⟨hno, -⟩
    · show z F M L = v * z ExtendedSurface.empty (emptyManifold 0) ∅
      rw [huniq E' N K (filling M L) _ _ hz1 h1,
        huniq E' N K (filling (emptyManifold 0) ∅) _ _ hz0 h2, one_mul]
    · exact absurd ⟨_, h2⟩ hno
  · exact absurd ⟨_, h1⟩ hno

/-- Property. `V(∅) = ℂ`: if every closed extended 3-manifold has a value, glued values along
the empty surface are unique and `κ` is not zero, the space of the empty surface has dimension
one.  At roots of unity of order `2p` these hypotheses are the first part of the theorem of
the field theory. -/
theorem finrank_stateSpace_empty (hκ : kappa p A ≠ 0)
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue p A X L v)
    (huniq : ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier]
      (N : ExtendedBordismB ExtendedSurface.empty E')
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (M : Filling ExtendedSurface.empty)
      (z z' : ℂ), IsGluedValue p A M.2.1 M.2.2 N K z → IsGluedValue p A M.2.1 M.2.2 N K z' →
        z = z') :
    Module.finrank ℂ (StateSpace p A ExtendedSurface.empty) = 1 := by
  refine finrank_eq_one (StateSpace.mk p A (emptyManifold 0) ∅) (mk_emptyManifold_ne_zero p A)
    fun x => ?_
  have hx : x ∈ Submodule.span ℂ {StateSpace.mk p A (emptyManifold 0) ∅} := by
    refine Submodule.span_le.2 ?_ ((span_mk_eq_top p A ExtendedSurface.empty).symm ▸
      Submodule.mem_top (x := x))
    rintro _ ⟨F, hF, M, L, rfl⟩
    obtain ⟨v, hv⟩ := hex F ExtendedSurface.empty M L
    exact Submodule.mem_span_singleton.2
      ⟨v, (mk_eq_smul_mk_emptyManifold hκ hex huniq M L hv).symm⟩
  exact Submodule.mem_span_singleton.1 hx

/-- The 3-manifolds with boundary the reverse of `S` and framed links: the pairing partners. -/
abbrev Partner (S : ExtendedSurface) : Type 1 :=
  Σ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1),
    Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier

/-- Property. The general universal construction given back: if every gluing has exactly one
value, `V_p(S)` is `UniversalConstruction.space` of the matrix of these values, by an
isomorphism that carries the vector of each 3-manifold to the class of its generator. -/
theorem exists_linearEquiv_universalConstruction_space {S : ExtendedSurface}
    (θ : Partner S → Filling S → ℂ)
    (hθ : ∀ (P : Partner S) (M : Filling S), IsGluedValue p A M.2.1 M.2.2 P.2.1 P.2.2 (θ P M))
    (huniq : ∀ (P : Partner S) (M : Filling S) (w : ℂ),
      IsGluedValue p A M.2.1 M.2.2 P.2.1 P.2.2 w → w = θ P M) :
    ∃ e : StateSpace p A S ≃ₗ[ℂ] UniversalConstruction.space θ,
      ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        e (StateSpace.mk p A M L) =
          Submodule.Quotient.mk (Finsupp.single (filling M L) (1 : ℂ)) := by
  have key : stateKernel p A S = LinearMap.ker (UniversalConstruction.pairing θ).flip := by
    ext a
    rw [mem_stateKernel_iff, LinearMap.mem_ker]
    constructor
    · intro h
      refine Finsupp.lhom_ext fun P c => ?_
      have h0 := @h P.1.1 P.1.2 P.2.1 P.2.2 (fun F hF M L => θ P (@filling S F hF M L))
        fun F hF M L => Or.inl (hθ P (@filling S F hF M L))
      rw [LinearMap.zero_apply, LinearMap.flip_apply, UniversalConstruction.pairing,
        Finsupp.linearCombination_single, LinearMap.smul_apply]
      exact (congrArg (c • ·) h0).trans (smul_zero c)
    · intro h E' hE' N K z hz
      have h0 := LinearMap.congr_fun h (Finsupp.single (⟨⟨E', hE'⟩, N, K⟩ : Partner S) (1 : ℂ))
      rw [LinearMap.zero_apply, LinearMap.flip_apply, UniversalConstruction.pairing,
        Finsupp.linearCombination_single, one_smul] at h0
      have he : onFilling z = θ ⟨⟨E', hE'⟩, N, K⟩ := funext fun M => by
        rcases @hz M.1.1 M.1.2 M.2.1 M.2.2 with hz' | ⟨hno, -⟩
        · exact huniq _ M _ hz'
        · exact absurd ⟨_, hθ ⟨⟨E', hE'⟩, N, K⟩ M⟩ hno
      rwa [he]
  exact ⟨Submodule.quotEquivOfEq _ _ key, fun _ _ _ _ => rfl⟩

/-- The plain 3-manifolds with boundary `S` and framed links: no weight is given. -/
abbrev PlainFilling (S : ExtendedSurface) : Type 1 :=
  Σ (F : {F : ExtendedSurface // IsEmpty F.surface.carrier}) (M : BordismB F.1.surface S.surface),
    Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier

/-- The plain 3-manifolds with boundary the reverse of `S` and framed links. -/
abbrev PlainPartner (S : ExtendedSurface) : Type 1 :=
  Σ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
    (N : BordismB S.surface E'.1.surface), Skein.FramedLink (𝓡∂ (2 + 1)) N.carrier

/-- The value of a gluing moves with the weight of the second piece by the powers of `κ`. -/
theorem isGluedValue_weight_add_right (hκ : kappa p A ≠ 0) {F S E' : ExtendedSurface}
    (M : ExtendedBordismB F S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (N : BordismB S.surface E'.surface) (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.carrier)
    (n k : ℤ) {z : ℂ} (h : IsGluedValue p A M L (⟨N, n⟩ : ExtendedBordismB S E') K z) :
    IsGluedValue p A M L (⟨N, n + k⟩ : ExtendedBordismB S E') K (kappa p A ^ k * z) := by
  obtain ⟨X, LX, j₁, j₂, ⟨hB, β, hβ, hw⟩, hL, hE, hE', m, U, v, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨⟨X.toBordismB, X.weight + k⟩, LX, j₁, j₂, ⟨hB, β, hβ, ?_⟩, hL, hE, hE', m, U, v, h1, h2,
    h3, h4, ?_⟩
  · change X.weight + k = M.weight + (n + k) - _
    rw [hw]
    change M.weight + n - _ + k = _
    ring
  · rw [← mul_assoc, ← zpow_add₀ hκ, add_comm]

/-- Property. **The weights are no datum of the space.**  If `κ` is not zero and `θ` is the matrix
of the glued values of plain 3-manifolds, each unique, with `0` where there is none, then `V_p(S)`
is the universal construction applied to plain 3-manifolds with framed links, as in the source: the
vectors of the 3-manifolds of weight `0` span, and between them there are no other relations. -/
theorem exists_linearEquiv_plain (hκ : kappa p A ≠ 0) {S : ExtendedSurface}
    (θ : PlainPartner S → PlainFilling S → ℂ)
    (hθ : ∀ (N : PlainPartner S) (M : PlainFilling S) (w : ℂ),
      IsGluedValue p A (⟨M.2.1, 0⟩ : ExtendedBordismB M.1.1 S) M.2.2
        (⟨N.2.1, 0⟩ : ExtendedBordismB S N.1.1) N.2.2 w → w = θ N M)
    (h0 : ∀ (N : PlainPartner S) (M : PlainFilling S),
      (¬ ∃ w, IsGluedValue p A (⟨M.2.1, 0⟩ : ExtendedBordismB M.1.1 S) M.2.2
        (⟨N.2.1, 0⟩ : ExtendedBordismB S N.1.1) N.2.2 w) → θ N M = 0) :
    ∃ e : UniversalConstruction.space θ ≃ₗ[ℂ] StateSpace p A S,
      ∀ (F : ExtendedSurface) [hF : IsEmpty F.surface.carrier] (M : BordismB F.surface S.surface)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier),
        e (Submodule.Quotient.mk (Finsupp.single (⟨⟨F, hF⟩, M, L⟩ : PlainFilling S) (1 : ℂ))) =
          StateSpace.mk p A (⟨M, 0⟩ : ExtendedBordismB F S) L := by
  -- the glued values for all weights
  have hshift : ∀ (N : PlainPartner S) (M : PlainFilling S) (m n k l : ℤ) (w : ℂ),
      IsGluedValue p A (⟨M.2.1, m⟩ : ExtendedBordismB M.1.1 S) M.2.2
        (⟨N.2.1, n⟩ : ExtendedBordismB S N.1.1) N.2.2 w →
      IsGluedValue p A (⟨M.2.1, m + k⟩ : ExtendedBordismB M.1.1 S) M.2.2
        (⟨N.2.1, n + l⟩ : ExtendedBordismB S N.1.1) N.2.2
          (kappa p A ^ l * (kappa p A ^ k * w)) :=
    fun N M m n k l w h => by
      have h1 := isGluedValue_weight_add hκ M.2.1 M.2.2 (⟨N.2.1, n⟩ : ExtendedBordismB S N.1.1)
        N.2.2 m k h
      exact isGluedValue_weight_add_right hκ (⟨M.2.1, m + k⟩ : ExtendedBordismB M.1.1 S) M.2.2
        N.2.1 N.2.2 n l h1
  let w (N : PlainPartner S) (n : ℤ) (F : ExtendedSurface) (hF : IsEmpty F.surface.carrier)
    (M : ExtendedBordismB F S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : ℂ :=
    kappa p A ^ n * (kappa p A ^ M.weight * θ N ⟨⟨F, hF⟩, M.toBordismB, L⟩)
  have hw : ∀ (N : PlainPartner S) (n : ℤ),
      IsValueAssignment p A (⟨N.2.1, n⟩ : ExtendedBordismB S N.1.1) N.2.2
        fun F hF M L => w N n F hF M L := by
    intro N n F hF ⟨M, m⟩ L
    by_cases h : ∃ v, IsGluedValue p A (⟨M, 0⟩ : ExtendedBordismB F S) L
        (⟨N.2.1, 0⟩ : ExtendedBordismB S N.1.1) N.2.2 v
    · obtain ⟨v, hv⟩ := h
      have e := hθ N ⟨⟨F, hF⟩, M, L⟩ v hv
      have := hshift N ⟨⟨F, hF⟩, M, L⟩ 0 0 m n v hv
      rw [zero_add, zero_add, e] at this
      exact Or.inl this
    · refine Or.inr ⟨fun ⟨v, hv⟩ => ?_, ?_⟩
      · have := hshift N ⟨⟨F, hF⟩, M, L⟩ m n (-m) (-n) v hv
        rw [add_neg_cancel, add_neg_cancel] at this
        exact h ⟨_, this⟩
      · simp only [w, h0 N ⟨⟨F, hF⟩, M, L⟩ h, mul_zero]
  let g : PlainFilling S → Filling S := fun M => ⟨M.1, ⟨M.2.1, 0⟩, M.2.2⟩
  let f : (PlainFilling S →₀ ℂ) →ₗ[ℂ] StateSpace p A S :=
    toStateSpace p A S ∘ₗ Finsupp.lmapDomain ℂ ℂ g
  have hf : ∀ (F : ExtendedSurface) [hF : IsEmpty F.surface.carrier]
      (M : BordismB F.surface S.surface) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier),
      f (Finsupp.single (⟨⟨F, hF⟩, M, L⟩ : PlainFilling S) 1) =
        StateSpace.mk p A (⟨M, 0⟩ : ExtendedBordismB F S) L := fun F hF M L =>
    congrArg (toStateSpace p A S) Finsupp.mapDomain_single
  have hker : LinearMap.ker f = LinearMap.ker (UniversalConstruction.pairing θ).flip := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, toStateSpace_eq_zero_iff,
      mem_stateKernel_iff]
    constructor
    · intro h
      refine Finsupp.lhom_ext fun N c => ?_
      have h1 := @h N.1.1 N.1.2 (⟨N.2.1, 0⟩ : ExtendedBordismB S N.1.1) N.2.2 _ (hw N 0)
      rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain] at h1
      have e : onFilling (fun F hF M L => w N 0 F hF M L) ∘ g = θ N := funext fun M => by
        change kappa p A ^ (0 : ℤ) * (kappa p A ^ (0 : ℤ) * θ N M) = θ N M
        rw [zpow_zero, one_mul, one_mul]
      rw [e] at h1
      rw [LinearMap.zero_apply, LinearMap.flip_apply, UniversalConstruction.pairing,
        Finsupp.linearCombination_single, LinearMap.smul_apply, h1, smul_zero]
    · intro h E' hE' ⟨N, n⟩ K z hz
      have h1 := LinearMap.congr_fun h (Finsupp.single (⟨⟨E', hE'⟩, N, K⟩ : PlainPartner S) (1 : ℂ))
      rw [LinearMap.zero_apply, LinearMap.flip_apply, UniversalConstruction.pairing,
        Finsupp.linearCombination_single, one_smul] at h1
      have e : onFilling z ∘ g = kappa p A ^ n • θ ⟨⟨E', hE'⟩, N, K⟩ := funext fun M => by
        rcases @hz M.1.1 M.1.2 ⟨M.2.1, 0⟩ M.2.2 with hv | ⟨hno, hv⟩
        · have := hshift ⟨⟨E', hE'⟩, N, K⟩ M 0 n 0 (-n) _ hv
          rw [add_neg_cancel, add_zero, zpow_zero, one_mul] at this
          change @z M.1.1 M.1.2 ⟨M.2.1, 0⟩ M.2.2 = kappa p A ^ n * θ ⟨⟨E', hE'⟩, N, K⟩ M
          rw [← hθ _ M _ this, ← mul_assoc, ← zpow_add₀ hκ, add_neg_cancel, zpow_zero, one_mul]
        · have := h0 ⟨⟨E', hE'⟩, N, K⟩ M fun ⟨v, h⟩ => hno ⟨_, by
            have := hshift ⟨⟨E', hE'⟩, N, K⟩ M 0 0 0 n v h
            rwa [zero_add, zero_add] at this⟩
          change @z M.1.1 M.1.2 ⟨M.2.1, 0⟩ M.2.2 = kappa p A ^ n * θ ⟨⟨E', hE'⟩, N, K⟩ M
          rw [this, mul_zero, hv]
      rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain, e,
        Finsupp.linearCombination_apply]
      rw [Finsupp.linearCombination_apply] at h1
      simpa [Finsupp.sum, mul_left_comm, ← Finset.mul_sum, zpow_ne_zero n hκ] using h1
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_mk_weight_zero_eq_top hκ S, Submodule.span_le]
    · rintro _ ⟨F, hF, M, L, rfl⟩
      exact ⟨_, hf F M L⟩
    · rintro E' hE' ⟨N, n⟩ K ⟨⟨F, hF⟩, ⟨M, m⟩, L⟩ v v' hv hv'
      have key : ∀ y, IsGluedValue p A (⟨M, m⟩ : ExtendedBordismB F S) L
          (⟨N, n⟩ : ExtendedBordismB S E') K y →
          kappa p A ^ (-n) * (kappa p A ^ (-m) * y) = θ ⟨⟨E', hE'⟩, N, K⟩ ⟨⟨F, hF⟩, M, L⟩ := by
        intro y hy
        have := hshift ⟨⟨E', hE'⟩, N, K⟩ ⟨⟨F, hF⟩, M, L⟩ m n (-m) (-n) y hy
        rw [add_neg_cancel, add_neg_cancel] at this
        exact hθ _ _ _ this
      exact mul_left_cancel₀ (zpow_ne_zero _ hκ)
        (mul_left_cancel₀ (zpow_ne_zero _ hκ) ((key v hv).trans (key v' hv').symm))
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj),
    fun F hF M L => hf F M L⟩

/-! ### A root of unity where uniqueness is elementary

At `p = 3` and `A = exp (π i / 3)` one has `A + A⁻¹ = 1`: the state sum of every diagram is `1`,
the Kirby colour is `1` and the constants `η` and `κ` are `1`.  So the values are unique there
without the theorem of Kirby. -/

/-- Value. At `p = 3` and `A = exp (π i / 3)` the constants `κ` and `η` are `1`, a full twist of
the core is `1`, the Kirby colour with any number of twists is `1`, and `A + A⁻¹ = 1`. -/
theorem constants_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    kappa 3 A = 1 ∧ eta 3 A = 1 ∧ twistFactor A 1 = 1 ∧
      (∀ k : ℤ, twistedColor A (levelColours 3) k = 1) ∧
      (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
  have hκ : kappa 3 A = 1 := by
    rw [kappa_odd_exp 3 (by decide) le_rfl A (by rw [hA]; norm_num),
      show -((3 / ((3 : ℕ) : ℂ) + (((3 : ℕ) : ℂ) + 1) / 4) * Real.pi * Complex.I)
        = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hcol : ∀ k : ℤ, twistedColor A (levelColours 3) k = 1 := fun k => by
    simp [PairSanity.levelColours_values.2.1, twistedColor, twistFactor]
  have htw : twistFactor A 1 = 1 := by
    have h3 : (A : ℂ) ^ 3 = -1 := by
      rw [hA, ← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / 3) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    ext
    simp [twistFactor, h3]
  refine ⟨hκ, ?_, htw, hcol, ?_⟩
  · unfold kappa colouredStabilizer at hκ
    rwa [hcol, Polynomial.eval_one, mul_one] at hκ
  · rw [Units.val_inv_eq_inv_val, hA, ← Complex.exp_neg,
      show (Real.pi : ℂ) * Complex.I / 3 = (Real.pi : ℂ) / 3 * Complex.I by ring]
    have hc := Complex.ofReal_cos (Real.pi / 3)
    rw [Real.cos_pi_div_three, Complex.cos, neg_mul] at hc
    push_cast at hc
    linear_combination (-2 : ℂ) * hc

/-- Value. At `p = 3` and `A = exp (π i / 3)` every value of every closed extended 3-manifold
with every framed link is `1`, whatever the weight and the presentation: uniqueness of `θ_p`,
with no hypothesis. -/
theorem eq_one_of_isExtendedValue_three_link (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) {E E' : ExtendedSurface}
    {X : ExtendedBordismB E E'} {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue 3 A X L z) : z = 1 := by
  obtain ⟨hκ, hη, htw, hcol, hsum⟩ := constants_three A hA
  obtain ⟨-, -, n, U, v, -, -, -, hval, rfl⟩ := h
  have hv : ∀ i, v i = 1 := fun i => by
    obtain ⟨oU, Λ, -, -, D, o, f, c, -, hi⟩ := hval i
    rw [hi]
    unfold pairDiagramValue
    rw [hη, hκ, one_pow, one_zpow, one_mul, one_mul,
      LinkPoly.multiBracketAt_eq_prod_eval_one A hsum]
    refine Finset.prod_eq_one fun a _ => ?_
    split <;> simp [hcol, htw]
  rw [hκ, one_zpow, one_mul]
  exact Finset.prod_eq_one fun i _ => hv i

/-- Property. At `p = 3` and `A = exp (π i / 3)` the glued values are unique. -/
theorem isGluedValue_unique_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) {E S E' : ExtendedSurface}
    (M : ExtendedBordismB E S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (N : ExtendedBordismB S E') (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    {z z' : ℂ} (h : IsGluedValue 3 A M L N K z) (h' : IsGluedValue 3 A M L N K z') : z = z' := by
  obtain ⟨X, LX, j₁, j₂, -, -, hv⟩ := h
  obtain ⟨X', LX', j₁', j₂', -, -, hv'⟩ := h'
  rw [eq_one_of_isExtendedValue_three_link A hA hv, eq_one_of_isExtendedValue_three_link A hA hv']

/-- Property. The choice of values is harmless at `p = 3` and `A = exp (π i / 3)`: for every `N`
there is only one assignment of values, and it is `1` on the pieces whose gluing with `N` has a
value and `0` on the others. -/
theorem isValueAssignment_three_eq (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) {S E' : ExtendedSurface}
    [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (z : ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S),
      Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → ℂ)
    (hz : IsValueAssignment 3 A N K z) (F : ExtendedSurface) [IsEmpty F.surface.carrier]
    (M : ExtendedBordismB F S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    [Decidable (∃ v, IsGluedValue 3 A M L N K v)] :
    z F M L = if ∃ v, IsGluedValue 3 A M L N K v then 1 else 0 := by
  rcases hz F M L with hv | ⟨hno, h0⟩
  · rw [if_pos ⟨_, hv⟩]
    obtain ⟨X, LX, j₁, j₂, -, -, hv⟩ := hv
    exact eq_one_of_isExtendedValue_three_link A hA hv
  · rw [if_neg hno, h0]

open Classical in
/-- Property. The space itself at `p = 3` and `A = exp (π i / 3)`, with no hypothesis: a
combination of vectors is zero exactly when, for every `N` with a framed link, the coefficients
of the pieces whose gluing with `N` has a value sum to zero. -/
theorem sum_smul_mk_eq_zero_iff_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) {S : ExtendedSurface} {ι : Type}
    [Fintype ι] (F : ι → ExtendedSurface) [∀ k, IsEmpty (F k).surface.carrier]
    (M : ∀ k, ExtendedBordismB (F k) S)
    (L : ∀ k, Skein.FramedLink (𝓡∂ (2 + 1)) (M k).toBordismB.carrier) (a : ι → ℂ) :
    ∑ k, a k • StateSpace.mk 3 A (M k) (L k) = 0 ↔
      ∀ (E' : ExtendedSurface) [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E')
        (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier),
        ∑ k, (if ∃ v, IsGluedValue 3 A (M k) (L k) N K v then a k else 0) = 0 := by
  rw [sum_smul_mk_eq_zero_iff]
  constructor
  · intro h E' _ N K
    have h' := h E' N K
      (fun G _ M' L' => if ∃ v, IsGluedValue 3 A M' L' N K v then 1 else 0)
      fun G _ M' L' => by
        beta_reduce
        split_ifs with hv
        · obtain ⟨v, hv'⟩ := hv
          obtain ⟨X, LX, j₁, j₂, hX, hL, hval⟩ := hv'
          rw [eq_one_of_isExtendedValue_three_link A hA hval] at hval
          exact Or.inl ⟨X, LX, j₁, j₂, hX, hL, hval⟩
        · exact Or.inr ⟨hv, rfl⟩
    simpa [mul_ite] using h'
  · intro h E' _ N K z hz
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h E' N K)
    rw [isValueAssignment_three_eq A hA N K z hz]
    simp [mul_ite]

/-- Property. The weight at `p = 3` and `A = exp (π i / 3)`, with no hypothesis: it does not
change the vector, as `κ = 1` there. -/
theorem mk_weight_add_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    {F S : ExtendedSurface} [IsEmpty F.surface.carrier] (M : BordismB F.surface S.surface)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier) (n k : ℤ) :
    StateSpace.mk 3 A (⟨M, n + k⟩ : ExtendedBordismB F S) L =
      StateSpace.mk 3 A (⟨M, n⟩ : ExtendedBordismB F S) L := by
  have hκ := (constants_three A hA).1
  rw [mk_weight_add (by rw [hκ]; exact one_ne_zero) M L n k
    fun E' _ N K z z' h h' =>
      isGluedValue_unique_three A hA (⟨M, n⟩ : ExtendedBordismB F S) L N K h h',
    hκ, one_zpow, one_smul]

/-- Property. At `p = 3` and `A = exp (π i / 3)` the 3-manifolds of weight `0` span, with no
hypothesis. -/
theorem span_mk_weight_zero_eq_top_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) (S : ExtendedSurface) :
    Submodule.span ℂ {x : StateSpace 3 A S | ∃ (F : ExtendedSurface)
      (_ : IsEmpty F.surface.carrier) (M : BordismB F.surface S.surface)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier),
        StateSpace.mk 3 A (⟨M, 0⟩ : ExtendedBordismB F S) L = x} = ⊤ :=
  span_mk_weight_zero_eq_top (by rw [(constants_three A hA).1]; exact one_ne_zero) S
    fun _ _ N K M _ _ h h' => isGluedValue_unique_three A hA M.2.1 M.2.2 N K h h'

open Classical in
/-- Property. At `p = 3` and `A = exp (π i / 3)`, with no hypothesis, the space is the universal
construction applied to plain 3-manifolds with framed links: the entry of the matrix is `1` if the
gluing has a value and `0` if it has none. -/
theorem exists_linearEquiv_plain_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) (S : ExtendedSurface) :
    ∃ e : UniversalConstruction.space (fun (N : PlainPartner S) (M : PlainFilling S) =>
        if ∃ w, IsGluedValue 3 A (⟨M.2.1, 0⟩ : ExtendedBordismB M.1.1 S) M.2.2
          (⟨N.2.1, 0⟩ : ExtendedBordismB S N.1.1) N.2.2 w then 1 else 0) ≃ₗ[ℂ] StateSpace 3 A S,
      ∀ (F : ExtendedSurface) [hF : IsEmpty F.surface.carrier] (M : BordismB F.surface S.surface)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.carrier),
        e (Submodule.Quotient.mk (Finsupp.single (⟨⟨F, hF⟩, M, L⟩ : PlainFilling S) (1 : ℂ))) =
          StateSpace.mk 3 A (⟨M, 0⟩ : ExtendedBordismB F S) L :=
  exists_linearEquiv_plain (by rw [(constants_three A hA).1]; exact one_ne_zero) _
    (fun _ _ w hw => by
      obtain ⟨X, LX, j₁, j₂, -, -, hv⟩ := id hw
      rw [if_pos ⟨w, hw⟩, eq_one_of_isExtendedValue_three_link A hA hv])
    fun _ _ h => if_neg h

/-! ### Extended bordisms act on the spaces

Where every closed extended 3-manifold with a framed link has at most one value of `θ_p`, the
spaces and the vectors form a functor. -/

/-- Property. At `p = 3` and `A = exp (π i / 3)` every closed extended 3-manifold with a framed link
has at most one value, with no hypothesis; so the results below hold there as they stand. -/
theorem hasUniqueValues_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    HasUniqueValues 3 A := fun _ _ _ _ _ _ h h' =>
  (eq_one_of_isExtendedValue_three_link A hA h).trans
    (eq_one_of_isExtendedValue_three_link A hA h').symm

section Functor

variable {S S' S'' : ExtendedSurface}

/-- The linear map `T` sends the vector of every 3-manifold `M` with boundary `S` and a framed link
`L` to the vector of every gluing of `M` and the extended bordism `W`, with the union of `L` and
the framed link `K` in `W`. -/
def IsBordismMap (W : ExtendedBordismB S S')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (T : StateSpace p A S →ₗ[ℂ] StateSpace p A S') : Prop :=
  ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB F S')
    (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing W X j₁ j₂ →
    (LX : Set X.toBordismB.carrier) =
      j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set W.toBordismB.carrier) →
    T (StateSpace.mk p A M L) = StateSpace.mk p A X LX

/-- Every 3-manifold with boundary `S` and a framed link in it has a gluing with every extended
bordism from `S` with a framed link. -/
theorem exists_gluing (F : ExtendedSurface) [hF : IsEmpty F.surface.carrier]
    (M : ExtendedBordismB F S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (W : ExtendedBordismB S S') (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃ (X : ExtendedBordismB F S') (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing W X j₁ j₂ ∧
      (LX : Set X.toBordismB.carrier) =
        j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set W.toBordismB.carrier) :=
  FurtherNotions.QuantumAction.exists_framedLink_isGluing
    ⟨⟨F, hF⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩ W K

/-- Property. An extended bordism from `S` to `S'` with a framed link has exactly one map
`V_p(S) → V_p(S')`, where the values of `θ_p` are unique. -/
theorem existsUnique_isBordismMap (hu : HasUniqueValues p A) (W : ExtendedBordismB S S')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    ∃! T : StateSpace p A S →ₗ[ℂ] StateSpace p A S', IsBordismMap W K T := by
  obtain ⟨T, hT⟩ := FurtherNotions.QuantumAction.exists_isLinkOperator
    (HasUniqueValues.hasInvariantVectors hu) W K
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  obtain ⟨Ψ', hΨ'⟩ := PointStateSpace.exists_linearEquiv_stateSpace S' p A
  have hV : IsBordismMap W K (Ψ'.symm.toLinearMap ∘ₗ T ∘ₗ Ψ.toLinearMap) :=
    fun F hF M L X LX j₁ j₂ hX hLX => Ψ'.symm_apply_eq.2 ((congrArg T (hΨ F hF M L)).trans
      ((hT _ X LX _ j₁ j₂ hX hLX).trans (hΨ' F hF X LX).symm))
  refine ⟨_, hV, fun U hU => ?_⟩
  refine ComparisonTheorems.QuantumRepresentation.stateSpace_hom_ext fun {F} hF M L => ?_
  obtain ⟨X, LX, j₁, j₂, hX, hLX⟩ := exists_gluing F M L W K
  exact (hU F M L X LX j₁ j₂ hX hLX).trans (hV F M L X LX j₁ j₂ hX hLX).symm

/-- Property. The maps of two extended bordisms which can be glued compose to the map of their
gluing. -/
theorem IsBordismMap.comp (hu : HasUniqueValues p A) {W : ExtendedBordismB S S'}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier} {W' : ExtendedBordismB S' S''}
    {K' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier} {V : ExtendedBordismB S S''}
    {KV : Skein.FramedLink (𝓡∂ (2 + 1)) V.toBordismB.carrier}
    {i₁ : W.toBordismB.carrier → V.toBordismB.carrier}
    {i₂ : W'.toBordismB.carrier → V.toBordismB.carrier} (hV : W.IsGluing W' V i₁ i₂)
    (hKV : (KV : Set V.toBordismB.carrier) =
      i₁ '' (K : Set W.toBordismB.carrier) ∪ i₂ '' (K' : Set W'.toBordismB.carrier))
    {T : StateSpace p A S →ₗ[ℂ] StateSpace p A S'} {T' : StateSpace p A S' →ₗ[ℂ] StateSpace p A S''}
    (hT : IsBordismMap W K T) (hT' : IsBordismMap W' K' T') : IsBordismMap V KV (T' ∘ₗ T) := by
  intro F hF M L X LX j₁ j₂ hX hLX
  obtain ⟨Y, LY, k₁, k₂, hY, hLY⟩ := exists_gluing F M L W K
  obtain ⟨Z, LZ, l₁, l₂, hZ, hLZ⟩ := exists_gluing F Y LY W' K'
  obtain ⟨U, hU, -⟩ := existsUnique_isBordismMap hu V KV
  rw [LinearMap.comp_apply, hT F M L Y LY k₁ k₂ hY hLY, hT' F Y LY Z LZ l₁ l₂ hZ hLZ,
    ← hU F M L X LX j₁ j₂ hX hLX]
  refine (hU F M L Z LZ _ _ (hY.assoc hV hZ) ?_).symm
  rw [hLZ, hLY, hKV, Set.union_comm (i₁ '' _)]
  exact FurtherNotions.PointAction.image_gluing_assoc hY.1 hV.1 hZ.1 _ _ _

/-- Property. The mapping cylinder of the identity acts as the identity. -/
theorem isBordismMap_id (hu : HasUniqueValues p A) (hS : S.surface.orientation.Preserves
    S.surface.orientation (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    IsBordismMap (p := p) (A := A) (ExtendedBordismB.mappingCylinder (S' := S)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) hS) ∅ LinearMap.id := by
  intro F hF M L X LX j₁ (j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier) hX hLX
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  refine Ψ.injective ((hΨ F hF M L).trans (((StatementNotions.isMappingClassOperator_refl
    (P := BandedPoints.empty S) hu hS).2 _ X LX ((PointStateSpace.isTangle_empty_outCollar_iff
      X _).2 ⟨LX, rfl⟩) j₁ j₂ hX ?_).trans (hΨ F hF X LX).symm))
  rw [hLX, BandedPoints.slidStrands_empty, Skein.FramedLink.coe_empty]
  rfl

/-! ### The mapping class group -/

open ClosedOrientedManifold in
/-- Property. The mapping class group acts: gluing the mapping cylinder of a diffeomorphism `f` of
`S`, with the weight `n`, to the 3-manifolds with boundary `S` is an automorphism `U f n` of
`V_p(S)`.  The automorphisms compose as the extended mapping classes `(f, n)` do and, where `θ_p`
has one value, isotopic diffeomorphisms have the same. -/
theorem exists_action_mappingCylinder (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    ∃ U : OrientedDiffeo S.surface S.surface → ℤ → (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S),
      (∀ f g n k x, U g k (U f n x) =
        U (f.trans g) (ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
          (IsotopyClass.mk g, k) (IsotopyClass.mk f, n)).2 x) ∧
      (HasUniqueValues p A → ∀ f g n, f.Isotopic g → U f n = U g n) ∧
      ∀ (f : OrientedDiffeo S.surface S.surface) (n : ℤ) (E : ExtendedSurface)
        (_ : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        ∃ (X : ExtendedBordismB E S) (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
          (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
          (j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier),
          M.IsGluing { ExtendedBordismB.mappingCylinder (S' := S) f.1 f.2 with weight := n } X
            j₁ j₂ ∧
            (K : Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) ∧
            U f n (StateSpace.mk p A M L) = StateSpace.mk p A X K := by
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  have hP := fun f : OrientedDiffeo S.surface S.surface => HasUniqueValues.isCarried_empty f.1
  choose T hT using fun (f : OrientedDiffeo S.surface S.surface) (n : ℤ) =>
    PointStateSpace.exists_map_mk (p := p) (A := A)
      (fun F : PointFilling (BandedPoints.empty S) => F.mapped f.2 (hP f) n)
      (fun E' N K hK => by
        obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff f.2 (hP f) n N
        exact ⟨E', ⟨N.toBordismB.relabelIn f.1 f.2, w⟩, K, hK.comp_prodMap (hP f),
          fun F z => hw p A F K z⟩)
      (fun F h => h.mapped f.2 _ n)
  have hTT : ∀ f g n k F, T g k (T f n (PointStateSpace.mk p A F)) =
      T (f.trans g) (ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
          (IsotopyClass.mk g, k) (IsotopyClass.mk f, n)).2 (PointStateSpace.mk p A F) :=
    fun f g n k F => by
      rw [hT, hT, hT, PointFilling.mapped_mapped f g]
  have hone : ∀ f : OrientedDiffeo S.surface S.surface,
      f.1 = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞ → T f 0 = LinearMap.id :=
    fun ⟨f, hf'⟩ hf => PointStateSpace.hom_ext fun F => by
      obtain rfl : f = _ := hf
      refine (hT _ 0 F).trans (congrArg (PointStateSpace.mk p A) ?_)
      simp only [PointFilling.mapped, PointFilling.relabelOut]
      rw [PointStateSpace.mappedCorrection_refl F hf', add_zero, sub_zero]
      rfl
  have hinv : ∀ (f : OrientedDiffeo S.surface S.surface) (n : ℤ),
      T f.symm (-n) ∘ₗ T f n = LinearMap.id := fun f n => PointStateSpace.hom_ext fun F => by
    have h0 : (ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
        (IsotopyClass.mk f.symm, -n) (IsotopyClass.mk f, n)).2 = 0 :=
      congrArg Prod.snd (ExtendedMorphism.inv_comp (Y₁ := S) (Y₂ := S) (IsotopyClass.mk f, n))
    rw [LinearMap.comp_apply, hTT, h0, hone _ (Diffeomorph.self_trans_symm f.1)]
  let V : OrientedDiffeo S.surface S.surface → ℤ →
      (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)) := fun f n =>
    LinearEquiv.ofLinearMap (T f n) (T f.symm (-n)) ((neg_neg n ▸ hinv f.symm (-n) :)) (hinv f n)
  let U : OrientedDiffeo S.surface S.surface → ℤ → (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) :=
    fun f n => (Ψ.trans (V f n)).trans Ψ.symm
  have hU : ∀ f n x, Ψ (U f n x) = T f n (Ψ x) := fun f n x => Ψ.apply_symm_apply _
  refine ⟨U, fun f g n k x => Ψ.injective ?_, fun hu f g n h => LinearEquiv.ext fun x =>
    Ψ.injective ?_, fun f n E hE M L => ?_⟩
  · rw [hU, hU, hU]
    exact LinearMap.congr_fun (PointStateSpace.hom_ext (T := T g k ∘ₗ T f n) (hTT f g n k)) (Ψ x)
  · rw [hU, hU]
    refine LinearMap.congr_fun (PointStateSpace.hom_ext fun F => ?_) (Ψ x)
    rw [hT, hT]
    exact hu.mk_mapped_eq_of_isotopic h _ _ F n
  · let F : PointFilling (BandedPoints.empty S) :=
      ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩
    obtain ⟨j₁, j₂, hg, hK⟩ := F.exists_isGluing_mapped f.2 (hP f) n
    obtain ⟨K, hK'⟩ := (PointStateSpace.isTangle_empty_outCollar_iff (F.mapped f.2 (hP f) n).2.1
      (F.mapped f.2 (hP f) n).2.2.1).1 (F.mapped f.2 (hP f) n).2.2.2
    refine ⟨(F.mapped f.2 (hP f) n).2.1, K, j₁, j₂, hg, ?_, Ψ.injective ?_⟩
    · rw [hK', hK, BandedPoints.strands, BandedPoints.cableSet_empty]
      simp [F]
    · refine (hU f n _).trans ((congrArg (T f n) (hΨ E hE M L)).trans ((hT f n F).trans ?_))
      refine Eq.trans (congrArg (PointStateSpace.mk p A) ?_) (hΨ E hE _ K).symm
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hK'.symm))))

/-- Property. **The mapping class group acts on `V_p(S)` up to scalars**, for every extended surface
`S`, where the values of `θ_p` are unique and `κ` is not zero: there is exactly one homomorphism
from the mapping class group to the automorphisms of `V_p(S)` modulo scalars which sends the class
of every diffeomorphism to the class of the map of its mapping cylinder. -/
theorem existsUnique_mappingClassAction (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    (S : ExtendedSurface) :
    ∃! ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
          Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S),
      ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
        (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
        (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
          ∃ T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S,
            ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
              IsBordismMap (ExtendedBordismB.mappingCylinder f' hf') ∅ T.toLinearMap := by
  have hiff : ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf : S.surface.orientation.Preserves S.surface.orientation f)
      (T : StateSpace p A S →ₗ[ℂ] StateSpace p A S),
      IsBordismMap (ExtendedBordismB.mappingCylinder f hf) ∅ T ↔ FurtherNotions.IsBordismOperator
        (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) T := fun f hf T => by
    simp only [IsBordismMap, FurtherNotions.IsBordismOperator, Skein.FramedLink.coe_empty,
      Set.image_empty, Set.union_empty]
    exact ⟨fun h F hF M X L LX j₁ j₂ => h F M L X LX j₁ j₂,
      fun h F hF M L X LX j₁ j₂ => h M X L LX j₁ j₂⟩
  simp only [hiff]
  exact existsUnique_of_exists_of_unique
    (ComparisonTheorems.QuantumRepresentation.exists_monoidHom_isBordismOperator hu hκ S)
    fun _ _ => ComparisonTheorems.QuantumRepresentation.monoidHom_eq_of_isBordismOperator

end Functor

/-! ### The torus -/

/-- Value. The 3-sphere is the union of two solid tori `H` and `N`.  With and without framed links
`L` and `K` around their cores the four gluings are the 3-sphere with the empty link, with an
unknot, with another, and with a Hopf link, so their values of `θ_p` are `η`, `η μ^a δ`, `η μ^b δ`
and `η μ^a (-A⁴ - A⁻⁴) μ^b δ`, where `μ = -A³` and `δ = -A² - A⁻²`. -/
theorem exists_isGluedValue_torus (p : ℕ) (A : ℂˣ) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (a b : ℤ), L ≠ ∅ ∧
      IsGluedValue p A H ∅ N ∅ (eta p A) ∧
      IsGluedValue p A H L N ∅ (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsGluedValue p A H ∅ N K (eta p A * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsGluedValue p A H L N K
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
          (((twistFactor A 1 ^ b : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  obtain ⟨H, N, j₁, j₂, L, K, Λ₁, Λ₂, Λ₃, a, b, hG, hne, h₁, h₂, h₃, hp₁, hp₂, hp₃⟩ :=
    exists_torusCores p A
  have := connectedSpace_extendedSphere 0
  have key {M : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier}
      {M' : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier}
      {Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {v : ℂ}
      (hΛ : CGP.UnitBall.s3Diffeo '' Λ = j₁ '' M ∪ j₂ '' M')
      (h : IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) Λ v) : IsGluedValue p A H M N M' v := by
    have h' := IsExtendedValue.of_isPairValue (X := extendedSphere 0) h.overHalfSpace
    refine ⟨extendedSphere 0, _, j₁, j₂, hG, ?_, by simpa [extendedSphere] using h'⟩
    have ho : (Manifold.sphereOrientation (2 + 1)).Preserves (BordismB.sphere 2).orientation
        CGP.UnitBall.s3Diffeo := Manifold.ModelChange.preserves_equiv _ _ _
    exact (Skein.FramedLink.coe_map CGP.UnitBall.s3Diffeo.contMDiff CGP.UnitBall.s3Diffeo.injective
      ho Λ).trans hΛ
  refine ⟨H, N, L, K, a, b, ?_, ⟨extendedSphere 0, ∅, j₁, j₂, hG, ?_, ?_⟩, key ?_ hp₁, key ?_ hp₂,
    key h₃ hp₃⟩
  · rintro rfl
    simp [Skein.FramedLink.coe_empty] at hne
  · simp [Skein.FramedLink.coe_empty]
  · simpa using isExtendedValue_extendedSphere p A 0
  · simp [h₁, Skein.FramedLink.coe_empty]
  · simp [h₂, Skein.FramedLink.coe_empty]

/-- Value. **Independent vectors of a solid torus.**  By the values above a solid torus without a
link and the same solid torus with a band around its core have linearly independent vectors where
`η ≠ 0`, `δ ≠ 0` and `-A⁴ - A⁻⁴ ≠ δ`. -/
theorem exists_torus_linearIndependent (hη : eta p A ≠ 0)
    (hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0)
    (hH : -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4 ≠ -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      LinearIndependent ℂ ![StateSpace.mk p A H ∅, StateSpace.mk p A H L] := by
  obtain ⟨H, N, L, K, a, b, hL, h₁, h₂, h₃, h₄⟩ := exists_isGluedValue_torus p A
  have hfill : filling H ∅ ≠ filling H L := fun h =>
    hL (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2).symm
  have key {M : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {u v : ℂ}
      (hu : IsGluedValue p A H ∅ N M u) (hv : IsGluedValue p A H L N M v) :
      ∃ φ : StateSpace p A flatTorusExtended →ₗ[ℂ] ℂ,
        φ (StateSpace.mk p A H ∅) = u ∧ φ (StateSpace.mk p A H L) = v := by
    obtain ⟨z, hz, e, e'⟩ := exists_isValueAssignment_eq p A N M H ∅ H L hu hv
      fun h => absurd h hfill
    obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk p A N M z hz
    exact ⟨φ, (hφ _ _ _).trans e, (hφ _ _ _).trans e'⟩
  obtain ⟨φ, hφ₀, hφ₁⟩ := key h₁ h₂
  obtain ⟨ψ, hψ₀, hψ₁⟩ := key h₃ h₄
  refine ⟨H, L, LinearIndependent.pair_iff.2 fun s t hst => ?_⟩
  have e₁ := congrArg φ hst
  have e₂ := congrArg ψ hst
  simp only [map_add, map_smul, map_zero, hφ₀, hφ₁, hψ₀, hψ₁, smul_eq_mul] at e₁ e₂
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2
  set ν : ℂ := -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4
  set μa : ℂ := ((twistFactor A 1 ^ a : ℂˣ) : ℂ)
  set μb : ℂ := ((twistFactor A 1 ^ b : ℂˣ) : ℂ)
  have ht : t * (eta p A * μa * μb * δ * (ν - δ)) = 0 := by
    linear_combination e₂ - μb * δ * e₁
  obtain rfl : t = 0 := (mul_eq_zero.1 ht).resolve_right <| mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hη (Units.ne_zero _)) (Units.ne_zero _)) hδ) (sub_ne_zero.2 hH)
  exact ⟨(mul_eq_zero.1 (by linear_combination e₁ : s * eta p A = 0)).resolve_right hη, rfl⟩

/-- Value. At a primitive `2p`-th root of unity the constants `η` and `κ` are not zero. -/
theorem constants_ne_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    eta p A ≠ 0 ∧ kappa p A ≠ 0 := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have h := PairSanity.eta_sq_mul_colouredStabilizer k A (by omega)
      (by rwa [show 4 * k = 2 * (2 * k) by ring])
    exact ⟨h.1, h.2.1⟩
  · exact eta_ne_zero_and_kappa_ne_zero ⟨k, rfl⟩ hp A (Or.inl hA)

/-- Value. At a primitive `2p`-th root of unity with `p ≥ 5` the value `-A² - A⁻²` of the unknot is
not zero and different from `-A⁴ - A⁻⁴`. -/
theorem loopValue_ne (hp : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 ∧
      -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4 ≠ -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by
  have hne : ∀ k, 0 < k → k < 2 * p → (A : ℂ) ^ k ≠ 1 := fun k h0 h1 =>
    hA.pow_ne_one_of_pos_of_lt h0.ne' h1
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  rw [Units.val_inv_eq_inv_val]
  constructor
  · intro h
    field_simp at h
    exact hne 8 (by norm_num) (by omega) (by linear_combination -((A : ℂ) ^ 4 - 1) * h)
  · intro h
    field_simp at h
    have h' : ((A : ℂ) ^ 2 - 1) * ((A : ℂ) ^ 6 - 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h').elim (fun h => hne 2 (by norm_num) (by omega) (sub_eq_zero.1 h))
      fun h => hne 6 (by norm_num) (by omega) (sub_eq_zero.1 h)

/-- Value. **The space of the torus is more than a line**: at a primitive `2p`-th root of unity with
`p ≥ 5`, where the source has the `⌊(p - 1) / 2⌋` colours of the core of the solid torus, the space
`V_p(T²)` has dimension at least two. -/
theorem two_le_rank_torus (hp : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    2 ≤ Module.rank ℂ (StateSpace p A flatTorusExtended) := by
  obtain ⟨hδ, hν⟩ := loopValue_ne hp hA
  obtain ⟨H, L, h⟩ := exists_torus_linearIndependent (constants_ne_zero (by omega) hA).1 hδ hν
  simpa using h.cardinal_lift_le_rank

open Manifold.FlatTorus FurtherTheory.TwistEigenvalue in
/-- Value. **The Dehn twist of the torus.**  The torus bounds a solid torus `H` with bands `core k`
around its core, turning `k` times, such that every map of the mapping cylinder of the Dehn twist
fixes the vector of `H` without a link and sends that of `core k` to that of `core (k + 1)`.  The
pairing with the other solid torus of the 3-sphere sends the first vector to `η` and the second to
`η (-A³) ^ k (-A² - A⁻²)`. -/
theorem exists_dehnTwist_core :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (core : ℤ → Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier), ∀ (p : ℕ) (A : ℂˣ),
      (∀ T : StateSpace p A flatTorusExtended →ₗ[ℂ] StateSpace p A flatTorusExtended,
        IsBordismMap (ExtendedBordismB.mappingCylinder dehnTwist preserves_dehnTwist) ∅ T →
          T (StateSpace.mk p A H ∅) = StateSpace.mk p A H ∅ ∧
          ∀ k, T (StateSpace.mk p A H (core k)) = StateSpace.mk p A H (core (k + 1))) ∧
      ∃ ℓ : StateSpace p A flatTorusExtended →ₗ[ℂ] ℂ, ℓ (StateSpace.mk p A H ∅) = eta p A ∧
        ∀ k : ℤ, ℓ (StateSpace.mk p A H (core k)) =
          eta p A * ((-(A : ℂ) ^ 3) ^ k * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  obtain ⟨H, core, h, -, hℓ⟩ := exists_coreFilling
  refine ⟨⟨H, 0⟩, core, fun p A => ⟨fun T hT => ?_, ?_⟩⟩
  · have key : ∀ (k : ℤ) (L L' : Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier),
        (∀ j : H.carrier → H.carrier, j '' (core k : Set H.carrier) = core (k + 1) →
          (L' : Set H.carrier) = j '' (L : Set H.carrier)) →
        T (StateSpace.mk p A (S := flatTorusExtended) (E := ExtendedSurface.empty) ⟨H, 0⟩ L) =
          StateSpace.mk p A (S := flatTorusExtended) (E := ExtendedSurface.empty) ⟨H, 0⟩ L' :=
        fun k L L' hL => by
      obtain ⟨j₁, j₂, hg, hj⟩ := h k 0 0
      refine hT _ _ _ _ _ j₁ j₂ hg ((hL j₁ hj).trans ?_)
      rw [Skein.FramedLink.coe_empty]
      exact ((congrArg (j₁ '' _ ∪ ·) (Set.image_empty j₂)).trans (Set.union_empty _)).symm
    refine ⟨key 0 ∅ ∅ fun j _ => ?_, fun k => key k _ _ fun j hj => hj.symm⟩
    rw [Skein.FramedLink.coe_empty, Set.image_empty]
  · obtain ⟨ℓ, h₁, h₀⟩ := hℓ p A
    obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace flatTorusExtended p A
    have hΨ' := hΨ ExtendedSurface.empty ExtendedSurface.isEmpty_surface_empty ⟨H, 0⟩
    refine ⟨ℓ ∘ₗ Ψ.toLinearMap, (congrArg ℓ (hΨ' ∅)).trans ((h₀ 0).trans (by simp)), fun k =>
      (congrArg ℓ (hΨ' (core k))).trans ((h₁ 0 k).trans ?_)⟩
    rw [Units.val_zpow_eq_zpow_val, WRT.coe_twistFactor_one, zpow_zero, one_mul]

open Manifold.FlatTorus in
/-- Value. From `p = 5` on, at a primitive `2p`-th root of unity, the Dehn twist of the torus does
not act as a scalar: the mapping class group really moves the vectors of `V_p(T²)`. -/
theorem ne_smul_of_isBordismMap_dehnTwist (hp : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {T : StateSpace p A flatTorusExtended →ₗ[ℂ] StateSpace p A flatTorusExtended}
    (hT : IsBordismMap (ExtendedBordismB.mappingCylinder dehnTwist preserves_dehnTwist) ∅ T)
    (c : ℂ) : T ≠ c • LinearMap.id := by
  rintro rfl
  obtain ⟨H, core, h⟩ := exists_dehnTwist_core
  obtain ⟨h, ℓ, hℓ₀, hℓ⟩ := h p A
  have hη := (constants_ne_zero (by omega) hA).1
  have h₀ := congrArg ℓ (h _ hT).1
  have h₁ := congrArg ℓ ((h _ hT).2 0)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hℓ₀, hℓ, smul_eq_mul, zero_add,
    zpow_zero, zpow_one, one_mul] at h₀ h₁
  rw [mul_right_cancel₀ hη (h₀.trans (one_mul _).symm), one_mul] at h₁
  have h₃ := mul_right_cancel₀ (loopValue_ne hp hA).1 ((one_mul _).trans (mul_left_cancel₀ hη h₁))
  exact hA.pow_ne_one_of_pos_of_lt (l := 6) (by norm_num) (by omega)
    (by linear_combination ((A : ℂ) ^ 3 - 1) * h₃)

/-! ### The ranks of one torus and of two -/

open Classical in
/-- Property. Framed links in a 3-manifold `M` have linearly independent vectors when the values of
`θ_p` on the gluings with framed links in a 3-manifold `N` on the other side form a regular
matrix. -/
theorem linearIndependent_mk_of_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {F S E' : ExtendedSurface} [IsEmpty F.surface.carrier] [IsEmpty E'.surface.carrier]
    {M : ExtendedBordismB F S} {N : ExtendedBordismB S E'}
    {L : ι → Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {K : ι → Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {v : Matrix ι ι ℂ}
    (hL : Function.Injective L) (hv : ∀ i k, IsGluedValue p A M (L i) N (K k) (v i k))
    (hdet : v.det ≠ 0) : LinearIndependent ℂ fun i => StateSpace.mk p A M (L i) := by
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  have hinj : ∀ i j, filling M (L i) = filling M (L j) → i = j := fun i j h =>
    hL (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun k => ?_))
  let z : Filling S → ℂ := fun x =>
    if hx : ∃ i, x = filling M (L i) then v hx.choose k else
      if hx : ∃ w, IsGluedValue p A x.2.1 x.2.2 N (K k) w then hx.choose else 0
  have hz : ∀ i, z (filling M (L i)) = v i k := fun i => by
    have hx : ∃ j, filling M (L i) = filling M (L j) := ⟨i, rfl⟩
    exact (dif_pos hx).trans (congrArg (v · k) (hinj _ _ hx.choose_spec).symm)
  have h := (sum_smul_mk_eq_zero_iff p A (fun _ : ι => F) (fun _ => M) L a).1 ha E' N (K k)
    (fun G _ W Λ => z (filling W Λ)) fun G _ W Λ => ?_
  · exact (Finset.sum_congr rfl fun i _ => by rw [hz]).trans h
  · show IsGluedValue p A W Λ N (K k) (z (filling W Λ)) ∨ _ ∧ z (filling W Λ) = 0
    by_cases hx : ∃ i, filling W Λ = filling M (L i)
    · obtain ⟨i, hi⟩ := hx
      left
      show IsGluedValue p A (filling W Λ).2.1 (filling W Λ).2.2 N (K k) (z (filling W Λ))
      rw [hi, hz]
      exact hv i k
    · by_cases hw : ∃ w, IsGluedValue p A W Λ N (K k) w
      · left
        rw [show z (filling W Λ) = hw.choose from (dif_neg hx).trans (dif_pos hw)]
        exact hw.choose_spec
      · exact Or.inr ⟨hw, (dif_neg hx).trans (dif_neg hw)⟩

/-- The union of two framed links, one in each part of a disjoint union, is a framed link. -/
theorem exists_framedLink_sum {E E' F F' : ExtendedSurface} (X : ExtendedBordismB E E')
    (Y : ExtendedBordismB F F') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) Y.toBordismB.carrier) :
    ∃ L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum Y).toBordismB.carrier,
      (L'' : Set (X.sum Y).toBordismB.carrier) = Sum.inl '' (L : Set X.toBordismB.carrier) ∪
        Sum.inr '' (L' : Set Y.toBordismB.carrier) :=
  Skein.FramedLink.exists_coe_eq_image_union_image
    (M' := X.toBordismB.carrier ⊕ Y.toBordismB.carrier) ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl X.toBordismB.orientation Y.toBordismB.orientation)
    ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr X.toBordismB.orientation Y.toBordismB.orientation)
    Set.isCompl_range_inl_range_inr.disjoint L L'

/-- Value. **The rank of the torus**: at every primitive `2p`-th root of unity one solid torus has
`(p - 1) / 2` framed links with linearly independent vectors. -/
theorem exists_linearIndependent_torus (p : ℕ) (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (L : Fin ((p - 1) / 2) → Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      LinearIndependent ℂ fun i => StateSpace.mk p A H (L i) := by
  obtain ⟨H, N, L, K, v, hL, hv, hdet⟩ := WRT.exists_isGluedValue_torus p A hA
  exact ⟨H, L, linearIndependent_mk_of_det hL hv hdet⟩

/-- Value. **The rank of two tori**: for `p ≥ 3` the unions of these framed links in two copies of
the solid torus, `((p - 1) / 2) ^ 2` in number, have linearly independent vectors. -/
theorem exists_linearIndependent_two_tori (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (l : Fin ((p - 1) / 2) → Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (L : Fin ((p - 1) / 2) × Fin ((p - 1) / 2) →
        Skein.FramedLink (𝓡∂ (2 + 1)) (H.sum H).toBordismB.carrier),
      (∀ i, (L i : Set (H.sum H).toBordismB.carrier) =
        Sum.inl '' (l i.1 : Set H.toBordismB.carrier) ∪
          Sum.inr '' (l i.2 : Set H.toBordismB.carrier)) ∧
      LinearIndependent ℂ fun i => StateSpace.mk p A (H.sum H) (L i) := by
  obtain ⟨H, N, l, K, v, hl, hv, hdet⟩ := WRT.exists_isGluedValue_torus p A hA
  exact ⟨H, l, Supplements.exists_linearIndependent_mk_sum (constants_ne_zero hp hA).2 hl hl hv hv
    hdet hdet⟩

end WRT.TQFTSanity
