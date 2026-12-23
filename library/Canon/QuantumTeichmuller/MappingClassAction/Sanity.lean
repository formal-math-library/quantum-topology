/-
Tests for the action of the diffeomorphisms of a surface on its quantum Teichmüller space.
-/
import Canon.QuantumTeichmuller.MappingClassAction
import Canon.QuantumTeichmuller.PolynomialCore
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.EllipticInvolution

/-!
# Tests for `FareySet.IsMappingClassAction`

Throughout `φ` is a symmetry of the Farey set, the lift of a diffeomorphism of the surface,
`T.map φ` is the image of the triangulation `T`, `X i` is the generator
`T.innerFractionGen κ i hi` of an inner edge, and `x.1 T` is the representative of the element
`x` of the quantum Teichmüller space in the fraction algebra of `T`.

* The isomorphisms between the fraction algebras.  The image of a triangulation has the same
  adjacency numbers and the same inner edges (`adjacency_map`, `isInnerEdge_map_iff`), and
  every triangulation is an image (`map_map_inv`); the generators of the image satisfy the
  relations of the generators of the triangulation
  (`innerFractionGen_map_mul_comm`); exactly one isomorphism matches the generators
  (`existsUnique_algEquiv_innerFractionGen`); it commutes with the coordinate changes
  (`apply_coordinateChange`) and carries the Chekhov–Fock algebra onto the Chekhov–Fock
  algebra (`mem_range_iff`).
* The action.  Every symmetry has exactly one action (`existsUnique_isMappingClassAction`); the
  element represented by `X i` in `T` goes to the element represented by `X i` in `T.map φ`
  (`apply_map_eq_innerFractionGen`); the family of isomorphisms from which the action is glued
  is determined by it, commutes with the coordinate changes and preserves the Chekhov–Fock
  algebras (`family_of_isMappingClassAction`); the actions form an action of the group of
  symmetries (`isMappingClassAction_one`, `isMappingClassAction_mul`,
  `isMappingClassAction_symm`).
* The source's form.  The image `T.map φ` is the image of `T` under a homeomorphism of the
  surface, edge by edge, and the action sends the generator of an edge to the generator of its
  image under this homeomorphism (`exists_homeomorph_of_isMappingClassAction`).
* Independence of the lift.  A symmetry that fixes one triangulation acts trivially
  (`isMappingClassAction_iff_eq_refl_of_map_eq`), so do the elements of the fundamental group
  (`isMappingClassAction_toPerm`), and two lifts of one diffeomorphism have the same action
  (`isMappingClassAction_mul_toPerm`).
* Values.  A symmetry of a triangulation, which carries it to a re-indexing of itself, permutes
  its generators in the same way (`apply_of_map_eq_reindex`).
* The polynomial core.  The action carries the Chekhov–Fock algebra of `T`, as a subalgebra of
  the space, onto that of `T.map φ` (`map_polynomialCore`).
* Examples.  On the sphere with three punctures the half-twist exchanges the generators `X 1`
  and `X 2` of the Farey triangulation and fixes `X 0`; its action is not the identity, and its
  square is (`thricePuncturedSphere_isMappingClassAction_shift`).  On the torus with one
  puncture the elliptic involution, which is no element of the fundamental group, acts
  trivially (`puncturedTorus_isMappingClassAction_rotation`).
* What fails.  The identity is not the action of the half-twist
  (`not_isMappingClassAction_shift_refl`), and the action of a symmetry is not the action of
  its inverse: a symmetry of order three of the sphere and its inverse act differently
  (`exists_not_isMappingClassAction_inv`).
-/

namespace FareySet

namespace MappingClassActionSanity

open IdealTriangulation Skein.QuantumTorus

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ} {φ ψ : orderNormalizer G C}
  {Ψ Ψ' : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ}
  {T : IdealTriangulation G p cusp ι} {i h : ι}

/-! ### The isomorphisms between the fraction algebras -/

omit [Fintype ι] [DecidableEq ι] in
/-- The image of a triangulation under a symmetry has the same adjacency numbers. -/
theorem adjacency_map (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (i j : ι) :
    (T.map φ).adjacency i j = T.adjacency i j :=
  adjacency_smul φ T i j

omit [Fintype ι] [DecidableEq ι] in
/-- The image of a triangulation under a symmetry has the same inner edges. -/
theorem isInnerEdge_map_iff (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (i : ι) : (T.map φ).IsInnerEdge i ↔ T.IsInnerEdge i :=
  isInnerEdge_smul_iff φ T i

omit [Fintype ι] [DecidableEq ι] in
/-- Every triangulation is the image of a triangulation under a symmetry, so that the action is
prescribed in the fraction algebra of every triangulation. -/
theorem map_map_inv (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    (T.map φ⁻¹).map φ = T :=
  smul_inv_smul φ T

/-- The generators of the image of a triangulation satisfy the relations of the generators of
the triangulation: `X h * X i = κ ^ (2 * σ h i) • (X i * X h)` with the adjacency numbers `σ`
of `T`. -/
theorem innerFractionGen_map_mul_comm (κ : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) (h i : ι) (hh : (T.map φ).IsInnerEdge h)
    (hi : (T.map φ).IsInnerEdge i) :
    (T.map φ).innerFractionGen κ h hh * (T.map φ).innerFractionGen κ i hi =
      ((κ ^ (2 * T.adjacency h i) : Rˣ) : R) •
        ((T.map φ).innerFractionGen κ i hi * (T.map φ).innerFractionGen κ h hh) := by
  rw [← adjacency_map φ T h i]
  exact innerFractionGen_mul_comm κ (T.map φ) h i hh hi

/-- The isomorphism `φ^q_T` is well defined: exactly one isomorphism from the fraction algebra
of a triangulation to that of its image sends every generator to the generator of the image of
its edge. -/
theorem existsUnique_algEquiv_innerFractionGen (κ : Rˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) :
    ∃! A : T.InnerFractionAlgebra R κ ≃ₐ[R] (T.map φ).InnerFractionAlgebra R κ,
      ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (T.map φ).IsInnerEdge i),
        A (T.innerFractionGen κ i hi) = (T.map φ).innerFractionGen κ i hi' :=
  ⟨innerFractionSymmEquiv κ φ T,
    fun i hi hi' => innerFractionSymmEquiv_innerFractionGen φ T i hi hi',
    fun _ hA => eq_innerFractionSymmEquiv φ T hA⟩

/-- The isomorphisms that match the generators commute with the coordinate changes:
`φ^q_T ∘ Φ_{T T'} = Φ_{φ(T) φ(T')} ∘ φ^q_{T'}`. -/
theorem apply_coordinateChange
    {A : ∀ T : IdealTriangulation G p cusp ι,
      T.InnerFractionAlgebra R κ ≃ₐ[R] (T.map φ).InnerFractionAlgebra R κ}
    (hA : ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
      (hi' : (T.map φ).IsInnerEdge i),
      A T (T.innerFractionGen κ i hi) = (T.map φ).innerFractionGen κ i hi')
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) (T T' : IdealTriangulation G p cusp ι)
    (y : T'.InnerFractionAlgebra R κ) :
    A T (Θ T T' y) = Θ (T.map φ) (T'.map φ) (A T' y) := by
  rw [eq_innerFractionSymmEquiv φ T (hA T), eq_innerFractionSymmEquiv φ T' (hA T')]
  exact (hΘ.smul_apply φ T T' y).symm

/-- An isomorphism that matches the generators carries the Chekhov–Fock algebra of the
triangulation onto the Chekhov–Fock algebra of its image: an element of the fraction algebra is
a Laurent polynomial in the generators exactly when its image is. -/
theorem mem_range_iff
    {A : T.InnerFractionAlgebra R κ ≃ₐ[R] (T.map φ).InnerFractionAlgebra R κ}
    (hA : ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (T.map φ).IsInnerEdge i),
      A (T.innerFractionGen κ i hi) = (T.map φ).innerFractionGen κ i hi')
    (y : T.InnerFractionAlgebra R κ) :
    A y ∈ (toFractionField κ (T.map φ).edgeFormInner).range ↔
      y ∈ (toFractionField (R := R) κ T.edgeFormInner).range := by
  rw [eq_innerFractionSymmEquiv φ T hA]
  exact innerFractionSymmEquiv_mem_range_iff φ T y

/-! ### The action -/

/-- Link.  The action of a symmetry is the automorphism glued from the identifications of the
generators. -/
theorem isMappingClassAction_iff_eq_symmAction :
    IsMappingClassAction κ φ Ψ ↔ Ψ = symmAction κ φ := by
  constructor
  · rintro ⟨A, hA, hΨ⟩
    refine eq_symmAction φ fun x T => ?_
    rw [← eq_innerFractionSymmEquiv φ T (hA T)]
    exact hΨ x T
  · rintro rfl
    exact ⟨fun T => innerFractionSymmEquiv κ φ T,
      fun T i hi hi' => innerFractionSymmEquiv_innerFractionGen φ T i hi hi',
      fun x T => symmAction_apply_smul φ x T⟩

/-- Every symmetry of the Farey set has exactly one action on the quantum Teichmüller space:
the isomorphisms that match the generators commute with the coordinate changes, so that they
are glued to an automorphism of the space. -/
theorem existsUnique_isMappingClassAction (κ : Rˣ) (φ : orderNormalizer G C) :
    ∃! Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ,
      IsMappingClassAction κ φ Ψ :=
  ⟨symmAction κ φ, isMappingClassAction_iff_eq_symmAction.2 rfl,
    fun _ hΨ => isMappingClassAction_iff_eq_symmAction.1 hΨ⟩

/-- Value.  The action sends the element represented by the generator `X i` in the fraction
algebra of `T` to the element represented by the generator `X i` in that of `T.map φ`. -/
theorem apply_map_eq_innerFractionGen (hΨ : IsMappingClassAction κ φ Ψ)
    {x : quantumTeichmullerSpace G p cusp ι κ} (hi : T.IsInnerEdge i)
    (hi' : (T.map φ).IsInnerEdge i) (hx : x.1 T = T.innerFractionGen κ i hi) :
    (Ψ x).1 (T.map φ) = (T.map φ).innerFractionGen κ i hi' := by
  rw [isMappingClassAction_iff_eq_symmAction.1 hΨ]
  exact (symmAction_apply_smul φ x T).trans
    ((congrArg _ hx).trans (innerFractionSymmEquiv_innerFractionGen φ T i hi hi'))

/-- The family of isomorphisms from which the action is glued is determined by the action, and
it has the properties that the source states: whenever the representative of `Ψ x` in `T.map φ`
is the image under `A T` of the representative of `x` in `T`, for all `x` and `T`, the
isomorphisms `A T` match the generators, they commute with the coordinate changes,
`A T ∘ Φ_{T T'} = Φ_{φ(T) φ(T')} ∘ A T'`, and they carry the Chekhov–Fock algebra of `T` onto
that of `T.map φ`. -/
theorem family_of_isMappingClassAction (hΨ : IsMappingClassAction κ φ Ψ)
    {A : ∀ T : IdealTriangulation G p cusp ι,
      T.InnerFractionAlgebra R κ ≃ₐ[R] (T.map φ).InnerFractionAlgebra R κ}
    (hA : ∀ (x : quantumTeichmullerSpace G p cusp ι κ) (T : IdealTriangulation G p cusp ι),
      (Ψ x).1 (T.map φ) = A T (x.1 T))
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) :
    (∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
      (hi' : (T.map φ).IsInnerEdge i),
      A T (T.innerFractionGen κ i hi) = (T.map φ).innerFractionGen κ i hi') ∧
    (∀ (T T' : IdealTriangulation G p cusp ι) (y : T'.InnerFractionAlgebra R κ),
      A T (Θ T T' y) = Θ (T.map φ) (T'.map φ) (A T' y)) ∧
    ∀ (T : IdealTriangulation G p cusp ι) (y : T.InnerFractionAlgebra R κ),
      A T y ∈ (toFractionField κ (T.map φ).edgeFormInner).range ↔
        y ∈ (toFractionField (R := R) κ T.edgeFormInner).range := by
  obtain ⟨A₀, hA₀, hΨ₀⟩ := hΨ
  have hgen : ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
      (hi' : (T.map φ).IsInnerEdge i),
      A T (T.innerFractionGen κ i hi) = (T.map φ).innerFractionGen κ i hi' := by
    intro T i hi hi'
    obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ T
      (T.innerFractionGen (R := R) κ i hi)
    rw [← hx, ← hA x T, hΨ₀ x T, hx]
    exact hA₀ T i hi hi'
  exact ⟨hgen, fun T T' y => apply_coordinateChange hgen hΘ T T' y,
    fun T y => mem_range_iff (hgen T) y⟩

/-- The source's form.  The triangulation `T.map φ` is the image of `T` under a homeomorphism
of the surface: `T` is the lift of an ideal triangulation `T₀` of the surface and `T.map φ` the
lift of an ideal triangulation `T₀'`, through maps of corners and with lifts of the faces under
all corners, and a homeomorphism `Φ` of the surface, covered by a homeomorphism of the
universal cover which carries every cusp `x` to the cusp `φ x`, maps the edge of index `i` of
`T₀` onto the edge of index `i` of `T₀'`.  The action of `φ` sends the element represented by
the generator of an edge of `T₀` to the element represented by the generator of the image of
this edge under `Φ`. -/
theorem exists_homeomorph_of_isMappingClassAction (hΨ : IsMappingClassAction κ φ Ψ)
    (T : IdealTriangulation G p cusp ι) :
    ∃ (n n' : ℕ) (T₀ : Surface.IdealTriangulation X (Fin n) ι)
      (T₀' : Surface.IdealTriangulation X (Fin n') ι) (c : C × C × C → Fin n × Fin 3)
      (c' : C × C × C → Fin n' × Fin 3),
      IsCornerMap G T.label T₀.side c ∧ HasFaceLifts p cusp T.label T₀ c ∧
      IsCornerMap G (T.map φ).label T₀'.side c' ∧ HasFaceLifts p cusp (T.map φ).label T₀' c' ∧
      ∃ (Φ : X ≃ₜ X) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
        (∀ x : C, (Filter.map Φ' (cusp x) ⊓ cusp ((φ : Equiv.Perm C) x)).NeBot) ∧
        (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
        ∀ (x : quantumTeichmullerSpace G p cusp ι κ) (i : ι) (hi : T.IsInnerEdge i)
          (hi' : (T.map φ).IsInnerEdge i), x.1 T = T.innerFractionGen κ i hi →
          (Ψ x).1 (T.map φ) = (T.map φ).innerFractionGen κ i hi' := by
  obtain ⟨n, T₀, c, h1, h2, h3, h4, h5⟩ := T.exists_surface
  obtain ⟨n', T₀', c', k1, k2, k3, k4, k5⟩ := (T.map φ).exists_surface
  obtain ⟨Φ, Φ', a, -, b, e, -⟩ := T.exists_homeomorph_of_orderNormalizer_of_isCornerMap φ
    ⟨h1, h2, h3, h4⟩ h5 ⟨k1, k2, k3, k4⟩ k5
  exact ⟨n, n', T₀, T₀', c, c', ⟨h1, h2, h3, h4⟩, h5, ⟨k1, k2, k3, k4⟩, k5, Φ, Φ', a, b, e,
    fun x i hi hi' hx => apply_map_eq_innerFractionGen hΨ hi hi' hx⟩

/-- The action of the trivial symmetry is the identity. -/
theorem isMappingClassAction_one (κ : Rˣ) :
    IsMappingClassAction κ (1 : orderNormalizer G C)
      (AlgEquiv.refl : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R]
        quantumTeichmullerSpace G p cusp ι κ) :=
  isMappingClassAction_iff_eq_symmAction.2 symmAction_one.symm

/-- The action of a product of two symmetries is the composite of their actions: first that of
the second factor. -/
theorem isMappingClassAction_mul (hφ : IsMappingClassAction κ φ Ψ)
    (hψ : IsMappingClassAction κ ψ Ψ') : IsMappingClassAction κ (φ * ψ) (Ψ'.trans Ψ) := by
  rw [isMappingClassAction_iff_eq_symmAction] at hφ hψ ⊢
  rw [hφ, hψ, symmAction_mul]

/-- The action of the inverse of a symmetry is the inverse of its action. -/
theorem isMappingClassAction_symm (hφ : IsMappingClassAction κ φ Ψ) :
    IsMappingClassAction κ φ⁻¹ Ψ.symm := by
  rw [isMappingClassAction_iff_eq_symmAction] at hφ ⊢
  rw [hφ, symmAction_inv]

/-! ### Independence of the lift -/

/-- A symmetry that fixes one triangulation, with its indexed edges, acts trivially. -/
theorem isMappingClassAction_iff_eq_refl_of_map_eq (hT : T.map φ = T) :
    IsMappingClassAction κ φ Ψ ↔ Ψ = AlgEquiv.refl := by
  rw [isMappingClassAction_iff_eq_symmAction, symmAction_eq_refl_of_smul_eq φ hT]

/-- The elements of the fundamental group, the lifts of the identity of the surface, act
trivially. -/
theorem isMappingClassAction_toPerm (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (g : G)
    (hg : MulAction.toPerm g ∈ orderNormalizer G C) :
    IsMappingClassAction κ (⟨MulAction.toPerm g, hg⟩ : orderNormalizer G C)
      (AlgEquiv.refl : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R]
        quantumTeichmullerSpace G p cusp ι κ) := by
  have := T.isFareyAction
  have h1 : T.map (⟨MulAction.toPerm g, hg⟩ : orderNormalizer G C) = T := smulPerm_smul g T
  exact (isMappingClassAction_iff_eq_refl_of_map_eq h1).2 rfl

/-- Two lifts of one diffeomorphism, which differ by an element of the fundamental group, have
the same action. -/
theorem isMappingClassAction_mul_toPerm (T : IdealTriangulation G p cusp ι) (g : G)
    (hg : MulAction.toPerm g ∈ orderNormalizer G C) (hφ : IsMappingClassAction κ φ Ψ) :
    IsMappingClassAction κ (φ * ⟨MulAction.toPerm g, hg⟩) Ψ ∧
      IsMappingClassAction κ (⟨MulAction.toPerm g, hg⟩ * φ) Ψ :=
  ⟨isMappingClassAction_mul hφ (isMappingClassAction_toPerm κ T g hg),
    isMappingClassAction_mul (isMappingClassAction_toPerm κ T g hg) hφ⟩

/-! ### Values on a symmetry of a triangulation -/

/-- Value.  If the symmetry carries the triangulation `T` to its re-indexing by the permutation
`α`, so that it moves the edge of index `i` to the edge of index `α i`, then its action sends
the element represented by `X i` in the fraction algebra of `T` to the element represented by
`X (α i)` there. -/
theorem apply_of_map_eq_reindex {α : Equiv.Perm ι} (hT : T.map φ = T.reindex α)
    (hΨ : IsMappingClassAction κ φ Ψ) {x : quantumTeichmullerSpace G p cusp ι κ}
    (hi : T.IsInnerEdge i) (hi' : T.IsInnerEdge (α i))
    (hx : x.1 T = T.innerFractionGen κ i hi) :
    (Ψ x).1 T = T.innerFractionGen κ (α i) hi' := by
  rw [isMappingClassAction_iff_eq_symmAction.1 hΨ]
  exact symmAction_apply_of_smul_eq_reindex φ hT hi hi' hx

/-! ### The polynomial core -/

/-- The action carries the image of the Chekhov–Fock algebra of `T` in the quantum Teichmüller
space onto the image of the Chekhov–Fock algebra of `T.map φ`: it restricts to an isomorphism
of the polynomial core. -/
theorem map_polynomialCore (hΨ : IsMappingClassAction κ φ Ψ)
    (T : IdealTriangulation G p cusp ι) :
    (polynomialCore G p cusp ι κ T).map
        (Ψ : quantumTeichmullerSpace G p cusp ι κ →ₐ[R] quantumTeichmullerSpace G p cusp ι κ) =
      polynomialCore G p cusp ι κ (T.map φ) := by
  rw [isMappingClassAction_iff_eq_symmAction.1 hΨ]
  have key : ∀ x : quantumTeichmullerSpace G p cusp ι κ,
      symmAction κ φ x ∈ polynomialCore G p cusp ι κ (T.map φ) ↔
        x ∈ polynomialCore G p cusp ι κ T := by
    intro x
    change (symmAction κ φ x).1 (φ • T) ∈ (toFractionField κ (φ • T).edgeFormInner).range ↔
      x.1 T ∈ (toFractionField κ T.edgeFormInner).range
    rw [symmAction_apply_smul]
    exact innerFractionSymmEquiv_mem_range_iff φ T (x.1 T)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · intro hy
    refine ⟨(symmAction κ φ).symm y, (key _).1 ?_, AlgEquiv.apply_symm_apply (symmAction κ φ) y⟩
    rw [AlgEquiv.apply_symm_apply]
    exact hy

/-! ### Examples: the sphere with three punctures and the torus with one puncture -/

section Punctured

open Modular

open scoped MatrixGroups

/-- On a surface uniformised by a subgroup of the modular group, a punctured surface without
boundary, every edge of a triangulation is an inner edge: between two different cusps there is
a third one. -/
theorem isInnerEdge_of_cusp {Γ : Subgroup SL(2, ℤ)} (T : ModelTriangulation Γ Cusp (Fin 3))
    (i : Fin 3) : T.IsInnerEdge i :=
  fun _ _ hab => exists_sbtw_of_ne (T.isEdge_of_label_eq_some hab).ne

/-- Example.  On the sphere with three punctures the half-twist that exchanges two punctures,
with the translation by `1` of the cusps as a lift, carries the Farey triangulation to itself
with the edges of indices `1` and `2` exchanged.  Its action on the quantum Teichmüller space
exchanges the elements represented by the generators `X 1` and `X 2` of the Farey triangulation
and fixes the one represented by `X 0`; it is not the identity, and its square is. -/
theorem thricePuncturedSphere_isMappingClassAction_shift (κ : Rˣ) :
    ∃ Ψ : quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
        (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ ≃ₐ[R]
        quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
          (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ,
      IsMappingClassAction κ (⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_sanov shift⟩ :
        orderNormalizer sanov Cusp) Ψ ∧
      (∀ (x : quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
          (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ)
          (h0 : thricePuncturedSphere.IsInnerEdge 0) (h1 : thricePuncturedSphere.IsInnerEdge 1)
          (h2 : thricePuncturedSphere.IsInnerEdge 2),
        (x.1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ 0 h0 →
          (Ψ x).1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ 0 h0) ∧
        (x.1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ 1 h1 →
          (Ψ x).1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ 2 h2) ∧
        (x.1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ 2 h2 →
          (Ψ x).1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ 1 h1)) ∧
      Ψ ≠ AlgEquiv.refl ∧ Ψ.trans Ψ = AlgEquiv.refl := by
  have hs := toPerm_mem_orderNormalizer_sanov shift
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_isMappingClassAction (p := modelProj sanov Cusp (Fin 3))
    (cusp := modelCusp sanov Cusp (Fin 3)) (ι := Fin 3) (R := R) κ
    (⟨MulAction.toPerm shift, hs⟩ : orderNormalizer sanov Cusp)
  have hT := shift_smul_thricePuncturedSphere hs
  have values : ∀ (x : quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ) (i j : Fin 3),
      Equiv.swap (1 : Fin 3) 2 i = j → ∀ (hi : thricePuncturedSphere.IsInnerEdge i)
        (hj : thricePuncturedSphere.IsInnerEdge j),
        x.1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ i hi →
          (Ψ x).1 thricePuncturedSphere = thricePuncturedSphere.innerFractionGen κ j hj := by
    rintro x i _ rfl hi hj hx
    exact apply_of_map_eq_reindex hT hΨ hi hj hx
  refine ⟨Ψ, hΨ, fun x h0 h1 h2 => ⟨values x 0 0 (by decide) h0 h0,
    values x 1 2 (by decide) h1 h2, values x 2 1 (by decide) h2 h1⟩, ?_, ?_⟩
  · intro hrefl
    have h1 := isInnerEdge_of_cusp thricePuncturedSphere 1
    have h2 := isInnerEdge_of_cusp thricePuncturedSphere 2
    obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ thricePuncturedSphere
      (thricePuncturedSphere.innerFractionGen (R := R) κ 1 h1)
    have e := values x 1 2 (by decide) h1 h2 hx
    rw [hrefl] at e
    have e' : thricePuncturedSphere.innerFractionGen (R := R) κ 1 h1 =
        thricePuncturedSphere.innerFractionGen κ 2 h2 := hx.symm.trans e
    exact absurd (innerFractionGen_inj κ thricePuncturedSphere h1 h2 e') (by decide)
  · have h2 := smul_eq_reindex_mul hT hT
    have h3 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 = 1 := by decide
    rw [h3, reindex_one] at h2
    exact (isMappingClassAction_iff_eq_refl_of_map_eq h2).1 (isMappingClassAction_mul hΨ hΨ)

/-- Example.  On the torus with one puncture the elliptic involution, with the rotation of order
four `x ↦ -1 / x` of the cusps as a lift, is not the trivial mapping class, yet it carries the
Farey triangulation to itself edge by edge, and it acts trivially on the quantum Teichmüller
space. -/
theorem puncturedTorus_isMappingClassAction_rotation (κ : Rˣ) :
    (¬ ∃ g : torusGroup, ∀ x : Cusp, rotation • x = g • x) ∧
      IsMappingClassAction κ
        (⟨MulAction.toPerm rotation, toPerm_mem_orderNormalizer_of_normal torusGroup rotation⟩ :
          orderNormalizer torusGroup Cusp)
        (AlgEquiv.refl : quantumTeichmullerSpace torusGroup (modelProj torusGroup Cusp (Fin 3))
          (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ ≃ₐ[R]
          quantumTeichmullerSpace torusGroup (modelProj torusGroup Cusp (Fin 3))
            (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ) :=
  ⟨not_exists_torusGroup_smul_eq_rotation,
    (isMappingClassAction_iff_eq_refl_of_map_eq (map_rotation_puncturedTorus _)).2 rfl⟩

/-! ### What fails -/

/-- Non-example.  The identity is not the action of the half-twist of the sphere with three
punctures. -/
theorem not_isMappingClassAction_shift_refl (κ : Rˣ) :
    ¬ IsMappingClassAction κ (⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_sanov shift⟩ :
        orderNormalizer sanov Cusp)
      (AlgEquiv.refl : quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
        (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ ≃ₐ[R]
        quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
          (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ) := by
  intro h
  obtain ⟨Ψ, hΨ, -, hne, -⟩ := thricePuncturedSphere_isMappingClassAction_shift (R := R) κ
  exact hne ((existsUnique_isMappingClassAction κ _).unique hΨ h)

/-- Non-example.  The action of a symmetry is not the action of its inverse: a symmetry of the
sphere with three punctures that moves the three edges of the Farey triangulation cyclically
has an action that is not the action of its inverse. -/
theorem exists_not_isMappingClassAction_inv (κ : Rˣ) :
    ∃ φ : orderNormalizer sanov Cusp,
      ∀ Ψ : quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
          (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ ≃ₐ[R]
          quantumTeichmullerSpace sanov (modelProj sanov Cusp (Fin 3))
            (modelCusp sanov Cusp (Fin 3)) (Fin 3) κ,
        IsMappingClassAction κ φ Ψ → ¬ IsMappingClassAction κ φ⁻¹ Ψ := by
  obtain ⟨φ, hφ⟩ := exists_smul_thricePuncturedSphere_eq_reindex (finRotate 3)
  refine ⟨φ, fun Ψ hΨ hΨ' => ?_⟩
  have h0 := isInnerEdge_of_cusp thricePuncturedSphere 0
  obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ thricePuncturedSphere
    (thricePuncturedSphere.innerFractionGen (R := R) κ 0 h0)
  have e1 := apply_of_map_eq_reindex hφ hΨ h0 (isInnerEdge_of_cusp _ _) hx
  have e2 := apply_of_map_eq_reindex (inv_smul_eq_reindex_inv hφ) hΨ' h0
    (isInnerEdge_of_cusp _ _) hx
  exact absurd (innerFractionGen_inj κ thricePuncturedSphere _ _ (e1.symm.trans e2)) (by decide)

end Punctured

end MappingClassActionSanity

end FareySet
