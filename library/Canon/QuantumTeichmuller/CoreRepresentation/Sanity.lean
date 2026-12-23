/-
Tests of the representations of the polynomial core.
-/
import Canon.QuantumTeichmuller.CoreRepresentation
import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.SquareSymmetry
import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.QuantumTeichmuller.RankOneFamily
import Canon.Lemmas.QuantumTeichmuller.SquareCore
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Prod
import Canon.Lemmas.QuantumTeichmuller.TorusCore

/-!
# Tests of the representations of the polynomial core

On the torus with one puncture at `q = 1` a cusp map gives representations on a line, and its
parameters along the Farey triangulation are the values of the generators.  On the square the
diagonal exchange inverts the value of the diagonal, so that the values of two triangulations
cannot both be `2`; across an exchange the other generators get the factors of the coordinate
change.  The quarter turn of the square, which exchanges the two diagonals, has no intertwiner
when the value is `2`.  A symmetry that acts on the cusp map by one Möbius transformation has
one.  The composite of the intertwiners of two symmetries,
in the order of the symmetries, intertwines the composite.  A representation and its double on a
plane are not isomorphic, the double is not irreducible, and no representation on the zero space
is irreducible.  On the square at every `κ` the exchange of two lines intertwines `diag (u, u⁻¹)`
with its quarter turn while the identity does not, and a shear gives an indecomposable
representation that is not irreducible.
-/

noncomputable section

namespace FareySet

namespace CoreRepresentationSanity

open CentralFractionEval Hyperbolic Skein.QuantumTorus IdealTriangulation CoreRepresentation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ} {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- Property: re-indexing re-indexes the values, as the coordinate change of a re-indexing
sends the generator of an edge to the generator of the same edge. -/
theorem hom_reindex (ρ : CoreRepresentation G p cusp ι κ V) (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) (i : ι) (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i) :
    ρ.hom (T.reindex α) (InnerChekhovFock.gen κ (T.reindex α) i hi') =
      ρ.hom T (InnerChekhovFock.gen κ T (α i) hi) := by
  obtain ⟨Θ, hΘ, h⟩ := ρ.compatible
  obtain ⟨P, Q, hQ0, hQ, hPQ, hval⟩ := h T (T.reindex α) i hi'
  have hQ0' : toFractionField κ T.edgeFormInner Q ≠ 0 := fun e =>
    hQ0 (toFractionField_injective (e.trans (map_zero _).symm))
  have hj : toFractionField κ T.edgeFormInner (InnerChekhovFock.gen κ T (α i) hi * Q) =
      toFractionField κ T.edgeFormInner P := by
    rw [map_mul]
    exact (eq_mul_inv_iff_mul_eq₀ hQ0').1 ((hΘ.2.2.1 T α i hi hi').symm.trans hPQ)
  rw [hval, ← toFractionField_injective hj, map_mul, mul_assoc, Ring.mul_inverse_cancel _ hQ,
    mul_one]

/-- Property: a diagonal exchange inverts the value of the exchanged edge. -/
theorem hom_flip (ρ : CoreRepresentation G p cusp ι κ V) {T T' : IdealTriangulation G p cusp ι}
    {i : ι} (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) :
    ρ.hom T (InnerChekhovFock.gen κ T i hi) * ρ.hom T' (InnerChekhovFock.gen κ T' i hi') = 1 := by
  obtain ⟨Θ, hΘ, h⟩ := ρ.compatible
  obtain ⟨P, Q, hQ0, hQ, hPQ, hval⟩ := h T T' i hi'
  have hQ0' : toFractionField κ T.edgeFormInner Q ≠ 0 := fun e =>
    hQ0 (toFractionField_injective (e.trans (map_zero _).symm))
  have hg0 : T.innerFractionGen κ i hi ≠ 0 := toFractionField_ne_zero (e_ne_zero _)
  have hj : toFractionField κ T.edgeFormInner (InnerChekhovFock.gen κ T i hi * P) =
      toFractionField κ T.edgeFormInner Q := by
    rw [map_mul]
    change T.innerFractionGen κ i hi * _ = _
    have h1 := (eq_mul_inv_iff_mul_eq₀ hQ0').1 (((hΘ.2.2.2 T T' i hi hi' hf).1).symm.trans hPQ)
    exact (inv_mul_eq_iff_eq_mul₀ hg0).1 h1 |>.symm
  rw [hval, ← mul_assoc, ← map_mul, toFractionField_injective hj, Ring.mul_inverse_cancel _ hQ]

/-- The embedding of the algebra of a triangulation in its fraction algebra. -/
noncomputable abbrev toFraction (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock R κ →ₐ[R] T.InnerFractionAlgebra R κ :=
  toFractionField κ T.edgeFormInner

/-- If the coordinate change carries a generator to an element `x` with `B x = A` for elements `B`
and `A` of the algebra, then `hom B` times the image of the generator is `hom A`. -/
theorem hom_mul_hom_gen (ρ : CoreRepresentation G p cusp ι κ V)
    {T T' : IdealTriangulation G p cusp ι} {i : ι} (hi : T'.IsInnerEdge i)
    {A B : T.InnerChekhovFock R κ}
    (h : ∀ Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      IsCoordinateChange κ Θ →
        toFraction T B * Θ T T' (T'.innerFractionGen κ i hi) = toFraction T A) :
    ρ.hom T B * ρ.hom T' (InnerChekhovFock.gen κ T' i hi) = ρ.hom T A := by
  obtain ⟨Θ, hΘ, hc⟩ := ρ.compatible
  obtain ⟨P, Q, hQ, hu, hP, hv⟩ := hc T T' i hi
  have hQ0 : toFraction T Q ≠ 0 := toFractionField_ne_zero hQ
  have h1 : toFraction T (B * P) = toFraction T (A * Q) := by
    have h2 : toFraction T B * (toFraction T P * (toFraction T Q)⁻¹) = toFraction T A :=
      (congrArg (toFraction T B * ·) hP).symm.trans (h Θ hΘ)
    rw [map_mul, map_mul, ← h2, mul_assoc, mul_assoc, inv_mul_cancel₀ hQ0, mul_one]
  rw [hv, ← mul_assoc, ← map_mul, toFractionField_injective h1, map_mul, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]

/-- Property: across an exchange of `i`, an edge `h` with `σ h i = s > 0` gets the factors
`1 + κ X i`, …, `1 + κ ^ (2 s - 1) X i` on the left. -/
theorem hom_flip_of_adjacency_pos (ρ : CoreRepresentation G p cusp ι κ V)
    {T T' : IdealTriangulation G p cusp ι} {i h : ι} (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h) (hne : h ≠ i)
    {s : ℕ} (hs : T.adjacency h i = s) (hs0 : 0 < s) :
    ρ.hom T' (InnerChekhovFock.gen κ T' h hh') =
      ((List.range s).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) •
        ρ.hom T (InnerChekhovFock.gen κ T i hi)).prod * ρ.hom T (InnerChekhovFock.gen κ T h hh) := by
  refine ((one_mul _).symm.trans (congrArg (· * _) (map_one (ρ.hom T)).symm)).trans
    ((hom_mul_hom_gen ρ hh' (A := ((List.range s).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) •
      InnerChekhovFock.gen κ T i hi).prod * InnerChekhovFock.gen κ T h hh) fun Θ hΘ => ?_).trans ?_)
  · rw [((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).1 (by omega), hs, Int.toNat_natCast, map_one]
    rw [one_mul, map_mul, map_list_prod, List.map_map]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]
    rw [map_add, map_one, map_smul]
    rfl
  · rw [map_mul, map_list_prod, List.map_map]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]
    rw [map_add, map_one, map_smul]

/-- Property: the compatibility refers to the one family of coordinate changes, whichever such
family is given. -/
theorem compatible_choose_eq (ρ : CoreRepresentation G p cusp ι κ V)
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) : ρ.compatible.choose = Θ :=
  ρ.compatible.choose_spec.1.unique hΘ

/-- Property: being isomorphic is reflexive and symmetric. -/
theorem isIsomorphic_refl_symm (ρ : CoreRepresentation G p cusp ι κ V)
    (τ : CoreRepresentation G p cusp ι κ W) :
    ρ.IsIsomorphic ρ ∧ (ρ.IsIsomorphic τ → τ.IsIsomorphic ρ) := by
  refine ⟨⟨LinearEquiv.refl R V, fun T X => LinearMap.ext fun v => rfl⟩, ?_⟩
  rintro ⟨B, hB⟩
  refine ⟨B.symm, fun T X => ?_⟩
  rw [hB]
  exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]

/-- Property: isomorphic representations act by the same scalars. -/
theorem eq_of_isIsomorphic {ρ : CoreRepresentation G p cusp ι κ V}
    {τ : CoreRepresentation G p cusp ι κ W} (h : ρ.IsIsomorphic τ)
    (T : IdealTriangulation G p cusp ι) (X : T.InnerChekhovFock R κ) (a : R)
    (hX : ρ.hom T X = a • 1) : τ.hom T X = a • 1 := by
  obtain ⟨B, hB⟩ := h
  rw [hB, hX, map_smul]
  exact congrArg (a • ·) (LinearMap.ext fun v => by simp [LinearEquiv.conj_apply])

/-- Property: if `L` intertwines for `Φ` and `M` for `Ψ`, then `L` after `M` intertwines for `Φ`
after `Ψ`. -/
theorem isIntertwiner_mul (ρ : CoreRepresentation G p cusp ι κ V) {Φ Ψ : orderNormalizer G C}
    {L M : V ≃ₗ[R] V} (hL : ρ.IsIntertwiner Φ L) (hM : ρ.IsIntertwiner Ψ M)
    (hin : ∀ (T : IdealTriangulation G p cusp ι) i, T.IsInnerEdge i) :
    ρ.IsIntertwiner (Φ * Ψ) (M.trans L) := by
  intro T
  obtain ⟨A, hA, hA'⟩ := hM T
  obtain ⟨B, hB, hB'⟩ := hL (T.map Ψ)
  have hmap : T.map (Φ * Ψ) = (T.map Ψ).map Φ := mul_smul Φ Ψ T
  rw [hmap]
  refine ⟨B.comp A, fun i hi hi' => ?_, fun X => ?_⟩
  · rw [AlgHom.comp_apply, hA i hi (hin _ i), hB i _ hi']
  · rw [AlgHom.comp_apply, hB', hA']
    exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]

/-- Property: the identity intertwines for the identity, and so does every non-zero multiple. -/
theorem isIntertwiner_one (ρ : CoreRepresentation G p cusp ι κ V) (c : Rˣ) :
    ρ.IsIntertwiner 1 (DistribMulAction.toLinearEquiv R V c) := by
  intro T
  rw [show T.map 1 = T from one_smul (orderNormalizer G C) T]
  exact ⟨AlgHom.id R _, fun i hi hi' => rfl, fun X => LinearMap.ext fun v => by
    simp [LinearEquiv.conj_apply, Units.smul_def, smul_smul]⟩

/-- Property: it is enough to intertwine the generators. -/
theorem isIntertwiner_iff_gen (ρ : CoreRepresentation G p cusp ι κ V) (Φ : orderNormalizer G C)
    (L : V ≃ₗ[R] V) :
    ρ.IsIntertwiner Φ L ↔ ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
      (hi' : (T.map Φ).IsInnerEdge i),
      ρ.hom (T.map Φ) (InnerChekhovFock.gen κ (T.map Φ) i hi') =
        L.conj (ρ.hom T (InnerChekhovFock.gen κ T i hi)) := by
  constructor
  · intro h T i hi hi'
    obtain ⟨A, hA, hL⟩ := h T
    rw [← hA i hi hi']
    exact hL _
  · intro h T
    let A : T.InnerChekhovFock R κ →ₐ[R] (T.map Φ).InnerChekhovFock R κ :=
      (FractionField.mapEquiv (innerSymmMap Φ T) (edgeFormInner_innerSymmMap Φ T)).toAlgHom
    have hA : ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (T.map Φ).IsInnerEdge i),
        A (InnerChekhovFock.gen κ T i hi) = InnerChekhovFock.gen κ (T.map Φ) i hi' := by
      intro i hi hi'
      change FractionField.mapEquiv (innerSymmMap Φ T) (edgeFormInner_innerSymmMap Φ T)
        (InnerChekhovFock.gen κ T i hi) = InnerChekhovFock.gen κ (Φ • T) i hi'
      unfold InnerChekhovFock.gen
      rw [FractionField.mapEquiv_e, innerSymmMap_single]
    refine ⟨A, hA, fun X => ?_⟩
    have : Finite {i : ι // T.IsInnerEdge i} := inferInstance
    have h2 : (ρ.hom (T.map Φ)).comp A =
        ((L.conjAlgEquiv R).toAlgHom).comp (ρ.hom T) :=
      algHom_ext_single κ T.edgeFormInner fun j => by
        have hj' : (T.map Φ).IsInnerEdge j.1 := (isInnerEdge_smul_iff Φ T j.1).2 j.2
        change ρ.hom (T.map Φ) (A (InnerChekhovFock.gen κ T j.1 j.2)) =
          L.conj (ρ.hom T (InnerChekhovFock.gen κ T j.1 j.2))
        rw [hA _ _ hj', h T j.1 j.2 hj']
    exact AlgHom.congr_fun h2 X

/-- Property: when `τ` is the composition of `ρ` with the action of `Φ`, the family whose member
at `T` sends each generator to the value of `ρ` at the generator of the image edge, intertwining
means that `L` carries every member of `ρ` to that of `τ`; in particular the two are isomorphic. -/
theorem isIntertwiner_iff_pullback (ρ τ : CoreRepresentation G p cusp ι κ V)
    (Φ : orderNormalizer G C) (L : V ≃ₗ[R] V)
    (hτ : ∀ (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i)
      (hi' : (T.map Φ).IsInnerEdge i), τ.hom T (InnerChekhovFock.gen κ T i hi) =
        ρ.hom (T.map Φ) (InnerChekhovFock.gen κ (T.map Φ) i hi')) :
    (ρ.IsIntertwiner Φ L ↔ ∀ (T : IdealTriangulation G p cusp ι) (X : T.InnerChekhovFock R κ),
      τ.hom T X = L.conj (ρ.hom T X)) ∧ (ρ.IsIntertwiner Φ L → ρ.IsIsomorphic τ) := by
  have key : ρ.IsIntertwiner Φ L ↔ ∀ (T : IdealTriangulation G p cusp ι)
      (X : T.InnerChekhovFock R κ), τ.hom T X = L.conj (ρ.hom T X) := by
    rw [isIntertwiner_iff_gen]
    constructor
    · intro h T
      have : Finite {i : ι // T.IsInnerEdge i} := inferInstance
      have h2 : τ.hom T = ((L.conjAlgEquiv R).toAlgHom).comp (ρ.hom T) :=
        algHom_ext_single κ T.edgeFormInner fun j => by
          have hj' : (T.map Φ).IsInnerEdge j.1 := (isInnerEdge_smul_iff Φ T j.1).2 j.2
          exact (hτ T j.1 j.2 hj').trans (h T j.1 j.2 hj')
      exact AlgHom.congr_fun h2
    · intro h T i hi hi'
      rw [← hτ T i hi hi', h]
  exact ⟨key, fun h => ⟨L, key.1 h⟩⟩

/-- Property: two intertwiners of an irreducible finite-dimensional representation for one
symmetry differ by a scalar. -/
theorem isIntertwiner_unique {K : Type*} [Field K] [IsAlgClosed K] {κ : Kˣ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : CoreRepresentation G p cusp ι κ V} (hρ : ρ.IsIrreducible) {Φ : orderNormalizer G C}
    {L M : V ≃ₗ[K] V} (hL : ρ.IsIntertwiner Φ L) (hM : ρ.IsIntertwiner Φ M) :
    ∃ c : K, c ≠ 0 ∧ (L : V →ₗ[K] V) = c • (M : V →ₗ[K] V) := by
  have : Nontrivial V := hρ.1
  set f : Module.End K V := (M.symm : V →ₗ[K] V) ∘ₗ (L : V →ₗ[K] V) with hf
  have hcomm : ∀ (T : IdealTriangulation G p cusp ι) (X : T.InnerChekhovFock K κ) (v : V),
      f (ρ.hom T X v) = ρ.hom T X (f v) := by
    intro T X v
    obtain ⟨A, hA, hA'⟩ := hL T
    obtain ⟨B, hB, hB'⟩ := hM T
    have : Finite {i : ι // T.IsInnerEdge i} := inferInstance
    have hAB : A = B := algHom_ext_single κ T.edgeFormInner fun j => by
      have hj' : (T.map Φ).IsInnerEdge j.1 := (isInnerEdge_smul_iff Φ T j.1).2 j.2
      exact (hA j.1 j.2 hj').trans (hB j.1 j.2 hj').symm
    have h2 := LinearMap.congr_fun ((hA' X).symm.trans (hAB ▸ hB' X)) (L v)
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_apply_apply] at h2
    simp [hf, h2]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  rcases hρ.2 (f.eigenspace c) (fun T X w hw => by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      rw [hcomm, hw, map_smul]) with h | h
  · exact absurd (h ▸ hv.1 : v ∈ (⊥ : Submodule K V)) hv.2
  have hall : ∀ w, f w = c • w := fun w =>
    Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)
  refine ⟨c, fun hc0 => hv.2 ?_, LinearMap.ext fun w => ?_⟩
  · have h0 := hall v
    rw [hc0, zero_smul] at h0
    simpa [hf] using h0
  · have h1 := congrArg M (hall w)
    simpa [hf] using h1

/-- Property: an isomorphism carries every intertwiner to an intertwiner: one automorphism `B`
serves for all triangulations, elements, symmetries and intertwiners at once. -/
theorem exists_conj_isIntertwiner {ρ : CoreRepresentation G p cusp ι κ V}
    {τ : CoreRepresentation G p cusp ι κ W} (h : ρ.IsIsomorphic τ) :
    ∃ B : V ≃ₗ[R] W, ∀ (Φ : orderNormalizer G C) (L : V ≃ₗ[R] V), ρ.IsIntertwiner Φ L →
      τ.IsIntertwiner Φ ((B.symm.trans L).trans B) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun Φ L hL T => ?_⟩
  obtain ⟨A, hA, hA'⟩ := hL T
  refine ⟨A, hA, fun X => ?_⟩
  rw [hB, hB, hA']
  exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]

/-- Property: a representation isomorphic to an irreducible one is irreducible. -/
theorem isIrreducible_of_isIsomorphic {ρ : CoreRepresentation G p cusp ι κ V}
    {τ : CoreRepresentation G p cusp ι κ W} (h : ρ.IsIsomorphic τ) (hρ : ρ.IsIrreducible) :
    τ.IsIrreducible := by
  obtain ⟨B, hB⟩ := h
  have : Nontrivial V := hρ.1
  refine ⟨B.symm.toEquiv.nontrivial, fun U hU => ?_⟩
  rcases hρ.2 (U.comap (B : V →ₗ[R] W)) (fun T X v hv => by
      have h1 := hU T X (B v) hv
      rw [hB] at h1
      simpa [LinearEquiv.conj_apply] using h1) with h | h
  · refine Or.inl ((Submodule.eq_bot_iff U).2 fun w hw => ?_)
    have h2 : B.symm w ∈ U.comap (B : V →ₗ[R] W) := by simpa using hw
    rw [h, Submodule.mem_bot] at h2
    simpa using congrArg B h2
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    have h2 : B.symm w ∈ U.comap (B : V →ₗ[R] W) := h ▸ Submodule.mem_top
    simpa using h2

/-- Property: an algebra map of the endomorphisms of `V` to those of `W` carries the
representations on `V` to representations on `W`. -/
theorem exists_hom_comp (ρ : CoreRepresentation G p cusp ι κ V)
    (f : Module.End R V →ₐ[R] Module.End R W) :
    ∃ τ : CoreRepresentation G p cusp ι κ W, ∀ T, τ.hom T = f.comp (ρ.hom T) := by
  obtain ⟨Θ, hΘ, h⟩ := ρ.compatible
  refine ⟨⟨fun T => f.comp (ρ.hom T), Θ, hΘ, fun T T' i hi => ?_⟩, fun T => rfl⟩
  obtain ⟨P, Q, hQ0, hQ, hPQ, hval⟩ := h T T' i hi
  refine ⟨P, Q, hQ0, hQ.map f, hPQ, ?_⟩
  obtain ⟨u, hu⟩ := hQ
  simp only [AlgHom.comp_apply, hval, map_mul, ← hu, Ring.inverse_unit]
  exact congrArg _ ((Ring.inverse_unit (Units.map f.toMonoidHom u)).symm)

section Line

/-- A cusp map equivariant for a homomorphism gives a representation on a line at `q = 1`; when
a symmetry `Φ` acts on the cusp map by one element of `PSL(2, ℂ)`, the identity intertwines for
`Φ`. -/
theorem exists_of_cuspMap {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G]
    [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T₀ : IdealTriangulation G p cusp ι) {z : C → OnePoint ℂ}
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) (hinj : Function.Injective z) :
    ∃ ρ : CoreRepresentation G p cusp ι (1 : ℂˣ) ℂ, ρ.IsIrreducible ∧
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι) (hh : T.IsInnerEdge h) (v₁ v₂ v₃ v₄ : C),
        T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
          ρ.hom T (InnerChekhovFock.gen 1 T h hh) =
            shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃) • 1) ∧
      ∀ (Φ : orderNormalizer G C) (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        (∀ c, z ((Φ : Equiv.Perm C) c) = pslBoundary M (z c)) →
          ρ.IsIntertwiner Φ (LinearEquiv.refl ℂ ℂ) := by
  classical
  obtain ⟨X, Θ, hom, hΘ, hX, -, hρ, hc⟩ := exists_rankOne_family T₀ hz hinj
  refine ⟨⟨hom, Θ, hΘ, hc⟩, ⟨inferInstance, fun U _ => eq_bot_or_eq_top U⟩,
    fun T h hh v₁ v₂ v₃ v₄ hq hl => ?_, fun Φ M hM T => ?_⟩
  · change hom T _ = _
    rw [hρ, hX T h v₁ v₂ v₃ v₄ hq hl]
  obtain ⟨A, hA⟩ := IdealTriangulation.exists_algHom_map Φ T
  have hXX : ∀ h, T.IsInnerEdge h → X (T.map Φ) h = X T h := by
    intro h hh
    obtain ⟨s, hs⟩ := T.exists_label_eq h
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hq⟩ := hh.exists_isLiftedSquare hs
      have hq' : (T.map Φ).IsLiftedSquare ((Φ : Equiv.Perm C) v₁) ((Φ : Equiv.Perm C) v₂)
          ((Φ : Equiv.Perm C) v₃) ((Φ : Equiv.Perm C) v₄) := by
        obtain ⟨q1, q2, e12, e23, e34, e41, e24⟩ := hq
        exact ⟨(orderNormalizer.sbtw_apply_iff Φ).2 q1,
          (orderNormalizer.sbtw_apply_iff Φ).2 q2, (isEdge_smul_mk_apply_iff Φ T _ _).2 e12,
          (isEdge_smul_mk_apply_iff Φ T _ _).2 e23, (isEdge_smul_mk_apply_iff Φ T _ _).2 e34,
          (isEdge_smul_mk_apply_iff Φ T _ _).2 e41, (isEdge_smul_mk_apply_iff Φ T _ _).2 e24⟩
      rw [hX (T.map Φ) h _ _ _ _ hq' ((smul_label_mk_apply Φ T v₂ v₄).trans hs), hM, hM, hM, hM,
        shearBendRatio_pslBoundary, hX T h _ _ _ _ hq hs]
  have hcomp : (hom (T.map Φ)).comp A = hom T := algHom_ext_single _ _ fun i => by
    have hi' : (T.map Φ).IsInnerEdge i.1 := (isInnerEdge_smul_iff Φ T i.1).2 i.2
    change hom (T.map Φ) (A (InnerChekhovFock.gen 1 T i.1 i.2)) =
      hom T (InnerChekhovFock.gen 1 T i.1 i.2)
    rw [hA _ _ hi', hρ, hρ, hXX _ i.2]
  refine ⟨A, hA, fun X => ?_⟩
  change hom (T.map Φ) (A X) = _
  rw [← AlgHom.comp_apply, hcomp]
  rfl

end Line

section Modular

open FareySet.Modular

/-- Example: on the torus with one puncture there is an irreducible representation of the
polynomial core on a line at `q = 1`. -/
theorem exists_isIrreducible_puncturedTorus :
    ∃ ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) (1 : ℂˣ) ℂ, ρ.IsIrreducible := by
  obtain ⟨z, r, hinj, hz, -⟩ := exists_cuspMap torusGroup
  obtain ⟨ρ, hρ, -⟩ := exists_of_cuspMap puncturedTorus hz hinj
  exact ⟨ρ, hρ⟩

/-- Example: on the torus with one puncture, at a primitive cube root of unity, there is an
irreducible representation of the polynomial core on a space of dimension `3` in which two
generators do not commute and, along every triangulation, every generator is invertible with a
scalar cube. -/
theorem exists_isIrreducible_cubeRoot : ∃ (ω : ℂˣ) (_ : IsPrimitiveRoot (ω : ℂ) 3)
    (ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) ω (Fin 3 → ℂ)),
    ρ.IsIrreducible ∧ Module.finrank ℂ (Fin 3 → ℂ) = 3 ∧
      (∀ T i hi, ∃ x : ℂ, x ≠ 0 ∧ ρ.hom T (InnerChekhovFock.gen ω T i hi) ^ 3 = x • 1) ∧
      ∀ h0 h1, ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 0 h0) *
          ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 1 h1) ≠
        ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 1 h1) *
          ρ.hom puncturedTorus (InnerChekhovFock.gen ω puncturedTorus 0 h0) := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  let ω : ℂˣ := Units.mk0 _ (h.ne_zero (by norm_num))
  obtain ⟨ρ, z, r, -, hinj, -, hirr, hX, -, hne⟩ :=
    FareySet.Modular.exists_torusCore (ω := ω) h
  refine ⟨ω, h, ρ, hirr, Module.finrank_fin_fun ℂ, fun T i hi => ?_, hne⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := hi.exists_isLiftedSquare hs
    refine ⟨_, ?_, hX T i hi _ _ _ _ hq hs⟩
    obtain ⟨-, -, e12, e23, e34, e41, -⟩ := hq
    exact crossRatio_ne_zero (hinj.ne (IsEdge.ne e41).symm) (hinj.ne (IsEdge.ne e12))
      (hinj.ne (IsEdge.ne e34)) (hinj.ne (IsEdge.ne e23).symm)

end Modular

section Square

open FareySet.Polygon

attribute [local instance] sbtwDecidable

/-- The trivial homomorphism makes every cusp map of the square equivariant. -/
theorem square_equivariant (z : Fin 4 → OnePoint ℂ) (g : (⊥ : Subgroup (Equiv.Perm (Fin 4))))
    (c : Fin 4) : z (g • c) = pslBoundary
      ((1 : (⊥ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) g)
      (z c) := by
  rw [bot_smul_eq, MonoidHom.one_apply, map_one, Equiv.Perm.one_apply]

/-- The diagonal is an inner edge. -/
theorem square_isInnerEdge (d : Bool) : (square d).IsInnerEdge 4 := by
  simp only [IsInnerEdge, square_label]
  revert d
  decide

/-- The cusps `3`, `0`, `1`, `2` span the square with diagonal from `0` to `2`. -/
theorem square_isLiftedSquare : (square true).IsLiftedSquare 3 0 1 2 := by
  simp only [IsLiftedSquare, IsEdge, square_label]
  decide

/-- The cusps `0`, `1`, `2`, `3` span the square with diagonal from `1` to `3`. -/
theorem square_false_isLiftedSquare : (square false).IsLiftedSquare 0 1 2 3 := by
  simp only [IsLiftedSquare, IsEdge, square_label]
  decide

/-- Value: an injective cusp map gives the diagonal from `0` to `2` the cross-ratio of the images
of the four vertices, and the other diagonal the inverse. -/
theorem exists_squareRep (z : Fin 4 → OnePoint ℂ) (hz : Function.Injective z) :
    ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
    ρ.IsIrreducible ∧
      ρ.hom (square true) (InnerChekhovFock.gen 1 (square true) 4 (square_isInnerEdge true)) =
        shearBendRatio (z 0) (z 2) (z 3) (z 1) • 1 ∧
      ρ.hom (square false) (InnerChekhovFock.gen 1 (square false) 4 (square_isInnerEdge false)) =
        (shearBendRatio (z 0) (z 2) (z 3) (z 1))⁻¹ • 1 := by
  obtain ⟨ρ, hρ, hX, -⟩ := exists_of_cuspMap (square true) (square_equivariant z) hz
  have h0 := hX (square true) 4 (square_isInnerEdge true) 3 0 1 2 square_isLiftedSquare
    (by rw [square_label]; decide)
  have h1 := hX (square false) 4 (square_isInnerEdge false) 0 1 2 3 square_false_isLiftedSquare
    (by rw [square_label]; decide)
  exact ⟨ρ, hρ, h0, by rw [h1, shearBendRatio_exchange_diagonal]⟩

/-- Non-example: no representation of the polynomial core gives both diagonals of the square the
value `2`. -/
theorem no_squareRep_two : ¬ ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ, ∀ d,
    ρ.hom (square d) (InnerChekhovFock.gen 1 (square d) 4 (square_isInnerEdge d)) =
      (2 : ℂ) • 1 := by
  rintro ⟨ρ, h⟩
  have h1 := hom_flip ρ square_isFlip (square_isInnerEdge true) (square_isInnerEdge false)
  rw [h true, h false] at h1
  have h2 := congrArg (fun f : Module.End ℂ ℂ => f 1) h1
  norm_num at h2

/-- The points `∞, 0, 1, 3`, with cross-ratio `2`. -/
theorem exists_doubleMap : ∃ z : Fin 4 → OnePoint ℂ, Function.Injective z ∧
    shearBendRatio (z 0) (z 2) (z 3) (z 1) = 2 := by
  refine ⟨![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
    ((3 : ℂ) : OnePoint ℂ)], fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> norm_num
  · change shearBendRatio OnePoint.infty ((1 : ℂ) : OnePoint ℂ) ((3 : ℂ) : OnePoint ℂ)
      ((0 : ℂ) : OnePoint ℂ) = 2
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]

/-- Non-example: two representations of the square on lines with different values are not
isomorphic. -/
theorem exists_not_isIsomorphic : ∃ ρ τ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
    ρ.IsIrreducible ∧ τ.IsIrreducible ∧
    ¬ ρ.IsIsomorphic τ := by
  obtain ⟨z, hz, hx⟩ := exists_doubleMap
  obtain ⟨ρ, hρ, hρt, -⟩ := exists_squareRep z hz
  obtain ⟨τ, hτ, hτt, -⟩ := exists_squareRep (fun k => z (k + 1))
    (hz.comp (add_left_injective 1))
  refine ⟨ρ, τ, hρ, hτ, fun h => ?_⟩
  have h1 := eq_of_isIsomorphic h _ _ _ hρt
  rw [hτt] at h1
  have h2 := congrArg (fun f : Module.End ℂ ℂ => f 1) h1
  have hy : shearBendRatio (z (0 + 1)) (z (2 + 1)) (z (3 + 1)) (z (1 + 1)) =
      (shearBendRatio (z 0) (z 2) (z 3) (z 1))⁻¹ := by
    rw [← shearBendRatio_exchange_diagonal]
    congr 1
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one, hy, hx] at h2
  norm_num at h2

/-- The quarter turn of the square. -/
theorem quarterTurn_mem :
    finRotate 4 ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) :=
  ⟨btw_finRotate_iff, fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩,
    fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩⟩

/-- Non-example: when the value of the diagonal is `2`, no automorphism intertwines for the
quarter turn. -/
theorem exists_no_intertwiner : ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
    ∀ L : ℂ ≃ₗ[ℂ] ℂ,
    ¬ ρ.IsIntertwiner ⟨finRotate 4, quarterTurn_mem⟩ L := by
  obtain ⟨z, hz, hx⟩ := exists_doubleMap
  obtain ⟨ρ, -, hX, -⟩ := exists_of_cuspMap (square true) (square_equivariant z) hz
  refine ⟨ρ, fun L hL => ?_⟩
  obtain ⟨A, hA, hA'⟩ := hL (square true)
  have hlab : ∀ a b : Fin 4,
      ((square true).map ⟨finRotate 4, quarterTurn_mem⟩).label s(a + 1, b + 1) =
        (square true).label s(a, b) := fun a b => by
    rw [← finRotate_apply, ← finRotate_apply]
    exact smul_label_mk_apply ⟨finRotate 4, quarterTurn_mem⟩ (square true) a b
  have hl : ((square true).map ⟨finRotate 4, quarterTurn_mem⟩).label s((1 : Fin 4), 3) = some 4 :=
    (hlab 0 2).trans (by rw [square_label]; decide)
  have hq : ((square true).map ⟨finRotate 4, quarterTurn_mem⟩).IsLiftedSquare 0 1 2 3 := by
    obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := square_isLiftedSquare
    simp only [IsEdge, ← hlab] at e12 e23 e34 e41 e24
    exact ⟨by decide, by decide, e12, e23, e34, e41, e24⟩
  have hi' : ((square true).map ⟨finRotate 4, quarterTurn_mem⟩).IsInnerEdge 4 :=
    (isInnerEdge_smul_iff ⟨finRotate 4, quarterTurn_mem⟩ (square true) 4).2
      (square_isInnerEdge true)
  have h1 := hX _ 4 hi' 0 1 2 3 hq hl
  have h0 := hX (square true) 4 (square_isInnerEdge true) 3 0 1 2 square_isLiftedSquare
    (by rw [square_label]; decide)
  have h2 := hA' (InnerChekhovFock.gen 1 (square true) 4 (square_isInnerEdge true))
  rw [hA _ _ hi', h1, h0, map_smul, shearBendRatio_exchange_diagonal, hx] at h2
  have h3 := congrArg (fun f : Module.End ℂ ℂ => f 1) h2
  simp [LinearEquiv.conj_apply] at h3
  norm_num at h3

/-- Non-example: no representation on the zero space is irreducible, though one exists. -/
theorem exists_not_isIrreducible_zero : ∃ τ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) (Fin 0 → ℂ),
    ¬ τ.IsIrreducible := by
  obtain ⟨z, hz, -⟩ := exists_doubleMap
  obtain ⟨ρ, -⟩ := exists_squareRep z hz
  obtain ⟨τ, -⟩ := exists_hom_comp (W := Fin 0 → ℂ) ρ
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }
  exact ⟨τ, fun h => not_nontrivial (Fin 0 → ℂ) h.1⟩

/-- Non-example: the double on a plane of a representation on a line is neither irreducible nor
isomorphic to it. -/
theorem exists_double : ∃ (ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ)
    (τ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) (ℂ × ℂ)),
    (∀ T X v, τ.hom T X v = (ρ.hom T X v.1, ρ.hom T X v.2)) ∧ ρ.IsIrreducible ∧
      ¬ τ.IsIrreducible ∧ ¬ ρ.IsIsomorphic τ := by
  obtain ⟨z, hz, -⟩ := exists_doubleMap
  obtain ⟨ρ, hρ, -⟩ := exists_squareRep z hz
  obtain ⟨τ, hτ⟩ := exists_hom_comp ρ ((LinearMap.prodMapAlgHom ℂ ℂ ℂ).comp
    ((AlgHom.id ℂ (Module.End ℂ ℂ)).prod (AlgHom.id ℂ (Module.End ℂ ℂ))))
  have hv : ∀ T X v, τ.hom T X v = (ρ.hom T X v.1, ρ.hom T X v.2) := fun T X v => by
    rw [hτ]
    rfl
  refine ⟨ρ, τ, hv, hρ, fun h => ?_, ?_⟩
  · rcases h.2 (Submodule.prod ⊤ ⊥) (fun T X v hv' => by
      simp only [Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot] at hv' ⊢
      rw [hv, hv', map_zero]) with h1 | h1
    · have : ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := h1 ▸ ⟨trivial, rfl⟩
      simp at this
    · have : ((0 : ℂ), (1 : ℂ)) ∈ Submodule.prod ⊤ (⊥ : Submodule ℂ ℂ) := h1 ▸ Submodule.mem_top
      simp at this
  · rintro ⟨B, -⟩
    have := B.finrank_eq
    simp at this

end Square

section Plane

open FareySet.Polygon Skein

attribute [local instance] sbtwDecidable

/-- Example: every invertible endomorphism gives a representation of the polynomial core of the
square: it is the image of the generator for one diagonal, its inverse for the other. -/
theorem exists_square (κ : Rˣ) (A : (Module.End R V)ˣ) :
    ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) κ V,
      ∀ (T : SquareTriangulation) (i : Fin 5) (hi : T.IsInnerEdge i),
        (T.IsEdge s(0, 2) → ρ.hom T (InnerChekhovFock.gen κ T i hi) = A) ∧
          (¬ T.IsEdge s(0, 2) →
            ρ.hom T (InnerChekhovFock.gen κ T i hi) = ((A⁻¹ : (Module.End R V)ˣ) : Module.End R V)) := by
  obtain ⟨Θ, hΘ⟩ := exists_coordinateChange_square R κ
  refine ⟨⟨fun T => squareHom κ A T, Θ, hΘ, squareHom_compatible hΘ A⟩, fun T i hi => ?_⟩
  constructor <;> intro h <;> simp only [squareHom_gen, diagonalValue, h, if_true, if_false]

variable {K : Type*} [Field K] {κ : Kˣ}

/-- The operator `diag (u, u⁻¹)` on two lines. -/
theorem exists_diagonal (u : Kˣ) :
    ∃ A : (Module.End K (K × K))ˣ, ∀ v : K × K,
      (A : Module.End K (K × K)) v = ((u : K) * v.1, ((u⁻¹ : Kˣ) : K) * v.2) ∧
        ((A⁻¹ : (Module.End K (K × K))ˣ) : Module.End K (K × K)) v =
          (((u⁻¹ : Kˣ) : K) * v.1, (u : K) * v.2) := by
  let f : Kˣ → Module.End K (K × K) := fun w =>
    LinearMap.prodMap ((w : K) • LinearMap.id) (((w⁻¹ : Kˣ) : K) • LinearMap.id)
  have hf : ∀ w, f w * f w⁻¹ = 1 := fun w => by
    refine LinearMap.ext fun v => ?_
    simp [f]
  exact ⟨⟨f u, f u⁻¹, hf u, by simpa using hf u⁻¹⟩, fun v => by simp [f]⟩

/-- Example: the exchange of two lines intertwines `diag (u, u⁻¹)` with its image under the
quarter turn of the square, which exchanges the diagonals, and the identity does not when
`u * u ≠ 1`. -/
theorem exists_intertwiner_square (u : Kˣ) (hu : u * u ≠ 1) :
    ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) κ (K × K),
      ρ.IsIntertwiner squareRotation (LinearEquiv.prodComm K K K) ∧
        ¬ ρ.IsIntertwiner squareRotation (LinearEquiv.refl K (K × K)) := by
  obtain ⟨A, hA⟩ := exists_diagonal u
  obtain ⟨ρ, hρ⟩ := exists_square κ A
  have hd : ∀ T : SquareTriangulation,
      (T.map squareRotation).IsEdge s(0, 2) ↔ ¬ T.IsEdge s(0, 2) := fun T => by
    have e : ∀ x : Fin 4, (finRotate 4).symm x = x - 1 := by decide
    change (T.label s((finRotate 4).symm 0, (finRotate 4).symm 2)).isSome ↔ _
    rw [e, e, show ((0 : Fin 4) - 1) = 3 from rfl, show ((2 : Fin 4) - 1) = 1 from rfl,
      Sym2.eq_swap]
    exact isEdge_diagonal_iff T
  refine ⟨ρ, (isIntertwiner_iff_gen ρ _ _).2 fun T i hi hi' => ?_, fun h => ?_⟩
  · by_cases h02 : T.IsEdge s(0, 2)
    · rw [(hρ T i hi).1 h02, (hρ _ i hi').2 fun h => (hd T).1 h h02]
      refine LinearMap.ext fun v => ?_
      simp [(hA _).1, (hA _).2, LinearEquiv.conj_apply]
    · rw [(hρ T i hi).2 h02, (hρ _ i hi').1 ((hd T).2 h02)]
      refine LinearMap.ext fun v => ?_
      simp [(hA _).1, (hA _).2, LinearEquiv.conj_apply]
  · have h4 : (square true).IsInnerEdge 4 := (isInnerEdge_iff (square true) 4).2 (Or.inl rfl)
    have h4' : ((square true).map squareRotation).IsInnerEdge 4 :=
      (isInnerEdge_smul_iff squareRotation (square true) 4).2 h4
    have h1 := (isIntertwiner_iff_gen ρ _ _).1 h (square true) 4 h4 h4'
    rw [(hρ _ 4 h4).1 rfl, (hρ _ 4 h4').2 fun h => (hd _).1 h rfl] at h1
    have h2 := congrArg Prod.fst (LinearMap.congr_fun h1 (1, 0))
    rw [(hA _).2] at h2
    simp [LinearEquiv.conj_apply, (hA _).1] at h2
    refine hu (Units.ext ?_)
    have h3 := mul_inv_cancel₀ u.ne_zero
    rw [h2] at h3
    rw [Units.val_mul, Units.val_one]
    exact h3

/-- Example: the exchange of two lines makes the representation with `diag (u, u⁻¹)` isomorphic
to a different one, in which the two lines change places, when `u * u ≠ 1`. -/
theorem exists_isIsomorphic_ne (u : Kˣ) (hu : u * u ≠ 1) :
    ∃ ρ τ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) κ (K × K),
      ρ.IsIsomorphic τ ∧ τ.hom (square true) ≠ ρ.hom (square true) := by
  obtain ⟨A, hA⟩ := exists_diagonal u
  obtain ⟨ρ, hρ⟩ := exists_square κ A
  obtain ⟨τ, hτ⟩ := exists_hom_comp ρ ((LinearEquiv.prodComm K K K).conjAlgEquiv K).toAlgHom
  refine ⟨ρ, τ, ⟨LinearEquiv.prodComm K K K, fun T X => by rw [hτ]; rfl⟩, fun h => ?_⟩
  have h4 : (square true).IsInnerEdge 4 := (isInnerEdge_iff (square true) 4).2 (Or.inl rfl)
  have h1 := congrArg Prod.fst (LinearMap.congr_fun
    (AlgHom.congr_fun h (InnerChekhovFock.gen κ (square true) 4 h4)) (1, 0))
  rw [hτ, AlgHom.comp_apply, (hρ _ 4 h4).1 rfl] at h1
  simp [(hA _).1] at h1
  refine hu (Units.ext ?_)
  have h3 := mul_inv_cancel₀ u.ne_zero
  rw [h1] at h3
  rw [Units.val_mul, Units.val_one]
  exact h3

/-- The shear `(x, y) ↦ (x + y, y)` of the plane. -/
theorem exists_shear : ∃ A : (Module.End K (K × K))ˣ, ∀ v : K × K,
    (A : Module.End K (K × K)) v = (v.1 + v.2, v.2) ∧
      ((A⁻¹ : (Module.End K (K × K))ˣ) : Module.End K (K × K)) v = (v.1 - v.2, v.2) := by
  refine ⟨⟨(LinearMap.fst K K K + LinearMap.snd K K K).prod (LinearMap.snd K K K),
    (LinearMap.fst K K K - LinearMap.snd K K K).prod (LinearMap.snd K K K), ?_, ?_⟩,
    fun v => ⟨rfl, rfl⟩⟩ <;> refine LinearMap.ext fun v => ?_ <;> simp

/-- Non-example: at every `κ` the plane on which a diagonal acts by a shear is indecomposable but
not irreducible. -/
theorem exists_indecomposable_not_isIrreducible :
    ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) κ (K × K),
    ¬ ρ.IsIrreducible ∧ ∀ U U' : Submodule K (K × K),
      (∀ T X, ∀ v ∈ U, ρ.hom T X v ∈ U) → (∀ T X, ∀ v ∈ U', ρ.hom T X v ∈ U') → IsCompl U U' →
        U = ⊥ ∨ U' = ⊥ := by
  obtain ⟨A, hA⟩ := exists_shear (K := K)
  obtain ⟨ρ, hρ⟩ := exists_square κ A
  refine ⟨ρ, fun h => ?_, fun U U' hU hU' hc => ?_⟩
  · have hfix : ∀ (T : SquareTriangulation) (X : T.InnerChekhovFock K κ) (z : K),
        ∃ z', ρ.hom T X (z, 0) = (z', 0) := by
      intro T X
      induction span_e.ge (Submodule.mem_top (R := K) (x := X))
        using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        have he : ρ.hom T = squareHom κ A T := algHom_ext_single κ T.edgeFormInner fun i => by
          by_cases hd : T.IsEdge s(0, 2)
          · exact ((hρ T i.1 i.2).1 hd).trans (by
              rw [← InnerChekhovFock.gen, squareHom_gen, diagonalValue, if_pos hd])
          · exact ((hρ T i.1 i.2).2 hd).trans (by
              rw [← InnerChekhovFock.gen, squareHom_gen, diagonalValue, if_neg hd])
        let H : Subgroup (Module.End K (K × K))ˣ :=
          { carrier := {w | ∀ z : K, (w : Module.End K (K × K)) (z, 0) = (z, 0)}
            one_mem' := fun z => rfl
            mul_mem' := fun {a b} ha hb z => by
              rw [Units.val_mul, Module.End.mul_apply, hb, ha]
            inv_mem' := fun {a} ha z => by
              conv_lhs => rw [← ha z]
              rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply] }
        have hH : diagonalValue A T ∈ H := by
          have hA' : A ∈ H := fun z => by rw [(hA _).1, add_zero]
          unfold diagonalValue
          split_ifs
          exacts [hA', H.inv_mem hA']
        exact fun z => ⟨z, by rw [he, squareHom, lift_e]; exact H.zpow_mem hH _ z⟩
      | zero => exact fun z => ⟨0, by rw [map_zero]; rfl⟩
      | add y y' _ _ hy hy' =>
        intro z
        obtain ⟨a, ha⟩ := hy z
        obtain ⟨b, hb⟩ := hy' z
        exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]; simp⟩
      | smul r y _ hy =>
        intro z
        obtain ⟨a, ha⟩ := hy z
        exact ⟨r • a, by rw [map_smul, LinearMap.smul_apply, ha]; simp⟩
    rcases h.2 (Submodule.prod ⊤ ⊥) (fun T X v hv => by
      obtain ⟨x, y⟩ := v
      obtain rfl : y = 0 := by simpa using hv
      obtain ⟨z', hz⟩ := hfix T X x
      rw [hz]
      simp) with h1 | h1
    · have : ((1 : K), (0 : K)) ∈ (⊥ : Submodule K (K × K)) := h1 ▸ ⟨trivial, rfl⟩
      simp at this
    · have : ((0 : K), (1 : K)) ∈ Submodule.prod ⊤ (⊥ : Submodule K K) := h1 ▸ Submodule.mem_top
      simp at this
  · have h4 : (square true).IsInnerEdge 4 :=
      (Polygon.isInnerEdge_iff (square true) 4).2 (Or.inl rfl)
    have key : ∀ W : Submodule K (K × K), (∀ T X, ∀ v ∈ W, ρ.hom T X v ∈ W) → W ≠ ⊥ →
        ((1 : K), (0 : K)) ∈ W := by
      intro W hW hne
      obtain ⟨⟨x, y⟩, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hAv := hW (square true) (InnerChekhovFock.gen κ (square true) 4 h4) _ hv
      rw [(hρ _ 4 h4).1 rfl, (hA _).1] at hAv
      by_cases hy : y = 0
      · have hx : x ≠ 0 := fun hx => hv0 (by rw [hx, hy]; rfl)
        simpa [hy, hx] using W.smul_mem x⁻¹ hv
      · simpa [hy] using W.smul_mem y⁻¹ (W.sub_mem hAv hv)
    by_contra hne
    rw [not_or] at hne
    have := hc.disjoint.le_bot ⟨key U hU hne.1, key U' hU' hne.2⟩
    simp at this

/-- Example: over the rationals the plane on which a diagonal acts by a quarter rotation is
irreducible, at every `κ`. -/
theorem exists_isIrreducible_plane (κ : ℚˣ) :
    ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) κ (ℚ × ℚ),
    ρ.IsIrreducible := by
  let A : (Module.End ℚ (ℚ × ℚ))ˣ :=
    ⟨(-LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ),
      (LinearMap.snd ℚ ℚ ℚ).prod (-LinearMap.fst ℚ ℚ ℚ),
      LinearMap.ext fun v => by simp, LinearMap.ext fun v => by simp⟩
  obtain ⟨ρ, hρ⟩ := exists_square κ A
  have h4 : (square true).IsInnerEdge 4 :=
    (Polygon.isInnerEdge_iff (square true) 4).2 (Or.inl rfl)
  refine ⟨ρ, inferInstance, fun U hU => or_iff_not_imp_left.2 fun hne => ?_⟩
  obtain ⟨⟨x, y⟩, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hA : ((-y, x) : ℚ × ℚ) ∈ U := by
    have h := hU (square true) (InnerChekhovFock.gen κ (square true) 4 h4) _ hv
    rw [(hρ _ 4 h4).1 rfl] at h
    exact h
  have hd : x * x + y * y ≠ 0 := fun h => hv0 <| by
    obtain ⟨rfl, rfl⟩ := mul_self_add_mul_self_eq_zero.1 h
    rfl
  refine eq_top_iff.2 fun w _ => ?_
  have h1 : (((x * w.1 + y * w.2) / (x * x + y * y)) • (x, y) +
      ((x * w.2 - y * w.1) / (x * x + y * y)) • (-y, x) : ℚ × ℚ) = w := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd] <;> ring
  exact h1 ▸ U.add_mem (U.smul_mem _ hv) (U.smul_mem _ hA)

end Plane

end CoreRepresentationSanity

end FareySet

end
