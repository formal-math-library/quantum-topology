/-
Tests for the polynomial core of the quantum Teichmüller space.
-/
import Canon.QuantumTeichmuller.PolynomialCore
import Canon.QuantumTeichmuller.ClusterSeed.Sanity
import Canon.Lemmas.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.Lemmas.QuantumTeichmuller.InnerLaurent

/-!
# Tests for `FareySet.polynomialCore`

Throughout `x T` is the representative of the element `x` of the quantum Teichmüller space in
the fraction algebra of the triangulation `T`, and `Y i` is the generator
`T.innerFractionGen κ i hi` of an inner edge.

* The member at `T` is the Chekhov–Fock algebra of `T`: an element of the space belongs to it
  exactly when its representative in `T` is an element of the Chekhov–Fock algebra
  (`mem_polynomialCore_iff`), and sending an element of the Chekhov–Fock algebra to the class
  that it represents is an isomorphism of algebras onto the member (`exists_algEquiv_apply`).
* The classes of the generators `Y i` and of their inverses belong to the member at `T`
  (`mem_polynomialCore_of_apply_eq_innerFractionGen`,
  `mem_polynomialCore_of_apply_eq_inv_innerFractionGen`), and every element of the space is a
  fraction of two elements of the member (`exists_mul_eq`).
* The member is not the whole space: the class of `(1 + Y i)⁻¹` does not belong to it
  (`notMem_polynomialCore_of_apply_eq_inv`).
* The family is not constant.  Across a diagonal exchange in `i`, the class of the generator of
  an edge `h` of the new triangulation belongs to the member at the old one when the adjacency
  number of `h` and `i` is `1` (`mem_polynomialCore_of_isFlip`) and does not when it is `-1`
  (`notMem_polynomialCore_of_isFlip`), so that the two members are different subalgebras
  (`polynomialCore_ne_of_isFlip`).
* Examples: a hexagon (`exists_hexagon_polynomialCore_ne`), and the torus with one puncture,
  where the members at the two triangulations of a diagonal exchange are different
  (`exists_puncturedTorus_polynomialCore_ne`).
-/

namespace FareySet

namespace PolynomialCoreSanity

open IdealTriangulation Skein.QuantumTorus

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ} {T T' : IdealTriangulation G p cusp ι} {i h : ι}

/-! ### The member at a triangulation -/

/-- An element of the quantum Teichmüller space belongs to the member at `T` of the polynomial
core exactly when its representative in the fraction algebra of `T` is the image of an element
of the Chekhov–Fock algebra of `T`. -/
theorem mem_polynomialCore_iff (x : quantumTeichmullerSpace G p cusp ι κ) :
    x ∈ polynomialCore G p cusp ι κ T ↔
      ∃ a : T.InnerChekhovFock R κ, toFractionField κ T.edgeFormInner a = x.1 T :=
  Iff.rfl

/-- **The member at `T` is the Chekhov–Fock algebra of `T`.**  The map that sends an element of
the Chekhov–Fock algebra of `T` to the class that it represents is an isomorphism of algebras
onto the member at `T` of the polynomial core. -/
theorem exists_algEquiv_apply (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    ∃ e : T.InnerChekhovFock R κ ≃ₐ[R] polynomialCore G p cusp ι κ T,
      ∀ a, (e a).1.1 T = toFractionField κ T.edgeFormInner a := by
  obtain ⟨c, hc⟩ := quantumTeichmullerSpace.exists_algEquiv_apply (R := R) κ T
  let f : T.InnerChekhovFock R κ →ₐ[R] polynomialCore G p cusp ι κ T :=
    ((c : T.InnerFractionAlgebra R κ →ₐ[R] quantumTeichmullerSpace G p cusp ι κ).comp
      (toFractionField κ T.edgeFormInner)).codRestrict (polynomialCore G p cusp ι κ T)
      fun a => ⟨a, (hc _).symm⟩
  have hf : ∀ a, (f a).1.1 T = toFractionField κ T.edgeFormInner a := fun a => hc _
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b hab => ?_, fun x => ?_⟩, hf⟩
  · apply toFractionField_injective
    rw [← hf a, ← hf b, hab]
  · obtain ⟨a, ha⟩ := x.2
    refine ⟨a, Subtype.ext (quantumTeichmullerSpace.ext_of_apply_eq T ?_)⟩
    rw [hf a]
    exact ha

/-- The class of the generator `Y i` of an inner edge of `T` belongs to the member at `T`. -/
theorem mem_polynomialCore_of_apply_eq_innerFractionGen (hi : T.IsInnerEdge i)
    (x : quantumTeichmullerSpace G p cusp ι κ) (hx : x.1 T = T.innerFractionGen κ i hi) :
    x ∈ polynomialCore G p cusp ι κ T := by
  change x.1 T ∈ (toFractionField κ T.edgeFormInner).range
  rw [hx]
  exact innerFractionGen_mem_range κ T i hi

/-- The Chekhov–Fock algebra consists of Laurent polynomials: the class of the inverse
`(Y i)⁻¹` of the generator of an inner edge of `T` belongs to the member at `T`. -/
theorem mem_polynomialCore_of_apply_eq_inv_innerFractionGen (hi : T.IsInnerEdge i)
    (x : quantumTeichmullerSpace G p cusp ι κ) (hx : x.1 T = (T.innerFractionGen κ i hi)⁻¹) :
    x ∈ polynomialCore G p cusp ι κ T := by
  change x.1 T ∈ (toFractionField κ T.edgeFormInner).range
  rw [hx]
  exact inv_innerFractionGen_mem_range κ T i hi

/-- The quantum Teichmüller space is the division algebra of fractions of each member of the
polynomial core: every element `x` of the space is a left fraction `b⁻¹ a` of two elements of
the member at `T`, in the form `b * x = a` with `b ≠ 0`. -/
theorem exists_mul_eq (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (x : quantumTeichmullerSpace G p cusp ι κ) :
    ∃ a b : quantumTeichmullerSpace G p cusp ι κ, a ∈ polynomialCore G p cusp ι κ T ∧
      b ∈ polynomialCore G p cusp ι κ T ∧ b ≠ 0 ∧ b * x = a := by
  obtain ⟨P, Q, hQ, hx⟩ := FractionField.exists_eq_inv_mul (x.1 T)
  obtain ⟨a, ha, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ T
    (toFractionField κ T.edgeFormInner P)
  obtain ⟨b, hb, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ T
    (toFractionField κ T.edgeFormInner Q)
  have hQ0 : toFractionField κ T.edgeFormInner Q ≠ 0 := toFractionField_ne_zero hQ
  refine ⟨a, b, ⟨P, ha.symm⟩, ⟨Q, hb.symm⟩, fun h0 => hQ0 ?_, ?_⟩
  · rw [← hb, h0]
    rfl
  · refine quantumTeichmullerSpace.ext_of_apply_eq T ?_
    change b.1 T * x.1 T = a.1 T
    rw [hb, ha, hx]
    exact mul_inv_cancel_left₀ hQ0 _

/-- The member at `T` is not the whole space: the class of the fraction `(1 + Y i)⁻¹`, which is
not a Laurent polynomial in the generators of `T`, does not belong to it. -/
theorem notMem_polynomialCore_of_apply_eq_inv (hi : T.IsInnerEdge i)
    (x : quantumTeichmullerSpace G p cusp ι κ)
    (hx : x.1 T = (1 + T.innerFractionGen κ i hi)⁻¹) :
    x ∉ polynomialCore G p cusp ι κ T := by
  intro hmem
  change x.1 T ∈ (toFractionField κ T.edgeFormInner).range at hmem
  have key := inv_one_add_smul_innerFractionGen_notMem_range κ T i hi (one_ne_zero (α := R))
  rw [one_smul] at key
  exact key (hx ▸ hmem)

/-! ### Dependence on the triangulation -/

/-- Across a diagonal exchange in the edge `i`, the class of the generator of an edge `h` of the
new triangulation `T'`, of adjacency number `1` with `i`, belongs to the member at the old
triangulation `T` as well: its representative there is the polynomial `(1 + κ Y i) Y h`. -/
theorem mem_polynomialCore_of_isFlip (hf : T.IsFlip T' i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h1 : T.adjacency h i = 1)
    (x : quantumTeichmullerSpace G p cusp ι κ) (hx : x.1 T' = T'.innerFractionGen κ h hh') :
    x ∈ polynomialCore G p cusp ι κ T := by
  have := T.isFareyAction
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  change x.1 T ∈ (toFractionField κ T.edgeFormInner).range
  rw [quantumTeichmullerSpace.apply_eq hΘ x T T', hx,
    ClusterSeedSanity.apply_innerFractionGen_of_adjacency_eq_one hΘ hf hi hf.symm.isInnerEdge hh
      hh' hne h1]
  exact (toFractionField κ T.edgeFormInner).range.mul_mem
    ((toFractionField κ T.edgeFormInner).range.add_mem
      (toFractionField κ T.edgeFormInner).range.one_mem
      ((toFractionField κ T.edgeFormInner).range.smul_mem
        (innerFractionGen_mem_range κ T i hi) _))
    (innerFractionGen_mem_range κ T h hh)

/-- Across a diagonal exchange in the edge `i`, the class of the generator of an edge `h` of the
new triangulation `T'`, of adjacency number `-1` with `i`, does not belong to the member at the
old triangulation `T`: its representative there is the fraction `(1 + κ (Y i)⁻¹)⁻¹ Y h`. -/
theorem notMem_polynomialCore_of_isFlip (hf : T.IsFlip T' i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h1 : T.adjacency h i = -1)
    (x : quantumTeichmullerSpace G p cusp ι κ) (hx : x.1 T' = T'.innerFractionGen κ h hh') :
    x ∉ polynomialCore G p cusp ι κ T := by
  have := T.isFareyAction
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  intro hmem
  change x.1 T ∈ (toFractionField κ T.edgeFormInner).range at hmem
  rw [quantumTeichmullerSpace.apply_eq hΘ x T T', hx,
    ClusterSeedSanity.apply_innerFractionGen_of_adjacency_eq_neg_one hΘ hf hi
      hf.symm.isInnerEdge hh hh' hne h1] at hmem
  exact inv_one_add_smul_inv_innerFractionGen_mul_notMem_range κ T i hi (Units.ne_zero κ) h hh
    hmem

/-- **The polynomial core is a family, not one subalgebra.**  The members at the two
triangulations of a diagonal exchange in `i` are different subalgebras of the quantum
Teichmüller space, when an inner edge has adjacency number `-1` with `i`. -/
theorem polynomialCore_ne_of_isFlip (κ : Rˣ) (hf : T.IsFlip T' i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h1 : T.adjacency h i = -1) :
    polynomialCore G p cusp ι κ T ≠ (polynomialCore G p cusp ι κ T' :
      Subalgebra R (quantumTeichmullerSpace G p cusp ι κ)) := by
  obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ T'
    (T'.innerFractionGen (R := R) κ h hh')
  intro heq
  refine notMem_polynomialCore_of_isFlip hf hh hh' hne h1 x hx ?_
  rw [heq]
  exact mem_polynomialCore_of_apply_eq_innerFractionGen hh' x hx

/-! ### Examples -/

section Hexagon

open Polygon

/-- Example.  On the hexagon cut by the three diagonals `6`, `7`, `8` from one vertex, the
members of the polynomial core at the triangulation and at its diagonal exchange in `7` are
different. -/
theorem exists_hexagon_polynomialCore_ne (κ : Rˣ) :
    ∃ T T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9),
      T.IsFlip T' 7 ∧ polynomialCore _ _ _ (Fin 9) κ T ≠ (polynomialCore _ _ _ (Fin 9) κ T' :
        Subalgebra R (quantumTeichmullerSpace _ _ _ (Fin 9) κ)) := by
  have hin : ∀ b, ∀ i : Fin 9, i = 6 ∨ i = 7 ∨ i = 8 → (hexagon b).IsInnerEdge i :=
    fun b i hi => (hexagon_forall_exists_sbtw_iff b i).2 hi
  exact ⟨hexagon true, hexagon false, hexagon_isFlip,
    polynomialCore_ne_of_isFlip κ hexagon_isFlip (hin _ 8 (by decide)) (hin _ 8 (by decide))
      (by decide) hexagon_adjacency_eight_seven⟩

end Hexagon

section PuncturedTorus

open Modular

/-- Example.  The torus with one puncture, a punctured surface without boundary.  The members
of its polynomial core at the triangulation `puncturedTorus` and at its diagonal exchange `T'`
in the edge `1` are different: the class of the generator `Y 0` of `T'` belongs to the member
at `T'`, and its representative in `puncturedTorus`, the fraction
`((1 + κ (Y 1)⁻¹) (1 + κ ^ 3 (Y 1)⁻¹))⁻¹ Y 0`, is not a Laurent polynomial. -/
theorem exists_puncturedTorus_polynomialCore_ne (κ : Rˣ) :
    ∃ T' : ModelTriangulation torusGroup Cusp (Fin 3), puncturedTorus.IsFlip T' 1 ∧
      ∃ x : quantumTeichmullerSpace torusGroup (modelProj torusGroup Cusp (Fin 3))
          (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) κ,
        x ∈ polynomialCore _ _ _ (Fin 3) κ T' ∧
          x ∉ polynomialCore _ _ _ (Fin 3) κ puncturedTorus := by
  obtain ⟨T', hf, -⟩ := exists_isFlip_puncturedTorus
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) R κ
  have h0 : puncturedTorus.IsInnerEdge 0 := ClusterSeedSanity.puncturedTorus_isInnerEdge _ 0
  have h1 : puncturedTorus.IsInnerEdge 1 := ClusterSeedSanity.puncturedTorus_isInnerEdge _ 1
  have h0' : T'.IsInnerEdge 0 := ClusterSeedSanity.puncturedTorus_isInnerEdge _ 0
  have h1' : T'.IsInnerEdge 1 := ClusterSeedSanity.puncturedTorus_isInnerEdge _ 1
  obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ T'
    (T'.innerFractionGen (R := R) κ 0 h0')
  refine ⟨T', hf, x, mem_polynomialCore_of_apply_eq_innerFractionGen h0' x hx, fun hmem => ?_⟩
  change x.1 puncturedTorus ∈ (toFractionField κ puncturedTorus.edgeFormInner).range at hmem
  rw [quantumTeichmullerSpace.apply_eq hΘ x puncturedTorus T', hx,
    ClusterSeedSanity.puncturedTorus_apply_innerFractionGen_zero κ Θ hΘ hf h0 h1 h0' h1'] at hmem
  exact inv_mul_mul_innerFractionGen_notMem_range κ puncturedTorus 1 h1 (Units.ne_zero κ) _ 0 h0
    hmem

end PuncturedTorus

end PolynomialCoreSanity

end FareySet
