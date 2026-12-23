import Canon.Published3.Khovanov.OddChainBasis
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.Odd.EdgeDegree

/-!
# Tests of the standard basis of the odd chain group

* the basis element of an enhanced state is the product, in increasing order, of the circles with
  the label `x`, in the summand of its state;
* it is homogeneous, and its bidegree is that of the enhanced state with the shifts of an oriented
  diagram; the basis elements of a bidegree span the chains of that bidegree;
* values: one circle, two circles, and the rank for the Hopf diagram;
* with the opposite order the basis element of two circles changes its sign.
-/

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov KhovanovB Module

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- The basis element of a set in an exterior algebra is the product in increasing order. -/
theorem exteriorAlgebra_apply {I M : Type*} [LinearOrder I] [AddCommGroup M] [Module R M]
    (b : Basis I R M) (S : Finset I) :
    b.ExteriorAlgebra S = ((S.sort (· ≤ ·)).map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  refine (ExteriorAlgebra.ιMulti_apply _).trans ?_
  rw [List.ofFn_eq_map, ← Finset.listMap_orderEmbOfFin_finRange S rfl, List.map_map]
  rfl

variable [∀ s : D.State, LinearOrder (D.Circle s)]

/-- Property. The basis element of an enhanced state lies in the summand of its state and is the
product, in increasing order, of the circles with the label `x`. -/
theorem chainBasis_apply (x : EnhancedState D) :
    chainBasis R D x = LinearMap.single R (CircleExterior R D) x.state
      (((Finset.univ.filter fun C => x.label C = true).sort (· ≤ ·)).map fun C =>
        ExteriorAlgebra.ι R (Finsupp.single C (1 : R))).prod := by
  rw [chainBasis, Basis.reindex_apply, Pi.basis_apply, exteriorAlgebra_apply]
  simp only [Finsupp.coe_basisSingleOne]
  rfl

/-- Value. An enhanced state whose circles all have the label `1` gives the unit of the exterior
algebra of its state. -/
theorem chainBasis_one (s : D.State) :
    chainBasis R D ⟨s, fun _ => false⟩ = LinearMap.single R (CircleExterior R D) s 1 := by
  rw [chainBasis_apply]
  simp

/-- Value. An enhanced state with the label `x` at a single circle gives this circle. -/
theorem chainBasis_single (s : D.State) (C : D.Circle s) :
    chainBasis R D ⟨s, fun C' => decide (C' = C)⟩ =
      LinearMap.single R (CircleExterior R D) s (ExteriorAlgebra.ι R (Finsupp.single C 1)) := by
  have h : (Finset.univ.filter fun C' => decide (C' = C) = true) = {C} := by ext; simp
  rw [chainBasis_apply]
  simp only [h, Finset.sort_singleton, List.map_cons, List.map_nil, List.prod_singleton]

/-- Value. An enhanced state with the label `x` at two circles gives their product, the smaller
circle first. -/
theorem chainBasis_pair (s : D.State) (C C' : D.Circle s) (h : C < C') :
    chainBasis R D ⟨s, fun C'' => decide (C'' = C ∨ C'' = C')⟩ =
      LinearMap.single R (CircleExterior R D) s
        (ExteriorAlgebra.ι R (Finsupp.single C 1) * ExteriorAlgebra.ι R (Finsupp.single C' 1)) := by
  have h' : (Finset.univ.filter fun C'' => decide (C'' = C ∨ C'' = C') = true) =
      insert C {C'} := by ext; simp
  rw [chainBasis_apply]
  simp only [h']
  rw [Finset.sort_insert _ (by simpa using h.le) (by simpa using h.ne), Finset.sort_singleton]
  simp

omit [∀ s : D.State, LinearOrder (D.Circle s)] in
/-- The number of circles with the label `x`. -/
theorem card_circle_sub (x : EnhancedState D) :
    (Fintype.card (D.Circle x.state) : ℤ) -
        2 * (Finset.univ.filter fun C => x.label C = true).card + x.height = x.qDegree := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (D.Circle x.state)))
    (fun C => x.label C = true)
  simp only [Bool.not_eq_true, Finset.card_univ] at h
  rw [EnhancedState.qDegree, ← h]
  push_cast
  ring

/-- Property. The basis elements are homogeneous: that of an enhanced state `x` has the
homological degree `height x - n₋` and the quantum degree `qDegree x + n₊ - 2 n₋`, for the numbers
`n₊` and `n₋` of positive and negative crossings. -/
theorem chainBasis_mem_chainPiece (o : D.Orientation) (x : EnhancedState D) :
    chainBasis R D x ∈ chainPiece R D o
      (x.height - (Finset.univ.filter fun c => D.sign o c = -1).card)
      (x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card) := by
  rw [chainBasis_apply]
  refine KhovanovOdd.single_mem_chainPiece o
    (k := (Finset.univ.filter fun C => x.label C = true).card) ?_ rfl ?_
  · have h := exteriorAlgebra_apply (Finsupp.basisSingleOne : Basis (D.Circle x.state) R _)
      (Finset.univ.filter fun C => x.label C = true)
    simp only [Finsupp.coe_basisSingleOne] at h
    rw [← h]
    have h' := ExteriorAlgebra.basis_eq_coe_basis
      (Finsupp.basisSingleOne : Basis (D.Circle x.state) R _)
      ⟨Finset.univ.filter fun C => x.label C = true, rfl⟩
    exact h' ▸ Subtype.prop _
  · rw [← card_circle_sub x]
    rfl

/-- Property. The enhanced states whose basis elements have the bidegree `(i, j)` give a basis of
the chains of this bidegree: their basis elements span it. -/
theorem chainPiece_eq_span (o : D.Orientation) (i j : ℤ) :
    chainPiece R D o i j = Submodule.span R (chainBasis R D '' {x |
      x.height - (Finset.univ.filter fun c => D.sign o c = -1).card = i ∧
      x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j}) := by
  apply le_antisymm
  · intro v hv
    set W := Submodule.span R (chainBasis R D '' {x |
      x.height - (Finset.univ.filter fun c => D.sign o c = -1).card = i ∧
      x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j}) with hW
    have hsum : v = ∑ s, LinearMap.single R (CircleExterior R D) s (v s) :=
      (Finset.univ_sum_single v).symm
    rw [hsum]
    refine W.sum_mem fun s _ => ?_
    refine (iSup₂_le fun k hk => ?_ : _ ≤ W.comap (LinearMap.single R (CircleExterior R D) s))
      (hv s trivial)
    intro y hy
    let b : Basis (D.Circle s) R (D.Circle s →₀ R) := Finsupp.basisSingleOne
    have h1 := Submodule.mem_map_of_mem (f := (⋀[R]^k (D.Circle s →₀ R)).subtype)
      ((b.exteriorPower k).mem_span ⟨y, hy⟩)
    rw [Submodule.map_span, ← Set.range_comp] at h1
    refine (Submodule.span_le.2 ?_ : _ ≤ W.comap (LinearMap.single R (CircleExterior R D) s)) h1
    rintro _ ⟨S, rfl⟩
    have hx : chainBasis R D (circleSetEquiv D ⟨s, S.1⟩) =
        LinearMap.single R (CircleExterior R D) s (b.exteriorPower k S) := by
      rw [chainBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Pi.basis_apply,
        ← ExteriorAlgebra.basis_eq_coe_basis]
      rfl
    have hc : (Finset.univ.filter fun C => (circleSetEquiv D ⟨s, S.1⟩).label C = true).card = k := by
      have h2 : (Finset.univ.filter fun C : D.Circle s => decide (C ∈ S.1) = true) = S.1 := by
        ext C
        simp
      exact (congrArg Finset.card h2).trans S.2
    refine Submodule.subset_span ⟨circleSetEquiv D ⟨s, S.1⟩, ⟨hk.1, ?_⟩, hx⟩
    rw [← card_circle_sub, hc]
    exact hk.2
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨rfl, rfl⟩, rfl⟩
    exact chainBasis_mem_chainPiece o x

/-- Value. With the opposite order of the circles, the basis element of two circles changes its
sign. -/
theorem chainBasis_pair_dual (s : D.State) (C C' : D.Circle s) (h : C < C') :
    @chainBasis R _ D (fun t => (inferInstance : LinearOrder (D.Circle t)ᵒᵈ))
        ⟨s, fun C'' => decide (C'' = C ∨ C'' = C')⟩ =
      -chainBasis R D ⟨s, fun C'' => decide (C'' = C ∨ C'' = C')⟩ := by
  have h1 := @chainBasis_pair R _ D (fun t => (inferInstance : LinearOrder (D.Circle t)ᵒᵈ)) s C' C h
  have h2 : (fun C'' : D.Circle s => decide (C'' = C ∨ C'' = C')) =
      fun C'' => decide (C'' = C' ∨ C'' = C) := by
    funext C''
    simp [or_comm]
  rw [chainBasis_pair s C C' h, h2, h1, ← map_neg]
  congr 1
  rw [eq_neg_iff_add_eq_zero]
  exact ExteriorAlgebra.ι_add_mul_swap _ _

/-- Value. For the diagram of the unknot without crossings, the circle with the label `1` gives the
unit of the exterior algebra. -/
theorem chainBasis_unknot_one
    [∀ s : Example.unknot.State, LinearOrder (Example.unknot.Circle s)] (s : Example.unknot.State) :
    chainBasis ℤ Example.unknot ⟨s, fun _ => false⟩ =
      LinearMap.single ℤ (CircleExterior ℤ Example.unknot) s 1 :=
  chainBasis_one s

/-- Value. For the diagram of the unlink of two components without crossings, the two circles with
the label `x` give their product, the smaller circle first. -/
theorem chainBasis_unlink_pair
    [∀ s : (Example.unlink 2).State, LinearOrder ((Example.unlink 2).Circle s)]
    (s : (Example.unlink 2).State) (C C' : (Example.unlink 2).Circle s) (h : C < C') :
    chainBasis ℤ (Example.unlink 2) ⟨s, fun C'' => decide (C'' = C ∨ C'' = C')⟩ =
      LinearMap.single ℤ (CircleExterior ℤ (Example.unlink 2)) s
        (ExteriorAlgebra.ι ℤ (Finsupp.single C 1) * ExteriorAlgebra.ι ℤ (Finsupp.single C' 1)) :=
  chainBasis_pair s C C' h

/-- Value. The chain group of the Hopf diagram has rank `12 = 4 + 2 + 2 + 4`: two circles at the
first and the last resolution and one at the two others. -/
theorem finrank_chainGroup_hopf : Module.finrank ℤ (ChainGroup ℤ Example.hopf) = 12 := by
  let _ : ∀ s : Example.hopf.State, LinearOrder (Example.hopf.Circle s) := fun s =>
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [Module.finrank_eq_card_basis (chainBasis ℤ Example.hopf)]
  decide +kernel

end Published3.OddKhovanov
