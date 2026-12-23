import Canon.Lemmas.Published5.GradedOperations

/-!
# The associated graded algebra, coalgebra and bialgebra

## Main definitions

* `Published5.Gr F`: the associated graded space of a filtered vector space, as a type that carries
  the operations which it inherits.
* `Published5.grPiece F n`: its part of degree `n`.
* `Published5.gradedAlgebra`, `Published5.gradedCoalgebra`, `Published5.gradedBialgebra`: the
  associated graded algebra of a filtered algebra, the associated graded coalgebra of a filtered
  coalgebra, and the associated graded bialgebra of a filtered bialgebra.
-/

noncomputable section

open DirectSum TensorProduct

universe u v

namespace Published5

variable {K : Type u} {A : Type v} [Field K]

section Space

variable [AddCommGroup A] [Module K A] (F : VectorSpaceFiltration K A)

/-- The associated graded space of a filtered vector space, as a type that carries the operations
which it inherits. -/
def Gr : Type v := F.AssocGraded

instance : AddCommGroup (Gr F) := inferInstanceAs (AddCommGroup F.AssocGraded)

instance : Module K (Gr F) := inferInstanceAs (Module K F.AssocGraded)

/-- The class in the associated graded space, in degree `n`, of an element of the `n`-th subspace of
the filtration. -/
def toGr (n : ℕ) : step F n →ₗ[K] Gr F := symbol F n

/-- The part of degree `n` of the associated graded space. -/
def grPiece (n : ℕ) : Submodule K (Gr F) := LinearMap.range (toGr F n)

/-- The associated graded space is the direct sum of its parts. -/
theorem isInternal_grPiece : IsInternal (grPiece F) := by
  let f : Gr F →ₗ[K] ⨁ n, grPiece F n := liftSymbol (M := ⨁ n, grPiece F n) F
    (fun n => lof K ℕ (fun n => grPiece F n) n ∘ₗ (toGr F n).rangeRestrict)
    fun n a ha => (congrArg (lof K ℕ (fun n => grPiece F n) n)
      (Subtype.ext ((symbol_eq_zero_iff F n a).2 ha))).trans (map_zero _)
  have hf : ∀ n a, f (toGr F n a) = lof K ℕ (fun n => grPiece F n) n ⟨toGr F n a, a, rfl⟩ :=
    fun n a => liftSymbol_symbol (M := ⨁ n, grPiece F n) ..
  let := Decomposition.ofLinearMap (grPiece F) f
    (hom_ext_symbol F fun n a => by
      change coeLinearMap (grPiece F) (f (toGr F n a)) = toGr F n a
      rw [hf, coeLinearMap_lof])
    (linearMap_ext K fun n => LinearMap.ext fun ⟨_, a, h⟩ => by
      subst h
      rw [LinearMap.comp_apply, LinearMap.comp_apply, coeLinearMap_lof, hf]
      rfl)
  exact Decomposition.isInternal (grPiece F)

end Space

section Algebra

variable [Ring A] [Algebra K A] (F : VectorSpaceFiltration K A) [hF : IsFilteredAlgebra F]

instance : Ring (Gr F) where
  __ := (inferInstance : AddCommGroup (Gr F))
  mul x y := hF.grMul x y
  one := symbol F 0 ⟨1, hF.one_mem⟩
  left_distrib x := map_add (hF.grMul x)
  right_distrib := LinearMap.map_add₂ hF.grMul
  zero_mul := LinearMap.map_zero₂ hF.grMul
  mul_zero x := map_zero (hF.grMul x)
  one_mul := hF.one_grMul
  mul_one := hF.grMul_one
  mul_assoc := hF.grMul_assoc

instance : Algebra K (Gr F) :=
  Algebra.ofModule (LinearMap.map_smul₂ hF.grMul) fun c x => map_smul (hF.grMul x) c

theorem one_mem_grPiece : 1 ∈ grPiece F 0 := ⟨⟨1, hF.one_mem⟩, rfl⟩

theorem mul_mem_grPiece {p q : ℕ} {x y : Gr F} (hx : x ∈ grPiece F p) (hy : y ∈ grPiece F q) :
    x * y ∈ grPiece F (p + q) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨_, (hF.grMul_symbol p q a b).symm⟩

/-- The **associated graded algebra** of a filtered algebra `A`: the associated graded space of `A`
is a graded algebra, with the product and the unit that it inherits from `A`, and with the `n`-th
factor of the filtration as its part of degree `n`.

See more: cdm-vassiliev-book p.477 ; cdm-vassiliev-book p.478 -/
instance gradedAlgebra : GradedAlgebra (grPiece F) where
  one_mem := one_mem_grPiece F
  mul_mem _ _ _ _ := mul_mem_grPiece F
  __ := (isInternal_grPiece F).chooseDecomposition

end Algebra

section Coalgebra

variable [AddCommGroup A] [Module K A] [Coalgebra K A] (F : VectorSpaceFiltration K A)
  [hF : IsFilteredCoalgebra F] [hε : Fact (HasFilteredCounit F)]

instance : Coalgebra K (Gr F) where
  comul := hF.grComul
  counit := hε.out.grCounit
  coassoc := hF.grComul_coassoc
  rTensor_counit_comp_comul := hε.out.grCounit_rTensor_comp_grComul hF
  lTensor_counit_comp_comul := hε.out.grCounit_lTensor_comp_grComul hF

theorem comul_mem_grPiece (n : ℕ) (x : Gr F) (hx : x ∈ grPiece F n) :
    Coalgebra.comul (R := K) x ∈ Submodule.tensorAntidiagonal (grPiece F) n := by
  obtain ⟨a, rfl⟩ := hx
  exact (hF.isTensorSymbol_comul n a).induction
    (P := fun _ (z : Gr F ⊗[K] Gr F) => z ∈ Submodule.tensorAntidiagonal (grPiece F) n)
    (zero_mem _) (fun _ _ _ _ => add_mem) fun p q h a b => Submodule.mem_iSup_of_mem (p, q)
      (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ ⟨a, rfl⟩ ⟨b, rfl⟩))

theorem counit_eq_zero_of_mem_grPiece (n : ℕ) (hn : n ≠ 0) (x : Gr F) (hx : x ∈ grPiece F n) :
    Coalgebra.counit (R := K) x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  exact hε.out.grCounit_symbol_of_ne hn a

/-- The **associated graded coalgebra** of a filtered coalgebra `A`: the associated graded space of
`A` is a graded coalgebra, with the coproduct and the counit that it inherits from `A`, and with the
`n`-th factor of the filtration as its part of degree `n`.

See more: cdm-vassiliev-book p.477 ; cdm-vassiliev-book p.478
Convention: for a decreasing filtration `F` the counit is asked to vanish on `F 1`; otherwise the coproduct of the associated graded space need not have a counit. -/
instance gradedCoalgebra : GradedCoalgebra (grPiece F) where
  __ := (isInternal_grPiece F).chooseDecomposition
  comul_mem := comul_mem_grPiece F
  counit_eq_zero := counit_eq_zero_of_mem_grPiece F

end Coalgebra

section Bialgebra

variable [Ring A] [Bialgebra K A] (F : VectorSpaceFiltration K A) [hF : IsFilteredBialgebra F]
  [hε : Fact (HasFilteredCounit F)]

instance : Bialgebra K (Gr F) :=
  Bialgebra.mk' K (Gr F) (hε.out.grCounit_one hF.toIsFilteredAlgebra)
    (hε.out.grCounit_grMul hF.toIsFilteredAlgebra _ _) hF.grComul_one
    fun {x y} => (hF.grComul_grMul x y).trans
      (tensor_mul_eq_map₂ (R := K) (B := Gr F) (C := Gr F) (hF.grComul x) (hF.grComul y)).symm

/-- The **associated graded bialgebra** of a filtered bialgebra `A`: the associated graded space of
`A` is a graded bialgebra, as it is both the associated graded algebra and the associated graded
coalgebra of `A`.

See more: cdm-vassiliev-book p.477 ; cdm-vassiliev-book p.478
Convention: for a decreasing filtration `F` the counit is asked to vanish on `F 1`; otherwise the associated graded space need not be a bialgebra: for `F n = A` it is zero. -/
instance gradedBialgebra : GradedBialgebra (grPiece F) where
  __ := gradedAlgebra F
  __ := gradedCoalgebra F

end Bialgebra

end Published5
