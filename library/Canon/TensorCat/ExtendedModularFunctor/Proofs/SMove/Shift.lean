/-
The action of the weight in the field theory of a modular category.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Action
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Substitution
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Space

/-!
# Raising the weight by one

With the values of the surgery invariant a closed cobordism with its weight raised by one has its
value multiplied by `δ = D / τ⁻`.  Closed cobordisms separate, so every cobordism does so, and
so does every morphism of extended surfaces.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.map_addWeight`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.spaceMap_addWeight`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.endMap_addWeight`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning TensorCat
open BordismB BordismB.ParametrizedSurface

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Gluing adds the weights, so a shift of the weight of the first piece is that of the whole. -/
theorem isGluing_addWeight_left {S T U : DecoratedSurface C} {M : DecoratedCobordism S T}
    {N : DecoratedCobordism T U} {X : DecoratedCobordism S U} (h : M.IsGluing N X) (n : ℤ) :
    DecoratedCobordism.IsGluing { M with weight := M.weight + n } N
      { X with weight := X.weight + n } := by
  obtain ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, hw⟩ := h
  refine ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, ?_⟩
  show X.weight + n = M.weight + n + N.weight - _
  rw [hw]
  ring

/-- The same for the second piece. -/
theorem isGluing_addWeight_right {S T U : DecoratedSurface C} {M : DecoratedCobordism S T}
    {N : DecoratedCobordism T U} {X : DecoratedCobordism S U} (h : M.IsGluing N X) (n : ℤ) :
    M.IsGluing { N with weight := N.weight + n } { X with weight := X.weight + n } := by
  obtain ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, hw⟩ := h
  refine ⟨j₁, j₂, hj, hs, h₁, h₂, β, hβ, ?_⟩
  show X.weight + n = M.weight + (N.weight + n) - _
  rw [hw]
  ring

end Gluing

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A cobordism with the weight raised by one acts as `δ` times the cobordism.** -/
theorem HasInvariantValue.map_addWeight (hT : HasInvariantValue I D Th)
    (hδ : D / gaussSum ℂ θ (-1) ≠ 0) {X Y : Cob (cobordismLaws C)}
    (M : DecoratedCobordism X.surface Y.surface) (hM : M.IsAdmissible) (x : Th.functor.obj X) :
    Th.functor.map (Cob.homMk (S := X) (T := Y) { M with weight := M.weight + 1 } hM) x =
      (D / gaussSum ℂ θ (-1)) • Th.functor.map (Cob.homMk (S := X) (T := Y) M hM) x := by
  obtain ⟨Z, hZ, hval⟩ := hT.exists_value_homMk
  have hx := (Th.span X).ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨W, hW, rfl⟩ := Cob.exists_homMk f
    show Th.functor.map _ (Th.vector _) = _ • Th.functor.map _ (Th.vector _)
    rw [Th.map_vector, Th.map_vector]
    refine sub_eq_zero.1 (Th.separates Y _ fun k => ?_)
    obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk k
    let V := Cob.glue ⟨W, hW⟩ ⟨M, hM⟩
    let Q := Cob.glue V ⟨N, hN⟩
    have hV : W.IsGluing M V.1 := Cob.isGluing_glue ⟨W, hW⟩ ⟨M, hM⟩
    have hQ : V.1.IsGluing N Q.1 := Cob.isGluing_glue V ⟨N, hN⟩
    rw [map_sub, map_smul, Th.map_vector, Th.map_vector, Cob.homMk_comp hW hM V.2 hV,
      Cob.homMk_comp V.2 hN Q.2 hQ,
      Cob.homMk_comp (M := W) (N := { M with weight := M.weight + 1 })
        (X := { V.1 with weight := V.1.weight + 1 }) hW hM V.2 (isGluing_addWeight_right hV 1),
      Cob.homMk_comp (M := { V.1 with weight := V.1.weight + 1 }) (N := N)
        (X := { Q.1 with weight := Q.1.weight + 1 }) V.2 hN Q.2 (isGluing_addWeight_left hQ 1),
      Th.vector_closed, Th.vector_closed, smul_smul, ← sub_smul]
    refine smul_eq_zero_of_left (sub_eq_zero.2 ?_) _
    refine (hval _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (hval _ _)).symm
    rw [hZ.parts, hZ.parts, zpow_add_one₀ hδ]
    show (D / gaussSum ℂ θ (-1)) ^ Q.1.weight * (D / gaussSum ℂ θ (-1)) * _ = _
    rw [mul_comm ((D / gaussSum ℂ θ (-1)) ^ Q.1.weight), mul_assoc]
    rfl
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, smul_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A morphism of extended surfaces with the weight raised by one acts as `δ` times the
morphism.** -/
theorem HasInvariantValue.spaceMap_addWeight (hT : HasInvariantValue I D Th)
    (hδ : D / gaussSum ℂ θ (-1) ≠ 0) {S T : ParametrizedSurface} (f : Morphism S T)
    (l : T.index → TensorCat.SimpleClass C) (x : Th.space S fun i => l (f.perm i)) :
    Th.spaceMap { f with weight := f.weight + 1 } l x =
      (D / gaussSum ℂ θ (-1)) • Th.spaceMap f l x := by
  obtain ⟨h, hh⟩ := Quot.exists_rep f.isotopyClass
  obtain ⟨d, A, hd, hA⟩ := exists_cylinder_represents (model S) (model T) h f.weight
    fun i => (l i).out
  have hA' : IsWeightedCylinder { A with weight := A.weight + 1 } d (f.weight + 1) :=
    ⟨hA.1, congrArg (· + 1) hA.2⟩
  rw [GraphTheory.spaceMap_apply, GraphTheory.spaceMap_apply,
    cylinderMor_eq_homMk f _ hh hd hA,
    cylinderMor_eq_homMk (f := { f with weight := f.weight + 1 }) (h := h) (l := fun i => (l i).out)
      hh hd hA']
  exact hT.map_addWeight hδ (X := labelObj S fun i => l (f.perm i)) (Y := labelObj T l) A
    hA.isAdmissible x

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The same for the endomorphisms of a surface with one circle. -/
theorem HasInvariantValue.endMap_addWeight (hT : HasInvariantValue I D Th)
    (hδ : D / gaussSum ℂ θ (-1) ≠ 0) {T : ParametrizedSurface} [Subsingleton T.index]
    (f : Morphism T T) (l : T.index → TensorCat.SimpleClass C) (x : Th.space T l) :
    endMap (fun {_ _} => Th.spaceMap) { f with weight := f.weight + 1 } l x =
      (D / gaussSum ℂ θ (-1)) • endMap (fun {_ _} => Th.spaceMap) f l x :=
  hT.spaceMap_addWeight hδ f l _

end BordismPresentation.ModularFunctor

end
