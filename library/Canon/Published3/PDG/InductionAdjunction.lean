/-
Induction of p-DG modules is left adjoint to restriction.
-/
import Canon.Algebra.PDG.Induction

/-!
# Induction and restriction of p-DG modules

A morphism `φ : B → A` of p-DG algebras gives two functors between the p-DG modules over `B` and
over `A`: the tensor product `A ⊗_B -`, and the restriction, which takes `M` to `φ 1 • M` with the
action of `B` through `φ`.  The first is left adjoint to the second.

## Main definitions

* `Published3.PDG.inductionAdjunction`: the adjunction.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A B : PDG.Alg k p δ} (φ : PDG.AlgHom B A)

/-- The morphism `n ↦ 1 ⊗ n` from `N` to the restriction of `A ⊗_B N`. -/
def inductionUnit (N : PDG.Mod B) :
    N ⟶ (PDG.restrictMod φ).obj ((PDG.inductionTensor φ).obj N) :=
  have h (b : B.carrier) (n : N.carrier) :
      φ.toNonUnitalAlgHom b • (show (N.induce φ).carrier from N.inductionMk φ (1 ⊗ₜ[k] n)) =
        N.inductionMk φ (1 ⊗ₜ[k] (b • n)) :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨1, b, n, by
      show (φ.toNonUnitalAlgHom b * 1) ⊗ₜ[k] n - _ = _
      rw [mul_one, one_mul]⟩)
  { toLinearMap :=
      { toFun := fun n => ⟨N.inductionMk φ (1 ⊗ₜ[k] n), (h 1 n).trans (by rw [one_smul]; rfl)⟩
        map_add' := fun m n => Subtype.ext
          ((congrArg (N.inductionMk φ) (tmul_add 1 m n)).trans (map_add (N.inductionMk φ) _ _))
        map_smul' := fun b n => Subtype.ext (h b n).symm }
    map_mem := fun i n hn => ⟨1 ⊗ₜ[k] n, by
      simpa using Submodule.tmul_mem_tensorGrading A.isPDGAlgebra.graded.one_mem hn, rfl⟩
    map_d := fun n => Subtype.ext (congrArg (N.inductionMk φ) (by
      have h₁ : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
      show _ = A.d 1 ⊗ₜ[k] n + 1 ⊗ₜ[k] N.d n
      rw [h₁, zero_tmul, zero_add])) }

/-- The morphism `a ⊗ m ↦ a • m` from `A ⊗_B (φ 1 • M)` to `M`. -/
def inductionCounit (M : PDG.Mod A) :
    (PDG.inductionTensor φ).obj ((PDG.restrictMod φ).obj M) ⟶ M :=
  let g : A.carrier ⊗[k] (M.restrict φ).carrier →ₗ[A.carrier] M.carrier :=
    AlgebraTensorModule.lift (LinearMap.toSpanSingleton A.carrier _ (M.cut φ).subtype)
  have hg : (M.restrict φ).inductionRel φ ≤ LinearMap.ker g := Submodule.span_le.2 <| by
    rintro _ ⟨a, b, m, rfl⟩
    exact LinearMap.mem_ker.2 ((map_sub g _ _).trans
      (sub_eq_zero.2 (mul_smul a (φ.toNonUnitalAlgHom b) m.1)))
  { toLinearMap := ((M.restrict φ).inductionRel φ).liftQ g hg
    map_mem := by
      rintro i _ ⟨t, ht, rfl⟩
      refine Submodule.tensorGrading_induction (p := fun t => g t ∈ M.grading i)
        (by rw [map_zero]; exact zero_mem _)
        (by rintro _ _ rfl a ha m hm; exact M.smul_mem ha hm)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht) ht
    map_d := fun x => by
      obtain ⟨t, rfl⟩ := ((M.restrict φ).inductionRel φ).mkQ_surjective x
      show g ((M.restrict φ).inductionD t) = M.d (g t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a m => exact (map_add g _ _).trans (M.leibniz a m.1).symm
      | add s t hs ht => simp only [map_add, hs, ht] }

/-- Morphisms out of `A ⊗_B N` are equal when they agree on the classes of the `a ⊗ n`. -/
theorem induction_hom_ext {N : PDG.Mod B} {M : PDG.Mod A}
    {f g : (PDG.inductionTensor φ).obj N ⟶ M}
    (h : ∀ a n, f.toLinearMap (N.inductionMk φ (a ⊗ₜ[k] n)) =
      g.toLinearMap (N.inductionMk φ (a ⊗ₜ[k] n))) : f = g :=
  PDG.Mod.Hom.ext (Submodule.linearMap_qext _ (AlgebraTensorModule.ext h))

/-- The **adjunction between induction and restriction** of p-DG modules along a morphism
`φ : B → A` of p-DG algebras.  The morphisms `f : A ⊗_B N → M` of p-DG modules over `A` correspond
to the morphisms `N → φ 1 • M` over `B`, naturally in `N` and `M`, by `n ↦ f (1 ⊗ n)`.

See more: qi-hopfological-algebra p.38
See more: khovanov-qi-approach-categorification-some p.22
Convention: this is the tensor-hom adjunction for the bimodule `A`, on the categories of p-DG modules, where restriction takes the place of the functor of `A`-linear maps out of `A`. -/
def inductionAdjunction : PDG.inductionTensor φ ⊣ PDG.restrictMod φ where
  unit :=
    { app := inductionUnit φ
      naturality := fun _ _ _ => rfl }
  counit :=
    { app := inductionCounit φ
      naturality := fun _ _ f => induction_hom_ext φ fun a m =>
        (map_smul f.toLinearMap a m.1).symm }
  left_triangle_components N := induction_hom_ext φ fun a n =>
    congrArg (N.inductionMk φ) (by
      show (a * 1) ⊗ₜ[k] n = _
      rw [mul_one])
  right_triangle_components M := PDG.Mod.Hom.ext <| LinearMap.ext fun m =>
    Subtype.ext (one_smul A.carrier m.1)

end Published3.PDG
