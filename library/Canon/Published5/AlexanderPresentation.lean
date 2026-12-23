/-
The presentation of the Alexander module of a group that Fox calculus reads off a presentation of
the group.
-/
import Canon.Alexander.FoxCalculus
import Canon.Alexander.GroupRing
import Canon.Alexander.Module
import Canon.Lemmas.Published5.CrossedPresentation
import Mathlib.Algebra.Module.Presentation.Basic

/-!
# The Alexander module presented by Fox derivatives

Let `G` be a group with generators `x_j` and relators `r_i`, and let `φ` be a homomorphism of `G`
onto the infinite cyclic group `⟨t⟩`.  The matrix of the Fox derivatives of the relators, read in
`ℤ[t, t⁻¹]` along `φ`, presents the sum of the Alexander module of `(G, φ)` and a free module of
rank one.  One further relation removes the free summand: the row of the Fox derivatives of any
word `w` that `φ` sends to `t`.  When `w` is a generator, this deletes its column.

## Main definitions

* `Published5.foxDifferential ψ f`: the row of the Fox derivatives of `f`, read in `ℤ[t, t⁻¹]`.
* `Published5.foxPresentation r e φ hφ w hw`: the presentation of the Alexander module of `(G, φ)`
  by the rows of the relators and of `w`.
-/

open LaurentPolynomial

namespace Published5

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The Fox derivatives of an element `f` of a free group with respect to its generators, read in
`ℤ[t, t⁻¹]` along a homomorphism `ψ` of the free group to `⟨t⟩`: the coefficients of a linear
combination of elements that are indexed like the generators. -/
noncomputable def foxDifferential (ψ : FreeGroup α →* Multiplicative ℤ) (f : FreeGroup α) :
    α →₀ ℤ[T;T⁻¹] :=
  Finsupp.equivFunOnFinite.symm fun j =>
    Alexander.groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) f))

/-- The linear relations over `ℤ[t, t⁻¹]` whose coefficients are the Fox derivatives of the
relators `r i` and of one further word `w`, read in `ℤ[t, t⁻¹]` along `ψ`. -/
noncomputable def foxRelations (r : ι → FreeGroup α) (w : FreeGroup α)
    (ψ : FreeGroup α →* Multiplicative ℤ) : Module.Relations ℤ[T;T⁻¹] where
  G := α
  R := Option ι
  relation i := foxDifferential ψ (i.elim w r)

/-- The Fox differential of a product. -/
theorem foxDifferential_mul (ψ : FreeGroup α →* Multiplicative ℤ) (u v : FreeGroup α) :
    foxDifferential ψ (u * v) =
      foxDifferential ψ u + (T (ψ u).toAdd : ℤ[T;T⁻¹]) • foxDifferential ψ v :=
  Finsupp.ext (congrFun (Alexander.laurentRow_mul ψ u v))

/-- The Fox differential of a generator. -/
theorem foxDifferential_of (ψ : FreeGroup α →* Multiplicative ℤ) (a : α) :
    foxDifferential ψ (FreeGroup.of a) = Finsupp.single a 1 := by
  ext1 j
  rw [Finsupp.single_eq_pi_single]
  exact congrFun (Alexander.laurentRow_of ψ a) j

variable {G : Type*} [Group G] (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
  (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (w : FreeGroup α)
  (hw : φ (e (PresentedGroup.mk _ w)) = Multiplicative.ofAdd 1)

/-- The class in the Alexander module of `(G, φ)` of `f * w ^ (-φ f)`, for an element `f` of the
free group, is the combination of these classes for the generators with the Fox derivatives of `f`
as coefficients. -/
theorem linearCombination_foxDifferential (f : FreeGroup α) :
    Finsupp.linearCombination ℤ[T;T⁻¹]
        (fun j => Alexander.crossClass φ hφ _ hw (e (PresentedGroup.of j)))
        (foxDifferential (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk _))) f) =
      Alexander.crossClass φ hφ _ hw (e (PresentedGroup.mk _ f)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine (crossedHom_eq_sum_laurentRow (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk _)))
    (fun f => Alexander.crossClass φ hφ _ hw (e (PresentedGroup.mk _ f))) (fun u v => ?_) f).symm
  rw [map_mul, map_mul, Alexander.crossClass_mul]
  rfl

/-- The elements of the Alexander module of `(G, φ)` that satisfy the relations of the Fox
derivatives: to the generator `x_j` belongs the class of `x_j * w ^ (-φ x_j)`, which lies in the
kernel of `φ`. -/
noncomputable def foxSolution :
    (foxRelations r w (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk _)))).Solution
      (Alexander.Module φ hφ) where
  var j := Alexander.crossClass φ hφ _ hw (e (PresentedGroup.of j))
  linearCombination_var_relation i := by
    refine (linearCombination_foxDifferential r e φ hφ w hw (i.elim w r)).trans ?_
    cases i with
    | none => exact Alexander.crossClass_self φ hφ _ hw
    | some i =>
      change Alexander.crossClass φ hφ _ hw (e (PresentedGroup.mk _ (r i))) = 0
      rw [PresentedGroup.one_of_mem (Set.mem_range_self i), map_one]
      exact Alexander.crossClass_of_mem_ker φ hφ _ hw 1

/-- The relations of the Fox derivatives define the Alexander module. -/
theorem foxSolution_isPresentation : (foxSolution r e φ hφ w hw).IsPresentation := by
  let ψ := φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))
  let q : (α →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (foxRelations r w ψ).Quotient :=
    (foxRelations r w ψ).toQuotient
  obtain ⟨L, hL⟩ := exists_linearMap_crossClass_eq e φ hφ hw (fun f => q (foxDifferential ψ f))
    (fun u v => by rw [foxDifferential_mul, map_add, map_smul]; rfl)
    (fun i => (foxRelations r w ψ).toQuotient_relation (some i))
    ((foxRelations r w ψ).toQuotient_relation none)
  refine ⟨Function.LeftInverse.injective (g := L) (DFunLike.congr_fun (f := L.comp
    (foxSolution r e φ hφ w hw).fromQuotient) (g := LinearMap.id) ?_), fun x => ?_⟩
  · ext j
    change L ((foxSolution r e φ hφ w hw).π (Finsupp.single j 1)) = q (Finsupp.single j 1)
    rw [(foxSolution r e φ hφ w hw).π_single, ← foxDifferential_of ψ j]
    exact hL (FreeGroup.of j)
  · induction x using Alexander.Module.induction_on with
    | h k =>
      obtain ⟨p, hp⟩ := e.surjective k
      obtain ⟨f, rfl⟩ := PresentedGroup.mk_surjective _ p
      refine ⟨q (foxDifferential ψ f),
        (linearCombination_foxDifferential r e φ hφ w hw f).trans ?_⟩
      rw [hp, Alexander.crossClass_of_mem_ker]

/-- The **presentation of the Alexander module by Fox derivatives**.  Let the group `G` be
presented by finitely many generators `x_j` and the relators `r i`, let `φ` be a homomorphism of
`G` onto the infinite cyclic group `⟨t⟩`, and let `w` be a word in the generators that `φ` sends
to `t`.  The Alexander module of `(G, φ)` is then presented over `ℤ[t, t⁻¹]` by one generator for
each `x_j`, namely the class of `x_j * w ^ (-φ x_j)`, and by the following relations: the row of
the Fox derivatives of each relator, and the row of the Fox derivatives of `w`, all read in
`ℤ[t, t⁻¹]` along `φ`.

Original citation: Crowell, Fox, Introduction to Knot Theory.
See more: Dimca, Papadima, Suciu, Alexander polynomials: essential variables and multiplicities,
arXiv:0706.2499; Kulikov, Alexander modules of irreducible C-groups, arXiv:math/0603165, Proposition
3.5
Convention: `G` is any group with a presentation on finitely many generators and `φ` any homomorphism onto `⟨t⟩`, not only the abelianisation of a knot group; the derivatives are Fox's left derivatives, and `t` sends the class of `k` to the class of `g * k * g⁻¹`, for `φ g = t`. -/
noncomputable def foxPresentation : Module.Presentation ℤ[T;T⁻¹] (Alexander.Module φ hφ) where
  toRelations := foxRelations r w (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk _)))
  toSolution := foxSolution r e φ hφ w hw
  toIsPresentation := foxSolution_isPresentation r e φ hφ w hw

end Published5
