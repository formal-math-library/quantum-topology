/-
Stable submodules of a representation of a group functor, as representations.
-/
import Canon.Lemmas.Links2.GroupFunctor.StableEnd
import Canon.Published2.GroupFunctor.Rep

/-!
# Stable submodules

Let `V` be a representation of a group functor `G` over a commutative ring `k`.  A submodule `N` of
`V` is stable if every point `g` of `G(R)` maps the image of `R ⊗ N` in `R ⊗ V` into itself.  If
`R ⊗ N` embeds in `R ⊗ V` for every `R`, as it does when `k` is a field, then a stable submodule is
a representation of `G` for itself.

## Main definitions

* `Published2.GroupFunctor.Rep.IsStable V N`: the submodule `N` of `V` is stable.
* `Published2.GroupFunctor.Rep.subrep`: the subrepresentation on a stable submodule.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V : Rep G)

/-- A submodule `N` of a representation `V` of `G` is **stable** if for every commutative
`k`-algebra `R` every point of `G(R)` maps the image of `R ⊗ N` in `R ⊗ V` into itself.

See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397; Etingof et al., Introduction to
representation theory, arXiv:0901.0827, Definition 1.11 -/
def IsStable (N : Submodule k V) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R), ∀ x ∈ N.baseChange R, V.act R g x ∈ N.baseChange R

variable {V} {N : Submodule k V}

/-- A submodule `N` is stable if the points map the elements `1 ⊗ v` with `v` in `N` into the image
of `R ⊗ N`. -/
theorem isStable_of_one_tmul (h : ∀ (R : CommAlgCat.{u} k) (g : G.obj R), ∀ v ∈ N,
    V.act R g (1 ⊗ₜ v) ∈ N.baseChange R) : V.IsStable N := fun R g => by
  have h' : N.baseChange R ≤ (N.baseChange R).comap (V.act R g) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le, ← Submodule.baseChange_eq_span]
    rintro _ ⟨v, hv, rfl⟩
    exact h R g v hv
  exact h'

theorem IsStable.act_mem_range (hN : V.IsStable N) (R : CommAlgCat.{u} k) (g : G.obj R)
    (x : R ⊗[k] N) :
    V.act R g (N.subtype.baseChange R x) ∈ LinearMap.range (N.subtype.baseChange R) :=
  hN R g _ ⟨x, rfl⟩

/-- The **subrepresentation** on a stable submodule `N` of a representation `V`: a point of `G(R)`
acts on `R ⊗ N` as on its image in `R ⊗ V`.  This needs `R ⊗ N` to embed in `R ⊗ V`, which always
holds over a field.

See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397; Etingof et al., Introduction to
representation theory, arXiv:0901.0827, Definition 1.11 -/
def subrep (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R)) : Rep G where
  carrier := N
  ρ := representationOfEnd
    (fun R => stableEnd (V.act R) (N.subtype.baseChange R) (hi R) (hN.act_mem_range R))
    fun {R S} φ g v => hi S (by
      rw [apply_stableEnd, LinearMap.baseChange_tmul, act_map, ← LinearMap.rTensor_baseChange,
        apply_stableEnd, LinearMap.baseChange_tmul])

end Published2.GroupFunctor.Rep
