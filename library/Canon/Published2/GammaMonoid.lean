/-
The Γ-set and the Γ-space of a commutative monoid.
-/
import Canon.HigherCat.Gamma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.MonCat.Basic

/-!
# The Γ-objects of a commutative monoid

A commutative monoid `M` gives a functor on Segal's category `Γ`: the value at the finite pointed
set `⟨m⟩` is `M ^ m`, and a pointed map adds up the entries over each of its fibres.  A simplicial
commutative monoid gives a Γ-space in the same way, one degree at a time.

## Main definitions

* `Published2.GammaMonoid.gammaSet`: the Γ-set of a commutative monoid.
* `Published2.GammaMonoid.gammaSpace`: the Γ-space of a simplicial commutative monoid.
* `Published2.GammaMonoid.gammaObject n`: a commutative monoid as a Γ-object in n-uple simplicial
  spaces, that is, as a symmetric monoidal category with only identity morphisms.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GammaMonoid

/-- Summing over the fibres of the identity does nothing. -/
private theorem sum_fibre_id {M : Type u} [AddCommMonoid M] {m : ℕ} (a : Fin m → M) (j : Fin m) :
    (∑ i with Fin.succ i = j.succ, a i) = a j := by
  simp [Finset.sum_filter, Fin.succ_inj]

/-- Summing over the fibres of a composite of pointed maps is summing twice. -/
private theorem sum_fibre_comp {M : Type u} [AddCommMonoid M] {m k l : ℕ}
    (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1)) (hg : g 0 = 0) (a : Fin m → M)
    (j : Fin l) : (∑ i with g (f i.succ) = j.succ, a i) =
      ∑ t with g (Fin.succ t) = j.succ, ∑ i with f i.succ = t.succ, a i := by
  rw [Finset.sum_comm' (t' := {i | g (f i.succ) = j.succ}) (s' := fun i => {t | f i.succ = t.succ})
    fun t i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.2 ▸ h.1⟩, fun h => ⟨h.1 ▸ h.2, h.1⟩⟩]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 fun h : f i.succ = 0 =>
    Fin.succ_ne_zero j ((Finset.mem_filter.1 hi).2.symm.trans ((congrArg g h).trans hg))
  simp only [← ht, Fin.succ_inj, Finset.sum_filter, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The **Γ-set of a commutative monoid** `M`, functorial in `M`.  Its value at the finite pointed
set `⟨m⟩` is the set of the `m`-tuples `(a₁, …, aₘ)` of elements of `M`.  A pointed map `f` from
`⟨m⟩` to `⟨k⟩` sends such a tuple to the `k`-tuple whose entry at `j` is the sum of the `aᵢ` with
`f i = j`; the entries that `f` sends to the base point are dropped.  A homomorphism of monoids is
applied to every entry.

See more: schwede-symmetric-spectra p.167 ; schwede-global-homotopy-theory p.532
Convention: the element `i` of `⟨m⟩`, `1 ≤ i ≤ m`, has the index `i - 1` in a tuple. -/
def gammaSet : AddCommMonCat.{u} ⥤ SegalGamma ⥤ Type u where
  obj M :=
    { obj := fun m => Fin m → M
      map := fun f => ↾fun a j => ∑ i with f.hom.toFun i.succ = j.succ, a i
      map_id := fun m => by
        ext a j
        exact sum_fibre_id a j
      map_comp := fun f g => by
        ext a j
        exact sum_fibre_comp f.hom.toFun g.hom.toFun g.hom.map_point a j }
  map φ :=
    { app := fun m => ↾fun a => φ.hom ∘ a
      naturality := fun m k f => by
        ext a j
        exact map_sum φ.hom a {i | f.hom.toFun i.succ = j.succ} }

/-- The **Γ-space of a simplicial commutative monoid** `A`, functorial in `A`.  Its value at `⟨m⟩`
is the simplicial set `A ^ m`, whose simplices of degree `d` are the `m`-tuples of elements of the
monoid `A_d`; the pointed maps act in each degree as on the Γ-set of `A_d`.

See more: standard textbooks -/
def gammaSpace : SimplicialObject AddCommMonCat.{u} ⥤ SegalGamma ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj gammaSet ⋙ flipFunctor _ _ _

/-- A commutative monoid `M` as a symmetric monoidal category with only identity morphisms, in
the form of a **Γ-object in n-uple simplicial spaces**, functorial in `M`.  The value at `⟨m⟩` is
the same discrete space at every multi-index: the set of the `m`-tuples of elements of `M`, on
which the pointed maps act as on the Γ-set of `M`.

See more: schwede-symmetric-spectra p.166 ; schwede-symmetric-spectra p.167
Convention: the source has the Γ-category whose values are the categories with the `m`-tuples as objects and only identity morphisms; its nerve is the case `n = 1` here, and for other `n` all structure maps are identities too. -/
def gammaObject (n : ℕ) : AddCommMonCat.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  gammaSet ⋙ (Functor.whiskeringRight _ _ _).obj
    (SimplicialObject.const (Type u) ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ)

end Published2.GammaMonoid
