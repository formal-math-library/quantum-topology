import Canon.Lemmas.HigherCat.GammaOfFun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The wedge of finite pointed sets

The wedge of finitely many pointed sets is their disjoint union with the base points identified;
it is their coproduct.  In Segal's category `Γ`, which has one pointed set `⟨m⟩ = {0, …, m}` for
each natural number `m`, the wedge of `⟨m_1⟩, …, ⟨m_k⟩` is `⟨m_1 + ⋯ + m_k⟩`: the elements of
`⟨m_1⟩` other than the base point come first, then those of `⟨m_2⟩`, and so on.

## Main definitions

* `Published2.SegalGamma.wedge k`: the wedge of `k` objects of `Γ`, as a functor.

The inclusions of the members and the universal property are in
`Canon.Lemmas.Links2.SegalGamma.Wedge`.
-/

open CategoryTheory HigherCat

namespace Published2.SegalGamma

/-- The **wedge** of `k` finite pointed sets, as a functor from the families of `k` objects of
Segal's category `Γ` to `Γ`.  The wedge of `⟨m_1⟩, …, ⟨m_k⟩` is the finite pointed set
`⟨m_1 + ⋯ + m_k⟩`: its elements other than the base point stand for the pairs `(i, x)` of an index
`i` and an element `x` of `⟨m_i⟩` other than the base point.  A family of pointed maps `f_i` from
`⟨m_i⟩` to `⟨n_i⟩` goes to the pointed map that sends `(i, x)` to `(i, f_i x)` if `f_i x` is not the
base point, and to the base point otherwise.

See more: standard textbooks
Convention: `Γ` has one object `⟨m⟩` for each natural number `m`; in the wedge the pairs `(i, x)` are numbered in lexicographic order, so the elements of the first member come first. -/
def wedge (k : ℕ) : (Fin k → SegalGamma) ⥤ SegalGamma where
  obj m := (∑ i, m i : ℕ)
  map {m n} f := SegalGamma.ofFun fun x =>
    let p : Σ i, Fin (m i) := finSigmaFinEquiv.symm x
    Fin.cases 0 (fun y : Fin (n p.1) => (finSigmaFinEquiv (n := n) ⟨p.1, y⟩).succ)
      ((f p.1).hom.toFun p.2.succ)
  map_id m := SegalGamma.hom_ext (Fin.cases rfl fun x =>
    congrArg Fin.succ ((finSigmaFinEquiv (n := m)).apply_symm_apply x))
  map_comp {m n p} f g := SegalGamma.hom_ext (Fin.cases rfl fun x => by
    let v (q : Σ i, Fin (n i)) : Fin (Nat.succ (∑ i, p i)) :=
      Fin.cases 0 (fun y => (finSigmaFinEquiv (n := p) ⟨q.1, y⟩).succ)
        ((g q.1).hom.toFun q.2.succ)
    have h (i : Fin k) (z : Fin (Nat.succ (n i))) :
        (Fin.cases 0 (fun y => (finSigmaFinEquiv (n := p) ⟨i, y⟩).succ) ((g i).hom.toFun z) :
          Fin (Nat.succ (∑ i, p i))) =
          Fin.cases 0 (fun y => v (finSigmaFinEquiv.symm y))
            (Fin.cases 0 (fun y => (finSigmaFinEquiv (n := n) ⟨i, y⟩).succ) z :
              Fin (Nat.succ (∑ i, n i))) := by
      refine z.cases ?_ fun y => ?_
      · exact congrArg _ (g i).hom.map_point
      · exact congrArg v ((finSigmaFinEquiv (n := n)).symm_apply_apply ⟨i, y⟩).symm
    exact h _ _)

end Published2.SegalGamma
