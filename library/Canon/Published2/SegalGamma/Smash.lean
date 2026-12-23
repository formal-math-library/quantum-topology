import Canon.HigherCat.GammaSmash
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.Links2.SegalGamma.Smash

/-!
# The smash product of finite pointed sets and its unit

The smash product of two pointed sets is their product with all pairs that contain a base point
identified.  In Segal's category `Γ`, which has one pointed set `⟨m⟩ = {0, …, m}` for each natural
number `m`, the smash product of `⟨m⟩` and `⟨k⟩` is `⟨m k⟩`.  The set `⟨1⟩` is a unit for it.

## Main definitions

* `Published2.SegalGamma.smash`: the smash product, a functor of two variables on `Γ`.
* `Published2.SegalGamma.oneSmashIso`: the left unit isomorphism from `⟨1⟩ ∧ ⟨m⟩` to `⟨m⟩`.
-/

open CategoryTheory HigherCat

namespace Published2.SegalGamma

/-- The **smash product** on Segal's category `Γ`, as a functor of two variables.  The smash product
of `⟨m⟩` and `⟨k⟩` is `⟨m k⟩`: its elements other than the base point stand for the pairs `x ∧ y` of
an element `x` of `⟨m⟩` and an element `y` of `⟨k⟩` other than the base points.  The smash product
of two pointed maps `f` and `g` sends `x ∧ y` to `f x ∧ g y`, which is the base point if `f x` or
`g y` is one.

See more: mmss-diagram-spectra p.13
See more: schwede-symmetric-spectra p.58
Convention: the pairs `x ∧ y` are numbered in lexicographic order. -/
def smash : SegalGamma × SegalGamma ⥤ SegalGamma :=
  HigherCat.SegalGamma.smash

/-- The **left unit isomorphism** of the smash product on Segal's category `Γ`: the isomorphism from
`⟨1⟩ ∧ ⟨m⟩` to `⟨m⟩`, natural in `⟨m⟩`, that sends `1 ∧ y` to `y`.

See more: mmss-diagram-spectra p.13
See more: mmss-diagram-spectra p.14 -/
def oneSmashIso : Prod.sectR (C := SegalGamma) (1 : ℕ) SegalGamma ⋙ smash ≅ 𝟭 SegalGamma :=
  NatIso.ofComponents (fun (m : ℕ) =>
    { hom := SegalGamma.ofFun (m := 1 * m) fun i => (finProdFinEquiv.symm i).2.succ
      inv := SegalGamma.ofFun (m' := 1 * m) fun y => (finProdFinEquiv ((0 : Fin 1), y)).succ
      hom_inv_id := SegalGamma.hom_ext (Fin.cases rfl fun i : Fin (1 * m) => congrArg Fin.succ <| by
        change finProdFinEquiv ((0 : Fin 1), (finProdFinEquiv.symm i).2) = i
        rw [Subsingleton.elim (0 : Fin 1) (finProdFinEquiv.symm i).1, Prod.mk.eta,
          Equiv.apply_symm_apply])
      inv_hom_id := SegalGamma.hom_ext (Fin.cases rfl fun y =>
        congrArg (fun p : Fin 1 × Fin m => p.2.succ)
          (finProdFinEquiv.symm_apply_apply ((0 : Fin 1), y))) })
    fun f => smash_map_id_comp_snd f

end Published2.SegalGamma
