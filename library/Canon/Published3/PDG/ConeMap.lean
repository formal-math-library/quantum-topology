import Canon.Algebra.PDG.Cone

/-!
# The morphism between two cones

A commutative square of morphisms of p-DG modules induces a morphism between the cones of its two
parallel sides.

## Main definition

* `Published3.PDG.coneMap a b h`: the morphism `cone u ⟶ cone u'` for `u ≫ b = a ≫ u'`.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : PDG.Alg k p δ}
  {M N M' N' : PDG.Mod A}

/-- The **morphism of cones** of a commutative square of p-DG modules: for `u : M ⟶ N`,
`u' : M' ⟶ N'`, `a : M ⟶ M'` and `b : N ⟶ N'` with `u ≫ b = a ≫ u'`, the morphism
`cone u ⟶ cone u'` of the push-outs that is `b` on `N` and `∂ⁱ ⊗ m ↦ ∂ⁱ ⊗ a m` on `H ⊗ M`.

See more: standard textbooks -/
def coneMap {u : M ⟶ N} {u' : M' ⟶ N'} (a : M ⟶ M') (b : N ⟶ N') (h : u ≫ b = a ≫ u') :
    PDG.Mod.cone u ⟶ PDG.Mod.cone u' where
  toLinearMap := b.toLinearMap.prodMap (a.toLinearMap.compLeft (Fin (p - 1)))
  map_mem e x hx := Submodule.mem_prod.2 ⟨b.map_mem e _ (Submodule.mem_prod.1 hx).1,
    Submodule.mem_pi.2 fun i hi =>
      a.map_mem _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 i hi)⟩
  map_d x := by
    have hu : ∀ m, b.toLinearMap (u.toLinearMap m) = u'.toLinearMap (a.toLinearMap m) := fun m =>
      LinearMap.congr_fun (congrArg PDG.Mod.Hom.toLinearMap h) m
    refine Prod.ext ?_ (funext fun i => ?_)
    · change b.toLinearMap (N.d x.1 + ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then
          u.toLinearMap (x.2 i) else 0) = N'.d (b.toLinearMap x.1) + ∑ i : Fin (p - 1),
          if i.val + 1 = p - 1 then u'.toLinearMap (a.toLinearMap (x.2 i)) else 0
      simp only [map_add, b.map_d, map_sum, apply_ite b.toLinearMap, hu, map_zero]
    · change a.toLinearMap (M.d (x.2 i) + if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) =
        M'.d (a.toLinearMap (x.2 i)) +
          if _ : (i : ℕ) = 0 then 0 else a.toLinearMap (x.2 ⟨i - 1, by omega⟩)
      rw [map_add, a.map_d]
      split_ifs <;> simp

end Published3.PDG
