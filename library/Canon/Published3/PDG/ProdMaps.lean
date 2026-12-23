import Canon.Published3.PDG.Prod

/-!
# The projections and injections of a direct sum of p-DG modules

The direct sum of two p-DG modules is their product with the two projections, and their coproduct
with the two injections.

## Main definitions

* `Published3.PDG.prodFst M N`, `Published3.PDG.prodSnd M N`: the projections of `M ⊕ N`.
* `Published3.PDG.prodInl M N`, `Published3.PDG.prodInr M N`: the injections into `M ⊕ N`.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ}

/-- The first projection `M ⊕ N → M`, `(m, n) ↦ m`, of the direct sum of two p-DG modules.

See more: standard notion (direct sum of two p-DG modules) -/
def prodFst (M N : PDG.Mod A) : prod M N ⟶ M where
  toLinearMap := LinearMap.fst A.carrier M.carrier N.carrier
  map_mem _ _ hx := hx.1
  map_d _ := rfl

/-- The second projection `M ⊕ N → N`, `(m, n) ↦ n`, of the direct sum of two p-DG modules.

See more: standard notion (direct sum of two p-DG modules) -/
def prodSnd (M N : PDG.Mod A) : prod M N ⟶ N where
  toLinearMap := LinearMap.snd A.carrier M.carrier N.carrier
  map_mem _ _ hx := hx.2
  map_d _ := rfl

/-- The first injection `M → M ⊕ N`, `m ↦ (m, 0)`, into the direct sum of two p-DG modules.

See more: standard notion (direct sum of two p-DG modules) -/
def prodInl (M N : PDG.Mod A) : M ⟶ prod M N where
  toLinearMap := LinearMap.inl A.carrier M.carrier N.carrier
  map_mem _ _ hm := ⟨hm, zero_mem _⟩
  map_d _ := Prod.ext rfl (map_zero N.d).symm

/-- The second injection `N → M ⊕ N`, `n ↦ (0, n)`, into the direct sum of two p-DG modules.

See more: standard notion (direct sum of two p-DG modules) -/
def prodInr (M N : PDG.Mod A) : N ⟶ prod M N where
  toLinearMap := LinearMap.inr A.carrier M.carrier N.carrier
  map_mem _ _ hn := ⟨zero_mem _, hn⟩
  map_d _ := Prod.ext (map_zero M.d).symm rfl

end Published3.PDG
