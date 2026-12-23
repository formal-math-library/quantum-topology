import Canon.Published3.Hopf.SmashProduct
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The group algebra of a split extension

Let the group `G` be a split extension of a group `Q` by a group `N`, so that every element of `G`
is the product of an element of `N` and one of `Q` in just one way, and `Q` acts on `N` by
conjugation.  The group algebra of `G` is then the smash product of the group algebra of `N` with
the group `Q`.

## Main definition

* `Published3.SmashProduct.wreath`: this smash product for the regular wreath product of `D` and
  `Q`, a case of the smash product `Published3.SmashProduct.ofSplit` of any split extension.
-/

open MonoidAlgebra

namespace Published3.SmashProduct

variable (k : Type*) [CommRing k] {N Q G : Type*} [Group N] [Group Q] [Group G]

/-- The action of a group on the group algebra of `N` that comes from an action on `N`. -/
noncomputable def groupAlgebraAction (φ : Q →* MulAut N) : Q →* (k[N] →ₐc[k] k[N]) where
  toFun q := mapDomainBialgHom k (φ q).toMonoidHom
  map_one' := BialgHom.ext fun x => by
    rw [map_one]
    exact DFunLike.congr_fun (mapDomainBialgHom_id (R := k) (M := N)) x
  map_mul' p q := BialgHom.ext fun x => by
    rw [map_mul]
    exact DFunLike.congr_fun (mapDomainBialgHom_comp (R := k) (φ p).toMonoidHom (φ q).toMonoidHom) x

/-- The group-like elements of the group algebra of `G` that come from a homomorphism to `G`. -/
noncomputable def groupAlgebraElt (s : Q →* G) : Q →* GroupLike k k[G] where
  toFun q := ⟨of k G (s q), isGroupLikeElem_of _⟩
  map_one' := GroupLike.val_injective (by rw [map_one]; exact map_one _)
  map_mul' p q := GroupLike.val_injective (by simp)

private theorem coe_groupAlgebraElt (s : Q →* G) (q : Q) :
    (groupAlgebraElt k s q : k[G]) = single (s q) 1 := rfl

private theorem groupAlgebraElt_mul (φ : Q →* MulAut N) (i : N →* G) (s : Q →* G)
    (h : ∀ q n, s q * i n = i (φ q n) * s q) (q : Q) (x : k[N]) :
    (groupAlgebraElt k s q : k[G]) * mapDomainBialgHom k i x =
      mapDomainBialgHom k i (groupAlgebraAction k φ q x) * groupAlgebraElt k s q := by
  have h1 (n : N) (r : k) : groupAlgebraAction k φ q (single n r) = single (φ q n) r :=
    mapDomainBialgHom_single _ _ _
  rw [coe_groupAlgebraElt]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | single n r =>
    rw [h1, mapDomainBialgHom_single, mapDomainBialgHom_single, single_mul_single,
      single_mul_single, h, one_mul, mul_one]

private theorem bijective_coeff_sum (i : N →* G) (s : Q →* G)
    (hb : Function.Bijective fun p : Q × N => i p.2 * s p.1) :
    Function.Bijective fun f : Q →₀ k[N] =>
      f.sum fun q x => mapDomainBialgHom k i x * (groupAlgebraElt k s q : k[G]) := by
  let e : (Q →₀ k[N]) ≃ₗ[k] k[G] :=
    (Finsupp.mapRange.linearEquiv (coeffLinearEquiv k)).trans
      ((Finsupp.curryLinearEquiv k).symm.trans
        ((Finsupp.domLCongr (Equiv.ofBijective _ hb)).trans (coeffLinearEquiv k).symm))
  have he : (fun f : Q →₀ k[N] =>
      f.sum fun q x => mapDomainBialgHom k i x * (groupAlgebraElt k s q : k[G])) = e := by
    funext f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, ← hf, ← hg, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    | single q x =>
      rw [Finsupp.sum_single_index (by simp), coe_groupAlgebraElt]
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, ← hx, ← hy, add_mul]
      | single n r =>
        rw [mapDomainBialgHom_single, single_mul_single, mul_one]
        ext g
        simp [e]
  exact he ▸ e.bijective

/-- The group algebra of a **split extension** `G` of `Q` by `N` as the smash product of the group
algebra of `N` with the group `Q`.  The extension is given by homomorphisms `i : N → G` and
`s : Q → G` for which every element of `G` is a product `i n * s q` in just one way; the group `Q`
acts on `N` by conjugation in `G`. -/
noncomputable def ofSplit (φ : Q →* MulAut N) (i : N →* G) (s : Q →* G)
    (h : ∀ q n, s q * i n = i (φ q n) * s q)
    (hb : Function.Bijective fun p : Q × N => i p.2 * s p.1) : SmashProduct k k[N] k[G] Q where
  action := groupAlgebraAction k φ
  incl := mapDomainBialgHom k i
  elt := groupAlgebraElt k s
  elt_mul_incl := groupAlgebraElt_mul k φ i s h
  bijective_sum := bijective_coeff_sum k i s hb

/-- The group algebra of the **direct product** `N × Q` as the smash product of the group algebra of
`N` with the group `Q`, which acts trivially. -/
noncomputable def prod : SmashProduct k k[N] k[N × Q] Q :=
  ofSplit k 1 (.inl N Q) (.inr N Q) (fun q n => by simp)
    ⟨fun p q h => by simpa [Prod.ext_iff, and_comm] using h, fun p => ⟨(p.2, p.1), by simp⟩⟩

variable {D : Type*} [Group D]

/-- The group algebra of the **regular wreath product** of `D` and `Q` as the smash product of the
group algebra of the functions `Q → D` with the group `Q`, which acts by translation of the
argument: `(q f) x = f (q⁻¹ x)`.

See more: standard textbooks -/
noncomputable def wreath : SmashProduct k k[Q → D] k[D ≀ᵣ Q] Q :=
  ofSplit k mulAutArrow
    { toFun f := ⟨f, 1⟩
      map_one' := rfl
      map_mul' f g := by ext <;> simp }
    RegularWreathProduct.inl
    (fun q f => by
      ext
      · simp
        rfl
      · simp)
    ⟨fun p q h => by simpa [RegularWreathProduct.ext_iff, Prod.ext_iff, and_comm] using h,
      fun p => ⟨(p.2, p.1), by ext <;> simp⟩⟩

end Published3.SmashProduct
