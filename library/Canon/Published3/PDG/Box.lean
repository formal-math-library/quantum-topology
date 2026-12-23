import Canon.Published3.PDG.BoxMap

/-!
# The exterior tensor product of p-DG modules as a bifunctor

The exterior tensor product `M ⊠ N` of p-DG modules over two p-DG algebras `A` and `B` is functorial
in both modules.

## Main definitions

* `Published3.PDG.box A B`: the exterior tensor product as a bifunctor on p-DG modules.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}

/-- The exterior tensor product of identities is the identity. -/
theorem boxMap_id (M : PDG.Mod A) (N : PDG.Mod B) : boxMap (𝟙 M) (𝟙 N) = 𝟙 (M.box N) :=
  PDG.Mod.Hom.ext <| LinearMap.ext fun t =>
    (LinearMap.congr_fun (TensorProduct.map_id (R := k) (M := M.carrier) (N := N.carrier)) t :)

/-- The exterior tensor product of composites is the composite of exterior tensor products. -/
theorem boxMap_comp {M M' M'' : PDG.Mod A} {N N' N'' : PDG.Mod B} (f : M ⟶ M') (f' : M' ⟶ M'')
    (g : N ⟶ N') (g' : N' ⟶ N'') : boxMap (f ≫ f') (g ≫ g') = boxMap f g ≫ boxMap f' g' :=
  PDG.Mod.Hom.ext <| LinearMap.ext fun t =>
    (LinearMap.congr_fun (TensorProduct.map_comp (f'.toLinearMap.restrictScalars k)
      (g'.toLinearMap.restrictScalars k) (f.toLinearMap.restrictScalars k)
      (g.toLinearMap.restrictScalars k)) t :)

variable (A B) in
/-- The exterior tensor product of p-DG modules as a functor of both modules: it sends `M` and `N`
to the p-DG module `M ⊠ N` over `A ⊗ B`, and the morphisms `f` and `g` to `f ⊠ g`.

See more: khovanov-qi-approach-categorification-some p.52
Convention: any two p-DG algebras `A` and `B` in place of the nilHecke algebras of the source. -/
def box : PDG.Mod A ⥤ PDG.Mod B ⥤ PDG.Mod (PDG.Alg.tensor A B) where
  obj M :=
    { obj := fun N => M.box N
      map := fun g => boxMap (𝟙 M) g
      map_id := fun N => boxMap_id M N
      map_comp := fun g g' => boxMap_comp (𝟙 M) (𝟙 M) g g' }
  map f :=
    { app := fun N => boxMap f (𝟙 N)
      naturality := fun N N' g =>
        (boxMap_comp (𝟙 _) f g (𝟙 N')).symm.trans (boxMap_comp f (𝟙 _) (𝟙 N) g) }
  map_id M := NatTrans.ext <| funext fun N => boxMap_id M N
  map_comp f f' := NatTrans.ext <| funext fun N => boxMap_comp f f' (𝟙 N) (𝟙 N)

end Published3.PDG
