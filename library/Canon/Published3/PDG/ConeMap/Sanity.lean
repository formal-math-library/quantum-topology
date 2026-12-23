import Canon.Algebra.PDG.Triangle
import Canon.Published3.PDG.ConeMap

/-!
# Tests for the morphism between two cones

* It is a morphism of standard triangles: with the given maps it commutes with the inclusion of the
  target and with the projection to the suspension of the source.
* It is functorial in the square.
* It is the only morphism of p-DG modules between the cones that is `b` on the target and takes the
  elements `1 ⊗ m` to `1 ⊗ a m`.
-/

namespace Published3.PDG.ConeMapSanity

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : PDG.Alg k p δ}
  {M N M' N' M'' N'' : PDG.Mod A}

/-- **A commutative square gives a morphism of standard triangles.** -/
theorem coneIncl_coneMap_coneProj {u : M ⟶ N} {u' : M' ⟶ N'} (a : M ⟶ M') (b : N ⟶ N')
    (h : u ≫ b = a ≫ u') :
    PDG.Mod.coneIncl u ≫ coneMap a b h = b ≫ PDG.Mod.coneIncl u' ∧
      coneMap a b h ≫ PDG.Mod.coneProj u' = PDG.Mod.coneProj u ≫ PDG.Mod.suspensionMap a :=
  ⟨PDG.Mod.hom_ext fun _ => Prod.ext rfl (funext fun _ => map_zero a.toLinearMap),
    PDG.Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (PDG.Mod.zero A).carrier) _ _) rfl⟩

/-- The identities induce the identity of a cone. -/
theorem coneMap_id : ∀ {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    {A : PDG.Alg k p δ} {M N : PDG.Mod A} (u : M ⟶ N),
    coneMap (𝟙 M) (𝟙 N) ((Category.comp_id u).trans (Category.id_comp u).symm) =
      𝟙 (PDG.Mod.cone u) :=
  fun _ => rfl

/-- A composite of squares induces the composite of the morphisms of cones. -/
theorem coneMap_comp {u : M ⟶ N} {u' : M' ⟶ N'} {u'' : M'' ⟶ N''} (a : M ⟶ M') (b : N ⟶ N')
    (h : u ≫ b = a ≫ u') (a' : M' ⟶ M'') (b' : N' ⟶ N'') (h' : u' ≫ b' = a' ≫ u'') :
    coneMap a b h ≫ coneMap a' b' h' =
      coneMap (a ≫ a') (b ≫ b') (by rw [reassoc_of% h, h', Category.assoc]) :=
  rfl

/-- The differential of the element `∂ⁱ ⊗ m` of a cone, for `i + 1 < p - 1`, is
`∂ⁱ ⊗ ∂ m + ∂ⁱ⁺¹ ⊗ m`. -/
theorem cone_d_single (u : M ⟶ N) (i : ℕ) (hi : i + 1 < p - 1) (m : M.carrier) :
    (PDG.Mod.cone u).d (0, Pi.single ⟨i, by omega⟩ m) =
      (0, Pi.single ⟨i, by omega⟩ (M.d m) + Pi.single ⟨i + 1, hi⟩ m) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · change N.d 0 + ∑ l : Fin (p - 1), (if l.val + 1 = p - 1 then
      u.toLinearMap ((Pi.single ⟨i, by omega⟩ m : Fin (p - 1) → M.carrier) l) else 0) = 0
    rw [map_zero, zero_add]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · rw [Pi.single_eq_of_ne (fun e => by rw [e] at hl; simp only at hl; omega), map_zero]
    · rfl
  · change M.d ((Pi.single ⟨i, by omega⟩ m : Fin (p - 1) → M.carrier) j) +
      (if _ : (j : ℕ) = 0 then 0 else
        (Pi.single ⟨i, by omega⟩ m : Fin (p - 1) → M.carrier) ⟨j - 1, by omega⟩) =
      (Pi.single ⟨i, by omega⟩ (M.d m) : Fin (p - 1) → M.carrier) j +
        (Pi.single ⟨i + 1, hi⟩ m : Fin (p - 1) → M.carrier) j
    congr 1
    · simp only [Pi.single_apply]
      split_ifs <;> simp
    · simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega

/-- **The morphism of cones is determined** by its values on the target and on the elements
`1 ⊗ m`, which generate the cone with the help of the differential. -/
theorem eq_coneMap {u : M ⟶ N} {u' : M' ⟶ N'} {a : M ⟶ M'} {b : N ⟶ N'} (h : u ≫ b = a ≫ u')
    (hp : 0 < p - 1) (g : PDG.Mod.cone u ⟶ PDG.Mod.cone u')
    (hb : ∀ n, g.toLinearMap (n, 0) = (b.toLinearMap n, 0))
    (ha : ∀ m, g.toLinearMap (0, Pi.single ⟨0, hp⟩ m) = (0, Pi.single ⟨0, hp⟩ (a.toLinearMap m))) :
    g = coneMap a b h := by
  let G : N.carrier × (Fin (p - 1) → M.carrier) →ₗ[A.carrier]
    N'.carrier × (Fin (p - 1) → M'.carrier) := g.toLinearMap
  have key : ∀ (i : ℕ) (hi : i < p - 1) (m : M.carrier),
      G (0, Pi.single ⟨i, hi⟩ m) = (0, Pi.single ⟨i, hi⟩ (a.toLinearMap m)) := by
    intro i
    induction i with
    | zero => exact fun _ => ha
    | succ i ih =>
      intro hi m
      have h₁ : G (0, Pi.single ⟨i, by omega⟩ (M.d m) + Pi.single ⟨i + 1, hi⟩ m) =
          (0, Pi.single ⟨i, by omega⟩ (M'.d (a.toLinearMap m)) +
            Pi.single ⟨i + 1, hi⟩ (a.toLinearMap m)) :=
        (congrArg G (cone_d_single u i hi m)).symm.trans ((g.map_d _).trans
          ((congrArg (PDG.Mod.cone u').d (ih (by omega) m)).trans (cone_d_single u' i hi _)))
      rw [← zero_add (0 : N.carrier), ← Prod.mk_add_mk, map_add, ih, a.map_d,
        ← zero_add (0 : N'.carrier), ← Prod.mk_add_mk, zero_add] at h₁
      exact add_left_cancel h₁
  refine PDG.Mod.Hom.ext (show G = b.toLinearMap.prodMap (a.toLinearMap.compLeft (Fin (p - 1))) from
    LinearMap.prod_ext (LinearMap.ext fun n => (hb n).trans (Prod.ext rfl (funext fun i =>
      (map_zero a.toLinearMap).symm))) (LinearMap.pi_ext' fun i => LinearMap.ext fun m =>
        (key i i.2 m).trans (Prod.ext (map_zero b.toLinearMap).symm (funext fun j => ?_))))
  change (Pi.single i (a.toLinearMap m) : Fin (p - 1) → M'.carrier) j =
    a.toLinearMap ((Pi.single i m : Fin (p - 1) → M.carrier) j)
  simp only [Pi.single_apply]
  split_ifs <;> simp

end Published3.PDG.ConeMapSanity
