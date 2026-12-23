import Canon.Lemmas.Links2.KashiwaraVergne.TAutExp
import Canon.Published2.KashiwaraVergne.TangentialDerivations

/-!
# Maps between the groups of tangential automorphisms, and their degree filtration

The exponential identifies the Lie algebra `tder_n` of tangential derivations with the group
`TAut_n` of tangential automorphisms. The simplicial maps, the coproduct maps and the permutations
of the variables are homomorphisms of the Lie algebras, so that they give homomorphisms of the
groups, and the degree filtration of the Lie algebra gives a filtration of the group.

## Main definitions

* `Published2.KashiwaraVergne.tautExp K n`: the bijection `exp` from `tder_n` to `TAut_n`.
* `Published2.KashiwaraVergne.tautMap K s`: the homomorphism from `TAut_m` to `TAut_n` of a partial
  map `s` of variables, such as `g ↦ g^{12,3}`.
* `Published2.KashiwaraVergne.tautDegreeGE K n k`: the subgroup of the `exp u` with `u` of degree at
  least `k`.
-/

namespace Published2.KashiwaraVergne

open KV

variable (K : Type*) [Field K] [CharZero K]

/-- The **exponential map** from `tder_n` to `TAut_n`, a bijection: `exp u` is the automorphism
`f ↦ f + u(f) + u(u(f)) / 2 + ⋯` of the completed free Lie algebra.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.16; alekseev-torossian-kashiwara-vergne-drinfeld-associators p.17
Convention: `TAut_n` has the product of right actions, in which the left factor acts first, so that `exp u * exp v` is `exp (ch (v, u))`; in the source the right factor acts first, and the product is `exp (ch (u, v))`. -/
noncomputable def tautExp (n : ℕ) : tder K n ≃ TAut K n :=
  Equiv.ofBijective (fun u => (exists_mem_TAut_eq_tanExp u).choose)
    ⟨fun u v h => tder_eq_of_tanExp_eq fun f => by
      rw [← (exists_mem_TAut_eq_tanExp u).choose_spec f,
        ← (exists_mem_TAut_eq_tanExp v).choose_spec f]
      exact congrArg (fun g : TAut K n =>
        ((g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop f : Ass K (Fin n))) h,
    fun g => (exists_tder_eq_tanExp g).imp fun u hu => Subtype.ext (MulOpposite.unop_injective
      (LinearEquiv.ext fun f => Subtype.ext
        (((exists_mem_TAut_eq_tanExp u).choose_spec f).trans (hu f).symm)))⟩

variable {K} in
/-- The automorphism `exp u` on a Lie series. -/
private theorem tautExp_apply {n : ℕ} (u : tder K n) (f : lie K (Fin n)) :
    ((tautExp K n u : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop f : Ass K (Fin n)) =
      tanExp (u : Fin n → Ass K (Fin n)) f :=
  (exists_mem_TAut_eq_tanExp u).choose_spec f

variable {K} in
/-- The product of two exponentials is the exponential of the Campbell–Hausdorff series. -/
private theorem tautExp_mul {n : ℕ} (u v : tder K n) :
    tautExp K n u * tautExp K n v = tautExp K n ⟨bch v u, bch_mem_tder v.2 u.2⟩ := by
  refine Subtype.ext (MulOpposite.unop_injective (LinearEquiv.ext fun f => Subtype.ext ?_))
  rw [tautExp_apply, tanExp_bch (tder_le_tupleDegGE_one n v.2) (tder_le_tupleDegGE_one n u.2),
    Module.End.mul_apply, ← tautExp_apply u f]
  exact tautExp_apply v _

variable {K} in
/-- The logarithm of a product is the Campbell–Hausdorff series of the logarithms. -/
private theorem tautExp_symm_mul {n : ℕ} (g h : TAut K n) :
    (tautExp K n).symm (g * h) = ⟨bch ((tautExp K n).symm h) ((tautExp K n).symm g),
      bch_mem_tder ((tautExp K n).symm h).2 ((tautExp K n).symm g).2⟩ := by
  rw [Equiv.symm_apply_eq, ← tautExp_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable {K} in
/-- The maps of tangential derivations are compatible with the products of exponentials. -/
private theorem tautExp_ins_mul {m n : ℕ} (s : Fin n → Option (Fin m)) (g h : TAut K m) :
    tautExp K n ⟨ins s ((tautExp K m).symm (g * h)), ins_mem_tder s (Subtype.prop _)⟩ =
      tautExp K n ⟨ins s ((tautExp K m).symm g), ins_mem_tder s (Subtype.prop _)⟩ *
        tautExp K n ⟨ins s ((tautExp K m).symm h), ins_mem_tder s (Subtype.prop _)⟩ := by
  rw [tautExp_mul]
  congr 2
  rw [tautExp_symm_mul]
  exact ins_bch s _ _

/-- The homomorphism `TAut_m → TAut_n` of a partial map `s` from the `n` new variables to the `m`
old ones: it sends `exp u` to the exponential of the image of `u` under the simplicial maps, the
coproduct maps and the permutations of variables, for instance `g` in `TAut_2` to `g^{1,2}`,
`g^{2,3}`, `g^{12,3}` or `g^{1,23}` in `TAut_3`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.23; alekseev-torossian-kashiwara-vergne-drinfeld-associators p.10
Convention: the map of tangential derivations is `KV.ins s`; for instance `s = ![some 0, some 0, some 1]` gives `g^{12,3}`. -/
noncomputable def tautMap {m n : ℕ} (s : Fin n → Option (Fin m)) : TAut K m →* TAut K n :=
  .mk' (fun g => tautExp K n ⟨ins s ((tautExp K m).symm g), ins_mem_tder s (Subtype.prop _)⟩)
    (tautExp_ins_mul s)

/-- The tangential automorphisms `exp u` with `u` of degree at least `k`, a subgroup of `TAut_n`.
For `k = 1, 2, …` these subgroups are the degree filtration of the group.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.24 -/
noncomputable def tautDegreeGE (n k : ℕ) : Subgroup (TAut K n) where
  carrier := tautExp K n '' tderDegreeGE K n k
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨_, bch_mem_tupleDegGE v.2 u.2 hv hu, (tautExp_mul u v).symm⟩
  one_mem' := ⟨0, zero_mem _, by
    refine Subtype.ext (MulOpposite.unop_injective (LinearEquiv.ext fun f => Subtype.ext ?_))
    rw [tautExp_apply, ZeroMemClass.coe_zero, tanExp_zero]
    rfl⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨-u, (tupleDegGE K n k).neg_mem hu, eq_inv_of_mul_eq_one_right ?_⟩
    refine Subtype.ext (MulOpposite.unop_injective (LinearEquiv.ext fun f => Subtype.ext ?_))
    have h := LinearMap.congr_fun (tanExp_neg_mul_tanExp (u : Fin n → Ass K (Fin n)))
      (f : Ass K (Fin n))
    rw [Module.End.mul_apply, ← tautExp_apply u f] at h
    exact (tautExp_apply (-u) _).trans h

end Published2.KashiwaraVergne
