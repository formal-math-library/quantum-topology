import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Published2.KashiwaraVergne.TangentialAutomorphisms

/-!
# Tests for the maps and the filtration of the groups of tangential automorphisms

* `tautExp_apply`, `tautExp_mul`, `tautExp_smul_mul`: the exponential as an operator, the product of
  two exponentials, and the exponentials on a line.
* `tautMap_tautExp`, `tautMap_apply_subst`, `tautMap_gen`: the homomorphism on exponentials; it
  extends an automorphism along the sums of new variables and fixes the variables that belong to no
  old one.
* `tautMap_tautMap`: composition.
* `tautExp_mem_tautDegreeGE_iff`, `tautExp_mem_tautDegreeGE_iff_raises`: the subgroup of `k` in
  terms of the derivation and in terms of the automorphism.
* `tautDegreeGE_one`, `iInf_tautDegreeGE`, `tautMap_mem_tautDegreeGE`: the filtration starts with
  the whole group, is separated, and is respected by the homomorphisms.
* `exists_notMem_tautDegreeGE_two`: an element outside the second subgroup.
-/

namespace Published2.KashiwaraVergne.TangentialAutomorphismsSanity

open KV KV.Ass

variable {K : Type*} [Field K] [CharZero K] {m n p : ℕ}

/-- The action of a tangential automorphism on Lie series. -/
noncomputable abbrev act (g : TAut K n) (f : lie K (Fin n)) : lie K (Fin n) :=
  (g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop f

/-- The exponential acts by the exponential series of the derivation. -/
theorem tautExp_apply (u : tder K n) (f : lie K (Fin n)) :
    (act (tautExp K n u) f : Ass K (Fin n)) = tanExp (u : Fin n → Ass K (Fin n)) f :=
  (exists_mem_TAut_eq_tanExp u).choose_spec f

/-- Two automorphisms with the same action are equal. -/
theorem ext_act {g h : TAut K n} (e : ∀ f, (act g f : Ass K (Fin n)) = act h f) : g = h :=
  Subtype.ext (MulOpposite.unop_injective (LinearEquiv.ext fun f => Subtype.ext (e f)))

/-- The exponential of zero is the identity. -/
theorem tautExp_zero : tautExp K n 0 = 1 := by
  refine ext_act fun f => ?_
  rw [tautExp_apply, ZeroMemClass.coe_zero, tanExp_zero]
  rfl

/-- The product of two exponentials is the exponential of the Campbell–Hausdorff series, with the
left factor in the second place, since it acts first. -/
theorem tautExp_mul (u v : tder K n) :
    tautExp K n u * tautExp K n v = tautExp K n ⟨bch v u, bch_mem_tder v.2 u.2⟩ := by
  refine ext_act fun f => ?_
  rw [tautExp_apply, tanExp_bch (tder_le_tupleDegGE_one n v.2) (tder_le_tupleDegGE_one n u.2),
    Module.End.mul_apply, ← tautExp_apply u f]
  exact tautExp_apply v _

/-- On a line the exponential turns sums into products. -/
theorem tautExp_smul_mul (u : tder K n) (s t : K) :
    tautExp K n (s • u) * tautExp K n (t • u) = tautExp K n ((s + t) • u) := by
  refine ext_act fun f => ?_
  rw [tautExp_apply]
  refine (tautExp_apply (t • u) (act (tautExp K n (s • u)) f)).trans ?_
  rw [tautExp_apply, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, add_comm, add_smul,
    tanExp_add_of_commute]
  · rfl
  · rw [tupleDer_smul, tupleDer_smul]
    exact ((Commute.refl _).smul_left t).smul_right s

/-- The homomorphism of `s` on an exponential. -/
theorem tautMap_tautExp (s : Fin n → Option (Fin m)) (u : tder K m) :
    tautMap K s (tautExp K m u) = tautExp K n ⟨ins s u, ins_mem_tder s u.2⟩ :=
  congrArg (fun v : tder K m => tautExp K n ⟨ins s v, ins_mem_tder s v.2⟩)
    ((tautExp K m).symm_apply_apply u)

/-- The new automorphism extends the old one, when each old variable is read as the sum of its new
variables. -/
theorem tautMap_apply_subst (s : Fin n → Option (Fin m)) (g : TAut K m) (f : lie K (Fin m)) :
    (act (tautMap K s g) ⟨subst (strandSum K s) f, subst_mem_lie (strandSum_mem_lie s) f.2⟩ :
      Ass K (Fin n)) = subst (strandSum K s) (act g f : Ass K (Fin m)) := by
  obtain ⟨u, rfl⟩ := (tautExp K m).surjective g
  rw [tautMap_tautExp, tautExp_apply, tautExp_apply]
  exact tanExp_ins_subst s (u : Fin m → Ass K (Fin m)) f

/-- The new automorphism fixes the variables that belong to no old one. -/
theorem tautMap_gen {s : Fin n → Option (Fin m)} (g : TAut K m) {i : Fin n} (h : s i = none) :
    (act (tautMap K s g) ⟨gen i, gen_mem_lie i⟩ : Ass K (Fin n)) = gen i := by
  obtain ⟨u, rfl⟩ := (tautExp K m).surjective g
  rw [tautMap_tautExp, tautExp_apply]
  exact tanExp_ins_gen_of_eq_none (u : Fin m → Ass K (Fin m)) h

/-- The homomorphisms compose as the partial maps do. -/
theorem tautMap_tautMap (t : Fin p → Option (Fin n)) (s : Fin n → Option (Fin m)) (g : TAut K m) :
    tautMap K t (tautMap K s g) = tautMap K (fun i => (t i).bind s) g := by
  obtain ⟨u, rfl⟩ := (tautExp K m).surjective g
  refine (congrArg (tautMap K t) (tautMap_tautExp s u)).trans ((tautMap_tautExp t _).trans ?_)
  refine Eq.trans (congrArg (tautExp K p) (Subtype.ext ?_)) (tautMap_tautExp _ u).symm
  exact ins_ins t s (u : Fin m → Ass K (Fin m))

/-- An exponential lies in the subgroup of `k` exactly when the derivation has degree at least
`k`. -/
theorem tautExp_mem_tautDegreeGE_iff (u : tder K n) (k : ℕ) :
    tautExp K n u ∈ tautDegreeGE K n k ↔ u ∈ tderDegreeGE K n k :=
  (tautExp K n).injective.mem_set_image

/-- The filtration starts with the whole group. -/
theorem tautDegreeGE_one : tautDegreeGE K n 1 = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨u, rfl⟩ := (tautExp K n).surjective g
  exact (tautExp_mem_tautDegreeGE_iff u 1).2 (tder_le_tupleDegGE_one n u.2)

/-- The subgroup of `k` consists of the automorphisms whose difference from the identity raises
degrees by `k`. -/
theorem tautExp_mem_tautDegreeGE_iff_raises {k : ℕ} (hk : 1 ≤ k) (u : tder K n) :
    tautExp K n u ∈ tautDegreeGE K n k ↔
      RaisesDegreeBy k (tanExp (u : Fin n → Ass K (Fin n)) - 1) := by
  refine (tautExp_mem_tautDegreeGE_iff u k).trans ⟨raisesDegreeBy_tanExp_sub_one hk, fun h => ?_⟩
  have h1 := sub_mem_tupleDegGE_of_raisesDegreeBy u.2 (tder K n).zero_mem (by rwa [tanExp_zero])
  rwa [sub_zero] at h1

/-- The homomorphisms respect the filtrations. -/
theorem tautMap_mem_tautDegreeGE (s : Fin n → Option (Fin m)) {g : TAut K m} {k : ℕ}
    (h : g ∈ tautDegreeGE K m k) : tautMap K s g ∈ tautDegreeGE K n k := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [tautMap_tautExp s u]
  exact (tautExp_mem_tautDegreeGE_iff _ k).2 (ins_mem_tupleDegGE s hu)

/-- Only the identity lies in all subgroups of the filtration. -/
theorem iInf_tautDegreeGE : ⨅ k, tautDegreeGE K n k = ⊥ := by
  refine eq_bot_iff.2 fun g hg => ?_
  obtain ⟨u, rfl⟩ := (tautExp K n).surjective g
  have hu : u = 0 := Subtype.ext (eq_zero_of_forall_mem_tupleDegGE fun k =>
    (tautExp_mem_tautDegreeGE_iff u k).1 (Subgroup.mem_iInf.1 hg k))
  rw [hu, tautExp_zero]
  exact Subgroup.mem_bot.2 rfl

/-- The automorphism `exp t`, `t = (y, x)`, is not in the second subgroup. -/
theorem exists_notMem_tautDegreeGE_two : ∃ g : TAut K 2, g ∉ tautDegreeGE K 2 2 := by
  refine ⟨tautExp K 2 ⟨tTuple K, tTuple_mem_tder⟩, fun h => ?_⟩
  have h1 := mem_tupleDegGE_iff.1 ((tautExp_mem_tautDegreeGE_iff _ 2).1 h) 0
  have h2 := mem_degreeGE_iff_coeff.1 h1 [1] (by simp)
  simp [tTuple, coeff_gen] at h2

end Published2.KashiwaraVergne.TangentialAutomorphismsSanity
