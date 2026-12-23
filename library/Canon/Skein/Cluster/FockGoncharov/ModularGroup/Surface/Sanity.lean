import Canon.Models.ClusterPositivePoints
import Canon.Models.FockGoncharovTorus
import Canon.Skein.Cluster.FockGoncharov.ModularGroup.Surface

noncomputable section

namespace ComplementaryLemmasClusterSurface

open CategoryTheory ClusterEnsemble ClusterEnsemble.LatticeSeed ClusterPositivePoints

section Loop

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The element of the cluster modular group of the seed `s` given by a loop at `s`. -/
def loopClass {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) : s.ClusterModularGroup :=
  (Groupoid.isoEquivHom _ _).symm
    ((Quotient.functor TrivialHomRel).map (composePath ((Quiver.FreeGroupoid.of _).mapPath c)))

/-- The element of a loop followed by one more step is the product of the elements. -/
theorem loopClass_cons {s : LatticeSeed I Λ} (c : s.ClusterTransformation s)
    (e : s.ClusterStep s) :
    loopClass (c.cons e) = loopClass (Quiver.Path.nil.cons e) * loopClass c := by
  refine Iso.ext ?_
  rw [Aut.Aut_mul_def]
  show (Quotient.functor _).map (composePath ((Quiver.FreeGroupoid.of _).mapPath (c.cons e))) =
    (Quotient.functor _).map (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) ≫
      (Quotient.functor _).map (composePath ((Quiver.FreeGroupoid.of _).mapPath
        (Quiver.Path.nil.cons e)))
  rw [← Functor.map_comp, Prefunctor.mapPath_cons, composePath_cons, Prefunctor.mapPath_cons,
    composePath_cons, Prefunctor.mapPath_nil, composePath_nil, Category.id_comp]

/-- A trivial loop gives the identity. -/
theorem loopClass_eq_one {s : LatticeSeed I Λ} (c : s.ClusterTransformation s)
    (h : c.IsTrivial) : loopClass c = 1 :=
  Iso.ext ((CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ h)).trans
    ((Quotient.functor _).map_id _))

/-- A loop that gives the identity fixes every positive point of the torus of `s`. -/
theorem toriMap_eq_of_loopClass_eq_one {s : LatticeSeed I Λ} {c : s.ClusterTransformation s}
    (h : loopClass c = 1) (x : PosPt Λ) : (c.toriMap ℚ).1 x.1 = some x.1 := by
  have hh : (Quotient.functor TrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) = 𝟙 _ := congrArg Iso.hom h
  have hF := congrArg (posFunctor (I := I) (Λ := Λ)).map hh
  rw [posFunctor.map_id] at hF
  have hP : permOf ((Quiver.FreeGroupoid.lift posPrefunctor).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath c))) = 1 := hF
  rw [toriMap_posPrefunctor c x, hP]
  rfl

/-- The seed automorphism `e`, done `n` times. -/
def isoLoop {s : LatticeSeed I Λ} (e : s.Iso s) : ℕ → s.ClusterTransformation s
  | 0 => .nil
  | n + 1 => (isoLoop e n).cons (.iso e)

theorem loopClass_isoLoop {s : LatticeSeed I Λ} (e : s.Iso s) (n : ℕ) :
    loopClass (isoLoop e n) = loopClass (isoLoop e 1) ^ n := by
  induction n with
  | zero => exact loopClass_eq_one _ fun K _ => ⟨fun x y h => (Option.some.inj h).symm,
      fun a b h => (Option.some.inj h).symm⟩
  | succ n ih => rw [isoLoop, loopClass_cons, ih, pow_succ']; rfl

theorem toriMap_isoLoop {s : LatticeSeed I Λ} (e : s.Iso s) (n : ℕ) (K : Type) [CommRing K] :
    (∀ x : Λ →+ Additive Kˣ, ∃ y, ((isoLoop e n).toriMap K).1 x = some y ∧
      ∀ i, y (s.basis i) = x (s.basis ((e.σ ^ n).symm i))) ∧
    ∀ a : s.quasidualLattice →+ Additive Kˣ, ∃ b, ((isoLoop e n).toriMap K).2 a = some b ∧
      ∀ i, b (s.quasidualBasis i) = a (s.quasidualBasis ((e.σ ^ n).symm i)) := by
  induction n with
  | zero => exact ⟨fun x => ⟨x, rfl, fun i => rfl⟩, fun a => ⟨a, rfl, fun i => rfl⟩⟩
  | succ n ih =>
    have hσ (i : I) : (e.σ ^ (n + 1)).symm i = (e.σ ^ n).symm (e.σ.symm i) := by
      rw [Equiv.symm_apply_eq, pow_succ', Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    refine ⟨fun x => ?_, fun a => ?_⟩
    · obtain ⟨y, hy, h⟩ := ih.1 x
      refine ⟨y.comp (s.basis.equiv s.basis e.σ.symm).toLinearMap.toAddMonoidHom,
        congrArg (·.bind (ClusterStep.xMap K (.iso e))) hy, fun i => ?_⟩
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
        Module.Basis.equiv_apply, h, hσ]
    · obtain ⟨b, hb, h⟩ := ih.2 a
      refine ⟨b.comp (s.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toLinearMap.toAddMonoidHom,
        congrArg (·.bind (ClusterStep.aMap K (.iso e))) hb, fun i => ?_⟩
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
        Module.Basis.equiv_apply, h, hσ]

/-- The positive point whose coordinates at the indices are `2, 3, 4, …`. -/
def countingPoint (s : LatticeSeed I Λ) : PosPt Λ :=
  ⟨(s.basis.constr ℤ fun i => Additive.ofMul
      (Units.mk0 ((Fintype.equivFin I i : ℕ) + 2 : ℚ) (by positivity))).toAddMonoidHom,
    pos_of_basis s.basis _ fun i => by
      simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul,
        Units.val_mk0]
      positivity⟩

omit [DecidableEq I] in
theorem countingPoint_basis (s : LatticeSeed I Λ) (i : I) :
    (((countingPoint s).1 (s.basis i)).toMul : ℚ) = (Fintype.equivFin I i : ℕ) + 2 := by
  simp only [countingPoint, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis,
    toMul_ofMul, Units.val_mk0]

/-- A seed automorphism has the same order in the cluster modular group as its permutation. -/
theorem orderOf_loopClass_isoLoop {s : LatticeSeed I Λ} (e : s.Iso s) :
    orderOf (loopClass (isoLoop e 1)) = orderOf e.σ := by
  refine orderOf_eq_orderOf_iff.2 fun n => ?_
  rw [← loopClass_isoLoop]
  refine ⟨fun h => ?_, fun h => loopClass_eq_one _ fun K _ => ⟨fun x y hy => ?_, fun a b hb => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (toriMap_isoLoop e n ℚ).1 (countingPoint s).1
    rw [toriMap_eq_of_loopClass_eq_one h, Option.some.injEq] at hy
    subst hy
    have hi (i : I) : (e.σ ^ n).symm i = i := by
      have := congrArg (fun z : Additive ℚˣ => (z.toMul : ℚ)) (hxy i)
      simp only [countingPoint_basis, add_left_inj, Nat.cast_inj] at this
      exact ((Fintype.equivFin I).injective (Fin.ext this)).symm
    exact Equiv.ext fun i => by rw [← hi i, Equiv.apply_symm_apply, hi, Equiv.Perm.one_apply]
  · obtain ⟨y', hy', hxy⟩ := (toriMap_isoLoop e n K).1 x
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    exact AddMonoidHom.toIntLinearMap_injective (s.basis.ext fun i => by
      rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap, hxy, h]; rfl)
  · obtain ⟨b', hb', hab⟩ := (toriMap_isoLoop e n K).2 a
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact AddMonoidHom.toIntLinearMap_injective (s.quasidualBasis.ext fun i => by
      rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap, hab, h]; rfl)

/-- A mutation at `k` followed by an isomorphism that keeps `k` is never the identity: it turns the
coordinate `X_k` into its inverse. -/
theorem loopClass_mutate_ne_one {s : LatticeSeed I Λ} (k : I) (hk : k ∉ s.frozen)
    (e : (s.mutate k hk).Iso s) (h : e.σ k = k) :
    loopClass ((Quiver.Path.nil.cons (ClusterStep.mutate k hk)).cons (.iso e)) ≠ 1 := by
  intro h1
  have ht := toriMap_eq_of_loopClass_eq_one h1 (countingPoint s)
  have hc := countingPoint_basis s k
  have hu : IsUnit (1 + (((countingPoint s).1 (s.basis k)).toMul : ℚ)) :=
    isUnit_iff_ne_zero.2 (by rw [hc]; positivity)
  simp only [ClusterTransformation.toriMap, ClusterStep.xMap, dif_pos hu, Option.bind_some,
    Option.some.injEq] at ht
  have hv := congrArg (fun y : Λ →+ Additive ℚˣ => ((y (s.basis k)).toMul : ℚ)) ht
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
    Module.Basis.equiv_apply] at hv
  rw [(Equiv.symm_apply_eq _).2 h.symm, xMutation_basis, if_pos rfl, toMul_ofMul,
    Units.val_inv_eq_inv_val, hc] at hv
  have h2 : (2 : ℚ) ≤ (Fintype.equivFin I k : ℕ) + 2 := by simp
  have h3 : ((Fintype.equivFin I k : ℕ) + 2 : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h2
  linarith

end Loop

section Seed

variable (Δ : CombinatorialTriangulation) (m : ℕ)

theorem card_interiorPoint (m : ℕ) :
    Nat.card {p : CombinatorialTriangulation.SubdivisionPoint m // ∀ k, p.coord k ≠ 0} =
      (m - 1).choose 2 := by
  have hp (p : {p : CombinatorialTriangulation.SubdivisionPoint m // ∀ k, p.coord k ≠ 0}) :
      0 < (p.1.1.1 : ℕ) ∧ 0 < (p.1.1.2 : ℕ) ∧ (p.1.1.1 + p.1.1.2 : ℕ) < m := by
    have h0 : (p.1.1.1 : ℕ) ≠ 0 := p.2 0
    have h1 : (p.1.1.2 : ℕ) ≠ 0 := p.2 1
    have h2 : m - p.1.1.1 - p.1.1.2 ≠ 0 := p.2 2
    omega
  let e : {p : CombinatorialTriangulation.SubdivisionPoint m // ∀ k, p.coord k ≠ 0} ≃
      Σ n : Fin (m - 1), Fin n :=
    { toFun p := ⟨⟨p.1.1.1 + p.1.1.2 - 1, by have := hp p; omega⟩,
        ⟨p.1.1.1 - 1, by have := hp p; simp only; omega⟩⟩
      invFun x := ⟨⟨(⟨x.2 + 1, by omega⟩, ⟨x.1 - x.2, by omega⟩), by simp only; omega⟩, fun k => by
        fin_cases k <;> simp [CombinatorialTriangulation.SubdivisionPoint.coord] <;> omega⟩
      left_inv p := by
        have := hp p
        exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (by simp only; omega))
          (Fin.ext (by simp only; omega))))
      right_inv x := by
        rcases x with ⟨⟨n, hn⟩, ⟨i, hi⟩⟩
        simp only at hi
        have h : i + 1 + (n - i) - 1 = n := by omega
        simp only [add_tsub_cancel_right]
        congr! }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n => n) (m - 1), Finset.sum_range_id, Nat.choose_two_right]

/-- Every edge carries `m - 1` nodes, and every face has `(m - 1)(m - 2) / 2` nodes inside it. -/
theorem card_node : Nat.card (Δ.FockGoncharovNode m) =
    Nat.card Δ.Edge * (m - 1) + Nat.card Δ.Face * (m - 1).choose 2 := by
  have h : Nat.card {e // Δ.IsInteriorEdge e} + Nat.card {e // ¬Δ.IsInteriorEdge e} =
      Nat.card Δ.Edge := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, card_interiorPoint,
    ← h, Nat.card_fin]
  ring

variable [DecidableEq Δ.Face]

theorem form_toLatticeSeed {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (x y : I) :
    s.toLatticeSeed.form (s.toLatticeSeed.basis x) (s.toLatticeSeed.basis y) = s.ε x y / s.d y := by
  simp [Seed.toLatticeSeed, Pi.single_apply]

theorem form_basis (x y : Δ.FockGoncharovNode m) :
    (Δ.fockGoncharovSeed m).form ((Δ.fockGoncharovSeed m).basis x)
      ((Δ.fockGoncharovSeed m).basis y) = Δ.innerArrowCount m x y + Δ.boundaryArrow m x y -
        (Δ.innerArrowCount m y x + Δ.boundaryArrow m y x) := by
  refine (form_toLatticeSeed _ x y).trans ?_
  simp

/-- On the nodes off the boundary the form is the exchange matrix of `fockGoncharovFeed`. -/
theorem form_inl (a b : Δ.FockGoncharovIndex m) :
    (Δ.fockGoncharovSeed m).form ((Δ.fockGoncharovSeed m).basis (.inl a))
      ((Δ.fockGoncharovSeed m).basis (.inl b)) = (Δ.fockGoncharovFeed m).ε a b := by
  rw [form_basis]
  have hc (p : CombinatorialTriangulation.SubdivisionPoint m) (k : Fin 3) :
      p.coord k + p.coord (k + 1) + p.coord (k + 2) = m := by
    have := p.2
    fin_cases k <;> simp [CombinatorialTriangulation.SubdivisionPoint.coord] <;> omega
  have h (a b : Δ.FockGoncharovIndex m) :
      Δ.innerArrowCount m (.inl a) (.inl b) = Δ.fgArrowCount m a b := by
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    have := hc p k
    have := hc q k
    exact and_congr_right fun h => and_congr_right fun h' =>
      (and_iff_right_of_imp fun _ => by omega).symm
  simp [h, CombinatorialTriangulation.fockGoncharovFeed,
    CombinatorialTriangulation.boundaryArrow]

/-- No arrow inside a face joins two nodes on the same boundary edge. -/
theorem innerArrowCount_boundary (e : {e // ¬Δ.IsInteriorEdge e}) (s t : Fin (m - 1)) :
    Δ.innerArrowCount m (.inr (e, s)) (.inr (e, t)) = 0 := by
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun k _ => if_neg ?_
  rintro ⟨h0, h1, h2, hp, hq⟩
  simp only [CombinatorialTriangulation.isNodeAt, decide_eq_true_eq] at hp hq
  obtain ⟨i, hi, hi2, hi1⟩ := hp
  obtain ⟨j, hj, hj2, hj1⟩ := hq
  have hij : i = j := by
    by_contra hne
    refine e.2 ?_
    have hc := Δ.card_side e.1
    have : 1 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e.1} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.2 ⟨⟨(f, i), hi⟩, ⟨(f, j), hj⟩, fun h => hne
        (congrArg (fun x => x.1.2) h)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    exact hc.resolve_left (by omega)
  subst hij
  fin_cases k <;> fin_cases i <;> simp_all

/-- Two successive nodes on a boundary edge are joined by an arrow that counts one half. -/
theorem form_boundary (e : {e // ¬Δ.IsInteriorEdge e}) (s t : Fin (m - 1))
    (h : (t : ℕ) = s + 1) :
    (Δ.fockGoncharovSeed m).form ((Δ.fockGoncharovSeed m).basis (.inr (e, s)))
      ((Δ.fockGoncharovSeed m).basis (.inr (e, t))) = 1 / 2 := by
  rw [form_basis, innerArrowCount_boundary, innerArrowCount_boundary]
  have hs : ¬(s : ℕ) = s + 1 + 1 := by omega
  simp [CombinatorialTriangulation.boundaryArrow, h, hs]

end Seed

section Torus

open CombinatorialTriangulation FockGoncharovTorus

/-- For `SL_2` the once-punctured torus gives the Markov seed. -/
theorem torus_seed_form :
    (torus.fockGoncharovSeed 2).form ((torus.fockGoncharovSeed 2).basis (.inl (torusPoint 0)))
        ((torus.fockGoncharovSeed 2).basis (.inl (torusPoint 1))) = -2 ∧
      (torus.fockGoncharovSeed 2).form ((torus.fockGoncharovSeed 2).basis (.inl (torusPoint 1)))
        ((torus.fockGoncharovSeed 2).basis (.inl (torusPoint 0))) = 2 := by
  rw [form_inl, form_inl, feed_ab, feed_ba]
  norm_num

instance : DecidableEq (torus.FockGoncharovNode 2) := torus.instDecidableEqFockGoncharovNode 2

instance : IsEmpty ({e // ¬torus.IsInteriorEdge e} × Fin (2 - 1)) :=
  ⟨fun x => x.1.2 (by revert x; decide)⟩

/-- The rotation of the three edges of the once-punctured torus. -/
def torusRotation : (torus.fockGoncharovSeed 2).Iso (torus.fockGoncharovSeed 2) where
  σ := Equiv.sumCongr rotation (Equiv.refl _)
  frozen_iff a := by
    rcases a with a | a
    · exact iff_of_false (fun ⟨_, h⟩ => nomatch h) fun ⟨_, h⟩ => nomatch h
    · exact isEmptyElim a
  d_eq _ := rfl
  form_eq a b := by
    rcases a with a | a
    · rcases b with b | b
      · exact (form_inl ..).trans ((congrArg _ (feed_rotation a b)).trans (form_inl ..).symm)
      · exact isEmptyElim b
    · exact isEmptyElim a

/-- The rotation of its edges has order three in the cluster modular group of the once-punctured
torus. -/
theorem exists_orderOf_torus : ∃ g : torus.clusterModularGroup 2, orderOf g = 3 := by
  refine ⟨loopClass (isoLoop torusRotation 1), (orderOf_loopClass_isoLoop _).trans ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (Equiv.ext fun x => ?_) fun h => ?_
  · rcases x with x | x
    · exact congrArg Sum.inl (by revert x; decide)
    · exact isEmptyElim x
  · exact absurd (Sum.inl_injective (Equiv.congr_fun h (.inl (torusPoint 0)))) (by decide)

theorem torusPoint_notMem_frozen : .inl (torusPoint 2) ∉ (torus.fockGoncharovSeed 2).frozen :=
  fun ⟨_, h⟩ => nomatch h

/-- The flip of the third edge of the once-punctured torus: the mutated seed is the Markov seed
with its arrows reversed, and exchanging the other two edges leads back. -/
def torusFlip : ((torus.fockGoncharovSeed 2).mutate (.inl (torusPoint 2))
    torusPoint_notMem_frozen).Iso (torus.fockGoncharovSeed 2) where
  σ := Equiv.sumCongr (Equiv.swap (torusPoint 0) (torusPoint 1)) (Equiv.refl _)
  frozen_iff a := by
    rcases a with a | a
    · exact iff_of_false (fun ⟨_, h⟩ => nomatch h) fun ⟨_, h⟩ => nomatch h
    · exact isEmptyElim a
  d_eq _ := rfl
  form_eq a b := by
    rcases a with a | a
    swap
    · exact isEmptyElim a
    rcases b with b | b
    swap
    · exact isEmptyElim b
    have hf (x y : torus.FockGoncharovIndex 2) :
        (torus.fockGoncharovSeed 2).form ((torus.fockGoncharovSeed 2).basis (.inl x))
          ((torus.fockGoncharovSeed 2).basis (.inl y)) =
            if x = y then 0 else if rotation x = y then -2 else 2 := by
      rw [form_inl, feed_eq]
      split_ifs <;> norm_num
    have hd : ∀ x, (torus.fockGoncharovSeed 2).d x = 1 := fun _ => rfl
    have h01 : torusPoint 0 ≠ torusPoint 1 := by decide
    have h02 : torusPoint 0 ≠ torusPoint 2 := by decide
    have h12 : torusPoint 1 ≠ torusPoint 2 := by decide
    have r0 : rotation (torusPoint 0) = torusPoint 1 := by decide
    have r1 : rotation (torusPoint 1) = torusPoint 2 := by decide
    have r2 : rotation (torusPoint 2) = torusPoint 0 := by decide
    change _ = (torus.fockGoncharovSeed 2).form
      ((torus.fockGoncharovSeed 2).mutationAut (.inl (torusPoint 2))
        ((torus.fockGoncharovSeed 2).basis (.inl a)))
      ((torus.fockGoncharovSeed 2).mutationAut (.inl (torusPoint 2))
        ((torus.fockGoncharovSeed 2).basis (.inl b)))
    rw [mutationAut_basis, mutationAut_basis]
    rcases point_cases a with rfl | rfl | rfl <;> rcases point_cases b with rfl | rfl | rfl <;>
      simp only [h02, h12, ↓reduceIte, map_add, map_zsmul, map_neg, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.neg_apply, Sum.inl.injEq] <;>
      simp only [LatticeSeed.toSeed, Matrix.of_apply, hf, hd, h01, h02, h12, h01.symm, h02.symm,
        h12.symm, r0, r1, r2, ↓reduceIte, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq,
        not_false_eq_true] <;>
      norm_num

/-- The element of the cluster modular group given by the flip of the third edge. -/
def torusFlipClass : torus.clusterModularGroup 2 :=
  loopClass ((Quiver.Path.nil.cons (ClusterStep.mutate _ torusPoint_notMem_frozen)).cons
    (.iso torusFlip))

/-- The flip of an edge of the once-punctured torus is not the identity. -/
theorem torusFlipClass_ne_one : torusFlipClass ≠ 1 :=
  loopClass_mutate_ne_one _ _ _ (congrArg Sum.inl (by decide))

end Torus

section Triangle

open CombinatorialTriangulation

/-- The disc with three marked points on its boundary: one face, whose edges are boundary edges. -/
abbrev triangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 1
  side _ k := k
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

theorem triangle_boundary (e : Fin 3) : ¬triangle.IsInteriorEdge e := by
  revert e; decide

/-- The node on the edge `e` of the triangle for `SL_2`. -/
def triangleNode (e : Fin 3) : triangle.FockGoncharovNode 2 :=
  .inr (⟨e, triangle_boundary e⟩, 0)

instance : DecidableEq (triangle.FockGoncharovNode 2) :=
  triangle.instDecidableEqFockGoncharovNode 2

theorem triangle_cases (x : triangle.FockGoncharovNode 2) : ∃ e, x = triangleNode e := by
  rcases x with (⟨e, _⟩ | ⟨f, p, hp⟩) | ⟨⟨e, he⟩, t⟩
  · exact absurd e.2 (triangle_boundary e.1)
  · have h0 : (p.1.1 : ℕ) ≠ 0 := hp 0
    have h1 : (p.1.2 : ℕ) ≠ 0 := hp 1
    have h2 : 2 - (p.1.1 : ℕ) - (p.1.2 : ℕ) ≠ 0 := hp 2
    omega
  · obtain rfl : t = 0 := Fin.ext (by omega)
    exact ⟨e, rfl⟩

/-- For `SL_2` all nodes of the triangle are frozen. -/
theorem triangle_frozen : (triangle.fockGoncharovSeed 2).frozen = .univ :=
  Set.eq_univ_of_forall fun x => by
    obtain ⟨e, rfl⟩ := triangle_cases x
    exact ⟨_, rfl⟩

/-- For `SL_2` one arrow joins each edge of the triangle to the edge before it. -/
theorem triangle_form (a b : Fin 3) :
    (triangle.fockGoncharovSeed 2).form ((triangle.fockGoncharovSeed 2).basis (triangleNode a))
      ((triangle.fockGoncharovSeed 2).basis (triangleNode b)) =
        if a = b then 0 else if a = b + 1 then 1 else -1 := by
  have h (a b : Fin 3) : triangle.innerArrowCount 2 (triangleNode a) (triangleNode b) =
      if a = b + 1 then 1 else 0 := by
    simp only [innerArrowCount, isNodeAt, triangleNode]
    revert a b
    decide +kernel
  have h' (a b : Fin 3) : triangle.boundaryArrow 2 (triangleNode a) (triangleNode b) = 0 :=
    if_neg fun h => absurd h.2 (by decide)
  rw [form_basis, h, h, h', h']
  revert a b
  decide +kernel

/-- The rotation of the triangle. -/
def triangleRotation : (triangle.fockGoncharovSeed 2).Iso (triangle.fockGoncharovSeed 2) where
  σ := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr
    (Equiv.subtypeEquiv (finRotate 3) fun e => iff_of_true (triangle_boundary e)
      (triangle_boundary _)) (Equiv.refl _))
  frozen_iff a := by rw [triangle_frozen]; exact iff_of_true trivial trivial
  d_eq _ := rfl
  form_eq x y := by
    obtain ⟨a, rfl⟩ := triangle_cases x
    obtain ⟨b, rfl⟩ := triangle_cases y
    refine (triangle_form (finRotate 3 a) (finRotate 3 b)).trans ?_
    rw [triangle_form]
    fin_cases a <;> fin_cases b <;> rfl

/-- The rotation of the disc with three marked points has order three in its cluster modular
group. -/
theorem exists_orderOf_triangle : ∃ g : triangle.clusterModularGroup 2, orderOf g = 3 := by
  refine ⟨loopClass (isoLoop triangleRotation 1), (orderOf_loopClass_isoLoop _).trans ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (Equiv.ext fun x => ?_) fun h => ?_
  · obtain ⟨e, rfl⟩ := triangle_cases x
    fin_cases e <;> rfl
  · exact absurd (Equiv.congr_fun h (triangleNode 0)) (by decide)

/-- For `SL_3` the triangle has seven nodes. -/
theorem triangle_card_three : Nat.card (triangle.FockGoncharovNode 3) = 7 := by
  rw [card_node]
  simp

/-- The node inside the triangle for `SL_3`. -/
def triangleCentre : triangle.FockGoncharovNode 3 :=
  .inl (.inr (0, ⟨⟨(1, 1), by decide⟩, by decide⟩))

/-- For `SL_3` the inner node of the triangle, and the two nodes on an edge in their order along the
boundary, are the corners of a triangle of arrows. -/
theorem triangle_form_three (e : Fin 3) :
    (triangle.fockGoncharovSeed 3).form ((triangle.fockGoncharovSeed 3).basis triangleCentre)
        ((triangle.fockGoncharovSeed 3).basis (.inr (⟨e, triangle_boundary e⟩, 0))) = 1 ∧
      (triangle.fockGoncharovSeed 3).form ((triangle.fockGoncharovSeed 3).basis
          (.inr (⟨e, triangle_boundary e⟩, 0)))
        ((triangle.fockGoncharovSeed 3).basis (.inr (⟨e, triangle_boundary e⟩, 1))) = 1 / 2 ∧
      (triangle.fockGoncharovSeed 3).form ((triangle.fockGoncharovSeed 3).basis
          (.inr (⟨e, triangle_boundary e⟩, 1)))
        ((triangle.fockGoncharovSeed 3).basis triangleCentre) = 1 := by
  have hl (f : triangle.Face) (p : SubdivisionPoint 3) : triangle.pointLabel 3 f p =
      if h : ∀ k, p.coord k ≠ 0 then some (.inr (f, ⟨p, h⟩)) else none := by
    have hs (k : Fin 3) (t : ℕ) : triangle.sidePoint 3 f k t = none :=
      dif_neg fun h => triangle_boundary _ h.1
    by_cases h : ∀ k, p.coord k ≠ 0
    · simp only [pointLabel, h 0, h 1, h 2, if_false]
    · rw [dif_neg h]
      simp only [pointLabel, hs, dif_neg h, ite_self]
  refine ⟨?_, form_boundary _ _ _ _ _ rfl, ?_⟩
  · rw [form_basis]
    simp only [innerArrowCount, isNodeAt, hl, triangleCentre]
    revert e
    decide +kernel
  · rw [form_basis]
    simp only [innerArrowCount, isNodeAt, hl, triangleCentre]
    revert e
    decide +kernel

end Triangle

end ComplementaryLemmasClusterSurface
