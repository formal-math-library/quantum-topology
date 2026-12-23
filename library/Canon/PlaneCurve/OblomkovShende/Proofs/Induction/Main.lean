/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.Invariance
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.Cluster
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSquarefree
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.StaircasePattern

/-!
# The link law of reduced germs

Strong induction on the Milnor number of the singular part of a germ, with any number of smooth
germs beside it.  In coordinates with the axis off the tangent cone the germ is the blow-down of a
monic polynomial.  Its roots fall into clusters, one for each point of the blown-up germ; the
Milnor number of the singular part drops at each of them, so their patterns are known, and the
pattern of the germ is their product twisted once.

## Main results

* `SkeinStructure.PlaneCurve.hasLinkLaw_of_squarefree`.

## See more

* [D. Maulik, *Stable pairs and the HOMFLY polynomial*, Invent. Math. 204 (2016)][maulik2016]
-/

open Filter Polynomial Braid
open scoped Topology
open SkeinStructure.PlaneGerm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries milnorNumber)
open MvPowerSeries (constantCoeff)

variable {K : Type} [Field K] {v s : Kˣ} {R : SkeinReading K v s}

/-- The linear factors grouped by their points on the exceptional axis. -/
theorem prod_linearProd_filter (T : Finset ℂ) : ∀ L : List xSeries,
    (∀ a ∈ L, (PowerSeries.constantCoeff.comp xExpansion) a ∈ T) →
      ∏ c ∈ T, linearProd (L.filter fun a => (PowerSeries.constantCoeff.comp xExpansion) a = c) =
        linearProd L
  | [], _ => by simp
  | a :: L, h => by
    classical
    have e : ∀ c,
        linearProd ((a :: L).filter fun b => (PowerSeries.constantCoeff.comp xExpansion) b = c) =
        (if (PowerSeries.constantCoeff.comp xExpansion) a = c then Polynomial.X - Polynomial.C a
          else 1) *
          linearProd (L.filter fun b => (PowerSeries.constantCoeff.comp xExpansion) b = c) :=
      fun c => by
      rcases em ((PowerSeries.constantCoeff.comp xExpansion) a = c) with hc | hc <;>
        simp only [RingHom.comp_apply] at hc ⊢ <;>
        simp [hc]
    rw [Finset.prod_congr rfl fun c _ => e c, Finset.prod_mul_distrib, Finset.prod_ite_eq,
      if_pos (h a (by simp)), prod_linearProd_filter T L fun b hb => h b (by simp [hb]),
      linearProd_cons]

/-- The residue of linear factors through one point. -/
theorem map_linearProd {L : List xSeries} {c : ℂ}
    (h : ∀ a ∈ L, (PowerSeries.constantCoeff.comp xExpansion) a = c) :
    (linearProd L).map (PowerSeries.constantCoeff.comp xExpansion) =
      (Polynomial.X - Polynomial.C c) ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [linearProd_cons, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons,
      pow_succ']

/-- A translation moves the roots of linear factors. -/
theorem linearProd_comp (L : List xSeries) (t : xSeries) :
    (linearProd L).comp (Polynomial.X + Polynomial.C t) = linearProd (L.map fun a => a - t) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [linearProd_cons, mul_comp, ih, List.map_cons, linearProd_cons, sub_comp, X_comp, C_comp,
      map_sub]
    ring

/-- A product of linear factors with a reduced blow-down has distinct roots. -/
theorem nodup_of_squarefree : ∀ {L : List xSeries},
    Squarefree (toSeries ((linearProd L).scaleRoots xVar)) → L.Nodup
  | [], _ => List.nodup_nil
  | a :: L, h => by
    rw [linearProd_cons, mul_scaleRoots_of_noZeroDivisors, map_mul] at h
    refine List.nodup_cons.2 ⟨fun ha => ?_, nodup_of_squarefree h.of_mul_right⟩
    obtain ⟨Q, hQ⟩ : (Polynomial.X - Polynomial.C a) ∣ linearProd L :=
      List.dvd_prod (List.mem_map.2 ⟨a, ha, rfl⟩)
    rw [hQ, mul_scaleRoots_of_noZeroDivisors, map_mul, ← mul_assoc] at h
    have hu := MvPowerSeries.isUnit_constantCoeff _
      ((h _ (dvd_mul_right _ _)).map (Subalgebra.val _))
    have h1 := map_scaleRoots_xVar (monic_X_sub_C a)
    rw [natDegree_X_sub_C] at h1
    exact hu.ne_zero (constantCoeff_toSeries_eq_zero Nat.one_pos h1)

/-- The pattern of one cluster, from the link laws of germs with smaller singular part. -/
theorem hasPattern_cluster {d' : ℕ}
    (IH : ∀ (f : convergentSeries) (gs : List convergentSeries),
      (f = 1 ∨ ∃ m, 2 ≤ m ∧ IsOrder f m ∧ milnorNumber f < d') → (∀ g ∈ gs, IsOrder g 1) →
        ∀ F, Associated F (f * gs.prod) → Squarefree F → constantCoeff F.1 = 0 → R.HasLinkLaw F)
    {Pf : Polynomial xSeries} {k : ℕ} (c : ℂ) (L : List xSeries) (hPm : Pf.Monic)
    (hPres : Pf.map (PowerSeries.constantCoeff.comp xExpansion) =
      (Polynomial.X - Polynomial.C c) ^ k)
    (hL : ∀ a ∈ L, (PowerSeries.constantCoeff.comp xExpansion) a = c) (hpos : 0 < k + L.length)
    (hμ : ∀ o, 2 ≤ o →
      IsOrder (toSeries (Pf.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c)))) o →
        milnorNumber (toSeries (Pf.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c)))) <
          d')
    {n : ℕ} (S : RootSystem n) (hS : S.IsSliceRoots (Pf * linearProd L)) :
    R.HasPattern S (symSeries ((Pf * linearProd L).map xExpansion)) := by
  refine hasPattern_of_translate _ hS.1 S hS c fun S' hS' => ?_
  have hPmul : (Pf * linearProd L).map (PowerSeries.constantCoeff.comp xExpansion) =
      (Polynomial.X - Polynomial.C c) ^ (k + L.length) := by
    rw [Polynomial.map_mul, hPres, map_linearProd hL, pow_add]
  have hkn : k + L.length = n := by
    have := congrArg Polynomial.natDegree hPmul
    rwa [hS.1.natDegree_map, hS.2.1, natDegree_pow, natDegree_X_sub_C, mul_one, eq_comm] at this
  have hfc0 := map_comp_X_add_C hPres
  have h0 := map_comp_X_add_C hPmul
  rw [hkn] at h0
  obtain ⟨hc, hp⟩ := hS'.parametrizes (hkn ▸ hpos) h0
  have hsq := fun Ns (hN : IsStaircase n Ns) =>
    squarefree_toSeries_mul_staircase hS' h0 hN
  refine hasPattern_of_hasLinkLaw R _ hS'.1 hS'.2.1 h0 S' hc hp hsq (hkn ▸ hpos) fun Ns hN => ?_
  set fc := toSeries (Pf.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c)))
  set F := toSeries ((Pf * linearProd L).comp
      (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))) *
    (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod with hF
  have hF0 : constantCoeff F.1 = 0 := by
    rw [hF, Subalgebra.coe_mul, map_mul,
      constantCoeff_toSeries_eq_zero (hkn ▸ hpos) h0, zero_mul]
  let gs := (L.map fun a =>
      toSeries (Polynomial.X - Polynomial.C (a - algebraMap ℂ xSeries c))) ++
    Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0
  have hgs : ∀ g ∈ gs, IsOrder g 1 := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    · refine isOrder_linearFactor ?_
      have e := hL a ha
      rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
      simp only [xExpansion, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
        Finsupp.single_zero] at e
      show MvPowerSeries.coeff 0 (a.1.1 - (algebraMap ℂ xSeries c).1.1) = 0
      rw [map_sub, e]
      show c - MvPowerSeries.coeff 0 (MvPowerSeries.C c) = 0
      simp
    · exact isOrder_staircaseBranch (hN.one_lt a ha)
  have hprod : F = fc * gs.prod := by
    rw [hF, mul_comp, map_mul, linearProd_comp, List.prod_append, mul_assoc, linearProd,
      map_list_prod, List.map_map, List.map_map]
    rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine IH 1 gs (Or.inl rfl) hgs F ?_ (hsq Ns hN) hF0
    have e : Pf = 1 := hPm.natDegree_eq_zero.1 (by
      rw [← hPm.natDegree_map (PowerSeries.constantCoeff.comp xExpansion), hPres,
        pow_zero, natDegree_one])
    rw [hprod, show fc = 1 by simp [fc, e]]
  obtain ⟨o, ho⟩ := exists_isOrder (g := fc) (fun e => (hsq Ns hN).ne_zero (by
    show F = 0
    rw [hprod, e, zero_mul]))
  have ho1 : 1 ≤ o := ho.pos (constantCoeff_toSeries_eq_zero hk hfc0)
  rcases ho1.eq_or_lt with rfl | ho2
  · exact IH 1 (fc :: gs) (Or.inl rfl) (List.forall_mem_cons.2 ⟨ho, hgs⟩) F
      (by rw [hprod, List.prod_cons, one_mul]) (hsq Ns hN) hF0
  · exact IH fc gs (Or.inr ⟨o, ho2, ho, hμ o ho2 ho⟩) hgs F (by rw [hprod]) (hsq Ns hN) hF0

variable (R)

/-- **The link law** for a germ with singular part of Milnor number below `d` and smooth germs. -/
theorem hasLinkLaw_of_lt (d : ℕ) : ∀ (f : convergentSeries) (gs : List convergentSeries),
    (f = 1 ∨ ∃ m, 2 ≤ m ∧ IsOrder f m ∧ milnorNumber f < d) → (∀ g ∈ gs, IsOrder g 1) →
      ∀ F, Associated F (f * gs.prod) → Squarefree F → constantCoeff F.1 = 0 →
        R.HasLinkLaw F := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro f gs hf hgs F hF hsq hF0 n u S hn hu hform hc hp w hw
  have hpos : 0 < n := hn.pos hF0
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_rotate hu
  have hn' : IsOrder (ρ F) n := (hρ F).2.2 n hn
  have hform' : ∀ g k, form g k u = form (ρ g) k (0, 1) := fun g k => by
    rw [(hρ g).2.1, rotate_axis]
  have hy' : IsYRegular n (ρ F) :=
    ⟨fun j hj => hn'.1 _ (by simpa using hj), by rw [← form_axis, ← hform']; exact hform⟩
  have hsq' : Squarefree (ρ F) := fun x hx => by
    have h := map_dvd ρ.symm hx
    rw [map_mul, AlgEquiv.symm_apply_apply] at h
    simpa using (hsq _ h).map ρ
  have hF' : Associated (ρ F) (ρ f * (gs.map ρ).prod) := by
    rw [← map_list_prod, ← map_mul]
    exact hF.map ρ
  have hp' : S.Parametrizes (germFun (ρ F)) := hp.congr (hρ F).1
  obtain ⟨a, ha⟩ := hF'.symm
  obtain ⟨i₀, j₀, hij₀, hfg, -, ha'⟩ :=
    exists_of_mul_transverse (ha.symm ▸ hn') (ha.symm ▸ hy')
  obtain rfl : j₀ = 0 := by
    by_contra hne
    have := MvPowerSeries.isUnit_constantCoeff _
      ((Units.isUnit a).map (Subalgebra.val convergentSeries))
    refine this.ne_zero ?_
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using ha'.1 0 (Nat.pos_of_ne_zero hne)
  obtain rfl : i₀ = n := by omega
  obtain ⟨i, j, hij, hfi, hgj⟩ := exists_of_mul_transverse hfg.1 hfg.2
  obtain ⟨L, hLlen, hL⟩ := exists_linearFactors (gs.map ρ)
    (List.forall_mem_map.2 fun g hg => (hρ g).2.2 1 (hgs g hg)) hgj.1 hgj.2
  obtain ⟨V, hV, hVdeg, hVf, hVcases⟩ : ∃ V : Polynomial xSeries, V.Monic ∧ V.natDegree = i ∧
      Associated (ρ f) (toSeries (V.scaleRoots xVar)) ∧
        (V = 1 ∨ 2 ≤ i ∧ milnorNumber (ρ f) < d) := by
    rcases hf with rfl | ⟨m, hm, hfm, hμ⟩
    · refine ⟨1, monic_one, ?_, by simp, Or.inl rfl⟩
      simpa using isOrder_one.unique (by simpa using hfi.1)
    · obtain rfl : m = i := ((hρ f).2.2 m hfm).unique hfi.1
      obtain ⟨V, hV, hdeg, hVf⟩ := exists_scaleRoots hfi.1 (by rw [form_axis]; exact hfi.2.2)
      exact ⟨V, hV, hdeg, hVf,
        Or.inr ⟨hm, by rwa [milnorNumber_eq_of_rotate hu (hρ f).1]⟩⟩
  set W₀ := V * linearProd L with hW₀
  have hW₀m : W₀.Monic := hV.mul (monic_linearProd L)
  have hW₀d : W₀.natDegree = i₀ := by
    rw [hW₀, hV.natDegree_mul (monic_linearProd L), natDegree_linearProd, hVdeg, hLlen, hij]
  set W := W₀.scaleRoots xVar with hW
  have hWm : W.Monic := (monic_scaleRoots_iff _).2 hW₀m
  have hWd : W.natDegree = i₀ := by rw [hW, natDegree_scaleRoots, hW₀d]
  have hWF : Associated (ρ F) (toSeries W) := by
    rw [hW, hW₀, mul_scaleRoots_of_noZeroDivisors, map_mul]
    exact hF'.trans (hVf.mul_mul hL)
  have hS := isSliceRoots_of_parametrizes hWm hWd hWF S hc hp'
  obtain ⟨S₀, hN₀, hS₀, hroot⟩ := exists_strictSystem S hS hW₀m
  -- the pattern of the blown-up germ
  have hpat : R.HasPattern S₀ (symSeries (W₀.map xExpansion)) := by
    rcases hVcases with rfl | ⟨hi2, hμ⟩
    · obtain rfl : L.length = i₀ := by rw [← hW₀d, hW₀, one_mul, natDegree_linearProd]
      have hnd : L.Nodup := nodup_of_squarefree (by
        rw [one_mul] at hW₀
        rw [← hW₀, ← hW]
        exact (hWF.squarefree_iff).1 hsq')
      have e : W₀ = ∏ k : Fin L.length, (Polynomial.X - Polynomial.C (L.get k)) := by
        rw [hW₀, one_mul, linearProd, ← List.prod_ofFn]
        congr 1
        conv_lhs => rw [← List.ofFn_get L]
        rw [List.map_ofFn]
        rfl
      rw [e] at hS₀ ⊢
      exact hasPattern_linearProduct R L.get (List.nodup_iff_injective_get.1 hnd) S₀ hS₀
    · set T₀ := (V.map (PowerSeries.constantCoeff.comp xExpansion)).roots.toFinset
      set T := T₀ ∪ (L.map (PowerSeries.constantCoeff.comp xExpansion)).toFinset with hT
      set k := fun c => (V.map (PowerSeries.constantCoeff.comp xExpansion)).roots.count c with hk
      have hres : V.map (PowerSeries.constantCoeff.comp xExpansion) =
          ∏ c ∈ T, (Polynomial.X - Polynomial.C c) ^ k c := by
        conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hV.map _)]
        rw [Finset.prod_multiset_map_count]
        exact Finset.prod_subset Finset.subset_union_left fun c _ hc => by
          rw [Multiset.count_eq_zero.2 fun h => hc (Multiset.mem_toFinset.2 h), pow_zero]
      obtain ⟨Pf, hVe, hPf⟩ := exists_splitting V hV T k hres
      let P := fun c =>
        Pf c * linearProd (L.filter fun a => (PowerSeries.constantCoeff.comp xExpansion) a = c)
      have hWe : W₀ = ∏ c ∈ T, P c := by
        rw [Finset.prod_mul_distrib, ← hVe, prod_linearProd_filter T L fun a ha =>
          Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem ha))]
      have hTne : T.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro e
        have := congrArg Polynomial.natDegree hres
        rw [e, Finset.prod_empty, natDegree_one, hV.natDegree_map, hVdeg] at this
        omega
      have hLc : ∀ c, ∀ a ∈ L.filter (fun a => (PowerSeries.constantCoeff.comp xExpansion) a = c),
          (PowerSeries.constantCoeff.comp xExpansion) a = c := fun c a ha =>
        by simpa using (List.mem_filter.1 ha).2
      have hPm : ∀ c ∈ T, (P c).Monic := fun c hc => (hPf c hc).1.mul (monic_linearProd _)
      rw [hWe] at hS₀ ⊢
      refine hasPattern_of_clusters T hTne P hPm (fun c hc => ?_) (fun c hc S' hS' => ?_) S₀ hS₀
      · have h := (Polynomial.map_mul (PowerSeries.constantCoeff.comp xExpansion)).trans
          (congrArg₂ (· * ·) (hPf c hc).2 (map_linearProd (hLc c)))
        have hd := congrArg Polynomial.natDegree h
        rw [← pow_add] at h hd
        rw [(hPm c hc).natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at hd
        rw [hd]
        exact h
      refine hasPattern_cluster (IH (milnorNumber (ρ f)) hμ) c _ (hPf c hc).1 (hPf c hc).2
        (hLc c) ?_ (fun o ho hoo => ?_) S' hS'
      · rcases Finset.mem_union.1 hc with h | h
        · exact Nat.add_pos_left (Multiset.count_pos.2 (Multiset.mem_toFinset.1 h)) _
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
          exact Nat.add_pos_right _ (List.length_pos_of_mem
            (List.mem_filter.2 ⟨ha, by simp⟩))
      · have hdk : (Pf c).natDegree = k c := by
          rw [← (hPf c hc).1.natDegree_map (PowerSeries.constantCoeff.comp xExpansion),
            (hPf c hc).2, natDegree_pow,
            natDegree_X_sub_C, mul_one]
        have hPpos : 0 < (Pf c).natDegree := by
          refine Nat.pos_of_ne_zero fun e => ?_
          rw [(hPf c hc).1.natDegree_eq_zero.1 e, one_comp, map_one] at hoo
          have := isOrder_one.unique hoo
          omega
        refine milnorNumber_lt_of_factor (Squarefree.of_mul_left
            ((hF'.squarefree_iff).1 hsq')) hi2 hfi.1
          (by rw [form_axis]; exact hfi.2.2) (Q := ∏ e ∈ T.erase c, Pf e)
          (hVe.trans (Finset.mul_prod_erase _ _ hc).symm) (hPf c hc).1
          (monic_prod_of_monic _ _ fun e he => (hPf e (Finset.mem_of_mem_erase he)).1) hVdeg hVf
          hPpos c (by rw [(hPf c hc).2, hdk]) ?_
        rw [(hPf c hc).2, Polynomial.map_prod]
        refine IsCoprime.prod_right fun e he => ?_
        rw [(hPf e (Finset.mem_of_mem_erase he)).2]
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.2 fun e' : c = e => Finset.ne_of_mem_erase he e'.symm).isUnit).pow
  -- one twist
  have htwist : R.HasPattern S (symSeries (W.map xExpansion)) := by
    have e : twistPoly (W₀.map xExpansion) = W.map xExpansion := by
      rw [twistPoly, hW, Polynomial.map_scaleRoots _ _ _ (by simp [hW₀m.leadingCoeff]),
        xExpansion_xVar]
    rw [← e, twistSeries_symSeries _ (hW₀m.map _)]
    exact (hasPattern_twist R hpat).of_relabel (Equiv.refl _) hN₀ fun i => (hroot i).symm
  have hres0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree := by
    rw [hWd, ← hW₀d]
    exact map_scaleRoots_xVar hW₀m
  rw [htwist w hw, map_smul, smul_eq_mul, mul_assoc, ev_pattern R i₀ _ (fun l μ hμ =>
      repr_coeff_symSeries_eq_zero _ (hWm.map _) l μ (by rwa [hWm.natDegree_map, hWd])),
    ← germSeries_algEquiv ρ F, germSeries_of_associated hWF,
    germSeries_toSeries W hWm hres0]

/-- **The link law of a reduced germ.** -/
theorem hasLinkLaw_of_squarefree {f : convergentSeries}
    (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f) : R.HasLinkLaw f := by
  obtain ⟨m, hm⟩ := exists_isOrder hf.ne_zero
  rcases (show 1 ≤ m from hm.pos hf0).eq_or_lt with rfl | h2
  · exact hasLinkLaw_of_lt R 0 1 [f] (Or.inl rfl) (by simpa using hm) f (by simp) hf hf0
  · exact hasLinkLaw_of_lt R (milnorNumber f + 1) f [] (Or.inr ⟨m, h2, hm, Nat.lt_succ_self _⟩)
      (by simp) f (by simp) hf hf0

end SkeinStructure.PlaneCurve
