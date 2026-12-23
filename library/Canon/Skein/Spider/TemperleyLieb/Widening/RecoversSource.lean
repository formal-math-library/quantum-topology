import Canon.Skein.Spider.TemperleyLieb.Sanity


open MvPolynomial Spider.CrossinglessMatching LieAlgebra.SpecialLinear
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open Spider Spider.CrossinglessMatching TemperleyLiebSanity

namespace TemperleyLiebSanity


theorem capAt_eq_of_le {R : Type*} [CommRing R] (δ : R) {N j : ℕ} (hj : N + 2 ≤ j) :
    capAt R δ N j = rotateLin R N j ∘ₗ capFront R δ N := by
  have h0 : rotateLin R (N + 2) 0 = LinearMap.id := by
    rw [rotateLin, Function.iterate_zero, Finsupp.lmapDomain_id]
  rw [capAt, Nat.sub_eq_zero_of_le hj, h0, LinearMap.comp_id]

theorem capAt_single_of_le {R : Type*} [CommRing R] (δ : R) {N j : ℕ} (hj : j ≤ N + 1)
    (m : Spider.CrossinglessMatching (N + 2)) :
    capAt R δ N j (Finsupp.single m 1) =
      (if m.partner ⟨j, by omega⟩ = ⟨(j + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩ then δ
        else 1) • Finsupp.single (rotate^[j] (rotate^[N + 2 - j] m).capMatching) 1 := by
  have hF : Function.Injective (finRotate (N + 2))^[N + 2 - j] :=
    (finRotate (N + 2)).injective.iterate _
  have h0 : (finRotate (N + 2))^[N + 2 - j] ⟨j, by omega⟩ = 0 := Fin.ext (by
    rw [finRotate_iterate_val, Fin.val_zero, show j + (N + 2 - j) = N + 2 by omega,
      Nat.mod_self])
  have h1 : (finRotate (N + 2))^[N + 2 - j] ⟨(j + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩ = 1 :=
    Fin.ext (by
      rw [finRotate_iterate_val, Fin.val_one, Nat.mod_add_mod,
        show j + 1 + (N + 2 - j) = 1 + (N + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])
  have key : (rotate^[N + 2 - j] m).partner 0 = 1 ↔
      m.partner ⟨j, by omega⟩ = ⟨(j + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩ := by
    rw [← h0, rotate_iterate_partner, ← h1]
    exact hF.eq_iff
  simp only [capAt, LinearMap.comp_apply, rotateLin_single, capFront_single, map_smul, key]

theorem capAt_single_arc {R : Type*} [CommRing R] (δ : R) {N j : ℕ} (hj : j ≤ N)
    (m : Spider.CrossinglessMatching (N + 2)) :
    ∃ M : Spider.CrossinglessMatching N,
      capAt R δ N j (Finsupp.single m 1) =
          (if m.partner ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ then δ else 1) •
            Finsupp.single M 1 ∧
        ∀ (l : Fin N) (x : Fin (N + 2)),
          (x : ℕ) = (if (l : ℕ) < j then (l : ℕ) else (l : ℕ) + 2) →
          (if (M.partner l : ℕ) < j then (M.partner l : ℕ) else (M.partner l : ℕ) + 2) =
            ((if m.partner x = ⟨j, by omega⟩ then m.partner ⟨j + 1, by omega⟩
              else if m.partner x = ⟨j + 1, by omega⟩ then m.partner ⟨j, by omega⟩
              else m.partner x : Fin (N + 2)) : ℕ) := by
  have hm : ∀ a b n : ℕ, a = b + n → b < n → a % n = b := by
    intro a b n h hb; subst h; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have e : (⟨(j + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩ : Fin (N + 2)) = ⟨j + 1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  refine ⟨rotate^[j] (rotate^[N + 2 - j] m).capMatching, ?_, ?_⟩
  · rw [capAt_single_of_le δ (by omega) m, e]
  intro l x hx
  have hFinj : Function.Injective (finRotate (N + 2))^[N + 2 - j] :=
    (finRotate (N + 2)).injective.iterate _
  obtain ⟨i', hi', hl⟩ : ∃ i' : Fin N, (i' : ℕ) + 2 = ((x : ℕ) + (N + 2 - j)) % (N + 2) ∧
      (l : ℕ) = ((i' : ℕ) + j) % N := by
    by_cases hlj : (l : ℕ) < j
    · rw [if_pos hlj] at hx
      refine ⟨⟨l + N - j, by omega⟩, ?_, ?_⟩
      · show (l : ℕ) + N - j + 2 = ((x : ℕ) + (N + 2 - j)) % (N + 2)
        rw [hx, Nat.mod_eq_of_lt (by omega)]; omega
      · show (l : ℕ) = ((l : ℕ) + N - j + j) % N
        rw [hm ((l : ℕ) + N - j + j) l N (by omega) l.isLt]
    · rw [if_neg hlj] at hx
      refine ⟨⟨l - j, by omega⟩, ?_, ?_⟩
      · show (l : ℕ) - j + 2 = ((x : ℕ) + (N + 2 - j)) % (N + 2)
        rw [hx, hm ((l : ℕ) + 2 + (N + 2 - j)) ((l : ℕ) + 2 - j) (N + 2) (by omega) (by omega)]
        omega
      · show (l : ℕ) = ((l : ℕ) - j + j) % N
        rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hR (z : Fin (N + 2)) : (rotate^[N + 2 - j] m).partner ((finRotate (N + 2))^[N + 2 - j] z) =
      (finRotate (N + 2))^[N + 2 - j] (m.partner z) := rotate_iterate_partner _ m z
  have hX : i'.addNat 2 = (finRotate (N + 2))^[N + 2 - j] x :=
    Fin.ext (by rw [Fin.val_addNat, finRotate_iterate_val]; exact hi')
  have h0 : (finRotate (N + 2))^[N + 2 - j] ⟨j, by omega⟩ = 0 := Fin.ext (by
    rw [finRotate_iterate_val, Fin.val_zero, show j + (N + 2 - j) = N + 2 by omega,
      Nat.mod_self])
  have h1 : (finRotate (N + 2))^[N + 2 - j] ⟨j + 1, by omega⟩ = 1 := Fin.ext (by
    rw [finRotate_iterate_val, Fin.val_one, hm (j + 1 + (N + 2 - j)) 1 (N + 2) (by omega)
      (by omega)])
  have hE : (rotate^[N + 2 - j] m).capEnd (i'.addNat 2) = (finRotate (N + 2))^[N + 2 - j]
      (if m.partner x = ⟨j, by omega⟩ then m.partner ⟨j + 1, by omega⟩
        else if m.partner x = ⟨j + 1, by omega⟩ then m.partner ⟨j, by omega⟩
        else m.partner x) := by
    unfold capEnd
    rw [hX, ← h0, ← h1]
    simp only [hR, hFinj.eq_iff]
    split_ifs <;> rfl
  have key (y : Fin (N + 2)) (hy2 : 2 ≤ ((y : ℕ) + (N + 2 - j)) % (N + 2)) :
      (if (((y : ℕ) + (N + 2 - j)) % (N + 2) - 2 + j) % N < j then
          (((y : ℕ) + (N + 2 - j)) % (N + 2) - 2 + j) % N
        else (((y : ℕ) + (N + 2 - j)) % (N + 2) - 2 + j) % N + 2) = y := by
    by_cases hyj : (y : ℕ) < j
    · rw [Nat.mod_eq_of_lt (show (y : ℕ) + (N + 2 - j) < N + 2 by omega)] at hy2 ⊢
      rw [hm ((y : ℕ) + (N + 2 - j) - 2 + j) y N (by omega) (by omega), if_pos hyj]
    · rw [hm ((y : ℕ) + (N + 2 - j)) ((y : ℕ) - j) (N + 2) (by omega) (by omega)] at hy2 ⊢
      rw [Nat.mod_eq_of_lt (show (y : ℕ) - j - 2 + j < N by omega), if_neg (by omega)]
      omega
  have h2 := SpiderTemperleyLiebFallback.two_le_capEnd (rotate^[N + 2 - j] m) i'
  have hC : ((rotate^[N + 2 - j] m).capMatching.partner i' : ℕ) =
      ((rotate^[N + 2 - j] m).capEnd (i'.addNat 2) : ℕ) - 2 := rfl
  rw [hE, finRotate_iterate_val] at h2 hC
  rw [rotate_iterate_partner_val j _ i' l hl, hC]
  exact key _ h2

def arc6 : Spider.CrossinglessMatching 6 :=
  ⟨![5, 2, 1, 4, 3, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

theorem capAt_int_arc6_three :
    capAt ℤ (-2) 4 3 (Finsupp.single arc6 1) = (-2 : ℤ) • Finsupp.single (rainbow 2) 1 ∧
      capAt ℤ (-2) 4 3 (Finsupp.single arc6 1) ≠
        (rotateLin ℤ 4 3 ∘ₗ capFront ℤ (-2) 4) (Finsupp.single arc6 1) := by
  have hv : capAt ℤ (-2) 4 3 (Finsupp.single arc6 1) =
      (-2 : ℤ) • Finsupp.single (rainbow 2) 1 := by
    rw [capAt_single_of_le (-2 : ℤ) (by omega), if_pos (by decide +kernel)]
    refine congrArg (fun m => (-2 : ℤ) • Finsupp.single m (1 : ℤ))
      (Spider.CrossinglessMatching.ext (funext fun i => ?_))
    revert i; decide +kernel
  have hf : (rotateLin ℤ 4 3 ∘ₗ capFront ℤ (-2) 4) (Finsupp.single arc6 1) =
      Finsupp.single par4 1 := by
    rw [LinearMap.comp_apply, capFront_single, if_neg (by decide +kernel), one_smul,
      rotateLin_single]
    refine congrArg (fun m => Finsupp.single m (1 : ℤ))
      (Spider.CrossinglessMatching.ext (funext fun i => ?_))
    revert i; decide +kernel
  have hr : (rainbow 2 : Spider.CrossinglessMatching 4) ≠ par4 := fun e => by
    have := congrArg (fun m : Spider.CrossinglessMatching 4 => m.partner 0) e
    revert this; decide
  refine ⟨hv, fun h => ?_⟩
  have h2 := congrArg (fun x : WebSpace ℤ 4 => x (rainbow 2)) (hv.symm.trans (h.trans hf))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hr] at h2
  norm_num at h2


theorem a1Web_loop_int :
    a1Web ℤ (-2) (SpiderTerm.stitch (FreeMonoid.of ()) 1 (SpiderTerm.bare (FreeMonoid.of ())) :
      SpiderTerm.Web (FreeMonoid Unit) 1) =
      ((-2 : ℤ) • Finsupp.single (Spider.CrossinglessMatching.rainbow 0) 1 :
        Spider.CrossinglessMatching.WebSpace ℤ 0) := by
  have hs (M : Spider.CrossinglessMatching (1 + 1 + 0)) :
      stitchLin ℤ (-2) 1 0 (Finsupp.single M 1) =
        ((-2 : ℤ) • Finsupp.single (rainbow 0) 1 : WebSpace ℤ 0) := by
    rw [stitchLin, LinearMap.comp_apply, LinearMap.comp_apply, castLin_single, capAt,
      LinearMap.comp_apply, LinearMap.comp_apply, rotateLin_single, capFront_single,
      if_pos (partner_zero_of_two _), map_smul, rotateLin_single, stitchLin, map_smul,
      castLin_single]
    congr 2
    ext i; exact i.elim0
  unfold a1Web
  simp only [SpiderData.compoundWeb]
  erw [spider_stitch_single (-2 : ℤ) s1 1 _ (by rfl)]
  exact hs _


theorem sameClasp_cons (a : ℕ) (ns : List ℕ) (i j : ℕ) :
    SameClasp (a :: ns) i j ↔
      (i < a ∧ j < a) ∨ (a ≤ i ∧ a ≤ j ∧ SameClasp ns (i - a) (j - a)) := by
  unfold SameClasp
  constructor
  · rintro ⟨l, hl, h⟩
    rcases l with _ | l
    · left
      simp only [List.take_zero, List.sum_nil, zero_add, List.take_succ_cons, List.take_zero,
        List.sum_cons, List.sum_nil, add_zero] at h
      omega
    · right
      simp only [List.take_succ_cons, List.sum_cons, List.length_cons] at h hl
      exact ⟨by omega, by omega, l, by omega, by omega, by omega, by omega, by omega⟩
  · rintro (h | ⟨ha, hb, l, hl, h⟩)
    · exact ⟨0, by simp, by simp only [List.take_zero, List.sum_nil, List.take_succ_cons,
        List.sum_cons, add_zero]; omega⟩
    · refine ⟨l + 1, by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons]
      omega

theorem sameClasp_filter_ne_zero (ns : List ℕ) (i j : ℕ) :
    SameClasp (ns.filter (· ≠ 0)) i j ↔ SameClasp ns i j := by
  induction ns generalizing i j with
  | nil => exact Iff.rfl
  | cons a ns ih =>
    by_cases ha : a = 0
    · subst ha
      rw [List.filter_cons_of_neg (by simp), ih, sameClasp_cons]
      simp only [Nat.not_lt_zero, and_self, false_or, zero_le, true_and, Nat.sub_zero]
    · rw [List.filter_cons_of_pos (by simpa using ha), sameClasp_cons, sameClasp_cons, ih]

theorem sameClasp_zero_entries : SameClasp [0, 2] 0 1 ∧ ¬ SameClasp [2, 0, 2] 1 2 := by
  unfold SameClasp; decide

theorem sum_filter_ne_zero (ns : List ℕ) : ns.sum = (ns.filter (· ≠ 0)).sum := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    by_cases ha : a = 0
    · subst ha
      rw [List.filter_cons_of_neg (by simp), List.sum_cons, zero_add, ih]
    · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, List.sum_cons, ih]

theorem isClasped_filter_ne_zero (ns : List ℕ) (m : Spider.CrossinglessMatching ns.sum) :
    IsClasped (ns.filter (· ≠ 0)) (m.cast (sum_filter_ne_zero ns)) ↔ IsClasped ns m := by
  have h := sum_filter_ne_zero ns
  unfold IsClasped
  constructor
  · intro H i
    simpa only [sameClasp_filter_ne_zero, cast_partner_val, Fin.cast_cast, Fin.cast_eq_self,
      Fin.val_cast] using H (Fin.cast h i)
  · intro H i
    simpa only [sameClasp_filter_ne_zero, cast_partner_val, Fin.val_cast] using
      H (Fin.cast h.symm i)

theorem isClasped_zero_entries :
    IsClasped [0, 2, 0, 2] (rainbow 2) ∧ ¬ IsClasped [0, 2, 0, 2] par4 := by
  unfold IsClasped SameClasp; decide

theorem claspedWebSpace_eq_span (R : Type*) [CommRing R] (ns : List ℕ) :
    claspedWebSpace R ns =
      Submodule.span R ((fun m => Finsupp.single m (1 : R)) '' {m | IsClasped ns m}) :=
  Finsupp.supported_eq_span_single R _

theorem mem_claspedWebSpace_filter_ne_zero (R : Type*) [CommRing R] (ns : List ℕ)
    (x : WebSpace R ns.sum) :
    castLin R (sum_filter_ne_zero ns) x ∈ claspedWebSpace R (ns.filter (· ≠ 0)) ↔
      x ∈ claspedWebSpace R ns := by
  classical
  have h := sum_filter_ne_zero ns
  have hinj : ∀ {n n' : ℕ} (e : n = n'),
      Function.Injective (Spider.CrossinglessMatching.cast e) := by
    intro n n' e; subst e; exact fun _ _ h => h
  rw [claspedWebSpace, claspedWebSpace, Finsupp.mem_supported, Finsupp.mem_supported, castLin,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective (hinj h), Finset.coe_image,
    Set.image_subset_iff]
  exact Iff.of_eq (congrArg _ (Set.ext fun m => isClasped_filter_ne_zero ns m))

theorem claspedWebSpace_int_zero_entries :
    (Finsupp.single (rainbow 2) 1 : WebSpace ℤ 4) ∈ claspedWebSpace ℤ [0, 2, 0, 2] ∧
      (Finsupp.single par4 1 : WebSpace ℤ 4) ∉ claspedWebSpace ℤ [0, 2, 0, 2] :=
  ⟨Finsupp.single_mem_supported ℤ 1 isClasped_zero_entries.1, fun h => one_ne_zero
    (Finsupp.single_eq_same.symm.trans
      ((Finsupp.mem_supported' ℤ _).1 h par4 isClasped_zero_entries.2))⟩

theorem claspedWebQuotient_equiv (R : Type*) [CommRing R] (ns : List ℕ) :
    ∃ e : ClaspedWebQuotient R ns ≃ₗ[R] claspedWebSpace R ns,
      ∀ x : claspedWebSpace R ns, e (Submodule.Quotient.mk (x : WebSpace R ns.sum)) = x := by
  have hu : {m : Spider.CrossinglessMatching ns.sum | ¬ m.IsClasped ns} ∪
      {m | m.IsClasped ns} = Set.univ := by
    ext m
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (em _).symm
  have hc : IsCompl
      (Finsupp.supported R R {m : Spider.CrossinglessMatching ns.sum | ¬ m.IsClasped ns})
      (claspedWebSpace R ns) := by
    refine ⟨Finsupp.disjoint_supported_supported
      (Set.disjoint_left.2 fun _ h h' => h h'), ?_⟩
    rw [codisjoint_iff, claspedWebSpace, ← Finsupp.supported_union, hu, Finsupp.supported_univ]
  exact ⟨Submodule.quotientEquivOfIsCompl _ _ hc,
    Submodule.quotientEquivOfIsCompl_apply_mk_right hc⟩

theorem claspedWebQuotient_int_zero_entries :
    Submodule.mkQ _ (Finsupp.single par4 1 : WebSpace ℤ 4) =
        (0 : ClaspedWebQuotient ℤ [0, 2, 0, 2]) ∧
      Submodule.mkQ _ (Finsupp.single (rainbow 2) 1 : WebSpace ℤ 4) ≠
        (0 : ClaspedWebQuotient ℤ [0, 2, 0, 2]) := by
  refine ⟨(Submodule.Quotient.mk_eq_zero _).2
    (Finsupp.single_mem_supported ℤ 1 isClasped_zero_entries.2), fun h => ?_⟩
  have h' := (Finsupp.mem_supported' ℤ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h) (rainbow 2)
    (fun hr => hr isClasped_zero_entries.1)
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans h')

end TemperleyLiebSanity
