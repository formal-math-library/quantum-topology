/-
The quantum bracelets of a marked surface span the algebra of links.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main

/-!
# The quantum bracelets span

In the algebra of links of a marked surface with its marked points on the boundary, the quantum
bracelets of the integer laminations span: a simple multicurve is, up to a power of `v`, the
product of the powers of the curves of a lamination, and the powers of a loop are combinations of
its Chebyshev polynomials.

## Main results

* `FurtherProofs.MullerBracelet.span_quantumBracelet`: the bracelets span.
-/

noncomputable section

open Polynomial Set

namespace FurtherProofs.MullerBracelet

open Canon Canon.MarkedSurface

/-- The polynomial by which a loop of weight `k` enters a bracelet; weight `0` means no loop. -/
def loopPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  if k = 0 then 1 else Chebyshev.C R k

/-- The powers of the variable are combinations of `1` and the Chebyshev polynomials. -/
theorem X_pow_mem_span_loopPoly (R : Type*) [CommRing R] (n : ℕ) :
    (X ^ n : R[X]) ∈ Submodule.span R (range (loopPoly R)) := by
  have hsub : ∀ k, loopPoly R k ∈ Submodule.span R (range (loopPoly R)) := fun k =>
    Submodule.subset_span ⟨k, rfl⟩
  have hX : ∀ k, X * loopPoly R k ∈ Submodule.span R (range (loopPoly R)) := by
    rintro (_ | _ | k)
    · have h : X * loopPoly R 0 = loopPoly R 1 := by simp [loopPoly]
      exact h ▸ hsub 1
    · have h : X * loopPoly R 1 = loopPoly R 2 + (2 : R) • loopPoly R 0 := by
        simp only [loopPoly, one_ne_zero, two_ne_zero, if_false, if_true, Nat.cast_one,
          Nat.cast_ofNat, Chebyshev.C_one, Chebyshev.C_two, smul_eq_C_mul, map_ofNat]
        ring
      exact h ▸ add_mem (hsub 2) (Submodule.smul_mem _ _ (hsub 0))
    · have h : X * loopPoly R (k + 2) = loopPoly R (k + 3) + loopPoly R (k + 1) := by
        have := Chebyshev.C_add_two R ((k + 1 : ℕ) : ℤ)
        simp only [loopPoly, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false,
          if_false]
        push_cast at this ⊢
        rw [show (k : ℤ) + 3 = k + 1 + 2 by ring, this, show (k : ℤ) + 1 + 1 = k + 2 by ring]
        ring
      exact h ▸ add_mem (hsub _) (hsub _)
  induction n with
  | zero =>
    have h : (X ^ 0 : R[X]) = loopPoly R 0 := by simp [loopPoly]
    exact h ▸ hsub 0
  | succ n ih =>
    rw [pow_succ']
    refine Submodule.span_induction (p := fun q _ => X * q ∈ _) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
      (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) ih
    rintro _ ⟨k, rfl⟩
    exact hX k

section Products

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An ordered product of combinations is a combination of ordered products. -/
theorem prod_ofFn_mem_span : ∀ {n : ℕ} {y : Fin n → A} {T : Fin n → Set A},
    (∀ i, y i ∈ Submodule.span R (T i)) →
      (List.ofFn y).prod ∈
        Submodule.span R {z | ∃ t : Fin n → A, (∀ i, t i ∈ T i) ∧ z = (List.ofFn t).prod}
  | 0, _, _, _ => Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | n + 1, y, T, h => by
    rw [List.ofFn_succ, List.prod_cons]
    have hmul := Submodule.mul_mem_mul (h 0) (prod_ofFn_mem_span fun i => h i.succ)
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_mono ?_ hmul
    rintro _ ⟨a, ha, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨Fin.cons a t, Fin.cases ha ht, by simp [List.ofFn_succ]⟩

/-- Factors `1` may be left out of an ordered product. -/
theorem prod_ofFn_eq_of_forall_notMem {M : Type*} [Monoid M] {n : ℕ} (g : Fin n → M)
    (s : Finset (Fin n)) (hs : ∀ i ∉ s, g i = 1) :
    (List.ofFn g).prod = (List.ofFn fun a => g (s.orderEmbOfFin rfl a)).prod := by
  have hsort : (List.finRange n).filter (fun i => i ∈ s) = s.sort := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (s.pairwise_sort _) ?_
    · exact ((List.pairwise_lt_finRange n).imp le_of_lt).filter _
    · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (s.sort_nodup _)).2
        fun i => by simp
  have hfil : ∀ l : List (Fin n), (l.map g).prod = ((l.filter fun i => i ∈ s).map g).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a ∈ s
      · simp [ha, ih]
      · simp [ha, ih, hs a ha]
  rw [List.ofFn_eq_map, hfil, hsort, ← Finset.listMap_orderEmbOfFin_finRange s rfl, List.map_map,
    ← List.ofFn_eq_map]
  rfl

end Products

variable {S : Canon.MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ}

/-- The ordered product of the powers of the arcs of a lamination and of Chebyshev polynomials of
its loops, some of them left out, is a multiple of a bracelet. -/
theorem prod_loopPoly_mem_span (μ : IntegerLamination S) (k : Fin μ.numCurves → ℕ) :
    (List.ofFn fun i => aeval (MullerAlgebra.mk R v (μ.componentLink i))
      (bif μ.isArc i then X ^ μ.weight i else loopPoly R (k i))).prod ∈
      Submodule.span R (range fun ν : IntegerLamination S => ν.quantumBracelet R v) := by
  classical
  let μ' : IntegerLamination S :=
    { μ with
      weight := fun i => bif μ.isArc i then μ.weight i else max (k i) 1
      weight_pos := fun i => by
        cases μ.isArc i
        · exact lt_max_of_lt_right one_pos
        · exact μ.weight_pos i }
  let s : Finset (Fin μ.numCurves) := Finset.univ.filter fun i => μ.isArc i = true ∨ k i ≠ 0
  set g : Fin μ.numCurves → MullerAlgebra S R v := fun i =>
    aeval (MullerAlgebra.mk R v (μ.componentLink i))
      (bif μ.isArc i then X ^ μ.weight i else loopPoly R (k i)) with hg
  have hs : ∀ i ∉ s, g i = 1 := fun i hi => by
    have h : ¬(μ.isArc i = true ∨ k i ≠ 0) := fun h =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    have h₁ : μ.isArc i = false := by simpa using fun e => h (Or.inl e)
    have h₂ : k i = 0 := by_contra fun e => h (Or.inr e)
    simp [hg, h₁, h₂, loopPoly]
  have hfac : (fun a => aeval (MullerAlgebra.mk R v ((μ'.restrict s).componentLink a))
      (bif (μ'.restrict s).isArc a then X ^ (μ'.restrict s).weight a else
        Chebyshev.C R ((μ'.restrict s).weight a))) = fun a => g (s.orderEmbOfFin rfl a) := by
    funext a
    set i := s.orderEmbOfFin rfl a with hi
    have hi' : μ.isArc i = true ∨ k i ≠ 0 :=
      (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl a)).2
    have h₁ : (μ'.restrict s).isArc a = μ.isArc i := rfl
    have h₂ : (μ'.restrict s).weight a = bif μ.isArc i then μ.weight i else max (k i) 1 := rfl
    have h₃ : MullerAlgebra.mk R v ((μ'.restrict s).componentLink a) =
        MullerAlgebra.mk R v (μ.componentLink i) := rfl
    rw [h₁, h₂, h₃]
    cases h : μ.isArc i
    · have hk : k i ≠ 0 := hi'.resolve_left (by simp [h])
      simp only [hg, h, cond_false, loopPoly, if_neg hk,
        max_eq_left (Nat.one_le_iff_ne_zero.2 hk)]
    · simp only [hg, h, cond_true]
  have hbr : ∃ z : ℤ, (μ'.restrict s).quantumBracelet R v = ((v ^ z : Rˣ) : R) •
      (List.ofFn fun a => g (s.orderEmbOfFin rfl a)).prod :=
    ⟨_, congrArg₂ (· • ·) rfl (congrArg (fun f => (List.ofFn f).prod) hfac)⟩
  obtain ⟨z, hz⟩ := hbr
  rw [prod_ofFn_eq_of_forall_notMem g s hs]
  have : (List.ofFn fun a => g (s.orderEmbOfFin rfl a)).prod =
      ((v ^ (-z) : Rˣ) : R) • (μ'.restrict s).quantumBracelet R v := by
    rw [hz, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A bangle is a combination of bracelets. -/
theorem quantumBangle_mem_span (μ : IntegerLamination S) : μ.quantumBangle R v ∈
    Submodule.span R (range fun ν : IntegerLamination S => ν.quantumBracelet R v) := by
  obtain ⟨y, hy⟩ := μ.quantumBangle_eq_smul_prod R v
  rw [hy]
  refine Submodule.smul_mem _ _ <| Submodule.span_le.2 ?_ (prod_ofFn_mem_span (R := R)
    (T := fun i => range fun k => aeval (MullerAlgebra.mk R v (μ.componentLink i))
      (bif μ.isArc i then X ^ μ.weight i else loopPoly R k)) fun i => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    choose k hk using ht
    obtain rfl : t = _ := funext fun i => (hk i).symm
    exact prod_loopPoly_mem_span μ k
  · cases h : μ.isArc i
    · have := Submodule.mem_map_of_mem
        (f := (aeval (R := R) (MullerAlgebra.mk R v (μ.componentLink i))).toLinearMap)
        (X_pow_mem_span_loopPoly R (μ.weight i))
      rw [Submodule.map_span, ← range_comp] at this
      simpa [Function.comp_def] using this
    · exact Submodule.subset_span ⟨0, by simp⟩

/-- A simple multicurve is, up to a power of `v`, the bangle of a lamination: one curve of each
isotopy class, with the number of the curves in the class. -/
theorem exists_mk_flatLink_eq_smul_quantumBangle (hS : S.BoundaryMarked) {G : CurveDiagram S}
    (hG : G.IsIrreducible) : ∃ (μ : IntegerLamination S) (z : ℤ),
      MullerAlgebra.mk R v hG.1.flatLink = ((v ^ z : Rˣ) : R) • μ.quantumBangle R v := by
  classical
  let r : Setoid (Fin G.numCurves) :=
    { r := fun i j => (G.single i).IsIsotopic (G.single j)
      iseqv := ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩ }
  let rep : Fin G.numCurves → Fin G.numCurves := fun i => (Quotient.mk r i).out
  have hrep : ∀ i, (G.single (rep i)).IsIsotopic (G.single i) := fun i => Quotient.mk_out i
  have hcongr : ∀ {i j}, (G.single i).IsIsotopic (G.single j) → rep i = rep j := fun h =>
    congrArg Quotient.out (Quotient.sound h)
  let J : Finset (Fin G.numCurves) := Finset.univ.image rep
  let e := J.orderEmbOfFin rfl
  have he : ∀ a, rep (e a) = e a := fun a => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (J.orderEmbOfFin_mem rfl a)
    change rep i = e a at hi
    rw [← hi]
    exact hcongr (hrep i)
  have hsurj : ∀ i, ∃ a, e a = rep i := fun i => by
    have : rep i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem rep (Finset.mem_univ i))
    exact this
  let μ : IntegerLamination S :=
    { toCurveDiagram := G.select e e.injective
      isIrreducible := ⟨hG.1.select _, fun a => hG.2 (e a)⟩
      weight := fun a => (Finset.univ.filter fun i => rep i = e a).card
      weight_pos := fun a =>
        Finset.card_pos.2 ⟨e a, Finset.mem_filter.2 ⟨Finset.mem_univ _, he a⟩⟩
      not_isotopic := fun a b hab h => hab (e.injective (by
        rw [← he a, ← he b]
        exact hcongr h)) }
  let fib : Fin J.card → List (Fin G.numCurves) := fun a =>
    (Finset.univ.filter fun i => rep i = e a).toList
  have hfib : ∀ {a i}, i ∈ fib a ↔ rep i = e a := fun {a i} => by simp [fib]
  let l : List (Fin G.numCurves) := (List.finRange J.card).flatMap fib
  have hnd : l.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => Finset.nodup_toList _,
    (List.nodup_finRange _).imp fun {a b} hab i hi hj =>
      hab (e.injective ((hfib.1 hi).symm.trans (hfib.1 hj)))⟩
  have hmem : ∀ i, i ∈ l := fun i => by
    obtain ⟨a, ha⟩ := hsurj i
    exact List.mem_flatMap.2 ⟨a, List.mem_finRange a, hfib.2 ha.symm⟩
  have hget : Function.Surjective l.get := fun i => List.get_of_mem (hmem i)
  have himg : G.image = (G.select l.get hnd.injective_get).image :=
    (hget.iUnion_comp G.component).symm
  obtain ⟨z, hz⟩ := hG.1.exists_mk_select_eq_smul_prod hS R v l.get hnd.injective_get
  obtain ⟨y, hy⟩ := μ.quantumBangle_eq_smul_prod R v
  refine ⟨μ, z - y, (MullerAlgebra.mk_eq_of_isHomotopic
    (hG.1.flatLink_isHomotopic_of_image_eq (hG.1.select _) himg)).trans (hz.trans ?_)⟩
  rw [hy, smul_smul, ← Units.val_mul, ← zpow_add, sub_add_cancel]
  refine congrArg _ ?_
  have hx : ∀ a, ∀ i ∈ fib a, MullerAlgebra.mk R v (hG.1.single i).flatLink =
      MullerAlgebra.mk R v (μ.componentLink a) := fun a i hi => by
    have h : (G.single i).IsIsotopic (μ.single a) :=
      .trans _ _ _ (.symm _ _ (hrep i)) (hfib.1 hi ▸ CurveDiagram.IsIsotopic.of_image_eq rfl)
    exact MullerAlgebra.mk_eq_of_isHomotopic (.trans _ _ _
      ((hG.1.single i).flatLink_isHomotopic_of_isIsotopic h (μ.isIrreducible.1.single a))
      (Link.IsHomotopic.of_eq rfl rfl))
  have hprod : ∀ a, ((fib a).map fun i => MullerAlgebra.mk R v (hG.1.single i).flatLink).prod =
      MullerAlgebra.mk R v (μ.componentLink a) ^ μ.weight a := fun a => by
    rw [List.map_congr_left (hx a), List.map_const', List.prod_replicate, Finset.length_toList]
  rw [show (List.ofFn fun a => MullerAlgebra.mk R v (hG.1.single (l.get a)).flatLink) =
      l.map fun i => MullerAlgebra.mk R v (hG.1.single i).flatLink by
    rw [← Function.comp_def (fun i => MullerAlgebra.mk R v (hG.1.single i).flatLink) l.get,
      ← List.map_ofFn, List.ofFn_get]]
  simp only [l, List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map,
    List.ofFn_eq_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => hprod a)

/-- **The quantum bracelets span** the algebra of links of a marked surface with its marked points
on the boundary. -/
theorem span_quantumBracelet (hS : S.BoundaryMarked) :
    Submodule.span R (range fun μ : IntegerLamination S => μ.quantumBracelet R v) = ⊤ := by
  rw [eq_top_iff, ← MullerAlgebra.span_irreducible S R v hS, Submodule.span_le]
  rintro _ ⟨L, ⟨hL, hL0⟩, rfl⟩
  obtain ⟨μ, z, hμ⟩ := exists_mk_flatLink_eq_smul_quantumBangle (R := R) (v := v) hS hL
  have hflat : MullerAlgebra.mk R v L = MullerAlgebra.mk R v hL.1.flatLink := by
    refine MullerAlgebra.mk_eq_of_isHomotopic (.of_eq rfl ?_)
    rw [hL.1.flatLink_isOver]
    funext x u w
    exact eq_false (Link.not_isOver_of_const (r := 0) fun i t => hL0 i t)
  rw [hflat, hμ]
  exact Submodule.smul_mem _ _ (quantumBangle_mem_span μ)

end FurtherProofs.MullerBracelet
