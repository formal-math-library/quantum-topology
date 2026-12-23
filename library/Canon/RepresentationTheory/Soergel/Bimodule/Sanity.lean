import Canon.GroupTheory.Coxeter.Bruhat
import Canon.GroupTheory.Coxeter.Exchange
import Canon.RepresentationTheory.Coxeter.Realization.Sanity
import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Support

universe v

open Module TensorProduct CategoryTheory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- The action on `R` is a left action: `(w w') · f = w · (w' · f)`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem polyAction_mul (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
    P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

/-- A simple reflection negates its own root: `s · α_s = -α_s` in `R`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem polyAction_simple_root (s : B) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      -SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  ext v
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, P.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

/-- Bruhat order increases length.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem length_le_of_bruhatLE {u w : W} (huw : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction huw with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨_, _, _, hlt⟩ := hbc
    exact ih.trans hlt.le

/-- `1 ≤ s` for every simple reflection `s`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem bruhatLE_one_simple (s : B) : cs.BruhatLE 1 (cs.simple s) :=
  Relation.ReflTransGen.single ⟨cs.simple s, cs.isReflection_simple s, (one_mul _).symm,
    by simp only [CoxeterSystem.length_one, cs.length_simple, Order.lt_one_iff]⟩

/-- The Bruhat order is reflexive: `w ≤ w`. -/
theorem bruhatLE_refl (w : W) : cs.BruhatLE w w :=
  Relation.ReflTransGen.refl

/-- The Bruhat order is transitive. -/
theorem bruhatLE_trans {u v w : W} (huv : cs.BruhatLE u v) (hvw : cs.BruhatLE v w) :
    cs.BruhatLE u w :=
  Relation.ReflTransGen.trans huv hvw

/-- The Bruhat order is antisymmetric: elements below each other have the same length, and a
chain of reflections between elements of the same length is empty. -/
theorem bruhatLE_antisymm {u w : W} (huw : cs.BruhatLE u w) (hwu : cs.BruhatLE w u) : u = w := by
  have hl : cs.length w ≤ cs.length u := length_le_of_bruhatLE cs hwu
  induction huw with
  | refl => rfl
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc
    exact absurd ((length_le_of_bruhatLE cs hab).trans_lt hlt) (not_lt.2 hl)

/-- `s ≰ 1` for every simple reflection `s`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem not_bruhatLE_simple_one (s : B) : ¬ cs.BruhatLE (cs.simple s) 1 := fun hs ↦ by
  have := length_le_of_bruhatLE cs hs
  simp only [cs.length_simple, CoxeterSystem.length_one, nonpos_iff_eq_zero, one_ne_zero] at this

section Subword

/-- One step up in the Bruhat order: `x ≤ s x` when `ℓ(x) < ℓ(s x)` (here `s x = x t` for the
reflection `t = x⁻¹ s x`). -/
theorem bruhatLE_simple_mul {x : W} (s : B) (h : cs.length x < cs.length (cs.simple s * x)) :
    cs.BruhatLE x (cs.simple s * x) :=
  Relation.ReflTransGen.single ⟨x⁻¹ * cs.simple s * x,
    ⟨x⁻¹, s, by rw [inv_inv]⟩, by group, h⟩

/-- The deletion property: every word contains a reduced subword with the same product. -/
theorem exists_isReduced_sublist (ω : List B) :
    ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω := by
  induction ω using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.refl _, by simp [CoxeterSystem.IsReduced], rfl⟩
  | append_singleton ω i ih =>
    obtain ⟨ω', hsub, hred, hprod⟩ := ih
    rcases cs.length_mul_simple (cs.wordProd ω') i with h | h
    · refine ⟨ω' ++ [i], List.Sublist.append hsub (List.Sublist.refl _), ?_, ?_⟩
      · rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, h, hred.eq,
          List.length_append, List.length_singleton]
      · rw [cs.wordProd_append, cs.wordProd_append, hprod]
    · obtain ⟨j, hj, he⟩ := cs.exists_eraseIdx_of_isRightDescent (ω := ω') (i := i)
        (by rw [CoxeterSystem.IsRightDescent]; omega)
      refine ⟨ω'.eraseIdx j, ((List.eraseIdx_sublist ω' j).trans hsub).trans
        (List.sublist_append_left _ _), ?_, ?_⟩
      · rw [CoxeterSystem.IsReduced, ← he, List.length_eraseIdx_of_lt hj]
        rw [hred.eq] at h
        omega
      · rw [← he, cs.wordProd_append, cs.wordProd_singleton, hprod]

/-- Multiplying a Bruhat step `x < x t` on the left by a simple reflection `s` gives a Bruhat
step `s x < s x t` again, unless `s x = x t`. -/
theorem simple_mul_step {x t : W} (ht : cs.IsReflection t)
    (hlt : cs.length x < cs.length (x * t)) (s : B) :
    cs.simple s * x = x * t ∨ cs.length (cs.simple s * x) < cs.length (cs.simple s * x * t) := by
  by_contra hcon
  rw [not_or, not_lt] at hcon
  obtain ⟨hne, hle⟩ := hcon
  have hlt' : cs.length (cs.simple s * x * t) < cs.length (cs.simple s * x) :=
    lt_of_le_of_ne hle (ht.length_mul_left_ne _)
  rcases cs.length_simple_mul x s with h | h
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced x
    have hinv : cs.IsRightInversion (cs.wordProd (s :: ω)) t := by
      rw [cs.wordProd_cons]; exact ⟨ht, hlt'⟩
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (cs.mem_rightInvSeq_of_isRightInversion hinv)
    have he : cs.wordProd (s :: ω) * t = cs.wordProd ((s :: ω).eraseIdx j) := by
      rw [← hje, ← List.getD_eq_getElem _ 1 hj, cs.wordProd_mul_getD_rightInvSeq]
    rcases j with _ | j
    · rw [List.eraseIdx_zero, List.tail_cons, cs.wordProd_cons] at he
      refine hne ?_
      calc cs.simple s * cs.wordProd ω
          = cs.simple s * (cs.simple s * cs.wordProd ω * t) := by rw [he]
        _ = cs.wordProd ω * t := by
          rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    · rw [List.eraseIdx_cons_succ, cs.wordProd_cons, cs.wordProd_cons, mul_assoc] at he
      have hj' : j < ω.length := by
        simpa only [CoxeterSystem.length_rightInvSeq, List.length_cons, add_lt_add_iff_right]
          using hj
      have hlen := cs.length_wordProd_le (ω.eraseIdx j)
      rw [← mul_left_cancel he, List.length_eraseIdx_of_lt hj'] at hlen
      rw [hω.eq] at hlt
      omega
  · have := cs.length_simple_mul (x * t) s
    rw [← mul_assoc] at this
    omega

/-- The lifting property: if `x ≤ y`, then `s x ≤ s y` or `s x ≤ y`, for every simple reflection
`s`. -/
theorem bruhatLE_simple_mul_or {x y : W} (h : cs.BruhatLE x y) (s : B) :
    cs.BruhatLE (cs.simple s * x) (cs.simple s * y) ∨ cs.BruhatLE (cs.simple s * x) y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head a b hstep hby ih =>
    obtain ⟨t, ht, rfl, hlt⟩ := hstep
    rcases simple_mul_step cs ht hlt s with he | hlt'
    · rw [he]
      exact Or.inr hby
    · have hstep' : cs.BruhatLE (cs.simple s * a) (cs.simple s * (a * t)) :=
        Relation.ReflTransGen.single ⟨t, ht, by rw [mul_assoc], by rwa [← mul_assoc]⟩
      exact ih.imp hstep'.trans hstep'.trans

/-- The product of a subword of a reduced word `ω` lies below the product of `ω`. -/
theorem bruhatLE_of_sublist {ω ω' : List B} (hω : cs.IsReduced ω) (h : ω'.Sublist ω) :
    cs.BruhatLE (cs.wordProd ω') (cs.wordProd ω) := by
  induction h with
  | slnil => exact Relation.ReflTransGen.refl
  | @cons ω₁ ω₀ i _ ih =>
    have hω₀ : cs.IsReduced ω₀ := hω.drop 1
    have hup : cs.BruhatLE (cs.wordProd ω₀) (cs.wordProd (i :: ω₀)) := by
      rw [cs.wordProd_cons]
      refine bruhatLE_simple_mul cs i ?_
      rw [← cs.wordProd_cons, hω.eq, hω₀.eq, List.length_cons]
      exact Nat.lt_succ_self _
    exact (ih hω₀).trans hup
  | @cons_cons ω₁ ω₀ i _ ih =>
    have hω₀ : cs.IsReduced ω₀ := hω.drop 1
    have hup : cs.BruhatLE (cs.wordProd ω₀) (cs.wordProd (i :: ω₀)) := by
      rw [cs.wordProd_cons]
      refine bruhatLE_simple_mul cs i ?_
      rw [← cs.wordProd_cons, hω.eq, hω₀.eq, List.length_cons]
      exact Nat.lt_succ_self _
    rw [cs.wordProd_cons, cs.wordProd_cons]
    rcases bruhatLE_simple_mul_or cs (ih hω₀) i with h1 | h1
    · exact h1
    · rw [cs.wordProd_cons] at hup
      exact h1.trans hup

/-- An element below `w` is the product of a reduced subword of every reduced word of `w`. -/
theorem exists_sublist_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) :
    ∀ ω : List B, cs.IsReduced ω → cs.wordProd ω = w →
      ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = u := by
  induction h with
  | refl => exact fun ω hω hw ↦ ⟨ω, List.Sublist.refl _, hω, hw⟩
  | @tail b c _ hstep ih =>
    intro ω hω hw
    obtain ⟨t, ht, rfl, hlt⟩ := hstep
    have hinv : cs.IsRightInversion (cs.wordProd ω) t := by
      refine ⟨ht, ?_⟩
      rw [hw, mul_assoc, ht.mul_self, mul_one]
      exact hlt
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (cs.mem_rightInvSeq_of_isRightInversion hinv)
    have he : cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) := by
      rw [← hje, ← List.getD_eq_getElem _ 1 hj, cs.wordProd_mul_getD_rightInvSeq]
    obtain ⟨ω₁, hsub₁, hred₁, hprod₁⟩ := exists_isReduced_sublist cs (ω.eraseIdx j)
    obtain ⟨ω', hsub, hred, hprod⟩ := ih ω₁ hred₁ (by
      rw [hprod₁, ← he, hw, mul_assoc, ht.mul_self, mul_one])
    exact ⟨ω', (hsub.trans hsub₁).trans (List.eraseIdx_sublist ω j), hred, hprod⟩

/-- **The subword property**: for a reduced word `ω`, the elements below `π(ω)` in the Bruhat
order are exactly the products of the subwords of `ω`. -/
theorem bruhatLE_wordProd_iff {ω : List B} (hω : cs.IsReduced ω) (u : W) :
    cs.BruhatLE u (cs.wordProd ω) ↔ ∃ ω' : List B, ω'.Sublist ω ∧ cs.wordProd ω' = u :=
  ⟨fun h ↦ (exists_sublist_of_bruhatLE cs h ω hω rfl).imp fun _ h' ↦ ⟨h'.1, h'.2.2⟩,
    fun ⟨_, hsub, hprod⟩ ↦ hprod ▸ bruhatLE_of_sublist cs hω hsub⟩

/-- The Bruhat order, as the source defines it: `u ≤ w` iff some expression `w = t_1 ⋯ t_r` with
`r = ℓ(w)` contains a subword with product `u`. -/
theorem bruhatLE_iff_exists_reduced (u w : W) :
    cs.BruhatLE u w ↔ ∃ ω : List B, ω.length = cs.length w ∧ cs.wordProd ω = w ∧
      ∃ ω' : List B, ω'.Sublist ω ∧ cs.wordProd ω' = u := by
  constructor
  · intro h
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    exact ⟨ω, hω.eq.symm, rfl, (bruhatLE_wordProd_iff cs hω u).1 h⟩
  · rintro ⟨ω, hlen, rfl, h⟩
    exact (bruhatLE_wordProd_iff cs hlen.symm u).2 h

/-- The Bruhat order, as the source defines it: `u ≤ w` iff every expression `w = t_1 ⋯ t_r` with
`r = ℓ(w)` contains a subword with product `u`. -/
theorem bruhatLE_iff_forall_reduced (u w : W) :
    cs.BruhatLE u w ↔ ∀ ω : List B, ω.length = cs.length w → cs.wordProd ω = w →
      ∃ ω' : List B, ω'.Sublist ω ∧ cs.wordProd ω' = u := by
  constructor
  · rintro h ω hlen rfl
    exact (bruhatLE_wordProd_iff cs hlen.symm u).1 h
  · intro h
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    exact (bruhatLE_wordProd_iff cs hω u).2 (h ω hω.eq.symm rfl)

/-- Link with `CoxeterSystem.IsSubwordExpressible`: below the product of a reduced word `ω` lie
exactly the elements expressed by a subsequence of `ω`. -/
theorem bruhatLE_wordProd_iff_isSubwordExpressible {ω : List B} (hω : cs.IsReduced ω) (u : W) :
    cs.BruhatLE u (cs.wordProd ω) ↔ cs.IsSubwordExpressible u ω :=
  bruhatLE_wordProd_iff cs hω u

/-- Two distinct simple reflections form a reduced word. -/
theorem isReduced_pair {i j : B} (hij : cs.simple i ≠ cs.simple j) : cs.IsReduced [i, j] := by
  rw [CoxeterSystem.IsReduced, cs.wordProd_cons, cs.wordProd_singleton]
  rcases cs.length_mul_simple (cs.simple i) j with h | h
  · rw [h, cs.length_simple, List.length_cons, List.length_singleton]
  · rw [cs.length_simple, Nat.add_eq_right, cs.length_eq_zero_iff] at h
    exact absurd (by rw [← cs.inv_simple j]; exact eq_inv_of_mul_eq_one_left h) hij

/-- The elements below `s t`, for distinct simple reflections `s` and `t`, are `1`, `s`, `t` and
`s t`: four elements, not the three prefixes `1`, `s`, `s t` (as in the right weak order) and
not the three suffixes (as in the left weak order). -/
theorem setOf_bruhatLE_simple_mul_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    {u | cs.BruhatLE u (cs.simple i * cs.simple j)} =
      {1, cs.simple i, cs.simple j, cs.simple i * cs.simple j} := by
  ext u
  have h := bruhatLE_wordProd_iff cs (isReduced_pair cs hij) u
  rw [cs.wordProd_cons, cs.wordProd_singleton] at h
  rw [Set.mem_ofPred_eq, h]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω', hsub, rfl⟩
    rcases List.sublist_cons_iff.1 hsub with h1 | ⟨r, rfl, h1⟩
    · rcases List.sublist_cons_iff.1 h1 with h2 | ⟨r, rfl, h2⟩
      · rw [List.sublist_nil.1 h2]; exact Or.inl cs.wordProd_nil
      · rw [List.sublist_nil.1 h2]; exact Or.inr (Or.inr (Or.inl (cs.wordProd_singleton j)))
    · rcases List.sublist_cons_iff.1 h1 with h2 | ⟨r, rfl, h2⟩
      · rw [List.sublist_nil.1 h2]; exact Or.inr (Or.inl (cs.wordProd_singleton i))
      · rw [List.sublist_nil.1 h2, cs.wordProd_cons, cs.wordProd_singleton]
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[], List.nil_sublist _, cs.wordProd_nil⟩
    · exact ⟨[i], List.Sublist.cons_cons i (List.nil_sublist _), cs.wordProd_singleton i⟩
    · exact ⟨[j], List.Sublist.cons i (List.Sublist.refl _), cs.wordProd_singleton j⟩
    · exact ⟨[i, j], List.Sublist.refl _, by rw [cs.wordProd_cons, cs.wordProd_singleton]⟩

/-- `s ≤ s t` and `t ≤ s t` for distinct simple reflections: the Bruhat order is neither weak
order. -/
theorem bruhatLE_simple_mul_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.BruhatLE (cs.simple i) (cs.simple i * cs.simple j) ∧
      cs.BruhatLE (cs.simple j) (cs.simple i * cs.simple j) := by
  have h := setOf_bruhatLE_simple_mul_simple cs hij
  exact ⟨h.ge (by simp), h.ge (by simp)⟩

/-- Distinct simple reflections are incomparable. -/
theorem not_bruhatLE_simple_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    ¬ cs.BruhatLE (cs.simple i) (cs.simple j) := fun h ↦ by
  have hred : cs.IsReduced [j] := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_singleton, cs.length_simple, List.length_singleton]
  rw [← cs.wordProd_singleton j, bruhatLE_wordProd_iff cs hred] at h
  obtain ⟨ω', hsub, hprod⟩ := h
  rcases List.sublist_cons_iff.1 hsub with h1 | ⟨r, rfl, h1⟩
  · rw [List.sublist_nil.1 h1, cs.wordProd_nil] at hprod
    have := cs.length_simple i
    rw [← hprod, cs.length_one] at this
    exact zero_ne_one this
  · rw [List.sublist_nil.1 h1, cs.wordProd_singleton] at hprod
    exact hij hprod.symm

/-- Length alone does not decide the Bruhat order: a simple reflection `r` is not below `s t`
when `r`, `s`, `t` are distinct simple reflections, although `ℓ(r) < ℓ(s t)`. -/
theorem not_bruhatLE_simple_mul {i j l : B} (hij : cs.simple i ≠ cs.simple j)
    (hil : cs.simple i ≠ cs.simple l) (hjl : cs.simple j ≠ cs.simple l) :
    cs.length (cs.simple i) < cs.length (cs.simple j * cs.simple l) ∧
      ¬ cs.BruhatLE (cs.simple i) (cs.simple j * cs.simple l) := by
  have hlen : cs.length (cs.simple j * cs.simple l) = 2 := by
    have := (isReduced_pair cs hjl).eq
    rwa [cs.wordProd_cons, cs.wordProd_singleton] at this
  refine ⟨by rw [hlen, cs.length_simple]; exact one_lt_two, fun h ↦ ?_⟩
  have hmem : cs.simple i ∈ {u | cs.BruhatLE u (cs.simple j * cs.simple l)} := h
  rw [setOf_bruhatLE_simple_mul_simple cs hjl] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h1 | h1 | h1
  · have := cs.length_simple i
    rw [h1, cs.length_one] at this
    exact zero_ne_one this
  · exact hij h1
  · exact hil h1
  · have := cs.length_simple i
    rw [h1, hlen] at this
    exact absurd this (by decide)

end Subword

section Gamma

variable (N : Type*) [AddCommGroup N]
  [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N]

/-- `Γ_∅ N = 0`: no nonzero element has empty support.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem supportSubmodule_empty : P.supportSubmodule cs N ∅ = ⊥ := by
  refine eq_bot_iff.2 fun n hn ↦ ?_
  have hn' : PrimeSpectrum.zeroLocus (Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k]
      (SymmetricAlgebra k (Dual k h))) N n : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k]
          (SymmetricAlgebra k (Dual k h)))) ⊆
      P.graphLocus cs ∅ := hn
  have h0 : PrimeSpectrum.zeroLocus (Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k]
      (SymmetricAlgebra k (Dual k h))) N n : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k]
          (SymmetricAlgebra k (Dual k h)))) = ∅ :=
    Set.eq_empty_of_subset_empty (hn'.trans (by simp only [graphLocus, Set.mem_empty_iff_false,
        Set.iUnion_of_empty, Set.iUnion_empty, Std.le_refl]))
  rw [PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.torsionOf_eq_top_iff] at h0
  exact (Submodule.mem_bot _).2 h0

/-- Every element of `R_x` is supported on `Gr(x)`: `Γ_A R_x = R_x` whenever `x ∈ A`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem supportSubmodule_standardBimodule (x : W) (A : Set W) (hx : x ∈ A) :
    P.supportSubmodule cs (P.StandardBimodule cs x) A = ⊤ := by
  refine eq_top_iff.2 fun m _ ↦ ?_
  have hker : (RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual
      k h)))
      (P.polyAction cs x)) : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k
          h)))) ⊆
      Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
          (P.StandardBimodule cs x) m := fun r hr ↦ by
    rw [SetLike.mem_coe, RingHom.mem_ker] at hr
    rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff]
    change Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
        (P.polyAction cs x) r *
      (show (SymmetricAlgebra k (Dual k h)) from m) = 0
    rw [hr, zero_mul]
  refine (PrimeSpectrum.zeroLocus_anti_mono hker).trans ?_
  unfold graphLocus
  exact Set.subset_biUnion_of_mem (u := fun y ↦ PrimeSpectrum.zeroLocus (RingHom.ker
    (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h))) (P.polyAction
        cs y)) : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))))) hx

/-- In the standard bimodule `R_s` of a simple reflection the root `α_s` acts on `1` as `α_s`
from the left and as `-α_s` from the right. -/
theorem standardBimodule_root_smul_one (s : B) :
    ((SymmetricAlgebra.ι k _ (P.root s)) ⊗ₜ[k] (1 : (SymmetricAlgebra k (Dual k h)))) •
        (show P.StandardBimodule cs (cs.simple s) from (1 : (SymmetricAlgebra k (Dual k h)))) =
      (show P.StandardBimodule cs (cs.simple s) from SymmetricAlgebra.ι k _ (P.root s)) ∧
    ((1 : (SymmetricAlgebra k (Dual k h))) ⊗ₜ[k] SymmetricAlgebra.ι k _ (P.root s)) •
        (show P.StandardBimodule cs (cs.simple s) from (1 : (SymmetricAlgebra k (Dual k h)))) =
      (show P.StandardBimodule cs (cs.simple s) from -SymmetricAlgebra.ι k _ (P.root s)) := by
  constructor
  · change Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
      (P.polyAction cs (cs.simple s))
      (SymmetricAlgebra.ι k _ (P.root s) ⊗ₜ[k] (1 : (SymmetricAlgebra k (Dual k h)))) * (1 :
          (SymmetricAlgebra k (Dual k h))) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one, mul_one]
  · change Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
      (P.polyAction cs (cs.simple s))
      ((1 : (SymmetricAlgebra k (Dual k h))) ⊗ₜ[k] SymmetricAlgebra.ι k _ (P.root s)) * (1 :
          (SymmetricAlgebra k (Dual k h))) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, one_mul, mul_one,
      P.polyAction_simple_root]

/-- `Γ_{≤x} R_x = R_x`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem gammaLE_standardBimodule (x : W) : P.gammaLE cs (P.StandardBimodule cs x) x = ⊤ :=
  P.supportSubmodule_standardBimodule cs x _ Relation.ReflTransGen.refl

/-- `Γ_{<1} N = 0`: nothing lies strictly below `1`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem gammaLT_one : P.gammaLT cs N 1 = ⊥ := by
  have : {y : W | cs.BruhatLE y 1 ∧ y ≠ 1} = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
    hy.2 (cs.length_eq_zero_iff.1 (Nat.le_zero.1
      ((length_le_of_bruhatLE cs hy.1).trans_eq cs.length_one)))
  rw [gammaLT, this, supportSubmodule_empty]

/-- `Γ_{≥1} R_s = R_s` for a simple reflection `s`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem gammaGE_one_standardBimodule_simple (s : B) :
    P.gammaGE cs (P.StandardBimodule cs (cs.simple s)) 1 = ⊤ :=
  P.supportSubmodule_standardBimodule cs _ _ (bruhatLE_one_simple cs s)

/-- `Γ_{>1} R_s = R_s` for a simple reflection `s`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem gammaGT_one_standardBimodule_simple (s : B) :
    P.gammaGT cs (P.StandardBimodule cs (cs.simple s)) 1 = ⊤ :=
  P.supportSubmodule_standardBimodule cs _ _ ⟨bruhatLE_one_simple cs s, fun h1 ↦ by
    simpa only [h1, CoxeterSystem.length_one, zero_ne_one] using cs.length_simple s⟩

end Gamma

/-- The functor `Γ_∅` sends every bimodule to zero.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem subsingleton_supportFunctor_empty (N : ModuleCat.{v} ((SymmetricAlgebra k (Dual k h)) ⊗[k]
    (SymmetricAlgebra k (Dual k h)))) :
    Subsingleton ((P.supportFunctor cs ∅).obj N) := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha := (Submodule.mem_bot _).1 ((P.supportSubmodule_empty cs N).le a.2)
  have hb := (Submodule.mem_bot _).1 ((P.supportSubmodule_empty cs N).le b.2)
  exact ha.trans hb.symm

section Orbits

variable {α X : Type*}

/-- The permutations preserving a function. -/
def invariantPerms (f : α → X) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∀ a, f (g a) = f a}
  one_mem' _ := rfl
  mul_mem' {g g'} hg hg' a := (hg (g' a)).trans (hg' a)
  inv_mem' {g} hg a := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using (hg (g⁻¹ a)).symm

/-- Counting the orbits of a permutation group by a complete invariant. -/
private theorem card_orbitRel_quotient (G : Subgroup (Equiv.Perm α)) (f : α → X)
    (hinv : G ≤ invariantPerms f) (hsurj : Function.Surjective f)
    (hconn : ∀ a b, f a = f b → ∃ g ∈ G, g a = b) :
    Nat.card (MulAction.orbitRel.Quotient G α) = Nat.card X := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun a b hab ↦ ?_) ⟨fun q q' ↦ ?_, ?_⟩)
  · obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hab)
    exact hinv hg b
  · induction q using Quotient.inductionOn
    induction q' using Quotient.inductionOn
    intro hq
    obtain ⟨g, hg, hgb⟩ := hconn _ _ hq
    exact (Quotient.sound (MulAction.orbitRel_apply.2
      (MulAction.mem_orbit_iff.2 ⟨⟨g, hg⟩, hgb⟩))).symm
  · intro x
    obtain ⟨a, rfl⟩ := hsurj x
    exact ⟨⟦a⟧, rfl⟩

/-- A permutation group with a point from which every point is reached has one orbit. -/
private theorem card_orbitRel_quotient_eq_one (G : Subgroup (Equiv.Perm α)) (a : α)
    (h : ∀ x, ∃ g ∈ G, g a = x) : Nat.card (MulAction.orbitRel.Quotient G α) = 1 := by
  rw [card_orbitRel_quotient G (fun _ ↦ ()) (fun _ _ _ ↦ rfl) (fun _ ↦ ⟨a, rfl⟩), Nat.card_unique]
  intro x y _
  obtain ⟨g, hg, rfl⟩ := h x
  obtain ⟨g', hg', rfl⟩ := h y
  exact ⟨g' * g⁻¹, mul_mem hg' (inv_mem hg), by simp only [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv,
      Function.comp_apply, Equiv.symm_apply_apply]⟩

/-- A permutation group moving every point into a list has at most that many orbits. -/
private theorem card_orbitRel_quotient_le (G : Subgroup (Equiv.Perm α)) (l : List α)
    (h : ∀ x, ∃ y ∈ l, ∃ g ∈ G, g x = y) :
    Nat.card (MulAction.orbitRel.Quotient G α) ≤ l.length := by
  refine (Nat.card_le_card_of_surjective (fun i : Fin l.length ↦ (⟦l[i]⟧ :
    MulAction.orbitRel.Quotient G α)) fun q ↦ ?_).trans_eq (Nat.card_fin _)
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨y, hy, g, hg, hgy⟩ := h x
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  exact ⟨⟨i, hi⟩, Quotient.sound (MulAction.orbitRel_apply.2
    (MulAction.mem_orbit_iff.2 ⟨⟨g, hg⟩, hgy⟩))⟩

end Orbits

section Vertex

variable (n : ℕ)

/-- The rotation of the single-vertex graph on darts `Bool × ZMod n`. The darts
`(false, i)` sit at the vertex, the darts `(true, i)` at `∞`. -/
def vertexNext : Equiv.Perm (Bool × ZMod n) where
  toFun d := (d.1, if d.1 then d.2 - 1 else d.2 + 1)
  invFun d := (d.1, if d.1 then d.2 + 1 else d.2 - 1)
  left_inv := by rintro ⟨_ | _, i⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte,
      add_sub_cancel_right, sub_add_cancel]
  right_inv := by rintro ⟨_ | _, i⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_add_cancel,
      add_sub_cancel_right]

/-- The edges of the single-vertex graph join `(false, i)` and `(true, i)`. -/
def vertexOpp : Equiv.Perm (Bool × ZMod n) where
  toFun d := (!d.1, d.2)
  invFun d := (!d.1, d.2)
  left_inv d := by simp only [Bool.not_not, Prod.mk.eta]
  right_inv d := by simp only [Bool.not_not, Prod.mk.eta]

/-- Powers of the rotation of the single-vertex graph. -/
private theorem vertexNext_pow (k : ℕ) (b : Bool) (i : ZMod n) :
    (vertexNext n ^ k) (b, i) = (b, if b then i - k else i + k) := by
  induction k with
  | zero => cases b <;> simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_zero, add_zero, sub_zero]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    cases b <;> simp only [vertexNext, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk,
        Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and] <;> ring

/-- The vertex of the single-vertex graph has valence `n`. -/
private theorem minimalPeriod_vertexNext [NeZero n] (i : ZMod n) :
    Function.minimalPeriod (vertexNext n) (false, i) = n := by
  have hiter : ∀ k : ℕ, (vertexNext n)^[k] (false, i) = (false, i + k) := fun k ↦ by
    rw [Equiv.Perm.iterate_eq_pow, vertexNext_pow]; rfl
  have hper : Function.IsPeriodicPt (vertexNext n) n (false, i) := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, CharP.cast_eq_zero, add_zero]
  have hmin := Function.isPeriodicPt_minimalPeriod (vertexNext n) (false, i)
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, Prod.mk.injEq, true_and,
    add_eq_left, ZMod.natCast_eq_zero_iff] at hmin
  exact Nat.dvd_antisymm hper.minimalPeriod_dvd hmin

/-- The darts at `∞`, `(true, -j - 1)` for `j < n`, in clockwise order. -/
def vertexBoundary : List (Bool × ZMod n) :=
  (List.range n).map fun j : ℕ ↦ (true, -(j : ZMod n) - 1)

/-- Every dart `(true, i)` lies at `∞`. -/
private theorem mem_vertexBoundary [NeZero n] (i : ZMod n) : (true, i) ∈ vertexBoundary n :=
  List.mem_map.2 ⟨(-i - 1).val, List.mem_range.2 (ZMod.val_lt _), by simp only [ZMod.natCast_val,
      dvd_refl, ZMod.cast_sub, ZMod.cast_neg, ZMod.cast_id', id_eq, ZMod.cast_one, neg_sub,
      sub_neg_eq_add, add_sub_cancel_left]⟩

/-- The darts at `∞` are distinct. -/
private theorem vertexBoundary_nodup : (vertexBoundary n).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
  simp only [Prod.mk.injEq, true_and, sub_left_inj, neg_inj, ZMod.natCast_eq_natCast_iff'] at hab
  rwa [Nat.mod_eq_of_lt (List.mem_range.1 ha), Nat.mod_eq_of_lt (List.mem_range.1 hb)] at hab

/-- The rotation cycles the darts at `∞` in their listed order. -/
private theorem vertexBoundary_rotate :
    (vertexBoundary n).map (vertexNext n) = (vertexBoundary n).rotate 1 := by
  refine List.ext_getElem (by simp only [List.length_map, List.length_rotate]) fun j h1 h2 ↦ ?_
  simp only [vertexNext, Equiv.coe_fn_mk, vertexBoundary, List.map_map, List.getElem_map,
      List.getElem_range, Function.comp_apply, ↓reduceIte, List.getElem_rotate, List.length_map,
      List.length_range, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, neg_add_rev, Prod.mk.injEq,
      sub_left_inj, true_and]
  ring

/-- Splitting the darts at `∞` into bottom and top loses no dart. -/
private theorem mem_vertexBoundary_iff (m : ℕ) (d : Bool × ZMod n) :
    d ∈ (vertexBoundary n).take m ++ ((vertexBoundary n).drop m).reverse ↔
      d ∈ vertexBoundary n := by
  rw [((List.reverse_perm _).append_left _).mem_iff, List.take_append_drop]

/-- The colouring of the single-vertex graph, `t` on the dart `(b, i)` iff `i + m` is
even. -/
def vertexColor (s t : B) (m : ℕ) (d : Bool × ZMod (2 * m)) : B :=
  if ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) (d.2 + m) = 0 then t else s

/-- Shifting by `k` keeps the colour for even `k` and swaps `s, t` for odd `k`. -/
private theorem vertexColor_add (s t : B) (m : ℕ) (b : Bool) (i : ZMod (2 * m)) (k : ℕ) :
    vertexColor s t m (b, i + k) = if Even k then vertexColor s t m (b, i)
      else vertexColor t s m (b, i) := by
  unfold vertexColor
  rw [add_right_comm i (k : ZMod (2 * m)), map_add, map_natCast]
  generalize ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) (i + m) = x
  rcases Nat.even_or_odd k with hk | hk
  · rw [ZMod.natCast_eq_zero_iff_even.2 hk, add_zero, if_pos hk]
  · rw [ZMod.natCast_eq_one_iff_odd.2 hk, if_neg (Nat.not_even_iff_odd.2 hk)]
    fin_cases x
    · rfl
    · rfl

end Vertex

variable {P} in
/-- The standard graph with a single `2 m_st`-valent vertex, `s ≠ t`, `m_st < ∞`. -/
noncomputable def vertexGraph (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) : P.StandardGraph :=
  haveI : NeZero (2 * M s t) := ⟨by omega⟩
  { Dart := Bool × ZMod (2 * M s t)
    opp := vertexOpp _
    opp_opp := by rintro ⟨_ | _, i⟩ <;> rfl
    opp_ne := by rintro ⟨_ | _, i⟩ <;> simp only [vertexOpp, Equiv.coe_fn_mk, Bool.not_false, ne_eq,
        Prod.mk.injEq, Bool.true_eq_false, and_true, not_false_eq_true, Bool.not_true,
        Bool.false_eq_true]
    next := vertexNext _
    bottom := (vertexBoundary _).take (M s t)
    top := ((vertexBoundary _).drop (M s t)).reverse
    boundary_nodup := ((List.reverse_perm _).append_left _).nodup_iff.2 <| by
      rw [List.take_append_drop]; exact vertexBoundary_nodup _
    next_boundary := by
      rw [List.reverse_reverse, List.take_append_drop]; exact vertexBoundary_rotate _
    color := vertexColor s t (M s t)
    color_opp _ := rfl
    vertex := by
      rintro ⟨_ | _, i⟩ hd
      · refine ⟨vertexColor t s (M s t) (false, i), ?_, ?_, ?_, fun k ↦ ?_⟩
        · unfold vertexColor; split_ifs
          exacts [hst.symm, hst]
        · unfold vertexColor; split_ifs
          exacts [M.symmetric s t ▸ hm, hm]
        · rw [minimalPeriod_vertexNext]
          unfold vertexColor; split_ifs
          exacts [by rw [M.symmetric], rfl]
        · rw [vertexNext_pow]
          exact vertexColor_add s t _ false i k
      · exact absurd ((mem_vertexBoundary_iff _ _ _).2 (mem_vertexBoundary _ i)) hd
    planar := by
      rw [card_orbitRel_quotient (Subgroup.zpowers (vertexNext _)) Prod.fst
          (Subgroup.zpowers_le.2 fun _ ↦ rfl) (fun b ↦ ⟨(b, 0), rfl⟩) ?hV,
        card_orbitRel_quotient (Subgroup.zpowers (vertexNext _ * vertexOpp _))
          (fun d ↦ if d.1 then d.2 + 1 else d.2)
          (Subgroup.zpowers_le.2 ?hFinv) (fun i ↦ ⟨(false, i), rfl⟩) ?hF,
        card_orbitRel_quotient_eq_one _ (false, 0) ?hC]
      · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, ZMod.card]
        push_cast
        omega
      case hV =>
        rintro ⟨b, i⟩ ⟨b', j⟩ (rfl : b = b')
        refine ⟨vertexNext _ ^ (if b then (i - j).val else (j - i).val),
          Subgroup.npow_mem_zpowers _ _, ?_⟩
        rw [vertexNext_pow]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_val, dvd_refl,
            ZMod.cast_sub, ZMod.cast_id', id_eq, add_sub_cancel, sub_sub_cancel]
      case hFinv =>
        rintro ⟨_ | _, i⟩ <;> simp only [vertexNext, vertexOpp, Equiv.Perm.coe_mul, Equiv.coe_fn_mk,
            Function.comp_apply, Bool.not_false, ↓reduceIte, sub_add_cancel, Bool.false_eq_true,
            Bool.not_true]
      case hF =>
        rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij <;> simp only [Bool.false_eq_true, if_false,
            if_true] at hij
        · exact ⟨1, one_mem _, by simp only [hij, Equiv.Perm.coe_one, id_eq]⟩
        · exact ⟨_, Subgroup.mem_zpowers _, by simp only [vertexNext, vertexOpp, hij,
            Equiv.Perm.coe_mul, Equiv.coe_fn_mk, Function.comp_apply, Bool.not_false, ↓reduceIte,
            add_sub_cancel_right]⟩
        · exact ⟨_, Subgroup.mem_zpowers _, by simp only [vertexNext, vertexOpp, Equiv.Perm.coe_mul,
            Equiv.coe_fn_mk, Function.comp_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hij]⟩
        · exact ⟨1, one_mem _, by rw [add_right_cancel hij]; rfl⟩
      case hC =>
        have hn : vertexNext (2 * M s t) ∈ Subgroup.closure {vertexNext _, vertexOpp _} :=
          Subgroup.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              true_or])
        have ho : vertexOpp (2 * M s t) ∈ Subgroup.closure {vertexNext _, vertexOpp _} :=
          Subgroup.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              or_true])
        rintro ⟨_ | _, j⟩
        · exact ⟨_, pow_mem hn j.val, by simp only [vertexNext_pow, Bool.false_eq_true, ↓reduceIte,
            ZMod.natCast_val, ZMod.cast_id', id_eq, zero_add]⟩
        · exact ⟨_, mul_mem ho (pow_mem hn j.val), by
            simp only [vertexOpp, Equiv.Perm.mul_apply, vertexNext_pow, Bool.false_eq_true,
                ↓reduceIte, ZMod.natCast_val, ZMod.cast_id', id_eq, zero_add, Equiv.coe_fn_mk,
                Bool.not_false]⟩
    Comp := Empty
    root := Empty.elim
    root_closed c := c.elim
    root_injective c := c.elim
    root_surjective := by
      rintro ⟨b, i⟩ hd
      refine absurd ?_ (hd (true, i) ((mem_vertexBoundary_iff _ _ _).2 (mem_vertexBoundary _ i)))
      cases b
      · exact MulAction.mem_orbit_iff.2 ⟨⟨vertexOpp _, Subgroup.subset_closure (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])⟩, rfl⟩
      · exact MulAction.mem_orbit_self _
    Circle := Empty
    circleColor := Empty.elim
    place _ := none
    place_wf := ⟨fun x ↦ by rcases x with c | c <;> exact c.elim⟩
    Box := Empty
    face := Empty.elim
    label := Empty.elim
    polyDegree := Empty.elim
    label_mem b := b.elim }

/-- Admits a vertex: the single `2 m_st`-valent vertex (`s ≠ t`, `m_st < ∞`) is a standard graph
of degree `0`, with bottom word `s t s ⋯` ending in `t` and top word `t s t ⋯` ending in `s`,
both of length `m_st`, and with an interior dart.
Catalogue: rt-def-standard-graph. -/
theorem exists_standardGraph_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    ∃ G : P.StandardGraph, G.degree = 0 ∧
      G.bottom.map G.color = CoxeterSystem.braidWord M s t ∧
      G.top.map G.color = CoxeterSystem.braidWord M t s ∧ ∃ d, d ∉ G.bottom ++ G.top := by
  have : NeZero (2 * M s t) := ⟨by omega⟩
  refine ⟨vertexGraph s t hst hm, rfl, ?_, ?_, (false, 0), ?_⟩
  · refine List.ext_getElem ?_ fun j h1 h2 ↦ ?_
    · simp only [vertexGraph, vertexBoundary, List.map_take, List.map_map, List.length_take,
        List.length_map, List.length_range, CoxeterSystem.length_alternatingWord, inf_eq_left]
      omega
    have hj : j < M s t := by simpa only [CoxeterSystem.length_alternatingWord] using h2
    simp only [vertexGraph, vertexBoundary, List.map_take, List.map_map, List.getElem_take,
        List.getElem_map, List.getElem_range, Function.comp_apply, vertexColor, ZMod.castHom_apply,
        dvd_mul_right, ZMod.cast_add, ZMod.cast_sub, ZMod.cast_neg, ZMod.cast_natCast,
        ZMod.neg_eq_self_mod_two, ZMod.cast_one]
    show _ = (CoxeterSystem.alternatingWord s t (M s t))[j]'(by
      simpa only [CoxeterSystem.length_alternatingWord] using hj)
    rw [CoxeterSystem.getElem_alternatingWord _ _ _ _ hj]
    have e : (j : ZMod 2) - 1 + (M s t : ℕ) = ((M s t + j + 1 : ℕ) : ZMod 2) := by
      rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]; simp only [Nat.cast_add, Nat.cast_one]; ring
    simp only [e, ZMod.natCast_eq_zero_iff_even, Nat.even_add_one]
    split_ifs <;> tauto
  · refine List.ext_getElem ?_ fun j h1 h2 ↦ ?_
    · simp only [vertexGraph, vertexBoundary, List.map_reverse, List.map_drop, List.map_map,
        List.length_reverse, List.length_drop, List.length_map, List.length_range,
        CoxeterSystem.length_alternatingWord, M.symmetric t s]
      omega
    have hj : j < M s t := by
      simpa only [CoxeterSystem.length_alternatingWord, M.symmetric t s] using h2
    simp only [vertexGraph, vertexBoundary, List.map_reverse, List.map_drop, List.map_map,
        List.getElem_reverse, List.length_drop, List.length_map, List.length_range,
        List.getElem_drop, List.getElem_map, List.getElem_range, Function.comp_apply, vertexColor,
        Nat.cast_add, neg_add_rev, ZMod.castHom_apply, dvd_mul_right, ZMod.cast_add, ZMod.cast_sub,
        ZMod.cast_neg, ZMod.cast_natCast, ZMod.neg_eq_self_mod_two, ZMod.cast_one]
    show _ = (CoxeterSystem.alternatingWord t s (M t s))[j]'(by
      simpa only [M.symmetric t s, CoxeterSystem.length_alternatingWord] using hj)
    rw [CoxeterSystem.getElem_alternatingWord _ _ _ _ (by rwa [M.symmetric t s]),
      ← M.symmetric s t]
    have e : ((2 * M s t - M s t - 1 - j : ℕ) : ZMod 2) + (M s t : ℕ) - 1 + (M s t : ℕ) =
        ((M s t + j : ℕ) : ZMod 2) := by
      have h3 : (((2 * M s t - M s t - 1 - j) + M s t + 1 + M s t : ℕ) : ZMod 2) =
          ((M s t + j : ℕ) : ZMod 2) := by
        rw [ZMod.natCast_eq_natCast_iff']; omega
      rw [← h3, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]; simp only [Nat.cast_add, Nat.cast_one]
    simp only [e, ZMod.natCast_eq_zero_iff_even]
  · intro hmem
    have := (mem_vertexBoundary_iff _ _ _).1 hmem
    simp only [vertexBoundary, List.mem_map, List.mem_range, Prod.mk.injEq, Bool.true_eq_false,
        false_and, and_false, exists_const] at this

/-- Excludes a non-planar rotation system: no standard graph has exactly four darts around one
vertex, in the cyclic order `a, b, opp a, opp b` (the one-vertex map of the torus, whose
Euler count `V - E + F` is `1 - 2 + 1 = 0`, not `2`).
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.not_torus (G : P.StandardGraph) (a b : G.Dart)
    (hcard : Nat.card G.Dart = 4) (h1 : G.next a = b) (h2 : G.next b = G.opp a)
    (h3 : G.next (G.opp a) = G.opp b) (h4 : G.next (G.opp b) = a) : False := by
  classical
  let _ : Fintype G.Dart := G.fintypeDart
  have hab : a ≠ b := by
    rintro rfl
    exact G.opp_ne a (h2.symm.trans h1)
  have hbo : b ≠ G.opp a := fun h ↦ hab (G.next.injective (h1.trans (h.trans h2.symm)))
  have hao : a ≠ G.opp b := fun h ↦ hbo (by rw [h, G.opp_opp])
  have hoo : G.opp a ≠ G.opp b := fun h ↦ hab (G.opp.injective h)
  have hcover : ∀ x, x = a ∨ x = b ∨ x = G.opp a ∨ x = G.opp b := by
    have hc : ({a, b, G.opp a, G.opp b} : Finset G.Dart).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, hab, (G.opp_ne a).symm,
          Finset.mem_singleton, hao, or_self, not_false_eq_true]),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, hbo, Finset.mem_singleton,
            (G.opp_ne b).symm, or_self, not_false_eq_true]),
        Finset.card_pair hoo]
    have := Finset.eq_univ_of_card _ (hc.trans (Nat.card_eq_fintype_card.symm.trans hcard).symm)
    intro x
    have hx := Finset.mem_univ x
    rw [← this] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hn : ∀ H : Subgroup (Equiv.Perm G.Dart), G.next ∈ H →
      Nat.card (MulAction.orbitRel.Quotient H G.Dart) = 1 := fun H hH ↦
    card_orbitRel_quotient_eq_one H a fun x ↦ by
      rcases hcover x with rfl | rfl | rfl | rfl
      · exact ⟨1, one_mem _, rfl⟩
      · exact ⟨_, hH, h1⟩
      · exact ⟨_, pow_mem hH 2, by simp only [pow_two, Equiv.Perm.coe_mul, Function.comp_apply, h1,
          h2]⟩
      · exact ⟨_, pow_mem hH 3, by simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, h1, h2, h3]⟩
  have hf : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (G.next * G.opp))
      G.Dart) = 1 :=
    card_orbitRel_quotient_eq_one _ a fun x ↦ by
      have hm := Subgroup.mem_zpowers (G.next * G.opp)
      rcases hcover x with rfl | rfl | rfl | rfl
      · exact ⟨1, one_mem _, rfl⟩
      · exact ⟨_, pow_mem hm 3, by simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, h3, G.opp_opp, h2, h1]⟩
      · exact ⟨_, pow_mem hm 2, by simp only [pow_two, Equiv.Perm.coe_mul, Function.comp_apply, h3,
          G.opp_opp, h2]⟩
      · exact ⟨_, hm, by simp only [Equiv.Perm.coe_mul, Function.comp_apply, h3]⟩
  have := G.planar
  rw [hn _ (Subgroup.mem_zpowers _), hf,
      hn _ (Subgroup.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or])), hcard] at this
  norm_num at this

/-- Fixes the orientation: at a `4`-valent vertex joined to the bottom points `a, b` (left to right)
and the top points `c, d`, the successor under `next` of the dart towards `b` is the dart towards
`a` (clockwise in the strip); with `next_boundary` reversed it would be the dart towards `d`.
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.next_opp_of_bottom_top (G : P.StandardGraph) (a b c d : G.Dart)
    (hbot : G.bottom = [a, b]) (htop : G.top = [c, d])
    (hopp : ∀ x, G.opp x ∈ G.bottom ++ G.top ↔ x ∉ G.bottom ++ G.top)
    (hvert : ∀ x y, x ∉ G.bottom ++ G.top → y ∉ G.bottom ++ G.top →
      ∃ n : ℕ, (G.next ^ n) x = y) :
    G.next (G.opp b) = G.opp a := by
  classical
  let _ : Fintype G.Dart := G.fintypeDart
  have hmem : ∀ x, x ∈ G.bottom ++ G.top ↔ x = a ∨ x = b ∨ x = c ∨ x = d := fun x ↦ by
    simp only [hbot, htop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false]
  have hnb := G.next_boundary
  simp only [hbot, htop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq,
    and_true] at hnb
  obtain ⟨ha, hb, hd, hc⟩ := hnb
  have hnd : [a, b, c, d].Nodup := by
    simpa only [hbot, htop, List.cons_append, List.nil_append] using G.boundary_nodup
  have hni : ∀ x, x ∉ G.bottom ++ G.top → G.next x ∉ G.bottom ++ G.top := fun x hx hnx ↦ by
    rw [hmem] at hx hnx
    rcases hnx with h | h | h | h
    · exact hx (Or.inr (Or.inr (Or.inl (G.next.injective (h.trans hc.symm)))))
    · exact hx (Or.inl (G.next.injective (h.trans ha.symm)))
    · exact hx (Or.inr (Or.inr (Or.inr (G.next.injective (h.trans hd.symm)))))
    · exact hx (Or.inr (Or.inl (G.next.injective (h.trans hb.symm))))
  have hob : ∀ x ∈ G.bottom ++ G.top, G.opp x ∉ G.bottom ++ G.top := fun x hx h ↦ (hopp x).1 h hx
  have hnB : ∀ x ∈ G.bottom ++ G.top, G.next x ∈ G.bottom ++ G.top := fun x hx ↦ by
    rcases (hmem x).1 hx with rfl | rfl | rfl | rfl <;>
      simp only [hmem, ha, hb, hc, hd, true_or, or_true]
  by_contra hne
  have hE : 8 ≤ Nat.card G.Dart := by
    have h8 : ([a, b, c, d] ++ [a, b, c, d].map G.opp).Nodup := by
      refine List.nodup_append.2 ⟨hnd, hnd.map G.opp.injective, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hz' : z ∈ G.bottom ++ G.top := by
        simpa only [hmem, List.mem_cons, List.not_mem_nil, or_false] using hz
      have hx' : x ∈ G.bottom ++ G.top := by
        simpa only [hmem, List.mem_cons, List.not_mem_nil, or_false] using hx
      exact hob z hz' (hxy ▸ hx')
    simpa only [Nat.card_eq_fintype_card, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil] using h8.length_le_card
  have hV : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers G.next) G.Dart) ≤ 2 := by
    refine card_orbitRel_quotient_le _ [a, G.opp a] fun x ↦ ?_
    by_cases hx : x ∈ G.bottom ++ G.top
    · refine ⟨a, List.mem_cons_self, ?_⟩
      rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
      · exact ⟨1, one_mem _, rfl⟩
      · exact ⟨_, Subgroup.npow_mem_zpowers _ 3, by simp only [pow_succ, pow_zero, one_mul,
          Equiv.Perm.coe_mul, Function.comp_apply, hb, hd, hc]⟩
      · exact ⟨_, Subgroup.npow_mem_zpowers _ 1, by simp only [pow_one, hc]⟩
      · exact ⟨_, Subgroup.npow_mem_zpowers _ 2, by simp only [pow_succ, pow_zero, one_mul,
          Equiv.Perm.coe_mul, Function.comp_apply, hd, hc]⟩
    · obtain ⟨n, hn⟩ := hvert x (G.opp a) hx (hob a ((hmem a).2 (Or.inl rfl)))
      exact ⟨G.opp a, List.mem_cons_of_mem _ List.mem_cons_self, _,
        Subgroup.npow_mem_zpowers _ n, hn⟩
  have hF : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (G.next * G.opp)) G.Dart)
      ≤ 3 := by
    have hφ := Subgroup.mem_zpowers (G.next * G.opp)
    have hB : ∀ x ∈ G.bottom ++ G.top, ∃ y ∈ [a, c, d],
        ∃ g ∈ Subgroup.zpowers (G.next * G.opp), g x = y := fun x hx ↦ by
      rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
      · exact ⟨x, List.mem_cons_self, 1, one_mem _, rfl⟩
      · have hz := hni _ (hob x ((hmem x).2 (Or.inr (Or.inl rfl))))
        have hoz := (hopp (G.next (G.opp x))).2 hz
        rw [hmem] at hoz
        refine ⟨G.next (G.opp (G.next (G.opp x))), ?_, _, pow_mem hφ 2,
          by simp only [pow_two, Equiv.Perm.coe_mul, Function.comp_apply]⟩
        rcases hoz with h | h | h | h
        · exact absurd (by rw [← h, G.opp_opp]) hne
        all_goals simp only [h, hb, hc, hd, List.mem_cons, List.not_mem_nil, or_false, true_or,
          or_true]
      · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self, 1, one_mem _, rfl⟩
      · exact ⟨x, by simp only [List.mem_cons, List.not_mem_nil, or_false, or_true], 1,
          one_mem _, rfl⟩
    refine card_orbitRel_quotient_le _ [a, c, d] fun x ↦ ?_
    by_cases hx : x ∈ G.bottom ++ G.top
    · exact hB x hx
    · obtain ⟨y, hy, g, hg, hgy⟩ := hB _ (hnB _ ((hopp x).2 hx))
      exact ⟨y, hy, g * (G.next * G.opp), mul_mem hg hφ, hgy⟩
  have hC : 0 < Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {G.next, G.opp})
      G.Dart) :=
    have : Nonempty (MulAction.orbitRel.Quotient (Subgroup.closure {G.next, G.opp}) G.Dart) :=
      ⟨⟦a⟧⟩
    Nat.card_pos
  have := G.planar
  omega

/-- Excludes self-nesting: no component of a standard graph lies in one of its own faces, and no
circle lies inside itself.
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.place_ne_self (G : P.StandardGraph) :
    (∀ c, G.place (.inl c) ≠ some (.inl (G.root c))) ∧
      ∀ c, G.place (.inr c) ≠ some (.inr c) :=
  ⟨fun c hc ↦ G.place_wf.irrefl.irrefl (.inl c) ⟨_, MulAction.mem_orbit_self _, hc⟩,
    fun c hc ↦ G.place_wf.irrefl.irrefl (.inr c) hc⟩

/-- The standard graph with no edges and one box labelled `α_s`. -/
noncomputable def boxGraph (s : B) : P.StandardGraph where
  Dart := Empty
  opp := 1
  opp_opp d := d.elim
  opp_ne d := d.elim
  next := 1
  bottom := []
  top := []
  boundary_nodup := List.nodup_nil
  next_boundary := by simp only [Equiv.Perm.coe_one, List.reverse_nil, List.append_nil,
      List.map_nil, List.rotate_nil]
  color d := d.elim
  color_opp d := d.elim
  vertex d := d.elim
  planar := by simp only [Nat.card_of_isEmpty, CharP.cast_eq_zero, EuclideanDomain.zero_div,
      sub_self, add_zero, mul_zero]
  Comp := Empty
  root := Empty.elim
  root_closed c := c.elim
  root_injective c := c.elim
  root_surjective d := d.elim
  Circle := Empty
  circleColor := Empty.elim
  place _ := none
  place_wf := ⟨fun x ↦ by rcases x with c | c <;> exact c.elim⟩
  Box := Unit
  face _ := none
  label _ := SymmetricAlgebra.ι k _ (P.root s)
  polyDegree _ := 1
  label_mem _ := by rw [pow_one]; exact LinearMap.mem_range_self _ _

/-- A box labelled by a simple root has degree `2` (`𝔥^*` sits in degree 2).
Catalogue: rt-def-standard-graph. -/
theorem degree_boxGraph (s : B) : (P.boxGraph s).degree = 2 := by
  simp only [StandardGraph.degree, boxGraph, mul_one, Finset.sum_const, smul_eq_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_eq_right₀]
  rfl

/-- Every interior vertex of a standard graph has even valence at least `4`.
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.valence_interior (G : P.StandardGraph) (d : G.Dart)
    (hd : d ∉ G.bottom ++ G.top) :
    4 ≤ Function.minimalPeriod G.next d ∧ Even (Function.minimalPeriod G.next d) := by
  obtain ⟨t, hne, h0, hper, -⟩ := G.vertex d hd
  have h1 := M.off_diagonal _ _ hne
  refine ⟨by omega, ?_⟩
  rw [hper]
  exact even_two_mul _

namespace PrepA2

noncomputable section

/-- The `A₂` Cartan matrix `!![2, -1; -1, 2]` over `ℚ`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]

/-- The roots of `A₂` on `ℚ²`: `α_t = Σ_r a_rt e_r^*`. -/
def rootA2 (t : Fin 2) : Dual ℚ (Fin 2 →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun r ↦ cartanA2 r t

/-- The simple reflections of `A₂` on `ℚ²`. -/
def reflA2 (s : Fin 2) : End ℚ (Fin 2 →₀ ℚ) :=
  preReflection (Finsupp.single s 1) (rootA2 s)

/-- The pairing of the roots of `A₂` with the standard basis. -/
theorem rootA2_single (s t : Fin 2) :
    rootA2 t (Finsupp.single s 1) = if s = t then 2 else -1 := by
  fin_cases s <;> fin_cases t <;> simp [rootA2, cartanA2]

/-- Two distinct simple reflections of `A₂` generate a braid of order `3`. -/
theorem reflA2_cube (s t : Fin 2) (hst : s ≠ t) : (reflA2 s * reflA2 t) ^ 3 = 1 := by
  apply Finsupp.lhom_ext
  intro a b
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
  all_goals
    fin_cases a <;>
      simp [reflA2, pow_succ, preReflection_apply, rootA2, cartanA2] <;>
      ext i <;> fin_cases i <;> simp <;> ring

/-- The off-diagonal entries of the `A₂` Coxeter matrix are `3`. -/
theorem A2_apply_of_ne {s t : Fin 2} (hst : s ≠ t) : (CoxeterMatrix.A 2) s t = 3 := by
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | rfl

/-- A pre-reflection with `f x = 2` is an involution. -/
theorem preRefl_mul_self {x : Fin 2 →₀ ℚ} {f : Dual ℚ (Fin 2 →₀ ℚ)} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization of `A₂` on `ℚ²`: `α_s^∨ = e_s`, Cartan matrix `!![2, -1; -1, 2]`. -/
def realA2 : (CoxeterMatrix.A 2).Realization ℚ (Fin 2 →₀ ℚ) where
  coroot s := Finsupp.single s 1
  root := rootA2
  root_coroot s := by rw [rootA2_single, if_pos rfl]
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [CoxeterMatrix.diagonal, pow_one]
      exact preRefl_mul_self (x := Finsupp.single s 1) (f := rootA2 s)
        (by rw [rootA2_single, if_pos rfl])
    · rw [A2_apply_of_ne hst]
      exact reflA2_cube s t hst
  twoColorQuantum_eq_zero s t hst _ := by
    rw [rootA2_single, rootA2_single, if_neg hst, if_neg (Ne.symm hst), neg_neg,
      A2_apply_of_ne hst]
    simp [CoxeterMatrix.Realization.twoColorQuantum]

/-- The single `6`-valent vertex of `A₂` (colours `0, 1` alternating, `m_01 = 3`) as a standard
graph for the realization `realA2`: twelve darts, one interior vertex, bottom boundary `0 1 0`,
top boundary `1 0 1`. See more: Elias–Williamson, *Soergel calculus*, Definition 4.2.
Catalogue: rt-def-standard-graph. -/
def hexA2_prepWitness : StandardGraph realA2 :=
  vertexGraph 0 1 zero_ne_one (by rw [A2_apply_of_ne zero_ne_one]; exact three_ne_zero)

/-- The hexavalent vertex has twelve darts (six edges), so it is not an empty graph.
Catalogue: rt-def-standard-graph. -/
theorem card_dart_hexA2_prepWitness : Nat.card hexA2_prepWitness.Dart = 12 := by
  change Nat.card (Bool × ZMod (2 * (CoxeterMatrix.A 2) 0 1)) = 12
  rw [A2_apply_of_ne zero_ne_one]
  simp [Nat.card_eq_fintype_card]

/-- The hexavalent vertex has an interior dart (the vertex itself) and degree `0`.
Catalogue: rt-def-standard-graph. -/
theorem hexA2_prepWitness_interior : hexA2_prepWitness.degree = 0 ∧
    ∃ d, d ∉ hexA2_prepWitness.bottom ++ hexA2_prepWitness.top := by
  refine ⟨rfl, ?_⟩
  have : NeZero (2 * (CoxeterMatrix.A 2) 0 1) :=
    ⟨by rw [A2_apply_of_ne zero_ne_one]; norm_num⟩
  refine ⟨((false, 0) : Bool × ZMod (2 * (CoxeterMatrix.A 2) 0 1)), fun h ↦ ?_⟩
  have h' : ((false, 0) : Bool × ZMod (2 * (CoxeterMatrix.A 2) 0 1)) ∈
      CoxeterMatrix.Realization.vertexBoundary _ := by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_reverse.1 h)
  obtain ⟨_, _, he⟩ := List.mem_map.1 h'
  exact Bool.noConfusion (congrArg Prod.fst he)

end

end PrepA2

section Points

/-- The value at the point `v` of `h` of a polynomial function on `h`. -/
noncomputable def evalAt (v : h) : (SymmetricAlgebra k (Dual k h)) →ₐ[k] k :=
  SymmetricAlgebra.lift (Dual.eval k h v)

/-- The action on `R` is the action on functions: `(w f)(v) = f(w⁻¹ v)`. -/
theorem evalAt_polyAction (w : W) (f : (SymmetricAlgebra k (Dual k h))) (v : h) :
    evalAt v (P.polyAction cs w f) = evalAt (P.representation cs w⁻¹ v) f := by
  have key : (evalAt v).comp (P.polyAction cs w) = evalAt (P.representation cs w⁻¹ v) := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    show evalAt v (P.polyAction cs w (SymmetricAlgebra.ι k _ φ)) =
      evalAt (P.representation cs w⁻¹ v) (SymmetricAlgebra.ι k _ φ)
    simp only [polyAction, evalAt, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      Dual.eval_apply, LinearMap.dualMap_apply]
  exact DFunLike.congr_fun key f

/-- In type `A₁` over `ℝ` the reflection `s` acts on the polynomial functions on the line by
`(s f)(v) = f(-v)`. -/
theorem evalAt_polyAction_a1_real (f : SymmetricAlgebra ℝ (Dual ℝ ℝ)) (v : ℝ) :
    evalAt v ((Sanity.a1 ℝ).polyAction Sanity.csA1 (Sanity.csA1.simple 0) f) = evalAt (-v) f := by
  rw [evalAt_polyAction, CoxeterSystem.inv_simple, Sanity.a1_simple_apply]

/-- The identity of `W` acts trivially on `R`. -/
theorem polyAction_one : P.polyAction cs 1 = AlgHom.id k (SymmetricAlgebra k (Dual k h)) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs 1 (SymmetricAlgebra.ι k _ φ) = SymmetricAlgebra.ι k _ φ
  simp only [polyAction, inv_one, map_one, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1

/-- The `k`-point `(a, b)` of `h × h`: the functions `f ⊗ g` with `f(a) g(b) = 0`
generate a prime of `R ⊗ R`. -/
noncomputable def pointAt [IsDomain k] (a b : h) : PrimeSpectrum ((SymmetricAlgebra k (Dual k h))
    ⊗[k] (SymmetricAlgebra k (Dual k h))) :=
  ⟨RingHom.ker (Algebra.TensorProduct.productMap (evalAt a) (evalAt b)), RingHom.ker_isPrime _⟩

/-- The `k`-points of `Gr(A)` are the pairs `(x v, v)` with `x ∈ A`. -/
theorem pointAt_mem_graphLocus_iff [IsDomain k] (A : Set W) (a b : h) :
    pointAt a b ∈ P.graphLocus cs A ↔ ∃ x ∈ A, a = P.representation cs x b := by
  simp only [graphLocus, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, exists_prop]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hb : P.representation cs x⁻¹ a = b := by
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      have hmem : P.polyAction cs x (SymmetricAlgebra.ι k _ φ) ⊗ₜ[k] (1 : (SymmetricAlgebra k (Dual
          k h))) -
          (1 : (SymmetricAlgebra k (Dual k h))) ⊗ₜ[k] SymmetricAlgebra.ι k _ φ ∈
          RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k
              h))) (P.polyAction cs x)) := by
        rw [RingHom.mem_ker, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
          Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply, map_one,
          mul_one, one_mul, sub_self]
      have h0 : Algebra.TensorProduct.productMap (evalAt a) (evalAt b)
          (P.polyAction cs x (SymmetricAlgebra.ι k _ φ) ⊗ₜ[k] (1 : (SymmetricAlgebra k (Dual k h)))
              -
            (1 : (SymmetricAlgebra k (Dual k h))) ⊗ₜ[k] SymmetricAlgebra.ι k _ φ) = 0 := hx hmem
      rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, map_one, one_mul,
        evalAt_polyAction] at h0
      simpa only [evalAt, SymmetricAlgebra.lift_ι_apply, Dual.eval_apply, map_sub] using h0
    rw [← hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · have hb : P.representation cs x⁻¹ a = b := by
      rw [hx, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have key : Algebra.TensorProduct.productMap (evalAt a) (evalAt b) =
        (evalAt a).comp (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k
            h))) (P.polyAction cs x)) := by
      refine Algebra.TensorProduct.ext' fun f g ↦ ?_
      rw [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_mul,
        evalAt_polyAction, hb]
    intro r hr
    have hr' : Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
        (P.polyAction cs x) r = 0 := hr
    show Algebra.TensorProduct.productMap (evalAt a) (evalAt b) r = 0
    rw [key, AlgHom.comp_apply, hr', map_zero]

/-- The skyscraper bimodule at the point `(a, b)` of `h × h`: the ring `k`, on which
`f ⊗ g` acts by `f(a) g(b)`. -/
def Skyscraper (k : Type*) {h : Type*} (_a _b : h) : Type _ := k

instance (a b : h) : AddCommGroup (Skyscraper k a b) := inferInstanceAs (AddCommGroup k)

noncomputable instance (a b : h) : Module ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k
    (Dual k h))) (Skyscraper k a b) :=
  Module.compHom k (Algebra.TensorProduct.productMap (evalAt a) (evalAt b)).toRingHom

section Gamma

variable (N : Type*) [AddCommGroup N]
  [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N]

/-- `Γ_A N` grows with `A`. -/
theorem supportSubmodule_mono {A A' : Set W} (hA : A ⊆ A') :
    P.supportSubmodule cs N A ≤ P.supportSubmodule cs N A' := fun _ hn ↦
  hn.trans (Set.biUnion_subset_biUnion_left hA)

/-- `Γ_A` is additive: an element of a product of bimodules is supported on `Gr(A)` exactly when
both of its components are. -/
theorem supportSubmodule_prod (N' : Type*) [AddCommGroup N']
    [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N'] (A : Set W) :
    P.supportSubmodule cs (N × N') A =
      (P.supportSubmodule cs N A).prod (P.supportSubmodule cs N' A) := by
  ext ⟨n, n'⟩
  have ht : Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
      (N × N') (n, n') =
      Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) N n ⊓
          Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) N'
              n' := by
    ext r
    simp only [Ideal.mem_torsionOf_iff, Submodule.mem_inf, Prod.smul_mk, Prod.mk_eq_zero]
  rw [Submodule.mem_prod]
  show PrimeSpectrum.zeroLocus _ ⊆ _ ↔ PrimeSpectrum.zeroLocus _ ⊆ _ ∧ PrimeSpectrum.zeroLocus _ ⊆ _
  rw [ht, PrimeSpectrum.zeroLocus_inf, Set.union_subset_iff]

/-- An element lies in `Γ_A N` exactly when the support, in Mathlib's sense, of the sub-bimodule
that it generates lies in `Gr(A)`. -/
theorem mem_supportSubmodule_iff_support (A : Set W) (n : N) :
    n ∈ P.supportSubmodule cs N A ↔
      Module.support ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
          (((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) ∙ n) ⊆
              P.graphLocus cs A := by
  have he : PrimeSpectrum.zeroLocus (Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k]
      (SymmetricAlgebra k (Dual k h))) N n : Set ((SymmetricAlgebra k (Dual k h)) ⊗[k]
          (SymmetricAlgebra k (Dual k h)))) =
      Module.support ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
          (((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) ∙ n) := by
    rw [Module.support_eq_zeroLocus, ← Ideal.annihilator_span_singleton_eq_torsionOf]
  rw [← he]
  rfl

end Gamma

/-- A nonzero element of the skyscraper at `(a, b)` lies in `Γ_A` exactly when `(a, b)`
lies on one of the graphs `Gr(x)`, `x ∈ A`. -/
private theorem mem_supportSubmodule_skyscraper_iff [IsDomain k] (A : Set W) (a b : h)
    {n : Skyscraper k a b} (hn : n ≠ 0) :
    n ∈ P.supportSubmodule cs (Skyscraper k a b) A ↔ ∃ x ∈ A, a = P.representation cs x b := by
  rw [← pointAt_mem_graphLocus_iff]
  have htors : Ideal.torsionOf ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k
      h))) (Skyscraper k a b) n = (pointAt a b).asIdeal := by
    ext r
    rw [Ideal.mem_torsionOf_iff]
    show Algebra.TensorProduct.productMap (evalAt a) (evalAt b) r * (show k from n) = 0 ↔
      Algebra.TensorProduct.productMap (evalAt a) (evalAt b) r = 0
    exact ⟨fun h0 ↦ (mul_eq_zero.1 h0).resolve_right hn, fun h0 ↦ by rw [h0, zero_mul]⟩
  refine ⟨fun hmem ↦ hmem ?_, fun hpt ↦ ?_⟩
  · rw [htors, PrimeSpectrum.mem_zeroLocus]
  · show PrimeSpectrum.zeroLocus _ ⊆ P.graphLocus cs A
    rw [htors]
    simp only [graphLocus, Set.mem_iUnion, exists_prop] at hpt ⊢
    obtain ⟨x, hxA, hx⟩ := hpt
    exact fun 𝔮 h𝔮 ↦ Set.mem_biUnion hxA
      ((PrimeSpectrum.mem_zeroLocus _ _).2 (((PrimeSpectrum.mem_zeroLocus _ _).1 hx).trans
        ((PrimeSpectrum.mem_zeroLocus _ _).1 h𝔮)))

/-- The skyscraper at the point `(a, b)` of `h × h` is supported on `Gr(A)` exactly when
`(a, b) = (x b, b)` for some `x ∈ A`: on points, `Gr(x)` is the twisted graph `{(x v, v)}`. -/
theorem supportSubmodule_skyscraper_eq_top_iff [IsDomain k] (A : Set W) (a b : h) :
    P.supportSubmodule cs (Skyscraper k a b) A = ⊤ ↔ ∃ x ∈ A, a = P.representation cs x b := by
  refine ⟨fun htop ↦ ?_, fun hpt ↦ eq_top_iff.2 fun n _ ↦ ?_⟩
  · exact (P.mem_supportSubmodule_skyscraper_iff cs A a b (n := (1 : k))
      (one_ne_zero (α := k))).1 (htop ▸ Submodule.mem_top)
  · by_cases hn : n = 0
    · rw [hn]; exact zero_mem _
    · exact (P.mem_supportSubmodule_skyscraper_iff cs A a b hn).2 hpt

/-- Off the graphs, `Γ_A` of a skyscraper vanishes. -/
theorem supportSubmodule_skyscraper_eq_bot [IsDomain k] (A : Set W) (a b : h)
    (hab : ∀ x ∈ A, a ≠ P.representation cs x b) :
    P.supportSubmodule cs (Skyscraper k a b) A = ⊥ := by
  refine eq_bot_iff.2 fun n hn ↦ ?_
  by_contra hn0
  obtain ⟨x, hxA, hx⟩ := (P.mem_supportSubmodule_skyscraper_iff cs A a b hn0).1 hn
  exact hab x hxA hx

/-- The regular bimodule `R ⊗ R` is not supported on `Gr(A)` as soon as some point of `h × h`
lies off `Gr(A)`: its unit is not in `Γ_A`. -/
theorem one_notMem_supportSubmodule [IsDomain k] (A : Set W) (a b : h)
    (hab : ∀ x ∈ A, a ≠ P.representation cs x b) :
    (1 : (SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) ∉ P.supportSubmodule
        cs ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) A := fun h1 ↦ by
  have hpt : pointAt a b ∈ P.graphLocus cs A := h1 <| by
    rw [PrimeSpectrum.mem_zeroLocus]
    intro r hr
    rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff, smul_eq_mul, mul_one] at hr
    rw [hr]
    exact zero_mem _
  obtain ⟨x, hxA, hx⟩ := (P.pointAt_mem_graphLocus_iff cs A a b).1 hpt
  exact hab x hxA hx

/-- For a faithful realization over a domain, the standard bimodule `R_x` has no nonzero element
supported on `Gr(A)` when `x ∉ A`: `Γ_A R_x = 0`. -/
theorem supportSubmodule_standardBimodule_eq_bot [IsDomain k] (hP : P.IsFaithful cs) {x : W}
    {A : Set W} (hx : x ∉ A) : P.supportSubmodule cs (P.StandardBimodule cs x) A = ⊥ := by
  refine eq_bot_iff.2 fun n hn ↦ ?_
  by_contra hn0
  have hn0' : (show (SymmetricAlgebra k (Dual k h)) from n) ≠ 0 := hn0
  have hpt : (⟨RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual
      k h)))
      (P.polyAction cs x)), RingHom.ker_isPrime _⟩ : PrimeSpectrum ((SymmetricAlgebra k (Dual k h))
          ⊗[k] (SymmetricAlgebra k (Dual k h)))) ∈
      P.graphLocus cs A := hn <| by
    rw [PrimeSpectrum.mem_zeroLocus]
    intro r hr
    rw [SetLike.mem_coe, Ideal.mem_torsionOf_iff] at hr
    have hr' : Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
        (P.polyAction cs x) r *
        (show (SymmetricAlgebra k (Dual k h)) from n) = 0 := hr
    exact (mul_eq_zero.1 hr').resolve_right hn0'
  simp only [graphLocus, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, exists_prop] at hpt
  obtain ⟨y, hyA, hy⟩ := hpt
  refine hx ?_
  have hyx : P.representation cs y⁻¹ = P.representation cs x⁻¹ := by
    refine LinearMap.ext fun v ↦ ?_
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    have hmem : P.polyAction cs y (SymmetricAlgebra.ι k _ φ) ⊗ₜ[k] (1 : (SymmetricAlgebra k (Dual k
        h))) -
        (1 : (SymmetricAlgebra k (Dual k h))) ⊗ₜ[k] SymmetricAlgebra.ι k _ φ ∈
        RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
            (P.polyAction cs y)) := by
      rw [RingHom.mem_ker, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply, map_one,
        mul_one, one_mul, sub_self]
    have h0 : Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
        (P.polyAction cs x)
        (P.polyAction cs y (SymmetricAlgebra.ι k _ φ) ⊗ₜ[k] (1 : (SymmetricAlgebra k (Dual k h))) -
          (1 : (SymmetricAlgebra k (Dual k h))) ⊗ₜ[k] SymmetricAlgebra.ι k _ φ) = 0 := hy hmem
    rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply, map_one,
      mul_one, one_mul] at h0
    have h1 := congrArg (evalAt v) h0
    rw [map_sub, evalAt_polyAction, evalAt_polyAction, map_zero] at h1
    simpa only [evalAt, SymmetricAlgebra.lift_ι_apply, Dual.eval_apply, map_sub] using h1
  rw [← inv_inj.1 (hP hyx)]
  exact hyA

/-- In type `A₁` over `ℝ` (`W = {1, s}`, with `s` acting on `h = ℝ` by `-1`), the standard
bimodule `R_s` is supported on the antidiagonal `Gr(s)`, and no nonzero element of it is
supported on the diagonal `Gr(1)`. -/
theorem supportSubmodule_standardBimodule_a1_real :
    (Sanity.a1 ℝ).supportSubmodule Sanity.csA1
        ((Sanity.a1 ℝ).StandardBimodule Sanity.csA1 (Sanity.csA1.simple 0))
        {Sanity.csA1.simple 0} = ⊤ ∧
      (Sanity.a1 ℝ).supportSubmodule Sanity.csA1
        ((Sanity.a1 ℝ).StandardBimodule Sanity.csA1 (Sanity.csA1.simple 0)) {1} = ⊥ :=
  ⟨supportSubmodule_standardBimodule _ _ _ _ rfl,
    supportSubmodule_standardBimodule_eq_bot _ _ (Sanity.a1_isFaithful ℝ two_ne_zero)
      Sanity.simple_ne_one⟩

end Points

namespace PrepA2

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

/-- The rotation `s t` of `A₂` sends `e_s` to `e_t`, and its inverse `t s` sends `e_s` to
`-e_s - e_t`. -/
theorem realA2_rotation_single :
    realA2.representation cs (cs.simple 0 * cs.simple 1) (Finsupp.single 0 1) =
        Finsupp.single 1 1 ∧
      realA2.representation cs (cs.simple 1 * cs.simple 0) (Finsupp.single 0 1) =
        -Finsupp.single 0 1 - Finsupp.single 1 1 := by
  have hs : ∀ r : Fin 2, realA2.representation cs (cs.simple r) =
      preReflection (Finsupp.single r 1) (rootA2 r) := fun r ↦ representation_simple _ _ r
  have hr : ∀ (r u : Fin 2) (c : ℚ), rootA2 u (Finsupp.single r c) =
      c * (if r = u then 2 else -1) := fun r u c ↦ by
    rw [← Finsupp.smul_single_one, map_smul, rootA2_single, smul_eq_mul]
  constructor <;>
    · rw [map_mul, hs, hs]
      ext a
      fin_cases a <;>
        simp [preReflection_apply, hr] <;> norm_num

/-- In `A₂` the rotation `x = s t` acts on `R` by `x(α_s) = α_t`, and its inverse `t s` by
`α_s ↦ -(α_s + α_t)`. -/
theorem polyAction_realA2_rotation :
    realA2.polyAction cs (cs.simple 0 * cs.simple 1) (SymmetricAlgebra.ι ℚ _ (realA2.root 0)) =
        SymmetricAlgebra.ι ℚ _ (realA2.root 1) ∧
      realA2.polyAction cs (cs.simple 1 * cs.simple 0) (SymmetricAlgebra.ι ℚ _ (realA2.root 0)) =
        -(SymmetricAlgebra.ι ℚ _ (realA2.root 0) + SymmetricAlgebra.ι ℚ _ (realA2.root 1)) := by
  have hv : ∀ (w : W) (φ : Dual ℚ (Fin 2 →₀ ℚ)),
      realA2.polyAction cs w (SymmetricAlgebra.ι ℚ _ φ) =
        SymmetricAlgebra.ι ℚ _ ((realA2.representation cs w⁻¹).dualMap φ) := fun w φ ↦ by
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  have hs : ∀ r : Fin 2, realA2.representation cs (cs.simple r) =
      preReflection (Finsupp.single r 1) (rootA2 r) := fun r ↦ representation_simple _ _ r
  have hr : ∀ (r u : Fin 2) (c : ℚ), rootA2 u (Finsupp.single r c) =
      c * (if r = u then 2 else -1) := fun r u c ↦ by
    rw [← Finsupp.smul_single_one, map_smul, rootA2_single, smul_eq_mul]
  constructor
  · rw [hv, mul_inv_rev, CoxeterSystem.inv_simple, CoxeterSystem.inv_simple, map_mul, hs, hs]
    congr 1
    ext a
    fin_cases a <;>
      simp [realA2, preReflection_apply, hr] <;> norm_num
  · rw [hv, mul_inv_rev, CoxeterSystem.inv_simple, CoxeterSystem.inv_simple, map_mul, hs, hs,
      ← map_add, ← map_neg]
    congr 1
    ext a
    fin_cases a <;>
      simp [realA2, preReflection_apply, hr] <;> norm_num

/-- In `A₂`, with `x = s t`: the point `(e_t, e_s) = (x e_s, e_s)` of `h × h` lies on `Gr(x)`
and not on `Gr(x⁻¹)`, so its skyscraper is all of `Γ_{x}` and has zero `Γ_{x⁻¹}`. -/
theorem supportSubmodule_skyscraper_realA2 :
    realA2.supportSubmodule cs
        (Skyscraper ℚ (Finsupp.single (1 : Fin 2) (1 : ℚ)) (Finsupp.single (0 : Fin 2) (1 : ℚ)))
        {cs.simple 0 * cs.simple 1} = ⊤ ∧
      realA2.supportSubmodule cs
        (Skyscraper ℚ (Finsupp.single (1 : Fin 2) (1 : ℚ)) (Finsupp.single (0 : Fin 2) (1 : ℚ)))
        {cs.simple 1 * cs.simple 0} = ⊥ := by
  obtain ⟨h1, h2⟩ := realA2_rotation_single cs
  refine ⟨(supportSubmodule_skyscraper_eq_top_iff _ _ _ _ _).2 ⟨_, rfl, h1.symm⟩,
    supportSubmodule_skyscraper_eq_bot _ _ _ _ _ fun x hx heq ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hx, h2] at heq
  have := DFunLike.congr_fun heq 0
  simp at this

end PrepA2

section AffineA1

/-- An element below another one of the same or a smaller length is equal to it. -/
theorem eq_of_bruhatLE_of_length_le {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) {u w : W} (huw : cs.BruhatLE u w)
    (hl : cs.length w ≤ cs.length u) : u = w := by
  induction huw with
  | refl => rfl
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc
    exact absurd ((length_le_of_bruhatLE cs hab).trans_lt hlt) (not_lt.2 hl)

/-- The Coxeter matrix of the affine Weyl group of type `A₁`, the infinite dihedral group: two
simple reflections `s₀`, `s₁` with `m(s₀, s₁) = ∞`. -/
def affineA1 : CoxeterMatrix (Fin 2) where
  M := !![1, 0; 0, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal := by intro i i'; fin_cases i <;> fin_cases i' <;> simp

/-- The word of length `n` in which the two letters alternate, with first letter `i`. -/
def altWord : ℕ → Fin 2 → List (Fin 2)
  | 0, _ => []
  | n + 1, i => i :: altWord n (1 - i)

variable {W : Type*} [Group W] (cs : CoxeterSystem affineA1 W)

/-- The two reflections `y ↦ -y` and `y ↦ 2 - y` of `ℤ` satisfy the relations of `affineA1`. -/
theorem isLiftable_affineA1 :
    affineA1.IsLiftable ![Equiv.subLeft (0 : ℤ), Equiv.subLeft (2 : ℤ)] := by
  intro i i'
  fin_cases i <;> fin_cases i' <;> simp [affineA1] <;> ext y <;> simp

/-- The affine Weyl group of type `A₁` acting on the line, in the coordinate in which the walls
are the integers and the fundamental alcove is the interval from `0` to `1`: `s₀` is the
reflection `y ↦ -y` in the wall `0` and `s₁` the reflection `y ↦ 2 - y` in the wall `1`. -/
noncomputable def affineA1Action : W →* Equiv.Perm ℤ :=
  cs.lift ⟨_, isLiftable_affineA1⟩

/-- `s₀` acts as the reflection `y ↦ -y`. -/
theorem affineA1Action_simple_zero (y : ℤ) : affineA1Action cs (cs.simple 0) y = -y := by
  rw [affineA1Action, cs.lift_apply_simple isLiftable_affineA1]
  simp

/-- `s₁` acts as the reflection `y ↦ 2 - y`. -/
theorem affineA1Action_simple_one (y : ℤ) : affineA1Action cs (cs.simple 1) y = 2 - y := by
  rw [affineA1Action, cs.lift_apply_simple isLiftable_affineA1]
  simp

/-- Twice the number of walls between the fundamental alcove and its image under `g`. -/
def wallCount (g : Equiv.Perm ℤ) : ℕ := (g 0 + g 1 - 1).natAbs

/-- Each simple reflection moves the alcove across at most one wall, so an element of length
`ℓ` moves it across at most `ℓ` walls. -/
theorem wallCount_affineA1Action_le (w : W) :
    wallCount (affineA1Action cs w) ≤ 2 * cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [hω.eq]
  clear hω
  induction ω with
  | nil => simp [wallCount]
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, List.length_cons]
    simp only [wallCount, Equiv.Perm.coe_mul, Function.comp_apply] at ih ⊢
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [affineA1Action_simple_zero, affineA1Action_simple_zero]
      omega
    · rw [affineA1Action_simple_one, affineA1Action_simple_one]
      omega

/-- The product of the alternating word of length `n` moves the fundamental alcove across
exactly `n` walls (and one more letter on the left moves it one wall further). -/
theorem wallCount_affineA1Action_altWord (n : ℕ) (i : Fin 2) :
    wallCount (affineA1Action cs (cs.wordProd (altWord n i))) = 2 * n ∧
      wallCount (affineA1Action cs (cs.simple (1 - i) * cs.wordProd (altWord n i))) =
        2 * n + 2 := by
  induction n generalizing i with
  | zero =>
    simp only [altWord, cs.wordProd_nil, mul_one, map_one]
    refine ⟨by simp [wallCount], ?_⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp [wallCount, affineA1Action_simple_one]
    · simp [wallCount, affineA1Action_simple_zero]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (1 - i)
    rw [altWord, cs.wordProd_cons]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [wallCount, map_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        affineA1Action_simple_zero, affineA1Action_simple_one, sub_zero, sub_self] at ih1 ih2 ⊢
      omega
    · simp only [wallCount, map_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        affineA1Action_simple_zero, affineA1Action_simple_one, sub_zero, sub_self] at ih1 ih2 ⊢
      omega

/-- The alternating word `altWord n i` has `n` letters. -/
theorem length_altWord (n : ℕ) (i : Fin 2) : (altWord n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [altWord, List.length_cons, ih]

/-- In the affine Weyl group of type `A₁` every alternating word is a reduced expression. -/
theorem isReduced_altWord (n : ℕ) (i : Fin 2) : cs.IsReduced (altWord n i) := by
  have h1 := cs.length_wordProd_le (altWord n i)
  have h2 := wallCount_affineA1Action_le cs (cs.wordProd (altWord n i))
  rw [(wallCount_affineA1Action_altWord cs n i).1] at h2
  rw [CoxeterSystem.IsReduced]
  rw [length_altWord] at h1 ⊢
  omega

/-- In the affine Weyl group of type `A₁` the alternating word of length `n` has a product of
length `n`: apart from `1` there are exactly two elements of each length. -/
theorem length_wordProd_altWord (n : ℕ) (i : Fin 2) :
    cs.length (cs.wordProd (altWord n i)) = n :=
  (isReduced_altWord cs n i).eq.trans (length_altWord n i)

/-- Every element of the affine Weyl group of type `A₁` is the product of an alternating
word. -/
theorem exists_altWord (w : W) : ∃ n i, cs.wordProd (altWord n i) = w := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  induction ω with
  | nil => exact ⟨0, 0, rfl⟩
  | cons j ω ih =>
    obtain ⟨n, i, h⟩ := ih
    rw [cs.wordProd_cons, ← h]
    cases n with
    | zero => exact ⟨1, j, by simp [altWord]⟩
    | succ n =>
      by_cases hji : j = i
      · subst hji
        exact ⟨n, 1 - j, by rw [altWord, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]⟩
      · have hi : i = 1 - j := by fin_cases i <;> fin_cases j <;> simp_all
        exact ⟨n + 2, j, by rw [altWord, cs.wordProd_cons, hi]⟩

/-- Every alternating word is a subword of every longer alternating word. -/
theorem altWord_sublist {m n : ℕ} (hmn : m < n) (i j : Fin 2) :
    (altWord m j).Sublist (altWord n i) := by
  have hpre : ∀ (m n : ℕ) (i : Fin 2), m ≤ n → (altWord m i).Sublist (altWord n i) := by
    intro m
    induction m with
    | zero => exact fun _ _ _ ↦ List.nil_sublist _
    | succ m ih =>
      intro n i hmn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact (ih n (1 - i) (by omega)).cons_cons i
  by_cases hji : j = i
  · exact hji ▸ hpre m n j hmn.le
  · have hj : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact hj ▸ (hpre m n (1 - i) (by omega)).cons i

/-- **The Bruhat order of the affine Weyl group of type `A₁`** (the infinite dihedral group):
`u ≤ w` if and only if `u = w` or `u` is shorter than `w`. -/
theorem bruhatLE_affineA1_iff (u w : W) :
    cs.BruhatLE u w ↔ u = w ∨ cs.length u < cs.length w := by
  constructor
  · intro h
    rcases (length_le_of_bruhatLE cs h).eq_or_lt with hl | hl
    · exact Or.inl (eq_of_bruhatLE_of_length_le cs h hl.ge)
    · exact Or.inr hl
  · rintro (rfl | hl)
    · exact bruhatLE_refl cs u
    · obtain ⟨m, j, rfl⟩ := exists_altWord cs u
      obtain ⟨n, i, rfl⟩ := exists_altWord cs w
      rw [length_wordProd_altWord, length_wordProd_altWord] at hl
      exact bruhatLE_of_sublist cs (isReduced_altWord cs n i) (altWord_sublist hl i j)

/-- In the affine Weyl group of type `A₁`: `s₀ ≤ s₁ s₀ s₁`, the middle letter of a reduced
expression, which is neither a prefix nor a suffix of it. -/
theorem bruhatLE_affineA1_simple_zero :
    cs.BruhatLE (cs.simple 0) (cs.simple 1 * cs.simple 0 * cs.simple 1) := by
  have h := length_wordProd_altWord cs 3 1
  simp only [altWord, cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc] at h
  rw [bruhatLE_affineA1_iff, cs.length_simple]
  exact Or.inr (by rw [show (1 : Fin 2) - 1 = 0 from rfl, show (1 : Fin 2) - 0 = 1 from rfl] at h
                   rw [h]; norm_num)

/-- In the affine Weyl group of type `A₁`, `s₁ s₀` and `s₀ s₁` are not comparable: the Bruhat
order is not a total order. -/
theorem not_bruhatLE_affineA1_simple_mul_simple :
    ¬ cs.BruhatLE (cs.simple 1 * cs.simple 0) (cs.simple 0 * cs.simple 1) := by
  have h1 := length_wordProd_altWord cs 2 1
  have h0 := length_wordProd_altWord cs 2 0
  simp only [altWord, cs.wordProd_cons, cs.wordProd_nil, mul_one] at h0 h1
  rw [show (1 : Fin 2) - 1 = 0 from rfl] at h1
  rw [show (1 : Fin 2) - 0 = 1 from rfl] at h0
  rw [bruhatLE_affineA1_iff, h0, h1]
  rintro (h | h)
  · have h2 := congrArg (fun w ↦ affineA1Action cs w 0) h
    simp [affineA1Action_simple_zero, affineA1Action_simple_one] at h2
  · exact lt_irrefl _ h

end AffineA1

section Alcove

/-- An expression of least length of the element `w` of a group as a product of elements of the
set `S`: a list of elements of `S` with product `w` such that no list of elements of `S` with
product `w` is shorter. -/
def IsShortestExpression {G : Type*} [Group G] (S : Set G) (ts : List G) (w : G) : Prop :=
  (∀ t ∈ ts, t ∈ S) ∧ ts.prod = w ∧
    ∀ ts' : List G, (∀ t ∈ ts', t ∈ S) → ts'.prod = w → ts.length ≤ ts'.length

variable {ι R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R V N} {b : P.Base} {γ : ι} {B' : Type*}
  {C : CoxeterMatrix B'} {cs : CoxeterSystem C P.flip.affineWeylGroup}

/-- The product in the group of affine transformations of the simple reflections of a word is
its product in the affine Weyl group. -/
theorem prod_map_coe_simple (ω : List B') :
    (ω.map fun s ↦ (cs.simple s : N ≃ᵃ[R] N)).prod =
      ((cs.wordProd ω : P.flip.affineWeylGroup) : N ≃ᵃ[R] N) := by
  rw [CoxeterSystem.wordProd, SubmonoidClass.coe_list_prod, List.map_map]
  rfl

/-- The shortest expressions of `w` by elements of `Ŝ` are the reduced words of `w` in the
Coxeter system `(Ŵ, Ŝ)`. -/
theorem isShortestExpression_iff_of_isAlcoveCoxeterSystem (h : P.IsAlcoveCoxeterSystem b γ cs)
    (ts : List (N ≃ᵃ[R] N)) (w : P.flip.affineWeylGroup) :
    IsShortestExpression (P.affineSimpleReflections b γ) ts (w : N ≃ᵃ[R] N) ↔
      ∃ ω : List B', cs.IsReduced ω ∧ cs.wordProd ω = w ∧
        ω.map (fun s ↦ (cs.simple s : N ≃ᵃ[R] N)) = ts := by
  have key1 := prod_map_coe_simple (cs := cs)
  have key2 : ∀ ts : List (N ≃ᵃ[R] N), (∀ t ∈ ts, t ∈ P.affineSimpleReflections b γ) →
      ∃ ω : List B', ω.map (fun s ↦ (cs.simple s : N ≃ᵃ[R] N)) = ts := fun ts hts ↦ by
    rw [← h.2] at hts
    have h3 : ts ∈ Set.range (List.map fun s ↦ (cs.simple s : N ≃ᵃ[R] N)) := by
      rw [Set.range_list_map]
      exact hts
    exact h3
  have key3 : ∀ ω : List B', ∀ t ∈ ω.map (fun s ↦ (cs.simple s : N ≃ᵃ[R] N)),
      t ∈ P.affineSimpleReflections b γ := fun ω t ht ↦ by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    rw [← h.2]
    exact Set.mem_range_self s
  constructor
  · rintro ⟨hmem, hprod, hmin⟩
    obtain ⟨ω, rfl⟩ := key2 ts hmem
    have hw : cs.wordProd ω = w := Subtype.ext ((key1 ω).symm.trans hprod)
    refine ⟨ω, ?_, hw, rfl⟩
    obtain ⟨ω₀, hω₀, hw₀⟩ := cs.exists_isReduced w
    have h1 := hmin _ (key3 ω₀) ((key1 ω₀).trans (by rw [← hw₀]))
    rw [List.length_map, List.length_map] at h1
    have h2 := cs.length_wordProd_le ω
    have h3 : cs.length (cs.wordProd ω) = ω₀.length := by rw [hw, hw₀, hω₀.eq]
    rw [CoxeterSystem.IsReduced]
    omega
  · rintro ⟨ω, hω, rfl, rfl⟩
    refine ⟨key3 ω, key1 ω, fun ts' hts' hprod' ↦ ?_⟩
    obtain ⟨ω', rfl⟩ := key2 ts' hts'
    have hw : cs.wordProd ω' = cs.wordProd ω := Subtype.ext ((key1 ω').symm.trans hprod')
    rw [List.length_map, List.length_map, ← hω.eq, ← hw]
    exact cs.length_wordProd_le ω'

/-- **The source's order given back.** For Fiebig's Coxeter system `(Ŵ, Ŝ)` of the affine Weyl
group, `u ≤ w` in the Bruhat order if and only if some expression `w = t₁ ⋯ t_r` of least
length by elements `t_i` of `Ŝ` contains a subword with product `u`, and if and only if every
such expression does. -/
theorem bruhatLE_iff_of_isAlcoveCoxeterSystem (h : P.IsAlcoveCoxeterSystem b γ cs)
    (u w : P.flip.affineWeylGroup) :
    (cs.BruhatLE u w ↔ ∃ ts : List (N ≃ᵃ[R] N),
      IsShortestExpression (P.affineSimpleReflections b γ) ts (w : N ≃ᵃ[R] N) ∧
        ∃ us : List (N ≃ᵃ[R] N), us.Sublist ts ∧ us.prod = (u : N ≃ᵃ[R] N)) ∧
    (cs.BruhatLE u w ↔ ∀ ts : List (N ≃ᵃ[R] N),
      IsShortestExpression (P.affineSimpleReflections b γ) ts (w : N ≃ᵃ[R] N) →
        ∃ us : List (N ≃ᵃ[R] N), us.Sublist ts ∧ us.prod = (u : N ≃ᵃ[R] N)) := by
  have key : ∀ ω : List B', cs.IsReduced ω → cs.wordProd ω = w →
      (cs.BruhatLE u w ↔ ∃ us : List (N ≃ᵃ[R] N),
        us.Sublist (ω.map fun s ↦ (cs.simple s : N ≃ᵃ[R] N)) ∧ us.prod = (u : N ≃ᵃ[R] N)) := by
    rintro ω hω rfl
    rw [bruhatLE_wordProd_iff cs hω u]
    constructor
    · rintro ⟨ω', hsub, rfl⟩
      exact ⟨_, hsub.map _, prod_map_coe_simple ω'⟩
    · rintro ⟨us, hsub, hprod⟩
      obtain ⟨ω', hsub', rfl⟩ := List.sublist_map_iff.1 hsub
      exact ⟨ω', hsub', Subtype.ext ((prod_map_coe_simple ω').symm.trans hprod)⟩
  constructor
  · constructor
    · intro hle
      obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
      exact ⟨_, (isShortestExpression_iff_of_isAlcoveCoxeterSystem h _ w).2 ⟨ω, hω, hw.symm, rfl⟩,
        (key ω hω hw.symm).1 hle⟩
    · rintro ⟨ts, hts, hus⟩
      obtain ⟨ω, hω, hw, rfl⟩ := (isShortestExpression_iff_of_isAlcoveCoxeterSystem h ts w).1 hts
      exact (key ω hω hw).2 hus
  · constructor
    · intro hle ts hts
      obtain ⟨ω, hω, hw, rfl⟩ := (isShortestExpression_iff_of_isAlcoveCoxeterSystem h ts w).1 hts
      exact (key ω hω hw).1 hle
    · intro hall
      obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
      exact (key ω hω hw.symm).2 (hall _
        ((isShortestExpression_iff_of_isAlcoveCoxeterSystem h _ w).2 ⟨ω, hω, hw.symm, rfl⟩))

end Alcove

section Boundary

/-- The boundary points of a standard graph lie around one vertex, the point at infinity of the
strip: a power of `next` carries any boundary dart to any other.
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.exists_pow_next_eq_of_mem_boundary (G : P.StandardGraph) {d d' : G.Dart}
    (hd : d ∈ G.bottom ++ G.top) (hd' : d' ∈ G.bottom ++ G.top) :
    ∃ n : ℕ, (G.next ^ n) d = d' := by
  have hpow : ∀ n : ℕ, (G.bottom ++ G.top.reverse).map (G.next ^ n) =
      (G.bottom ++ G.top.reverse).rotate n := fun n ↦ by
    induction n with
    | zero => simp only [pow_zero, Equiv.Perm.coe_one, List.map_id_fun, id_eq, List.rotate_zero]
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.coe_mul, ← List.map_map, G.next_boundary, List.map_rotate, ih,
        List.rotate_rotate]
  have hmem : ∀ x, x ∈ G.bottom ++ G.top → x ∈ G.bottom ++ G.top.reverse := fun x hx ↦ by
    simpa only [List.mem_append, List.mem_reverse] using hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem d hd)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem d' hd')
  refine ⟨j + ((G.bottom ++ G.top.reverse).length - i), ?_⟩
  have h := List.getElem_of_eq (hpow (j + ((G.bottom ++ G.top.reverse).length - i)))
    (by simpa only [List.length_map] using hi)
  rw [List.getElem_map, List.getElem_rotate] at h
  rw [h]
  congr 1
  rw [show i + (j + ((G.bottom ++ G.top.reverse).length - i)) =
    j + (G.bottom ++ G.top.reverse).length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- In a standard graph with one bottom point `a` and one top point `b`, such as a single
strand, `next` exchanges the two darts at infinity.
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.next_eq_of_bottom_top_singleton (G : P.StandardGraph) (a b : G.Dart)
    (hbot : G.bottom = [a]) (htop : G.top = [b]) : G.next a = b ∧ G.next b = a := by
  have h := G.next_boundary
  simpa only [hbot, htop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq,
    and_true] using h

/-- Around an interior vertex the colours alternate: the edge that follows `d` has another colour
`t`, edges two steps apart have the same colour, and the valence is `2 m_{st}` for the colour `s`
of `d` and this `t`, the two colours present.
Catalogue: rt-def-standard-graph. -/
theorem StandardGraph.color_alternates (G : P.StandardGraph) (d : G.Dart)
    (hd : d ∉ G.bottom ++ G.top) :
    G.color (G.next d) ≠ G.color d ∧
      (∀ n : ℕ, G.color ((G.next ^ (n + 2)) d) = G.color ((G.next ^ n) d)) ∧
      Function.minimalPeriod G.next d = 2 * M (G.color d) (G.color (G.next d)) := by
  obtain ⟨t, hne, -, hper, hcol⟩ := G.vertex d hd
  have h1 : G.color (G.next d) = t := by
    have := hcol 1
    rwa [pow_one, if_neg (by decide)] at this
  refine ⟨h1 ▸ hne.symm, fun n ↦ ?_, h1 ▸ hper⟩
  rw [hcol, hcol]
  simp only [Nat.even_add, even_two, iff_true]

end Boundary

end CoxeterMatrix.Realization
