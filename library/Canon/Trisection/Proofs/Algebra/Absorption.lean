/-
Further strands over the bundles at dotted handles do not change the bead value.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraAbsorption
import Canon.Lemmas.Kuperberg.CircleProduct
import Canon.Trisection.Proofs.Algebra.HandleValue
import Canon.Trisection.Proofs.Evaluation.ExtendedLink

/-!
# Absorption of strands over the bundles

A circle weighted with the trace form of the double puts the legs of an integral on the bundle
through it.  A piece of strand that passes over the whole bundle then gets the unit, so the bead
value is that of the link without the pieces.

## Main results

* `HandleCalculus.HandleForm.ExtraStrands.gaussValue_eq`.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

noncomputable section

namespace HandleCalculus

universe u

section General

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Products of forms at reversed products along lists that have every member once together are
multilinear in the members. -/
theorem exists_wordsForm {g : ℕ} {Y : Type*} [DecidableEq Y] (L : Fin g → List Y)
    (h : (List.ofFn L).flatten.Nodup ∧ ∀ y, y ∈ (List.ofFn L).flatten)
    (ψ : Fin g → A →ₗ[k] k) :
    ∃ N : MultilinearMap k (fun _ : Y => A) k, ∀ β,
      N β = ∏ j, ψ j ((L j).map β).reverse.prod := by
  have hc : ∀ y, (((List.ofFn fun j => (j, (L j).reverse)).map Prod.snd)).flatten.count y = 1 :=
    fun y => by
      have h1 := List.count_eq_one_of_mem h.1 (h.2 y)
      rw [List.count_flatten, List.map_ofFn] at h1
      rw [List.count_flatten, List.map_ofFn, List.map_ofFn]
      simpa [Function.comp_def] using h1
  refine ⟨Kuperberg.circleForm (k := k) (fun j x => ψ j x) (fun j => (ψ j).isLinear) _ hc
    fun _ => LinearMap.id, fun β => ?_⟩
  rw [Kuperberg.circleForm_apply, List.map_ofFn, List.prod_ofFn]
  simp [List.map_reverse]

/-- A multilinear form at sums in two of three kinds of places is the sum of its values. -/
theorem multilinear_sum_sum {Y₀ Z Z' ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype Z']
    [DecidableEq Z'] [Fintype ι]
    (N : MultilinearMap k (fun _ : (Y₀ ⊕ Z) ⊕ Z' => A) k) (β₀ : Y₀ → A) (c : Z → ι → k)
    (d : Z → ι → A) (c' : Z' → ι → k) (d' : Z' → ι → A) :
    N (Sum.elim (Sum.elim β₀ fun z => ∑ i, c z i • d z i) fun z => ∑ i, c' z i • d' z i) =
      ∑ a : Z → ι, ∑ a' : Z' → ι, ((∏ z, c z (a z)) * ∏ z, c' z (a' z)) *
        N (Sum.elim (Sum.elim β₀ fun z => d z (a z)) fun z => d' z (a' z)) := by
  classical
  have hN : ∀ (w₀ : Y₀ → A) (w : Z → A) (w' : Z' → A),
      N (Sum.elim (Sum.elim w₀ w) w') = N.currySum.currySum w₀ w w' := fun w₀ w w' => by
    rw [MultilinearMap.currySum_apply', MultilinearMap.currySum_apply']
  simp only [hN]
  rw [MultilinearMap.map_sum (N.currySum.currySum β₀)]
  simp only [MultilinearMap.map_smul_univ, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  ring

/-- A reversed product of values along a list does not see members with value one. -/
theorem prod_reverse_map_filterMap {M Y₀ X : Type*} [Monoid M] (L : List (Y₀ ⊕ X)) (β : Y₀ → M) :
    ((L.filterMap Sum.getLeft?).map β).reverse.prod =
      (L.map (Sum.elim β fun _ => 1)).reverse.prod := by
  induction L with
  | nil => rfl
  | cons y L ih => cases y <;> simp [List.filterMap_cons, ih]

/-- Reversed products over a concatenation are reversed products of those of the pieces. -/
theorem prod_reverse_map_flatMap_eq {M V X : Type*} [Monoid M] (L : List V) (d : V → List X)
    (f : X → M) :
    ((L.flatMap d).map f).reverse.prod =
      (L.map fun v => ((d v).map f).reverse.prod).reverse.prod := by
  induction L with
  | nil => rfl
  | cons v L ih => simp [List.map_append, List.reverse_append, ih]

end General

namespace HandleForm.ExtraStrands

variable {p q g : ℕ} {F : HandleForm p q g} (E : F.ExtraStrands)

/-- Without the pieces the curves meet everything once if they do with them. -/
theorem meets_once
    (hE : (List.ofFn E.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn E.meets).flatten) :
    (List.ofFn F.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn F.meets).flatten := by
  have e : (List.ofFn F.meets).flatten =
      (List.ofFn E.meets).flatten.filterMap Sum.getLeft? := by
    rw [List.filterMap_flatten, List.map_ofFn]
    exact congrArg (fun L => (List.ofFn L).flatten) (funext fun j => (E.filterMap_meets j).symm)
  rw [e]
  refine ⟨hE.1.filterMap fun a a' b h h' => ?_, fun x => List.mem_filterMap.2 ⟨.inl x, hE.2 _, rfl⟩⟩
  rcases a with a | a <;> rcases a' with a' | a' <;> simp_all

/-- The meeting or the dotted handle at a passage. -/
def placeOf : E.Crossing × Bool →
    (((((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕ (Σ i, Fin (E.num i))) ⊕
      Fin q)
  | (.inl c, o) => Sum.map Sum.inl id (F.passageOf (c, o))
  | (.inr ⟨i, t, _⟩, false) => .inl (.inl (.inr ⟨i, t⟩))
  | (.inr ⟨i, _, x⟩, true) => .inl (.inr ⟨i, x⟩)

/-- A passage is on the strand of exactly one meeting or on one circle. -/
theorem mem_places (x : E.Crossing × Bool)
    (z : ((((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕
      (Σ i, Fin (E.num i))) ⊕ Fin q) :
    x ∈ Sum.elim E.linkMeet E.circle z ↔ E.placeOf x = z := by
  have lift : ∀ (c : F.Crossing) (o : Bool) w, (c, o) ∈ Sum.elim F.linkMeet F.circle w →
      E.placeOf (.inl c, o) = Sum.map Sum.inl id w := fun c o w h =>
    congrArg (Sum.map Sum.inl id) ((F.mem_passages (c, o) w).1 h)
  refine ⟨fun h => ?_, ?_⟩
  · rcases z with ((a | ⟨i, t⟩) | ⟨i, x'⟩) | i
    · simp only [Sum.elim_inl, linkMeet, List.mem_map] at h
      obtain ⟨⟨c, o⟩, hc, rfl⟩ := h
      exact lift c o (.inl (.inl a)) hc
    · simp only [Sum.elim_inl, linkMeet] at h
      split_ifs at h <;>
        simp only [List.mem_append, List.mem_reverse, List.mem_ofFn, List.mem_map] at h
      · rcases h with ⟨x', rfl⟩ | ⟨⟨c, o⟩, hc, rfl⟩
        · rfl
        · exact lift c o (.inl (.inr ⟨i, t⟩)) hc
      · rcases h with ⟨⟨c, o⟩, hc, rfl⟩ | ⟨x', rfl⟩
        · exact lift c o (.inl (.inr ⟨i, t⟩)) hc
        · rfl
    · simp only [Sum.elim_inl, linkMeet, (signOrder_mem_nodup _ _).1, List.mem_ofFn] at h
      obtain ⟨t, rfl⟩ := h
      rfl
    · simp only [Sum.elim_inr, circle, List.mem_map] at h
      obtain ⟨⟨c, o⟩, hc, rfl⟩ := h
      exact lift c o (.inr i) hc
  · rintro rfl
    obtain ⟨c, o⟩ := x
    rcases c with c | ⟨i, t, x'⟩
    · have h := (F.mem_passages (c, o) _).2 rfl
      change ((Sum.inl c : E.Crossing), o) ∈
        Sum.elim E.linkMeet E.circle (Sum.map Sum.inl id (F.passageOf (c, o)))
      generalize F.passageOf (c, o) = w at h
      have hm : ((Sum.inl c : E.Crossing), o) ∈
          (Sum.elim F.linkMeet F.circle w).map (Prod.map Sum.inl id) :=
        List.mem_map.2 ⟨(c, o), h, rfl⟩
      rcases w with (a | ⟨i, t⟩) | i
      · exact hm
      · change ((Sum.inl c : E.Crossing), o) ∈ E.linkMeet (.inl (.inr ⟨i, t⟩))
        simp only [linkMeet]
        split_ifs
        · exact List.mem_append.2 (.inr hm)
        · exact List.mem_append.2 (.inl hm)
      · exact hm
    · cases o
      · simp only [placeOf, Sum.elim_inl, linkMeet]
        split_ifs <;> simp
      · simp [placeOf, linkMeet, (signOrder_mem_nodup _ _).1]

/-- The passages of a meeting or of a circle are different. -/
private theorem nodup_places
    (z : ((((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕
      (Σ i, Fin (E.num i))) ⊕ Fin q) :
    (Sum.elim E.linkMeet E.circle z).Nodup := by
  have hmap : ∀ w, ((Sum.elim F.linkMeet F.circle w).map
      (Prod.map Sum.inl id : F.Crossing × Bool → E.Crossing × Bool)).Nodup := fun w =>
    (F.nodup_passages w).map (Sum.inl_injective.prodMap Function.injective_id)
  rcases z with ((a | ⟨i, t⟩) | ⟨i, x'⟩) | i
  · exact hmap (.inl (.inl a))
  · simp only [Sum.elim_inl, linkMeet]
    split_ifs
    · refine List.nodup_append.2
        ⟨List.nodup_ofFn.2 fun a b h => by simpa using h, hmap (.inl (.inr ⟨i, t⟩)), ?_⟩
      intro a ha b hb e
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
      exact Sum.inr_ne_inl (congrArg Prod.fst e)
    · refine List.nodup_append.2 ⟨hmap (.inl (.inr ⟨i, t⟩)),
        List.nodup_reverse.2 (List.nodup_ofFn.2 fun a b h => by simpa using h), ?_⟩
      intro a ha b hb e
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hb)
      exact Sum.inl_ne_inr (congrArg Prod.fst e)
  · exact (signOrder_mem_nodup _ _).2 (List.nodup_ofFn.2 fun a b h => by simpa using h)
  · exact hmap (.inr i)

/-- Every passage lies once on a strand or a circle. -/
theorem passages_once
    (hE : (List.ofFn E.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn E.meets).flatten) :
    (List.ofFn E.strand ++ List.ofFn E.circle).flatten.Nodup ∧
      ∀ x, x ∈ (List.ofFn E.strand ++ List.ofFn E.circle).flatten := by
  let all := (List.ofFn E.meets).flatten.map
    (Sum.inl : _ → _ ⊕ Fin q) ++ (List.finRange q).map Sum.inr
  have hall : all.Nodup := List.nodup_append.2 ⟨hE.1.map Sum.inl_injective,
    (List.nodup_finRange q).map Sum.inr_injective, by simp⟩
  have hmem : ∀ z, z ∈ all := by
    rintro (y | i)
    · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨y, hE.2 y, rfl⟩))
    · simp [all]
  have e : (List.ofFn E.strand ++ List.ofFn E.circle).flatten =
      all.flatMap (Sum.elim E.linkMeet E.circle) := by
    rw [List.flatten_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [List.flatMap, List.map_flatten, List.flatten_flatten, List.map_map, List.map_ofFn]
      rfl
    · rw [List.ofFn_eq_map]
      rfl
  rw [e]
  exact ⟨List.nodup_flatMap.2 ⟨fun z _ => E.nodup_places z, hall.imp fun {z z'} hz x hx hx' =>
      hz (((E.mem_places x z).1 hx).symm.trans ((E.mem_places x z').1 hx'))⟩,
    fun x => List.mem_flatMap.2 ⟨_, hmem _, (E.mem_places x _).2 rfl⟩⟩

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open Module (finBasis finrank)

/-- The pair of legs at a crossing. -/
private def legs (c : E.Crossing) (i : Fin (finrank k H)) :
    Hopf.DrinfeldDouble k H × Hopf.DrinfeldDouble k H :=
  let h := Hopf.DrinfeldDouble.inr k H (finBasis k H i)
  let f := Hopf.DrinfeldDouble.inl k H
    ((Hopf.Dual.linearEquiv k H).symm ((finBasis k H).coord i))
  match c with
  | .inl c => F.legs c i
  | .inr ⟨a, t, _⟩ => if F.signW ⟨a, t⟩ = 1 then (antipode k h, antipode k f) else (h, f)

/-- The beads at the crossings. -/
private def bead (f : E.Crossing → Fin (finrank k H)) (x : E.Crossing × Bool) :
    Hopf.DrinfeldDouble k H :=
  if x.2 then (if E.positive x.1 then (E.legs x.1 (f x.1)).1
    else antipode k (E.legs x.1 (f x.1)).1)
  else (E.legs x.1 (f x.1)).2

/-- The element on a strand through a dotted handle, linear in the form there: the reversed product
of its two beads, of which the one with the form comes first along the strand if `α` does. -/
private def bundleMap (f : F.Crossing → Fin (finrank k H)) (w : Σ i, Fin (F.r i)) :
    Hopf.Dual k H →ₗ[k] Hopf.DrinfeldDouble k H :=
  (if F.alphaBefore w then LinearMap.mulLeft k (F.linkBead f (.inr (w, true), true))
    else LinearMap.mulRight k (F.linkBead f (.inr (w, true), true))) ∘ₗ
    if F.signW w = 1 then antipode k ∘ₗ Hopf.DrinfeldDouble.inl k H
    else Hopf.DrinfeldDouble.inl k H

/-- The element on a piece, linear in the element of `H` there. -/
private def pieceMap (x : Σ i, Fin (E.num i)) : H →ₗ[k] Hopf.DrinfeldDouble k H :=
  if E.sign x = 1 then antipode k ∘ₗ Hopf.DrinfeldDouble.inr k H
  else Hopf.DrinfeldDouble.inr k H

/-- The elements at the meetings from forms at the strands and elements at the pieces. -/
private def block (f : F.Crossing → Fin (finrank k H)) (u : (Σ i, Fin (F.r i)) → Hopf.Dual k H)
    (v : (Σ i, Fin (E.num i)) → H) :
    (((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕ (Σ i, Fin (E.num i)) →
      Hopf.DrinfeldDouble k H :=
  Sum.elim (Sum.elim (fun a => ((F.linkMeet (.inl a)).map (F.linkBead f)).reverse.prod)
    fun w => bundleMap f w (u w)) fun x => E.pieceMap x (v x)

/-- The sign decides where `α` lies. -/
private theorem alphaBefore_eq (hα : ∀ i, F.alphaFirst i = true) (w : Σ i, Fin (F.r i)) :
    F.alphaBefore w = decide (F.signW w = 1) := by
  simp [alphaBefore, hα]

/-- The word of a meeting of the link. -/
private theorem meet_word_self (f : F.Crossing → Fin (finrank k H))
    (v : (Σ i, Fin (E.num i)) → H)
    (y : ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) :
    ((F.linkMeet y).map (F.linkBead f)).reverse.prod =
      E.block f (fun w => (Hopf.Dual.linearEquiv k H).symm
        ((finBasis k H).coord (f (.inr (w, false))))) v (.inl y) := by
  rcases y with a | w
  · rfl
  · rcases Int.units_eq_one_or (F.signW w) with h | h <;> by_cases hw : F.alphaBefore w = true <;>
      simp [block, bundleMap, HandleForm.linkMeet, hw, h, linkBead, HandleForm.legs,
        HandleForm.positive, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The word of a meeting with the pieces. -/
private theorem meet_word (hα : ∀ i, F.alphaFirst i = true) (hS : Hopf.IsInvolutory k H)
    (f : F.Crossing → Fin (finrank k H))
    (fx : (Σ i, Fin (F.r i) × Fin (E.num i)) → Fin (finrank k H))
    (y : (((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕
      (Σ i, Fin (E.num i))) :
    ((E.linkMeet y).map (E.bead (Sum.elim f fx))).reverse.prod =
      E.block f (fun w => ((List.ofFn fun x : Fin (E.num w.1) => (Hopf.Dual.linearEquiv k H).symm
          ((finBasis k H).coord (fx ⟨w.1, w.2, x⟩))).prod : Hopf.Dual k H) *
          (Hopf.Dual.linearEquiv k H).symm ((finBasis k H).coord (f (.inr (w, false)))))
        (fun x => (List.ofFn fun t =>
          antipode k (finBasis k H (fx ⟨x.1, t, x.2⟩))).prod) y := by
  have hSS : ∀ x : Hopf.DrinfeldDouble k H, antipode k (antipode k x) = x :=
    Hopf.DrinfeldDouble.isInvolutory k H hS
  have hr : ∀ h : H, Hopf.DrinfeldDouble.inr k H (antipode k h) =
      antipode k (Hopf.DrinfeldDouble.inr k H h) :=
    fun h => (Hopf.DrinfeldDouble.antipode_inr k H h).symm
  have hl : ∀ a b : Hopf.Dual k H, Hopf.DrinfeldDouble.inl k H (a * b) =
      Hopf.DrinfeldDouble.inl k H a * Hopf.DrinfeldDouble.inl k H b :=
    fun a b => (Hopf.DrinfeldDouble.inl_mul_inl k H a b).symm
  rcases y with (a | ⟨i, t⟩) | ⟨i, x⟩
  · simp only [linkMeet, block, Sum.elim_inl, List.map_map]
    rfl
  · rcases Int.units_eq_one_or (F.signW ⟨i, t⟩) with h | h
    all_goals
      simp [linkMeet, block, bundleMap, HandleForm.linkMeet, alphaBefore_eq hα, h, bead, legs,
        linkBead, HandleForm.legs, positive, HandleForm.positive, List.map_ofFn,
        Function.comp_def, hl, HandleForm.inl_prod, antipode_mul_antidistrib, antipode_prod,
        List.map_reverse, show (-1 : ℤˣ) ≠ 1 by decide, mul_assoc]
  · rcases Int.units_eq_one_or (E.sign ⟨i, x⟩) with h | h
    all_goals
      simp only [linkMeet, block, pieceMap, h, signOrder, show (-1 : ℤˣ) ≠ 1 by decide, if_true,
        if_false, Sum.elim_inr, LinearMap.comp_apply, HandleForm.inr_prod, antipode_prod,
        List.map_ofFn, List.map_reverse, List.reverse_reverse, Function.comp_def, hr, hSS]
    · refine congrArg (fun l : List _ => l.reverse.prod) (congrArg List.ofFn (funext fun t => ?_))
      rcases Int.units_eq_one_or (F.signW ⟨i, t⟩) with h' | h' <;>
        simp [bead, legs, positive, h, h', show (-1 : ℤˣ) ≠ 1 by decide,
          show (1 : ℤˣ) ≠ -1 by decide, hSS]
    · refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
      rcases Int.units_eq_one_or (F.signW ⟨i, t⟩) with h' | h' <;>
        simp [bead, legs, positive, h, h', show (-1 : ℤˣ) ≠ 1 by decide]

/-- The indices at the crossings of the link, those at the `α`-side passages of the circles
apart. -/
private def splitFamily {ι : Type*} :
    (((Σ i, Fin (F.n i) × Fin (F.m i)) ⊕ (Σ i, Fin (F.r i))) → ι) × ((Σ i, Fin (F.r i)) → ι) ≃
      (F.Crossing → ι) where
  toFun w := Sum.elim (fun c => w.1 (.inl c)) fun c => bif c.2 then w.1 (.inr c.1) else w.2 c.1
  invFun f := (Sum.elim (fun c => f (.inl c)) fun w => f (.inr (w, true)),
    fun w => f (.inr (w, false)))
  left_inv w := by
    refine Prod.ext (funext fun c => ?_) rfl
    cases c <;> rfl
  right_inv f := by
    funext c
    rcases c with c | ⟨w, b⟩
    · rfl
    · cases b <;> rfl

/-- The elements at the meetings see only the indices off the `α`-side passages of the circles. -/
private theorem block_split
    (r : ((Σ i, Fin (F.n i) × Fin (F.m i)) ⊕ (Σ i, Fin (F.r i))) → Fin (finrank k H))
    (s s' : (Σ i, Fin (F.r i)) → Fin (finrank k H)) :
    E.block (k := k) (H := H) (splitFamily (r, s)) = E.block (splitFamily (r, s')) := by
  funext u v y
  rcases y with (a | w) | x
  · simp only [block, Sum.elim_inl]
    refine congrArg (fun l : List _ => l.reverse.prod) (List.map_congr_left fun c hc => ?_)
    obtain ⟨c, o⟩ := c
    rcases c with c | ⟨w, b⟩
    · rfl
    · exfalso
      have h := (F.mem_passages (.inr (w, b), o) (.inl (.inl a))).1 hc
      revert h
      cases b <;> cases o <;> simp [passageOf]
  · have h : F.linkBead (k := k) (H := H) (splitFamily (r, s)) (.inr (w, true), true) =
        F.linkBead (splitFamily (r, s')) (.inr (w, true), true) := rfl
    simp only [block, bundleMap, Sum.elim_inl, Sum.elim_inr, h]
  · simp only [block, Sum.elim_inr]

variable [CharZero k] [IsAlgClosed k] [IsSemisimpleRing H]

/-- The indices at the pieces and beside them summed: the pieces get the unit. -/
private theorem sum_absorb {e : H} (hl : Hopf.IsLeftIntegral k e)
    (hε : counit (R := k) e = 1)
    (r : ((Σ i, Fin (F.n i) × Fin (F.m i)) ⊕ (Σ i, Fin (F.r i))) → Fin (finrank k H))
    (a : (Σ i, Fin (F.r i)) → Fin (finrank k H))
    (a' : (Σ i, Fin (E.num i)) → Fin (finrank k H)) :
    ∑ s : (Σ i, Fin (F.r i)) → Fin (finrank k H),
      ∑ fx : (Σ i, Fin (F.r i) × Fin (E.num i)) → Fin (finrank k H),
        (∏ i, F.circleWeight (splitFamily (r, s)) i) *
          ((∏ w : (Σ i, Fin (F.r i)), (((List.ofFn fun x : Fin (E.num w.1) =>
              (Hopf.Dual.linearEquiv k H).symm
                ((finBasis k H).coord (fx ⟨w.1, w.2, x⟩))).prod : Hopf.Dual k H) *
              (Hopf.Dual.linearEquiv k H).symm ((finBasis k H).coord (s w)))
                (finBasis k H (a w))) *
            ∏ x, (finBasis k H).coord (a' x)
              (List.ofFn fun t => antipode k (finBasis k H (fx ⟨x.1, t, x.2⟩))).prod) =
    ∑ s : (Σ i, Fin (F.r i)) → Fin (finrank k H),
      (∏ i, F.circleWeight (splitFamily (r, s)) i) *
        ((∏ w : (Σ i, Fin (F.r i)), ((Hopf.Dual.linearEquiv k H).symm
            ((finBasis k H).coord (s w))) (finBasis k H (a w))) *
          ∏ x, (finBasis k H).coord (a' x) 1) := by
  classical
  let μ := LinearMap.trace k H ∘ₗ LinearMap.mul k H
  let b := finBasis k H
  let C : Fin q → k := fun i => (finrank k H : k) *
    ((List.ofFn fun t => (Hopf.Dual.linearEquiv k H).symm (b.coord (r (.inr ⟨i, t⟩)))).prod :
      Hopf.Dual k H) e
  have hC : ∀ (s : (Σ i, Fin (F.r i)) → Fin (finrank k H)) i,
      F.circleWeight (splitFamily (r, s)) i =
        C i * μ (List.ofFn fun t => b (s ⟨i, t⟩)).reverse.prod := fun s i =>
    mulTrace_double_inl_mul_inr hl hε _ _
  simp only [hC, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  rw [← Fintype.sum_prod_type']
  let E₁ : (∀ i, (Fin (F.r i) → Fin (finrank k H)) ×
      (Fin (F.r i) × Fin (E.num i) → Fin (finrank k H))) ≃
      ((Σ i, Fin (F.r i)) → Fin (finrank k H)) ×
        ((Σ i, Fin (F.r i) × Fin (E.num i)) → Fin (finrank k H)) :=
    { toFun := fun w => (fun c => (w c.1).1 c.2, fun c => (w c.1).2 c.2)
      invFun := fun f i => (fun t => f.1 ⟨i, t⟩, fun c => f.2 ⟨i, c⟩)
      left_inv := fun w => rfl
      right_inv := fun f => rfl }
  rw [← E₁.sum_comp, ← (Equiv.piCurry fun (i : Fin q) (_ : Fin (F.r i)) =>
    Fin (finrank k H)).symm.sum_comp]
  refine (Fintype.prod_sum fun (i : Fin q) (w : (Fin (F.r i) → Fin (finrank k H)) ×
      (Fin (F.r i) × Fin (E.num i) → Fin (finrank k H))) =>
    C i * μ (List.ofFn fun t => b (w.1 t)).reverse.prod *
      ((∏ t, (((List.ofFn fun x => (Hopf.Dual.linearEquiv k H).symm
          (b.coord (w.2 (t, x)))).prod : Hopf.Dual k H) *
            (Hopf.Dual.linearEquiv k H).symm (b.coord (w.1 t))) (b (a ⟨i, t⟩))) *
        ∏ x, b.coord (a' ⟨i, x⟩)
          (List.ofFn fun t => antipode k (b (w.2 (t, x)))).prod)).symm.trans ?_
  refine Eq.trans ?_ (Fintype.prod_sum fun (i : Fin q) (s : Fin (F.r i) → Fin (finrank k H)) =>
    C i * μ (List.ofFn fun t => b (s t)).reverse.prod *
      ((∏ t, ((Hopf.Dual.linearEquiv k H).symm (b.coord (s t))) (b (a ⟨i, t⟩))) *
        ∏ x, b.coord (a' ⟨i, x⟩) 1))
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  refine congrArg (C i * ·) ?_
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun f _ =>
    congrArg (_ * ·) (mul_comm _ _)) (Eq.trans
      (sum_bundle_absorb b (isIntegralOn_mulTrace k H).1 (fun t => b (a ⟨i, t⟩))
        fun x => b.coord (a' ⟨i, x⟩)) ?_)
  exact Finset.sum_congr rfl fun s _ => congrArg (_ * ·) (mul_comm _ _)

/-- **Pieces over the bundles are absorbed by the circles.** -/
theorem gaussValue_eq (hα : ∀ i, F.alphaFirst i = true)
    (hE : (List.ofFn E.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn E.meets).flatten)
    {J : Type*} [Fintype J] (ρ : J → Hopf.DrinfeldDouble k H × Hopf.DrinfeldDouble k H)
    (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = Hopf.DrinfeldDouble.rMatrix k H)
    (ψ : Fin g → Hopf.DrinfeldDouble k H →ₗ[k] k) :
    gaussValue ρ E.positive (Sum.elim E.strand E.circle)
        (Sum.elim ψ fun _ => LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
          LinearMap.mul k (Hopf.DrinfeldDouble k H)) =
      gaussValue ρ F.positive (Sum.elim F.strand F.circle)
        (Sum.elim ψ fun _ => LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
          LinearMap.mul k (Hopf.DrinfeldDouble k H)) := by
  classical
  obtain ⟨e, ⟨hl, -, hε⟩, -⟩ := existsUnique_integral k H
  have hSH := Hopf.isInvolutory_of_isSemisimpleRing k H
  obtain ⟨N, hN⟩ := exists_wordsForm E.meets hE ψ
  let b := finBasis k H
  have hlegs : ∀ c : E.Crossing, ∑ i, (E.legs (k := k) (H := H) c i).1 ⊗ₜ[k] (E.legs c i).2 =
      ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 := fun c => by
    rw [hρ]
    rcases c with c | ⟨i, t, x⟩
    · exact F.sum_legs c
    · exact F.sum_legs (.inr (⟨i, t⟩, false))
  rw [gaussValue_eq_sum_legs ρ _ _ _ _ (E.passages_once hE) E.legs hlegs,
    gaussValue_eq_sum_legs ρ _ _ _ _ (F.passages_once (E.meets_once hE)) F.legs
      fun c => (F.sum_legs c).trans hρ.symm]
  let qE := fun (f : F.Crossing → Fin (finrank k H))
      (fx : (Σ i, Fin (F.r i) × Fin (E.num i)) → Fin (finrank k H)) (w : Σ i, Fin (F.r i)) =>
    ((List.ofFn fun x : Fin (E.num w.1) => (Hopf.Dual.linearEquiv k H).symm
      (b.coord (fx ⟨w.1, w.2, x⟩))).prod : Hopf.Dual k H) *
      (Hopf.Dual.linearEquiv k H).symm (b.coord (f (.inr (w, false))))
  let vE := fun (fx : (Σ i, Fin (F.r i) × Fin (E.num i)) → Fin (finrank k H))
      (x : Σ i, Fin (E.num i)) => (List.ofFn fun t => antipode k (b (fx ⟨x.1, t, x.2⟩))).prod
  have hexp : ∀ f u v, N (E.block f u v) = ∑ a : (Σ i, Fin (F.r i)) → Fin (finrank k H),
      ∑ a' : (Σ i, Fin (E.num i)) → Fin (finrank k H),
      ((∏ w, u w (b (a w))) * ∏ x, b.coord (a' x) (v x)) *
        N (E.block f (fun w => (Hopf.Dual.linearEquiv k H).symm (b.coord (a w)))
          fun x => b (a' x)) := by
    intro f u v
    refine Eq.trans (congrArg N (funext fun y => ?_)) (multilinear_sum_sum N
      (fun a => ((F.linkMeet (.inl a)).map (F.linkBead f)).reverse.prod)
      (fun w i => u w (b i))
      (fun w i => bundleMap f w ((Hopf.Dual.linearEquiv k H).symm (b.coord i)))
      (fun x i => b.coord i (v x)) fun x i => E.pieceMap x (b i))
    rcases y with (a | w) | x
    · rfl
    · simp only [block, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum]
      refine congrArg _ ((Hopf.Dual.linearEquiv k H).injective ?_)
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      exact (b.sum_dual_apply_smul_coord (Hopf.Dual.linearEquiv k H (u w))).symm
    · simp only [block, Sum.elim_inr, ← map_smul, ← map_sum, Module.Basis.coord_apply, b.sum_repr]
  have hEterm : ∀ f fx, (∏ i, (Sum.elim ψ (fun _ => LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
        LinearMap.mul k (Hopf.DrinfeldDouble k H)) i)
        ((Sum.elim E.strand E.circle i).map (E.bead (Sum.elim f fx))).reverse.prod) =
      (∏ i, F.circleWeight f i) * N (E.block f (qE f fx) (vE fx)) := by
    intro f fx
    rw [Fintype.prod_sum_type, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · rw [F.circleWeight_eq hSH f i]
      simp only [Sum.elim_inr, circle, List.map_map]
      rfl
    · rw [hN]
      refine Finset.prod_congr rfl fun j _ => congrArg (ψ j) ?_
      simp only [Sum.elim_inl, strand]
      rw [prod_reverse_map_flatMap_eq]
      exact congrArg (fun l : List _ => l.reverse.prod)
        (List.map_congr_left fun y _ => E.meet_word hα hSH f fx y)
  have hFterm : ∀ f, (∏ i, (Sum.elim ψ (fun _ => LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
        LinearMap.mul k (Hopf.DrinfeldDouble k H)) i)
        ((Sum.elim F.strand F.circle i).map (F.linkBead f)).reverse.prod) =
      (∏ i, F.circleWeight f i) * N (E.block f
        (fun w => (Hopf.Dual.linearEquiv k H).symm (b.coord (f (.inr (w, false)))))
        fun _ => 1) := by
    intro f
    rw [Fintype.prod_sum_type, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · rw [F.circleWeight_eq hSH f i]
      rfl
    · rw [hN]
      refine Finset.prod_congr rfl fun j _ => congrArg (ψ j) ?_
      simp only [Sum.elim_inl, HandleForm.strand]
      rw [prod_reverse_map_flatMap_eq, List.map_congr_left fun y _ =>
          E.meet_word_self f (fun _ => 1) y,
        ← E.filterMap_meets j, prod_reverse_map_filterMap]
      refine congrArg (fun l : List _ => l.reverse.prod) (List.map_congr_left fun y _ => ?_)
      rcases y with y | x
      · rfl
      · simp only [block, Sum.elim_inr, pieceMap]
        split_ifs <;> simp [Hopf.DrinfeldDouble.inr_one]
  refine Eq.trans (Finset.sum_nbij'
    (t := (Finset.univ : Finset ((F.Crossing → Fin (finrank k H)) ×
      ((Σ i, Fin (F.r i) × Fin (E.num i)) → Fin (finrank k H)))))
    (g := fun w => (∏ i, F.circleWeight w.1 i) * N (E.block w.1 (qE w.1 w.2) (vE w.2)))
    (fun f => (fun c => f (.inl c), fun c => f (.inr c))) (fun w => Sum.elim w.1 w.2)
    (fun _ _ => @Finset.mem_univ _ (_) _) (fun _ _ => @Finset.mem_univ _ (_) _)
    (fun f _ => funext fun c => by cases c <;> rfl) (fun w _ => rfl) fun f _ => ?_) ?_
  · have hf : f = Sum.elim (fun c => f (.inl c)) fun c => f (.inr c) :=
      funext fun c => by cases c <;> rfl
    conv_lhs => rw [hf]
    exact hEterm _ _
  rw [Fintype.sum_prod_type, ← (splitFamily (F := F)).sum_comp, ← (splitFamily (F := F)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ => hFterm (splitFamily (r, s))).symm
  obtain ⟨s₀⟩ : Nonempty ((Σ i, Fin (F.r i)) → Fin (finrank k H)) :=
    ⟨fun _ => ⟨0, Module.finrank_pos_iff_exists_ne_zero.2 ⟨e, fun he => by simp [he] at hε⟩⟩⟩
  have hb : ∀ s, E.block (k := k) (H := H) (splitFamily (r, s)) =
      E.block (splitFamily (r, s₀)) := fun s => E.block_split r s s₀
  have hexp₀ := hexp (splitFamily (r, s₀))
  generalize E.block (k := k) (H := H) (splitFamily (r, s₀)) = B at hb hexp₀
  simp only [hb]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun fx _ =>
    congrArg (_ * ·) (hexp₀ _ _)) (Eq.trans ?_ (Finset.sum_congr rfl fun s _ =>
      congrArg (_ * ·) (hexp₀ _ _)).symm)
  simp only [Finset.mul_sum]
  simp only [← mul_assoc]
  conv_lhs => enter [2, s]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, s]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, a]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  simp only [mul_assoc]
  refine Eq.trans (E.sum_absorb hl hε r a a') ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

end HandleForm.ExtraStrands

end HandleCalculus

end
