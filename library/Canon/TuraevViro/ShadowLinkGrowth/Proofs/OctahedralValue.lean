/-
The state sum of the octahedral triangulation as a sum over the colours of the link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.StateSum
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic

/-!
# The value of the octahedral state sum

Once the weight of a block is a combination of products of eigenfunctions, one colour for each
strand, the colours of the edges at a pair of corners can be summed out: by orthogonality the
strands through a pair keep their colours, so that a colour is left for each component of the
link, and what is left at a vertex is the square of its tetrahedral coefficient.

## Main results

* `TuraevViro.ShadowLink.tetraSquare_eq_zero`
* `TuraevViro.ShadowLink.octahedralSum_eq_of_expansion`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- A triple of colours is admissible. -/
def IsAdmTriple (a : Fin 3 → Colour r) : Prop :=
  IsAdmissibleTriple r (a 0).1 (a 1).1 (a 2).1

/-- The square of the tetrahedral coefficient vanishes unless the strands at every corner have
admissible colours. -/
theorem tetraSquare_eq_zero {z : Fin 6 → Colour r} {i : Fin 4}
    (h : ¬IsAdmTriple (cornerStrandColours z i)) : tetraSquare q z = 0 := by
  have h0 : ∀ {a b c : ℕ}, ¬IsAdmissibleTriple r a b c → triangleInv r q a b c = 0 :=
    fun h => if_neg h
  have h0' : ∀ {a b c : ℕ}, ¬IsAdmissibleTriple r a b c → triangleInv r q b a c = 0 :=
    fun h => if_neg fun h' => h (isAdmissibleTriple_swap h')
  unfold tetraSquare
  fin_cases i
  · simp [h0 (a := (z 0).1) (b := (z 1).1) (c := (z 2).1) h]
  · simp [h0 (a := (z 0).1) (b := (z 5).1) (c := (z 4).1) h]
  · simp [h0' (a := (z 1).1) (b := (z 5).1) (c := (z 3).1) h]
  · simp [h0' (a := (z 2).1) (b := (z 4).1) (c := (z 3).1) h]

/-- Each strand passes two corners. -/
theorem sum_map_cornerStrandColours (z : Fin 6 → Colour r) :
    ∑ i : Fin 4, (univ : Finset (Fin 3)).val.map (cornerStrandColours z i) =
      (univ : Finset (Fin 6)).val.map z + (univ : Finset (Fin 6)).val.map z := by
  have key : ∑ i : Fin 4, (univ : Finset (Fin 3)).val.map
        (fun n => FundamentalShadowLink.strandBetween i (i.succAbove n)) =
      (univ : Finset (Fin 6)).val + (univ : Finset (Fin 6)).val := by decide
  have h := congrArg (Multiset.map z) key
  rw [Multiset.map_add, ← Multiset.coe_mapAddMonoidHom, map_sum] at h
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map] at h
  exact h

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The gluing at an end on the three other corners, numbered in increasing order. -/
def endPerm (e : Fin g × Fin 4) : Equiv.Perm (Fin 3) :=
  (finSuccAboveEquiv e.2).trans
    (((D.gluing e).subtypeEquiv fun k => by
      rw [← D.gluing_apply e, (D.gluing e).injective.ne_iff]).trans
      (finSuccAboveEquiv (D.partner e).2).symm)

theorem succAbove_endPerm (e : Fin g × Fin 4) (n : Fin 3) :
    (D.partner e).2.succAbove (endPerm D e n) = D.gluing e (e.2.succAbove n) := by
  have h : finSuccAboveEquiv (D.partner e).2 (endPerm D e n) =
      ⟨D.gluing e (e.2.succAbove n), by
        rw [← D.gluing_apply e]
        exact (D.gluing e).injective.ne (Fin.succAbove_ne _ _)⟩ := by
    simp [endPerm, Equiv.subtypeEquiv]
    rfl
  exact congrArg Subtype.val h

theorem endPerm_partner (e : Fin g × Fin 4) : endPerm D (D.partner e) = (endPerm D e).symm := by
  refine Equiv.ext fun n => (Equiv.eq_symm_apply _).2 (Fin.succAbove_right_injective
    (p := (D.partner e).2) ?_)
  rw [succAbove_endPerm]
  have h := succAbove_endPerm D (D.partner e) n
  rw [D.partner_partner, D.gluing_partner] at h
  rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The representatives of the pairs of ends. -/
def pairEnds : Finset (Fin g × Fin 4) :=
  univ.filter fun e => toLex e < toLex (D.partner e)

theorem partner_mem_pairEnds {e : Fin g × Fin 4} :
    D.partner e ∈ pairEnds D ↔ e ∉ pairEnds D := by
  have hne : toLex (D.partner e) ≠ toLex e := fun h => D.partner_ne e (toLex.injective h)
  simp only [pairEnds, mem_filter, mem_univ, true_and, D.partner_partner, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩

/-- A product over the ends, taken by pairs. -/
theorem prod_pairEnds {M : Type*} [CommMonoid M] (f : Fin g × Fin 4 → M) :
    ∏ e ∈ pairEnds D, f e * f (D.partner e) = ∏ e, f e := by
  rw [prod_mul_distrib, ← prod_mul_prod_compl (pairEnds D) f]
  refine congrArg _ (prod_nbij' D.partner D.partner (fun e he => ?_) (fun e he => ?_)
    (fun e _ => D.partner_partner e) (fun e _ => D.partner_partner e) fun e _ => ?_)
  · rw [mem_compl, ← partner_mem_pairEnds, D.partner_partner]; exact he
  · rw [partner_mem_pairEnds, ← mem_compl]; exact he
  · rfl

/-- A sum over the ends, taken by pairs. -/
theorem sum_pairEnds {M : Type*} [AddCommMonoid M] (f : Fin g × Fin 4 → M) :
    ∑ e ∈ pairEnds D, (f e + f (D.partner e)) = ∑ e, f e :=
  prod_pairEnds (M := Multiplicative M) D f

theorem card_pairEnds : (pairEnds D).card = 2 * g := by
  have h := sum_pairEnds D fun _ => 1
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- The colours of all the edges, from those at the representatives of the pairs. -/
def ofPairs (f : ↥(pairEnds D) → Fin 3 → Colour r) (e : Fin g × Fin 4) : Fin 3 → Colour r :=
  if h : e ∈ pairEnds D then f ⟨e, h⟩
  else f ⟨D.partner e, partner_mem_pairEnds D |>.2 h⟩ ∘ endPerm D e

theorem ofPairs_partner (f : ↥(pairEnds D) → Fin 3 → Colour r) (e : Fin g × Fin 4) :
    ofPairs D f (D.partner e) ∘ endPerm D e = ofPairs D f e := by
  have hpp : ∀ {d : Fin g × Fin 4} (h : d ∈ pairEnds D) (h' : D.partner (D.partner d) ∈ pairEnds D),
      f ⟨D.partner (D.partner d), h'⟩ = f ⟨d, h⟩ := fun h h' =>
    congrArg f (Subtype.ext (D.partner_partner _))
  by_cases he : e ∈ pairEnds D
  · have hp : D.partner e ∉ pairEnds D := fun h => partner_mem_pairEnds D |>.1 h he
    rw [ofPairs, ofPairs, dif_neg hp, dif_pos he, hpp he, endPerm_partner]
    exact funext fun n => congrArg (f ⟨e, he⟩) ((endPerm D e).symm_apply_apply n)
  · rw [ofPairs, ofPairs, dif_pos ((partner_mem_pairEnds D).2 he), dif_neg he]

variable (r) in
open Classical in
/-- **The colours of the edges glued out.** -/
theorem octahedralSum_eq_sum_ofPairs :
    octahedralSum r q D = ∑ f : ↥(pairEnds D) → Fin 3 → Colour r,
      (∏ e : ↥(pairEnds D), tripleWeight q (f e)) *
        ∏ v, blockWeight q fun i => Fin.insertNth i zeroColour (ofPairs D f (v, i)) := by
  rw [octahedralSum]
  let back : (↥(pairEnds D) → Fin 3 → Colour r) → Fin g → Fin 4 → Fin 4 → Colour r :=
    fun f v i => Fin.insertNth i zeroColour (ofPairs D f (v, i))
  have hback : ∀ f e, cornerColours (back f e.1) e.2 = ofPairs D f e := fun f e =>
    funext fun n => Fin.insertNth_apply_succAbove (α := fun _ => Colour r) _ _ _ _
  have hinv : ∀ X : Fin g → Fin 4 → Fin 4 → Colour r, (∀ v i, X v i i = zeroColour) →
      (∀ e k, X (D.partner e).1 (D.partner e).2 (D.gluing e k) = X e.1 e.2 k) →
      back (fun e => cornerColours (X e.1.1) e.1.2) = X := fun X h0 hX => by
    funext v i k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨n, rfl⟩
    · simp [back, h0]
    · simp only [back, Fin.insertNth_apply_succAbove, ofPairs]
      split_ifs with h
      · rfl
      · rw [Function.comp_apply, cornerColours, succAbove_endPerm]
        exact hX (v, i) _
  symm
  refine sum_bij' (fun f _ => back f) (fun X _ e => cornerColours (X e.1.1) e.1.2)
    (fun f _ => mem_filter.2 ⟨mem_univ _, fun v i => Fin.insertNth_apply_same _ _ _,
      fun e k => ?_⟩) (fun X _ => mem_univ _) (fun f _ => funext fun e => ?_)
    (fun X hX => hinv X (mem_filter.1 hX).2.1 (mem_filter.1 hX).2.2) fun f _ => ?_
  · rcases Fin.eq_self_or_eq_succAbove e.2 k with rfl | ⟨n, rfl⟩
    · simp [back, D.gluing_apply]
    · simp only [back, ← succAbove_endPerm, Fin.insertNth_apply_succAbove]
      exact congrFun (ofPairs_partner D f e) n
  · rw [hback, ofPairs, dif_pos e.2]
  · refine congrArg (· * _) ?_
    change _ = ∏ e ∈ pairEnds D, tripleWeight q (cornerColours (back f e.1) e.2)
    rw [← Finset.prod_coe_sort (pairEnds D)]
    exact prod_congr rfl fun e _ => by rw [hback, ofPairs, dif_pos e.2]

open Classical in
/-- **The state sum from the weights of blocks.** -/
theorem octahedralSum_eq_of_expansion [Fintype (ConnectedComponents D.link)]
    [DecidableEq (ConnectedComponents D.link)]
    (hK : vertexFactor q r ≠ 0) (hw : ∀ c : Colour r, colorWeight q c.1 ≠ 0)
    (hperm : ∀ (σ : Equiv.Perm (Fin 3)) (a x : Fin 3 → Colour r),
      loopVec q (a ∘ σ) (x ∘ σ) = loopVec q a x)
    (hpair : ∀ a b : Fin 3 → Colour r, ∑ x, tripleWeight q x * (loopVec q a x * loopVec q b x) =
      if a = b ∧ IsAdmTriple a then vertexFactor q r ^ 4 / ∏ n, colorWeight q (a n).1 else 0)
    (hblock : ∀ x : Fin 4 → Fin 4 → Colour r, blockWeight q x = ∑ z : Fin 6 → Colour r,
      vertexFactor q r ^ 9 * tetraSquare q z / (∏ k, colorWeight q (z k).1) *
        ∏ i, (loopVec q (cornerStrandColours z i) (cornerColours x i) *
          ((∏ n, colorWeight q (cornerStrandColours z i n).1) / vertexFactor q r ^ 4))) :
    octahedralSum r q D = vertexFactor q r ^ g * shadowSum r q D := by
  classical
  set K := vertexFactor q r
  let a : (Fin g → Fin 6 → Colour r) → Fin g × Fin 4 → Fin 3 → Colour r := fun Z e =>
    cornerStrandColours (Z e.1) e.2
  let c : (Fin g → Fin 6 → Colour r) → Fin g → ℂ := fun Z v =>
    K ^ 9 * tetraSquare q (Z v) / ∏ k, colorWeight q (Z v k).1
  let W : (Fin 3 → Colour r) → ℂ := fun b => ∏ n, colorWeight q (b n).1
  let T : (Fin g → Fin 6 → Colour r) → ℂ := fun Z => (∏ v, c Z v) * ∏ e ∈ pairEnds D,
    W (a Z e) / K ^ 4 * (W (a Z (D.partner e)) / K ^ 4) *
      if a Z e = a Z (D.partner e) ∘ endPerm D e ∧ IsAdmTriple (a Z e)
        then K ^ 4 / W (a Z e) else 0
  -- the colours of the edges are summed out
  have h1 : octahedralSum r q D = ∑ Z, T Z := by
    rw [octahedralSum_eq_sum_ofPairs]
    have hv : ∀ f, ∏ v, blockWeight q (fun i => Fin.insertNth i zeroColour (ofPairs D f (v, i))) =
        ∑ Z, (∏ v, c Z v) * ∏ e ∈ pairEnds D,
          loopVec q (a Z e) (ofPairs D f e) * (W (a Z e) / K ^ 4) *
            (loopVec q (a Z (D.partner e)) (ofPairs D f (D.partner e)) *
              (W (a Z (D.partner e)) / K ^ 4)) := fun f => by
      simp only [hblock, Fintype.prod_sum, prod_mul_distrib (s := (univ : Finset (Fin g)))]
      refine sum_congr rfl fun Z _ => congrArg _ ?_
      rw [prod_pairEnds D fun e => loopVec q (a Z e) (ofPairs D f e) * (W (a Z e) / K ^ 4),
        Fintype.prod_prod_type]
      refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => ?_
      simp only [a, W]
      congr 2
      exact funext fun n => Fin.insertNth_apply_succAbove (α := fun _ => Colour r) _ _ _ _
    simp only [hv, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Z _ => ?_
    simp only [mul_left_comm _ (∏ v, c Z v), ← mul_sum]
    refine congrArg _ ?_
    rw [← Finset.prod_coe_sort (pairEnds D)]
    let G : ↥(pairEnds D) → (Fin 3 → Colour r) → ℂ := fun e x =>
      W (a Z e) / K ^ 4 * (W (a Z (D.partner e)) / K ^ 4) *
        (tripleWeight q x * (loopVec q (a Z e) x * loopVec q (a Z (D.partner e) ∘ endPerm D e) x))
    have hG : ∀ e, ∑ x, G e x = W (a Z e) / K ^ 4 * (W (a Z (D.partner e)) / K ^ 4) *
        if a Z e = a Z (D.partner e) ∘ endPerm D e ∧ IsAdmTriple (a Z e)
          then K ^ 4 / W (a Z e) else 0 := fun e => by
      simp only [G, ← mul_sum, hpair]
      rfl
    simp only [← hG, Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_coe_sort (pairEnds D), ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    have he : ofPairs D f e.1 = f e := dif_pos e.2
    have hp := ofPairs_partner D f e.1
    rw [he] at hp
    simp only [G, he]
    rw [← hp, hperm]
    ring
  -- colours of the components
  have hinj : Function.Injective fun (z : ConnectedComponents D.link → Colour r) v j =>
      z (D.strand v j) := fun z z' h => funext fun C => by
    obtain ⟨R, rfl⟩ := D.regionComponent_bijective.2 C
    induction R using Quot.ind with
    | mk x => exact congrFun (congrFun h x.1) x.2
  have hout : ∀ Z, T Z ≠ 0 → Z ∈ Set.range fun (z : ConnectedComponents D.link → Colour r) v j =>
      z (D.strand v j) := by
    intro Z hZ
    have hrep : ∀ e ∈ pairEnds D, a Z e = a Z (D.partner e) ∘ endPerm D e := fun e he => by
      by_contra h
      exact right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hZ) e he)
        (if_neg fun h' => h h'.1)
    have hall : ∀ e, a Z e = a Z (D.partner e) ∘ endPerm D e := fun e => by
      by_cases he : e ∈ pairEnds D
      · exact hrep e he
      · have h := hrep _ ((partner_mem_pairEnds D).2 he)
        rw [D.partner_partner, endPerm_partner] at h
        rw [h]
        exact funext fun n => (congrArg (a Z e) ((endPerm D e).symm_apply_apply n)).symm
    let lift : D.Region → Colour r := Quot.lift (fun x => Z x.1 x.2) fun x y => by
      rintro ⟨e, k, hk, rfl, rfl⟩
      obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hk
      have h := congrFun (hall e) n
      simp only [a, cornerStrandColours, Function.comp_apply, succAbove_endPerm] at h
      exact h
    let E := Equiv.ofBijective _ D.regionComponent_bijective
    exact ⟨lift ∘ E.symm, funext fun v => funext fun j =>
      congrArg lift (E.symm_apply_apply (D.regionAt v j))⟩
  rw [h1, shadowSum, mul_sum]
  refine (Fintype.sum_of_injective _ hinj _ _ (fun Z hZ => ?_) fun z => ?_).symm
  · by_contra h
    exact hZ (hout Z h)
  set Z : Fin g → Fin 6 → Colour r := fun v j => z (D.strand v j)
  show K ^ g * ∏ v, tetraSquare q (Z v) = T Z
  have hglue : ∀ e, a Z e = a Z (D.partner e) ∘ endPerm D e := fun e => funext fun n => by
    simp only [a, Z, cornerStrandColours, Function.comp_apply, succAbove_endPerm]
    exact congrArg z (D.strand_strandBetween_gluing e (Fin.succAbove_ne _ _).symm).symm
  by_cases hadm : ∀ e ∈ pairEnds D, IsAdmTriple (a Z e)
  swap
  · push Not at hadm
    obtain ⟨e, he, hne⟩ := hadm
    rw [prod_eq_zero (mem_univ e.1) (tetraSquare_eq_zero hne), mul_zero]
    symm
    simp only [T]
    refine mul_eq_zero_of_right _ (prod_eq_zero he ?_)
    rw [if_neg fun h => hne h.2, mul_zero]
  have hWp : ∀ e, W (a Z (D.partner e)) = W (a Z e) := fun e => by
    rw [hglue e]
    exact (Equiv.prod_comp (endPerm D e) fun n => colorWeight q (a Z (D.partner e) n).1).symm
  have hW : ∏ e ∈ pairEnds D, W (a Z e) = ∏ v, ∏ k, colorWeight q (Z v k).1 := by
    let m : Fin g × Fin 4 → Multiset (Colour r) := fun e =>
      (univ : Finset (Fin 3)).val.map (a Z e)
    have hm : ∀ e, m (D.partner e) = m e := fun e => by
      simp only [m]
      conv_rhs => rw [hglue e, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    have hsum := sum_pairEnds D m
    simp only [hm, sum_add_distrib, Fintype.sum_prod_type] at hsum
    have hN : ∀ v, ∑ i, m (v, i) = (univ : Finset (Fin 6)).val.map (Z v) +
        (univ : Finset (Fin 6)).val.map (Z v) := fun v => sum_map_cornerStrandColours (Z v)
    simp only [hN, sum_add_distrib] at hsum
    have heq : ∑ e ∈ pairEnds D, m e = ∑ v, (univ : Finset (Fin 6)).val.map (Z v) :=
      Multiset.ext.2 fun b => by
        have := congrArg (Multiset.count b) hsum
        simp only [Multiset.count_add] at this
        omega
    have hprod : ∀ {ι : Type} (s : Finset ι) (M : ι → Multiset (Colour r)),
        ((∑ i ∈ s, M i).map fun x => colorWeight q x.1).prod =
          ∏ i ∈ s, ((M i).map fun x => colorWeight q x.1).prod := fun s M => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [sum_insert hi, prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]
    have := congrArg (fun M => (M.map fun x => colorWeight q x.1).prod) heq
    simpa only [hprod, m, Multiset.map_map, W, Finset.prod_eq_multiset_prod, Function.comp_def]
      using this
  have hW0 : ∀ b, W b ≠ 0 := fun b => prod_ne_zero_iff.2 fun n _ => hw _
  have hT : T Z = (∏ v, c Z v) * ∏ e ∈ pairEnds D, W (a Z e) / K ^ 4 := by
    simp only [T]
    refine congrArg _ (prod_congr rfl fun e he => ?_)
    rw [if_pos ⟨hglue e, hadm e he⟩, hWp]
    field_simp [hW0 (a Z e)]
  have hP : ∏ v, ∏ k, colorWeight q (Z v k).1 ≠ 0 :=
    prod_ne_zero_iff.2 fun v _ => prod_ne_zero_iff.2 fun k _ => hw _
  rw [hT]
  simp only [c, prod_div_distrib, prod_mul_distrib, prod_const, hW, card_pairEnds, card_univ,
    Fintype.card_fin]
  field_simp
  ring

end TuraevViro.ShadowLink

end
