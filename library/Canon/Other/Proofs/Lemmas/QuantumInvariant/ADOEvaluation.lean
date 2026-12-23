import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADO
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant

/-!
# The evaluation of closed coloured braids in the category of weight modules

A braid coloured through a family of modules with chosen vectors, braided by the crossing
matrices, evaluates to its braid matrix, and its cut closure to the weighted partial trace. In
the standard bases of the modules of highest weight this is the open state sum, so the cut
closure of a coloured braid is evaluated to the scalar of its open strand.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.BraidWord

/-- Above the first letter the first two colours have changed places. -/
theorem coloursAbove_zero {α : Type*} {n : ℕ} (c : Fin (n + 2) → α) :
    coloursAbove c 0 = Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))) := by
  funext j
  induction j using Fin.cases with
  | zero => simp [coloursAbove]
  | succ j =>
    induction j using Fin.cases with
    | zero => simp [coloursAbove]
    | succ j => simp [coloursAbove, Fin.tail, Equiv.swap_apply_def, Fin.ext_iff]

/-- Above a later letter the first colour has stayed. -/
theorem coloursAbove_succ {α : Type*} {n : ℕ} (c : Fin (n + 2) → α) (p : Fin n) :
    coloursAbove c p.succ = Fin.cons (c 0) (coloursAbove (Fin.tail c) p) := by
  funext j
  induction j using Fin.cases with
  | zero => simp [coloursAbove, Equiv.swap_apply_def, Fin.ext_iff]
  | succ j =>
    simp only [coloursAbove, Fin.cons_succ, Function.comp_apply, Fin.tail]
    congr 1
    simp [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp

end Canon.BraidWord

namespace Canon.ADO

open UnrolledQuantumGroup UnrolledWeightModule

section Pad

open SlicedTangle

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C)

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The morphism of a slice between given lines. -/
def sliceMap (x : Slice κ Coupon) {s t : List (TangleEnd κ)} (hs : x.src = s) (ht : x.tgt = t) :
    endsObject F s ⟶ endsObject F t :=
  eqToHom (congrArg (endsObject F) hs.symm) ≫ x.eval F G ≫
    eqToHom (congrArg (endsObject F) ht)

lemma evalPath_cons (x : Slice κ Coupon) {w : List (Slice κ Coupon)}
    {s m t : List (TangleEnd κ)} (h : IsPath s (x :: w) t) (hm : x.tgt = m) (hw : IsPath m w t) :
    evalPath F G (x :: w) h = sliceMap F G x h.1 hm ≫ evalPath F G w hw := by
  subst hm
  simp [evalPath, sliceMap]

lemma sliceMap_of_eq {x y : Slice κ Coupon} (e : x = y) {s t : List (TangleEnd κ)}
    (hs : x.src = s) (ht : x.tgt = t) :
    sliceMap F G x hs ht = sliceMap F G y (e ▸ hs) (e ▸ ht) := by
  subst e; rfl

lemma sliceMap_cons (a : TangleEnd κ) (l : List (TangleEnd κ)) (g : Generator κ Coupon)
    (k : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (hs : (⟨a :: l, g, k⟩ : Slice κ Coupon).src = a :: s)
    (ht : (⟨a :: l, g, k⟩ : Slice κ Coupon).tgt = a :: t) :
    sliceMap F G ⟨a :: l, g, k⟩ hs ht = endObject F a ◁
      sliceMap F G ⟨l, g, k⟩ (List.cons.inj hs).2 (List.cons.inj ht).2 := by
  obtain rfl := (List.cons.inj hs).2
  obtain rfl := (List.cons.inj ht).2
  show 𝟙 _ ≫ padEnds F (a :: l) k (g.eval F G) ≫ 𝟙 _ =
    endObject F a ◁ (𝟙 _ ≫ padEnds F l k (g.eval F G) ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id]
  exact padEnds_cons F a l k _

lemma sliceMap_cancel (l : List (TangleEnd κ)) (a b : TangleEnd κ) (k : List (TangleEnd κ))
    {s m : List (TangleEnd κ)} (hs : (⟨l, .crossing a b true, k⟩ : Slice κ Coupon).src = s)
    (hm : (⟨l, .crossing a b true, k⟩ : Slice κ Coupon).tgt = m)
    (hs' : (⟨l, .crossing b a false, k⟩ : Slice κ Coupon).src = m)
    (hm' : (⟨l, .crossing b a false, k⟩ : Slice κ Coupon).tgt = s) :
    sliceMap F G _ hs hm ≫ sliceMap F G _ hs' hm' = 𝟙 _ := by
  subst hs; subst hm
  have e : Generator.eval F G (.crossing a b true) ≫ Generator.eval F G (.crossing b a false) =
      𝟙 (endsObject F [a, b]) := by
    show (endObject F a ◁ (ρ_ (endObject F b)).hom ≫ (β_ (endObject F a) (endObject F b)).hom ≫
        endObject F b ◁ (ρ_ (endObject F a)).inv) ≫
      (endObject F b ◁ (ρ_ (endObject F a)).hom ≫ (β_ (endObject F a) (endObject F b)).inv ≫
        endObject F a ◁ (ρ_ (endObject F b)).inv) = 𝟙 (endObject F a ⊗ endObject F b ⊗ 𝟙_ C)
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
      whiskerLeft_hom_inv]
  show (𝟙 _ ≫ padEnds F l k _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ padEnds F l k _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  refine (padEnds_comp F l k _ _).symm.trans ?_
  refine (congrArg (padEnds F l k) e).trans ?_
  exact padEnds_eqToHom F l k rfl

lemma evalPath_eq_eval {s t s' t' : List (TangleEnd κ)} (T : SlicedTangle κ Coupon s t)
    {w : List (Slice κ Coupon)} (hw : T.slices = w) (hs : s' = s) (ht : t = t')
    (hp : IsPath s' w t') :
    evalPath F G w hp = eqToHom (congrArg (endsObject F) hs) ≫ T.eval F G ≫
      eqToHom (congrArg (endsObject F) ht) := by
  subst hw; subst hs; subst ht
  simp [SlicedTangle.eval]

omit [Category.{v} C] in
lemma letterSlice_false {n : ℕ} (c d : Fin (n + 1) → κ) (p : Fin n)
    (hd : BraidWord.coloursAbove c p = d) :
    BraidWord.letterSlice (Coupon := Coupon) c (p, false) =
      ⟨(BraidWord.upEnds d).take p, .crossing (d p.succ, true) (d p.castSucc, true) false,
        (BraidWord.upEnds d).drop (p + 2)⟩ := by
  subst hd
  refine Slice.ext ?_ ?_ ?_
  · show List.take _ (BraidWord.upEnds c) = List.take _ _
    rw [BraidWord.upEnds_eq_ofFn, BraidWord.upEnds_eq_ofFn]
    refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]) fun i hi hi' => ?_
    simp only [List.length_take, List.length_ofFn] at hi
    simp only [List.getElem_take, List.getElem_ofFn, BraidWord.coloursAbove, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
  · simp [BraidWord.letterSlice, BraidWord.coloursAbove]
  · show List.drop _ (BraidWord.upEnds c) = List.drop _ _
    rw [BraidWord.upEnds_eq_ofFn, BraidWord.upEnds_eq_ofFn]
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun i hi hi' => ?_
    simp only [List.length_drop, List.length_ofFn] at hi
    simp only [List.getElem_drop, List.getElem_ofFn, BraidWord.coloursAbove, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega

end Pad

variable {r : ℕ} [r.AtLeastTwo]

/-- The `i`-th standard vector of the module of highest weight `α + r - 1`. -/
def stdVec (α : ℂ) (i : Fin r) : (highestWeightModule r α).obj :=
  (Pi.single i 1 : Fin r → ℂ)

lemma sum_smul_stdVec (α : ℂ) (a : Fin r → ℂ) :
    ∑ i, a i • stdVec α i = (a : (highestWeightModule r α).obj) := by
  show ∑ i, a i • (Pi.single i 1 : Fin r → ℂ) = a
  ext j
  simp [Pi.single_apply]

lemma action_highestWeightModule (α : ℂ) (u : UnrolledQuantumGroup.Carrier r) :
    (highestWeightModule r α).obj.action u = lift (hwE r α) (hwF r)
      (hwDiag r fun i => hwWeight r α i) (hwDiag r fun i => qPow r (hwWeight r α i))
      (hwDiag r fun i => qPow r (-hwWeight r α i)) (hw_rel r α) u := rfl

lemma stdVec_mem_weightSpace (α : ℂ) (i : Fin r) :
    stdVec α i ∈ weightSpace (highestWeightModule r α).obj (hwWeight r α i) := by
  rw [mem_weightSpace]
  rw [action_highestWeightModule, lift_H]
  exact hwDiag_single _ i

omit [r.AtLeastTwo] in
lemma hwE_single (α : ℂ) (i : Fin r) :
    hwE r α (Pi.single i 1) = if h : 0 < (i : ℕ) then
      hwCoeff r α i • (Pi.single ⟨i - 1, by omega⟩ 1 : Fin r → ℂ) else 0 := by
  ext ⟨j, hj⟩
  by_cases hj' : j + 1 < r
  · rw [hwE_apply α _ j hj']
    split_ifs with h <;> simp [Pi.single_apply, Fin.ext_iff]
    · split_ifs <;> first | rfl | omega | simp_all
    · intro e; omega
  · rw [hwE_apply_last α _ ⟨j, hj⟩ (by dsimp; omega)]
    split_ifs with h <;> simp [Pi.single_apply, Fin.ext_iff]
    omega

omit [r.AtLeastTwo] in
lemma hwF_single (i : Fin r) :
    hwF r (Pi.single i 1) = if h : (i : ℕ) + 1 < r then
      (Pi.single ⟨i + 1, h⟩ 1 : Fin r → ℂ) else 0 := by
  ext ⟨_ | j, hj⟩
  · rw [hwF_apply_zero _ ⟨0, hj⟩ rfl]
    split_ifs with h
    · exact (Pi.single_eq_of_ne (M := fun _ => ℂ)
        (Fin.ne_of_val_ne (show (0 : ℕ) ≠ i + 1 by omega)) 1).symm
    · rfl
  · rw [hwF_apply_succ _ j hj]
    split_ifs <;> simp [Pi.single_apply, Fin.ext_iff]
    omega

lemma action_E_pow_stdVec (α : ℂ) (i : Fin r) : ∀ m : ℕ,
    (highestWeightModule r α).obj.action (E ^ m) (stdVec α i) = if h : m ≤ (i : ℕ) then
      (∏ t ∈ Finset.range m, hwCoeff r α ((i : ℕ) - t)) • stdVec α ⟨i - m, by omega⟩ else 0
  | 0 => by
    rw [pow_zero, map_one, dif_pos (by omega), Finset.range_zero, Finset.prod_empty, one_smul]
    rfl
  | m + 1 => by
    rw [pow_succ', map_mul, Module.End.mul_apply, action_E_pow_stdVec α i m]
    have hE : ∀ j : Fin r, (highestWeightModule r α).obj.action E (stdVec α j) =
        if h : 0 < (j : ℕ) then hwCoeff r α j • stdVec α ⟨j - 1, by omega⟩ else 0 := fun j => by
      rw [action_highestWeightModule, lift_E]
      exact hwE_single α j
    split_ifs with h h'
    · rw [map_smul, hE, dif_pos (show 0 < ((⟨i - m, by omega⟩ : Fin r) : ℕ) by dsimp; omega),
        smul_smul, Finset.prod_range_succ]
      congr 2
    · rw [map_smul, hE, dif_neg (show ¬ 0 < ((⟨i - m, by omega⟩ : Fin r) : ℕ) by dsimp; omega),
        smul_zero]
    · omega
    · rw [map_zero]

lemma action_F_pow_stdVec (α : ℂ) (i : Fin r) : ∀ m : ℕ,
    (highestWeightModule r α).obj.action (F ^ m) (stdVec α i) =
      if h : (i : ℕ) + m < r then stdVec α ⟨i + m, h⟩ else 0
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', map_mul, Module.End.mul_apply, action_F_pow_stdVec α i m]
    have hF : ∀ j : Fin r, (highestWeightModule r α).obj.action F (stdVec α j) =
        if h : (j : ℕ) + 1 < r then stdVec α ⟨j + 1, h⟩ else 0 := fun j => by
      rw [action_highestWeightModule, lift_F]
      exact hwF_single j
    split_ifs with h h'
    · rw [hF, dif_pos (show ((⟨i + m, h⟩ : Fin r) : ℕ) + 1 < r by dsimp; omega)]
      rfl
    · rw [hF, dif_neg (show ¬ ((⟨i + m, h⟩ : Fin r) : ℕ) + 1 < r by dsimp; omega)]
    · omega
    · rw [map_zero]

/-- The entries of a crossing on two strands, as a matrix on pairs of states. -/
def pairMatrix (r : ℕ) (α β : ℂ) : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ :=
  Matrix.of fun x y => pairEntry r α β x.1 x.2 y.1 y.2

/-- The braiding of two modules of highest weight in the standard bases. -/
lemma braiding_stdVec (α β : ℂ) (i j : Fin r) :
    rMatrixBraiding (highestWeightModule r α).obj (highestWeightModule r β).obj
        (stdVec α i ⊗ₜ[ℂ] stdVec β j) =
      ∑ x : Fin r × Fin r, pairMatrix r α β x (i, j) • (stdVec β x.1 ⊗ₜ[ℂ] stdVec α x.2) := by
  rw [rMatrixBraiding_tmul (stdVec_mem_weightSpace α i) (stdVec_mem_weightSpace β j)]
  have term : ∀ n ∈ Finset.range r,
      (rMatrixCoeff r n *
          qPow r ((hwWeight r α i + 2 * n) * (hwWeight r β j - 2 * n) / 2)) •
        ((highestWeightModule r β).obj.action (F ^ n) (stdVec β j) ⊗ₜ[ℂ]
          (highestWeightModule r α).obj.action (E ^ n) (stdVec α i)) =
      ∑ x : Fin r × Fin r, if (x.1 : ℕ) = j + n ∧ (x.1 : ℕ) + x.2 = i + j then
        crossingCoeff r α β i j n • (stdVec β x.1 ⊗ₜ[ℂ] stdVec α x.2) else 0 := by
    intro n _
    rw [action_F_pow_stdVec, action_E_pow_stdVec]
    by_cases hok : (j : ℕ) + n < r ∧ n ≤ (i : ℕ)
    · rw [dif_pos hok.1, dif_pos hok.2,
        Finset.sum_eq_single (⟨j + n, hok.1⟩, ⟨i - n, by omega⟩),
        if_pos ⟨rfl, by dsimp; omega⟩, TensorProduct.tmul_smul, smul_smul, crossingCoeff]
      · congr 1
        rw [mul_right_comm]
        congr 2
        simp only [hwWeight]
        rw [Nat.cast_sub hok.2]
        push_cast
        ring
      · intro x _ hx
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hx (Prod.ext (Fin.ext h1) (Fin.ext (by dsimp; omega)))
      · simp
    · rw [Finset.sum_eq_zero fun x _ => if_neg fun h => hok ⟨by omega, by omega⟩]
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hok
      all_goals simp
  rw [Finset.sum_congr rfl term, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pairMatrix, Matrix.of_apply, pairEntry]
  split_ifs with h
  · rw [Finset.sum_eq_single ((x.1 : ℕ) - j), if_pos ⟨by omega, h.1⟩]
    · intro n _ hn
      rw [if_neg fun h' => hn (by omega)]
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
  · rw [zero_smul]
    exact Finset.sum_eq_zero fun n _ => if_neg fun h' => h ⟨h'.2, by omega⟩

/-- The vectors of a line of ends, a colour standing for itself. -/
abbrev EndsVec (s : List (TangleEnd (UnrolledWeightModule r))) : Type :=
  (endsObject id s).obj

/-- The unit vector of the empty line. -/
def unitVec : EndsVec (r := r) [] := (1 : ℂ)

/-- A vector of a line with one more end in front, from vectors of the end and of the line. -/
def consVec {a : TangleEnd (UnrolledWeightModule r)}
    {l : List (TangleEnd (UnrolledWeightModule r))} :
    (endObject id a).obj →ₗ[ℂ] EndsVec l →ₗ[ℂ] EndsVec (a :: l) :=
  TensorProduct.mk ℂ (endObject id a).obj (EndsVec l)

lemma endsVec_nil_eq (x : EndsVec (r := r) []) : ∃ k : ℂ, x = k • unitVec :=
  ⟨show ℂ from x, (mul_one (show ℂ from x)).symm⟩

lemma endsVec_cons_induction {a : TangleEnd (UnrolledWeightModule r)}
    {l : List (TangleEnd (UnrolledWeightModule r))} {P : EndsVec (a :: l) → Prop} (h0 : P 0)
    (hcons : ∀ v x, P (consVec v x)) (hadd : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x :=
  fun x => TensorProduct.induction_on (motive := P) x h0 hcons hadd

/-- The product of vectors of two lines as a vector of the joined line. -/
def joinVec {l m : List (TangleEnd (UnrolledWeightModule r))} :
    EndsVec l →ₗ[ℂ] EndsVec m →ₗ[ℂ] EndsVec (l ++ m) :=
  (TensorProduct.mk ℂ (EndsVec l) (EndsVec m)).compr₂
    (linearMap (tensorListAppendIso (endObject id) l m).inv)

lemma joinVec_unitVec {m : List (TangleEnd (UnrolledWeightModule r))} (y : EndsVec m) :
    joinVec unitVec y = y := by
  show linearMap (λ_ (endsObject id m)).hom ((1 : ℂ) ⊗ₜ[ℂ] y) = y
  exact (TensorProduct.lid_tmul y (1 : ℂ)).trans (one_smul ℂ y)

lemma joinVec_consVec {a : TangleEnd (UnrolledWeightModule r)}
    {l m : List (TangleEnd (UnrolledWeightModule r))} (v : (endObject id a).obj) (x : EndsVec l)
    (y : EndsVec m) : joinVec (consVec v x) y = consVec v (joinVec x y) :=
  rfl

lemma map_joinVec_sum {l m : List (TangleEnd (UnrolledWeightModule r))} {X : Type}
    [AddCommMonoid X] [Module ℂ X] (f : EndsVec (l ++ m) →ₗ[ℂ] X) {ι : Type} [Fintype ι]
    (k : ι → ℂ) (x : ι → EndsVec l) (y : EndsVec m) :
    f (joinVec (∑ i, k i • x i) y) = ∑ i, k i • f (joinVec (x i) y) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

lemma linearMap_comp {X Y Z : UnrolledWeightModule r} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj) :
    linearMap (f ≫ g) x = linearMap g (linearMap f x) := rfl

lemma linearMap_whiskerLeft (X : UnrolledWeightModule r) {Y Z : UnrolledWeightModule r}
    (f : Y ⟶ Z) (x : X.obj) (y : Y.obj) :
    linearMap (X ◁ f) (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] linearMap f y := rfl

lemma linearMap_whiskerRight {X Y : UnrolledWeightModule r} (f : X ⟶ Y)
    (Z : UnrolledWeightModule r) (x : X.obj) (z : Z.obj) :
    linearMap (f ▷ Z) (x ⊗ₜ[ℂ] z) = linearMap f x ⊗ₜ[ℂ] z := rfl

lemma linearMap_appendIso_hom {l m : List (TangleEnd (UnrolledWeightModule r))} (x : EndsVec l)
    (y : EndsVec m) :
    linearMap (tensorListAppendIso (endObject id) l m).hom (joinVec x y) = x ⊗ₜ[ℂ] y := by
  show linearMap (tensorListAppendIso (endObject id) l m).hom
    (linearMap (tensorListAppendIso (endObject id) l m).inv (x ⊗ₜ[ℂ] y)) = _
  rw [← linearMap_comp, Iso.inv_hom_id]
  rfl

lemma padLeft_joinVec {l s t : List (TangleEnd (UnrolledWeightModule r))}
    (f : endsObject id s ⟶ endsObject id t) (x : EndsVec l) (y : EndsVec s) :
    linearMap (padLeft id l f) (joinVec x y) = joinVec x (linearMap f y) := by
  rw [padLeft, linearMap_comp, linearMap_comp, linearMap_appendIso_hom, linearMap_whiskerLeft]
  rfl

lemma padRight_joinVec {s t m : List (TangleEnd (UnrolledWeightModule r))}
    (f : endsObject id s ⟶ endsObject id t) (x : EndsVec s) (y : EndsVec m) :
    linearMap (padRight id f m) (joinVec x y) = joinVec (linearMap f x) y := by
  rw [padRight, linearMap_comp, linearMap_comp, linearMap_appendIso_hom, linearMap_whiskerRight]
  rfl

lemma padLeft_consVec {a : TangleEnd (UnrolledWeightModule r)}
    {s t : List (TangleEnd (UnrolledWeightModule r))} (f : endsObject id s ⟶ endsObject id t)
    (v : (endObject id a).obj) (x : EndsVec s) :
    linearMap (padLeft id [a] f) (consVec v x) = consVec v (linearMap f x) := by
  have h := padLeft_joinVec f (consVec v (unitVec (r := r))) x
  rwa [joinVec_consVec, joinVec_consVec, joinVec_unitVec, joinVec_unitVec] at h

/-- Transport of vectors along an equality of lines of ends. -/
abbrev castVec {s t : List (TangleEnd (UnrolledWeightModule r))} (h : s = t) :
    EndsVec s →ₗ[ℂ] EndsVec t :=
  linearMap (eqToHom (congrArg (endsObject id) h))

lemma castVec_symm_castVec {s t : List (TangleEnd (UnrolledWeightModule r))} (h : s = t)
    (h' : t = s) (x : EndsVec s) : castVec h' (castVec h x) = x := by
  subst h; rfl

lemma castVec_consVec {a : TangleEnd (UnrolledWeightModule r)}
    {s t : List (TangleEnd (UnrolledWeightModule r))} (h : a :: s = a :: t)
    (v : (endObject id a).obj) (x : EndsVec s) :
    castVec h (consVec v x) = consVec v (castVec (List.cons.inj h).2 x) := by
  obtain rfl := (List.cons.inj h).2
  rfl

lemma castVec_joinVec_assoc (l : List (TangleEnd (UnrolledWeightModule r)))
    {m n p : List (TangleEnd (UnrolledWeightModule r))} (e' : m ++ n = p) (y : EndsVec m)
    (z : EndsVec n) : ∀ (e : l ++ m ++ n = l ++ p) (x : EndsVec l),
      castVec e (joinVec (joinVec x y) z) = joinVec x (castVec e' (joinVec y z)) := by
  induction l with
  | nil =>
    intro e x
    obtain ⟨k, rfl⟩ := endsVec_nil_eq x
    simp only [map_smul, LinearMap.smul_apply, joinVec_unitVec]
    try rfl
  | cons a l ih =>
    intro e x
    induction x using endsVec_cons_induction with
    | h0 => simp only [map_zero, LinearMap.zero_apply]
    | hcons v x =>
      rw [joinVec_consVec, joinVec_consVec, joinVec_consVec]
      exact (castVec_consVec e v _).trans (congrArg (consVec v) (ih _ x))
    | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

section Bases

variable (V : ℂ → UnrolledWeightModule r) (e : ∀ α, Fin r → (V α).obj)

/-- The line of upward ends coloured through a family of modules. -/
abbrev famEnds {m : ℕ} (c : Fin m → ℂ) : List (TangleEnd (UnrolledWeightModule r)) :=
  BraidWord.upEnds (V ∘ c)

/-- The product of chosen vectors as a vector of such a line. -/
def basisVec : ∀ {m : ℕ} (c : Fin m → ℂ), (Fin m → Fin r) → EndsVec (famEnds V c)
  | 0, _, _ => unitVec
  | _ + 1, c, f =>
    consVec (a := (V (c 0), true)) (e (c 0) (f 0)) (basisVec (Fin.tail c) (Fin.tail f))

variable {Coupon : List (TangleEnd (UnrolledWeightModule r)) →
    List (TangleEnd (UnrolledWeightModule r)) → Type}
  (G : ∀ ⦃s t : List (TangleEnd (UnrolledWeightModule r))⦄, Coupon s t →
    (endsObject id s ⟶ endsObject id t))

lemma sliceMap_zero (a b : UnrolledWeightModule r)
    (k : List (TangleEnd (UnrolledWeightModule r)))
    (hs : (⟨[], .crossing (a, true) (b, true) true, k⟩ :
      SlicedTangle.Slice _ Coupon).src = (a, true) :: (b, true) :: k)
    (ht : (⟨[], .crossing (a, true) (b, true) true, k⟩ :
      SlicedTangle.Slice _ Coupon).tgt = (b, true) :: (a, true) :: k)
    (v : (endObject id (a, true)).obj) (w : (endObject id (b, true)).obj) {ι : Type} [Fintype ι]
    (M : ι → ℂ) (v' : ι → (endObject id (b, true)).obj) (w' : ι → (endObject id (a, true)).obj)
    (hβ : rMatrixBraiding a.obj b.obj (v ⊗ₜ[ℂ] w) = ∑ i, M i • (v' i ⊗ₜ[ℂ] w' i))
    (u : EndsVec k) :
    linearMap (sliceMap id G ⟨[], .crossing (a, true) (b, true) true, k⟩ hs ht)
        (consVec (a := (a, true)) v (consVec (a := (b, true)) w u)) =
      ∑ i, M i • consVec (a := (b, true)) (v' i) (consVec (a := (a, true)) (w' i) u) := by
  let g : endsObject id [(a, true), (b, true)] ⟶ endsObject id [(b, true), (a, true)] :=
    SlicedTangle.Generator.eval id G (.crossing (a, true) (b, true) true)
  show linearMap (padEnds id [] k g) _ = _
  rw [padEnds_nil_left]
  have hx : (consVec (a := (a, true)) v (consVec (a := (b, true)) w u) :
      EndsVec ((a, true) :: (b, true) :: k)) =
      joinVec (consVec (a := (a, true)) v (consVec (a := (b, true)) w unitVec)) u := by
    rw [joinVec_consVec, joinVec_consVec, joinVec_unitVec]
  have hg : linearMap g (consVec (a := (a, true)) v (consVec (a := (b, true)) w unitVec)) =
      ∑ i, M i • consVec (a := (b, true)) (v' i) (consVec (a := (a, true)) (w' i) unitVec) := by
    show linearMap (b ◁ (ρ_ a).inv) (rMatrixBraiding a.obj b.obj (v ⊗ₜ[ℂ] ((1 : ℂ) • w))) = _
    rw [one_smul, hβ]
    refine (map_sum (linearMap (b ◁ (ρ_ a).inv)) _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact map_smul (linearMap (b ◁ (ρ_ a).inv)) (M i) _
  refine (congrArg (linearMap (padRight id g k)) hx).trans ((padRight_joinVec g _ u).trans ?_)
  rw [hg, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, joinVec_consVec, joinVec_consVec, joinVec_unitVec]

omit [r.AtLeastTwo] in
lemma crossingMatrix_succ {n : ℕ} (c : Fin (n + 2) → ℂ) (i : Fin n) (x : Fin r)
    (g : Fin (n + 1) → Fin r) (f : Fin (n + 2) → Fin r) :
    crossingMatrix r c i.succ (Fin.cons x g) f =
      if x = f 0 then crossingMatrix r (Fin.tail c) i g (Fin.tail f) else 0 := by
  rw [crossingMatrix_apply, crossingMatrix_apply, ← ite_and]
  simp only [← Fin.succ_castSucc, Fin.cons_succ]
  refine if_congr ?_ rfl rfl
  rw [Fin.forall_fin_succ]
  simp [Fin.tail, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

omit [r.AtLeastTwo] in
lemma crossingMatrix_zero {n : ℕ} (c : Fin (n + 2) → ℂ) (x y : Fin r) (g : Fin n → Fin r)
    (f : Fin (n + 2) → Fin r) :
    crossingMatrix r c 0 (Fin.cons x (Fin.cons y g)) f =
      if g = Fin.tail (Fin.tail f) then pairMatrix r (c 0) (c 1) (x, y) (f 0, f 1) else 0 := by
  rw [crossingMatrix_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one,
    Fin.cons_zero]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · intro h
    funext j
    have := h j.succ.succ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
    simpa [Fin.tail] using this
  intro h s h1 h2
  induction s using Fin.cases with
  | zero => simp at h1
  | succ s =>
    induction s using Fin.cases with
    | zero => simp at h2
    | succ s => simp [h, Fin.tail]

variable {V e} (hβ : ∀ α β i j, rMatrixBraiding (V α).obj (V β).obj (e α i ⊗ₜ[ℂ] e β j) =
  ∑ x : Fin r × Fin r, pairMatrix r α β x (i, j) • (e β x.1 ⊗ₜ[ℂ] e α x.2))

include hβ

/-- A positive letter acts by its crossing matrix. -/
lemma sliceMap_positive : ∀ {n : ℕ} (c : Fin (n + 1) → ℂ) (p : Fin n) (d : Fin (n + 1) → ℂ)
    (_ : BraidWord.coloursAbove c p = d)
    (hs : (BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) (p, true)).src = famEnds V c)
    (ht : (BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) (p, true)).tgt = famEnds V d)
    (f : Fin (n + 1) → Fin r),
    linearMap (sliceMap id G _ hs ht) (basisVec V e c f) =
      ∑ g, crossingMatrix r c p g f • basisVec V e d g
  | 0, _, p, _, _, _, _, _ => p.elim0
  | n + 1, c, p, d, hd, hs, ht, f => by
    induction p using Fin.cases with
    | zero =>
      obtain rfl : d = Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))) := by
        subst hd
        exact BraidWord.coloursAbove_zero c
      refine (congrArg (fun k => linearMap k (basisVec V e c f)) (sliceMap_of_eq id G
        (show BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) (0, true) =
          ⟨[], .crossing (V (c 0), true) (V (c 1), true) true,
            famEnds V (Fin.tail (Fin.tail c))⟩ from rfl) hs ht)).trans ?_
      refine (sliceMap_zero G (V (c 0)) (V (c 1))
        (famEnds V (Fin.tail (Fin.tail c))) hs ht (e (c 0) (f 0)) (e (c 1) (f 1))
        (fun x => pairMatrix r (c 0) (c 1) x (f 0, f 1)) (fun x => e (c 1) x.1)
        (fun x => e (c 0) x.2) (hβ _ _ _ _)
        (basisVec V e (Fin.tail (Fin.tail c)) (Fin.tail (Fin.tail f)))).trans ?_
      rw [← (Fin.consEquiv fun _ : Fin (n + 2) => Fin r).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin r).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (Fin.tail (Fin.tail f))]
      · show _ = crossingMatrix r c 0 (Fin.cons x (Fin.cons y _)) f • _
        rw [crossingMatrix_zero, if_pos rfl]
        rfl
      · intro g _ hg
        show crossingMatrix r c 0 (Fin.cons x (Fin.cons y g)) f • _ = 0
        rw [crossingMatrix_zero, if_neg hg]
        exact smul_eq_zero_of_left rfl _
      · simp
    | succ i =>
      obtain rfl : d = Fin.cons (c 0) (BraidWord.coloursAbove (Fin.tail c) i) := by
        subst hd
        exact BraidWord.coloursAbove_succ c i
      refine (congrArg (fun k => linearMap k (basisVec V e c f)) ((sliceMap_of_eq id G
        (show BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) (i.succ, true) =
          ⟨(V (c 0), true) :: (famEnds V (Fin.tail c)).take i,
            (BraidWord.letterSlice (Coupon := Coupon) (V ∘ Fin.tail c) (i, true)).gen,
            (BraidWord.letterSlice (Coupon := Coupon) (V ∘ Fin.tail c) (i, true)).right⟩ from rfl)
        hs ht).trans (sliceMap_cons id G
          (V (c 0), true) ((famEnds V (Fin.tail c)).take i) _ _ _ _))).trans ?_
      refine (congrArg (consVec (a := (V (c 0), true)) (e (c 0) (f 0)))
        (sliceMap_positive (Fin.tail c) i _ rfl _ _ (Fin.tail f))).trans ?_
      rw [map_sum, ← (Fin.consEquiv fun _ : Fin (n + 2) => Fin r).sum_comp,
        Fintype.sum_prod_type, Finset.sum_eq_single (f 0)]
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul]
        show _ = crossingMatrix r c i.succ (Fin.cons (f 0) g) f • _
        rw [crossingMatrix_succ, if_pos rfl]
        rfl
      · intro x _ hx
        refine Finset.sum_eq_zero fun g _ => ?_
        show crossingMatrix r c i.succ (Fin.cons x g) f • _ = 0
        rw [crossingMatrix_succ, if_neg hx]
        exact smul_eq_zero_of_left rfl _
      · simp

/-- A letter acts by its matrix. -/
lemma sliceMap_letter {n : ℕ} (c : Fin (n + 1) → ℂ) (l : Fin n × Bool)
    (hs : (BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) l).src = famEnds V c)
    (ht : (BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) l).tgt =
      famEnds V (BraidWord.coloursAbove c l.1))
    (f : Fin (n + 1) → Fin r) :
    linearMap (sliceMap id G _ hs ht) (basisVec V e c f) =
      ∑ g, letterMatrix r c l g f • basisVec V e (BraidWord.coloursAbove c l.1) g := by
  obtain ⟨p, _ | _⟩ := l
  swap
  · exact sliceMap_positive G hβ c p _ rfl hs ht f
  set d := BraidWord.coloursAbove c p
  set M := crossingMatrix r d p with hM
  let y : EndsVec (famEnds V d) := ∑ g, M⁻¹ g f • basisVec V e d g
  have hs₁ := BraidWord.src_letterSlice (Coupon := Coupon) (V ∘ d) (p, true)
  have hc : BraidWord.coloursAbove d p = c := coloursAbove_coloursAbove c p
  have ht₁ : (BraidWord.letterSlice (Coupon := Coupon) (V ∘ d) (p, true)).tgt = famEnds V c := by
    rw [BraidWord.tgt_letterSlice]
    exact congrArg (famEnds V) hc
  have hy : linearMap (sliceMap id G _ hs₁ ht₁) y = basisVec V e c f := by
    simp only [y, map_sum, map_smul, sliceMap_positive G hβ d p c hc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h1 : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_crossingMatrix d p))
    simp only [← Finset.sum_smul, mul_comm (M⁻¹ _ _), ← hM, ← Matrix.mul_apply, h1]
    simp [Matrix.one_apply]
  rw [← hy, sliceMap_of_eq id G (letterSlice_false _ (V ∘ d) p rfl), ← linearMap_comp]
  exact (congrArg (fun k => linearMap k y) (sliceMap_cancel id G
    ((famEnds V d).take p) ((V ∘ d) p.castSucc, true) ((V ∘ d) p.succ, true)
    ((famEnds V d).drop (p + 2)) hs₁ ht₁ _ _)).trans rfl

/-- A braid word acts by its matrix. -/
lemma evalPath_wordSlices {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c d : Fin (n + 1) → ℂ)
    (_ : BraidWord.topColours c w = d)
    (hp : SlicedTangle.IsPath (famEnds V c)
      (BraidWord.wordSlices (Coupon := Coupon) (V ∘ c) w) (famEnds V d))
    (f : Fin (n + 1) → Fin r),
    linearMap (SlicedTangle.evalPath id G _ hp) (basisVec V e c f) =
      ∑ g, braidMatrix r c w g f • basisVec V e d g
  | [], c, d, hd, hp, f => by
    obtain rfl : c = d := hd
    refine Eq.trans ?_ (Finset.sum_eq_single f (fun g _ hg => smul_eq_zero_of_left
      (Matrix.one_apply_ne hg) _) (by simp)).symm
    simp
    rfl
  | l :: w, c, d, hd, hp, f => by
    have ht : (BraidWord.letterSlice (Coupon := Coupon) (V ∘ c) l).tgt =
        famEnds V (BraidWord.coloursAbove c l.1) :=
      BraidWord.tgt_letterSlice _ l
    have hw : SlicedTangle.IsPath (famEnds V (BraidWord.coloursAbove c l.1))
        (BraidWord.wordSlices (Coupon := Coupon)
          (V ∘ BraidWord.coloursAbove c l.1) w) (famEnds V d) := ht ▸ hp.2
    refine (congrArg (fun k => linearMap k (basisVec V e c f))
      (evalPath_cons id G _ hp ht hw)).trans ?_
    refine (congrArg (linearMap (SlicedTangle.evalPath id G _ hw))
      (sliceMap_letter G hβ c l hp.1 ht f)).trans ?_
    refine (map_sum _ _ _).trans ?_
    refine (Finset.sum_congr rfl fun g _ => (map_smul _ _ _).trans
      (congrArg (letterMatrix r c l g f • ·) (evalPath_wordSlices w _ d hd hw g))).trans ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_smul, braidMatrix, Matrix.mul_apply]
    simp only [mul_comm]

end Bases

section Closure

open SlicedTangle (Generator Slice IsPath cupsWord capsWord dualEnds ofGenerator
  isPath_cupsWord isPath_capsWord)
open RibbonCategory

variable {V : ℂ → UnrolledWeightModule r} {e : ∀ α, Fin r → (V α).obj}
  {φ : ∀ α, Fin r → (endObject id (V α, false)).obj} {p : ℂ → Fin r → ℂ}
  {Coupon : List (TangleEnd (UnrolledWeightModule r)) →
    List (TangleEnd (UnrolledWeightModule r)) → Type}
  (G : ∀ ⦃s t : List (TangleEnd (UnrolledWeightModule r))⦄, Coupon s t →
    (endsObject id s ⟶ endsObject id t))
  (hη : ∀ α, linearMap (η_ (V α) (V α)ᘁ) (1 : ℂ) = ∑ i, e α i ⊗ₜ[ℂ] φ α i)
  (hε : ∀ α i j, (linearMap (leftEvaluation (V α)) (e α i ⊗ₜ[ℂ] φ α j) : ℂ) =
    if i = j then p α i else 0)

include hη in
lemma cup_unitVec (α : ℂ) :
    linearMap (Generator.eval id G (.cup (V α, true))) unitVec =
      ∑ i, consVec (a := (V α, true)) (e α i)
        (consVec (a := (V α, false)) (φ α i) unitVec) := by
  show linearMap (V α ◁ (ρ_ (V α)ᘁ).inv) (linearMap (η_ (V α) (V α)ᘁ) (1 : ℂ)) = _
  rw [hη]
  refine (map_sum (linearMap (V α ◁ (ρ_ (V α)ᘁ).inv)) _ _).trans ?_
  rfl

include hε in
lemma cap_consVec (α : ℂ) (i j : Fin r) :
    linearMap (Generator.eval id G (.cap (V α, true)))
        (consVec (a := (V α, true)) (e α i) (consVec (a := (V α, false)) (φ α j) unitVec)) =
      (if i = j then p α i else 0) • unitVec := by
  show (linearMap (leftEvaluation (V α)) (e α i ⊗ₜ[ℂ] ((1 : ℂ) • φ α j)) : ℂ) =
    (if i = j then p α i else 0) * 1
  rw [one_smul, hε, mul_one]

include hη hε in
/-- Nested minima create a family of vectors and their duals, nested maxima pair them. -/
lemma exists_cupVectors : ∀ {m : ℕ} (c : Fin m → ℂ),
    ∃ D : (Fin m → Fin r) → EndsVec (dualEnds (famEnds V c)),
      (∀ hp : IsPath [] (cupsWord (Coupon := Coupon) (famEnds V c))
          (famEnds V c ++ dualEnds (famEnds V c)),
        linearMap (SlicedTangle.evalPath id G _ hp) unitVec =
          ∑ g, joinVec (basisVec V e c g) (D g)) ∧
      ∀ (hp : IsPath (famEnds V c ++ dualEnds (famEnds V c))
          (capsWord (Coupon := Coupon) (famEnds V c)) []) (g h : Fin m → Fin r),
        linearMap (SlicedTangle.evalPath id G _ hp) (joinVec (basisVec V e c g) (D h)) =
          (if g = h then ∏ s, p (c s) (g s) else 0) • unitVec
  | 0, c => by
    refine ⟨fun _ => unitVec, fun hp => ?_, fun hp g h => ?_⟩
    · rw [Fintype.sum_subsingleton _ default]
      exact (joinVec_unitVec unitVec).symm
    · rw [if_pos (Subsingleton.elim g h), Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      exact joinVec_unitVec unitVec
  | m + 1, c => by
    obtain ⟨D, hcup, hcap⟩ := exists_cupVectors (Fin.tail c)
    let a : TangleEnd (UnrolledWeightModule r) := (V (c 0), true)
    have ed : dualEnds (famEnds V (Fin.tail c)) ++ [(V (c 0), false)] = dualEnds (famEnds V c) := by
      show _ = dualEnds (a :: (famEnds V (Fin.tail c)))
      simp [dualEnds, a, TangleEnd.flip]
    have el : a :: ((famEnds V (Fin.tail c)) ++ dualEnds (famEnds V (Fin.tail c)) ++ [(V (c 0),
        false)]) =
        famEnds V c ++ dualEnds (famEnds V c) := by
      show _ = a :: ((famEnds V (Fin.tail c)) ++ _)
      rw [← ed, List.append_assoc]
    refine ⟨fun g => castVec ed (joinVec (D (Fin.tail g))
      (consVec (a := (V (c 0), false)) (φ (c 0) (g 0)) unitVec)), fun hp => ?_, fun hp g h => ?_⟩
    · let T₀ : SlicedTangle _ Coupon [] ((famEnds V (Fin.tail c)) ++ dualEnds
          (famEnds V (Fin.tail c))) := ⟨cupsWord (famEnds V (Fin.tail c)),
              isPath_cupsWord (famEnds V (Fin.tail c))⟩
      let T : SlicedTangle _ Coupon [] (a :: ((famEnds V (Fin.tail c)) ++ dualEnds
          (famEnds V (Fin.tail c)) ++ [(V (c 0), false)])) :=
        (ofGenerator (Generator.cup a)).comp
          ((T₀.whiskerRight [(V (c 0), false)]).whiskerLeft [a])
      have hT : T.slices = cupsWord (famEnds V c) := by
        show _ = cupsWord (a :: (famEnds V (Fin.tail c)))
        simp [T, T₀, a, SlicedTangle.comp, ofGenerator, SlicedTangle.whiskerLeft,
          SlicedTangle.whiskerRight, cupsWord, Slice.whisker, Function.comp_def, TangleEnd.flip]
      have eT : T.eval id G = Generator.eval id G (.cup a) ≫
          padLeft id [a] (padRight id (T₀.eval id G) [(V (c 0), false)]) := by
        refine (SlicedTangle.eval_comp _ _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
        all_goals first
          | exact SlicedTangle.eval_ofGenerator _ _ _
          | exact (SlicedTangle.eval_whiskerLeft _ _ _ _).trans
              (congrArg (padLeft id [a]) (SlicedTangle.eval_whiskerRight _ _ _ _))
      refine (congrArg (fun k => linearMap k unitVec)
        (evalPath_eq_eval id G T hT rfl el hp)).trans ?_
      show castVec el (linearMap (T.eval id G) unitVec) = _
      refine (congrArg (fun k => castVec el (linearMap k unitVec)) eT).trans ?_
      show castVec el (linearMap (padLeft id [a] (padRight id (T₀.eval id G) [(V (c 0), false)]))
        (linearMap (Generator.eval id G (.cup a)) unitVec)) = _
      rw [cup_unitVec G hη, map_sum, map_sum]
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin r).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : linearMap (padRight id (T₀.eval id G) [(V (c 0), false)])
          (consVec (a := (V (c 0), false)) (φ (c 0) i) unitVec) =
          ∑ g, joinVec (joinVec (basisVec V e (Fin.tail c) g) (D g))
            (consVec (a := (V (c 0), false)) (φ (c 0) i) unitVec) := by
        have h2 := padRight_joinVec (T₀.eval id G) unitVec
          (consVec (a := (V (c 0), false)) (φ (c 0) i) unitVec)
        rw [joinVec_unitVec] at h2
        refine h2.trans ?_
        show joinVec (linearMap (SlicedTangle.evalPath id G _ T₀.isPath) unitVec) _ = _
        rw [hcup, map_sum, LinearMap.sum_apply]
      refine (congrArg (castVec el) ((padLeft_consVec _ _ _).trans
        ((congrArg (consVec _) h1).trans (map_sum _ _ _)))).trans ((map_sum _ _ _).trans ?_)
      refine Finset.sum_congr rfl fun g _ => ?_
      refine (castVec_consVec el _ _).trans ?_
      refine (congrArg (consVec _) (castVec_joinVec_assoc
          (famEnds V (Fin.tail c)) ed _ _ _ _)).trans ?_
      rfl
    · let T₀ : SlicedTangle _ Coupon ((famEnds V (Fin.tail c)) ++ dualEnds (famEnds V (Fin.tail c)))
          [] := ⟨capsWord (famEnds V (Fin.tail c)), isPath_capsWord (famEnds V (Fin.tail c))⟩
      let T : SlicedTangle _ Coupon (a :: ((famEnds V (Fin.tail c)) ++ dualEnds
          (famEnds V (Fin.tail c)) ++ [(V (c 0), false)])) [] :=
        ((T₀.whiskerRight [(V (c 0), false)]).whiskerLeft [a]).comp
          (ofGenerator (Generator.cap a))
      have hT : T.slices = capsWord (famEnds V c) := by
        show _ = capsWord (a :: (famEnds V (Fin.tail c)))
        simp [T, T₀, a, SlicedTangle.comp, ofGenerator, SlicedTangle.whiskerLeft,
          SlicedTangle.whiskerRight, capsWord, Slice.whisker, Function.comp_def, TangleEnd.flip]
      have eT : T.eval id G = padLeft id [a] (padRight id (T₀.eval id G) [(V (c 0), false)]) ≫
          Generator.eval id G (.cap a) := by
        refine (SlicedTangle.eval_comp _ _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
        all_goals first
          | exact SlicedTangle.eval_ofGenerator _ _ _
          | exact (SlicedTangle.eval_whiskerLeft _ _ _ _).trans
              (congrArg (padLeft id [a]) (SlicedTangle.eval_whiskerRight _ _ _ _))
      refine (congrArg (fun k => linearMap k (joinVec (basisVec V e c g) _))
        (evalPath_eq_eval id G T hT el.symm rfl hp)).trans ?_
      show linearMap (T.eval id G) (castVec el.symm _) = _
      refine (congrArg (fun k => linearMap k (castVec el.symm _)) eT).trans ?_
      show linearMap (Generator.eval id G (.cap a))
        (linearMap (padLeft id [a] (padRight id (T₀.eval id G) [(V (c 0), false)]))
          (castVec el.symm (consVec (a := a) (e (c 0) (g 0))
            (joinVec (basisVec V e (Fin.tail c) (Fin.tail g)) (castVec ed _))))) = _
      rw [← castVec_joinVec_assoc (famEnds V (Fin.tail c)) ed (D (Fin.tail h)) _
          (List.cons.inj el).2]
      refine (congrArg (fun y => linearMap (Generator.eval id G (.cap a))
        (linearMap (padLeft id [a] _) y)) ((castVec_consVec el.symm _ _).trans
          (congrArg (consVec _) (castVec_symm_castVec _ _ _)))).trans ?_
      have h1 : linearMap (padRight id (T₀.eval id G) [(V (c 0), false)])
          (joinVec (joinVec (basisVec V e (Fin.tail c) (Fin.tail g)) (D (Fin.tail h)))
            (consVec (a := (V (c 0), false)) (φ (c 0) (h 0)) unitVec)) =
          (if Fin.tail g = Fin.tail h then ∏ s, p (Fin.tail c s) (Fin.tail g s) else 0) •
            consVec (a := (V (c 0), false)) (φ (c 0) (h 0)) unitVec := by
        refine (padRight_joinVec (T₀.eval id G) _ _).trans ?_
        show joinVec (linearMap (SlicedTangle.evalPath id G _ T₀.isPath) _) _ = _
        rw [hcap, map_smul, LinearMap.smul_apply, joinVec_unitVec]
      refine (congrArg (linearMap (Generator.eval id G (.cap a))) ((padLeft_consVec _ _ _).trans
        ((congrArg (consVec _) h1).trans (map_smul _ _ _)))).trans ((map_smul _ _ _).trans ?_)
      refine (congrArg _ (cap_consVec G hε (c 0) (g 0) (h 0))).trans ?_
      refine (smul_smul _ _ unitVec).trans (congrArg (· • unitVec) ?_)
      rw [Fin.prod_univ_succ]
      have hgh : g = h ↔ g 0 = h 0 ∧ Fin.tail g = Fin.tail h :=
        ⟨fun q => q ▸ ⟨rfl, rfl⟩, fun q => by
          rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail h, q.1, q.2]⟩
      simp only [hgh, ite_and]
      split_ifs <;> simp [Fin.tail, mul_comm]

variable (hβ : ∀ α β i j, rMatrixBraiding (V α).obj (V β).obj (e α i ⊗ₜ[ℂ] e β j) =
  ∑ x : Fin r × Fin r, pairMatrix r α β x (i, j) • (e β x.1 ⊗ₜ[ℂ] e α x.2))

include hη hε hβ in
/-- The cut closure of a braid acts by the weighted partial trace of its matrix. -/
lemma eval_cutClosure {n : ℕ} (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1))
    (h : BraidWord.topColours (V ∘ c) w = V ∘ c) (hw : BraidWord.topColours c w = c) (i : Fin r) :
    linearMap ((BraidWord.cutClosure (Coupon := Coupon) (V ∘ c) w h).eval id G)
        (consVec (a := (V (c 0), true)) (e (c 0) i) unitVec) =
      ∑ j, (∑ g : Fin n → Fin r, braidMatrix r c w (Fin.cons j g) (Fin.cons i g) *
          ∏ s, p (c s.succ) (g s)) • consVec (a := (V (c 0), true)) (e (c 0) j) unitVec := by
  let a : TangleEnd (UnrolledWeightModule r) := (V (c 0), true)
  obtain ⟨D, hcup, hcap⟩ := exists_cupVectors G hη hε (Fin.tail c)
  let T₁ : SlicedTangle _ Coupon [] ((famEnds V (Fin.tail c)) ++ dualEnds
      (famEnds V (Fin.tail c))) := ⟨cupsWord (famEnds V (Fin.tail c)),
          isPath_cupsWord (famEnds V (Fin.tail c))⟩
  let T₃ : SlicedTangle _ Coupon ((famEnds V (Fin.tail c)) ++ dualEnds (famEnds V (Fin.tail c)))
      [] := ⟨capsWord (famEnds V (Fin.tail c)), isPath_capsWord (famEnds V (Fin.tail c))⟩
  let T₂ : SlicedTangle _ Coupon (famEnds V c) (famEnds V c) :=
    ⟨BraidWord.wordSlices (V ∘ c) w, by
      have := BraidWord.isPath_wordSlices (Coupon := Coupon) (V ∘ c) w
      rwa [h] at this⟩
  let T : SlicedTangle _ Coupon [a] [a] :=
    (T₁.whiskerLeft [a]).comp ((T₂.whiskerRight (dualEnds (famEnds V (Fin.tail c)))).comp
        (T₃.whiskerLeft [a]))
  have hT : BraidWord.cutClosure (Coupon := Coupon) (V ∘ c) w h = T := SlicedTangle.ext rfl
  have eT : T.eval id G = padLeft id [a] (T₁.eval id G) ≫
      padRight id (T₂.eval id G) (dualEnds (famEnds V (Fin.tail c))) ≫
          padLeft id [a] (T₃.eval id G) := by
    refine (SlicedTangle.eval_comp _ _ _ _).trans ?_
    refine congrArg₂ (· ≫ ·) (SlicedTangle.eval_whiskerLeft _ _ _ _) ?_
    refine (SlicedTangle.eval_comp _ _ _ _).trans ?_
    exact congrArg₂ (· ≫ ·) (SlicedTangle.eval_whiskerRight _ _ _ _)
      (SlicedTangle.eval_whiskerLeft _ _ _ _)
  rw [hT]
  refine (congrArg (fun k => linearMap k _) eT).trans ?_
  show linearMap (padLeft id [a] (T₃.eval id G)) (linearMap (padRight id (T₂.eval id G)
      (dualEnds (famEnds V (Fin.tail c))))
    (linearMap (padLeft id [a] (T₁.eval id G)) (consVec (a := a) (e (c 0) i) unitVec))) = _
  refine (congrArg (fun y => linearMap (padLeft id [a] (T₃.eval id G))
    (linearMap (padRight id (T₂.eval id G) (dualEnds (famEnds V (Fin.tail c)))) y))
      (((padLeft_consVec (T₁.eval id G) _ _).trans
        (congrArg (consVec (a := a) (e (c 0) i)) (hcup T₁.isPath))).trans
          (map_sum _ _ _))).trans ?_
  refine ((congrArg (linearMap (padLeft id [a] (T₃.eval id G))) (map_sum _ _ _)).trans
    (map_sum _ _ _)).trans ?_
  have step : ∀ g : Fin n → Fin r,
      linearMap (padLeft id [a] (T₃.eval id G)) (linearMap (padRight id (T₂.eval id G)
          (dualEnds (famEnds V (Fin.tail c))))
        (consVec (a := a) (e (c 0) i) (joinVec (basisVec V e (Fin.tail c) g) (D g)))) =
      ∑ j, (braidMatrix r c w (Fin.cons j g) (Fin.cons i g) * ∏ s, p (c s.succ) (g s)) •
        consVec (a := a) (e (c 0) j) unitVec := fun g => by
    refine (congrArg (linearMap (padLeft id [a] _))
      (padRight_joinVec (T₂.eval id G) (basisVec V e c (Fin.cons i g)) (D g))).trans ?_
    let f₃ : EndsVec (famEnds V c ++ dualEnds (famEnds V (Fin.tail c))) →ₗ[ℂ] EndsVec [a] :=
      linearMap (padLeft id [a] (T₃.eval id G))
    show f₃ (joinVec (linearMap (SlicedTangle.evalPath id G _ T₂.isPath) _) (D g)) = _
    rw [evalPath_wordSlices G hβ w c c hw]
    refine (map_joinVec_sum f₃ _ _ (D g)).trans ?_
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ g' : Fin n → Fin r,
        f₃ (joinVec (basisVec V e c (Fin.cons j g')) (D g)) =
          (if g' = g then ∏ s, p (c s.succ) (g' s) else 0) •
            consVec (a := a) (e (c 0) j) unitVec := fun g' =>
      ((padLeft_consVec (T₃.eval id G) _ _).trans
        (congrArg (consVec (a := a) (e (c 0) j)) (hcap T₃.isPath g' g))).trans (map_smul _ _ _)
    have hterm' : ∀ g' : Fin n → Fin r,
        braidMatrix r c w (Fin.cons j g') (Fin.cons i g) •
            f₃ (joinVec (basisVec V e c (Fin.cons j g')) (D g)) =
          (braidMatrix r c w (Fin.cons j g') (Fin.cons i g) *
            if g' = g then ∏ s, p (c s.succ) (g' s) else 0) •
            consVec (a := a) (e (c 0) j) unitVec := fun g' =>
      (congrArg (_ • ·) (hterm g')).trans (smul_smul _ _ _)
    refine (Finset.sum_congr rfl fun g' _ => hterm' g').trans ?_
    simp only [mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine (Finset.sum_congr rfl fun g _ => step g).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm

end Closure

/-- The `i`-th coordinate as a vector of the dual of a module of highest weight. -/
def coordVec (α : ℂ) (i : Fin r) : (endObject id (highestWeightModule r α, false)).obj :=
  (LinearMap.proj i : Module.Dual ℂ (Fin r → ℂ))

lemma linearMap_coevaluation_highestWeightModule (α : ℂ) :
    linearMap (η_ (highestWeightModule r α) (highestWeightModule r α)ᘁ) (1 : ℂ) =
      ∑ i, stdVec α i ⊗ₜ[ℂ] coordVec α i := by
  show coevaluation ℂ (Fin r → ℂ) 1 =
    ∑ i, (Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ] (LinearMap.proj i : Module.Dual ℂ (Fin r → ℂ))
  apply ((dualTensorHomEquiv ℂ (Fin r → ℂ) (Fin r → ℂ)).injective.comp
    (TensorProduct.comm ℂ (Fin r → ℂ) _).injective)
  show dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _) =
    dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _)
  refine LinearMap.ext fun v => ?_
  simp only [coevaluation_apply_one, map_sum, LinearMap.sum_apply, TensorProduct.comm_tmul,
    dualTensorHom_apply, LinearMap.proj_apply, Module.Basis.coord_apply]
  rw [(Module.Basis.ofVectorSpace ℂ (Fin r → ℂ)).sum_repr v]
  exact (sum_smul_stdVec (r := r) α v).symm

lemma linearMap_leftEvaluation_stdVec (α : ℂ) (i j : Fin r) :
    (linearMap (RibbonCategory.leftEvaluation (highestWeightModule r α))
        (stdVec α i ⊗ₜ[ℂ] coordVec α j) : ℂ) =
      if i = j then qPow r ((1 - r) * hwWeight r α i) else 0 := by
  set X := highestWeightModule r α
  show contractLeft ℂ X.obj (rMatrixBraiding X.obj (FinDimModule.dualModule X.obj)
    (linearMap (twistIso X).hom (stdVec α i) ⊗ₜ[ℂ] (coordVec α j : Module.Dual ℂ X.obj))) = _
  refine (contractLeft_rMatrixBraiding X.property _ _).trans ?_
  have hθ : twistOperator X.obj (linearMap (twistIso X).hom (stdVec α i)) = stdVec α i :=
    (LinearEquiv.ofBijective (twistOperator X.obj)
      (bijective_twistOperator X)).apply_symm_apply _
  rw [hθ]
  have hK : ∀ m : ℕ, X.obj.action (Kinv ^ m) (stdVec α i) =
      qPow r (-(m * hwWeight r α i)) • stdVec α i := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul,
        X.property.action_Kinv (stdVec_mem_weightSpace α i), smul_smul, ← qPow_add]
      congr 2
      push_cast
      ring
  rw [hK]
  show qPow r _ * (Pi.single i 1 : Fin r → ℂ) j = _
  rw [Pi.single_apply, mul_ite, mul_one, mul_zero, Nat.cast_sub (NeZero.one_le (n := r))]
  simp only [eq_comm (a := j)]
  congr 2
  push_cast
  ring

/-- The cut closure of a coloured braid is evaluated to the scalar of the open state sum. -/
theorem cutEndomorphism_cutClosure {n : ℕ} (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1))
    (h : BraidWord.topColours (highestWeightModule r ∘ c) w = highestWeightModule r ∘ c)
    (hw : BraidWord.topColours c w = c) :
    cutEndomorphism (BraidWord.cutClosure (highestWeightModule r ∘ c) w h) =
      openTrace r c w ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ • 𝟙 _ := by
  set t := openTrace r c w ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ with ht
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun v => ?_)))
  show linearMap (cutEndomorphism (BraidWord.cutClosure (highestWeightModule r ∘ c) w h)) v =
    t • (v : (highestWeightModule r (c 0)).obj)
  have key : ∀ i, linearMap (cutEndomorphism
      (BraidWord.cutClosure (highestWeightModule r ∘ c) w h)) (stdVec (c 0) i) =
      t • stdVec (c 0) i := fun i => by
    show linearMap (ρ_ (highestWeightModule r (c 0))).hom
      (linearMap ((BraidWord.cutClosure (highestWeightModule r ∘ c) w h).eval id fun _ _ f => f)
        (consVec (a := (highestWeightModule r (c 0), true)) (stdVec (c 0) i) unitVec)) = _
    refine (congrArg (linearMap (ρ_ (highestWeightModule r (c 0))).hom)
      (eval_cutClosure (p := fun α i => qPow r ((1 - r) * hwWeight r α i))
        (Coupon := CouponColour (UnrolledWeightModule r))
        (fun _ _ f => f) linearMap_coevaluation_highestWeightModule
        linearMap_leftEvaluation_stdVec braiding_stdVec c w h hw i)).trans ?_
    refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ =>
      (map_smul _ _ _).trans (congrArg (_ • ·) (one_smul ℂ (stdVec (c 0) j)))).trans ?_)
    show ∑ j, openTrace r c w j i • stdVec (c 0) j = _
    rw [openTrace_eq_smul c w hw, ← ht, Finset.sum_eq_single i]
    · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero, zero_smul]
    · simp
  obtain ⟨u, rfl⟩ : ∃ u : Fin r → ℂ, (u : (highestWeightModule r (c 0)).obj) = v := ⟨v, rfl⟩
  rw [← sum_smul_stdVec (c 0) u, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, key, smul_comm]

end Canon.ADO
